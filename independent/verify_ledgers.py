"""Checks that the ledgers cover every instance of every input and that each last answer is "no solution".
This checks the records only; it does not repeat any computation.   python3 -I verify_ledgers.py
Words used in the ledgers: 解なし / 不可 = no solution, 解あり = solution of a weakened problem, 未決 = time limit."""
import os, re, sys, json, glob
from collections import defaultdict
H = os.path.dirname(os.path.abspath(__file__)); os.chdir(H)
K = [l.split()[-1] for l in open('tables/tables14.txt') if len(l.split()[-1]) == 91]; assert len(K) == 651
def tri(s):
    M = [[9] * 14 for _ in range(14)]; k = 0
    for i in range(14):
        for j in range(i): M[i][j] = M[j][i] = int(s[k]); k += 1
    return M
def inv(M):
    n = len(M)
    return tuple(sorted(tuple(sorted((M[v][w], tuple(sorted(M[w][x] * 3 + M[v][x] for x in range(n) if x not in (v, w)))) for w in range(n) if w != v)) for v in range(n)))
def iso(A, B):
    f = []
    def rec():
        a = len(f)
        if a == len(A): return True
        for y in range(len(A)):
            if y not in f and all(B[y][f[z]] == A[a][z] for z in range(a)):
                f.append(y)
                if rec(): return True
                f.pop()
        return False
    return rec()
T = [tri(s) for s in K]; H14 = defaultdict(list)
for i, t in enumerate(T): H14[inv(t)].append(i)
# Exchanging the two colours that are not c and not i maps each 16-vertex table to itself (up to isomorphism)
# and each 14-vertex table to a unique one in the list.
swap = lambda M: [[{0: 0, 1: 2, 2: 1, 9: 9}[c] for c in r] for r in M]
def big(n):
    L = [l.strip() for l in open(f'tables/{n}.txt') if len(l.strip()) >= 16]; b = min(int(L[i][j]) for i in range(16) for j in range(16) if i != j)
    return [[9 if i == j else int(L[i][j]) - b for j in range(16)] for i in range(16)]
for n in 'UT': assert iso(swap(big(n)), big(n))
part = {}
for i in range(651):
    s = swap(T[i]); r = [j for j in H14[inv(s)] if iso(s, T[j])]; assert len(r) == 1; part[i] = r[0]
assert all(part[part[i]] == i for i in part)
ALL = {(x, i) for x in 'UT' for i in range(651)}
bad = 0
def report(name, ok, text):
    global bad; bad += not ok; print(f'{name:9s}{"OK     " if ok else "NOT OK "}{text}')
for m, Ys in (('m15', ('U-', 'T-')), ('m16', ('U', 'T'))):
    n = 0
    for x in ('U-', 'T-'):
        for y in Ys:
            t = open(f'rectangles/ledgers/{m}_{x}_{y}.txt').read(); n += '解なし' in t and '制限' not in t.split('解なし')[-1]
    report(m, n == 4, f'{n} of 4 pairs')
s1 = {}
for l in open('one/ledgers/step1.tsv'):
    p = l.split('\t'); s1.setdefault((p[0], int(p[1])), set()).add(p[2])
res = lambda f: {(p[1], int(p[2])) for p in (l.split('\t') for l in open(f)) if p[0].endswith('結果') and p[3] == '解なし'}
s2 = res('one/ledgers/step2.tsv'); s3 = defaultdict(set)
for l in open('one/ledgers/step3.txt'):
    w = l.split()
    if '解なし' in l and '解あり' not in l and ('全員5本' in w[2] or '解が出た 0' in l): s3[(w[0], int(w[1]))].add('5' if '全員5本' in w[2] else '4')
a = {k for k, v in s1.items() if v == {'INFEAS'}}
b = {k for k in ALL - a if k in s2 or (k[0], part[k[1]]) in s2}
c = {k for k in ALL - a - b if s3[k] == {'4', '5'}}
report('one', set(s1) == ALL and a | b | c == ALL, f'{len(a)} + {len(b)} + {len(c)} of 1302 pairs (steps 1, 2, 3)')
tw = res('two/ledgers/up_to_seven_exceptions.tsv') | res('two/ledgers/no_exceptions.tsv')
cov = {k for k in ALL if k in tw or (k[0], part[k[1]]) in tw}
report('two', cov == ALL, f'{len(tw)} pairs, covering {len(cov)} of 1302')
we = {}
for f in glob.glob('weighted/ledgers/*'):
    for l in open(f):
        p = l.rstrip('\n').split('\t')
        if len(p) > 3: we.setdefault((p[1], int(p[0])), set()).add(p[3])
wo = {k for k, v in we.items() if v == {'解なし'}}
cov = {k for k in ALL if k in wo or (k[0], part[k[1]]) in wo}
report('weighted', cov == ALL and len(wo) == len(we), f'{len(wo)} pairs, covering {len(cov)} of 1302')
def sat(name, ids, rows):
    ok, neg = set(), []
    for k, r, v in rows:
        if r == '20' and v == 'PASS': ok.add(k)
        elif r != '0': neg.append((k, r, v))
    report(name, ok == ids and not neg, f'{len(ok & ids)} of {len(ids)} formulas refuted with checked proofs; other answers {neg[:3]}')
rows = lambda f: [(w[1], w[4], w[8]) for w in (l.split() for l in open(f)) if len(w) > 8 and w[0] != 'done']
sat('nm', set(json.load(open('sat/ledger_S.json'))) | set(json.load(open('sat/ledger_E.json'))), rows('sat/ledgers/nm.txt'))
sat('x', set(json.load(open('sat/ledger_X.json'))), rows('sat/ledgers/x.txt'))
cs = json.load(open('sat/cases_five_four.json'))
for name, W4 in (('five', True), ('four', False)):
    f = f'sat/ledgers/{name}.txt'
    sat(name, {str(c['id']) for c in cs if (c['type'] == 'W4') == W4}, [(w[0], w[4], w[7]) for w in map(str.split, open(f)) if len(w) > 7] if os.path.exists(f) else [])
pl = defaultdict(set); size = {}
for f in glob.glob('p/ledgers/*.tsv'):
    for l in open(f):
        w = l.rstrip('\n').split('\t'); pl[int(w[0])].add(w[4]); size[int(w[0])] = int(w[2])
n = sum('不可' in v and '解あり' not in v for v in pl.values())
report('p', n == 19863 and set(pl) == set(range(19863)) and sum(size.values()) == 115129, f'{n} of 19863 formulas, {sum(size.values())} placements (solver answers, no proof check)')
print('ALL OK' if not bad else f'{bad} input(s) not complete'); sys.exit(bool(bad))
