# nm, x: builds the formula of one case from the definition in the paper. (Comments below are in Japanese; see README.md.)
# 別実装()。59頂点の S・E の場合ごとの条件を、文章の定義から自前で組み立て、
# 自前の式（各辺に色を一つ：少なくとも一つ・高々一つ、各三角形・各色で三辺同時を禁止）にする。
# 主計算の変換（live / choice / direct59 など）も、場合の条件を作る道具も使わない。
#
#   頂点: r=0, X=1..a, Y=a+1..a+b, s=a+b+1, Z の残り gz-1 人, W の gw 人（先頭の五人は T の人）, 余り（r から色2か色3）。
#   条件: r からの色; X の表（色 1,2,3）, Y の表（色 0,2,3）;
#         T = {r} ∪ X の五人 ∪ Y の五人 ∪ W の先頭五人 の表（色 0,1,3）;
#         s から T の16人へは色2、それ以外の人へは色2以外。
#   mode:
#     'relax'        Z, W とも16人以下だけを使う。gz = gw = 42-a-b、余り a+b-26 人。
#     'cut'          Z は14人以下（r の色2は低い）、W は16人以下。gz = 42-a-b、gw = 44-a-b、余り a+b-28 人。
#     ('size',nz,nw) Z, W の人数を決める（nz+nw = 58-a-b、nz <= 14、nw <= 16）。
#     ('wtab',nz,nw,lab,w) 人数を決め、W（15人か16人）の表 lab（色 0,1,2）も置く。w は T の五人の W の表の中での位置。
#     ('ztab',nz,nw,lab,pos) r の色2も高い場合（S+・E+）。Z は15人か16人で、その表 lab（色 0,1,3）を置く。s は表の pos 番。
#   sort=True なら、互いに入れ替えられる人の組（Z の s 以外、W の T 以外、余り）ごとに、s からの色の小さい順に並べる。
#   あわせて、Z の中で s から同じ色の人は5人以下、という帰結も入れる。
import sys, os, subprocess, time, json
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from common import *
N59 = 59

def layout(a, b, mode):
    if mode == 'relax': gz = gw = 42 - a - b; rest = a + b - 26
    elif mode == 'cut': gz = 42 - a - b; gw = 44 - a - b; rest = a + b - 28
    else:
        gz, gw = mode[1], mode[2]; rest = 0
        assert gz + gw == 58 - a - b and 5 <= gw <= 16
        if mode[0] == 'ztab': assert gz in (15, 16)      # r の色2も高い場合（S+・E+）
        else: assert 1 <= gz <= 14                        # r の色2が低い場合（S・E）
    assert 1 + a + b + gz + gw + rest == N59
    return gz, gw, rest

def domains(Xt, Yt, St, p, q, mode='relax', drop=(0, 0, 0), root=0):
    # drop は対照用：Z・W・余りの人数を減らした小さい問題を作る（本番では (0,0,0)）
    # root は T の表の中での r の番号（T が16人のときは 0。T が15人の族 X では表の中の位置で形が変わる）
    a, b = size(Xt), size(Yt)
    nS = size(St)
    assert nS == 16 or (nS == 15 and a == 16)
    X = table(Xt, 0); Y = table(Yt, 1); S = table(St, 2)
    s = 1 + a + b
    gz, gw, nrest = layout(a, b, mode)
    gz -= drop[0]; gw -= drop[1]; nrest -= drop[2]
    assert gz >= 1 and gw >= 5 and nrest >= 0
    n = N59 - sum(drop)
    dom = {}
    def restrict(x, y, cols):
        key = (min(x, y), max(x, y)); assert x != y
        dom[key] = dom.get(key, frozenset(range(4))) & frozenset(cols)
        assert dom[key], ('empty', key)
    zs = list(range(s, s + gz)); ws = list(range(s + gz, s + gz + gw)); rest = list(range(s + gz + gw, n))
    assert len(rest) == nrest
    for i in range(a): restrict(0, 1 + i, {0})
    for j in range(b): restrict(0, 1 + a + j, {1})
    for z in zs: restrict(0, z, {2})
    for w in ws: restrict(0, w, {3})
    for v in rest: restrict(0, v, {2, 3})
    for i, j in combinations(range(a), 2): restrict(1 + i, 1 + j, {X[i][j]})
    for i, j in combinations(range(b), 2): restrict(1 + a + i, 1 + a + j, {Y[i][j]})
    P = [i for i in range(nS) if S[root][i] == 0]; Q = [i for i in range(nS) if S[root][i] == 1]; Wn = [i for i in range(nS) if S[root][i] == 3]
    assert len(P) + len(Q) + len(Wn) == nS - 1 and all(4 <= len(v) <= 5 for v in (P, Q, Wn))
    assert len(p) == len(P) and len(q) == len(Q)
    place = {root: 0}
    for k in range(len(P)): place[P[k]] = 1 + p[k]
    for k in range(len(Q)): place[Q[k]] = 1 + a + q[k]
    for k in range(len(Wn)): place[Wn[k]] = ws[k]
    assert len(place) == nS and len(set(place.values())) == nS
    for i, j in combinations(range(nS), 2): restrict(place[i], place[j], {S[i][j]})
    members = set(place.values())
    for v in range(n):
        if v == s: continue
        restrict(s, v, {2} if v in members else {0, 1, 3})
    if isinstance(mode, tuple) and mode[0] == 'ztab':
        lab, pos = mode[3], mode[4]
        assert size(lab) == gz
        Zt = table(lab, 2)
        order = [pos] + [u for u in range(gz) if u != pos]
        for i, j in combinations(range(gz), 2): restrict(zs[i], zs[j], {Zt[order[i]][order[j]]})
    if isinstance(mode, tuple) and mode[0] == 'wtab':
        lab, w = mode[3], mode[4]
        assert size(lab) == gw
        Wt = table(lab, 3)
        order = list(w) + [u for u in range(gw) if u not in w]
        for i, j in combinations(range(gw), 2): restrict(ws[i], ws[j], {Wt[order[i]][order[j]]})
    # 互いに入れ替えられる人の組（その中の人は、r と s への色の候補が同じで、ほかに何も指定されていない）
    zfree = [] if (isinstance(mode, tuple) and mode[0] == 'ztab') else zs[1:]
    wfree = [] if (isinstance(mode, tuple) and mode[0] == 'wtab') else ws[len(Wn):]
    return dom, {'s': s, 'zs': zs, 'ws': ws, 'rest': rest, 'classes': [zfree, wfree, rest], 'zfree': zfree, 'n': n}

def cnf(dom, info=None, sort=False, n=None):
    if n is None: n = info['n'] if info else N59
    var = {}
    clauses = []
    def lit(x, y, c):
        key = (min(x, y), max(x, y), c)
        if key not in var: var[key] = len(var) + 1
        return var[key]
    D = [[frozenset(range(4))] * n for _ in range(n)]
    for (x, y), cs in dom.items(): D[x][y] = D[y][x] = cs
    for x in range(n):
        for y in range(x + 1, n):
            cs = sorted(D[x][y])
            clauses.append([lit(x, y, c) for c in cs])
            for c1, c2 in combinations(cs, 2): clauses.append([-lit(x, y, c1), -lit(x, y, c2)])
    for x in range(n):
        for y in range(x + 1, n):
            dxy = D[x][y]
            for z in range(y + 1, n):
                for c in dxy & D[x][z] & D[y][z]:
                    clauses.append([-lit(x, y, c), -lit(x, z, c), -lit(y, z, c)])
    if sort:
        # 入れ替えられる人の組ごとに、s からの色の小さい順に並べる（名前の付け方を1つに決めるだけ）。
        s = info['s']
        for cls in info['classes']:
            for z1, z2 in zip(cls, cls[1:]):
                for c1 in sorted(D[s][z1]):
                    for c2 in sorted(D[s][z2]):
                        if c1 > c2: clauses.append([-lit(s, z1, c1), -lit(s, z2, c2)])
        # Z の中で s から同じ色 c の人は5人以下（その人たちの間は色2でも色 c でもなく、二色で単色三角形がないので）。
        # 並べた後なら、同じ色の人は続くので、5つ離れた2人が同じ色になることはない。
        zz = info['zfree']
        for i in range(len(zz) - 5):
            for c in sorted(D[s][zz[i]] & D[s][zz[i + 5]]):
                clauses.append([-lit(s, zz[i], c), -lit(s, zz[i + 5], c)])
    return len(var), clauses, var

def write_cnf(path, nv, clauses):
    with open(path, 'w') as f:
        f.write(f'p cnf {nv} {len(clauses)}\n')
        f.write(''.join(' '.join(map(str, c)) + ' 0\n' for c in clauses))

def wtab_choices(St):
    """W が15人か16人のとき：W の表の型と、T の五人（r から色3の五人）の置き方を、W の表の自己同型で割ったもの。"""
    S = table(St, 2)
    Wn = [i for i in range(16) if S[0][i] == 3]
    out = {15: [], 16: []}
    for lab in ['U', 'T', 'U-', 'T-']:
        Wt = table(lab, 3)
        E = embeddings(sub(S, Wn), Wt)
        A = isos(Wt, Wt)
        seen = set()
        for e in E:
            if e in seen: continue
            orb = {tuple(g[x] for x in e) for g in A}
            seen |= orb
            out[size(lab)].append((lab, min(orb)))
    return out

def ztab_choices():
    """Z が15人か16人のとき：Z の表の型と、その中での s の位置を、表の自己同型で割ったもの。"""
    out = {15: [], 16: []}
    for lab in ['U', 'T', 'U-', 'T-']:
        Zt = table(lab, 2); A = isos(Zt, Zt); seen = set()
        for v in range(size(lab)):
            if v in seen: continue
            seen.update(g[v] for g in A); out[size(lab)].append((lab, v))
    return out
