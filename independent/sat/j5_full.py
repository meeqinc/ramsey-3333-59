# five, four: solves cases and checks every LRAT proof. (Comments below are in Japanese; see README.md.)
# 平らな15（59頂点）の全件用。件ごとに台帳へ1行ずつ書き足すので、途中で止まっても再開できる。
#   python3 -I j5_full.py 台帳 番号のファイル 証明つき番号のファイル(- なら全件に証明なし, + なら全件に証明) 段1[,段2...]
#   段は "配置:並べる:秒" の形（例 auto:1:60,auto:1:600）。前の段で決まらなかったときだけ次の段へ進む。
#   配置 auto は、W 側の型が flat（Z<=14・W<=15）、X・Y 側の型が e1414（Z=W=14）。
#   配置 core は、r・X・Y・s・T だけの式（W 側の型で36人、X・Y 側の型で37人）。Z・W の人数も全体の人数も使わない。
# 証明つきの番号では、CaDiCaL に LRAT（文字形式）を出させ、不可なら自作の f1_lratcheck で全行を確かめる（検査つき）。
# それ以外は判定だけ（判定のみ）。
# 台帳の行: 番号 型 最後の段 result 判定 区分(checked|decision) proof PASS|-|FAIL.. seconds 合計秒 solve 解く秒 check 検査秒 bytes 証明の大きさ stages 段ごとの(判定:秒)
#   「不可を確認」は result 20。区分 checked は proof PASS が必要。result 10（解あり）は SAT と書き、モデルを別ファイルに残す。
import sys, os, json, time, subprocess, shutil
CADICAL = os.environ.get('CADICAL') or shutil.which('cadical')
W = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, W)
from j2_instance import *
out, idfile, prooffile, stages = sys.argv[1], sys.argv[2], sys.argv[3], sys.argv[4]
stages = [(a, b == '1', int(t)) for a, b, t in (x.split(':') for x in stages.split(','))]
cases = json.load(open(os.path.join(W, 'cases_five_four.json')))
ids = open(idfile).read().split()
if prooffile == '-': pset, allproof = set(), False
elif prooffile == '+': pset, allproof = set(), True
else: pset, allproof = set(open(prooffile).read().split()), False
done = set()
if os.path.exists(out):
    for l in open(out):
        w = l.split()
        if len(w) >= 5 and w[3] == 'result': done.add(w[0])
CHK = os.path.join(W, 'f1_lratcheck')
EXTRA = os.environ.get('CADOPTS', '').split()      # ソルバーへの追加の指定（測定用。指定しなければ空）
def work(tok):
    c = cases[int(tok)]; assert c['id'] == int(tok)
    want_proof = allproof or tok in pset
    hist = []; solve = check = 0.0; nbytes = 0; verdict = '-'; rc = 0; lastname = ''
    for layout, sort, secs in stages:
        lay = layout
        if layout == 'auto': lay = 'flat' if c['type'] == 'W4' else 'e1414'
        dom, info = domains15(c['X'], c['Y'], c['T'], c['root'], c['p'], c['q'], lay)
        nv, clauses, var = cnf(dom, info, sort)
        f = os.path.join(W, f'tmp_{os.getpid()}_{tok}.cnf'); pf = f[:-4] + '.lrat'
        write_cnf(f, nv, clauses)
        lastname = lay + ('+sort' if sort else '')
        t0 = time.time()
        if want_proof:
            r1 = subprocess.run(['nice', '-n', '10', CADICAL, '-q', '-t', str(secs), '--lrat=true', '--binary=false', '--factor=0'] + EXTRA + [f, pf], capture_output=True, text=True)
        else:
            r1 = subprocess.run(['nice', '-n', '10', CADICAL, '-q', '-t', str(secs), '--factor=0'] + EXTRA + [f], capture_output=True, text=True)
        t1 = time.time(); solve += t1 - t0; rc = r1.returncode
        if rc == 20 and want_proof:
            nbytes = os.path.getsize(pf)
            r2 = subprocess.run(['nice', '-n', '10', CHK, f, pf], capture_output=True, text=True)
            verdict = 'PASS' if (r2.returncode == 0 and r2.stdout.startswith('PASS')) else 'FAIL:' + r2.stdout.strip().replace(' ', '_')
            check += time.time() - t1
        core_sat = (rc == 10 and lay == 'core')      # 核だけの式に解があっても、元の主張の解ではない。次の段（人を足した式）へ進む。
        if rc == 10 and not core_sat:
            verdict = 'SAT'
            with open(os.path.join(W, f'SAT_{tok}_{lastname}.txt'), 'w') as g: g.write(r1.stdout)
        for x in (f, pf):
            if os.path.exists(x): os.remove(x)
        hist.append(f'{lastname}={rc}:{t1 - t0:.1f}')
        if rc == 20 or (rc == 10 and not core_sat): break
        if core_sat: rc = 0; verdict = '-'      # 最後の段が核で解ありなら、未決として残す
    typ = f"{c['X']}{c['Y']}-{c['T']}-{info['type']}"
    kind = 'checked' if want_proof else 'decision'
    return f'{tok} {typ} {lastname} result {rc} {kind} proof {verdict} seconds {solve + check:.1f} solve {solve:.1f} check {check:.1f} bytes {nbytes} stages {",".join(hist)}'
t0 = time.time(); n = 0
with open(out, 'a') as fo:
    for tok in ids:
        if tok in done: continue
        line = work(tok); n += 1
        print(line, flush=True); fo.write(line + '\n'); fo.flush()
print('done', n, 'tasks in', round(time.time() - t0, 1), 's')
