# nm, x: solves cases and checks every LRAT proof. (Comments below are in Japanese; see README.md.)
# 自前の式での判定を、証明つきで走らせる。
#   python3 -I e3_run.py 出力 秒数 族(S|E|X) 方式 番号...
#   方式: relax | cut | cutsort | split | splitsort | zsplit
#     split は Z（14人以下）・W の人数で分け、W が15人以上なら W の表も置く。zsplit は Z が15人か16人の場合（S+・E+）で、Z の表と s の位置で分ける。
#   番号は 主計算の一覧 の添字（台帳の k）。場合の中身は ledger_S.json / ledger_E.json（e1_cases.py が、自前の軌道と1対1であることを確かめたうえで書き出したもの）から読む。
#   split で "番号.枝" と書くと、その枝だけ。
# 各件: 自前の式を書き出す → CaDiCaL に LRAT（文字形式）を出させる → 不可なら自作の f1_lratcheck で全行を確かめる。
# 出力行: 方式 番号[.枝] 型 result 判定 seconds 秒 proof 検査結果 bytes 証明の大きさ   （result 20 かつ proof PASS だけを「不可を確認」と数える）
import sys, os, json, time, subprocess, shutil
CADICAL = os.environ.get('CADICAL') or shutil.which('cadical')
W = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, W)
from e2_instance import *
out, secs, fam, kind = sys.argv[1], int(sys.argv[2]), sys.argv[3], sys.argv[4]
ids = sys.argv[5:]
cases = json.load(open(os.path.join(W, f'ledger_{fam}.json')))
sort = kind.endswith('sort')
base = kind[:-4] if sort else kind
ZCH = ztab_choices() if base == 'zsplit' else None
def branches(Xt, Yt, St):
    a, b = size(Xt), size(Yt)
    if base == 'zsplit':
        return [('ztab', nz, 58 - a - b - nz, lab, pos) for nz in (16, 15) for lab, pos in ZCH[nz]]
    ch = wtab_choices(St)
    out = []
    for nz in range(1, 15):
        nw = 58 - a - b - nz
        if nw > 16 or nw < 5: continue
        if nw >= 15:
            for lab, w in ch[nw]: out.append(('wtab', nz, nw, lab, w))
        else: out.append(('size', nz, nw))
    return out
tasks = []
for tok in ids:
    if '.' in tok: k, j = tok.split('.'); js = [int(j)]
    else: k = tok; js = None
    if fam == 'X': Xt, Yt, St, root, p, q, cmode, cj = cases[k]      # 族 X は T の表の中の r の位置つき
    else:
        Xt, Yt, St, p, q, cmode, cj = cases[k]; root = 0
    if base in ('relax', 'cut'):
        tasks.append((k, (Xt, Yt, St, p, q, base, root)))
    else:
        assert fam != 'X'
        B = branches(Xt, Yt, St)
        for j in (js if js is not None else range(len(B))): tasks.append((f'{k}.{j}', (Xt, Yt, St, p, q, B[j], root)))
def work(t):
    name, (Xt, Yt, St, p, q, mode, root) = t
    dom, info = domains(Xt, Yt, St, p, q, mode, root=root)
    nv, clauses, var = cnf(dom, info, sort)
    f = os.path.join(W, f'tmp_{os.getpid()}_{name}.cnf'); pf = f[:-4] + '.lrat'
    write_cnf(f, nv, clauses)
    t0 = time.time()
    r1 = subprocess.run(['nice', '-n', '10', CADICAL, '-q', '-n', '-t', str(secs), '--lrat=true', '--binary=false', '--factor=0', f, pf], capture_output=True, text=True)
    verdict = '-'; nbytes = os.path.getsize(pf) if os.path.exists(pf) else 0
    if r1.returncode == 20:
        r2 = subprocess.run(['nice', '-n', '10', os.path.join(W, 'f1_lratcheck'), f, pf], capture_output=True, text=True)
        verdict = 'PASS' if (r2.returncode == 0 and r2.stdout.startswith('PASS')) else 'FAIL:' + r2.stdout.strip().replace(' ', '_')
    dt = time.time() - t0
    for x in (f, pf):
        if os.path.exists(x): os.remove(x)
    return name, r1.returncode, dt, (Xt, Yt, St), verdict, nbytes
t0 = time.time()
with open(out, 'a') as fo:
    for t in tasks:
        name, rc, dt, g, verdict, nbytes = work(t)
        line = f'{kind} {name} {"-".join(g)} result {rc} seconds {dt:.1f} proof {verdict} bytes {nbytes}'
        print(line, flush=True); fo.write(line + '\n'); fo.flush()
print('done', len(tasks), 'tasks in', round(time.time() - t0, 1), 's')
