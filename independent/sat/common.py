# Shared parts: the two 16-vertex tables, embeddings and isomorphisms. (Comments below are in Japanese; see README.md.)
# 共通部品()。主計算の U.txt / T.txt は「番号つきの代表」として読むだけ
# (a1_tables で、有効な塗り方であること、自分の全数分類の二つの類に一つずつ入ることを確認済み)。
import os
from itertools import combinations, permutations, product
HERE = os.path.dirname(os.path.abspath(__file__))
RAW = {}
for name in 'UT':
    with open(os.path.join(HERE, name + '.txt')) as f:
        rows = [line.strip() for line in f if line.strip()]
    assert len(rows) == 16 and all(len(r) == 16 for r in rows)
    RAW[name] = [[int(ch) for ch in r] for r in rows]

def size(t):
    return 15 if t.endswith('-') else 16

def table(t, missing):
    """表 t を、色 missing を使わない三色 (小さい順) に読み替えた行列。'-' つきは先頭 15 頂点。対角は -1。"""
    cols = [c for c in range(4) if c != missing]
    n = size(t)
    M = RAW[t[0]]
    return tuple(tuple(-1 if i == j else cols[M[i][j]] for j in range(n)) for i in range(n))

def isos(A, B, fixed=()):
    """A から B への、色を保つ全単射を全て返す。fixed は (x, y) の対で x→y を強制。"""
    n = len(A)
    assert len(B) == n
    f = [-1] * n
    used = [False] * n
    forced = dict(fixed)
    out = []
    def rec(x):
        if x == n:
            out.append(tuple(f)); return
        cand = [forced[x]] if x in forced else range(n)
        for y in cand:
            if used[y]: continue
            if x not in forced and y in forced.values(): continue
            ok = True
            for z in range(x):
                if B[y][f[z]] != A[x][z]:
                    ok = False; break
            if ok:
                f[x] = y; used[y] = True
                rec(x + 1)
                used[y] = False
    rec(0)
    return out

def embeddings(pattern, X):
    """pattern (k×k の色の行列) を X に色を保って埋め込む順序つき k 組を全て返す。"""
    k = len(pattern); n = len(X)
    out = []
    w = []
    def rec():
        a = len(w)
        if a == k:
            out.append(tuple(w)); return
        for b in range(n):
            if b in w: continue
            if all(X[b][w[z]] == pattern[a][z] for z in range(a)):
                w.append(b); rec(); w.pop()
    rec()
    return out

def sub(M, idx):
    return tuple(tuple(M[a][b] for b in idx) for a in idx)

def triangle_free(M):
    n = len(M)
    for i, j, k in combinations(range(n), 3):
        if M[i][j] == M[i][k] == M[j][k]:
            return False
    return True
