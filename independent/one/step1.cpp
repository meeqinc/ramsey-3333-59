// one, step 1. (Comments are in Japanese; see README.md.)
// 「15行の形」（¬FifteenRows）。
// 「例外つきの局所の定理.md」の2節・4節の文章だけから書いた実装（ほかの実装は読んでいない）。
// 表の読み込みと埋め込みの判定は、ほかの自作プログラムと同じ書き方。
//
// 頂点：X の頂点0が h。残り 1..15 に「行」（Y の14頂点への色）を置く。
//   行の条件 R1（色0がちょうど5個、その間に色0なし）、R2、R3。2行の条件 P1、P2。
//   x を中心とする条件（LIST を与えたとき）：行を置いた x（1..15）について、c=1,2,3 のそれぞれで、
//     Q_c(x)（X の中で x と色 c の5頂点。頂点0も入る）と S_c(x)（x の行で色 c の相手）が、一覧の表に埋め込めること。
//     行が決まっていない頂点と Y の間は「どの色でもよい」。落ちた x は例外。例外が maxExc を超えたら枝を捨てる。
//   列の個数の条件（F4, F6）と y を中心とする条件は使わない。
// MODE:
//   free … h の行は決めない（頂点0と Y の間は未定）
//   h5   … h に、色0が5個の行（ほかの頂点と同じ行の集合）を置く
//   h4   … h に、色0が4個の行（4点の間に色0がなく、色2の辺が道、色3の辺も道）を置く。R2, R3, P1, P2 は h にも課す
//
// 使い方: d1 XFILE Y14FILE 番号 MODE LIST(-|ALL|ファイル) maxExc 秒 [nosym] [nolook]
// 出力（1行、タブ区切り）: 番号 MODE LIST 判定(FEAS|INFEAS|TIMEOUT) rows5 rows4 節点 検査数 秒 解（16行。未定の行は -）例外の頂点
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <cstdint>
#include <vector>
#include <string>
#include <array>
#include <algorithm>
#include <fstream>
#include <sstream>
#include <iostream>
#include <set>
#include <map>
#include <unordered_map>
#include <chrono>
using namespace std;

static const int NX = 16, NY = 14;
static int XT[NX][NX];   // X の中の色 1,2,3
static int YT[NY][NY];   // Y の中の色 0,2,3

struct Tab { int n; uint32_t nb[16][4]; };
static const int MAXM = 32;
struct Cfg { int n; int cm[MAXM][MAXM]; };   // -1 は「どの色でもよい」

static long long embCalls = 0;
static bool embRec(const Tab &T, const Cfg &C, int i, int *pos, uint32_t used) {
  if (i == C.n) return true;
  uint32_t cand = ((1u << T.n) - 1) & ~used;
  for (int j = 0; j < i && cand; j++) {
    int k = C.cm[i][j];
    if (k >= 0) cand &= T.nb[pos[j]][k];
  }
  while (cand) {
    int p = __builtin_ctz(cand);
    cand &= cand - 1;
    pos[i] = p;
    if (embRec(T, C, i + 1, pos, used | (1u << p))) return true;
  }
  return false;
}
static bool embedsAny(const vector<Tab> &Ts, const Cfg &C) {
  embCalls++;
  int pos[MAXM];
  for (const Tab &T : Ts) {
    if (C.n > T.n) continue;
    if (embRec(T, C, 0, pos, 0)) return true;
  }
  return false;
}
static vector<Tab> UT;        // U と T（色 1,2,3）
static vector<Tab> K14[4];    // 中心の色 c ごとの、色名を付け替えた一覧

static vector<vector<int>> load16(const char *path) {
  ifstream f(path);
  if (!f) { fprintf(stderr, "cannot open %s\n", path); exit(2); }
  vector<vector<int>> M;
  string s;
  while (f >> s) {
    if ((int)s.size() != 16) { fprintf(stderr, "bad 16-table line\n"); exit(2); }
    vector<int> r(16);
    for (int j = 0; j < 16; j++) r[j] = (s[j] == '3') ? 0 : (s[j] - '0' + 1);
    M.push_back(r);
  }
  if (M.size() != 16) { fprintf(stderr, "bad 16-table\n"); exit(2); }
  for (int i = 0; i < 16; i++) for (int j = 0; j < 16; j++) {
    if (i == j) continue;
    if (M[i][j] < 1 || M[i][j] > 3 || M[i][j] != M[j][i]) { fprintf(stderr, "bad 16-table entry\n"); exit(2); }
  }
  return M;
}
static Tab tab16(const vector<vector<int>> &M) {
  Tab t; t.n = 16; memset(t.nb, 0, sizeof t.nb);
  for (int i = 0; i < 16; i++) for (int j = 0; j < 16; j++) if (i != j) t.nb[i][M[i][j]] |= 1u << j;
  return t;
}
static vector<string> load14(const char *path) {
  ifstream f(path);
  if (!f) { fprintf(stderr, "cannot open %s\n", path); exit(2); }
  vector<string> out;
  string line;
  while (getline(f, line)) {
    while (!line.empty() && (line.back() == '\n' || line.back() == '\r' || line.back() == ' ')) line.pop_back();
    if (line.empty()) continue;
    if (line.size() < 91) { fprintf(stderr, "short line\n"); exit(2); }
    string s = line.substr(line.size() - 91);
    for (char ch : s) if (ch < '0' || ch > '2') { fprintf(stderr, "bad char\n"); exit(2); }
    out.push_back(s);
  }
  return out;
}
static void tri14(const string &s, int col[NY][NY], const int mp[3]) {
  int idx = 0;
  for (int i = 0; i < NY; i++) col[i][i] = -1;
  for (int i = 1; i < NY; i++) for (int j = 0; j < i; j++) {
    int c = mp[s[idx++] - '0'];
    col[i][j] = col[j][i] = c;
  }
}
static Tab tab14(const string &s, const int mp[3]) {
  int col[NY][NY];
  tri14(s, col, mp);
  Tab t; t.n = 14; memset(t.nb, 0, sizeof t.nb);
  for (int i = 0; i < NY; i++) for (int j = 0; j < NY; j++) if (i != j) t.nb[i][col[i][j]] |= 1u << j;
  return t;
}
static double now() {
  using namespace chrono;
  return duration<double>(steady_clock::now().time_since_epoch()).count();
}

// ---------- 行の候補 ----------
static vector<array<int, NY>> ROWS;   // 先に色0が5個の行、その後に（h4 のときだけ）4個の行
static int N5 = 0, N4 = 0;
static vector<int> AY[NY];            // A_y
static vector<int> ALLOWED[NY];       // R3 で許される並び
static vector<int> ALIDX[NY];
static inline int patAt(int p, int i) { for (int t = 0; t < i; t++) p /= 3; return p % 3 + 1; }
static int patOfRow(const array<int, NY> &r, int y) {
  int p = 0, mul = 1;
  for (int z : AY[y]) { p += (r[z] - 1) * mul; mul *= 3; }
  return p;
}
static void enumRows(int nz) {
  for (uint32_t zm = 0; zm < (1u << NY); zm++) {
    if (__builtin_popcount(zm) != nz) continue;
    bool ok = true;
    for (int y = 0; y < NY && ok; y++) if (zm >> y & 1) for (int z = y + 1; z < NY; z++) if ((zm >> z & 1) && YT[y][z] == 0) { ok = false; break; }
    if (!ok) continue;                                   // 色0の相手の間に色0の辺がない
    if (nz == 4) {
      // 五角形から1点を除いた形：色2の辺が道（次数 1,1,2,2）、色3の辺も道
      for (int k = 2; k <= 3 && ok; k++) {
        int degs[4], n = 0;
        for (int y = 0; y < NY; y++) if (zm >> y & 1) {
          int dgr = 0;
          for (int z = 0; z < NY; z++) if (z != y && (zm >> z & 1) && YT[y][z] == k) dgr++;
          degs[n++] = dgr;
        }
        sort(degs, degs + 4);
        if (!(degs[0] == 1 && degs[1] == 1 && degs[2] == 2 && degs[3] == 2)) ok = false;
      }
      if (!ok) continue;
    }
    vector<int> rest;
    for (int y = 0; y < NY; y++) if (!(zm >> y & 1)) rest.push_back(y);
    int nr = rest.size();
    array<int, NY> cur;
    for (int y = 0; y < NY; y++) cur[y] = 0;
    int st[NY]; int d = 0; st[0] = 0;
    while (d >= 0) {
      if (d == nr) {
        bool good = true;
        for (int y = 0; y < NY && good; y++) if (zm >> y & 1) { if (ALIDX[y][patOfRow(cur, y)] < 0) good = false; }   // R3
        if (good) ROWS.push_back(cur);
        d--; continue;
      }
      int y = rest[d];
      int k = ++st[d];
      if (k > 3) { cur[y] = 0; d--; continue; }
      bool fine = true;
      if (k >= 2) for (int e = 0; e < d; e++) { int z = rest[e]; if (cur[z] == k && YT[y][z] == k) { fine = false; break; } }   // R2
      if (!fine) continue;
      cur[y] = k;
      d++; if (d < nr) st[d] = 0;
    }
  }
}
static void prepare(bool with4) {
  for (int y = 0; y < NY; y++) {
    AY[y].clear(); ALLOWED[y].clear(); ALIDX[y].clear();
    for (int z = 0; z < NY; z++) if (z != y && YT[y][z] == 0) AY[y].push_back(z);
    int a = AY[y].size();
    int np = 1; for (int i = 0; i < a; i++) np *= 3;
    ALIDX[y].assign(np, -1);
    Cfg C;
    for (int i = 0; i < a; i++) for (int j = 0; j < a; j++) C.cm[i][j] = (i == j) ? -1 : YT[AY[y][i]][AY[y][j]];
    for (int p = 0; p < np; p++) {
      C.n = a + 1;
      for (int i = 0; i < a; i++) C.cm[a][i] = C.cm[i][a] = patAt(p, i);
      C.cm[a][a] = -1;
      if (embedsAny(UT, C)) { ALIDX[y][p] = ALLOWED[y].size(); ALLOWED[y].push_back(p); }   // R3
    }
  }
  ROWS.clear();
  enumRows(5);
  N5 = ROWS.size();
  if (with4) enumRows(4);
  N4 = (int)ROWS.size() - N5;
}

// ---------- 探索 ----------
static int rowG[NX][NY];      // 解の検査用（-1 は未定）
struct Search {
  int R = 0, W = 0;
  vector<uint64_t> compat[4];
  vector<uint64_t> m5, m4, okmask;
  bool active[NX]; int nActive = 0;
  int arow[NX]; bool asg[NX];
  vector<uint64_t> cand;
  long long nodes = 0;
  double deadline = 1e300; bool timedout = false, stop = false, found = false;
  // x を中心とする条件
  bool useXC = false, lookahead = true; int maxExc = 4; bool exc[NX]; int nexc = 0;
  long long tests = 0, lookups = 0;
  unordered_map<string, bool> cache;
  vector<int> QX[NX][4];
  // 対称性（頂点0を止める X の自己同型と、Y の自己同型）
  bool sym = true;
  vector<array<int, NX>> stab0;
  vector<vector<int>> rowImg;
  int nAutX = 0, nAutY = 0;
  string solution; vector<int> solExc;

  uint64_t *C(int d, int x) { return &cand[((size_t)d * NX + x) * W]; }
  bool any(const uint64_t *a, const uint64_t *b) const { for (int w = 0; w < W; w++) if (a[w] & b[w]) return true; return false; }

  void build(const string &mode) {
    R = ROWS.size(); W = (R + 63) / 64; if (W == 0) W = 1;
    vector<uint64_t> colmask[NY][4];
    for (int y = 0; y < NY; y++) for (int k = 0; k < 4; k++) {
      colmask[y][k].assign(W, 0);
      for (int r = 0; r < R; r++) if (ROWS[r][y] == k) colmask[y][k][r >> 6] |= 1ULL << (r & 63);
    }
    vector<vector<uint64_t>> bad[NY][4];
    for (int y = 0; y < NY; y++) {
      int a = AY[y].size(), na = ALLOWED[y].size();
      if (a == 0) continue;
      vector<vector<uint64_t>> pm(na, vector<uint64_t>(W, 0));
      for (int r = 0; r < R; r++) if (ROWS[r][y] == 0) pm[ALIDX[y][patOfRow(ROWS[r], y)]][r >> 6] |= 1ULL << (r & 63);
      Cfg Cf;
      for (int i = 0; i < a; i++) for (int j = 0; j < a; j++) Cf.cm[i][j] = (i == j) ? -1 : YT[AY[y][i]][AY[y][j]];
      for (int m = 1; m <= 3; m++) {
        bad[y][m].assign(na, vector<uint64_t>(W, 0));
        for (int i1 = 0; i1 < na; i1++) for (int i2 = 0; i2 < na; i2++) {
          int p1 = ALLOWED[y][i1], p2 = ALLOWED[y][i2];
          Cf.n = a + 2;
          for (int i = 0; i < a; i++) { Cf.cm[a][i] = Cf.cm[i][a] = patAt(p1, i); Cf.cm[a + 1][i] = Cf.cm[i][a + 1] = patAt(p2, i); }
          Cf.cm[a][a] = Cf.cm[a + 1][a + 1] = -1;
          Cf.cm[a][a + 1] = Cf.cm[a + 1][a] = m;
          if (!embedsAny(UT, Cf)) for (int w = 0; w < W; w++) bad[y][m][i1][w] |= pm[i2][w];   // P2
        }
      }
    }
    for (int m = 1; m <= 3; m++) {
      compat[m].assign((size_t)R * W, 0);
      for (int r = 0; r < R; r++) {
        uint64_t *b = &compat[m][(size_t)r * W];
        for (int q = 0; q < R; q++) b[q >> 6] |= 1ULL << (q & 63);
        for (int y = 0; y < NY; y++) {
          int k = ROWS[r][y];
          if (k == m) for (int w = 0; w < W; w++) b[w] &= ~colmask[y][m][w];            // P1
          if (k == 0 && !AY[y].empty()) {
            int i1 = ALIDX[y][patOfRow(ROWS[r], y)];
            for (int w = 0; w < W; w++) b[w] &= ~bad[y][m][i1][w];
          }
        }
      }
    }
    m5.assign(W, 0); m4.assign(W, 0);
    for (int r = 0; r < R; r++) (r < N5 ? m5 : m4)[r >> 6] |= 1ULL << (r & 63);
    cand.assign((size_t)(NX + 1) * NX * W, 0);
    nActive = 0;
    for (int x = 0; x < NX; x++) {
      asg[x] = false; arow[x] = -1; exc[x] = false;
      active[x] = (x != 0) || mode != "free";
      if (!active[x]) continue;
      nActive++;
      const vector<uint64_t> &src = (x == 0 && mode == "h4") ? m4 : m5;
      for (int w = 0; w < W; w++) C(0, x)[w] = src[w];
    }
    for (int x = 0; x < NX; x++) for (int c = 1; c <= 3; c++) {
      QX[x][c].clear();
      for (int w = 0; w < NX; w++) if (w != x && XT[x][w] == c) QX[x][c].push_back(w);
      if (QX[x][c].size() != 5) { fprintf(stderr, "Q size\n"); exit(3); }
      for (int a : QX[x][c]) {
        int cntc[4] = {0, 0, 0, 0};
        for (int b : QX[x][c]) if (a != b) cntc[XT[a][b]]++;
        for (int k = 1; k <= 3; k++) if (cntc[k] != (k == c ? 0 : 2)) { fprintf(stderr, "not a pentagon\n"); exit(3); }
      }
    }
  }
  void symInit() {
    // 頂点0を止める X の自己同型。あわせて、X が頂点推移的であること（K3）も確かめる
    {
      int f[NX]; bool used[NX]; bool reach[NX];
      for (int i = 0; i < NX; i++) { used[i] = false; reach[i] = false; }
      long long cntA = 0;
      struct RX { static void go(int i, int *f, bool *used, bool *reach, long long &cntA, vector<array<int, NX>> &st) {
        if (i == NX) {
          cntA++; reach[f[0]] = true;
          if (f[0] == 0) { array<int, NX> a; for (int t = 0; t < NX; t++) a[t] = f[t]; st.push_back(a); }
          return;
        }
        for (int p = 0; p < NX; p++) if (!used[p]) {
          bool ok = true;
          for (int j = 0; j < i && ok; j++) if (XT[i][j] != XT[p][f[j]]) ok = false;
          if (!ok) continue;
          f[i] = p; used[p] = true; go(i + 1, f, used, reach, cntA, st); used[p] = false;
        }
      } };
      RX::go(0, f, used, reach, cntA, stab0);
      nAutX = (int)cntA;
      for (int v = 0; v < NX; v++) if (!reach[v]) { fprintf(stderr, "X is not vertex-transitive\n"); exit(3); }
    }
    map<array<int, NY>, int> index;
    for (int r = 0; r < R; r++) index[ROWS[r]] = r;
    vector<array<int, NY>> auts;
    {
      array<int, NY> f; bool used[NY];
      for (int i = 0; i < NY; i++) used[i] = false;
      struct RY { static void go(int i, array<int, NY> &f, bool *used, vector<array<int, NY>> &auts) {
        if (i == NY) { auts.push_back(f); return; }
        for (int p = 0; p < NY; p++) if (!used[p]) {
          bool ok = true;
          for (int j = 0; j < i && ok; j++) if (YT[i][j] != YT[p][f[j]]) ok = false;
          if (!ok) continue;
          f[i] = p; used[p] = true; go(i + 1, f, used, auts); used[p] = false;
        }
      } };
      RY::go(0, f, used, auts);
    }
    nAutY = auts.size();
    rowImg.clear();
    for (auto &g : auts) {
      vector<int> img(R);
      for (int r = 0; r < R; r++) {
        array<int, NY> q;
        for (int y = 0; y < NY; y++) q[g[y]] = ROWS[r][y];
        auto it = index.find(q);
        if (it == index.end()) { fprintf(stderr, "row set is not closed under Aut(Y)\n"); exit(3); }
        if ((it->second < N5) != (r < N5)) { fprintf(stderr, "row type changed\n"); exit(3); }
        img[r] = it->second;
      }
      rowImg.push_back(img);
    }
  }
  // 見えている部分の埋め込み。mem の頂点（0..15 = X、16..29 = Y）を、色がたくさん決まっている順に並べる
  bool run(int c, const vector<int> &mem) {
    tests++;
    int n = mem.size();
    auto col = [&](int a, int b) -> int {
      if (a > b) swap(a, b);
      if (b < 16) return XT[a][b];
      if (a < 16) return asg[a] ? ROWS[arow[a]][b - 16] : -1;
      return YT[a - 16][b - 16];
    };
    vector<int> ord; vector<bool> used(n, false);
    for (int step = 0; step < n; step++) {
      int best = -1, bs = -1;
      for (int i = 0; i < n; i++) if (!used[i]) {
        int s = 0;
        if (step == 0) { for (int j = 0; j < n; j++) if (j != i && col(mem[i], mem[j]) >= 0) s++; }
        else { for (int j : ord) if (col(mem[i], mem[j]) >= 0) s++; }
        if (s > bs) { bs = s; best = i; }
      }
      used[best] = true; ord.push_back(best);
    }
    Cfg Cf; Cf.n = n;
    for (int i = 0; i < n; i++) for (int j = 0; j < n; j++) Cf.cm[i][j] = (i == j) ? -1 : col(mem[ord[i]], mem[ord[j]]);
    return embedsAny(K14[c], Cf);
  }
  bool testX(int xc, int c) {
    const array<int, NY> &rr = ROWS[arow[xc]];
    vector<int> Sy;
    for (int y = 0; y < NY; y++) if (rr[y] == c) Sy.push_back(y);
    string key;
    key.push_back((char)xc); key.push_back((char)c);
    key.push_back((char)(arow[xc] & 255)); key.push_back((char)(arow[xc] >> 8));
    for (int p : QX[xc][c]) {
      uint32_t pat = 0;
      if (asg[p]) { pat = 1; for (int y : Sy) pat = pat * 4 + ROWS[arow[p]][y]; }
      for (int b = 0; b < 4; b++) key.push_back((char)(pat >> (8 * b) & 255));
    }
    lookups++;
    auto it = cache.find(key);
    if (it != cache.end()) return it->second;
    vector<int> mem;
    for (int y : Sy) mem.push_back(16 + y);
    for (int p : QX[xc][c]) mem.push_back(p);
    bool res = run(c, mem);
    cache.emplace(key, res);
    return res;
  }
  // 行だけで決まる検査（Q と S の間を全部「未定」にした形）。どの頂点に置いても同じ結果
  void buildOkmask() {
    okmask.assign(W, 0);
    for (int r = 0; r < N5; r++) {
      asg[1] = true; arow[1] = r;
      bool ok = true;
      for (int c = 1; c <= 3 && ok; c++) ok = testX(1, c);
      asg[1] = false; arow[1] = -1;
      if (ok) okmask[r >> 6] |= 1ULL << (r & 63);
    }
  }
  // x の行を決めた直後。例外を数え、多すぎれば false。newly に、ここで新しく例外になった頂点を入れる
  bool xcCheck(int x, int d1, vector<int> &newly) {
    auto flag = [&](int z) { exc[z] = true; nexc++; newly.push_back(z); };
    if (x != 0 && !exc[x]) { for (int c = 1; c <= 3; c++) if (!testX(x, c)) { flag(x); break; } }
    for (int z = 1; z < NX; z++) if (z != x && asg[z] && !exc[z]) { if (!testX(z, XT[x][z])) flag(z); }
    if (nexc > maxExc) return false;
    if (lookahead) {
      int forced = 0; bool isForced[NX];
      for (int z = 1; z < NX; z++) { isForced[z] = false; if (!asg[z]) { if (!any(C(d1, z), okmask.data())) { isForced[z] = true; forced++; } } }
      if (nexc + forced > maxExc) return false;
      if (nexc + forced == maxExc) for (int z = 1; z < NX; z++) if (!asg[z] && !isForced[z]) { uint64_t *p = C(d1, z); for (int w = 0; w < W; w++) p[w] &= okmask[w]; }
    }
    return true;
  }
  void leaf();
  void rec(int d) {
    if (stop) return;
    if (d == nActive) { leaf(); return; }
    int bx = -1, bc = 1 << 30;
    if (d == 0 && active[0]) bx = 0;       // h に行を置くときは、h を最初に決める
    else for (int x = 0; x < NX; x++) if (active[x] && !asg[x]) {
      int c = 0; const uint64_t *p = C(d, x);
      for (int w = 0; w < W; w++) c += __builtin_popcountll(p[w]);
      if (c < bc) { bc = c; bx = x; }
    }
    if (bc == 0) return;
    int x = bx;
    asg[x] = true;
    vector<int> newly;
    for (int w = 0; w < W && !stop; w++) {
      uint64_t bits = C(d, x)[w];
      while (bits && !stop) {
        int b = __builtin_ctzll(bits);
        bits &= bits - 1;
        if (!(C(d, x)[w] >> b & 1)) continue;         // 根では、対称性で消した行を読み直す
        int r = (w << 6) + b;
        nodes++;
        if ((nodes & 4095) == 0 && now() > deadline) { timedout = true; stop = true; break; }
        arow[x] = r;
        bool ok = true;
        for (int z = 0; z < NX && ok; z++) if (active[z] && !asg[z]) {
          const uint64_t *src = C(d, z), *cm = &compat[XT[x][z]][(size_t)r * W];
          uint64_t *dst = C(d + 1, z);
          uint64_t acc = 0;
          for (int q = 0; q < W; q++) { dst[q] = src[q] & cm[q]; acc |= dst[q]; }
          if (!acc) ok = false;
        }
        newly.clear();
        if (ok && useXC) ok = xcCheck(x, d + 1, newly);
        if (ok) rec(d + 1);
        for (int z : newly) { exc[z] = false; nexc--; }
        if (d == 0 && sym && !stop) {
          // (x, r) に解がなければ、頂点0を止める自己同型 φ と Y の自己同型 g について、(φ(x), g(r)) にも解がない
          for (auto &phi : stab0) for (auto &img : rowImg) {
            int z = phi[x], q = img[r];
            C(0, z)[q >> 6] &= ~(1ULL << (q & 63));
          }
        }
      }
    }
    asg[x] = false; arow[x] = -1;
  }
};
// 葉：全部の行が決まった。別の書き方（頂点の並べ方を変えない素直な組み立て）で例外を数え直す
void Search::leaf() {
  for (int x = 0; x < NX; x++) for (int y = 0; y < NY; y++) rowG[x][y] = asg[x] ? ROWS[arow[x]][y] : -1;
  vector<int> ex;
  if (useXC) {
    for (int x = 1; x < NX; x++) {
      bool fail = false;
      for (int c = 1; c <= 3 && !fail; c++) {
        vector<int> mem;
        for (int w = 0; w < NX; w++) if (w != x && XT[x][w] == c) mem.push_back(w);
        for (int y = 0; y < NY; y++) if (rowG[x][y] == c) mem.push_back(16 + y);
        Cfg Cf; Cf.n = mem.size();
        for (int i = 0; i < Cf.n; i++) for (int j = 0; j < Cf.n; j++) {
          int a = mem[i], b = mem[j];
          if (i == j) { Cf.cm[i][j] = -1; continue; }
          if (a > b) swap(a, b);
          if (b < 16) Cf.cm[i][j] = XT[a][b];
          else if (a < 16) Cf.cm[i][j] = rowG[a][b - 16];      // 未定（h）は -1
          else Cf.cm[i][j] = YT[a - 16][b - 16];
        }
        if (!embedsAny(K14[c], Cf)) fail = true;
      }
      if (fail) ex.push_back(x);
      if (fail != exc[x]) { fprintf(stderr, "INTERNAL: exception flag mismatch at leaf (x=%d)\n", x); exit(4); }
    }
    if ((int)ex.size() > maxExc) { fprintf(stderr, "INTERNAL: too many exceptions at leaf\n"); exit(4); }
  }
  found = true; stop = true;
  solution.clear();
  for (int x = 0; x < NX; x++) for (int y = 0; y < NY; y++) solution += rowG[x][y] < 0 ? '-' : char('0' + rowG[x][y]);
  solExc = ex;
}

int main(int argc, char **argv) {
  if (argc < 8) { fprintf(stderr, "usage: d1 XFILE Y14FILE idx MODE LIST maxExc sec [nosym] [nolook]\n"); return 2; }
  auto XM = load16(argv[1]);
  for (int i = 0; i < 16; i++) for (int j = 0; j < 16; j++) XT[i][j] = XM[i][j];
  {
    string dir = argv[1];
    size_t p = dir.find_last_of('/');
    dir = (p == string::npos) ? string(".") : dir.substr(0, p);
    UT.push_back(tab16(load16((dir + "/U.txt").c_str())));
    UT.push_back(tab16(load16((dir + "/T.txt").c_str())));
  }
  vector<string> all14 = load14(argv[2]);
  int idx = atoi(argv[3]);
  if (idx < 0 || idx >= (int)all14.size()) { fprintf(stderr, "bad idx\n"); return 2; }
  string mode = argv[4], listarg = argv[5];
  if (mode != "free" && mode != "h5" && mode != "h4") { fprintf(stderr, "bad mode\n"); return 2; }
  const int mpY[3] = {0, 2, 3};
  tri14(all14[idx], YT, mpY);
  double t0 = now();
  prepare(mode == "h4");
  Search S;
  S.build(mode);
  S.maxExc = atoi(argv[6]);
  double lim = atof(argv[7]);
  for (int i = 8; i < argc; i++) {
    string a = argv[i];
    if (a == "nosym") S.sym = false;
    else if (a == "nolook") S.lookahead = false;
  }
  if (listarg != "-") {
    vector<int> lst;
    if (listarg == "ALL") { for (int i = 0; i < (int)all14.size(); i++) lst.push_back(i); }
    else {
      ifstream lf(listarg);
      if (!lf) { fprintf(stderr, "cannot open list\n"); return 2; }
      int q;
      while (lf >> q) lst.push_back(q);
    }
    // 色名の付け替え：表の文字 0,1,2 は表の色 0,2,3。c=1 はそのまま、c=2 は表の色2を色1に、c=3 は表の色3を色1に読む
    const int mpc[4][3] = {{0, 0, 0}, {0, 2, 3}, {0, 1, 3}, {0, 2, 1}};
    for (int c = 1; c <= 3; c++) for (int q : lst) K14[c].push_back(tab14(all14[q], mpc[c]));
    S.useXC = true;
    S.buildOkmask();
  }
  if (S.sym) S.symInit();
  S.deadline = now() + lim;
  S.rec(0);
  const char *verdict = S.found ? "FEAS" : S.timedout ? "TIMEOUT" : "INFEAS";
  string ex;
  for (int z : S.solExc) { if (!ex.empty()) ex += ","; ex += to_string(z); }
  printf("%d\t%s\t%s\t%s\t%d\t%d\t%lld\t%lld\t%.2f\t%s\t%s\n", idx, mode.c_str(), listarg.c_str(), verdict, N5, N4, S.nodes, S.tests, now() - t0, S.solution.c_str(), ex.c_str());
  return 0;
}
