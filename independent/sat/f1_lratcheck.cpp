// Checker for textual LRAT proofs. It does not call a solver. (Comments below are in Japanese.)
// 自作()。文字形式の LRAT を確かめる小さな検査器。ソルバーは呼ばない。
// 追加行ごとに、節の全リテラルを偽と置き、指定された先行節を順に読む。各節は「偽でないリテラルが高々一つ」でなければならず、
// 一つなら強制、零なら矛盾。矛盾に達しない行、負の参照、未登録・削除済みの節への参照、真のリテラルを含む参照は不合格。最後に空節が必要。
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <vector>
#include <unordered_map>
#include <string>
#include <sstream>
#include <iostream>
#include <fstream>
using namespace std;
int main(int argc, char **argv) {
    if (argc < 3) return 2;
    ifstream cnf(argv[1]); string line; long nv = 0, nc = 0; unordered_map<long, vector<int>> db; long id = 0;
    while (getline(cnf, line)) { if (line.empty() || line[0] == 'c') continue; if (line[0] == 'p') { sscanf(line.c_str(), "p cnf %ld %ld", &nv, &nc); continue; }
        istringstream is(line); vector<int> c; int x; while (is >> x && x) c.push_back(x); db[++id] = c; }
    if (id != nc) { printf("FAIL clause count\n"); return 1; }
    vector<signed char> val(nv + 2000000, 0); vector<int> trail; long added = 0, deleted = 0; bool empty = false;
    FILE *fp = fopen(argv[2], "r"); if (!fp) return 2;
    vector<long> nums; char *buf = nullptr; size_t cap = 0; ssize_t len;
    while ((len = getline(&buf, &cap, fp)) > 0) {
        nums.clear(); char *p = buf; bool del = false; long cid = strtol(p, &p, 10);
        while (*p == ' ') p++;
        if (*p == 'd') { del = true; p++; }
        for (;;) { char *q; long v = strtol(p, &q, 10); if (q == p) break; nums.push_back(v); p = q; }
        if (del) { for (long v : nums) if (v) { if (!db.erase(v)) { printf("FAIL delete of unknown clause %ld\n", v); return 1; } deleted++; } continue; }
        size_t k = 0; vector<int> C; while (k < nums.size() && nums[k]) C.push_back((int)nums[k++]);
        if (k >= nums.size()) { printf("FAIL malformed line\n"); return 1; } k++;
        if (db.count(cid)) { printf("FAIL id reused %ld\n", cid); return 1; }
        bool conflict = false;
        for (int x : C) { int a = abs(x); if ((size_t)a >= val.size()) { printf("FAIL variable range\n"); return 1; } signed char want = x > 0 ? -1 : 1; if (val[a] == -want) conflict = true; else if (!val[a]) { val[a] = want; trail.push_back(a); } }
        for (; k < nums.size() && nums[k]; k++) { long h = nums[k]; if (conflict) { printf("FAIL hint after conflict at %ld\n", cid); return 1; }
            if (h <= 0) { printf("FAIL non-positive hint at %ld\n", cid); return 1; }
            auto it = db.find(h); if (it == db.end()) { printf("FAIL unknown hint %ld at %ld\n", h, cid); return 1; }
            int unit = 0, cnt = 0; for (int x : it->second) { signed char v = val[abs(x)]; if (!v) { cnt++; unit = x; } else if ((v > 0) == (x > 0)) { printf("FAIL satisfied hint %ld at %ld\n", h, cid); return 1; } }
            if (cnt == 0) conflict = true; else if (cnt == 1) { val[abs(unit)] = unit > 0 ? 1 : -1; trail.push_back(abs(unit)); } else { printf("FAIL non-unit hint %ld at %ld\n", h, cid); return 1; } }
        if (!conflict) { printf("FAIL no conflict at %ld\n", cid); return 1; }
        for (int a : trail) val[a] = 0; trail.clear(); added++;
        if (C.empty()) { empty = true; break; }
        db[cid] = C;
    }
    if (!empty) { printf("FAIL no empty clause\n"); return 1; }
    printf("PASS original %ld added %ld deleted %ld\n", nc, added, deleted); return 0;
}
