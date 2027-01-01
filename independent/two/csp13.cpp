// (Comments are in Japanese; see README.md.)
// AllSolo の局所問題（31頂点）を行の組合せとして解く。第3版：2段目の条件つき。
//   csp3 <Xの表> <14頂点の一覧> <表の番号> <制限秒> <残った表の番号を並べたファイル|-> [全解を数えるなら1]
// 【csp8 で追加】FREE2=1：X の2頂点 h1,h2 を空け、残り14頂点に色0が5個の行を置く（0の総数がちょうど78の場合）。
//   h1,h2 は例外（B）に数える。X の自己同型で (h1,h2) の組を束ねる。14行がそろったら、h1,h2 に色0が4個（4点の道）の行を入れて、
//   2行の条件、各列の条件（checkY）、例外の人数（WILDMAX、h1,h2 を含む）を確かめる。NOFILL=1 なら入れ直しをせず、14行の並びを解と数える。
// 【csp13 で追加】H4=1（FREE2）：空けた2人 h1,h2 に入れる4個の行の候補を、行を置くたびに2行の条件で絞る。どちらかの候補がなくなったら枝を切る。
//   14行がそろったあとの入れ直しは、残った候補だけで行う（条件は前の版と同じ）。
// 【csp12 で追加】SYM=1（FREE0・FREE2）：X の自己同型のうち空けた頂点の集合を保つものと、Y の自己同型で、最初の行を束ねる。
//   最初の頂点 x0 の軌道を O とする。O の人の行すべてについて「Y の自己同型で動かした番号の最小」を比べ、x0 のものが最小としてよい。
//   よって x0 の行は自分の軌道の最小番号のものだけ、O のほかの人の行は、軌道の最小番号が x0 の番号以上のものだけを調べる。
// 【csp10 で追加】COL=1：行を置くたびに、色0を置いた列 y で、W_y と、y に色0を置いた行の全員が、U か T に同時に入るかを確かめる（3行以上のとき）。
// 1段目（csp_v1 と同じ）：R1 R2 R3 P1 P2。
// 2段目（残った表のファイルを与えたとき）：どの頂点 v でも、色 c（1,2,3）の近傍 N_c(v) は「残った表」を
//   色名だけ付け替えたもの。31頂点の中で見えている部分はその一部になる。
//   R4: x の行の色 c の相手の集合 S は、残った表に、ある五角形（色0の辺のない5点）と交わらない形で入る
//   P3: X の中の色が c の2頂点 x,x' について、S∪{x'} が残った表に入り、x' の像は S の像と交わらない五角形の上
//   R5: y∈Y と色 c∈{2,3} について、x–y が色 c なら、{x}∪D が残った表に入る（D は Y の中の y の色 c の近傍）
//   P4: x,x' がともに y へ色 c なら、{x,x'}∪D が残った表に入る
#include <cstdio>
#include <cstdlib>
#include <climits>
#include <string>
#include <vector>
#include <unordered_map>
#include <string>
#include <array>
#include <map>
#include <set>
#include <fstream>
#include <functional>
#include <unordered_set>
#include <chrono>
using namespace std;
typedef unsigned long long u64;
static int TU[16][16], TT[16][16], A[16][16], B[14][14];
typedef array<array<signed char,14>,14> Tab;
static void readT(const char* fn, int T[16][16]){
    ifstream f(fn); string l; int i=0;
    while(getline(f,l)){ if(l.size()<16) continue; for(int j=0;j<16;j++) T[i][j]=(i==j)?-1:(l[j]-'0')+1; i++; if(i==16)break; }
    if(i!=16){ fprintf(stderr,"bad table %s\n",fn); exit(2);} }
static vector<vector<int>> embs(int T[16][16], const vector<int>& Ay){
    vector<vector<int>> res; vector<int> img;
    function<void(int)> rec=[&](int i){
        if(i==(int)Ay.size()){ res.push_back(img); return; }
        for(int p=0;p<16;p++){
            bool ok=true; for(int j=0;j<i&&ok;j++) if(img[j]==p || T[p][img[j]]!=B[Ay[i]][Ay[j]]) ok=false;
            if(ok){ img.push_back(p); rec(i+1); img.pop_back(); } } };
    rec(0); return res; }
// 各 y で、A_y∪C_y を U か T に同時に埋め込み、空いた席を「色2で辺なし」「色3で辺なし」に分けられるか
static bool checkY(const vector<array<signed char,14>>& R, const int* asg, const vector<vector<int>>& Ay, int y){
    vector<int> kind, id;
    for(int z:Ay[y]){ kind.push_back(0); id.push_back(z); }
    for(int x=0;x<16;x++) if(asg[x]>=0 && R[asg[x]][y]==0){ kind.push_back(1); id.push_back(x); }
    int nv=kind.size(); bool good=false;
    auto col=[&](int i,int j)->int{
        if(kind[i]==0&&kind[j]==0) return B[id[i]][id[j]];
        if(kind[i]==1&&kind[j]==1) return A[id[i]][id[j]];
        if(kind[i]==1) return R[asg[id[i]]][id[j]];
        return R[asg[id[j]]][id[i]]; };
    for(int t=0;t<2&&!good;t++){ int (*T)[16]= t?TT:TU; int img[16]; bool usedp[16]={0};
        function<bool(int)> rec=[&](int i)->bool{
            if(i==nv){ int fr[16],nf=0; for(int p=0;p<16;p++) if(!usedp[p]) fr[nf++]=p;
                for(int mask=0;mask<(1<<nf);mask++){ bool ok=true;
                    for(int a=0;a<nf&&ok;a++) for(int b=a+1;b<nf&&ok;b++){ bool ia=mask>>a&1, ib=mask>>b&1;
                        if(ia&&ib&&T[fr[a]][fr[b]]==2) ok=false; if(!ia&&!ib&&T[fr[a]][fr[b]]==3) ok=false; }
                    if(ok) return true; }
                return false; }
            for(int p=0;p<16;p++){ if(usedp[p]) continue; bool ok=true;
                for(int j=0;j<i&&ok;j++) if(T[p][img[j]]!=col(i,j)) ok=false;
                if(ok){ img[i]=p; usedp[p]=true; bool r=rec(i+1); usedp[p]=false; if(r) return true; } }
            return false; };
        good=rec(0); }
    return good; }
int main(int argc,char**argv){
    if(argc<6){ fprintf(stderr,"usage\n"); return 2; }
    readT("../tables/U.txt",TU); readT("../tables/T.txt",TT); readT(argv[1],A);
    int idx=atoi(argv[3]); double tl=atof(argv[4]); bool countAll=argc>6&&atoi(argv[6]);
    bool closeChk=getenv("CLOSE")!=nullptr, full=getenv("FULL")!=nullptr;
    // 14頂点の一覧（色 0,2,3）
    vector<Tab> ALLT;
    { ifstream f(argv[2]); string l; int mp[3]={0,2,3};
      while(getline(f,l)){ if(l.empty()) continue; string s=l.substr(l.find_last_of(' ')+1); Tab t; int p=0;
            for(int i=0;i<14;i++){ t[i][i]=-1; for(int j=0;j<i;j++){ t[i][j]=t[j][i]=mp[s[p]-'0']; p++; } } ALLT.push_back(t); } }
    if(idx<0||idx>=(int)ALLT.size()){ fprintf(stderr,"no such table\n"); return 2; }
    for(int i=0;i<14;i++) for(int j=0;j<14;j++) B[i][j]=ALLT[idx][i][j];
    // 残った表（色名を中心の色 c に合わせて付け替える）
    vector<Tab> SV[4]; vector<vector<int>> PEN[4];   // PEN[c][k] = 表 k の五角形（5点の集合を14ビットで）
    bool second=string(argv[5])!="-"; bool pre= second && getenv("NOPRE")==nullptr;
    if(second){ ifstream f(argv[5]); int k; vector<int> ids; while(f>>k) ids.push_back(k);
        for(int c=1;c<=3;c++) for(int k2:ids){ Tab t=ALLT[k2];
            for(int i=0;i<14;i++) for(int j=0;j<14;j++) if(i!=j){ int v=t[i][j];
                if(c==2){ if(v==2) v=1; }            // (0,2,3) → (0,1,3)
                if(c==3){ if(v==3) v=1; }            // (0,2,3) → (0,2,1)
                t[i][j]=v; }
            SV[c].push_back(t); vector<int> pens;
            for(int m=0;m<(1<<14);m++) if(__builtin_popcount(m)==5){ bool ind=true;
                for(int i=0;i<14&&ind;i++) if(m>>i&1) for(int j=i+1;j<14;j++) if((m>>j&1)&&t[i][j]==0){ ind=false; break; }
                if(ind) pens.push_back(m); }
            PEN[c].push_back(pens); } }
    // A_y と、U/T への埋め込みの表（1段目）
    vector<vector<int>> Ay(14); vector<vector<char>> S1(14); vector<unordered_set<u64>> S2(14);
    for(int y=0;y<14;y++){
        for(int z=0;z<14;z++) if(z!=y && B[y][z]==0) Ay[y].push_back(z);
        int a=Ay[y].size(); S1[y].assign(1<<(2*a),0);
        for(int t=0;t<2;t++){ int (*T)[16]= t?TT:TU;
            for(auto& img: embs(T,Ay[y])){
                int vec[16]; bool fr[16];
                for(int u=0;u<16;u++){ fr[u]=true; for(int p:img) if(p==u) fr[u]=false; int v=0; for(int k=0;k<a;k++) v|=(fr[u]? T[u][img[k]]:0)<<(2*k); vec[u]=v; }
                for(int u=0;u<16;u++) if(fr[u]){ S1[y][vec[u]]=1;
                    for(int w=0;w<16;w++) if(w!=u&&fr[w]) S2[y].insert(((u64)vec[u]<<12)|((u64)vec[w]<<2)|(u64)T[u][w]); } } } }
    // 2段目：y を中心とする表（R5・P4）。D[c][y] と、1頂点・2頂点の許される色の並び
    vector<int> Dm[4][14]; vector<char> W5[4][14]; unordered_set<u64> W5p[4][14];
    if(second) for(int c=2;c<=3;c++) for(int y=0;y<14;y++){
        vector<int>& D=Dm[c][y]; for(int z=0;z<14;z++) if(z!=y&&B[y][z]==c) D.push_back(z);
        int d=D.size(); W5[c][y].assign(1<<(2*d),0);
        for(size_t k=0;k<SV[c].size();k++){ const Tab& t=SV[c][k]; vector<int> img;
            function<void(int)> rec=[&](int i){
                if(i==d){ int vec[14]; bool fr[14];
                    for(int u=0;u<14;u++){ fr[u]=true; for(int p:img) if(p==u) fr[u]=false; int v=0; for(int q=0;q<d;q++) v|=(fr[u]? t[u][img[q]]:0)<<(2*q); vec[u]=v; }
                    for(int u=0;u<14;u++) if(fr[u]){ W5[c][y][vec[u]]=1;
                        for(int w=0;w<14;w++) if(w!=u&&fr[w]) W5p[c][y].insert(((u64)vec[u]<<12)|((u64)vec[w]<<2)|(u64)t[u][w]); }
                    return; }
                for(int p=0;p<14;p++){ bool ok=true; for(int j=0;j<i&&ok;j++) if(img[j]==p||t[p][img[j]]!=B[D[i]][D[j]]) ok=false;
                    if(ok){ img.push_back(p); rec(i+1); img.pop_back(); } } };
            rec(0); } }
    // 2段目：x を中心とする表（R4・P3）。集合 S ごとの、五角形の上の頂点から S への許される色の並び
    map<pair<int,int>, pair<bool,unordered_set<u64>>> W4;   // (c,S) → (R4 が成り立つか, 並びの集合)
    auto getW4=[&](int c,int S)->pair<bool,unordered_set<u64>>&{
        auto key=make_pair(c,S); auto it=W4.find(key); if(it!=W4.end()) return it->second;
        auto& ent=W4[key]; ent.first=false; vector<int> el; for(int y=0;y<14;y++) if(S>>y&1) el.push_back(y); int s=el.size();
        if(s==0){ ent.first=true; return ent; }
        for(size_t k=0;k<SV[c].size();k++){ const Tab& t=SV[c][k]; vector<int> img; int imask=0;
            function<void(int)> rec=[&](int i){
                if(i==s){ for(int pm:PEN[c][k]) if(!(pm&imask)){ ent.first=true;
                        for(int q=0;q<14;q++) if(pm>>q&1){ u64 v=0; for(int e=0;e<s;e++) v|=(u64)t[q][img[e]]<<(2*e); ent.second.insert(v); } }
                    return; }
                for(int p=0;p<14;p++){ if(imask>>p&1) continue; bool ok=true; for(int j=0;j<i&&ok;j++) if(t[p][img[j]]!=B[el[i]][el[j]]) ok=false;
                    if(ok){ img.push_back(p); imask|=1<<p; rec(i+1); imask&=~(1<<p); img.pop_back(); } } };
            rec(0); }
        return ent; };
    // 行
    vector<array<signed char,14>> R; long long rowsBefore=0;
    { vector<int> S(5);
      for(S[0]=0;S[0]<14;S[0]++)for(S[1]=S[0]+1;S[1]<14;S[1]++)for(S[2]=S[1]+1;S[2]<14;S[2]++)for(S[3]=S[2]+1;S[3]<14;S[3]++)for(S[4]=S[3]+1;S[4]<14;S[4]++){
        bool ind=true; for(int i=0;i<5&&ind;i++)for(int j=i+1;j<5;j++) if(B[S[i]][S[j]]==0){ind=false;break;}
        if(!ind) continue;
        int rest[9],nr=0; for(int v=0;v<14;v++){ bool in=false; for(int s:S) if(s==v) in=true; if(!in) rest[nr++]=v; }
        int f[9];
        function<void(int)> rec=[&](int i){
            if(i==9){ array<signed char,14> row; for(int s:S) row[s]=0; for(int k=0;k<9;k++) row[rest[k]]=f[k];
                for(int y:S){ int v=0; for(size_t k=0;k<Ay[y].size();k++) v|=row[Ay[y][k]]<<(2*k); if(!S1[y][v]) return; }
                rowsBefore++;
                if(pre){
                    for(int c=1;c<=3;c++){ int Sm=0; for(int y=0;y<14;y++) if(row[y]==c) Sm|=1<<y; if(!getW4(c,Sm).first) return; }          // R4
                    for(int y=0;y<14;y++){ int c=row[y]; if(c<2) continue; int v=0; for(size_t k=0;k<Dm[c][y].size();k++) v|=row[Dm[c][y][k]]<<(2*k);
                        if(!W5[c][y][v]) return; } }                                                                                         // R5
                R.push_back(row); return; }
            for(int c=1;c<=3;c++){ bool ok=true;
                if(c>=2) for(int j=0;j<i&&ok;j++) if(f[j]==c && B[rest[i]][rest[j]]==c) ok=false;
                if(ok){ f[i]=c; rec(i+1); } } };
        rec(0); } }
    int n5=R.size(); vector<array<signed char,14>> R4;
    if(getenv("WILD4")||getenv("FREE2")){ int S[4];
      for(S[0]=0;S[0]<14;S[0]++)for(S[1]=S[0]+1;S[1]<14;S[1]++)for(S[2]=S[1]+1;S[2]<14;S[2]++)for(S[3]=S[2]+1;S[3]<14;S[3]++){
        bool ind=true; int d2[4]={0,0,0,0}, e2=0;
        for(int i=0;i<4&&ind;i++)for(int j=i+1;j<4;j++){ int c=B[S[i]][S[j]]; if(c==0){ind=false;break;} if(c==2){ d2[i]++; d2[j]++; e2++; } }
        if(!ind||e2!=3) continue;
        int mx=0,mn=9; for(int i=0;i<4;i++){ if(d2[i]>mx)mx=d2[i]; if(d2[i]<mn)mn=d2[i]; }
        if(mx!=2||mn!=1) continue;                       // 色2が道（1,2,2,1）。色3も道になる
        int rest[10],nr=0; for(int v=0;v<14;v++){ bool in=false; for(int k=0;k<4;k++) if(S[k]==v) in=true; if(!in) rest[nr++]=v; }
        int f[10];
        function<void(int)> rec=[&](int i){
            if(i==10){ array<signed char,14> row; for(int k=0;k<4;k++) row[S[k]]=0; for(int k=0;k<10;k++) row[rest[k]]=f[k];
                for(int k4=0;k4<4;k4++){ int y=S[k4]; int v=0; for(size_t k=0;k<Ay[y].size();k++) v|=row[Ay[y][k]]<<(2*k); if(!S1[y][v]) return; }
                R4.push_back(row); return; }
            for(int c=1;c<=3;c++){ bool ok=true;
                if(c>=2) for(int j=0;j<i&&ok;j++) if(f[j]==c && B[rest[i]][rest[j]]==c) ok=false;
                if(ok){ f[i]=c; rec(i+1); } } };
        rec(0); } }
    int n=R.size(); int W=(n+63)/64; if(W==0) W=1;
    vector<array<int,4>> M(n); vector<array<int,14>> V(n), V5(n);
    for(int i=0;i<n;i++){ for(int c=0;c<4;c++) M[i][c]=0; for(int y=0;y<14;y++) M[i][R[i][y]]|=1<<y;
        for(int y=0;y<14;y++){ int v=0; if(R[i][y]==0) for(size_t k=0;k<Ay[y].size();k++) v|=R[i][Ay[y][k]]<<(2*k); V[i][y]=v;
            int c=R[i][y]; int w=0; if(second&&c>=2) for(size_t k=0;k<Dm[c][y].size();k++) w|=R[i][Dm[c][y][k]]<<(2*k); V5[i][y]=w; } }
    // 行 j を集合 S（行 i の色 m の相手）に制限した並び
    auto vecOn=[&](int j,int S)->u64{ u64 v=0; int e=0; for(int y=0;y<14;y++) if(S>>y&1){ v|=(u64)R[j][y]<<(2*e); e++; } return v; };
    vector<vector<u64>> C[4]; for(int m=1;m<=3;m++) C[m].assign(n,vector<u64>(W,0));
    long long cnt[4]={0,0,0,0};
    for(int i=0;i<n;i++) for(int j=i+1;j<n;j++){ int z=M[i][0]&M[j][0];
        for(int m=1;m<=3;m++){ if(M[i][m]&M[j][m]) continue; bool ok=true;
            for(int y=0;y<14&&ok;y++) if(z>>y&1) if(!S2[y].count(((u64)V[i][y]<<12)|((u64)V[j][y]<<2)|(u64)m)) ok=false;   // P2
            if(ok&&pre){
                // P3（両向き）
                if(M[i][m]){ auto& e=getW4(m,M[i][m]); if(!e.second.count(vecOn(j,M[i][m]))) ok=false; }
                if(ok&&M[j][m]){ auto& e=getW4(m,M[j][m]); if(!e.second.count(vecOn(i,M[j][m]))) ok=false; }
                // P4
                for(int c=2;c<=3&&ok;c++){ if(c==m) continue; int zz=M[i][c]&M[j][c];
                    for(int y=0;y<14&&ok;y++) if(zz>>y&1) if(!W5p[c][y].count(((u64)V5[i][y]<<12)|((u64)V5[j][y]<<2)|(u64)m)) ok=false; } }
            if(ok){ C[m][i][j>>6]|=1ULL<<(j&63); C[m][j][i>>6]|=1ULL<<(i&63); cnt[m]+=2; } } }
    printf("行 %d（うち色0が5人の行 %d）（2段目の前 %lld） 両立の割合 %.4f %.4f %.4f\n",n,n5,rowsBefore,n?(double)cnt[1]/n/n:0,n?(double)cnt[2]/n/n:0,n?(double)cnt[3]/n/n:0); fflush(stdout);
    int a0[14]; for(int y=0;y<14;y++) a0[y]=Ay[y].size();
    vector<vector<u64>> Zm(14, vector<u64>(W,0));
    for(int i=0;i<n;i++) for(int y=0;y<14;y++) if(R[i][y]==0) Zm[y][i>>6]|=1ULL<<(i&63);
    vector<array<char,14>> closedAt(18); for(auto& c:closedAt) c.fill(0);
    int asg[16]; bool used[16]; for(int i=0;i<16;i++){asg[i]=-1;used[i]=false;}
    long long nodes=0, leaves=0, sols=0, pairsols=0, closeCut=0; auto t0=chrono::steady_clock::now(); bool timeout=false; int firstsol[16]; bool have=false;
    vector<vector<vector<u64>>> dom(17, vector<vector<u64>>(16, vector<u64>(W,0)));
    for(int x=0;x<16;x++){ for(int w=0;w<W;w++) dom[0][x][w]=~0ULL; if(n&63) dom[0][x][W-1]=(1ULL<<(n&63))-1; if(n==0) dom[0][x][0]=0; }

    // --- 2段目の深い検査 ---------------------------------------------------------
    // 頂点の並び verts と色の関数 col（-1 は未定）を、色 c 用の残った表のどれかに埋め込めるか
    bool deep=getenv("DEEP")!=nullptr && second; long long deepCut=0, deepCalls=0;
    // --- 速い埋め込み判定の準備 ----------------------------------------------------
    // 色 c ごとに、五角形の型（隣どうしが色 lo、それ以外が色 hi。lo<hi は c と 0 以外の2色）を固定し、
    // 各表でのその置き方（順序つき5点）を全部並べる。置き方ごとに、14点それぞれから5点への色を10ビットにまとめる。
    struct Place { unsigned char p[5]; unsigned short used; unsigned short code[14]; int tab; };
    vector<Place> PL[4]; int LO[4],HI[4];
    for(int c=1;c<=3;c++){ int o[2],no=0; for(int d=1;d<=3;d++) if(d!=c) o[no++]=d; LO[c]=o[0]; HI[c]=o[1];
        for(size_t k=0;k<SV[c].size();k++){ const Tab& t=SV[c][k]; int p[5];
            for(p[0]=0;p[0]<14;p[0]++) for(p[1]=0;p[1]<14;p[1]++){ if(p[1]==p[0]||t[p[0]][p[1]]!=LO[c]) continue;
              for(p[2]=0;p[2]<14;p[2]++){ if(p[2]==p[0]||p[2]==p[1]||t[p[1]][p[2]]!=LO[c]||t[p[0]][p[2]]!=HI[c]) continue;
                for(p[3]=0;p[3]<14;p[3]++){ if(p[3]==p[0]||p[3]==p[1]||p[3]==p[2]||t[p[2]][p[3]]!=LO[c]||t[p[0]][p[3]]!=HI[c]||t[p[1]][p[3]]!=HI[c]) continue;
                  for(p[4]=0;p[4]<14;p[4]++){ if(p[4]==p[0]||p[4]==p[1]||p[4]==p[2]||p[4]==p[3]) continue;
                    if(t[p[3]][p[4]]!=LO[c]||t[p[4]][p[0]]!=LO[c]||t[p[1]][p[4]]!=HI[c]||t[p[2]][p[4]]!=HI[c]) continue;
                    Place P; P.tab=(int)k; P.used=0; for(int i=0;i<5;i++){ P.p[i]=(unsigned char)p[i]; P.used|=1<<p[i]; }
                    for(int q=0;q<14;q++){ int cd=0; for(int i=0;i<5;i++) cd|= ((q==p[i])?0:(int)t[q][p[i]])<<(2*i); P.code[q]=(unsigned short)cd; }
                    PL[c].push_back(P); } } } } } }
    if(getenv("DEEP")) printf("五角形の置き方 色1:%zu 色2:%zu 色3:%zu\n",PL[1].size(),PL[2].size(),PL[3].size());
    long long fastCalls=0; bool useFast=getenv("NOFAST")==nullptr;
    // 同じ問い合わせ（色 c、頂点数、色の表）の答えを覚えておく。答えは問い合わせだけで決まるので、結果は変わらない
    unordered_map<string,bool> memo; long long memoHit=0; bool useMemo=getenv("NOMEMO")==nullptr;
    auto embedSV=[&](int c, int nv, const function<int(int,int)>& col)->bool{
        if(nv>14) return false;
        signed char m[14][14]; string key; key.reserve(2+nv*(nv-1)/2); key.push_back((char)c); key.push_back((char)nv);
        for(int i=0;i<nv;i++) for(int j=0;j<i;j++){ int cc=col(i,j); m[i][j]=m[j][i]=(signed char)cc; key.push_back((char)(cc+1)); }
        if(useMemo){ auto it=memo.find(key); if(it!=memo.end()){ memoHit++; return it->second; } }
        bool found=false;
        for(size_t k=0;k<SV[c].size()&&!found;k++){ const Tab& t=SV[c][k]; int img[16]; int imask=0;
            // 再帰を使わない後戻り探索
            int i=0; int p[16]; p[0]=-1;
            while(i>=0){
                if(i==nv){ found=true; break; }
                int q=p[i]+1; bool placed=false;
                for(;q<14;q++){ if(imask>>q&1) continue; bool ok=true;
                    for(int j=0;j<i&&ok;j++){ int cc=m[i][j]; if(cc>=0 && t[q][img[j]]!=cc) ok=false; }
                    if(ok){ placed=true; break; } }
                if(placed){ p[i]=q; img[i]=q; imask|=1<<q; i++; p[i]=-1; }
                else { i--; if(i>=0) imask&=~(1<<img[i]); } } }
        if(useMemo) memo.emplace(key,found);
        return found; };
    // x を中心、色 c：Q（X の中の色 c の近傍5点）と S（x の行の色 c の相手）
    auto checkXc=[&](int x,int c)->bool{
        int kind[20], id[20], nv=0;
        for(int q=0;q<16;q++) if(q!=x && A[x][q]==c){ kind[nv]=1; id[nv]=q; nv++; }
        for(int y=0;y<14;y++) if(R[asg[x]][y]==c){ kind[nv]=0; id[nv]=y; nv++; }
        if(nv<=5) return true;
        function<int(int,int)> col=[&](int i,int j)->int{
            if(kind[i]==1&&kind[j]==1) return A[id[i]][id[j]];
            if(kind[i]==0&&kind[j]==0) return B[id[i]][id[j]];
            int q= kind[i]==1? id[i]:id[j], y= kind[i]==1? id[j]:id[i];
            return asg[q]>=0? R[asg[q]][y] : -1; };
        deepCalls++;
        if(!useFast) return embedSV(c,nv,col);
        // 速い判定：X の中の5点（五角形）を型どおりの順に並べ、置き方の表を引く。答えは embedSV と同じになるはず
        signed char m[14][14]; string key; key.reserve(2+nv*(nv-1)/2); key.push_back((char)c); key.push_back((char)nv);
        for(int i=0;i<nv;i++) for(int j=0;j<i;j++){ int cc=col(i,j); m[i][j]=m[j][i]=(signed char)cc; key.push_back((char)(cc+1)); }
        if(useMemo){ auto it=memo.find(key); if(it!=memo.end()){ memoHit++; return it->second; } }
        fastCalls++;
        int cyc[5]; cyc[0]=0; { int prev=-1, cur=0; for(int k=1;k<5;k++){ int nx=-1; for(int j=0;j<5;j++) if(j!=cur&&j!=prev&&m[cur][j]==LO[c]){ nx=j; break; } if(nx<0){ fprintf(stderr,"五角形でない\n"); exit(3);} cyc[k]=nx; prev=cur; cur=nx; }
            if(m[cyc[4]][cyc[0]]!=LO[c]||m[cyc[0]][cyc[2]]!=HI[c]||m[cyc[0]][cyc[3]]!=HI[c]||m[cyc[1]][cyc[3]]!=HI[c]||m[cyc[1]][cyc[4]]!=HI[c]||m[cyc[2]][cyc[4]]!=HI[c]){ fprintf(stderr,"五角形の型が合わない\n"); exit(3);} }
        int ns=nv-5; int msk[9], val[9];
        for(int j=0;j<ns;j++){ msk[j]=0; val[j]=0; for(int i=0;i<5;i++){ int cc=m[5+j][cyc[i]]; if(cc>=0){ msk[j]|=3<<(2*i); val[j]|=cc<<(2*i); } } }
        bool found=false;
        for(const Place& P: PL[c]){ const Tab& t=SV[c][P.tab];
            int cand[9][14], nc[9]; bool dead=false;
            for(int j=0;j<ns&&!dead;j++){ nc[j]=0; for(int q=0;q<14;q++) if(!(P.used>>q&1) && (P.code[q]&msk[j])==val[j]) cand[j][nc[j]++]=q; if(nc[j]==0) dead=true; }
            if(dead) continue;
            int img[9], pos[9]; int used=P.used; int j=0; pos[0]=-1;
            while(j>=0){
                if(j==ns){ found=true; break; }
                int a=pos[j]+1; bool placed=false;
                for(;a<nc[j];a++){ int q=cand[j][a]; if(used>>q&1) continue; bool ok=true;
                    for(int j2=0;j2<j&&ok;j2++){ int cc=m[5+j][5+j2]; if(cc>=0 && t[q][img[j2]]!=cc) ok=false; }
                    if(ok){ placed=true; break; } }
                if(placed){ pos[j]=a; img[j]=cand[j][a]; used|=1<<img[j]; j++; if(j<=8) pos[j]=-1; }
                else { j--; if(j>=0) used&=~(1<<img[j]); } }
            if(found) break; }
        if(useMemo) memo.emplace(key,found);
        if(getenv("CROSS")){ bool slow=embedSV(c,nv,col); if(slow!=found){ fprintf(stderr,"速い判定と遅い判定が食い違い\n"); exit(4);} }
        return found; };
    // y を中心、色 c：色 c で y に届く X の頂点（決まった分）と、Y の中の色 c の近傍（c=1 のときは r）
    auto checkYc=[&](int y,int c)->bool{
        int kind[20], id[20], nv=0;      // kind 0: Y の頂点, 1: X の頂点, 2: r
        if(c==1){ kind[nv]=2; id[nv]=0; nv++; } else for(int d:Dm[c][y]){ kind[nv]=0; id[nv]=d; nv++; }
        int nx=0; for(int x=0;x<16;x++) if(asg[x]>=0 && R[asg[x]][y]==c){ kind[nv]=1; id[nv]=x; nv++; nx++; }
        if(nx==0) return true;
        function<int(int,int)> col=[&](int i,int j)->int{
            if(kind[i]==2||kind[j]==2) return 0;                 // r と X の頂点は色0
            if(kind[i]==1&&kind[j]==1) return A[id[i]][id[j]];
            if(kind[i]==0&&kind[j]==0) return B[id[i]][id[j]];
            int x= kind[i]==1? id[i]:id[j], d= kind[i]==1? id[j]:id[i];
            return R[asg[x]][d]; };
        deepCalls++; return embedSV(c,nv,col); };
    int fK=0,fV=0,fC=0;
    auto deepCheck=[&](int bx)->bool{
        int i=asg[bx];
        for(int c=1;c<=3;c++) if(!checkXc(bx,c)){ fK='x'; fV=bx; fC=c; return false; }
        for(int x=0;x<16;x++) if(x!=bx && asg[x]>=0) if(!checkXc(x,A[x][bx])){ fK='x'; fV=x; fC=A[x][bx]; return false; }
        for(int y=0;y<14;y++){ int c=R[i][y]; if(c>=1) if(!checkYc(y,c)){ fK='y'; fV=y; fC=c; return false; } }
        return true; };
    FILE* cutf= getenv("DUMPCUT")? fopen(getenv("DUMPCUT"),"w"):nullptr; int cutEvery= getenv("CUTEVERY")? atoi(getenv("CUTEVERY")):1;
    auto dumpNode=[&](const char* tag){ fprintf(cutf,"%s\t%c\t%d\t%d",tag,fK,fV,fC); for(int x=0;x<16;x++){ fputc('\t',cutf); if(asg[x]<0) fputc('-',cutf); else for(int y=0;y<14;y++) fputc('0'+R[asg[x]][y],cutf); } fputc('\n',cutf); };
    FILE* dumpf= getenv("DUMPSOL")? fopen(getenv("DUMPSOL"),"w"):nullptr;
    bool noLeaf=getenv("NOLEAF")!=nullptr; int deepFrom= getenv("DEEPFROM")? atoi(getenv("DEEPFROM")):0;
    int wildMax= getenv("WILDMAX")? atoi(getenv("WILDMAX")):0; bool wildX[16]; for(int x=0;x<16;x++) wildX[x]=false; int nWild=0; long long wildCut=0;
    // 列の同時の条件。CE[y]＝W_y の置き方ごとに、並び v を持つ空き席の集合（16ビット）
    bool colOn=getenv("COL")!=nullptr; long long colCut=0, colCalls=0, colHit=0;
    struct CEmb { int t; vector<unsigned short> seat; }; vector<vector<CEmb>> CE(14);
    unsigned short adj[2][4][16]; for(int t=0;t<2;t++) for(int c=1;c<=3;c++) for(int u=0;u<16;u++){ adj[t][c][u]=0; for(int w=0;w<16;w++) if(w!=u && (t?TT:TU)[u][w]==c) adj[t][c][u]|=1<<w; }
    if(colOn) for(int y=0;y<14;y++){ int a=a0[y]; set<vector<unsigned short>> seen[2];
        for(int t=0;t<2;t++){ int (*T)[16]= t?TT:TU; for(auto& img: embs(T,Ay[y])){ CEmb e; e.t=t; e.seat.assign(1<<(2*a),0);
            for(int u=0;u<16;u++){ bool fr=true; for(int p:img) if(p==u) fr=false; if(!fr) continue; int v=0; for(int k=0;k<a;k++) v|=T[u][img[k]]<<(2*k); e.seat[v]|=1<<u; }
            if(seen[t].insert(e.seat).second) CE[y].push_back(e); } } }
    struct CK { u64 a,b; bool operator==(const CK& o) const { return a==o.a&&b==o.b; } };
    struct CKH { size_t operator()(const CK& k) const { u64 h=k.a*0x9E3779B97F4A7C15ULL; h^=h>>31; h+=k.b*0xC2B2AE3D27D4EB4FULL; h^=h>>29; return (size_t)(h*0x165667B19E3779F9ULL); } };
    unordered_map<CK,char,CKH> cmemo;
    auto colPart=[&](int y)->bool{ int xs[16],vs[16],k=0; CK key; key.a=(u64)y; key.b=0; int bits=4;
        for(int x=0;x<16;x++) if(asg[x]>=0 && R[asg[x]][y]==0){ xs[k]=x; vs[k]=V[asg[x]][y]; k++; }
        if(k<3) return true; if(a0[y]+k>16) return false;
        u64 m=0; for(int i=0;i<k;i++) m|=1ULL<<xs[i]; key.a|=m<<4; bits=20; int w=0; bool hk=true;
        for(int i=0;i<k&&hk;i++){ if(w==0 && bits+10>64){ w=1; bits=0; } if(w==1 && bits+10>64){ hk=false; break; } if(w==0) key.a|=(u64)vs[i]<<bits; else key.b|=(u64)vs[i]<<bits; bits+=10; }
        colCalls++; if(hk){ auto it=cmemo.find(key); if(it!=cmemo.end()){ colHit++; return it->second; } }
        bool r=false;
        for(const CEmb& e: CE[y]){ unsigned short c0[16]; bool dead=false; for(int i=0;i<k;i++){ c0[i]=e.seat[vs[i]]; if(!c0[i]){ dead=true; break; } } if(dead) continue;
            // 席を1人ずつ決める（候補の集合を絞りながら）
            unsigned short st[17][16]; for(int i=0;i<k;i++) st[0][i]=c0[i]; unsigned short left[17]; int i=0; left[0]=st[0][0];
            while(i>=0){ if(!left[i]){ i--; continue; } int u=__builtin_ctz(left[i]); left[i]&=left[i]-1;
                if(i==k-1){ r=true; break; }
                bool ok=true; for(int j=i+1;j<k;j++){ st[i+1][j]=st[i][j]&adj[e.t][A[xs[i]][xs[j]]][u]; if(!st[i+1][j]){ ok=false; break; } }
                if(!ok) continue; i++; left[i]=st[i][i]; }
            if(r) break; }
        if(hk){ if(cmemo.size()>20000000) cmemo.clear(); cmemo.emplace(key,(char)r); } return r; };
    bool symOn=getenv("SYM")!=nullptr; int rootDepth=-1, rootX=-1; int rootO=0; vector<int> orbMin; vector<vector<int>> autX; size_t nAutY=0;
    if(symOn){ { int img[16]; int us=0; function<void(int)> g=[&](int i){ if(i==16){ autX.push_back(vector<int>(img,img+16)); return; }
            for(int q=0;q<16;q++){ if(us>>q&1) continue; bool ok=true; for(int j=0;j<i&&ok;j++) if(A[q][img[j]]!=A[i][j]) ok=false; if(ok){ img[i]=q; us|=1<<q; g(i+1); us&=~(1<<q); } } }; g(0); }
        vector<vector<int>> autY; { int img[14]; int us=0; function<void(int)> g=[&](int i){ if(i==14){ autY.push_back(vector<int>(img,img+14)); return; }
            for(int q=0;q<14;q++){ if(us>>q&1) continue; bool ok=true; for(int j=0;j<i&&ok;j++) if(B[q][img[j]]!=B[i][j]) ok=false; if(ok){ img[i]=q; us|=1<<q; g(i+1); us&=~(1<<q); } } }; g(0); }
        nAutY=autY.size(); map<array<signed char,14>,int> ix; for(int i=0;i<n5;i++) ix[R[i]]=i; orbMin.resize(n5);
        for(int i=0;i<n5;i++){ int mn=i; for(auto& g:autY){ array<signed char,14> r2; for(int y=0;y<14;y++) r2[g[y]]=R[i][y]; auto it=ix.find(r2); if(it==ix.end()){ fprintf(stderr,"Y の自己同型で行の集合が閉じていない\n"); return 6; } if(it->second<mn) mn=it->second; } orbMin[i]=mn; } }
    auto setRoot=[&](int depth,int hs){ if(!symOn) return; rootDepth=depth; rootO=0; rootX=-1; int best=0;     // hs＝空けた頂点の集合
        for(int x=0;x<16;x++) if(!(hs>>x&1)){ int o=0; for(auto& g:autX){ int im=0; for(int q=0;q<16;q++) if(hs>>q&1) im|=1<<g[q]; if(im==hs) o|=1<<g[x]; } if(__builtin_popcount(o)>best){ best=__builtin_popcount(o); rootX=x; rootO=o; } } };
    int h1=-1,h2=-1; bool fill2= getenv("FREE2")&&!getenv("NOFILL"); long long full14=0, fillTried=0;
    vector<array<int,14>> V4(R4.size()); for(size_t q=0;q<R4.size();q++) for(int y=0;y<14;y++){ int v=0; if(R4[q][y]==0) for(size_t k=0;k<Ay[y].size();k++) v|=R4[q][Ay[y][k]]<<(2*k); V4[q][y]=v; }
    auto pairOK=[&](const array<signed char,14>& a,const array<int,14>& va,const array<signed char,14>& b,const array<int,14>& vb,int m)->bool{
        for(int y=0;y<14;y++){ if(a[y]==m&&b[y]==m) return false; if(a[y]==0&&b[y]==0&&!S2[y].count(((u64)va[y]<<12)|((u64)vb[y]<<2)|(u64)m)) return false; } return true; };
    bool h4=getenv("H4")!=nullptr && getenv("FREE2")!=nullptr; int n4=R4.size(), W4n=(n4+63)/64; long long h4Cut=0;
    vector<vector<u64>> HC[4]; vector<array<vector<u64>,2>> dom4(18);
    if(h4){ vector<array<int,4>> M4(n4); for(int q=0;q<n4;q++){ for(int c=0;c<4;c++) M4[q][c]=0; for(int y=0;y<14;y++) M4[q][R4[q][y]]|=1<<y; }
        // 列 y と、相手の並び va に対して、両立する4個の行の集合を先に作る
        vector<vector<u64>> notM[4]; for(int m=1;m<=3;m++){ notM[m].assign(14,vector<u64>(W4n,0)); for(int y=0;y<14;y++) for(int q=0;q<n4;q++) if(R4[q][y]!=m) notM[m][y][q>>6]|=1ULL<<(q&63); }
        map<array<int,3>,vector<u64>> zz; for(int m=1;m<=3;m++) HC[m].assign(n5,vector<u64>(W4n,~0ULL));
        for(int i=0;i<n5;i++) for(int m=1;m<=3;m++){ vector<u64>& o=HC[m][i]; if(n4&63) o[W4n-1]=(1ULL<<(n4&63))-1;
            for(int y=0;y<14;y++){ if(R[i][y]==m) for(int k=0;k<W4n;k++) o[k]&=notM[m][y][k];
                if(R[i][y]==0){ array<int,3> key={y,m,V[i][y]}; auto it=zz.find(key);
                    if(it==zz.end()){ vector<u64> b(W4n,0); for(int q=0;q<n4;q++) if(R4[q][y]!=0 || S2[y].count(((u64)V[i][y]<<12)|((u64)V4[q][y]<<2)|(u64)m)) b[q>>6]|=1ULL<<(q&63); it=zz.emplace(key,b).first; }
                    for(int k=0;k<W4n;k++) o[k]&=it->second[k]; } } }
        for(auto& d:dom4) for(int t=0;t<2;t++) d[t].assign(W4n,0); }
    // 14行がそろったあと、h1,h2 に4個の行を入れられるか
    auto fillTwo=[&]()->bool{ vector<int> c1,c2;
        if(h4){ for(int q=0;q<n4;q++){ if(dom4[16][0][q>>6]>>(q&63)&1) c1.push_back(q); if(dom4[16][1][q>>6]>>(q&63)&1) c2.push_back(q); } }
        else for(size_t q=0;q<R4.size();q++){ bool a=true,b=true;
            for(int x=0;x<16&&(a||b);x++) if(x!=h1&&x!=h2){ if(a&&!pairOK(R4[q],V4[q],R[asg[x]],V[asg[x]],A[h1][x])) a=false; if(b&&!pairOK(R4[q],V4[q],R[asg[x]],V[asg[x]],A[h2][x])) b=false; }
            if(a) c1.push_back((int)q); if(b) c2.push_back((int)q); }
        bool found=false; int keep1=asg[h1], keep2=asg[h2];
        for(int q1:c1){ if(found) break; for(int q2:c2){ if(!pairOK(R4[q1],V4[q1],R4[q2],V4[q2],A[h1][h2])) continue; fillTried++;
            R[n5+1]=R4[q1]; R[n5+2]=R4[q2]; asg[h1]=n5+1; asg[h2]=n5+2; bool ok=true;
            for(int y=0;y<14&&ok;y++) if(!checkY(R,asg,Ay,y)) ok=false;
            if(ok&&deep){ int w=nWild; for(int x=0;x<16&&ok;x++) if(!wildX[x]) for(int c=1;c<=3;c++) if(!checkXc(x,c)){ w++; if(w>wildMax) ok=false; break; } }
            if(ok){ found=true; break; } } }
        if(!found){ asg[h1]=keep1; asg[h2]=keep2; }
        return found; };
    function<bool(int)> rec=[&](int depth)->bool{
        nodes++;
        if((nodes&0x3FF)==0){ double el=chrono::duration<double>(chrono::steady_clock::now()-t0).count(); if(el>tl){ timeout=true; return true; } }
        if(depth==16){ leaves++;
            if(!noLeaf) for(int y=0;y<14;y++){ int c1=0,c0=0; for(int x=0;x<16;x++){ int c=R[asg[x]][y]; c1+=(c==1); c0+=(c==0); }
                if(c1<3 || c0<6-a0[y]) return false; }
            pairsols++; if(h1>=0){ full14++; if(fill2 && !fillTwo()) return false; }
            if(full){ for(int y=0;y<14;y++) if(!checkY(R,asg,Ay,y)) return false; }
            sols++; if(!have){ have=true; for(int x=0;x<16;x++) firstsol[x]=asg[x]; printf("例外の x:"); for(int x=0;x<16;x++) if(wildX[x]) printf(" %d%s",x,asg[x]>=n5?"(4人)":""); printf("\n"); }
            if(dumpf){ for(int x=0;x<16;x++) for(int y=0;y<14;y++) fputc('0'+R[asg[x]][y],dumpf); fputc('\n',dumpf); }
            return !countAll; }
        int bx=-1; long bc=LONG_MAX;
        for(int x=0;x<16;x++) if(!used[x]){ long c=0; for(int w=0;w<W;w++) c+=__builtin_popcountll(dom[depth][x][w]); if(c<bc){bc=c;bx=x;} }
        if(bc==0) return false;
        bool atRoot= symOn && depth==rootDepth; if(atRoot) bx=rootX;
        used[bx]=true;
        for(int w=0;w<W;w++){ u64 d=dom[depth][bx][w];
            while(d){ int b=__builtin_ctzll(d); d&=d-1; int i=w*64+b; bool ok=true; if(atRoot && orbMin[i]!=i) continue;
                for(int x=0;x<16&&ok;x++) if(!used[x]){ const vector<u64>& c=C[A[bx][x]][i]; u64 any=0;
                    for(int k=0;k<W;k++){ u64 v=dom[depth][x][k]&c[k]; dom[depth+1][x][k]=v; any|=v; }
                    if(atRoot && (rootO>>x&1)){ any=0; for(int k=0;k<W;k++){ u64 v=dom[depth+1][x][k], z=v; while(z){ int j=k*64+__builtin_ctzll(z); if(orbMin[j]<i) v&=~(z&-z); z&=z-1; } dom[depth+1][x][k]=v; any|=v; } }
                    if(!any) ok=false; }
                if(ok && closeChk){ asg[bx]=i; closedAt[depth+1]=closedAt[depth];
                    for(int y=0;y<14&&ok;y++) if(!closedAt[depth][y]){ bool open=false;
                        for(int x=0;x<16&&!open;x++) if(!used[x]){ for(int k=0;k<W;k++) if(dom[depth+1][x][k]&Zm[y][k]){ open=true; break; } }
                        if(!open){ closedAt[depth+1][y]=1; if(!checkY(R,asg,Ay,y)){ ok=false; closeCut++; } } }
                    if(!ok) asg[bx]=-1; }
                if(ok && h4){ int hh[2]={h1,h2}; for(int t=0;t<2&&ok;t++){ const vector<u64>& c=HC[A[bx][hh[t]]][i]; u64 any=0; for(int k=0;k<W4n;k++){ u64 v=dom4[depth][t][k]&c[k]; dom4[depth+1][t][k]=v; any|=v; } if(!any){ ok=false; h4Cut++; } } }
                if(ok && colOn){ asg[bx]=i; for(int y=0;y<14&&ok;y++) if(R[i][y]==0 && !colPart(y)){ ok=false; colCut++; } if(!ok) asg[bx]=-1; }
                int turned[16], nt=0;
                if(ok && deep && depth+1>=deepFrom){ asg[bx]=i;
                    // x を中心とする検査だけを使う。落ちた x は例外に数える
                    if(i>=n5){ wildX[bx]=true; turned[nt++]=bx; }
                    else { for(int c=1;c<=3;c++) if(!checkXc(bx,c)){ wildX[bx]=true; turned[nt++]=bx; break; } }
                    for(int x=0;x<16;x++) if(x!=bx && asg[x]>=0 && !wildX[x]){
                        if(depth+1==deepFrom){ for(int c=1;c<=3;c++) if(!checkXc(x,c)){ wildX[x]=true; turned[nt++]=x; break; } }   // 検査を始める段では、置いた人全員を調べる
                        else if(!checkXc(x,A[x][bx])){ wildX[x]=true; turned[nt++]=x; } }
                    nWild+=nt;
                    if(nWild>wildMax){ ok=false; deepCut++; }
                }
                if(ok){ asg[bx]=i; if(rec(depth+1)){ used[bx]=false; return true; } }
                if(deep){ for(int k=0;k<nt;k++) wildX[turned[k]]=false; nWild-=nt; asg[bx]=-1; } } }
        used[bx]=false; asg[bx]=-1; return false; };
    long long r4tried=0, r4dead=0, r4sols=0;
    if(getenv("FREE2")){
        array<signed char,14> blank; for(int y=0;y<14;y++) blank[y]=-1;
        for(int k=0;k<3;k++){ R.push_back(blank); M.push_back({0,0,0,0}); V.push_back({}); V5.push_back({}); }
        vector<vector<int>> au; { int img[16]; int us=0; function<void(int)> g=[&](int i){ if(i==16){ au.push_back(vector<int>(img,img+16)); return; }
            for(int q=0;q<16;q++){ if(us>>q&1) continue; bool ok=true; for(int j=0;j<i&&ok;j++) if(A[q][img[j]]!=A[i][j]) ok=false; if(ok){ img[i]=q; us|=1<<q; g(i+1); us&=~(1<<q); } } }; g(0); }
        int np=0, covered=0; bool stop=false;
        for(int a=0;a<16&&!stop;a++) for(int b=a+1;b<16&&!stop;b++){ int me=a*16+b, mn=me; unordered_set<int> orb; for(auto& g:au){ int u=g[a],v=g[b]; if(u>v) swap(u,v); int k=u*16+v; orb.insert(k); if(k<mn) mn=k; }
            if(mn!=me) continue; np++; covered+=orb.size();
            for(int x=0;x<16;x++) for(int k=0;k<W;k++) dom[2][x][k]=dom[0][x][k];
            for(int x=0;x<16;x++){ asg[x]=-1; used[x]=false; wildX[x]=false; }
            h1=a; h2=b; asg[a]=asg[b]=n5; used[a]=used[b]=true; wildX[a]=wildX[b]=true; nWild=2; if(h4) for(int t=0;t<2;t++){ for(int k=0;k<W4n;k++) dom4[2][t][k]=~0ULL; if(n4&63) dom4[2][t][W4n-1]=(1ULL<<(n4&63))-1; }
            setRoot(2,(1<<a)|(1<<b)); if(n5>0 && rec(2)) stop=true; }
        if(!stop && covered!=120){ fprintf(stderr,"組の数が合わない %d\n",covered); return 5; }
        printf("2頂点を空けた探索：自己同型 %zu、組の代表 %d、例外は空けた2人を含めて %d 人まで。4個の行 %zu。14行がそろった並び %lld、入れ直しで試した組 %lld\n",au.size(),np,wildMax,R4.size(),full14,fillTried);
    } else if(getenv("FREE0")){
        // X の頂点0を空けておく（行を決めない。頂点0との間の色は「未定」として扱う）。
        // 残り15頂点に、色0が5個の行だけを置く。頂点0は例外の1人目に数える。
        // X は頂点推移的なので、「例外が1人以上いる」場合と「色0が4個の行が1つある」場合を、これ1つで覆う。
        array<signed char,14> blank; for(int y=0;y<14;y++) blank[y]=-1;
        R.push_back(blank); M.push_back({0,0,0,0}); V.push_back({}); V5.push_back({});
        for(int x=1;x<16;x++) for(int k=0;k<W;k++) dom[1][x][k]=dom[0][x][k];
        for(int x=0;x<16;x++){ asg[x]=-1; used[x]=false; wildX[x]=false; }
        asg[0]=n5; used[0]=true; wildX[0]=true; nWild=1;
        setRoot(1,1); if(n5>0) rec(1);
        printf("頂点0を空けた探索（例外は頂点0を含めて%d人まで）\n",wildMax);
    } else if(getenv("WILD4")){
        // X は頂点推移的なので、4個の行を取る x は頂点0としてよい
        R.push_back(R4.empty()? array<signed char,14>{} : R4[0]);            // 番号 n5 を一時的な置き場にする
        M.push_back({0,0,0,0}); V.push_back({}); V5.push_back({});
        // 準備：NotC[y][m]＝「y の欄が m でない5個の行」、full5＝5個の行の全体
        vector<u64> NotC[14][4]; vector<u64> full5(W,0); map<pair<int,int>,vector<u64>> Gm;
        for(int i=0;i<n5;i++) full5[i>>6]|=1ULL<<(i&63);
        for(int y=0;y<14;y++) for(int m=1;m<=3;m++){ NotC[y][m].assign(W,0); for(int i=0;i<n5;i++) if(R[i][y]!=m) NotC[y][m][i>>6]|=1ULL<<(i&63); }
        for(size_t q=0;q<R4.size() && !timeout;q++){ r4tried++;
            R[n5]=R4[q]; int m4[4]={0,0,0,0}; for(int y=0;y<14;y++) m4[R4[q][y]]|=1<<y;
            int v4[14]; for(int y=0;y<14;y++){ int v=0; if(R4[q][y]==0) for(size_t k=0;k<Ay[y].size();k++) v|=R4[q][Ay[y][k]]<<(2*k); v4[y]=v; }
            bool dead=false;
            // 色 m ごとに、この4個の行と両立する5個の行の集合を、ビットの積で作る（結果は上の定義と同じ）
            vector<u64> cm[4];
            for(int m=1;m<=3;m++){ cm[m].assign(W,~0ULL);
                for(int y=0;y<14;y++){
                    if(R4[q][y]==m){ const vector<u64>& b=NotC[y][m]; for(int k=0;k<W;k++) cm[m][k]&=b[k]; }
                    if(R4[q][y]==0){ auto key=make_pair(y*4+m,v4[y]); auto it=Gm.find(key);
                        if(it==Gm.end()){ vector<u64> b(W,0);
                            for(int i=0;i<n5;i++){ bool ok= R[i][y]!=0 || S2[y].count(((u64)v4[y]<<12)|((u64)V[i][y]<<2)|(u64)m);
                                if(ok) b[i>>6]|=1ULL<<(i&63); }
                            it=Gm.emplace(key,b).first; }
                        const vector<u64>& b=it->second; for(int k=0;k<W;k++) cm[m][k]&=b[k]; } } }
            for(int x=1;x<16&&!dead;x++){ int m=A[0][x]; u64 any=0;
                for(int k=0;k<W;k++){ u64 v=cm[m][k]&full5[k]; dom[1][x][k]=v; any|=v; }
                if(!any) dead=true; }
            if(dead){ r4dead++; continue; }
            for(int x=0;x<16;x++){ asg[x]=-1; used[x]=false; wildX[x]=false; }
            asg[0]=n5; used[0]=true; wildX[0]=true; nWild=1;
            long long before=sols; rec(1); if(sols>before){ r4sols++; if(!countAll) break; }
            for(int x=0;x<16;x++){ asg[x]=-1; used[x]=false; wildX[x]=false; } nWild=0; }
        printf("4個の行 %zu、試した %lld、最初の絞り込みで消えた %lld、解が出た %lld\n",R4.size(),r4tried,r4dead,r4sols);
    } else if(n>0) rec(0);
    if(dumpf) fclose(dumpf);
    double el=chrono::duration<double>(chrono::steady_clock::now()-t0).count();
    const char* st= timeout? "未決" : (sols>0? "解あり":"解なし");
    printf("結果\t%s\t%d\t%s\t行%d\t節点%lld\t葉%lld\t解%lld\t%.1f秒\t14行の並び%lld\t組の条件までの解%lld\t途中の検査で切った枝%lld\t2段目の検査で切った枝%lld（検査%lld回）\n",argv[1],idx,st,n,nodes,leaves,sols,el,full14,pairsols,closeCut,deepCut,deepCalls);
    if(h4) printf("空けた2人の候補で切った枝 %lld\n",h4Cut);
    if(colOn) printf("列の同時の条件：切った枝 %lld、検査 %lld（覚え %lld）\n",colCut,colCalls,colHit);
    if(have){ for(int x=0;x<16;x++){ printf("解の行\t%d\t",x); for(int y=0;y<14;y++) printf("%d",R[firstsol[x]][y]); printf("\n"); } }
    return 0; }
