// m15, m16. (Comments are in Japanese; see README.md.)
// 15・16頂点の表どうしの長方形の検査。主計算のプログラムとはコードを共有しない。
//   rect16 <U.txt> <T.txt> <X: U|T|U-|T-> <Y: U|T|U-|T-> <制限秒> [根の値の範囲 from to]
// 設定：頂点 r の色0の隣人の一部が X（色0がなく、色は 1,2,3）、色1の隣人の全員が Y（色1がなく、色は 0,2,3）。
//       長方形の成分は、X の人 x と Y の人 y の辺の色。行＝x、列＝y。
// MODE=ONESIDE（既定）：X の全員が色0でも色1でも次数15以上、Y の全員が色0で次数15以上、という長方形があるかを調べる。
//   行の条件：(1) 行と Y の辺で単色三角形なし。(2) 0 は4個か5個で、その集合は Y の中で色0がなく、5個なら五角形、4個なら4点の道。
//             (3) 成分 xy が0なら、x と W_y＝N_0(y)∩Y が、色0のない16頂点の表（U・T）に一緒に入る。
//   2行の条件：(4) 同じ列で両方が xx' の色、は不可。両方0なら、W_y と x,x' が xx' の色つきで U・T に一緒に入る。
//             (5) xx' が色1なら、x' の行を S_x（x の行の1の列）に制限した並びが、
//                 「S_x と、色0のない五角形（Q_x が5人）または4点の道（4人）を1色のない16頂点の表に入れたときの、その頂点からの並び」のどれか。逆向きも。
//   全体の条件：(6) 各 x で、Q_x（X の中の色1の相手）のうち行が決まった人と S_x が、1色のない16頂点の表に一緒に入る。
//             (7) 各 y で、W_y と、0を置いた行の全員が、0色のない16頂点の表に一緒に入る。
//   根の行は、Y の色を保つ自己同型でまとめる（最小の番号の行だけを試す）。
// MODE=MIXED：X の各人は「色0でも色1でも次数15以上」か「色0が16で色1が14」、Y の全員が色0で次数15以上。
//   0が4個の行は ONESIDE と同じ。0が5個の行（長い行）は、(5)(6) の埋め込み先に、1色のない14頂点の表（環境変数 K14 の一覧、651種類）も許す。
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <climits>
#include <string>
#include <vector>
#include <array>
#include <map>
#include <unordered_map>
#include <unordered_set>
#include <fstream>
#include <functional>
#include <chrono>
using namespace std;
typedef unsigned long long u64;
static int TU[16][16], TT[16][16];
static int nX, nY, AX[16][16], BY[16][16];
struct Tg { int N; signed char t[16][16]; vector<int> pens, paths; };    // pens＝色0のない5点、paths＝色0のない4点で色2が道
static void readT(const char* fn, int T[16][16]){
    ifstream f(fn); string l; int i=0;
    while(getline(f,l)){ if(l.size()<16) continue; for(int j=0;j<16;j++) T[i][j]=(i==j)?-1:(l[j]-'0')+1; i++; if(i==16)break; }
    if(i!=16){ fprintf(stderr,"表が読めない %s\n",fn); exit(2);} }
static long long embCalls=0;
// 行列 m（-1 は未定）の nv 頂点を、表のどれかに色を保って入れられるか
static bool embedRaw(const vector<Tg>& tg, int nv, signed char m[28][28], const vector<int>* only=nullptr){
    embCalls++; size_t cnt= only? only->size():tg.size();
    for(size_t ti=0;ti<cnt;ti++){ const Tg& T= tg[only? (*only)[ti]:ti]; if(nv>T.N) continue; int img[28], p[29]; int used=0; int i=0; p[0]=-1;
        while(i>=0){ if(i==nv) return true;
            int q=p[i]+1; bool placed=false;
            for(;q<T.N;q++){ if(used>>q&1) continue; bool ok=true;
                for(int j=0;j<i&&ok;j++){ int cc=m[i][j]; if(cc>=0 && T.t[q][img[j]]!=cc) ok=false; }
                if(ok){ placed=true; break; } }
            if(placed){ p[i]=q; img[i]=q; used|=1<<q; i++; p[i]=-1; }
            else { i--; if(i>=0) used&=~(1<<img[i]); } } }
    return false; }
struct K192 { u64 a,b,c; bool operator==(const K192& o) const { return a==o.a && b==o.b && c==o.c; } };
struct K192H { size_t operator()(const K192& k) const { u64 h=k.a*0x9E3779B97F4A7C15ULL; h^=h>>29; h+=k.b*0xC2B2AE3D27D4EB4FULL; h^=h>>31; h+=k.c*0x165667B19E3779F9ULL; h^=h>>32; return (size_t)h; } };
struct Bits { u64 w[3]; int pos; Bits(){ w[0]=w[1]=w[2]=0; pos=0; } bool put(u64 v,int bits){ if(pos+bits>192) return false; for(int b=0;b<bits;b++){ if(v>>b&1) w[pos>>6]|=1ULL<<(pos&63); pos++; } return true; } K192 key() const { return K192{w[0],w[1],w[2]}; } };
struct Row { signed char c[16]; unsigned short M[4]; unsigned short V[16]; char nz; };
// tabs＝S と五角形（道）が一緒に入る表の番号。full＝五角形（道）の頂点を色2の輪（道）の順に並べたときの、各頂点から S への並びの組の全部
struct Allowed { bool any; unordered_set<u64> vecs; vector<int> tabs; vector<array<u64,5>> full; unordered_map<u64,vector<pair<int,int>>> byVec; };
static chrono::steady_clock::time_point t0;
static double now(){ return chrono::duration<double>(chrono::steady_clock::now()-t0).count(); }

int main(int argc,char**argv){
    if(argc<6){ fprintf(stderr,"使い方: rect16 U.txt T.txt <X> <Y> <秒> [from to]\n"); return 2; }
    t0=chrono::steady_clock::now();
    readT(argv[1],TU); readT(argv[2],TT);
    string xs=argv[3], ys=argv[4]; double tl=atof(argv[5]);
    string mode= getenv("MODE")? getenv("MODE"):"ONESIDE";
    { int (*T)[16]= xs[0]=='T'? TT:TU; nX= xs.size()>1? 15:16; for(int i=0;i<nX;i++) for(int j=0;j<nX;j++) AX[i][j]= i==j? -1: T[i][j]; }
    { int (*T)[16]= ys[0]=='T'? TT:TU; nY= ys.size()>1? 15:16; for(int i=0;i<nY;i++) for(int j=0;j<nY;j++) BY[i][j]= i==j? -1: (T[i][j]==1? 0:T[i][j]); }
    // 三角形がないことの確認
    for(int i=0;i<16;i++) for(int j=i+1;j<16;j++) for(int k=j+1;k<16;k++){
        if(TU[i][j]==TU[i][k] && TU[i][j]==TU[j][k]){ fprintf(stderr,"U に単色三角形\n"); return 2; }
        if(TT[i][j]==TT[i][k] && TT[i][j]==TT[j][k]){ fprintf(stderr,"T に単色三角形\n"); return 2; } }
    // 埋め込み先の表。tgZ：色0のない表（色 1,2,3。N_0(y) 用）。tgO：色1のない表（色 0,2,3。N_1(x) 用）
    vector<Tg> tgZ, tgO;
    for(int k=0;k<2;k++){ int (*T)[16]= k?TT:TU; Tg g; g.N=16; memset(g.t,-1,sizeof g.t);
        for(int i=0;i<16;i++) for(int j=0;j<16;j++) if(i!=j) g.t[i][j]=T[i][j]; tgZ.push_back(g);
        Tg h; h.N=16; memset(h.t,-1,sizeof h.t);
        for(int i=0;i<16;i++) for(int j=0;j<16;j++) if(i!=j) h.t[i][j]= T[i][j]==1? 0:T[i][j];
        int p[5];
        for(p[0]=0;p[0]<16;p[0]++)for(p[1]=p[0]+1;p[1]<16;p[1]++)for(p[2]=p[1]+1;p[2]<16;p[2]++)for(p[3]=p[2]+1;p[3]<16;p[3]++){
            bool ok=true; int e2=0; for(int i=0;i<4&&ok;i++) for(int j=i+1;j<4;j++){ int v=h.t[p[i]][p[j]]; if(v==0){ ok=false; break; } if(v==2) e2++; }
            if(!ok) continue;
            if(e2==3) h.paths.push_back(1<<p[0]|1<<p[1]|1<<p[2]|1<<p[3]);
            for(p[4]=p[3]+1;p[4]<16;p[4]++){ bool ok5=true; for(int i=0;i<4;i++) if(h.t[p[i]][p[4]]==0){ ok5=false; break; }
                if(ok5) h.pens.push_back(1<<p[0]|1<<p[1]|1<<p[2]|1<<p[3]|1<<p[4]); } }
        tgO.push_back(h); }
    bool mixed= mode=="MIXED"; vector<Tg> tgP;
    auto addSets=[&](Tg& h){ int N=h.N; int p[5];
        for(p[0]=0;p[0]<N;p[0]++)for(p[1]=p[0]+1;p[1]<N;p[1]++)for(p[2]=p[1]+1;p[2]<N;p[2]++)for(p[3]=p[2]+1;p[3]<N;p[3]++){
            bool ok=true; int e2=0; for(int i=0;i<4&&ok;i++) for(int j=i+1;j<4;j++){ int v=h.t[p[i]][p[j]]; if(v==0){ ok=false; break; } if(v==2) e2++; }
            if(!ok) continue;
            if(e2==3) h.paths.push_back(1<<p[0]|1<<p[1]|1<<p[2]|1<<p[3]);
            for(p[4]=p[3]+1;p[4]<N;p[4]++){ bool ok5=true; for(int i=0;i<4;i++) if(h.t[p[i]][p[4]]==0){ ok5=false; break; }
                if(ok5) h.pens.push_back(1<<p[0]|1<<p[1]|1<<p[2]|1<<p[3]|1<<p[4]); } } };
    if(mixed){ const char* fn=getenv("K14"); if(!fn){ fprintf(stderr,"MIXED には K14（14頂点の表の一覧）が要る\n"); return 2; }
        tgP=tgO; ifstream f(fn); string l; int mp[3]={0,2,3};
        while(getline(f,l)){ if(l.empty()) continue; string t=l.substr(l.find_last_of(' ')+1); if(t.size()<91){ fprintf(stderr,"14頂点の表の行が短い\n"); return 2; }
            Tg g; g.N=14; memset(g.t,-1,sizeof g.t); int p=0;
            for(int i=0;i<14;i++) for(int j=0;j<i;j++){ g.t[i][j]=g.t[j][i]=mp[t[p]-'0']; p++; }
            for(int i=0;i<14;i++) for(int j=i+1;j<14;j++) for(int k=j+1;k<14;k++) if(g.t[i][j]==g.t[i][k] && g.t[i][j]==g.t[j][k]){ fprintf(stderr,"14頂点の表に単色三角形\n"); return 2; }
            addSets(g); tgP.push_back(g); }
        long long np=0; for(auto& g:tgP) if(g.N==14) np+=g.pens.size();
        printf("14頂点の表 %zu 種類（色0のない5点の総数 %lld）\n",tgP.size()-2,np); }
    printf("表：X＝%s（%d頂点）、Y＝%s（%d頂点）。1色のない表の中の五角形 U %zu・T %zu、4点の道 U %zu・T %zu\n",xs.c_str(),nX,ys.c_str(),nY,tgO[0].pens.size(),tgO[1].pens.size(),tgO[0].paths.size(),tgO[1].paths.size());
    // W_y と、条件(3)の表 S1、条件(4)の表 S2
    vector<vector<int>> Wy(nY); vector<vector<char>> S1(nY); vector<vector<u64>> S2[4]; int a0[16];
    for(int m=1;m<=3;m++) S2[m].resize(nY);
    for(int y=0;y<nY;y++){
        for(int z=0;z<nY;z++) if(z!=y && BY[y][z]==0) Wy[y].push_back(z);
        int a=Wy[y].size(); a0[y]=a; if(a>5){ fprintf(stderr,"W_y が6以上\n"); return 2; }
        int sz=1<<(2*a); S1[y].assign(sz,0); for(int m=1;m<=3;m++) S2[m][y].assign(((size_t)sz*sz+63)/64,0);
        for(int t=0;t<2;t++){ int (*T)[16]= t?TT:TU; vector<int> img;
            function<void(int)> rec=[&](int i){
                if(i==a){ int vec[16]; bool fr[16];
                    for(int u=0;u<16;u++){ fr[u]=true; for(int p:img) if(p==u) fr[u]=false; int v=0; for(int k=0;k<a;k++) v|=(fr[u]? T[u][img[k]]:0)<<(2*k); vec[u]=v; }
                    for(int u=0;u<16;u++) if(fr[u]){ S1[y][vec[u]]=1;
                        for(int w=0;w<16;w++) if(w!=u&&fr[w]){ size_t b=(size_t)vec[u]*sz+vec[w]; S2[T[u][w]][y][b>>6]|=1ULL<<(b&63); } }
                    return; }
                for(int p=0;p<16;p++){ bool ok=true; for(int j=0;j<i&&ok;j++) if(img[j]==p || T[p][img[j]]!=BY[Wy[y][i]][Wy[y][j]]) ok=false;
                    if(ok){ img.push_back(p); rec(i+1); img.pop_back(); } } };
            rec(0); } }
    // 行の候補
    vector<Row> R; int n5=0;
    auto addRows=[&](const vector<int>& S){
        int rest[16],nr=0; for(int v=0;v<nY;v++){ bool in=false; for(int s:S) if(s==v) in=true; if(!in) rest[nr++]=v; }
        int f[16];
        function<void(int)> rec=[&](int i){
            if(i==nr){ Row row; memset(&row,0,sizeof row); for(int s:S) row.c[s]=0; for(int k=0;k<nr;k++) row.c[rest[k]]=f[k];
                for(int y:S){ int v=0; for(size_t k=0;k<Wy[y].size();k++) v|=row.c[Wy[y][k]]<<(2*k); if(!S1[y][v]) return; row.V[y]=v; }
                for(int y=0;y<nY;y++) row.M[(int)row.c[y]]|=1<<y; row.nz=(char)S.size();
                R.push_back(row); return; }
            for(int c=1;c<=3;c++){ bool ok=true;
                if(c>=2) for(int j=0;j<i&&ok;j++) if(f[j]==c && BY[rest[i]][rest[j]]==c) ok=false;
                if(ok){ f[i]=c; rec(i+1); } } };
        rec(0); };
    { int p[5];
      for(p[0]=0;p[0]<nY;p[0]++)for(p[1]=p[0]+1;p[1]<nY;p[1]++)for(p[2]=p[1]+1;p[2]<nY;p[2]++)for(p[3]=p[2]+1;p[3]<nY;p[3]++)for(p[4]=p[3]+1;p[4]<nY;p[4]++){
        bool ind=true; for(int i=0;i<5&&ind;i++)for(int j=i+1;j<5;j++) if(BY[p[i]][p[j]]==0){ind=false;break;}
        if(ind) addRows(vector<int>(p,p+5)); }
      n5=R.size();
      for(p[0]=0;p[0]<nY;p[0]++)for(p[1]=p[0]+1;p[1]<nY;p[1]++)for(p[2]=p[1]+1;p[2]<nY;p[2]++)for(p[3]=p[2]+1;p[3]<nY;p[3]++){
        bool ind=true; int e2=0; for(int i=0;i<4&&ind;i++)for(int j=i+1;j<4;j++){ if(BY[p[i]][p[j]]==0){ind=false;break;} if(BY[p[i]][p[j]]==2) e2++; }
        if(ind && e2==3) addRows(vector<int>(p,p+4)); } }
    int n=R.size(); int W=(n+63)/64; if(W==0) W=1;
    printf("行の候補 %d（0が5個 %d、4個 %d） （%.1f秒）\n",n,n5,n-n5,now()); fflush(stdout);
    auto packOn=[&](const Row& r,int S)->u64{ u64 v=0; int e=0; for(int y=0;y<nY;y++) if(S>>y&1){ v|=(u64)r.c[y]<<(2*e); e++; } return v; };
    // 条件(5)：S（列の集合）と、大きさ q の「色0のない五角形／4点の道」を1色のない表に入れたときの、その頂点から S への並びの集合
    map<int,Allowed> AL[2][2]; long long fullCount=0;
    auto getAL=[&](int L,int q,int S)->Allowed&{ auto& mp=AL[L][q-4]; auto it=mp.find(S); if(it!=mp.end()) return it->second;
        Allowed al; al.any=false; vector<int> ysv; for(int y=0;y<nY;y++) if(S>>y&1) ysv.push_back(y); int s=ysv.size();
        const vector<Tg>& TG= L? tgP:tgO; unordered_set<K192,K192H> fullSeen;
        for(size_t ti=0;ti<TG.size();ti++){ const Tg& T=TG[ti]; if(s+q>T.N) continue; int img[16]; int used=0; bool hit=false;
            function<void(int)> rec=[&](int i){
                if(i==s){ const vector<int>& sets= q==5? T.pens:T.paths;
                    for(int P:sets) if((P&used)==0){ al.any=true; hit=true;
                        // P の頂点を色2の輪（道）の順に並べる
                        int ord[5], cnt=0, start=-1;
                        if(q==5){ for(int u=0;u<T.N;u++) if(P>>u&1){ start=u; break; } }
                        else { for(int u=0;u<T.N&&start<0;u++) if(P>>u&1){ int d2=0; for(int w=0;w<T.N;w++) if(w!=u && (P>>w&1) && T.t[u][w]==2) d2++; if(d2==1) start=u; } }
                        ord[cnt++]=start; int prev=-1, cur=start;
                        while(cnt<q){ int nx=-1; for(int w=0;w<T.N;w++) if(w!=cur && w!=prev && (P>>w&1) && T.t[cur][w]==2){ nx=w; break; } if(nx<0){ fprintf(stderr,"輪（道）をたどれない\n"); exit(2); } ord[cnt++]=nx; prev=cur; cur=nx; }
                        array<u64,5> tp={0,0,0,0,0};
                        for(int e=0;e<q;e++){ int u=ord[e]; u64 v=0; for(int k=0;k<s;k++) v|=(u64)T.t[u][img[k]]<<(2*k); al.vecs.insert(v); tp[e]=v; }
                        Bits kb; bool fits=true; for(int e=0;e<5&&fits;e++) fits=kb.put(tp[e],2*s+2);
                        if(!fits){ fprintf(stderr,"並びの組が鍵に入らない\n"); exit(2); }
                        if(fullSeen.insert(kb.key()).second) al.full.push_back(tp); }
                    return; }
                for(int p=0;p<T.N;p++){ if(used>>p&1) continue; bool ok=true; for(int j=0;j<i&&ok;j++) if(T.t[p][img[j]]!=BY[ysv[i]][ysv[j]]) ok=false;
                    if(ok){ img[i]=p; used|=1<<p; rec(i+1); used&=~(1<<p); } } };
            rec(0); if(hit) al.tabs.push_back((int)ti); }
        for(size_t t=0;t<al.full.size();t++) for(int e=0;e<q;e++) al.byVec[al.full[t][e]].push_back({(int)t,e});
        fullCount+=al.full.size();
        return mp.emplace(S,move(al)).first->second; };
    // X の各頂点の、色1の相手の数
    int qn[16]; for(int x=0;x<nX;x++){ qn[x]=0; for(int q=0;q<nX;q++) if(q!=x && AX[x][q]==1) qn[x]++; if(qn[x]!=4&&qn[x]!=5){ fprintf(stderr,"Q_x の大きさが4でも5でもない\n"); return 2; } }
    // Q_x を、色2の輪（5人）または道（4人）の順に並べる
    int qord[16][5];
    for(int x=0;x<nX;x++){ int Qm=0; for(int q=0;q<nX;q++) if(q!=x && AX[x][q]==1) Qm|=1<<q; int start=-1;
        if(qn[x]==5){ for(int u=0;u<nX;u++) if(Qm>>u&1){ start=u; break; } }
        else { for(int u=0;u<nX&&start<0;u++) if(Qm>>u&1){ int d2=0; for(int w=0;w<nX;w++) if(w!=u && (Qm>>w&1) && AX[u][w]==2) d2++; if(d2==1) start=u; } }
        if(start<0){ fprintf(stderr,"Q_x の形が輪でも道でもない\n"); return 2; }
        int cnt=0; qord[x][cnt++]=start; int prev=-1, cur=start;
        while(cnt<qn[x]){ int nx=-1; for(int w=0;w<nX;w++) if(w!=cur && w!=prev && (Qm>>w&1) && AX[cur][w]==2){ nx=w; break; } if(nx<0){ fprintf(stderr,"Q_x をたどれない\n"); return 2; } qord[x][cnt++]=nx; prev=cur; cur=nx; }
        // 確認：並べた順で、隣どうしが色2、それ以外が色3
        for(int a=0;a<qn[x];a++) for(int b=a+1;b<qn[x];b++){ bool adj= (b==a+1) || (qn[x]==5 && a==0 && b==4); if(AX[qord[x][a]][qord[x][b]]!=(adj?2:3)){ fprintf(stderr,"Q_x の色が輪（道）の形でない\n"); return 2; } } }
    // 頂点の種類（Q が4人か5人か）ごとに、置ける行
    vector<u64> alive[2]; long long nAlive[2]={0,0};
    auto isLong=[&](int i)->int{ return (mixed && R[i].nz==5)? 1:0; };
    for(int k=0;k<2;k++){ alive[k].assign(W,0); for(int i=0;i<n;i++) if(getAL(isLong(i),4+k,R[i].M[1]).any){ alive[k][i>>6]|=1ULL<<(i&63); nAlive[k]++; } }
    printf("1行だけの条件で置ける行：Q が4人の頂点 %lld、5人の頂点 %lld （%.1f秒）\n",nAlive[0],nAlive[1],now()); fflush(stdout);
    // ビットの表
    vector<vector<u64>> NotC[4]; for(int m=1;m<=3;m++){ NotC[m].assign(nY, vector<u64>(W,0)); for(int y=0;y<nY;y++) for(int i=0;i<n;i++) if(R[i].c[y]!=m) NotC[m][y][i>>6]|=1ULL<<(i&63); }
    unordered_map<int,vector<u64>> Gm;
    auto getG=[&](int y,int m,int v)->const vector<u64>&{
        int key=(y*4+m)*1024+v; auto it=Gm.find(key); if(it!=Gm.end()) return it->second;
        vector<u64> b(W,0); int sz=1<<(2*a0[y]);
        for(int j=0;j<n;j++){ bool ok= R[j].c[y]!=0; if(!ok){ size_t q=(size_t)v*sz+R[j].V[y]; ok= S2[m][y][q>>6]>>(q&63)&1; } if(ok) b[j>>6]|=1ULL<<(j&63); }
        return Gm.emplace(key,move(b)).first->second; };
    map<int,vector<u64>> Fw[2][2];
    auto getFw=[&](int L,int q,int S)->const vector<u64>&{ auto& mp=Fw[L][q-4]; auto it=mp.find(S); if(it!=mp.end()) return it->second;
        vector<u64> b(W,0); const Allowed& al=getAL(L,q,S); for(int j=0;j<n;j++) if(al.vecs.count(packOn(R[j],S))) b[j>>6]|=1ULL<<(j&63);
        return mp.emplace(S,move(b)).first->second; };
    map<int,vector<int>> rowsByOnes; for(int i=0;i<n;i++) rowsByOnes[R[i].M[1]*2+isLong(i)].push_back(i);
    unordered_map<int,vector<u64>> revC;
    auto getRev=[&](int i,int q)->const vector<u64>&{ int key=i*2+(q-4); auto it=revC.find(key); if(it!=revC.end()) return it->second;
        vector<u64> rv(W,0); const Row& ri=R[i];
        for(auto& kv: rowsByOnes){ int S=kv.first>>1, L=kv.first&1; if(getAL(L,q,S).vecs.count(packOn(ri,S))) for(int j:kv.second) rv[j>>6]|=1ULL<<(j&63); }
        return revC.emplace(key,move(rv)).first->second; };
    // 行 i を「Q が qa 人の頂点」に置いたとき、色 m で結ぶ「Q が qb 人の頂点」に置ける行の集合
    unordered_map<long long,vector<u64>> compC; size_t compCap=(size_t)(2.5e9/(W*8.0)); if(compCap<64) compCap=64; long long compMade=0;
    auto getCompat=[&](int i,int m,int qa,int qb)->const vector<u64>&{
        long long key= m==1? (((long long)i*4+1)*2+(qa-4))*2+(qb-4) : ((long long)i*4+m)*4;
        auto it=compC.find(key); if(it!=compC.end()) return it->second;
        compMade++; const Row& ri=R[i]; vector<u64> o(W,~0ULL);
        for(int y=0;y<nY;y++){
            if(ri.c[y]==m){ const vector<u64>& q=NotC[m][y]; for(int k=0;k<W;k++) o[k]&=q[k]; }                         // (4) 前半
            else if(ri.c[y]==0){ const vector<u64>& q=getG(y,m,ri.V[y]); for(int k=0;k<W;k++) o[k]&=q[k]; } }         // (4) 後半
        if(m==1){ const vector<u64>& q=getFw(isLong(i),qa,ri.M[1]); for(int k=0;k<W;k++) o[k]&=q[k];                               // (5) 自分を中心
                  const vector<u64>& q2=getRev(i,qb); for(int k=0;k<W;k++) o[k]&=q2[k]; }                                 // (5) 相手を中心
        return compC.emplace(key,move(o)).first->second; };

    // Y の色を保つ自己同型
    vector<vector<int>> autY; { int img[16]; int used=0;
        function<void(int)> rec=[&](int i){ if(i==nY){ autY.push_back(vector<int>(img,img+nY)); return; }
            for(int p=0;p<nY;p++){ if(used>>p&1) continue; bool ok=true; for(int j=0;j<i&&ok;j++) if(BY[p][img[j]]!=BY[i][j]) ok=false;
                if(ok){ img[i]=p; used|=1<<p; rec(i+1); used&=~(1<<p); } } };
        rec(0); }
    unordered_map<u64,int> rowIndex; auto rowKey=[&](const signed char* c)->u64{ u64 v=0; for(int y=0;y<nY;y++) v|=(u64)c[y]<<(2*y); return v; };
    for(int i=0;i<n;i++) rowIndex[rowKey(R[i].c)]=i;
    vector<char> isRep(n,1);
    if(!getenv("NOSYM")) for(int i=0;i<n;i++) for(auto& g: autY){ signed char c2[16]; for(int y=0;y<nY;y++) c2[g[y]]=R[i].c[y];
        auto it=rowIndex.find(rowKey(c2)); if(it==rowIndex.end()){ fprintf(stderr,"自己同型で行の集合が閉じていない\n"); return 2; }
        if(it->second<i){ isRep[i]=0; break; } }
    // 根の頂点：Q が5人の頂点のうち番号が最小
    int x0=-1; for(int x=0;x<nX;x++) if(qn[x]==5){ x0=x; break; }
    vector<int> roots; for(int i=0;i<n;i++) if(isRep[i] && (alive[qn[x0]-4][i>>6]>>(i&63)&1)) roots.push_back(i);
    printf("Y の自己同型 %zu。根の頂点 %d、根の行の代表 %zu （%.1f秒）\n",autY.size(),x0,roots.size(),now()); fflush(stdout);
    int from= argc>6? atoi(argv[6]):0, to= argc>7? atoi(argv[7]):(int)roots.size(); if(to>(int)roots.size()) to=roots.size();

    int asg[16]; bool used[16]; for(int i=0;i<16;i++){ asg[i]=-1; used[i]=false; }
    long long nodes=0, tried=0, leaves=0, typeCut=0, colCut=0, sols=0, byDepth[18]; for(int i=0;i<18;i++) byDepth[i]=0; int maxDepth=0; bool timeout=false;
    vector<vector<vector<u64>>> dom(17, vector<vector<u64>>(16, vector<u64>(W,0)));
    static signed char e16[17][16];
    unordered_map<K192,char,K192H> typeMemo, colMemo; long long memoHit=0, memoMiss=0;
    bool noDeepL= getenv("NODEEPL")!=nullptr;   // 対照用：長い行には (6) を課さない（2行の条件だけ）
    bool useTable= getenv("NOTABLE")==nullptr, crossCheck= getenv("CROSS")!=nullptr; long long tableQ=0, crossN=0, crossBad=0;
    int e16Min= getenv("E16MIN")? atoi(getenv("E16MIN")):2, e14Min= getenv("E14MIN")? atoi(getenv("E14MIN")):2; bool forceDeep=false; long long deepL=0; double deepLt=0;
    // (6) x を中心とする条件
    auto typeEmb=[&](int x)->bool{ const Row& rx=R[asg[x]]; int S=rx.M[1]; int sN=__builtin_popcount(S);
        int na=0; for(int q=0;q<nX;q++) if(q!=x && AX[x][q]==1 && asg[q]>=0) na++;
        int L=isLong(asg[x]); if(L && noDeepL) return true; if(!forceDeep && na<(L? e14Min:e16Min)) return true;
        Bits kb; bool hk= kb.put(x,4) && kb.put(asg[x],20);
        for(int q=0;q<nX&&hk;q++) if(q!=x && AX[x][q]==1){ if(asg[q]>=0) hk= kb.put(1,1) && kb.put(packOn(R[asg[q]],S),2*sN); else hk= kb.put(0,1) && kb.put(0,2*sN); }
        if(hk){ auto it=typeMemo.find(kb.key()); if(it!=typeMemo.end()){ memoHit++; return it->second; } memoMiss++; }
        if(useTable){   // 表引き：決まった人の並びが、どれかの組の、輪（道）の向きを合わせた位置に一致するか
            const Allowed& al=getAL(L,qn[x],S); int Q=qn[x]; u64 v[5]; bool as[5]; int k0=-1;
            for(int e=0;e<Q;e++){ int q=qord[x][e]; as[e]= asg[q]>=0; v[e]= as[e]? packOn(R[asg[q]],S):0; if(as[e]&&k0<0) k0=e; }
            bool r=false;
            if(k0<0) r=al.any;
            else { auto it=al.byVec.find(v[k0]);
                if(it!=al.byVec.end()) for(auto& pr: it->second){ const array<u64,5>& tp=al.full[pr.first]; int p=pr.second;
                    for(int refl=0;refl<2&&!r;refl++){ bool ok=true;
                        for(int e=0;e<Q&&ok;e++) if(as[e]){ int pos;
                            if(Q==5) pos= refl? ((p+k0-e)%5+5)%5 : ((e+p-k0)%5+5)%5;
                            else { if(refl? (p!=3-k0):(p!=k0)){ ok=false; break; } pos= refl? 3-e:e; }
                            if(tp[pos]!=v[e]) ok=false; }
                        if(ok) r=true; }
                    if(r) break; } }
            tableQ++;
            if(crossCheck){ int kind[28], id[28], nv=0; signed char m[28][28];
                for(int y=0;y<nY;y++) if(rx.c[y]==1){ kind[nv]=0; id[nv]=y; nv++; }
                for(int q=0;q<nX;q++) if(q!=x && AX[x][q]==1){ kind[nv]=1; id[nv]=q; nv++; }
                bool r2=false;
                if(nv<=16){ for(int i=0;i<nv;i++) for(int j=0;j<i;j++){ int cc;
                        if(kind[i]==1&&kind[j]==1) cc=AX[id[i]][id[j]];
                        else if(kind[i]==0&&kind[j]==0) cc=BY[id[i]][id[j]];
                        else { int q= kind[i]==1? id[i]:id[j], y= kind[i]==1? id[j]:id[i]; cc= asg[q]>=0? R[asg[q]].c[y] : -1; }
                        m[i][j]=m[j][i]=(signed char)cc; }
                    r2=embedRaw(L? tgP:tgO,nv,m); }
                crossN++; if(r2!=r){ crossBad++; if(crossBad<=5) fprintf(stderr,"表引きと埋め込みが食い違い：x=%d 行=%d 表引き=%d 埋め込み=%d\n",x,asg[x],(int)r,(int)r2); } }
            if(hk) typeMemo.emplace(kb.key(),(char)r); return r; }
        int kind[28], id[28], nv=0; signed char m[28][28];
        // 入れる順：S の列、行が決まった Q の人、まだの人（色が多く分かっているものを先に置くと速い）
        for(int y=0;y<nY;y++) if(rx.c[y]==1){ kind[nv]=0; id[nv]=y; nv++; }
        for(int q=0;q<nX;q++) if(q!=x && AX[x][q]==1 && asg[q]>=0){ kind[nv]=1; id[nv]=q; nv++; }
        for(int q=0;q<nX;q++) if(q!=x && AX[x][q]==1 && asg[q]<0){ kind[nv]=1; id[nv]=q; nv++; }
        bool r;
        if(nv>16) r=false; else {
            for(int i=0;i<nv;i++) for(int j=0;j<i;j++){ int cc;
                if(kind[i]==1&&kind[j]==1) cc=AX[id[i]][id[j]];
                else if(kind[i]==0&&kind[j]==0) cc=BY[id[i]][id[j]];
                else { int q= kind[i]==1? id[i]:id[j], y= kind[i]==1? id[j]:id[i]; cc= asg[q]>=0? R[asg[q]].c[y] : -1; }
                m[i][j]=m[j][i]=(signed char)cc; }
            if(L){ double q0=now(); r=embedRaw(tgP,nv,m,&getAL(1,qn[x],S).tabs); deepL++; deepLt+=now()-q0; } else r=embedRaw(tgO,nv,m); }
        if(hk) typeMemo.emplace(kb.key(),(char)r); return r; };
    // (7) y を中心とする条件
    auto colEmbed=[&](int y)->bool{ int cnt=0, mask=0; for(int x=0;x<nX;x++) if(asg[x]>=0 && R[asg[x]].c[y]==0){ mask|=1<<x; cnt++; }
        if(a0[y]+cnt>16) return false;
        Bits kb; bool hk= kb.put(y,4) && kb.put(mask,16); for(int x=0;x<nX&&hk;x++) if(mask>>x&1) hk=kb.put(R[asg[x]].V[y],10);
        if(hk){ auto it=colMemo.find(kb.key()); if(it!=colMemo.end()){ memoHit++; return it->second; } memoMiss++; }
        int kind[28], id[28], nv=0; signed char m[28][28];
        for(int z:Wy[y]){ kind[nv]=0; id[nv]=z; nv++; }
        for(int x=0;x<nX;x++) if(mask>>x&1){ kind[nv]=1; id[nv]=x; nv++; }
        for(int i=0;i<nv;i++) for(int j=0;j<i;j++){ int cc;
            if(kind[i]==1&&kind[j]==1) cc=AX[id[i]][id[j]];
            else if(kind[i]==0&&kind[j]==0) cc=BY[id[i]][id[j]];
            else { int x= kind[i]==1? id[i]:id[j], z= kind[i]==1? id[j]:id[i]; cc=R[asg[x]].c[z]; }
            m[i][j]=m[j][i]=(signed char)cc; }
        bool r=embedRaw(tgZ,nv,m); if(hk) colMemo.emplace(kb.key(),(char)r); return r; };
    FILE* solf= getenv("SOLS")? fopen(getenv("SOLS"),"a"):nullptr;
    auto leaf=[&]()->bool{ leaves++; forceDeep=true; bool ok=true;
        for(int x=0;x<nX&&ok;x++) if(!typeEmb(x)) ok=false;
        for(int y=0;y<nY&&ok;y++) if(!colEmbed(y)) ok=false;
        // 念のため、単色三角形を直接確かめる
        for(int x=0;x<nX&&ok;x++){ const Row& r=R[asg[x]];
            for(int y=0;y<nY&&ok;y++) for(int z=y+1;z<nY;z++) if(r.c[y]==r.c[z] && BY[y][z]==r.c[y]){ ok=false; break; }
            for(int q=x+1;q<nX&&ok;q++) for(int y=0;y<nY;y++) if(r.c[y]==AX[x][q] && R[asg[q]].c[y]==AX[x][q]){ ok=false; break; } }
        forceDeep=false; return ok; };
    long long rootDone=0;
    function<void(int)> rec=[&](int depth){
        nodes++; byDepth[depth]++; if(depth>maxDepth) maxDepth=depth;
        if((nodes&0xFF)==0 && now()>tl){ timeout=true; return; }
        if(depth==nX){ if(leaf()){ sols++;
                if(getenv("FIRST")) timeout=true;
                if(solf){ fprintf(solf,"%s\t%s",xs.c_str(),ys.c_str()); for(int x=0;x<nX;x++){ fputc('\t',solf); for(int y=0;y<nY;y++) fputc('0'+R[asg[x]].c[y],solf); } fputc('\n',solf); fflush(solf); } }
            return; }
        int bx=-1; long bc=LONG_MAX;
        if(depth==0) bx=x0;
        else for(int x=0;x<nX;x++) if(!used[x]){ long c=0; for(int w=0;w<W;w++) c+=__builtin_popcountll(dom[depth][x][w]); if(c<bc){bc=c;bx=x;} }
        if(bx<0 || bc==0) return;
        used[bx]=true; int d=depth+1;
        for(int w=0;w<W && !timeout;w++){ u64 dd=dom[depth][bx][w];
            while(dd && !timeout){ int b=__builtin_ctzll(dd); dd&=dd-1; int i=w*64+b; bool ok=true; tried++;
                if((tried&0xFFF)==0 && now()>tl){ timeout=true; break; }
                if(compC.size()+8>compCap) compC.clear();
                for(int x=0;x<nX&&ok;x++) if(!used[x]){ const vector<u64>& c=getCompat(i,AX[bx][x],qn[bx],qn[x]); u64 any=0; vector<u64>& o=dom[d][x]; const vector<u64>& s=dom[depth][x];
                    for(int k=0;k<W;k++){ u64 v=s[k]&c[k]; o[k]=v; any|=v; }
                    if(!any) ok=false; }
                if(!ok) continue;
                asg[bx]=i;
                memcpy(e16[d],e16[depth],sizeof e16[d]); e16[d][bx]=2;
                for(int x=0;x<nX;x++) if(x!=bx && asg[x]>=0 && AX[x][bx]==1) e16[d][x]=2;
                for(int x=0;x<nX&&ok;x++) if(asg[x]>=0 && e16[d][x]==2){ if(typeEmb(x)) e16[d][x]=1; else { ok=false; typeCut++; } }
                if(ok) for(int y=0;y<nY&&ok;y++) if(R[i].c[y]==0 && !colEmbed(y)){ ok=false; colCut++; }
                if(ok) rec(d);
                if(depth==0 && !timeout) rootDone++;
                asg[bx]=-1; } }
        used[bx]=false; asg[bx]=-1; };
    for(int x=0;x<nX;x++){ e16[0][x]=2; const vector<u64>& al=alive[qn[x]-4]; for(int k=0;k<W;k++) dom[0][x][k]=al[k]; }
    for(int k=0;k<W;k++) dom[0][x0][k]=0;
    for(int t=from;t<to;t++){ int i=roots[t]; dom[0][x0][i>>6]|=1ULL<<(i&63); }
    if(n>0) rec(0);
    const char* res= sols? "解あり" : (timeout? "時間切れ":"解なし");
    printf("結果\t%s\t%s\t%s\t%s\t行%d\t根%d〜%d（済み%lld）\t節%lld\t試した値%lld\t葉%lld\t(6)で打切り%lld\t(7)で打切り%lld\t解%lld\t埋め込み%lld\t%.1f秒\n",
        mode.c_str(),xs.c_str(),ys.c_str(),res,n,from,to,rootDone,nodes,tried,leaves,typeCut,colCut,sols,embCalls,now());
    printf("深さごとの節点:"); for(int i=0;i<=maxDepth;i++) printf(" %lld",byDepth[i]); printf("\n");
    printf("表引き %lld 回（並びの組の総数 %lld）。埋め込みとの照合 %lld 回、食い違い %lld\n",tableQ,fullCount,crossN,crossBad);
    printf("覚え：当たり %lld、外れ %lld。両立の集合を作った回数 %lld。長い行の埋め込み %lld 回 %.1f秒\n",memoHit,memoMiss,compMade,deepL,deepLt);
    return 0; }
