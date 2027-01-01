// Second implementation of the row-pair argument. No maps, bit masks,
// row ordering or orbits are imported from grid14. Only U.txt, T.txt
// and the catalogue of labelled triples on 14 vertices are input.
// clang++ -O3 -Wall -std=c++17 rectangular.cpp -o /private/tmp/rect
// Usage: rect low-index high-index min-column maximum-nodes
// 0..650 are the 14-point templates, 651..654 are U-,T-,U,T (15,15,16,16).
#ifdef NDEBUG
#error assertions are part of this computation
#endif
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <ctime>
#include <cstdio>
#include <vector>
#include <map>
#include <set>
#include <memory>
#include <string>
#include <fstream>
using namespace std;
using u64=uint64_t;
struct Col {
    int n;
    int a[16][16]{};
    void validate(int forbidden){
        for(int i=0;i<n;++i){
            assert(a[i][i]==4);
            for(int j=0;j<i;++j){
                int b=a[i][j];assert(b==a[j][i]&&b!=forbidden&&0<=b&&b<4);
                for(int k=0;k<j;++k)assert(b!=a[i][k]||b!=a[j][k]);
            }
        }
    }
} X[2],Y,Ys[655];
void read_tables(){
    for(int h=0;h<2;++h){
        ifstream in(h?"T.txt":"U.txt");
        X[h].n=16;
        for(int i=0;i<16;++i){
            string v;in>>v;assert(v.size()==16);
            for(int j=0;j<16;++j)X[h].a[i][j]=v[j]-'0'+1;
        }
        X[h].validate(0);
        for(int m:{15,16}){
            Col& H=Ys[651+h+(m-15)*2];H=X[h];H.n=m;
            for(auto&r:H.a)for(int &v:r)if(v==1)v=0;
            H.validate(1);
        }
    }
    ifstream in("検査記録/14色名固定.txt");
    for(int q=0;q<651;++q){
        string z,f;
        for(int k=0;k<4;k++)in>>f;
        in>>z;assert(z.size()==91);
        Col&H=Ys[q];H.n=14;
        int p=0;
        for(int i=0;i<14;++i){
            H.a[i][i]=4;
            for(int j=0;j<i;++j)H.a[i][j]=H.a[j][i]=int(string("023").at(z[p++]-'0')-'0');
        }
        H.validate(1);
    }
    string z;assert(!(in>>z));
}
struct Rights{
    bool individual[243]{};
    unsigned char between[243][243]{};
    void fill(const vector<int>& W, const Col& K, int d, int *places,int used){
        if(d<int(W.size())){
            for(int x=0;x<16;++x)if(!(used>>x&1)){
                bool ok=true;
                for(int k=0;k<d;++k)if(K.a[x][places[k]]!=Y.a[W[d]][W[k]])ok=false;
                if(ok){places[d]=x;fill(W,K,d+1,places,used|(1<<x));}
            }
            return;
        }
        int code[16];
        for(int x=0;x<16;++x)if(!(used>>x&1)){
            int v=0;
            for(int j=0;j<d;++j)v=v*3+K.a[x][places[j]]-1;
            assert(v>=0&&v<243);code[x]=v;individual[v]=true;
        }
        for(int x=0;x<16;++x)if(!(used>>x&1))
            for(int y=0;y<16;++y)if(x!=y&&!(used>>y&1))
                between[code[x]][code[y]]|=1<<K.a[x][y];
    }
};
map<string,unique_ptr<Rights>> cache;
vector<int> W[16];Rights* law[16];
int doubleEdges;
void prepare(){
    doubleEdges=0;
    for(int i=0;i<Y.n;i++){
        W[i].clear();
        for(int j=0;j<Y.n;j++)if(Y.a[i][j]==0)W[i].push_back(j);
        assert(W[i].size()>=3&&W[i].size()<=5);doubleEdges+=W[i].size();
        string key;
        for(int x:W[i])for(int y:W[i])key+=(char)('0'+Y.a[x][y]);
        auto& L=cache[key];
        if(!L){
            L=make_unique<Rights>();
            int f[5];
            for(const Col& K:X)L->fill(W[i],K,0,f,0);
        }
        law[i]=L.get();
    }
}
struct Row{
    uint16_t mask[4]{};
    unsigned char code[16]{};
    int weight=0;
};
vector<Row> R;
int val[16];
void build(int p,int z){
    if(z>5||z+Y.n-p<5)return;
    if(p<Y.n){
        for(int c=0;c<4;++c){
            bool fits=true;
            for(int i=0;i<p;++i)if(val[i]==c&&Y.a[p][i]==c){fits=false;break;}
            if(fits){val[p]=c;build(p+1,z+(c==0));}
        }
        return;
    }
    assert(z==5);
    Row a;
    for(int i=0;i<p;++i){
        a.mask[val[i]]|=1u<<i;
        if(val[i]==1)++a.weight;
        if(val[i]==0){
            int v=0;
            for(int j:W[i]){assert(val[j]);v=v*3+val[j]-1;}
            if(!law[i]->individual[v])return;
            a.code[i]=v;
        }
    }
    R.push_back(a);
}
int link(const Row&u,const Row&v){
    int s=14;
    for(int c=1;c<=3;c++)if(u.mask[c]&v.mask[c])s^=1<<c;
    unsigned z=u.mask[0]&v.mask[0];
    while(z&&s){
        int q=__builtin_ctz(z);z&=z-1;
        s&=law[q]->between[u.code[q]][v.code[q]];
    }
    return s;
}
int n,banks;
vector<u64> B;
inline u64* bits(int x,int c){return B.data()+((size_t)x*3+c-1)*banks;}
struct Opt{
    vector<u64> t;int count;
    void init(bool all=false){
        t.assign(banks,all?~u64(0):0);count=all?n:0;
        if(all&&n%64)t.back()=(u64(1)<<(n%64))-1;
    }
    bool cut(const Opt&old,const u64* row,int minimum){
        count=0;int b=minimum>>6;
        for(int i=0;i<b;i++)t[i]=0;
        for(int i=b;i<banks;i++){
            u64 v=old.t[i]&row[i];
            if(i==b)v&=~u64(0)<<(minimum%64);
            t[i]=v;count+=__builtin_popcountll(v);
        }
        return count!=0;
    }
} opt[17][16];
void matrix(bool preset=false){
    if(!preset){R.clear();build(0,0);}
    n=R.size();banks=(n+63)/64;
    assert(n>0&&n<=30000);
    vector<int> degree(n);
    // Rank vertices in the compatibility relations by DECREASING
    // number of allowed edge colours. No first-row bound except via
    // the transitivity of X below.
    vector<unsigned char> A(n*n);
    for(int i=0;i<n;i++)for(int j=0;j<=i;j++){
        int e=link(R[i],R[j]);A[i*n+j]=A[j*n+i]=e;
        degree[i]+=__builtin_popcount(e);
        if(i!=j)degree[j]+=__builtin_popcount(e);
    }
    vector<int> ord;
    for(int i=0;i<n;++i)ord.push_back(i);
    #ifdef LIGHT_FIRST
    stable_sort(ord.begin(),ord.end(),[&](int i,int j){return degree[i]<degree[j];});
#else
    stable_sort(ord.begin(),ord.end(),[&](int i,int j){return degree[i]>degree[j];});
#endif
    vector<Row> before=R;
    B.assign((size_t)n*3*banks,0);
    for(int i=0;i<n;++i){
        R[i]=before[ord[i]];
        for(int j=0;j<n;j++){
            int e=A[ord[i]*n+ord[j]];
            for(int c=1;c<=3;c++)if(e>>c&1)bits(i,c)[j>>6]|=u64(1)<<(j%64);
        }
    }
    for(int i=0;i<=16;i++)for(auto&v:opt[i])v.init(i==0);
}
bool sends(const Col& K,int src,int d,int used,int* img){
    if(d==16)return true;
    for(int j=0;j<16;++j)if(!(used>>j&1)&&(d!=0||j==src)){
        bool ok=true;
        for(int t=0;t<d;t++)if(K.a[t][d]!=K.a[img[t]][j])ok=false;
        if(ok){
            img[d]=j;
            if(sends(K,src,d+1,used|(1<<j),img))return true;
        }
    }
    return false;
}
int put[16],have[16],low,cap,minF;
long long nodes,limit,admitted;
set<array<uint16_t,16>> profiles;
long long nties=0;
int mingap=999;
bool usegap=false;int flagbin=0;
int difference(const Col&K,const array<uint16_t,16>& Q){
    // First side: ordered x,x' in X joined by 1 with no common 0 in Y.
    // Second side: x in X, y in Y joined by 0, with no x' in X joined
    // to x by 1 and to y by 0. Swapping the centre with x is a bijection.
    int ans=0;
    if(flagbin==1||flagbin==2){
        for(int i=0;i<16;i++){
            int h[16]={};
            for(int j=0;j<16;j++)if(K.a[i][j]==1){
                unsigned common=Q[i]&Q[j];
                if(__builtin_popcount(common)==flagbin)ans++;
                for(;common;common&=common-1)h[__builtin_ctz(common)]++;
            }
            for(int t=0;t<Y.n;t++)if((Q[i]>>t&1)&&h[t]==flagbin)ans--;
        }
        return flagbin==1?-ans:ans;
    }
    for(int i=0;i<16;++i){
        int seen=0;
        for(int j=0;j<16;++j)if(K.a[i][j]==1){
            seen|=Q[j];
            if(!(Q[i]&Q[j]))++ans;
        }
        ans-=__builtin_popcount(Q[i]&~seen);
    }
    return ans;
}
int dfs(const Col&K,int d,int todo,int weight){
    if(++nodes>limit)return -1;
    if(!todo){
        for(int y=0;y<Y.n;++y)if(have[y]<low)return 0;
        ++admitted;
        minF=min(minF,weight);
        if(weight>cap)return 0;
        if(usegap&&weight==cap){
            ++nties;
            array<uint16_t,16>Q;
            for(int k=0;k<16;k++)Q[k]=R[put[k]].mask[0];
            // Only a speed-up. No additional storage is needed for
            // 15- and 16-point exploratory extensions.
            if(Y.n==14 && profiles.size()<12000000 && !profiles.insert(Q).second)return 0;
            int gap=difference(K,Q);
            mingap=min(mingap,gap);
            if(gap>0)return 0;
        }
        return 1;
    }
    if(d>=7&&cap<16*Y.n){
        // Every completion has at least the sum of the cheapest
        // individual options. Use this only on short lists.
        int lower=weight;
        for(int T=todo;T;T&=T-1){
            const Opt& v=opt[d][__builtin_ctz(T)];
            if(v.count>64)continue;
            int mm=Y.n;
            for(int b=0;b<banks;b++)for(u64 a=v.t[b];a;a&=a-1)
                mm=min(mm,R[b*64+__builtin_ctzll(a)].weight);
            lower+=mm;
        }
        if(lower>cap)return 0;
    }
    int x=__builtin_ctz(todo);
    for(int T=todo;T;T&=T-1){
        int j=__builtin_ctz(T);
        if(opt[d][j].count<opt[d][x].count)x=j;
    }
    assert(d||x==0);
    int rest=todo^(1<<x),seq[16],len=0;
    for(int T=rest;T;T&=T-1)seq[len++]=__builtin_ctz(T);
    sort(seq,seq+len,[&](int a,int b){
        return opt[d][a].count*(K.a[x][a]==1?2:3)<opt[d][b].count*(K.a[x][b]==1?2:3);});
    for(int t=0;t<banks;t++){
        for(u64 S=opt[d][x].t[t];S;S&=S-1){
            int i=64*t+__builtin_ctzll(S);
            bool pass=true;
            for(int q=0;q<len;q++){
                int j=seq[q];
                if(!opt[d+1][j].cut(opt[d][j],bits(i,K.a[x][j]),d?0:i)){pass=false;break;}
            }
            if(!pass)continue;
            put[x]=i;
            for(int y=0;y<Y.n;++y)have[y]+=(R[i].mask[1]>>y)&1;
            int ans=dfs(K,d+1,rest,weight+R[i].weight);
            if(ans)return ans;
            for(int y=0;y<Y.n;++y)have[y]-=(R[i].mask[1]>>y)&1;
        }
    }
    return 0;
}
#ifndef RECTANGLE_AS_LIB
int main(int argc,char**argv){
    read_tables();
    for(auto&K:X)for(int i=0;i<16;i++){int f[16];assert(sends(K,i,0,0,f));}
    assert(argc>=5);
    low=atoi(argv[3]);limit=atoll(argv[4]); if(argc>6)flagbin=atoi(argv[6]);
    for(int t=atoi(argv[1]);t<=atoi(argv[2]);t++){
        assert(t>=0&&t<655);
        Y=Ys[t];prepare();matrix();
        usegap=argc>5&&string(argv[5])=="gap";
        cap=(argc>5&&!usegap?atoi(argv[5]):doubleEdges);
        for(int u=0;u<2;++u){
            for(int&h:have)h=0;
            minF=225;admitted=nodes=0;profiles.clear();mingap=999;nties=0;
            double start=clock();
            int r=dfs(X[u],0,65535,0);
            printf("%d %c %s %d %d %d %d %d %lld %lld %.4f\n",t,"UT"[u],r==1?"POSSIBLE":r?"LIMIT":"NO",
                 n,doubleEdges,cap,low,minF,admitted,nodes,(clock()-start)/CLOCKS_PER_SEC);
            if(usegap)printf("gap %d %c %lld %d\n",t,"UT"[u],nties,mingap);
            if(r==1){
                for(int i:put){
                    for(int j=0;j<Y.n;j++)for(int c=0;c<4;c++)if(R[i].mask[c]>>j&1)printf("%d",c);
                    putchar(' ');
                }
                putchar('\n');
            }
            fflush(stdout);
        }
    }
}

#endif
