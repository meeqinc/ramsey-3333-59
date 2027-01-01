// A test of the universal 15-by-15 problem. Both 0 and 1 are high.
// Extra projection for an entire support in N_1(x). Uses the first
// group definitions from threeblock.cpp as a starting point.
#ifdef NDEBUG
#error checks required
#endif
#include <array>
#include <vector>
#include <map>
#include <unordered_map>
#include <ctime>
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <fstream>
#include <string>
using namespace std;
using Bits=uint64_t;
using Code=uint32_t;
// NC is the number of columns on the colour-1 side.  The fixed
// colour-0 side always has 15 vertices, even when NC=16.
#ifdef FULL_COLUMNS
constexpr int NC=16;
#else
constexpr int NC=15;
#endif
using Row=array<int,NC>;
struct Model {
    int e[16][16];
    void set(int h,int forbidden){
        ifstream f(h?"T.txt":"U.txt");string s;
        for(int j=0;j<16;j++){
            assert(f>>s);assert(s.size()==16);
            for(int k=0;k<16;k++){
                int a=s[k]-'0';assert(0<=a&&a<=3);
                e[j][k]=a+(a>=forbidden);
                assert((j==k)==(e[j][k]==4));
            }
        }
        assert(!(f>>s));
        for(int j=0;j<16;j++)for(int k=0;k<j;k++){
            int a=e[j][k];assert(e[k][j]==a);
            for(int z=0;z<k;++z)assert(e[k][z]!=a||e[j][z]!=a);
        }
    }
};
struct Rule {
    vector<int> W;
    bool allowed[243]{};
    unsigned char both[243][243]{};
    int m,U[5];
    int num(int a,int f)const{assert(a!=f&&0<=a&&a<4);return a-(a>f);}
    void dfs(const Model&Y,const Model&K,int f,int t,unsigned used){
        if(t<m){
            for(int z=0;z<16;++z)if(!(used>>z&1)){
                int j=0;
                while(j<t&&K.e[z][U[j]]==Y.e[W[t]][W[j]])j++;
                if(j==t){
                    U[t]=z;
                    dfs(Y,K,f,t+1,used|(1u<<z));
                }
            }
        }else{
            int labels[16];
            for(int z=0;z<16;z++)if(!(used>>z&1)){
                int b=0;
                for(int j=0;j<m;j++)b=3*b+num(K.e[z][U[j]],f);
                allowed[b]=true;
                labels[z]=b;
            }
            for(int z=0;z<16;z++)if(!(used>>z&1))
                for(int v=0;v<16;v++)if(v!=z&&!(used>>v&1))
                    both[labels[z]][labels[v]]|=1<<K.e[z][v];
        }
    }
    void fill(const Model&Y,int j,int f){
        for(int t=0;t<NC;t++)if(Y.e[j][t]==f)W.push_back(t);
        m=W.size();assert(m==4||m==5);
        for(int k=0;k<2;k++){
            Model N;N.set(k,f);
            dfs(Y,N,f,0,0);
        }
    }
    int signature(const Row&v,int f)const{
        int n=0;
        for(int p:W)n=n*3+num(v[p],f);
        return n;
    }
};
struct Atom {
    uint16_t domain[4]{};
    uint8_t label[NC]{};
    Row v;
};
struct Projector {
    // Initial P4 or C5 embedded with its edge colours fixed. W consists
    // of the neighbours of x in colour 1 within X. Their 0-edges are absent.
    const Model&Y;
    struct Link {
        const Model *K;
        vector<int> vertices;
        unsigned used;
    };
    Model H[2];
    vector<Link> links;
    int mapto[NC],Q[NC],len;
    // possible patterns to Q for one fixed member of W.
    vector<int> code[3];
    int stamp=0;
    Projector(const Model&y):Y(y){
        for(int h=0;h<2;h++){
            H[h].set(h,1);const Model&K=H[h];
            for(unsigned p=0;p<65536;p++){
                int s=__builtin_popcount(p);
                if(s!=4&&s!=5)continue;
                int ends=0;vector<int>B;
                for(int j=0;j<16;j++)if(p>>j&1){
                    int e=0,l=0;
                    for(int k=0;k<16;k++)if(p>>k&1){e+=K.e[j][k]==2;l+=K.e[j][k]==0;}
                    if(l||e==0||e>2){ends=-1;break;}
                    ends+=e==1;B.push_back(j);
                }
                if(ends!=(s==4?2:0))continue;
                links.push_back({&K,B,p});
            }
        }
        for(auto&L:code)L.resize(NC==15?177147:531441); // 3^(NC-4)
    }
    void record(const Link&J){
        for(int a:J.vertices){
            int role=2;
            if(J.vertices.size()==4){
                int k=0;
                for(int b:J.vertices)k+=J.K->e[a][b]==2;
                role=k-1;
            }
            int v=0;
            for(int j=0;j<len;j++){
                int c=J.K->e[a][mapto[j]];
                assert(c!=1&&c!=4);
                v=3*v+c-(c>1);
            }
            code[role][v]=stamp;
        }
    }
    void embed(const Link&J,int d,unsigned used){
        if(d==len){record(J);return;}
        const auto& K=*J.K;
        for(unsigned b=65535^used;b;b&=b-1){
            int x=__builtin_ctz(b);
            int h=0;
            while(h<d&&K.e[x][mapto[h]]==Y.e[Q[d]][Q[h]])h++;
            if(h==d){mapto[d]=x;embed(J,d+1,used|(1<<x));}
        }
    }
    void fill(int mask){
        ++stamp;len=0;
        for(int k=0;k<NC;k++)if(mask>>k&1)Q[len++]=k;
        assert(len<=NC-4);
        for(auto &J:links)embed(J,0,J.used);
    }
    int flags(const Row&v)const{
        int n=0;
        for(int j=0;j<len;++j){
            int a=v[Q[j]];
            if(a==1)return 0;
            n=n*3+(a-(a>1));
        }
        int role=0;
        for(int i=0;i<3;i++)if(code[i][n]==stamp)role|=1<<i;
        return role;
    }
};

struct Atlas{
    Rule rule[NC];
    Model X,Y;
    vector<Atom>w;
    vector<Bits> data;
    vector<int> shape;
    vector<vector<uint8_t>> project;
    unordered_map<Code,int> lookup;
    int n,k;
    int role[15][15]{};
    void enumerate(Row&v,int len,int zero){
        if(zero>5||zero+NC-len<4)return;
        if(len<NC){
            for(int a=3;a>=0;--a){
                bool ok=true;
                for(int j=0;j<len;j++)if(Y.e[len][j]==a&&v[j]==a){ok=false;break;}
                if(ok){v[len]=a;enumerate(v,len+1,zero+(a==0));}
            }
            return;
        }
        int ends=0;
        for(int j=0;j<NC;j++)if(!v[j]){
            int d=0;for(int h=0;h<NC;h++)d+=!v[h]&&Y.e[h][j]==3;
            if(d==1)ends++;else if(d!=2)return;
        }
        if(ends!=(zero==4?2:0))return;
        Atom a;a.v=v;
        Code c=0;
        for(int j=0;j<NC;j++){
            int f=v[j];c|=Code(f)<<(2*j);
            a.domain[f]|=1<<j;
            if(f==0){
                const Rule& M=rule[j];
                int u=M.signature(v,f);
                if(!M.allowed[u])return;
                a.label[j]=u;
            }
        }
        assert(lookup.emplace(c,(int)w.size()).second);
        w.push_back(a);
    }
    int arc(const Atom&a,const Atom&b)const{
        int c=14;
        for(int f=1;f<4;f++)if(a.domain[f]&b.domain[f])c^=1<<f;
        for(unsigned t=a.domain[0]&b.domain[0];t&&c;t&=t-1){
            int j=__builtin_ctz(t);
            c&=rule[j].both[a.label[j]][b.label[j]];
        }
        return c;
    }
    // For a colour-1 edge the role of either end in the other's
    // colour-1 neighbourhood further restricts the relation.
    void roles(){
        for(int i=0;i<15;i++){
            vector<int> W;
            for(int j=0;j<15;j++)if(X.e[i][j]==1)W.push_back(j);
            assert(W.size()==4||W.size()==5);
            for(int j:W){
                int d=0;for(int k:W)d+=X.e[j][k]==2;
                assert(d==1||d==2);
                role[i][j]=W.size()==5?2:d-1;
            }
        }
    }
    void build(int id){
        X.set(id,0);Y.set(id,1);roles();
        for(int j=0;j<NC;j++)rule[j].fill(Y,j,0);
        Row v;enumerate(v,0,0);
        n=w.size();k=(n+63)/64;
        Projector P(Y);
        unordered_map<unsigned,int> index;
        shape.resize(n);
        long long cnt[3]={},tot[3]={};
        printf("%c %d words %zu root placements\n","UT"[id],n,P.links.size());fflush(stdout);
        for(int j=0;j<n;++j){
            unsigned S=w[j].domain[1];
            if(!index.count(S)){
                P.fill(S);
                index[S]=project.size();
                vector<uint8_t> A(n);
                for(int t=0;t<n;++t)A[t]=P.flags(w[t].v);
                project.push_back(std::move(A));
            }
            shape[j]=index[S];
            int none=0;
            for(int t=0;t<n;++t){
                int g=project[shape[j]][t];
                none|=g;
                for(int a=0;a<3;++a)cnt[a]+=(g>>a)&1;
            }
            for(int a=0;a<3;++a)tot[a]+=(none>>a)&1;
        }
        printf("%c %d words %zu labels allowed %lld %lld %lld rows %lld %lld %lld t %.3f\n",
            "UT"[id],n,project.size(),cnt[0],cnt[1],cnt[2],tot[0],tot[1],tot[2],(double)clock()/CLOCKS_PER_SEC);
        fflush(stdout);
    }
} AT[2];
// Seven relations: colours 2,3 and the five possible combinations
// of vertex roles in an edge of colour 1. Role 2 is a full pentagon.
// A four-path endpoint has role 0, other vertices role 1.
int kind(const Atlas&A,int x,int y){
    int c=A.X.e[x][y];
    if(c!=1)return c-2;
    int a=A.role[x][y],b=A.role[y][x];
    assert(a==2||b==2);
    return a==2?2+b:5+a;
}
int mask(int a,int b){
    return ((a&4)?((b&7)<<2):0)|((b&4)?((a&3)<<5):0);
}
struct Relations{
    vector<Bits> bits;
    long long total[7]{};
    int k;
    const Bits*get(int x,int j)const{return bits.data()+k*(7*x+j);}
    vector<vector<int>>aut;
    vector<int> reps;
    void autos(const Atlas&A,int *p,int d,int used){
        if(d==NC){aut.emplace_back(p,p+d);return;}
        for(int x=0;x<NC;x++)if(!(used>>x&1)){
            int j=0;
            while(j<d&&A.Y.e[p[j]][x]==A.Y.e[j][d])j++;
            if(j==d){p[d]=x;autos(A,p,d+1,used|1<<x);}
        }
    }
    void setup(const Atlas&A){
        k=A.k;int n=A.n;
        int p[NC];autos(A,p,0,0);
        assert(!aut.empty());
        reps.clear();
        for(int r=0;r<n;r++){
            const auto& w=A.w[r].v;
            bool ok=true;
            for(auto&h:aut){
                Code v=0;
                for(int x=0;x<NC;x++)v|=Code(w[h[x]])<<(2*x);
                int b=A.lookup.at(v);if(b<r){ok=false;break;}
            }
            if(ok)reps.push_back(r);
        }
        bits.assign((size_t)k*7*n,0);
        for(int i=0;i<n;++i){
            int idx=A.shape[i];
            for(int j=0;j<=i;++j){
                int arc=A.arc(A.w[i],A.w[j]);
                if(!arc)continue;
                int a=0,b=0;
                if(arc&2){
                    a=A.project[idx][j];
                    b=A.project[A.shape[j]][i];
#ifdef ALLOW_LONG
                    // If the row has five zeros, the degree in 1
                    // need not be high, so its projection is optional.
                    if(__builtin_popcount(A.w[i].domain[0])==5)a=7;
                    if(__builtin_popcount(A.w[j].domain[0])==5)b=7;
#endif
                }
                int h=(arc>>2)|mask(a,b);
                int g=(arc>>2)|mask(b,a);
                for(int t=h;t;t&=t-1){
                    int z=__builtin_ctz(t);
                    bits[(size_t)k*(7*i+z)+(j>>6)]|=Bits(1)<<(j%64);
                    ++total[z];
                }
                if(j!=i)for(int t=g;t;t&=t-1){
                    int z=__builtin_ctz(t);
                    bits[(size_t)k*(7*j+z)+(i>>6)]|=Bits(1)<<(i%64);
                    ++total[z];
                }
            }
        }
        printf("size %d aut %zu reps %zu average",n,aut.size(),reps.size());
        for(long long c:total)printf(" %.2f",double(c)/n);
        printf(" t %.3f\n",(double)clock()/CLOCKS_PER_SEC);fflush(stdout);
    }
};
struct Dom{
    vector<Bits> a;
    int size;
    void init(int n){
        size=n;a.assign((n+63)/64,~Bits(0));
        if(n%64)a.back()=(Bits(1)<<(n%64))-1;
    }
    bool cut(const Dom& other,const Bits*allow){
        size=0;
        for(int i=0;i<(int)a.size();i++){
            Bits x=other.a[i]&allow[i];
            a[i]=x;size+=__builtin_popcountll(x);
        }
        return size>0;
    }
};
#ifndef FULL_COLUMNS
struct Search {
    const Atlas& X;
    const Atlas& Y;
    const Relations&B;
    long long nodes=0,leaves=0,limit,levels[16]{};
    int e[15][15]{},val[15]{},total[15]{},start=0;
    Dom opts[16][15];
    // Transpose the placed part after depth 5. For every column keep the
    // domain of complete, valid words that extend this partial column.
    using IDs=vector<int>;
    IDs candidates[16][15];
    vector<Bits> at[15][4];
    int inverse(int v)const{return v<2?1-v:v;}
    void indexTranspose(){
        for(auto&arr:at)for(auto&v:arr)v.resize(X.k);
        for(int j=0;j<X.n;j++)for(int i=0;i<15;i++){
            int v=inverse(X.w[j].v[i]);
            at[i][v][j/64]|=Bits(1)<<(j%64);
        }
    }
    bool fitsTranspose(int d,int left,int x,int y){
        // d rows were already assigned, x is the next row, assigned word y.
        if(d<4)return true;
        if(d==4){
            for(int z=0;z<15;z++){
                IDs&L=candidates[d+1][z];L.clear();
                const Bits*R[5];int n=0;
                for(int j=32767^left;j;j&=j-1){
                    int a=__builtin_ctz(j);
                    int v=Y.w[a==x?y:val[a]].v[z];
                    R[n++]=at[a][v].data();
                }
                assert(n==5);
                for(int i=0;i<X.k;i++){
                    Bits b=R[0][i]&R[1][i]&R[2][i]&R[3][i]&R[4][i];
                    for(;b;b&=b-1)L.push_back(i*64+__builtin_ctzll(b));
                }
                if(L.empty())return false;
            }
        }else{
            for(int z=0;z<15;z++){
                IDs&L=candidates[d+1][z];L.clear();
                int t=inverse(Y.w[y].v[z]);
                for(int b:candidates[d][z])if(X.w[b].v[x]==t)L.push_back(b);
                if(L.empty())return false;
            }
        }
        // Two resolved columns must pass their joint projection, too.
        for(int a=0;a<15;++a)if(candidates[d+1][a].size()==1){
            int u=candidates[d+1][a][0];
            for(int b=0;b<a;++b)if(candidates[d+1][b].size()==1){
                int v=candidates[d+1][b][0];
                int f=Y.X.e[a][b];
                if(!(X.arc(X.w[u],X.w[v])>>f&1))return false;
                if(f==1){
                    int i=X.project[X.shape[u]][v],j=X.project[X.shape[v]][u];
                    if(!(mask(i,j)>>eInv[a][b]&1))return false;
                }
            }
        }
        return true;
    }
    int eInv[15][15]{};
    Search(int x,int y,const Relations&b,long long cap):X(AT[x]),Y(AT[y]),B(b),limit(cap){
        for(int i=0;i<15;i++)for(int j=0;j<15;j++)if(i!=j){e[i][j]=kind(X,i,j);eInv[i][j]=kind(Y,i,j);}
        indexTranspose();
        for(auto&v:opts)for(auto&d:v)d.init(Y.n);
        while(count(X.X.e[start],X.X.e[start]+15,1)<5)++start;
        opts[0][start].a.assign(Y.k,0);
        for(int j:B.reps)opts[0][start].a[j/64]|=Bits(1)<<(j%64);
        opts[0][start].size=B.reps.size();
    }
    bool check(){
        ++leaves;
        int C[15];
        for(int y=0;y<15;y++){
            unsigned x=0;
            for(int i=0;i<15;i++){
                int v=Y.w[val[i]].v[y];
                x|=unsigned(v<2?1-v:v)<<(2*i);
            }
            auto p=X.lookup.find(x);if(p==X.lookup.end())return false;
            C[y]=p->second;
            for(int j=0;j<y;j++){
                int c=Y.X.e[j][y];
                if(!(X.arc(X.w[C[j]],X.w[C[y]])>>c&1))return false;
            }
        }
        return true;
    }
    int dfs(int d,int todo){
        ++levels[d];if(++nodes>limit)return -1;
        if(!todo)return check();
        int x=__builtin_ctz(todo);
        for(int z=todo;z;z&=z-1){
            int j=__builtin_ctz(z);if(opts[d][x].size>opts[d][j].size)x=j;
        }
        int left=todo^(1<<x),seq[15],m=0;
        for(int z=left;z;z&=z-1)seq[m++]=__builtin_ctz(z);
        sort(seq,seq+m,[&](int a,int b){
            return opts[d][a].size*B.total[e[x][a]] < opts[d][b].size*B.total[e[x][b]];});
        for(int b=0;b<Y.k;b++)for(Bits z=opts[d][x].a[b];z;z&=z-1){
            int y=b*64+__builtin_ctzll(z);
            bool ok=true;
            if(d>=4)for(int j=0;j<15;j++){
                int q=total[j]+(Y.w[y].v[j]==1);
                if(q>5||q+m<4){ok=false;break;}
            }
            if(!ok)continue;
            for(int j=0;j<m;j++){
                int a=seq[j];
                if(!opts[d+1][a].cut(opts[d][a],B.get(y,e[x][a]))){ok=false;break;}
            }
            if(!ok)continue;
            if(!fitsTranspose(d,left,x,y))continue;
            val[x]=y;
            for(int j=0;j<15;j++)total[j]+=Y.w[y].v[j]==1;
            int status=dfs(d+1,left);
            if(status)return status;
            for(int j=0;j<15;j++)total[j]-=Y.w[y].v[j]==1;
        }
        return 0;
    }
};
int main(int argc,char**argv){
    assert(argc>=3);
    int y=atoi(argv[1]);
    assert(y==0||y==1);
    AT[y].build(y);
    Relations R;R.setup(AT[y]);
    for(int i=3;i<argc;i++){
        int x=atoi(argv[i]);assert(x==0||x==1);
        if(y!=x&&AT[x].w.empty())AT[x].build(x);
        Search S(x,y,R,atoll(argv[2]));
        double t=clock();
        int q=S.dfs(0,32767);
        printf("%c %c %s %lld %lld %.3f","UT"[x],"UT"[y],q==1?"YES":q<0?"LIMIT":"NO",S.nodes,S.leaves,(clock()-t)/CLOCKS_PER_SEC);
        for(auto n:S.levels)printf(" %lld",n);
        putchar('\n');fflush(stdout);
    }
    return 0;
}
#endif
