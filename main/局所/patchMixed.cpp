// An alternative search for the two 15-row tests. Conditions in
// MixedPatches.lean. Reuse only the word, pair and symmetry tables.
// 3 in the local alphabet is a wildcard, never a permitted diagonal.
// The 14-table check here uses the whole requested subset at once.
#define ALLOW_LONG
#define main pair15main
#include "pair15.cpp"
#undef main
#include <limits>
#include <unordered_set>
namespace patch {
struct Table{
    unsigned near[16][4]{};
    void edge(int a,int b,int c){
        assert(a!=b&&0<=c&&c<3);
        near[a][c]|=1u<<b;near[b][c]|=1u<<a;
        near[a][3]|=1u<<b;near[b][3]|=1u<<a;
    }
};
Table hi[2],lo[651];
void init(){
    for(int k=0;k<2;k++){
        Model v;v.set(k,0);
        for(int a=0;a<16;a++)for(int b=0;b<a;b++)hi[k].edge(a,b,v.e[a][b]-1);
    }
    ifstream f("検査記録/14色名固定.txt");
    int i,j,k,p;string s;
    for(int h=0;h<651;h++){
        assert((f>>i>>j>>k>>p>>s)&&s.size()==91);
        int u=0;
        for(int a=0;a<14;a++)for(int b=0;b<a;b++)lo[h].edge(a,b,s[u++]-'0');
    }
    assert(!(f>>s));
}
struct Probe{
    int n=0;
    unsigned opts[17][16],ink[16][16];
    bool fit(const Table& T,int d){
        if(d==n)return true;
        for(unsigned m=opts[d][d];m;m&=m-1){
            int i=__builtin_ctz(m),j=d+1;
            for(;j<n;j++){
                unsigned a=opts[d][j]&T.near[i][ink[d][j]];
                if(!a)break;
                opts[d+1][j]=a;
            }
            if(j==n&&fit(T,d+1))return true;
        }
        return false;
    }
    bool test(bool high){
        int w=high?16:14;
        if(n>w)return false;
        fill_n(opts[0],n,(1u<<w)-1);
        if(high){
            opts[0][0]=1;
            for(auto&t:hi)if(fit(t,0))return true;
        }else{
            for(auto&t:lo)if(fit(t,0))return true;
        }
        return false;
    }
    string key(bool high)const{
        string s;s.reserve(1+n*(n-1)/2);s.push_back(high?'H':'L');
        for(int i=1;i<n;i++)for(int j=0;j<i;j++)s.push_back('0'+ink[j][i]);
        return s;
    }
};
struct WordSet{
    int size;
    vector<pair<int,Bits>> a;
    bool keep(const WordSet& old,const Bits* law){
        size=0;a.clear();
        for(auto [j,z]:old.a)if(Bits m=z&law[j]){
            size+=__builtin_popcountll(m);
            a.emplace_back(j,m);
        }
        return size!=0;
    }
    void start(vector<Bits>&w){
        a.clear();size=0;
        for(int i=0;i<int(w.size());i++)if(w[i]){
            a.emplace_back(i,w[i]);size+=__builtin_popcountll(w[i]);
        }
    }
};
struct Runner{
    Atlas const& X;
    Atlas const& Y;
    Relations const& rel;
    WordSet bank[16][15];
    unsigned n1[15]{};
    int kinds[15][15]{},row[15]{},count[NC]{};
    long long visits=0,cap,level[16]{},queries[2]{},misses[2]{},denied[2]{};
    Probe q;
    unordered_map<string,bool> memo[2];
    ofstream proof;
    bool output=false;
    int threshold;
    Runner(int x,int y,const Relations&r,long long lim,int bound,const char* log):
            X(AT[x]),Y(AT[y]),rel(r),cap(lim),threshold(bound){
        int start=-1;
        for(int i=0;i<15;i++){
            for(int j=0;j<15;j++)if(i!=j){
                if(X.X.e[i][j]==1)n1[i]|=1u<<j;
                kinds[i][j]=kind(X,i,j);
            }
            if(__builtin_popcount(n1[i])==5)start=i;
        }
        assert(start>=0);
        if(log){
            proof.open(log,ios::app);assert(proof);output=true;
        }
        // Use the last row with five neighbours, and lexicographic order.
        for(int x0=0;x0<15;x0++){
            vector<Bits> v(Y.k,0);
            for(int i=0;i<Y.n;i++){
                bool ok=true;
                if(x0==start)for(auto&g:r.aut){
                    for(int j=0;j<NC;j++){
                        int a=Y.w[i].v[j],b=Y.w[i].v[g[j]];
                        if(a==b)continue;
                        if(a>b)ok=false;
                        break;
                    }
                    if(!ok)break;
                }
                if(ok)v[i/64]|=Bits(1)<<(i%64);
            }
            bank[0][x0].start(v);
            if(x0==start)assert(bank[0][x0].size==(int)r.reps.size());
        }
    }
    int edge(int a,int b,unsigned placed)const{
        if(b<a)swap(a,b);
        if(b<15)return X.X.e[a][b];
        if(a>=15)return Y.Y.e[a-15][b-15];
        if(!(placed>>a&1))return 4;
        return Y.w[row[a]].v[b-15];
    }
    bool inside(int x,unsigned placed,int d){
        const bool line=x<15;
        const int f=line?1:0;
        int pts[15+NC],n=0;
        // All known positions first. Unknown edges are between a
        // not-yet-used row and an internal neighbour in the column set.
        unsigned A=line?(placed&n1[x]):0;
        if(!line){
            for(unsigned i=placed;i;i&=i-1){
                int k=__builtin_ctz(i);
                if(!Y.w[row[k]].v[x-15])A|=1u<<k;
            }
            if(__builtin_popcount(A)<3)return true;
        }
        for(unsigned m=A;m;m&=m-1)pts[n++]=__builtin_ctz(m);
        const int marked=n;
        for(int j=15;j<15+NC;j++)if(x!=j&&edge(x,j,placed)==f)pts[n++]=j;
        const int known=n;
        if(line)for(unsigned m=n1[x]&~placed;m;m&=m-1)pts[n++]=__builtin_ctz(m);
        bool high=!line||__builtin_popcount(Y.w[row[x]].domain[0])==4||n>14;
        if(!high){
            // Expose only the entirely specified subset at a long row.
            // Check the 14-point charts on demand. Dropping some vertices
            // or skipping the test only weakens a necessary condition.
            n=known;
            if(n<7)return true;
            if(d<threshold||marked<2){
                for(int i=0;i<n;i++){
                    int cnt[4]{};
                    for(int j=0;j<n;j++)if(j!=i&&++cnt[edge(pts[i],pts[j],placed)]>5)return false;
                }
                return true;
            }
        }
        if(n>16)return false;
        if(n<=5)return true;
        q.n=n;
        for(int i=1;i<n;i++)for(int j=0;j<i;j++){
            int c=edge(pts[i],pts[j],placed);
            assert(c!=f&&0<=c&&c<=4);
            q.ink[j][i]=c-(c>f);
        }
        queries[high]++;
        string s=q.key(high);
        auto&m=memo[high];auto it=m.find(s);
        if(it!=m.end())return it->second;
        bool ok=q.test(high);misses[high]++;
        if(!ok){
            denied[high]++;
            if(output){proof<<s<<'\n';assert(proof);}
        }
        if(m.size()<950000)m.emplace(std::move(s),ok);
        return ok;
    }
    bool expose(unsigned seen,int x,int d){
        if(d==6){
            for(int j=0;j<NC;j++)if(!inside(j+15,seen,d))return false;
            for(unsigned m=seen;m;m&=m-1)if(!inside(__builtin_ctz(m),seen,d))return false;
            return true;
        }
        for(unsigned m=Y.w[row[x]].domain[0];m;m&=m-1)
            if(!inside(15+__builtin_ctz(m),seen,d))return false;
        if(!inside(x,seen,d))return false;
        for(unsigned m=n1[x]&seen;m;m&=m-1)
            if(!inside(__builtin_ctz(m),seen,d))return false;
        return true;
    }
    int go(int d,unsigned todo){
        ++level[d];if(++visits>cap)return -1;
        if(!todo)return 1;
        if((visits&4194303)==0){
            printf("part %lld %d cpu %.3f low %lld %lld high %lld %lld\n",visits,d,clock()*1./CLOCKS_PER_SEC,
                misses[0],denied[0],misses[1],denied[1]);fflush(stdout);
        }
        int x=__builtin_ctz(todo);
        for(unsigned m=todo;m;m&=m-1){
            int i=__builtin_ctz(m);
            if(bank[d][i].size<=bank[d][x].size)x=i;
        }
        unsigned rest=todo^(1u<<x);
        int order[15],l=0;
        for(unsigned m=rest;m;m&=m-1)order[l++]=__builtin_ctz(m);
        sort(order,order+l,[&](int a,int b){
            return bank[d][a].size*rel.total[kinds[x][a]]<bank[d][b].size*rel.total[kinds[x][b]];
        });
        for(auto [r,w]:bank[d][x].a)for(;w;w&=w-1){
            int u=r*64+__builtin_ctzll(w);
            bool ok=true;
            for(int j=0;j<l;j++){
                int a=order[j];
                if(!bank[d+1][a].keep(bank[d][a],rel.get(u,kinds[x][a]))){ok=false;break;}
            }
            if(!ok)continue;
            if(d>=5)for(unsigned s=Y.w[u].domain[1];s;s&=s-1)
                if(count[__builtin_ctz(s)]>=5){ok=false;break;}
            if(!ok)continue;
            row[x]=u;
            if(d>=6&&!expose(32767^rest,x,d))continue;
            for(int y=0;y<NC;y++)count[y]+=Y.w[u].v[y]==1;
            int result=go(d+1,rest);
            if(result)return result;
            for(int y=0;y<NC;y++)count[y]-=Y.w[u].v[y]==1;
        }
        return 0;
    }
};
}
int main(int argc,char**argv){
    assert(argc==6||argc==7);patch::init();
    int y=atoi(argv[1]),x=atoi(argv[2]);assert(0<=x&&x<=2&&0<=y&&y<2);
    AT[y].build(y);Relations R;R.setup(AT[y]);
    for(int h=0;h<2;h++){
        int i=h^(1-y);
        if(x<2&&i!=x)continue;
        if(AT[i].w.empty()){AT[i].X.set(i,0);AT[i].roles();}
        patch::Runner g(i,y,R,atoll(argv[3]),atoi(argv[4]),argc==7?argv[6]:nullptr);
        double t=clock();int res=g.go(0,32767);
        printf("direct %d %c %c %s %lld %.3f",NC,"UT"[i],"UT"[y],res==1?"LIVE":res?"LIMIT":"NO",
            g.visits,(clock()-t)/CLOCKS_PER_SEC);
        for(auto z:g.level)printf(" %lld",z);
        for(int v=0;v<2;v++)printf(" %lld %lld %lld",g.queries[v],g.misses[v],g.denied[v]);
        putchar('\n');fflush(stdout);
        if(res==1&&atoi(argv[5])){
            for(int z:g.row){for(int a:AT[y].w[z].v)printf("%d",a);putchar(' ');}
            putchar('\n');fflush(stdout);
        }
        if(g.output){g.proof.close();assert(g.proof);}
    }
}
