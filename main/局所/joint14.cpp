// Project only 15 of the 16 long rows of the near-common grid.
// A missing row need not be constructed. On every column require a
// single labelled embedding of its internal support into U or T.
#define RECTANGLE_AS_LIB
#include "rectangular.cpp"
#ifdef EXTRA_ROWS
#include "pentagon14.hpp"
#endif
#ifdef NDEBUG
#error need checks
#endif
using Perm=array<int,16>;
vector<Perm> autos_[2];
void groups(int k,Perm &p,int d,unsigned used){
    if(d==16){autos_[k].push_back(p);return;}
    auto&c=X[k].a;
    for(unsigned t=65535^used;t;t&=t-1){
        int j=__builtin_ctz(t);
        int i=0;while(i<d&&c[p[i]][j]==c[i][d])++i;
        if(i==d){p[d]=j;groups(k,p,d+1,used|1<<j);}
    }
}
struct Modelled{
    int n;
    int colors[16][16],words[16];
    void set(const Col&B,const Perm&p,int k,unsigned used){
        int sites[16];n=0;
        for(int i=0;i<16;i++)if(!(used>>i&1))sites[n++]=i;
        assert(n==16-k);
        for(int i=0;i<n;i++){
            int w=0;
            for(int j=0;j<k;j++)w=3*w+B.a[sites[i]][p[j]]-1;
            assert(w>=0&&w<243);
            words[i]=w;
            for(int j=0;j<n;j++)colors[i][j]=B.a[sites[i]][sites[j]];
        }
    }
};
struct State{
    vector<Modelled>M;
    unsigned char single[243]{},pairs[4][243][243]{};
    void collect(const vector<int>&ws,int k,int d,Perm&p,unsigned used){
        const Col&C=X[k];
        if(d<int(ws.size())){
            for(unsigned t=65535^used;t;t&=t-1){
                int j=__builtin_ctz(t);
                int i=0;
                while(i<d && C.a[p[i]][j]==Y.a[ws[i]][ws[d]])++i;
                if(i!=d)continue;
                p[d]=j;
                bool ok=true;
                for(auto&H:autos_[k]){
                    int a=0;while(a<=d&&H[p[a]]==p[a])++a;
                    if(a<=d&&H[p[a]]<p[a]){ok=false;break;}
                }
                if(ok)collect(ws,k,d+1,p,used|1<<j);
            }
            return;
        }
        unsigned l=1u<<M.size();assert(M.size()<8);
        M.emplace_back();
        auto&K=M.back();
        K.set(C,p,d,used);
        for(int i=0;i<K.n;i++){
            single[K.words[i]]|=l;
            for(int j=0;j<K.n;j++)if(i!=j)pairs[K.colors[i][j]][K.words[i]][K.words[j]]|=l;
        }
    }
};
map<string,unique_ptr<State>> allStates;
State* state_[16];
void setStates(){
    for(int y=0;y<Y.n;++y){
        auto&A=W[y];string s;
        for(int a:A)for(int b:A)s+=char('0'+Y.a[a][b]);
        auto&C=allStates[s];
        if(!C){
            C=make_unique<State>();
            Perm p;
            for(int u=0;u<2;++u)C->collect(A,u,0,p,0);
        }
        auto&K=*C;
        for(int a=0;a<243;a++){
            assert(bool(K.single[a])==law[y]->individual[a]);
            for(int b=0;b<243;b++)for(int c=1;c<4;c++)
                assert(bool(K.pairs[c][a][b])==bool(law[y]->between[a][b]>>c&1));
        }
        state_[y]=C.get();
    }
}
bool fit(const Col&K,const Modelled&M,int y,int left,int used,int final,int* im){
    if(!left)return true;
    int x=__builtin_ctz(left),c=R[put[x]].code[y];
    for(int i=0;i<M.n;++i)if(M.words[i]==c&&!(used>>i&1)){
        bool ok=true;
        for(int j=final;j;j&=j-1){
            int a=__builtin_ctz(j);
            if(K.a[a][x]!=M.colors[im[a]][i]){ok=false;break;}
        }
        if(ok){
            im[x]=i;
            if(fit(K,M,y,left^(1<<x),used|(1<<i),final|(1<<x),im))return true;
        }
    }
    return false;
}
int seen[17][16],allowed[17][16],orbit_[16][16];
bool update(const Col&K,int d,int x,int i){
    copy_n(seen[d],16,seen[d+1]);
    copy_n(allowed[d],16,allowed[d+1]);
    put[x]=i;
    for(unsigned z=R[i].mask[0];z;z&=z-1){
        int y=__builtin_ctz(z),prior=seen[d][y],a=R[i].code[y];
        auto&L=*state_[y];
        int opts=allowed[d][y]&L.single[a];
        for(unsigned q=prior;q&&opts;q&=q-1){
            int v=__builtin_ctz(q);
            opts&=L.pairs[K.a[x][v]][a][R[put[v]].code[y]];
        }
        if(!opts)return false;
        int todo=prior|(1<<x);
        if(W[y].size()==3&&__builtin_popcount(prior)>=2){
            int im[16];
            for(int q=opts;q;q&=q-1){
                int h=__builtin_ctz(q);
                if(!fit(K,L.M[h],y,todo,0,0,im))opts^=1<<h;
            }
            if(!opts)return false;
        }
        seen[d+1][y]=todo;
        allowed[d+1][y]=opts;
    }
    return true;
}
int chain[16],maskOrder[16];
void orderRows(int k,int m){
    vector<Perm> G;
    for(const auto&p:autos_[k])if(m==16||p[15]==15)G.push_back(p);
    int used=0;
    for(int j=0;j<m;++j){
        int v=-1,hits=-1,group=-1,orb=0;
        for(int x=0;x<m;++x)if(!(used>>x&1)){
            int t=0;
            for(int a=used;a;a&=a-1)t+=X[k].a[x][__builtin_ctz(a)]==1;
            int R=0;for(auto&p:G)R|=1<<p[x];
            int u=__builtin_popcount(R);
            if(t>hits||(t==hits&&u>group)){hits=t;v=x;group=u;orb=R;}
        }
        assert(orb>>v&1);
        chain[j]=v;maskOrder[j]=orb;used|=1<<v;
        G.erase(remove_if(G.begin(),G.end(),[&](const auto&p){return p[v]!=v;}),G.end());
        assert(!G.empty());
    }
}
long long depthN[17];
int joint(const Col&K,int d,unsigned todo){
    ++depthN[d];
    if(++nodes>limit)return -1;
    if(!todo)return 1;
    int x=__builtin_ctz(todo);
    if(d<3)x=chain[d];
    else for(unsigned b=todo;b;b&=b-1){
        int a=__builtin_ctz(b);
        if(opt[d][a].count<opt[d][x].count)x=a;
    }
    assert(todo>>x&1);
    unsigned rest=todo^(1<<x);
    int l=0,S[16];
    for(unsigned b=rest;b;b&=b-1)S[l++]=__builtin_ctz(b);
    sort(S,S+l,[&](int a,int b){
        return opt[d][a].count*(K.a[x][a]==1?2:3)<opt[d][b].count*(K.a[x][b]==1?2:3);});
    for(int b=0;b<banks;b++)for(u64 h=opt[d][x].t[b];h;h&=h-1){
        int i=b*64+__builtin_ctzll(h);
        bool ok=true;
        for(int q=0;q<l;q++){
            int y=S[q];
            int low=d<3&&(maskOrder[d]>>y&1)?i:0;
            if(!opt[d+1][y].cut(opt[d][y],bits(i,K.a[x][y]),low)){ok=false;break;}
        }
        if(!ok||!update(K,d,x,i))continue;
#ifdef EXTRA_ROWS
        if(!trial(d,x,rest,put))continue;
#endif
        int t=joint(K,d+1,rest);
        if(t)return t;
    }
    return 0;
}
#ifndef JOINT_AS_LIB
int main(int argc,char**argv){
    assert(argc>=4);
    int height=atoi(argv[1]);assert(height==15||height==16);
    limit=atoll(argv[2]);
    read_tables();
    for(int k=0;k<2;k++){
        Perm p;groups(k,p,0,0);
        assert(autos_[k].size()==(k?32u:160u));
        for(int i=0;i<16;i++)assert(any_of(autos_[k].begin(),autos_[k].end(),[i](auto&v){return v[15]==i;}));
    }
    int startIndex=3;
#ifdef EXTRA_ROWS
    assert(argc>=5);badLimit=atoi(argv[3]);startIndex=4;
    precompute();
#endif
    for(int a=startIndex;a<argc;a++){
        int t=atoi(argv[a]);
        assert(t>=0&&t<=654);
        Y=Ys[t];prepare();setStates();matrix();
        for(int k=0;k<2;k++){
            orderRows(k,height);
#ifdef EXTRA_ROWS
            initRowChecks(X[k],height);
#endif
            fill_n(allowed[0],16,255);fill_n(seen[0],16,0);
            fill_n(depthN,17,0LL);nodes=0;
            double start=clock();
            int r=joint(X[k],0,(1<<height)-1);
            printf("%d %c %s %d %d %lld %.3f",t,"UT"[k],r==1?"POSSIBLE":r?"LIMIT":"NO",height,n,nodes,(clock()-start)/CLOCKS_PER_SEC);
            for(int i=0;i<=height;i++)printf(" %lld",depthN[i]);
            putchar('\n');
            if(r==1){
                for(int x=0;x<height;x++){
                    for(int j=0;j<Y.n;j++)for(int c=0;c<4;c++)if(R[put[x]].mask[c]>>j&1)printf("%d",c);
                    putchar(' ');
                }
                putchar('\n');
            }
            fflush(stdout);
        }
    }
}

#endif
