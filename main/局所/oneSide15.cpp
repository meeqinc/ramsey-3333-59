// X consists of 15 members of N_0(r), Y is ALL of N_1(r), of size NC.
// All of X high in 0,1.
// All of Y high in 0. No minimum degree in 1 is required on Y.
// First test pair constraints from X in pair15 and a full embedding of the
// known subsets inside N_0(y) for y in Y and N_1(x) for x in X.
#define main oldPair15Main
#include "pair15.cpp"
#undef main
// No lookup for transposed columns: members of Y may be low in 1.
// For xy of colour 1 we may still use the high colour 1 at x.
#ifdef REQUIRE_LOW
#include "lowExtensions.hpp"
LowLookup lowTable;
#endif
#ifdef PAIR_LOW
#include "longPair.hpp"
#endif
struct Complete {
    const Atlas& X;
    const Atlas& Y;
    const Relations& graph;
    int val[15]{},linkage[15][15]{},total[NC]{};
    long long limit,nodes=0,levels[16]{},leaves=0;
    Dom lists[16][15];
    int im[16],named[15+NC],num;
    int boundary[16][16];
    Model templates[2];
    Complete(int x,int y,const Relations&g,long long lim):X(AT[x]),Y(AT[y]),graph(g),limit(lim){
        for(int i=0;i<15;i++)for(int j=0;j<15;j++)if(i!=j)linkage[i][j]=kind(X,i,j);
        for(auto&v:lists)for(auto&l:v)l.init(Y.n);
        int start=0;while(count(X.X.e[start],X.X.e[start]+15,1)<5)++start;
        lists[0][start].a.assign(Y.k,0);
        for(int j:g.reps)lists[0][start].a[j/64]|=Bits(1)<<(j%64);
        lists[0][start].size=g.reps.size();
        for(int k=0;k<2;k++)templates[k].set(k,0);
    }
    bool fit(const Model&K,int d,unsigned used){
        if(d==num)return true;
        for(unsigned s=(d?65535:1)^used;s;s&=s-1){
            int i=__builtin_ctz(s);
            int j=0;while(j<d&&K.e[im[j]][i]==boundary[d][j])++j;
            if(j==d){im[d]=i;if(fit(K,d+1,used|(1u<<i)))return true;}
        }
        return false;
    }
    bool embed(){
        for(auto&k:templates)if(fit(k,0,0))return true;
        return false;
    }
    // At any x, N_1(x) contains the colour-1 neighbours in X and in Y.
    // A vertex w is marked 0..14 for X or 15..14+NC for Y.
    int edge(int a,int b){
        if(a>b)swap(a,b);
        return b<15?X.X.e[a][b]:(a>=15?Y.Y.e[a-15][b-15]:Y.w[val[a]].v[b-15]);
    }
    bool project(int x,int f,int placed){
        num=0;
        for(int i=0;i<15;i++)if((placed>>i&1)&&i!=x&&edge(i,x)==f)named[num++]=i;
        for(int i=15;i<15+NC;i++)if(i!=x&&edge(i,x)==f)named[num++]=i;
#ifdef ALLOW_LONG
        if(f==1&&__builtin_popcount(Y.w[val[x]].domain[0])==5&&num<=14){
            // Any three-coloured neighbourhood has max degree at
            // most five in each colour, even for a low x.
            #ifdef PAIR_LOW
            if(!pairLow.possible(X,Y,val,x,placed))return false;
#endif
            if(num<=6)return true;
            for(int i=0;i<num;i++){
                int counts[4]={};
                for(int j=0;j<num;j++)if(i!=j&&++counts[edge(named[i],named[j])]>5)return false;
            }
            return true;
        }
#endif
        if(num<=4)return true;
        if(num>16)return false;
        for(int i=0;i<num;i++)for(int j=0;j<i;j++){
            int c=edge(named[i],named[j]);assert(c!=f);
            boundary[i][j]=c+(c==0);
        }
        return embed();
    }
    bool full(int x,int placed){
        if(!project(x,1,placed))return false;
        for(int a=0;a<15;a++)if((placed>>a&1)&&a!=x&&X.X.e[x][a]==1)
            if(!project(a,1,placed))return false;
        for(int z=0;z<NC;z++)if(Y.w[val[x]].v[z]==0)
            if(!project(z+15,0,placed))return false;
        return true;
    }
#ifdef REQUIRE_LOW
    bool terminal(){
        for(int x=0;x<15;x++){
            if(__builtin_popcount(Y.w[val[x]].domain[0])<5)continue;
            if(projectStrong(x))continue;
            for(int f:{1,2,3}){
                int points[31],n=0;
                for(int j=0;j<15+NC;j++)if(j!=x&&edge(x,j)==f)points[n++]=j;
                if(!lowTable.maybe(n,points,f,[&](int a,int b){return edge(a,b);}))return false;
            }
        }
        return true;
    }
    bool projectStrong(int x){
        num=0;
        for(int i=0;i<15+NC;i++)if(i!=x&&edge(i,x)==1)named[num++]=i;
        if(num>16)return false;
        for(int i=0;i<num;i++)for(int j=0;j<i;j++){
            int c=edge(named[i],named[j]);
            assert(c!=1);
            boundary[i][j]=c+(c==0);
        }
        return embed();
    }
#endif
    int search(int d,int todo){
        ++levels[d];if(++nodes>limit)return -1;
#ifdef SHOW_NODES
        if(nodes%500000==0){printf("at %d %lld leaves %lld cpu %.3f\n",d,nodes,leaves,(double)clock()/CLOCKS_PER_SEC);fflush(stdout);}
#endif
        if(!todo){
            ++leaves;
#ifdef REQUIRE_LOW
            if(!terminal())return 0;
#endif
            return 1;
        }
        int x=__builtin_ctz(todo);
        for(int b=todo;b;b&=b-1){
            int i=__builtin_ctz(b);if(lists[d][i].size<lists[d][x].size)x=i;
        }
        int left=todo^(1<<x),m=0,order[15];
        for(int b=left;b;b&=b-1)order[m++]=__builtin_ctz(b);
        sort(order,order+m,[&](int a,int b){
            return lists[d][a].size*graph.total[linkage[x][a]]<lists[d][b].size*graph.total[linkage[x][b]];
        });
        for(int r=0;r<Y.k;r++)for(auto b=lists[d][x].a[r];b;b&=b-1){
            int y=r*64+__builtin_ctzll(b);
            bool ok=true;
            if(d>=4)for(int j=0;j<NC;j++){
                int h=total[j]+(Y.w[y].v[j]==1);
                if(h>5){ok=false;break;}
            }
            if(!ok)continue;
            for(int j=0;j<m;j++){
                int a=order[j];
                if(!lists[d+1][a].cut(lists[d][a],graph.get(y,linkage[x][a]))){ok=false;break;}
            }
            if(!ok)continue;
            val[x]=y;
            if(d==6||d==14){
                for(int z=0;z<15;z++)if((32767^left)>>z&1)
                    if(!project(z,1,32767^left)){ok=false;break;}
                if(ok)for(int z=0;z<NC;z++)if(!project(z+15,0,32767^left)){ok=false;break;}
                if(!ok)continue;
            }else if(d>6&&!full(x,32767^left))continue;
            for(int j=0;j<NC;j++)total[j]+=Y.w[y].v[j]==1;
            int r=search(d+1,left);
            if(r)return r;
            for(int j=0;j<NC;j++)total[j]-=Y.w[y].v[j]==1;
        }
        return 0;
    }
};
int main(int argc,char**argv){
    assert(argc>3);int y=atoi(argv[1]);assert(y==0||y==1);
    AT[y].build(y);
    Relations R;R.setup(AT[y]);
#ifdef PAIR_LOW
    pairLow.init(AT[y]);
#endif
    for(int i=3;i<argc;i++){
        int x=atoi(argv[i]);assert(x==0||x==1);
        if(AT[x].w.empty()){AT[x].X.set(x,0);AT[x].roles();}
        Complete S(x,y,R,atoll(argv[2]));
        double t=clock();
        int q=S.search(0,32767);
        printf("%c %c %s %lld %lld %.3f","UT"[x],"UT"[y],q==1?"YES":q<0?"LIMIT":"NO",S.nodes,S.leaves,(clock()-t)/CLOCKS_PER_SEC);
        for(auto n:S.levels)printf(" %lld",n);
        putchar('\n');fflush(stdout);
        if(q==1){
            for(int z=0;z<15;z++){
                for(int c:AT[y].w[S.val[z]].v)printf("%d",c);
                putchar(' ');
            }
            putchar('\n');fflush(stdout);
        }
    }
}
