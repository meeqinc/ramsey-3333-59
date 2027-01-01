// Independent reverse check of the five-row projections used by
// twoHoles.cpp. Build complete blocks via 5-subsets and all cyclic
// readings, then verify every marginal from a different deletion order.
#define AS_COMMON_LIB
#include "commonRows.cpp"
using namespace std;
namespace independent {
using V=vector<unsigned>;
using P=array<int,5>;
long long paths=0,tuples=0;
V full[3];
int power(int n,int k){int p=1;while(k--)p*=n;return p;}
void fill(const Col&M,int mask){
    P q;int w[9],a=0,h=0;
    for(int i=0;i<14;i++){
        if(mask>>i&1){
            for(int j=0;j<h;j++)if(M.a[i][q[j]]==0)return;
            q[h++]=i;
        }else w[a++]=i;
    }
    assert(a==9&&h==5);
    int ways=0;
    do{
        bool ok=true;
        for(int j=0;j<5;j++)ok&=M.a[q[j]][q[(j+1)%5]]==2;
        if(!ok)continue;
        for(int j=0;j<5;j++)assert(M.a[q[j]][q[(j+2)%5]]==3);
        ++ways;++paths;
        auto e=[&](int u,int v){
            const int z[]{0,-1,1,2,9};int x=z[M.a[u][v]];
            assert(0<=x&&x<3);return x;
        };
        int g[9][3]{};
        for(int i=0;i<9;i++)for(int m=0;m<3;m++){
            int b=1;
            for(auto y:q){g[i][m]+=e(w[i],y)*b;b*=power(3,m+1);}
        }
        for(int i=0;i<9;i++){
            full[0][g[i][0]]=1;
            for(int j=0;j<9;j++)if(j!=i){
                int p=e(w[i],w[j]);
                full[1][g[i][1]*3+g[j][1]]|=1u<<p;
                for(int k=0;k<9;k++)if(i!=k&&j!=k){
                    int y=p*9+e(w[i],w[k])*3+e(w[j],w[k]);
                    full[2][9*g[i][2]+3*g[j][2]+g[k][2]]|=1u<<y;
                    ++tuples;
                }
            }
        }
    }while(next_permutation(q.begin(),q.end()));
    assert(ways==10);
}
void all(int k,const Alphabet&T){
    int b=power(3,k+1);assert(T.m==b&&T.data[31]==full[k]);
    long long count=0,distinct=0;
    for(int s=31;s>=0;s--){
        int d=__builtin_popcount(s);
        assert(int(T.data[s].size())==power(b,d));
        for(unsigned x:T.data[s]){count+=__builtin_popcount(x);distinct+=bool(x);}
        if(s==31)continue;
        int j=4;while(s>>j&1)--j;
        const V&larger=T.data[s|(1<<j)];
        int m=power(b,__builtin_popcount(s&((1<<j)-1)));
        V x(T.data[s].size(),0);
        for(int i=0;i<int(larger.size());i++)x[i/m/b*m+i%m]|=larger[i];
        assert(x==T.data[s]);
    }
    printf("projected %d distinct %lld accepted %lld\n",k+1,distinct,count);
}
}
int main(){
    read_tables();precompute();
    for(int i=0;i<3;i++)independent::full[i].resize(independent::power(3,5*(i+1)));
    for(int t=0;t<651;t++)for(int m=0;m<16384;m++)if(__builtin_popcount(m)==5)independent::fill(Ys[t],m);
    assert(independent::paths==83360&&independent::tuples==83360LL*9*8*7);
    printf("placements %lld ordered-triples %lld\n",independent::paths,independent::tuples);
    independent::all(0,singles);independent::all(1,pairs_);independent::all(2,triples);
}
