// Audit the common inputs of the external 16-by-14 rectangle tests.
// Rebuild the allowed rows by disjoint subsets, without using build()
// or shortWords() to generate the comparison set. Enumerate *every*
// placement inside each column support, with no isomorphism reduction.
#define AS_COMMON_LIB
#include "commonRows.cpp"
#include "denseProfiles.hpp"
#include <tuple>
namespace witness {
using namespace std;
using Size=unsigned;
inline int cnt(Size b){return __builtin_popcount(b);}
inline int lo(Size b){assert(b);return __builtin_ctz(b);}
int supportTypes=0;
long long fitsCount=0,choiceCount=0;
long long found[6]{},tried[6]{},projections=0;
void symmetries(){
    for(int t=0;t<2;t++){
        assert(autos_[t].size()==(t?32u:160u));
        for(const auto&p:autos_[t]){
            unsigned used=0;
            for(int i=0;i<16;i++){
                assert(p[i]>=0&&p[i]<16);used|=1u<<p[i];
                for(int j=0;j<16;j++)assert(X[t].a[p[i]][p[j]]==X[t].a[i][j]);
            }
            assert(used==65535u);
        }
        orderRows(t,16);
        assert(chain[0]==0&&maskOrder[0]==65535);
        for(int d=0;d<16;d++){
            assert((maskOrder[d]>>chain[d])&1);
            for(int b=0;b<16;b++)if(maskOrder[d]>>b&1){
                bool ok=false;
                for(auto&p:autos_[t])if(p[chain[d]]==b){
                    int i=0;while(i<d&&p[chain[i]]==chain[i])++i;
                    if(i==d){ok=true;break;}
                }
                assert(ok);
            }
        }
    }
    // Every labelling of a pentagon in the full tables is represented.
    int raw=0;
    for(int t=0;t<2;t++){
        const auto&K=X[t];
        int p[5];
        auto go=[&](auto&&go,int d)->void{
            if(d<5){
                for(int i=0;i<16;i++){
                    int j=0;while(j<d&&K.a[p[j]][i]==(d-j==1||d-j==4?2:3))++j;
                    if(j==d){p[d]=i;go(go,d+1);}
                }
                return;
            }
            raw++;bool ok=false;
            for(const auto&b:dense::base)if(b.t==t){
                unsigned m=0;
                for(int u:b.a)m|=1u<<u;
                assert(cnt(m)==5&&(m^65535u)==unsigned(b.left));
                for(const auto&a:autos_[t]){
                    int i=0;while(i<5&&a[p[i]]==b.a[i])++i;
                    if(i==5)ok=true;
                }
            }
            assert(ok);
        };
        go(go,0);
    }
    printf("full cycles %d representatives %zu\n",raw,dense::base.size());assert(raw==320);
}
bool sameRemainder(const Col&K,const Modelled&M,int n,int*rest,int*word){
    if(M.n!=n)return false;
    int im[16];
    auto iso=[&](auto&&iso,int i,unsigned used)->bool{
        if(i==n)return true;
        for(int j=0;j<n;j++)if(!(used>>j&1)&&M.words[j]==word[i]){
            int k=0;
            while(k<i&&K.a[rest[k]][rest[i]]==M.colors[im[k]][j])++k;
            if(k==i){im[i]=j;if(iso(iso,i+1,used|(1u<<j)))return true;}
        }
        return false;
    };
    return iso(iso,0,0u);
}
struct Input {
    bool single[243]{};
    unsigned char pairMask[243][243]{};
    State* state;
    Rights* right;
    void collect(int y){
        state=state_[y];right=law[y];
        assert(0<state->M.size()&&state->M.size()<=8);
        const auto&p=W[y];int k=p.size(),v[5];
        for(const auto&K:X){
            auto dfs=[&](auto&&dfs,int i,unsigned taken)->void{
                if(i<k){
                    for(int u=0;u<16;u++)if(!(taken>>u&1)){
                        int a=0;while(a<i&&Y.a[p[a]][p[i]]==K.a[v[a]][u])++a;
                        if(a==i){v[i]=u;dfs(dfs,i+1,taken|1u<<u);}
                    }
                    return;
                }
                ++fitsCount;
                int a[16],code[16],n=0;
                for(int u=0;u<16;u++)if(!(taken>>u&1)){
                    int w=0,mul=1;
                    for(int t=k-1;t>=0;t--){
                        w+=(K.a[u][v[t]]-1)*mul;mul*=3;
                    }
                    assert(0<=w&&w<243);
                    single[w]=true;a[n]=u;code[n++]=w;
                }
                int z=0;while(z<int(state->M.size())&&!sameRemainder(K,state->M[z],n,a,code))++z;
                assert(z<int(state->M.size()));
                for(int b=0;b<n;b++){
                    int U=code[b];assert((state->single[U]>>z)&1);
                    for(int c=0;c<n;c++)if(b!=c){
                        int V=code[c],h=K.a[a[b]][a[c]];
                        assert(1<=h&&h<=3&&(state->pairs[h][U][V]>>z&1));
                        pairMask[U][V]|=1u<<h;
                    }
                }
            };
            dfs(dfs,0,0);
        }
        for(int u=0;u<243;u++){
            assert(single[u]==right->individual[u]);
            for(int v=0;v<243;v++)assert(pairMask[u][v]==right->between[u][v]);
        }
    }
};
map<string,Input> direct;
const Input* column[16];
void supports(){
    for(int i=0;i<Y.n;i++){
        vector<int> neighbours;
        for(int j=0;j<Y.n;j++)if(!Y.a[i][j])neighbours.push_back(j);
        assert(W[i]==neighbours);
        string key;
        for(int a:neighbours)for(int b:neighbours)key.push_back('0'+Y.a[a][b]);
        auto [it,added]=direct.try_emplace(key);
        if(added){++supportTypes;it->second.collect(i);}
        column[i]=&it->second;
        assert(column[i]->state==state_[i]&&column[i]->right==law[i]);
    }
}
bool inv[4][1<<14];
unsigned adj[14][4];
unsigned hashword(unsigned b,unsigned c,unsigned d){
    // b,c,d are the sets of locations of 1,2,3.
    return (b|d)|((c|d)<<14);
}
void auditWords(int j){
    constexpr unsigned whole=16383u;
    assert(Y.n==14);
    for(int a=0;a<14;a++){
        fill_n(adj[a],4,0u);
        for(int b=0;b<14;b++)if(b!=a)adj[a][Y.a[a][b]]|=1u<<b;
    }
    for(int c:{0,2,3}){
        inv[c][0]=true;
        for(unsigned s=1;s<=whole;s++)inv[c][s]=inv[c][s&(s-1)]&&!(adj[lo(s)][c]&s);
    }
    vector<unsigned> lists[6];
    for(unsigned a=1;a<=whole;a++){
        int w=cnt(a);if((w!=4&&w!=5)||!inv[0][a])continue;
        if(w==4){
            // Include exactly the four-sets on which both surviving
            // colours form a path, using the edge count of each colour.
            int e=0;
            for(unsigned t=a;t;t&=t-1)e+=cnt(a&adj[lo(t)][2]);
            if(e!=6)continue;
        }
        unsigned rest=whole^a;
        for(unsigned c=rest;;c=(c-1)&rest){
            if(inv[2][c]){
                unsigned free=rest^c;
                for(unsigned d=free;;d=(d-1)&free){
                    if(inv[3][d]){
                        ++tried[w];bool ok=true;
                        for(unsigned t=a;t&&ok;t&=t-1){
                            int y=lo(t);unsigned q=0,p=1;
                            assert((a&adj[y][0])==0);
                            for(auto u=W[y].rbegin();u!=W[y].rend();++u){
                                q+=p*(((c>>*u)&1)+2*((d>>*u)&1));p*=3;
                            }
                            ok=column[y]->single[q];
                        }
                        if(ok)lists[w].push_back(hashword(free^d,c,d));
                    }
                    if(!d)break;
                }
            }
            if(!c)break;
        }
    }
    R.clear(); build(0,0);int l=R.size();shortWords(0,0);
    vector<unsigned> made[6];
    for(int row=0;row<int(R.size());row++){
        auto&r=R[row];int w=cnt(r.mask[0]);assert(w==(row<l?5:4));
        assert((r.mask[0]|r.mask[1]|r.mask[2]|r.mask[3])==whole);
        assert(w+cnt(r.mask[1])+cnt(r.mask[2])+cnt(r.mask[3])==14);
        assert(r.weight==cnt(r.mask[1]));
        for(unsigned b=r.mask[0];b;b&=b-1){
            int y=lo(b),v=0;
            for(int t:W[y]){
                assert(colorY(row,t)!=0);
                v=v*3+colorY(row,t)-1;
            }
            assert(r.code[y]==v);
        }
        made[w].push_back(dense::encode(r));
    }
    for(int w:{4,5}){
        sort(lists[w].begin(),lists[w].end());
        sort(made[w].begin(),made[w].end());
        assert(made[w]==lists[w]&&adjacent_find(made[w].begin(),made[w].end())==made[w].end());
        found[w]+=made[w].size();
    }
    printf("rows %d %zu %zu\n",j,made[5].size(),made[4].size());
}
}
int main(int argc,char**argv){
    dense::prepareBase();
    witness::symmetries();
    for(int i=0;i<655;i++){
        Y=Ys[i];prepare();setStates();witness::supports();
    }
    printf("supports %d injections %lld\n",witness::supportTypes,witness::fitsCount);
    fflush(stdout);
    for(int a=1;a<argc;a++){
        int i=atoi(argv[a]);assert(0<=i&&i<651);
        Y=Ys[i];prepare();setStates();witness::supports();
        witness::auditWords(i);fflush(stdout);
    }
    for(int w:{5,4})printf("total %d tested %lld valid %lld\n",w,witness::tried[w],witness::found[w]);
}
