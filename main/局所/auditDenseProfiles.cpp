// Audit the projection of the five colour-1 neighbours in every row.
// Use the original X palettes, reverse column order and direct support
// intersections for the injections. No call into Profile from the
// comparison enumerator. auditLocalRows verifies coverage of the six
// anchors on all 320 labelled pentagons and the incoming row sets.
#define AS_COMMON_LIB
#include "commonRows.cpp"
#include "denseProfiles.hpp"
namespace dense {
#include "denseArc.hpp"
}
namespace audit{
using namespace dense;
using std::vector;
using std::array;
struct Image {
    unsigned left;
    int rank[16];
    Mask adj[16][4]{};
    int place[14];
    int baseColour[16][5]{};
    int q[14];
    int size;
    vector<Label> output;
    static int translate(int c){return c==1?0:c;}
    explicit Image(const Cycle&src){
        const auto &K=X[src.t];
        left=65535u;
        for(int a=0;a<5;a++){
            assert(left&(1u<<src.a[a]));
            left^=1u<<src.a[a];
            for(int b=0;b<a;b++)assert(K.a[src.a[a]][src.a[b]]==((a-b==1||a-b==4)?2:3));
        }
        for(int i=0;i<16;i++){
            for(int j=0;j<16;j++)if(j!=i)adj[i][translate(K.a[i][j])]|=1u<<j;
            for(int j=0;j<5;j++)baseColour[i][j]=translate(K.a[i][src.a[j]]);
        }
    }
    void match(int d,unsigned free){
        if(d==size){
            Label L{};
            for(int t=0;t<size;t++)for(int j=0;j<5;j++){
                int c=baseColour[place[t]][j];
                assert(c==0||c==2||c==3);
                if(c==3)L[j]|=1u<<q[t];
                if(c)L[j]|=1u<<(q[t]+14);
            }
            output.push_back(L);
            return;
        }
        for(int i=0;i<d && free;i++)free&=adj[place[i]][Y.a[q[i]][q[d]]];
        // 'free' now counts candidates for this single column. Later
        // columns can use any other site even if removed here.
        for(unsigned m=free;m;m&=m-1){
            int x=__builtin_ctz(m);
            place[d]=x;
            unsigned available=left;
            for(int p=0;p<=d;p++)available&=~(1u<<place[p]);
            match(d+1,available);
        }
    }
    void scan(unsigned m){
        size=0;
        for(int i=13;i>=0;i--)if(m>>i&1)q[size++]=i;
        output.clear();match(0,left);
    }
};
vector<Image> stars;
long long supports=0,images=0,labels=0,links=0,rowsChecked=0,eligible=0;
void verify(unsigned m,const Profile&f){
    assert(f.am==m*16385u&&f.count==__builtin_popcount(m));
    vector<Label> listed=f.allowed, actual;
    for(auto&b:stars){
        b.scan(m);
        actual.insert(actual.end(),b.output.begin(),b.output.end());
    }
    sort(listed.begin(),listed.end());sort(actual.begin(),actual.end());
    assert(listed==actual);
    unsigned h1=0;
    for(auto w:f.one)assert((w&~f.am)==0);
    const ArcTable arc(f);
    for(auto &L:actual){
        for(int i=0;i<5;i++){
            assert(f.one.count(L[i]));++h1;
            for(int j=0;j<5;j++)if(j!=i){
                int c=(j==(i+1)%5||i==(j+1)%5)?2:3;
                assert(arc.works(c,L[i],L[j]));
                ++links;
            }
        }
    }
    ++supports;images+=actual.size();labels+=h1;
}
void checkRings(){
    Y=Ys[0];
    for(int k=0;k<2;k++){
        const auto &K=X[k];initRowChecks(K,16);
        for(int x=0;x<16;x++){
            unsigned sel=0;
            for(int i=0;i<5;i++){
                int u=ringX[x][1][i];
                assert(K.a[x][u]==1);
                for(int j=0;j<i;j++)
                    assert(K.a[u][ringX[x][1][j]]==((i-j==1||i-j==4)?2:3));
                sel|=1u<<u;
            }
            assert(int(sel)==atX[x][1]);
        }
    }
}
void check(int id,int out,int dict,int ref[][12]){
    rows(id,false);
    assert(int(R.size())==out&&R.size()==pcs.size()&&int(dictionary.size())==dict);
    long long start=images;
    for(const auto&item:dictionary)verify(item.first,item.second);
    int arr[3][12]{};
    for(int i=0;i<out;i++){
        const auto&r=R[i];
        const auto&p=pcs[i];
        assert(p.f==&dictionary.at(r.mask[1]));
        int type=int(!p.f->allowed.empty())+2*int(__builtin_popcount(r.mask[0])==5);
        assert(type>0&&type==p.type&&p.f->count==r.weight&&r.weight<12);
        arr[type-1][r.weight]++;
        for(int j=0;j<14;j++){
            int code=int(p.code>>j&1)+2*int(p.code>>(14+j)&1);
            assert(r.mask[code]>>j&1);
        }
        ++rowsChecked;eligible+=type&1;
    }
    for(int a=0;a<3;a++)for(int w=0;w<12;w++)assert(arr[a][w]==ref[a][w]);
    printf("table %d rows %d supports %d placements %lld\n",id,out,dict,images-start);
    fflush(stdout);
}
}
int main(int argc,char**argv){
    using namespace audit;
    assert(argc==2);
    dense::prepareBase();checkRings();
    for(auto&u:dense::base)stars.emplace_back(u);
    ifstream src(argv[1]);int id,a,b,n,h,ref[3][12];
    set<int> idx;
    while(src>>id){
        assert(id>=0&&id<651&&idx.insert(id).second);
        assert(src>>a>>b>>n>>h);
        for(auto &ar:ref)for(int &v:ar)assert(src>>v);
        assert(n<=b&&a<=n);
        check(id,n,h,ref);
    }
    assert(src.eof()&&idx.size()==332);
    printf("verified %zu tables %lld rows %lld high-possible %lld supports %lld placements %lld labels %lld ordered pairs\n",
           idx.size(),rowsChecked,eligible,supports,images,labels,links);
}
