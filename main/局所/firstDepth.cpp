// Recompute the first level without running expand, tailCut, cheapFirst,
// update, trial, or the end tests. Uses the same sorted row order and Y group.
#define LIGHT_FIRST
#define JOINT_AS_LIB
#include "joint14.cpp"
vector<Perm> symY;
void getY(int d,Perm &p,unsigned used){
    if(d==Y.n){symY.push_back(p);return;}
    for(int u=0;u<Y.n;u++)if(!(used>>u&1)){
        bool ok=true;
        for(int j=0;j<d;j++)if(Y.a[d][j]!=Y.a[u][p[j]]){ok=false;break;}
        if(ok){p[d]=u;getY(d+1,p,used|(1u<<u));}
    }
}
#include <sstream>
using RowKey=array<unsigned,4>;
RowKey key(const Row&r){
    RowKey w{};
    for(int c=0;c<4;c++)w[c]=r.mask[c];
    return w;
}
long long firstCount(){
    map<RowKey,int> index;
    for(int i=0;i<n;i++)assert(index.emplace(key(R[i]),i).second);
    Perm g{};
    symY.clear();getY(0,g,0);assert(!symY.empty());
    set<RowKey> used;
    long long first=0;
    for(int i=0;i<n;i++){
        auto &r=R[i];
        if(used.count(key(r)))continue;
        for(auto &m:symY){
            RowKey w{};
            for(int j=0;j<Y.n;j++)for(int c=0;c<4;c++)
                if((r.mask[c]>>j)&1)w[c]|=1u<<m[j];
            assert(index.at(w)>=i);
            used.insert(w);
        }
        // No previous row, so only the single-column test can apply.
        for(int j=0;j<Y.n;j++)if((r.mask[0]>>j)&1)
            assert(state_[j]->single[r.code[j]]!=0);
        int cols=0;
        for(int j=i;j<n && cols!=14;j++)cols|=link(r,R[j]);
        if(cols==14)++first;
    }
    assert(used.size()==R.size());
    return first;
}
int main(int argc,char**argv){
    assert(argc==3);
    read_tables();
    for(int h=0;h<2;h++){
        Perm p{};groups(h,p,0,0);
        orderRows(h,16);
        assert(chain[0]==0 && maskOrder[0]==65535);
        int k=__builtin_popcount(maskOrder[1]);
        assert(k==(h?2:5));
        int cnt[4]{};
        for(int j=1;j<16;j++)++cnt[X[h].a[0][j]];
        for(int c=1;c<=3;c++)assert(cnt[c]==5);
        printf("shape %c second orbit %d\n","UT"[h],k);
    }
    map<int,map<pair<int,char>,long long>> need;
    for(int p=1;p<=2;p++){
        ifstream f(argv[p]);assert(f);
        string line;
        while(getline(f,line)){
            int i,d,b,test,size;char h;string res;double t;
            long long nodes,a,z,c,r,s;
            istringstream u(line);
            assert(u>>i>>h>>res>>d>>b>>test>>size>>nodes>>t>>a>>z>>c>>r>>s);
            assert(i>=0 && i<651 && r==1 && d==16-p && res=="NO" && (h=='U'||h=='T'));
            assert(need[i].emplace(make_pair(d,h),s).second);
        }
    }
    assert(need.size()==332);
    long long total=0;
    for(auto&[id,expected]:need){
        assert(expected.size()==4);
        Y=Ys[id];prepare();setStates();matrix();
        long long t=firstCount();
        for(auto &[p,s]:expected){
            auto [d,h]=p;
            if(s!=t*(1+(d==14&&h=='T'))){
                fprintf(stderr,"mismatch %d %d %c %lld %lld\n",id,d,h,s,t);
                return 1;
            }
        }
        total+=t;
        printf("chart %d first %lld\n",id,t);
        fflush(stdout);
    }
    printf("PASS %zu charts, %zu counts, %lld initial assignments per shape\n",need.size(),need.size()*4,total);
}
