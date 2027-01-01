#include <memory>
#define main original_proof23
#include "proof23.cpp"
#undef main
// The proof has two kinds of nodes: standard (old format) and
// invariant swaps on two vertices before assigning two edges.
struct Tree {
    unique_ptr<T> plain;
    int cost=0,count=0;
    int x,y,z,u,v;
    vector<int> steps;
    array<unique_ptr<Tree>,3> child;
    void write(FILE *f) {
        if(!plain&&!count){fprintf(f,"d\n");return;}
        if(plain){fprintf(f,"p\n");emit(f,plain.get());return;}
        fprintf(f,"s %d %d %d %d %d",x,y,z,u,v);
        for(int t:steps)fprintf(f," %d",t);
        fputc('\n',f);
        for(auto&h:child){assert(h);h->write(f);}
    }
};
struct Pair{int priority,x,y,z,mask;};
static int width;
bool close(S &s,vector<int>&trace){
    for(int again=1;again;){
        again=0;
        for(int x=2;x<n;x++)for(int y=x+1;y<n;y++)if(!s.used[x][y]){
            int m=s.mask(x,y);
            if(!m)return false;
            if(pc(m)==1){
                trace.push_back(edge(x,y)+256*__builtin_ctz(m));
                s.put(x,y,__builtin_ctz(m));again=1;
            }
        }
    }
    return true;
}
unique_ptr<Tree> prove(S s0,int d){
    unique_ptr<Tree> best;
    S s=s0;
    vector<int> trace;
    if(d && close(s,trace)){
        vector<Pair> options;
        for(int x=2;x<n;x++)for(int y=x+1;y<n;y++){
            bool twin=true;
            for(int k=0;k<n;k++)if(k!=x&&k!=y&&s.used[x][k]!=s.used[y][k])twin=false;
            if(!twin)continue;
            for(int z=2;z<n;z++)if(z!=x&&z!=y&&!s.used[x][z]){
                int m=s.mask(x,z);if(pc(m)!=2)continue;
                int points=0;
                for(int k=2;k<n;k++)if(k!=x&&k!=z&&k!=y){
                    int a=s.used[x][k]?(1<<(s.used[x][k]-1)):s.mask(x,k);
                    int b=s.used[k][z]?(1<<(s.used[k][z]-1)):s.mask(k,z);
                    if(a&b&m)points+=pc(a)==1||pc(b)==1?10:2;
                }
                if(s.used[x][y]&&(m>>(s.used[x][y]-1)&1))points+=60;
                options.push_back({points,x,y,z,m});
            }
        }
        stable_sort(options.begin(),options.end(),[](auto a,auto b){return a.priority>b.priority;});
        int trials=0;
        for(auto [p,x,y,z,m]:options){
            if(++trials>(d>=5?width:1))break;
            auto cur=make_unique<Tree>();
            cur->x=x;cur->y=y;cur->z=z;
            cur->cost=60+int(trace.size())*3;
            cur->steps=trace;cur->count=1;
            int i=__builtin_ctz(m),j=31-__builtin_clz(m);
            cur->u=i;cur->v=j;
            for(int k=0;k<3;++k){
                S t=s;
                int a=(k==2?j:i),b=(k==0?i:j);
                t.put(min(x,z),max(x,z),a);
                if(!(t.mask(y,z)>>b&1)){
                    auto o=make_unique<Tree>();
                    // This case clashes on the second edge. Use a
                    // canonical leaf understood by the verifier.
                    o->cost=2;o->x=o->y=o->z=-1;
                    cur->child[k]=move(o);continue;
                }
                t.put(min(y,z),max(y,z),b);
                auto o=prove(t,d-1);
                cur->cost+=o->cost;cur->count+=o->count;
                cur->child[k]=move(o);
                if(best&&cur->cost>=best->cost)break;
            }
            if(!best||cur->cost<best->cost)best=move(cur);
        }
    }
    if(!best||d<6){
        auto t=unique_ptr<T>(search(s0));
        int cost=t->cnt*16+t->forced*3;
        if(!best||cost<best->cost){
            best=make_unique<Tree>();best->cost=cost;best->plain=move(t);
        }
    }
    return best;
}
int main(int argc,char**argv){
    assert(argc==4||argc==5);mode=atoi(argv[1]);width=atoi(argv[2]);int dep=atoi(argv[3]);
    char buf[32];int all=0,orig=0;
    while(scanf("%9s",buf)==1){
        int x=2;S s;s.put(0,1,0);
        for(int i=0;i<9;i++)for(int j=0;j<buf[i]-'0';j++){
            s.put(0,x,i/3);s.put(1,x,i%3);++x;
        }
        assert(x==15);calls=0;
        auto t=prove(s,dep);
        auto old=unique_ptr<T>(search(s));
        int was=old->cnt*16+old->forced*3;
        printf("%s %d %d %d\n",buf,was,t->cost,t->count);fflush(stdout);
        all+=t->cost;orig+=was;
        if(argc>4){FILE*f=fopen((string(argv[4])+"/"+buf+".pair").c_str(),"w");assert(f);t->write(f);fclose(f);}
    }
    printf("total %d %d\n",orig,all);
}
