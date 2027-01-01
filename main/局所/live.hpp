#ifdef NDEBUG
#error checks must be enabled
#endif
// Check the binary LRAT proof during the run, keeping only active clauses.
// Interface: accept positive, ordered references strictly proving RUP.
#include <memory>
#include <functional>
struct Live {
    static constexpr unsigned block=65536;
    struct Chunk {
        std::unique_ptr<int[]> C[block];
        unsigned used=0;
    };
    std::vector<std::unique_ptr<Chunk>> chunks;
    std::array<signed char,65536> state{};
    std::vector<int> units,line;
    size_t bytes=0, learned=0;
    unsigned last=0,shift=0,num=0;
    int stage=0,cid=0;
    bool contradiction=false,empty=false;
    void insert(unsigned id,const std::vector<int>&v){
        assert(id>last&&!v.empty());
        last=id;
        unsigned k=id/block;
        if(k>=chunks.size())chunks.resize(k+1);
        if(!chunks[k])chunks[k]=std::make_unique<Chunk>();
        auto &s=*chunks[k];
        auto &p=s.C[id%block];
        assert(!p);
        p.reset(new int[v.size()+1]);
        std::copy(v.begin(),v.end(),p.get());
        p[v.size()]=0;
        s.used++;
    }
    void drop(int id){
        assert(id>0&&unsigned(id)<=last);
        auto &s=chunks[id/block];
        assert(s&&s->C[id%block]);
        s->C[id%block].reset();
        if(!--s->used)s.reset();
    }
    inline void put(int x){
        assert(x&&abs(x)<int(state.size()));
        auto &v=state[abs(x)];
        if(v){if((v>0)!=(x>0))contradiction=true;}
        else{units.push_back(abs(x));v=x>0?1:-1;}
    }
    inline void step(int i){
        assert(!contradiction&&i>0&&unsigned(i)<=last);
        auto &q=chunks[i/block];
        assert(q&&q->C[i%block]);
        int u=0;
        for(auto p=q->C[i%block].get();*p;p++){
            int a=*p,e=state[abs(a)];
            if(!e){assert(u==0);u=a;}
            else assert((a>0)!=(e>0));
        }
        if(u) put(u);
        else contradiction=true;
    }
    void consume(const unsigned char*p,int size){
        bytes+=size;
        for(int i=0;i<size;i++){
            unsigned b=p[i];
            if(empty)break;
            if(stage==0){assert(b=='a'||b=='d');stage=b=='a'?1:4;continue;}
            assert(shift<=28&&(shift<28||b<16));
            num|=(b&127)<<shift;
            if(b&128){shift+=7;continue;}
            assert(num!=1);
            int t=num&1?-int(num>>1):int(num>>1);
            num=shift=0;
            switch(stage){
              case 1:
                 assert(t>0&&unsigned(t)>last);
                 cid=t;stage=2;break;
              case 2:
                 if(t){put(-t);line.push_back(t);}
                 else stage=3;
                 break;
              case 3:
                 if(t){step(t);break;}
                 assert(contradiction);
                 ++learned;
                 if(line.empty()){empty=true;break;}
                 insert(cid,line);
                 for(int q:units)state[q]=0;
                 units.clear();line.clear();contradiction=false;stage=0;
                 break;
              case 4:
                 if(t)drop(t);else stage=0;
                 break;
              default:abort();
            }
        }
    }
};
struct Proof : Live {
    static int output(void *p,const char *q,int n){
        static_cast<Proof*>(p)->consume(reinterpret_cast<const unsigned char*>(q),n);
        return n;
    }
    FILE* proof;
    CaDiCaL::Solver solver;
    Proof(){
        proof=funopen(this,nullptr,output,nullptr,nullptr);assert(proof);
        solver.set("quiet",1);
        assert(solver.set("lrat",1)&&solver.set("binary",1)&&solver.set("factor",0));
        assert(solver.trace_proof(proof,"run.lrat"));
    }
    void given(const std::vector<int>&v){
        // Derived literals are checked in put(). Guard inputs separately,
        // before any input reference can be used to index state[].
        for(int x:v)assert(x!=0&&x>-int(state.size())&&x<int(state.size()));
        insert(last+1,v);
        for(int x:v)solver.add(x);
        solver.add(0);
    }
    void finish(){solver.close_proof_trace();assert(fflush(proof)==0);}
    ~Proof(){fclose(proof);}
};
