// A test double for live.hpp. Compile unaltered live.cpp, choice.cpp
// and direct59.cpp with this in place of live.hpp in a private tempdir.
// No solver or refutation runs. Capture each call to Proof::given.
#ifdef NDEBUG
#error assertions required
#endif
struct Proof {
    struct Stub {
        int solve() const { return 0; }
        bool set(const char *,int) const { return true; }
        bool configure(const char *) const { return true; }
        void limit(const char *,int) const {}
        long long get_statistic_value(const char *) const { return 0; }
    } solver;
    std::vector<uint32_t> word;
    bool empty=false;
    size_t bytes=0,learned=0;
    void given(const std::vector<int>& v) {
        assert(!v.empty());
        for(int x:v){
            assert(x>-65536 && x<65536 && x!=0);
            word.push_back(2*abs(x)+(x<0));
        }
        word.push_back(0);
    }
    void finish(){
        assert(0<word.size() && word.size()<(1u<<30));
        uint32_t n=4*word.size();
        assert(fwrite(&n,4,1,stdout)==1);
        assert(fwrite(word.data(),4,word.size(),stdout)==word.size());
        assert(fflush(stdout)==0);
    }
};
// Suppress the caller's human-readable progress lines.
#define printf(...) ((void)0)
