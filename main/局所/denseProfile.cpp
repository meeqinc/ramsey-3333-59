#define AS_COMMON_LIB
#include "commonRows.cpp"
#include "denseProfiles.hpp"
int main(int argc,char**argv){
    dense::prepareBase();
    for(int i=1;i<argc;i++)dense::rows(atoi(argv[i]),true);
}
