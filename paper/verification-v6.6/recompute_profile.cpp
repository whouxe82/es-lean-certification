#include <algorithm>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <string>
#include <vector>
using i64 = std::int64_t;
struct Witness { i64 u=0, v=0; int channel=0; explicit operator bool() const { return channel!=0; } };
Witness test(i64 p, int d, i64 u, i64 v) {
    if ((u+v)%d==0) return {u,v,2};
    if ((u+p*v)%d==0) return {u,v,1};
    return {};
}
int main(int argc,char**argv) {
    if(argc!=2) { std::cerr<<"usage: recompute_profile OUTPUT_DIRECTORY\n";return 2; }
    constexpr int N=10000000, R=120, XMAX=N/4+R;
    std::vector<bool> composite(N,false);
    for(int p=2;i64(p)*p<N;++p) if(!composite[p])
        for(int n=p*p;n<N;n+=p) composite[n]=true;
    std::vector<int> spf(XMAX+1,0);
    for(int p=2;p<=XMAX;++p) if(!spf[p]) {
        spf[p]=p;
        if(i64(p)*p<=XMAX) for(int n=p*p;n<=XMAX;n+=p) if(!spf[n]) spf[n]=p;
    }
    std::vector<int> primes;
    for(int p=2;p<N;++p) if(!composite[p]) {
        int a=p%840;
        if(a==1||a==121||a==169||a==289||a==361||a==529) primes.push_back(p);
    }
    i64 hits1[R+1]={},hits2[R+1]={},risk1[R+1]={},risk2[R+1]={},new1[R+1]={},new2[R+1]={};
    std::ofstream first(std::string(argv[1])+"/profile_first_witnesses.csv");
    first<<"p,first_j_s1,u_s1,v_s1,channel_s1,first_j_s2,u_s2,v_s2,channel_s2\n";
    std::vector<int> unresolved1,unresolved2;
    int max_j2=0,max_p2=0;
    for(int p:primes) {
        bool alive1=true,alive2=true; int first1=0,first2=0; Witness fw1,fw2;
        for(int j=1;j<=R;++j) {
            int d=4*j-1, x=(p+d)/4, y=x;
            std::vector<std::vector<i64>> powers;
            while(y>1) {
                int q=spf[y]; i64 z=1; std::vector<i64> pp;
                while(y%q==0){y/=q;z*=q;pp.push_back(z);} powers.push_back(pp);
            }
            Witness w1=test(p,d,1,1);
            for(auto const&pp:powers) for(i64 q:pp) {
                if(!w1) w1=test(p,d,q,1);
                if(!w1) w1=test(p,d,1,q);
            }
            Witness w2=w1;
            for(std::size_t a=0; a<powers.size()&&!w2; ++a)
                for(std::size_t b=a+1;b<powers.size()&&!w2;++b)
                    for(i64 q:powers[a]) for(i64 r:powers[b]) {
                        if(!w2) w2=test(p,d,q*r,1);
                        if(!w2) w2=test(p,d,q,r);
                        if(!w2) w2=test(p,d,r,q);
                        if(!w2) w2=test(p,d,1,q*r);
                    }
            hits1[j]+=bool(w1);hits2[j]+=bool(w2);
            if(alive1) { ++risk1[j]; if(w1){++new1[j];alive1=false;first1=j;fw1=w1;} }
            if(alive2) { ++risk2[j]; if(w2){++new2[j];alive2=false;first2=j;fw2=w2;} }
        }
        if(alive1)unresolved1.push_back(p);
        if(alive2)unresolved2.push_back(p);
        if(first2>max_j2){max_j2=first2;max_p2=p;}
        first<<p<<','<<first1<<','<<fw1.u<<','<<fw1.v<<','<<fw1.channel<<','<<first2<<','<<fw2.u<<','<<fw2.v<<','<<fw2.channel<<'\n';
    }
    std::ofstream out(std::string(argv[1])+"/profile_exact.csv");
    out<<"j,d,population,s1_success,s2_success,s1_at_risk,s2_at_risk,s1_first_success,s2_first_success\n";
    for(int j=1;j<=R;++j)out<<j<<','<<4*j-1<<','<<primes.size()<<','<<hits1[j]<<','<<hits2[j]<<','<<risk1[j]<<','<<risk2[j]<<','<<new1[j]<<','<<new2[j]<<'\n';
    std::cout<<"population "<<primes.size()<<"\nmax first S2 index "<<max_j2<<" prime "<<max_p2<<"\nS1 unresolved at R="<<R<<":";
    for(int p:unresolved1)std::cout<<' '<<p;
    std::cout<<"\nS2 unresolved at R="<<R<<":";for(int p:unresolved2)std::cout<<' '<<p;std::cout<<'\n';
}
