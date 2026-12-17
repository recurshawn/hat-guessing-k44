// Simulated annealing for ordinary hat guessing on K_{n,n} with q colours (n=4 by default).
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <string.h>
#define N 4
int Q=4, NP;
int pt[256][N];
int F[256][N], G[256][N];       // F[y][i]: A-vertex i guess when B wears y; G[x][k]
static unsigned long long s[2];
static inline unsigned long long rnd(void){unsigned long long s1=s[0];const unsigned long long s0=s[1];s[0]=s0;s1^=s1<<23;s[1]=s1^s0^(s1>>17)^(s0>>26);return s[1]+s0;}
static inline double urand(void){return (rnd()>>11)*(1.0/9007199254740992.0);}
int idx(int *c){int r=0;for(int i=0;i<N;i++)r=r*Q+c[i];return r;}
static inline int inG(int x,int y){for(int k=0;k<N;k++) if(pt[y][k]==G[x][k]) return 0; return 1;}
static inline int inF(int x,int y){for(int i=0;i<N;i++) if(pt[x][i]==F[y][i]) return 0; return 1;}
long cost(void){long c=0;for(int x=0;x<NP;x++)for(int y=0;y<NP;y++)c+=inF(x,y)&&inG(x,y);return c;}
// delta for setting F[y][i]=b
int dF(int y,int i,int b){int a=F[y][i]; if(a==b) return 0; int d=0; int c[N];
  for(int x=0;x<NP;x++){int v=pt[x][i]; if(v!=a&&v!=b) continue; int ok=1; for(int j=0;j<N;j++) if(j!=i&&pt[x][j]==F[y][j]){ok=0;break;} if(!ok) continue;
    if(inG(x,y)) d+= (v==a)?1:-1;}
  return d;}
int dG(int x,int k,int b){int a=G[x][k]; if(a==b) return 0; int d=0;
  for(int y=0;y<NP;y++){int v=pt[y][k]; if(v!=a&&v!=b) continue; int ok=1; for(int j=0;j<N;j++) if(j!=k&&pt[y][j]==G[x][j]){ok=0;break;} if(!ok) continue;
    if(inF(x,y)) d+= (v==a)?1:-1;}
  return d;}
int main(int argc,char**argv){
  unsigned long long seed=argc>1?atoll(argv[1]):1; long iters=argc>2?atol(argv[2]):100000000; double T0=argc>3?atof(argv[3]):2.0, T1=argc>4?atof(argv[4]):0.05; if(argc>5) Q=atoi(argv[5]);
  s[0]=seed*0x9E3779B97F4A7C15ULL+1; s[1]=seed^0xDEADBEEF; NP=1; for(int i=0;i<N;i++)NP*=Q;
  for(int p=0;p<NP;p++){int r=p;for(int i=N-1;i>=0;i--){pt[p][i]=r%Q;r/=Q;}}
  for(int p=0;p<NP;p++)for(int i=0;i<N;i++){F[p][i]=rnd()%Q;G[p][i]=rnd()%Q;}
  long c=cost(), best=c;
  for(long t=0;t<iters;t++){
    double T=T0*pow(T1/T0,(double)t/iters);
    int side=rnd()&1, p=rnd()%NP, i=rnd()%N, b=rnd()%Q;
    int d= side? dG(p,i,b): dF(p,i,b);
    if(d<=0 || urand()<exp(-d/T)){ if(side) G[p][i]=b; else F[p][i]=b; c+=d;
      if(c<best){best=c; if(best==0){ printf("WIN seed %llu\n",seed); FILE*o=fopen("win.txt","w"); for(int p2=0;p2<NP;p2++){for(int j=0;j<N;j++)fprintf(o,"%d",F[p2][j]);fprintf(o," ");for(int j=0;j<N;j++)fprintf(o,"%d",G[p2][j]);fprintf(o,"\n");} fclose(o); printf("check %ld\n",cost()); return 0;}}}
    if(t%(iters/20)==0){printf("t=%ld T=%.3f c=%ld best=%ld\n",t,T,c,best);fflush(stdout);}
  }
  printf("final best %ld (check %ld)\n",best,cost()); return 0;}
