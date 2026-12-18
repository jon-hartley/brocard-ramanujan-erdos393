import sys, time
from fn2 import solve
for n in range(int(sys.argv[1]), int(sys.argv[2])+1, int(sys.argv[3])):
    t0=time.time(); m,S=solve(n)
    print(n,m,round(m/n,3),len(S),S[0],S[-1],f"{time.time()-t0:.1f}s",flush=True)
