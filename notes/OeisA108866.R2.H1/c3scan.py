# search for primes p > 3 and 1 < m < p with p | num F(m) (and report p^2, p^3), F(m) = -2/m + sum_{k<=m} 2^k/k
from fractions import Fraction
import sys
M=int(sys.argv[1]); P=int(sys.argv[2])
sv=bytearray([1])*(P+1); sv[0:2]=b'\x00\x00'
for i in range(2,int(P**.5)+1):
    if sv[i]: sv[i*i::i]=bytearray(len(sv[i*i::i]))
primes=[i for i in range(5,P+1) if sv[i]]
S=Fraction(0); hits=[]
for m in range(1,M+1):
    S+=Fraction(2**m,m)
    if m<2: continue
    N=abs((S-Fraction(2,m)).numerator)
    for p in primes:
        if p<=m: continue
        if N%p==0:
            v=1
            while N%(p**(v+1))==0: v+=1
            hits.append((m,p,v))
print('m<=',M,'p<=',P,'p|num F(m) hits:',len(hits),' with v>=2:',[h for h in hits if h[2]>=2])
