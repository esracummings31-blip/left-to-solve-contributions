import sys
from fractions import Fraction
from math import gcd
B=int(sys.argv[1]); A=int(sys.argv[2]) if len(sys.argv)>2 else 0
def isp(n): return n>1 and all(n%d for d in range(2,int(n**.5)+1))
out=["import FormalConjectures.OEIS.«108866»","","namespace W5Small",""]
ps=[p for p in range(max(5,A),B) if isp(p)]
for p in ps:
    F=Fraction(-2,p)+sum(Fraction(2**(i+1),i+1) for i in range(p))
    N,D=F.numerator,F.denominator
    assert N%p**5!=0
    out.append("set_option maxRecDepth 40000 in")
    out.append("set_option maxHeartbeats 4000000 in")
    out.append(f"theorem w5_{p} : ¬ {p} ^ 5 ∣ (OeisA108866.ratExpression {p}).num.natAbs := by")
    out.append(f"  have h : OeisA108866.ratExpression {p} = (({N} : ℤ) : ℚ) / (({D} : ℤ) : ℚ) := by")
    out.append(f"    simp only [OeisA108866.ratExpression, Finset.sum_range_succ, Finset.sum_range_zero]")
    if p>=257:
        out.append("    rw [" + ", ".join(f"show (2:ℚ)^{k} = " + " * ".join(f"2^{c}" for c in [250]*(k//250) + ([k%250] if k%250 else [])) + " from by rw [" + ", ".join(["← pow_add"]*((k+249)//250-1)) + "]" for k in range(257,p+1)) + "]")
    out.append(f"    norm_num")
    out.append(f"  rw [h, Rat.num_div_eq_of_coprime (by norm_num) (by norm_num)]")
    out.append(f"  norm_num")
    out.append("")
out.append("set_option maxHeartbeats 0 in")
out.append("set_option maxRecDepth 40000 in")
NAME=f"W5_below_{B}" if A==0 else f"W5_between_{A}_{B}"
out.append(f"theorem {NAME} (p : ℕ) (hp : p.Prime) (h3 : 3 < p) " + (f"(hA : {A} ≤ p) " if A else "") + f"(hB : p < {B}) :")
out.append(f"    ¬ p ^ 5 ∣ (OeisA108866.ratExpression p).num.natAbs := by")
out.append(f"  interval_cases p <;> first | exact w5_{ps[0]} " + " ".join(f"| exact w5_{p}" for p in ps[1:]) + " | exact absurd hp (by norm_num)")
out.append("")
out.append("end W5Small")
out.append(f"#print axioms W5Small.{NAME}")
open(f"{NAME}.lean","w").write("\n".join(out)+"\n")
print(len(ps),"primes")
