import sys
from fractions import Fraction
M=int(sys.argv[1]); B=int(sys.argv[2])
out=["import FormalConjectures.OEIS.«108866»","","namespace CCSmall",""]
for m in range(2,M):
    F=Fraction(-2,m)+sum(Fraction(2**(i+1),i+1) for i in range(m))
    N,D=F.numerator,F.denominator
    for p in range(4,B):
        if m%p and N%(p**3)==0: raise SystemExit(f"fail m={m} p={p}")
    out.append("set_option maxRecDepth 40000 in")
    out.append("set_option maxHeartbeats 4000000 in")
    out.append(f"theorem cc_{m} : ∀ p, p < {B} → 3 < p → ¬ p ∣ {m} → ¬ p ^ 3 ∣ (OeisA108866.ratExpression {m}).num.natAbs := by")
    out.append(f"  have h : OeisA108866.ratExpression {m} = (({N} : ℤ) : ℚ) / (({D} : ℤ) : ℚ) := by")
    out.append(f"    simp only [OeisA108866.ratExpression, Finset.sum_range_succ, Finset.sum_range_zero]")
    if m>=257:
        out.append("    rw [" + ", ".join(f"show (2:ℚ)^{k} = " + " * ".join(f"2^{c}" for c in [250]*(k//250) + ([k%250] if k%250 else [])) + " from by rw [" + ", ".join(["← pow_add"]*((k+249)//250-1)) + "]" for k in range(257,m+1)) + "]")
    out.append(f"    norm_num")
    out.append(f"  rw [h, Rat.num_div_eq_of_coprime (by norm_num) (by norm_num)]")
    out.append(f"  decide +kernel")
    out.append("")
out.append("set_option maxHeartbeats 0 in")
out.append("set_option maxRecDepth 40000 in")
out.append("/-- Bounded case of CC: for `1 < m < %d` and every prime `3 < p < %d` with `p ∤ m`, `p^3` does not divide the numerator of `F(m)`. -/" % (M,B))
out.append(f"theorem CC_box_{M}_{B} (p m : ℕ) (hp : p.Prime) (h3 : 3 < p) (hm : 1 < m) (hpm : ¬ p ∣ m) (hM : m < {M}) (hB : p < {B}) :")
out.append(f"    ¬ p ^ 3 ∣ (OeisA108866.ratExpression m).num.natAbs := by")
out.append(f"  interval_cases m <;> first " + " ".join(f"| exact cc_{m} p hB h3 hpm" for m in range(2,M)))
out.append("")
out.append("/-- Bounded case of C3: for every prime `3 < p < %d` and `1 < m < p`, `p^3` does not divide the numerator of `F(m)`. -/" % M)
out.append(f"theorem C3_below_{M} (p m : ℕ) (hp : p.Prime) (h3 : 3 < p) (hm : 1 < m) (hmp : m < p) (hB : p < {M}) :")
out.append(f"    ¬ p ^ 3 ∣ (OeisA108866.ratExpression m).num.natAbs :=")
out.append(f"  CC_box_{M}_{B} p m hp h3 hm (Nat.not_dvd_of_pos_of_lt (by omega) hmp) (by omega) (by omega)")
out.append("")
out.append("end CCSmall")
out.append(f"#print axioms CCSmall.C3_below_{M}")
out.append(f"#print axioms CCSmall.CC_box_{M}_{B}")
open(f"CC_box_{M}_{B}.lean","w").write("\n".join(out)+"\n")
print("ok")
