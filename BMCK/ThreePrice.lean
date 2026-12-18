import BMCK.ThreeCells
open Filter Topology
open scoped OnePoint ZeroAtInfty
noncomputable section
namespace Forest
set_option linter.unusedSectionVars false

lemma uPolynomial (n : ℕ) :
    (Rval (n+1)-1)^2 = 2*((n:ℝ)+1)*Rval (n+1) := by
  unfold Rval
  push_cast
  linear_combination Real.sq_sqrt (by positivity : 0 ≤ ((n:ℝ)+1)*(n+1+2))

/-- The arithmetic obstruction at t = U_{n+1}. -/
lemma uPriceAux {t n x V d b : ℝ} (ht : 3 < t) (hn : 1 ≤ n)
    (hp : (t-1)^2 = 2*(n+1)*t)
    (hV : 0 < V) (he : V=t-1-d) (hd : 0 ≤ d)
    (hx : 0 ≤ x) (h3 : 3*x ≤ 1+d) (hb : 0 ≤ b)
    (loss : (1-b)*x+(1/t)*x ≤ d) :
    t ≤ 1+(1+d-2*x)*b+2*t/(V+2*x)+n*(2*t/V) := by
  by_contra! h
  have ht0 : 0 < t := by linarith
  have h4 : 4*t ≤ (t-1)^2 := by nlinarith
  have hA : 0 < V+2*x := by positivity
  have hB := mul_nonneg (show 0 ≤ 1+d-2*x by linarith) hb
  have hN : n*(2*t/V) < t-1 := by linarith [div_pos (mul_pos (by norm_num : (0:ℝ)<2) ht0) hA]
  rw [← mul_div_assoc,div_lt_iff₀ hV] at hN
  have hv : t-1 < 2*V := by
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ t-1 by linarith)
    nlinarith
  have hlin : V*((1+d-2*x)*b)+(t-1)*d < 4*t*x/(V+2*x) := by
    have hh := mul_lt_mul_of_pos_left h hV
    have ha : V*(n*(2*t/V))=2*n*t := by field_simp;ring
    have hq : V*(2*t/(V+2*x))=2*t-4*t*x/(V+2*x) := by field_simp;ring
    simp only [mul_add] at hh
    rw [ha,hq] at hh
    linarith [congrArg (fun z : ℝ => (t-1)*z) he]
  have hL : (t-1)*d < 4*t*x/(V+2*x) := by linarith [mul_nonneg hV.le hB]
  rw [lt_div_iff₀ hA] at hL
  have hprod : d*(V+2*x) < (t-1)*x := by
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ t-1 by linarith)
    nlinarith [mul_le_mul_of_nonneg_right h4 hx]
  have hd2 : d < 2*x := by
    apply lt_of_mul_lt_mul_left _ hV.le
    linarith [mul_le_mul_of_nonneg_right hv.le hx,mul_nonneg hd hx]
  have hu : t-1 < V+2*x := by linarith
  have hsm : d < x := by
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ t-1 by linarith)
    nlinarith [mul_le_mul_of_nonneg_right hu.le hd]
  have hu' : 4*t*x/(V+2*x) ≤ (t-1)*x := by
    rw [div_le_iff₀ hA]
    have h' : 4*t ≤ (t-1)*(V+2*x) := by
      nlinarith [mul_le_mul_of_nonneg_left hu.le (show 0 ≤ t-1 by linarith)]
    nlinarith [mul_le_mul_of_nonneg_right h' hx]
  have hl : V*(x*b) + V*d ≥ V*x + V*((1/t)*x) := by
    linarith [mul_le_mul_of_nonneg_left loss hV.le]
  have hg : d*x ≤ V*((1/t)*x) := by
    rw [← mul_assoc,← mul_div_assoc,mul_one]
    exact mul_le_mul_of_nonneg_right ((le_div_iff₀ ht0).mpr
      (by nlinarith [mul_le_mul_of_nonneg_right (show d ≤ 1/2 by linarith) ht0.le])) hx
  have hh : V*(x*b) ≤ V*((1+d-2*x)*b) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) hb) hV.le
  linarith [congrArg (fun z : ℝ => z*x) he,congrArg (fun z : ℝ => z*d) he,sq_nonneg d]

lemma uPrice {n : ℕ} (hn : 1 ≤ n) {t x Q b : ℝ} (ht : t=Rval (n+1))
    (hQ : 1 ≤ Q) (hQt : Q < t) (hx : 0 ≤ x) (h3 : 3*x ≤ Q) (hb : 0 ≤ b)
    (loss : 1+(1-b)*x+(1/t)*x ≤ Q) :
    t ≤ 1+(Q-2*x)*b+2*t/(t-Q+2*x)+n*(2*t/(t-Q)) := by
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hpoly : (t-1)^2=2*((n:ℝ)+1)*t := ht.symm ▸ uPolynomial n
  have ht3 : 3 < t := by
    by_contra! h
    nlinarith [mul_nonneg (show 0 ≤ t-1 by linarith) (show 0 ≤ 3-t by linarith)]
  have he := uPriceAux (d:=Q-1) ht3 hn' hpoly (sub_pos.mpr hQt) (by ring)
    (sub_nonneg.mpr hQ) hx (by linarith) hb (by linarith)
  rwa [add_sub_cancel] at he
end Forest
end
#print axioms Forest.uPrice
