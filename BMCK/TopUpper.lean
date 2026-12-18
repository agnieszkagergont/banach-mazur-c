import BMCK.Forest
open Filter Topology
open scoped OnePoint ZeroAtInfty
noncomputable section
namespace Forest
set_option linter.unusedSectionVars false

def A (n : ℕ) : ℝ := n+1+Real.sqrt ((n:ℝ)*(n+4))
lemma Apos {n : ℕ} (hn : 1 ≤ n) : 1 < A n := by
  have hh : (1:ℝ) ≤ n := by exact_mod_cast hn
  unfold A
  linarith [Real.sqrt_nonneg ((n:ℝ)*(n+4))]

lemma Aeq (n : ℕ) : A n ^ 2 - 2*((n:ℝ)+1)*A n - 2*(n:ℝ) + 1 = 0 := by
  unfold A
  linear_combination Real.sq_sqrt (by positivity : 0 ≤ (n:ℝ)*(n+4))

def up (t : ℝ) := (t+1)/2
def dn (t : ℝ) := (t-1)/2

lemma budget {n : ℕ} (hn : 1 ≤ n) : 1/up (A n) + (n:ℝ) / dn (A n) = 1 := by
  have ha := Apos hn
  have h1 : 0 < A n+1 := by linarith
  have h2 : 0 < A n-1 := by linarith
  unfold up dn
  field_simp
  nlinarith [Aeq n]

lemma convex {r x y l M a b : ℝ} (ha : 0 < a) (hb : 0 < b) (_hl : 0 ≤ l)
    (hc : 1/a+l/b ≤ 1) (hr : |r| ≤ M) (hx : |r+a*(x-r)| ≤ M)
    (hy : |y-x-l*(-r/b)| ≤ l*(M/b)) : |y| ≤ M := by
  have he : y = (1-1/a-l/b)*r + (1/a)*(r+a*(x-r)) + (y-x-l*(-r/b)) := by
    field_simp; ring
  have h : 0 ≤ 1-1/a-l/b := by linarith
  have hk := (abs_mul (1-1/a-l/b) r).le
  rw [abs_of_nonneg h] at hk
  have hj := (abs_mul (1/a) (r+a*(x-r))).le
  rw [abs_of_pos (by positivity : 0 < 1/a)] at hj
  calc |y| = |(1-1/a-l/b)*r + (1/a)*(r+a*(x-r)) + (y-x-l*(-r/b))| :=
          congrArg abs he
       _ ≤ _ := abs_add_le .. 
       _ ≤ ((1-1/a-l/b)*M + (1/a)*M) + l*(M/b) :=
          add_le_add ((abs_add_le ..).trans (add_le_add
            (hk.trans (mul_le_mul_of_nonneg_left hr h))
            (hj.trans (mul_le_mul_of_nonneg_left hx (by positivity))))) hy
       _ = M := by ring

/-- Rescaling by two fixed factors on the flat index set. -/
lemma twolim {G : Type*} {v : G × ℕ → ℝ} (hv : Tendsto v cofinite (𝓝 0)) (a b : ℝ) :
    Tendsto (fun p => (if p.2 = 0 then a else b) * v p) cofinite (𝓝 0) := by
  have ha := hv.const_mul a
  have hb := hv.const_mul b
  rw [mul_zero] at ha hb
  intro s hs
  change ∀ᶠ p in cofinite, (if p.2 = 0 then a else b) * v p ∈ s
  filter_upwards [ha.eventually hs,hb.eventually hs] with p hp hq
  split <;> assumption

variable {G B : Type*} [TopologicalSpace G] [DiscreteTopology G]
variable [TopologicalSpace B] [CompactSpace B] [T2Space B] {n : ℕ}

namespace Chart
variable (C : Chart B n)
def flattenMap (a b : ℝ) : Cc (Up G B) →ₗ[ℝ] Cc (Grid G) where
  toFun x := OnePoint.continuousMapMkDiscrete
    (fun p => x ∞ + (if p.2 = 0 then a else b) * C.raw x p) (x ∞)
    (by simpa only [add_zero] using (twolim (C.raw_null x) a b).const_add (x ∞))
  map_add' x y := by
    ext z
    induction z using OnePoint.rec with
    | infty => rfl
    | coe p =>
      let v := if p.2 = 0 then a else b
      change x ∞+y ∞+v*C.raw (x+y) p = (x ∞+v*C.raw x p)+(y ∞+v*C.raw y p)
      rw [← C.raw_eq, ← C.raw_eq, ← C.raw_eq]
      simp only [ContinuousMap.add_apply]; ring
  map_smul' c x := by
    ext z
    induction z using OnePoint.rec with
    | infty => rfl
    | coe p =>
      let v := if p.2 = 0 then a else b
      change c*x ∞+v*C.raw (c • x) p = c*(x ∞+v*C.raw x p)
      rw [← C.raw_eq, ← C.raw_eq]
      simp only [ContinuousMap.smul_apply, smul_eq_mul]; ring

lemma onto {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Function.Surjective (C.flattenMap (G:=G) a b) := by
  intro g
  have ht := ((OnePoint.continuous_iff_from_discrete _).mp g.continuous).sub
      (tendsto_const_nhds (x:=g ∞))
  rw [sub_self] at ht
  obtain ⟨x,hx,h⟩ := C.realize (g ∞) _ (twolim ht a⁻¹ b⁻¹)
  refine ⟨x,?_⟩
  ext z
  induction z using OnePoint.rec with
  | infty => exact hx
  | coe p =>
    change x ∞+(if p.2=0 then a else b)*C.raw x p = g p
    rw [hx,h]
    split <;> field_simp

lemma expand {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 1/a + (n:ℝ)/b ≤ 1)
    (x : Cc (Up G B)) : ‖x‖ ≤ ‖C.flattenMap a b x‖ := by
  let g := C.flattenMap a b x
  have hr : |x ∞| ≤ ‖g‖ := pt g ∞
  apply sup_le (norm_nonneg g)
  intro z
  induction z using OnePoint.rec with
  | infty => exact hr
  | coe p =>
    have h (j : ℕ) : |(row x p.1) (C.dst j) - (row x p.1) (C.src j) - (-x ∞/b)| ≤ ‖g‖/b := by
      change |C.edge (row x p.1) j - (-x ∞/b)| ≤ _
      have h' : |x ∞ + b*C.edge (row x p.1) j| ≤ ‖g‖ := pt g (↑(p.1,j+1))
      rw [le_div_iff₀ hb,← abs_of_pos hb,← abs_mul,abs_of_pos hb]
      convert h' using 2
      field_simp; ring
    obtain ⟨l,hl,hln,hx⟩ := C.path (row x p.1) _ _ (by positivity) h p.2
    exact convex ha hb hl ((add_le_add_left (div_le_div_of_nonneg_right hln hb.le) _).trans hc)
      hr (show |x ∞+a*(row x p.1 C.root - x ∞)| ≤ ‖g‖ from pt g (↑(p.1,(0:ℕ)))) hx

lemma contraction {t : ℝ} (ht : 1 < t) (x : Cc (Up G B)) :
    ‖C.flattenMap (up t) (dn t) x‖ ≤ t*‖x‖ := by
  have hm := norm_nonneg x
  apply sup_le (mul_nonneg (by linarith) hm)
  intro z
  induction z using OnePoint.rec with
  | infty => exact (pt x ∞).trans (le_mul_of_one_le_left hm ht.le)
  | coe p =>
    rcases p with ⟨i,_|j⟩
    · change |x ∞ + up t*(x (i,C.root)-x ∞)| ≤ _
      rw [show x ∞+up t*(x (i,C.root)-x ∞)=up t*x (i,C.root)-dn t*x ∞ by unfold up dn;ring]
      refine (abs_sub _ _).trans ?_
      rw [abs_mul,abs_mul,abs_of_pos (by unfold up;linarith : 0 < up t),
        abs_of_pos (by unfold dn;linarith : 0 < dn t)]
      exact (add_le_add (mul_le_mul_of_nonneg_left (pt x _) (by unfold up;linarith))
        (mul_le_mul_of_nonneg_left (pt x _) (by unfold dn;linarith))).trans_eq (by unfold up dn; ring)
    · change |x ∞ + dn t*(x (i,C.dst j)-x (i,C.src j))| ≤ _
      refine (abs_add_le ..).trans ?_
      rw [abs_mul,abs_of_pos (by unfold dn;linarith : 0 < dn t)]
      exact (add_le_add (pt x _) (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans
        (add_le_add (pt x _) (pt x _))) (by unfold dn;linarith))).trans_eq (by unfold dn;ring)

include C in
theorem upper (hn : 1 ≤ n) : Upper (Cc (Up G B)) (Cc (Grid G)) (A n) := by
  have ht := Apos hn
  have ha : 0 < up (A n) := by unfold up; linarith
  have hb : 0 < dn (A n) := by unfold dn; linarith
  exact upperOfLinear _ (C.contraction ht) (C.expand ha hb (budget hn).le) (C.onto ha hb)
end Chart
end Forest
