import BMCK.Coordinates
open Filter Topology
open scoped OnePoint ZeroAtInfty
noncomputable section
namespace Forest
set_option linter.unusedSectionVars false

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ}

def signB (b : Bool) : ℝ := if b then 1 else -1
lemma signAbs (b : Bool) : |signB b| = 1 := by cases b <;> norm_num [signB]

namespace Coordinates
variable (D : Coordinates E F n)
abbrev Paired := Out (Bool × ℕ)
def mix (h : ℝ) : E × Seq →ₗ[ℝ] Paired where
  toFun x := OnePoint.continuousMapMkDiscrete
    (fun p => x.2 p.2 + signB p.1*h*D.step x.1 p.2) (x.2 ∞) (by
      apply finiteRows
      intro i
      simpa only [mul_zero,add_zero] using
        ((OnePoint.continuous_iff_from_discrete _).mp x.2.continuous).add
          ((D.null x.1).const_mul (signB i*h)))
  map_add' x y := by
    ext z
    induction z using OnePoint.rec with
    | infty => rfl
    | coe p =>
      change (x.2+y.2) p.2 + signB p.1*h*D.step (x.1+y.1) p.2 =
        (x.2 p.2 + signB p.1*h*D.step x.1 p.2) + (y.2 p.2 + signB p.1*h*D.step y.1 p.2)
      simp;ring
  map_smul' c x := by
    ext z
    induction z using OnePoint.rec with
    | infty => rfl
    | coe p =>
      change (c • x.2) p.2 + signB p.1*h*D.step (c • x.1) p.2 =
        c*(x.2 p.2 + signB p.1*h*D.step x.1 p.2)
      simp;ring

lemma mix_hi {t : ℝ} (ht : 1 < t) (x : E × Seq) :
    ‖D.mix (dn t) x‖ ≤ t*‖x‖ := by
  have hp : 0 < dn t := by unfold dn;linarith
  have h0 := zero_lt_one.trans ht
  have h1 : ‖x.1‖ ≤ ‖x‖ := le_max_left .. 
  have h2 : ‖x.2‖ ≤ ‖x‖ := le_max_right ..
  apply sup_le (by positivity)
  intro z
  induction z using OnePoint.rec with
  | infty => exact ((pt x.2 ∞).trans h2).trans (le_mul_of_one_le_left (norm_nonneg _) ht.le)
  | coe p =>
    change |x.2 p.2 + signB p.1*dn t*D.step x.1 p.2| ≤ _
    apply (abs_add_le ..).trans
    rw [abs_mul,abs_mul,signAbs,one_mul,abs_of_pos hp]
    exact (add_le_add ((pt x.2 _).trans h2) (mul_le_mul_of_nonneg_left
      ((D.diff _ _).trans (mul_le_mul_of_nonneg_left h1 (by norm_num))) hp.le)).trans_eq
      (by unfold dn;ring)

lemma mix_lo {h : ℝ} (hh : 0 < h) (x : E × Seq) :
    ‖x.2‖ ≤ ‖D.mix h x‖ ∧ ∀ j, |D.step x.1 j| ≤ ‖D.mix h x‖ / h := by
  let M := ‖D.mix h x‖
  have H (j : ℕ) : |x.2 j| ≤ M ∧ |D.step x.1 j| ≤ M/h := by
    have hu : |x.2 j + 1*h*D.step x.1 j| ≤ M := pt (D.mix h x) (↑(true,j))
    have hv : |x.2 j + (-1)*h*D.step x.1 j| ≤ M := pt (D.mix h x) (↑(false,j))
    rw [abs_le] at hu hv
    rw [abs_le,abs_le,le_div_iff₀ hh,← neg_div,div_le_iff₀ hh]
    constructor <;> constructor <;> linarith
  refine ⟨sup_le (norm_nonneg _) ?_,fun j => (H j).2⟩
  intro z
  induction z using OnePoint.rec with
  | infty => exact pt (D.mix h x) ∞
  | coe j => exact (H j).1

lemma mix_onto {h : ℝ} (hh : 0 < h) (y : F) (z : Paired) :
    ∃ x : E × Seq, D.head x.1 = y ∧ D.mix h x = z := by
  have hz (i : Bool) : Tendsto (fun j : ℕ => z (i,j)) cofinite (𝓝 (z ∞)) :=
    ((OnePoint.continuous_iff_from_discrete _).mp z.continuous).comp
      (cofInj (g:=fun j : ℕ => (i,j)) (by simp [Function.Injective]))
  let u := OnePoint.continuousMapMkDiscrete
    (fun j : ℕ => (z (true,j)+z (false,j))/2) (z ∞)
    (by simpa only [show (z ∞ + z ∞)/2 = z ∞ by ring] using
      ((hz true).add (hz false)).div_const 2)
  let d (j : ℕ) := (z (true,j)-z (false,j))/(2*h)
  have hd : Tendsto d cofinite (𝓝 0) := by
    simpa [d] using ((hz true).sub (hz false)).div_const (2*h)
  obtain ⟨x,hx,he⟩ := D.onto y d hd
  refine ⟨(x,u),hx,?_⟩
  ext p
  induction p using OnePoint.rec with
  | infty => rfl
  | coe p =>
    rcases p with ⟨i,j⟩
    change (z (true,j)+z (false,j))/2+signB i*h*D.step x j = z (i,j)
    rw [he];cases i <;> simp [signB,d] <;> field_simp <;> ring

def send (t : ℝ) : E × Seq →ₗ[ℝ] F × Paired where
  toFun x := (t • D.head x.1,D.mix (dn t) x)
  map_add' := by intro x y;simp [smul_add]
  map_smul' := by intro a x;simp [smul_comm t a]

include D in
theorem paired {t : ℝ} (ht : 1 < t) (hc : 1/t+n/dn t = 1) :
    Upper (E × Seq) (F × Paired) t := by
  have hp : 0 < dn t := by unfold dn;linarith
  have h0 := zero_lt_one.trans ht
  refine upperOfLinear (D.send t) ?_ ?_ ?_
  · intro x
    change max ‖t • D.head x.1‖ ‖D.mix (dn t) x‖ ≤ _
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos h0]
    exact max_le (mul_le_mul_of_nonneg_left ((D.top _).trans (le_max_left ..)) h0.le)
      (D.mix_hi ht x)
  · intro x
    let M := ‖D.send t x‖
    have h1 : ‖t • D.head x.1‖ ≤ M := le_max_left ..
    have h2 : ‖D.mix (dn t) x‖ ≤ M := le_max_right ..
    obtain ⟨hz,he⟩ := D.mix_lo hp x
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos h0,mul_comm] at h1
    refine max_le ?_ (hz.trans h2)
    apply (D.recover x.1 (M/dn t) (div_nonneg (norm_nonneg _) hp.le)
      (fun j => (he j).trans (div_le_div_of_nonneg_right h2 hp.le))).trans
    apply (add_le_add_right ((le_div_iff₀ h0).mpr h1) _).trans
    change M/t+n*(M/dn t) ≤ M
    rw [show M/t+n*(M/dn t)= M*(1/t+n/dn t) by ring,hc,mul_one]
  · rintro ⟨y,z⟩
    obtain ⟨x,hx,he⟩ := D.mix_onto hp (t⁻¹ • y) z
    exact ⟨x,Prod.ext (by change t • D.head x.1 = y;rw [hx,smul_inv_smul₀ h0.ne']) he⟩
end Coordinates
def unmix : Seq ≃ₗᵢ[ℝ] Coordinates.Paired :=
  pull (discreteCongr (index (Bool × ℕ))).onePointCongr

lemma rpos (hn : 1 ≤ n) : 1 < Rval n := by
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  unfold Rval
  linarith [Real.sqrt_nonneg ((n:ℝ)*(n+2))]

lemma rbudget (hn : 1 ≤ n) : 1/Rval n+n/dn (Rval n) = 1 := by
  have h := rpos hn
  have h1 : 0 < Rval n := zero_lt_one.trans h
  have h2 : 0 < Rval n-1 := sub_pos.mpr h
  have eq : Rval n ^ 2 - 2*((n:ℝ)+1)*Rval n + 1 = 0 := by
    unfold Rval
    linear_combination Real.sq_sqrt (by positivity : 0 ≤ (n:ℝ)*(n+2))
  unfold dn
  field_simp
  nlinarith

variable {k m : ℕ}

theorem plusOne (hn : 1 ≤ n) (hk : 1 ≤ k) :
    Upper (Cc (Many (n+1) k)) (Cc (Many 1 (k+1))) (Rval n) := by
  haveI : Nonempty (Fin k) := ⟨⟨0,hk⟩⟩
  obtain ⟨⟨C⟩,_⟩ := ordinalModel hn
  let e := (Segments.finite (W^(n+1)) k).symm.trans
    ((Homeomorph.refl (Fin k)).prodCongr (ordStep n).symm)
  let i := (pull e.symm).trans (read _ _)
  let j := (splitMany 1 k 1).trans (pairIso (readTarget k) (single.trans unmix))
  exact ((C.rest.copies (Fin k)).paired (rpos hn) (rbudget hn)).move
    ((takeOne hn hk).trans (pairIso i (LinearIsometryEquiv.refl ℝ _))) j

theorem upperExtra {a : ℕ} {t : ℝ} (hn : 1 ≤ n) (hk : 1 ≤ k) (ham : a ≤ m) (ht : 1 ≤ t)
    (hu : Upper (Cc (Many (n+1) k)) (Cc (Many 1 a)) t) :
    Upper (Cc (Many (n+1) k)) (Cc (Many 1 m)) t := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le ham
  exact (hu.side ht).move (absorb hn hk l) (splitMany 1 a l)

def pack (k : ℕ) : Seq ≃ₗᵢ[ℝ] ((Fin k → ℝ) × Coordinates.Paired) := by
  let e : Fin k ≃ₜ I (k:O) := by
    have hu : ∀ x : I 1, x = ⟨1,le_rfl,le_rfl⟩ := fun x => Subtype.ext (le_antisymm x.2.2 x.2.1)
    let p : Fin k ≃ (Fin k × I 1) :=
      ⟨fun i => (i,⟨1,le_rfl,le_rfl⟩),Prod.fst,fun _ => rfl,fun x => Prod.ext rfl (hu _).symm⟩
    have g := Segments.finite 1 k
    rw [one_mul] at g
    exact (Continuous.homeoOfEquivCompactToT2 (f:=p) continuous_of_discreteTopology).trans g
  let f : Cc (Fin k) ≃ₗᵢ[ℝ] (Fin k → ℝ) := {
    toFun := fun x => x
    invFun := fun x => ⟨x,continuous_of_discreteTopology⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
    norm_map' := by
      intro x
      exact le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => x.norm_coe_le_norm i)
        (sup_le (norm_nonneg _) fun i => (Real.norm_eq_abs _).symm.trans_le
          (norm_le_pi_norm (fun j => x j) i)) }
  let g := (pull (splitOrd (k:O) W)).trans (splitC _ _)
  rw [show (k:O)+W=W from Ordinal.natCast_add_omega0 _] at g
  exact (Audit.seqInterval.symm.trans g).trans
    (pairIso ((pull e).trans f) (Audit.seqInterval.trans unmix))

theorem allUpper (hn : 1 ≤ n) (hk : 1 ≤ k) (hm : 1 ≤ m) :
    Upper (Cc (Many (n+1) k)) (Cc (Many 1 m)) (Rval (n+1)) := by
  haveI : Nonempty (Fin k) := ⟨⟨0,hk⟩⟩
  obtain ⟨⟨C⟩,_⟩ := ordinalModel (Nat.succ_pos n)
  have hp := rpos (Nat.succ_pos n)
  apply upperExtra hn hk hm hp.le
  exact ((C.full.copies (Fin k)).paired hp (rbudget (Nat.succ_pos n))).move
    ((takeOne hn hk).trans (pairIso (readMany _ _) (LinearIsometryEquiv.refl ℝ _)))
    (single.trans (pack k))
end Forest
end
#print axioms Forest.allUpper
