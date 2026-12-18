import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Compactification.OnePoint
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Data.Real.Sqrt
import Mathlib.SetTheory.Ordinal.Topology
import Mathlib.Analysis.Normed.Operator.LinearIsometry
/-!
# Three convergent sequences. Proof by averaging continuous tails.

Lean and Mathlib v4.19.0.
Part of the BMCK project. Build with lake build BMCK.
The sole imports are Mathlib modules. Check the axioms below.
Key statements: sum_of_tails, average_of_tails, averaged_witness,
finite_signs, step_seven, step_eight, optimum_attained and exact_three.
The final statement uses the real continuous linear equivalences from the
space C([1, ω * 3], ℝ) onto the space of convergent sequences.
The names step_seven and step_eight refer to the two branches of the
lower estimate (Steps 4 and 5 in the accompanying note).
All finite decimals in the code stand for exact rational numbers.
-/

open Filter Topology
noncomputable section
namespace MixedTails

/-- Uniform control follows from an estimate uniform on all sufficiently large
rows together with convergence on each of the finitely many remaining rows. -/
theorem patch_rows {f : ℕ → ℕ → ℝ} {a E : ℕ → ℝ} {c L : ℝ} {N : ℕ}
    (hrow : ∀ i, Tendsto (fun n => f n i) atTop (𝓝 (a i)))
    (ha : ∀ i, |a i| < c)
    (hE : Tendsto E atTop (𝓝 L)) (hL : L < 2 * c)
    (hb : ∀ n ≥ N, ∀ i, 2 * |f n i| ≤ E i) :
    ∀ᶠ n in atTop, ∀ i, |f n i| < c := by
  obtain ⟨I, hI⟩ := eventually_atTop.1 (hE.eventually_lt_const hL)
  have hsmall : ∀ᶠ n in atTop, ∀ i ∈ Finset.range I, |f n i| < c := by
    apply (eventually_all_finset _).2
    intro i _
    exact (hrow i).abs.eventually_lt_const (ha i)
  filter_upwards [hsmall, eventually_ge_atTop N] with n hn hN i
  rcases lt_or_ge i I with hi|hi
  · exact hn i (Finset.mem_range.mpr hi)
  · linarith only [hb n hN i, hI i hi]

/-- A bound for the image of a spike without passing to a subsequence
of constant sign. The hypothesis on 2b-p comes from reflection. -/
theorem spike_bound (f b p h r s : ℝ) (hs : 1 ≤ s)
    (hreflect : |2*b-p| + h ≤ r) :
    2 * |f+(s-1)*b| ≤ |2*f+(s-1)*p| + (s-1)*(r-h) := by
  have heq : 2 * |f+(s-1)*b| = |(2*f+(s-1)*p)+(s-1)*(2*b-p)| := by
    rw [show (2*f+(s-1)*p)+(s-1)*(2*b-p) = 2*(f+(s-1)*b) by ring,
      abs_mul, abs_of_nonneg (show (0:ℝ) ≤ 2 by norm_num)]
  rw [heq]
  refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
  rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hs)]
  exact mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.mpr hs)

end MixedTails

end

/-! A coordinate model of an expansive linear map into convergent real sequences.
The finite block type J can in particular be Fin 3. No measures or duality. -/
open Filter Topology
noncomputable section
namespace MixedTails

structure Model (J X : Type*) [DecidableEq J] [AddCommGroup X] [Module ℝ X] where
  ev : J → ℕ → X →ₗ[ℝ] ℝ
  tail : J → ℕ → X
  row : ℕ → X →ₗ[ℝ] ℝ
  infRow : X →ₗ[ℝ] ℝ
  rho : ℝ
  eval_tail : ∀ j k N n, ev k n (tail j N) = if j = k ∧ N ≤ n then 1 else 0
  converges : ∀ f, Tendsto (fun i => row i f) atTop (𝓝 (infRow f))
  upper : ∀ f, (∀ k n, |ev k n f| ≤ 1) → ∀ i, |row i f| ≤ rho
  lower : ∀ f k n (c : ℝ), c < |ev k n f| → ∃ i, c < |row i f|

namespace Model
variable {J X : Type*} [DecidableEq J] [AddCommGroup X] [Module ℝ X] (D : Model J X)

def spike (j : J) (n : ℕ) := D.tail j n - D.tail j (n+1)
def signR (x : ℝ) : ℝ := if 0 ≤ x then 1 else -1
theorem abs_signR (x : ℝ) : |signR x| = 1 := by
  unfold signR
  split <;> norm_num

theorem signR_mul (x : ℝ) : signR x * x = |x| := by
  unfold signR
  split
  · rename_i h; rw [one_mul, abs_of_nonneg h]
  · rename_i h; rw [neg_one_mul, abs_of_neg (not_le.mp h)]


theorem eval_spike (j k : J) (n l : ℕ) :
    D.ev k l (D.spike j n) = if j = k ∧ n = l then 1 else 0 := by
  simp only [spike, map_sub, D.eval_tail]
  by_cases hj : j = k
  · simp only [hj, true_and]
    split_ifs <;> first | norm_num; done | omega
  · simp [hj]

def segment (L : X →ₗ[ℝ] ℝ) (j : J) (N : ℕ) :=
  ∑ n ∈ Finset.range N, signR (L (D.spike j n)) • D.spike j n

theorem eval_segment (L : X →ₗ[ℝ] ℝ) (j k : J) (N l : ℕ) :
    D.ev k l (D.segment L j N) =
      if j = k then (if l < N then signR (L (D.spike j l)) else 0) else 0 := by
  by_cases hj : j = k
  · subst k
    simp [segment, D.eval_spike, Finset.sum_ite_eq']
  · simp [segment, D.eval_spike, hj]

theorem segment_apply (L : X →ₗ[ℝ] ℝ) (j : J) (N : ℕ) :
    L (D.segment L j N) = ∑ n ∈ Finset.range N, |L (D.spike j n)| := by
  simp [segment, signR_mul]

def isBoundedRow (L : X →ₗ[ℝ] ℝ) :=
  ∀ f, (∀ k n, |D.ev k n f| ≤ 1) → |L f| ≤ D.rho

theorem row_bd (i : ℕ) : D.isBoundedRow (D.row i) :=
  fun f hf => D.upper f hf i

theorem inf_bd : D.isBoundedRow D.infRow := by
  intro f hf
  exact le_of_tendsto (D.converges f).abs (Eventually.of_forall (D.upper f hf))

theorem summable_spike {L : X →ₗ[ℝ] ℝ} (hL : D.isBoundedRow L) (j : J) :
    Summable fun n => |L (D.spike j n)| := by
  refine summable_of_sum_range_le (c := D.rho) (fun n => abs_nonneg _) ?_
  intro N
  rw [← D.segment_apply L j N]
  refine (le_abs_self _).trans (hL _ ?_)
  intro k l
  rw [D.eval_segment]
  split_ifs <;> simp [abs_signR]

def alpha (L : X →ₗ[ℝ] ℝ) (j : J) : ℝ :=
  L (D.tail j 0) - ∑' n, L (D.spike j n)

theorem tail_limit {L : X →ₗ[ℝ] ℝ} (hL : D.isBoundedRow L) (j : J) :
    Tendsto (fun N => L (D.tail j N)) atTop (𝓝 (D.alpha L j)) := by
  have hc := (D.summable_spike hL j).of_abs.hasSum.tendsto_sum_nat
  refine (tendsto_const_nhds (x := L (D.tail j 0)) |>.sub hc).congr' ?_
  filter_upwards with n
  simp only [spike, map_sub, Finset.sum_range_sub' (fun N => L (D.tail j N))]
  ring

variable [Fintype J]

def blend (v : J → ℝ) (N : ℕ) := ∑ j, v j • D.tail j N
def coeff (L : X →ₗ[ℝ] ℝ) (v : J → ℝ) := ∑ j, v j * D.alpha L j

def pref (L : X →ₗ[ℝ] ℝ) (N : ℕ) := ∑ j, D.segment L j N
def mass (L : X →ₗ[ℝ] ℝ) := ∑ j, ∑' n, |L (D.spike j n)|

theorem eval_blend (v : J → ℝ) (k : J) (N l : ℕ) :
    D.ev k l (D.blend v N) = if N ≤ l then v k else 0 := by
  by_cases hn : N ≤ l <;> simp [blend, D.eval_tail, hn, Finset.sum_ite_eq']

theorem eval_pref (L : X →ₗ[ℝ] ℝ) (k : J) (N l : ℕ) :
    D.ev k l (D.pref L N) = if l < N then signR (L (D.spike k l)) else 0 := by
  simp only [pref, map_sum, D.eval_segment, Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem blend_limit {L : X →ₗ[ℝ] ℝ} (hL : D.isBoundedRow L) (v : J → ℝ) :
    Tendsto (fun N => L (D.blend v N)) atTop (𝓝 (D.coeff L v)) := by
  simp only [blend, coeff, map_sum, map_smul, smul_eq_mul]
  exact tendsto_finset_sum _ (fun j _ => (D.tail_limit hL j).const_mul (v j))

theorem pref_limit {L : X →ₗ[ℝ] ℝ} (hL : D.isBoundedRow L) :
    Tendsto (fun N => L (D.pref L N)) atTop (𝓝 (D.mass L)) := by
  simp only [pref, mass, map_sum, D.segment_apply]
  exact tendsto_finset_sum _ (fun j _ => (D.summable_spike hL j).hasSum.tendsto_sum_nat)


def pick (m : J) (j : J) : ℝ := if j = m then 1 else 0
def fill (v : J → ℝ) (N : ℕ) :=
  D.pref D.infRow N + D.blend (fun j => 1-|v j|) N

theorem eval_fill (v : J → ℝ) (k : J) (N l : ℕ) :
    D.ev k l (D.fill v N) =
      if N ≤ l then 1-|v k| else signR (D.infRow (D.spike k l)) := by
  by_cases hn : N ≤ l
  · simp [fill,D.eval_pref,D.eval_blend,hn,not_lt.mpr hn]
  · simp [fill,D.eval_pref,D.eval_blend,hn,lt_of_not_ge hn]

def theta (j : J) := D.alpha D.infRow j
def Q := D.mass D.infRow + ∑ j, D.theta j
def weightedAbs (v : J → ℝ) := ∑ j, |v j| * D.theta j

theorem fill_limit (v : J → ℝ) :
    Tendsto (fun N => D.infRow (D.fill v N)) atTop (𝓝 (D.Q-D.weightedAbs v)) := by
  have ht := (D.pref_limit D.inf_bd).add
    (D.blend_limit D.inf_bd (fun j => 1-|v j|))
  simp only [coeff, sub_mul, one_mul, Finset.sum_sub_distrib] at ht
  simp only [fill, map_add, Q, weightedAbs, theta, add_sub_assoc]
  exact ht

theorem weighted_pick (m : J) : D.weightedAbs (pick m) = D.theta m := by
  simp [weightedAbs, pick, ite_mul, apply_ite abs]

omit [Fintype J] in
theorem two_sided (x y : X)
    (hu : ∀ k l, |D.ev k l x| + |D.ev k l y| ≤ 1) (i : ℕ) :
    |D.row i x| + D.row i y ≤ D.rho := by
  rw [← signR_mul (D.row i x)]
  let d := signR (D.row i x)
  have he : D.row i (d • x+y) = d * D.row i x+D.row i y := by
    rw [map_add, map_smul, smul_eq_mul]
  change d * D.row i x + D.row i y ≤ D.rho
  rw [← he]
  refine (le_abs_self _).trans (D.upper _ ?_ i)
  intro k l
  rw [map_add, map_smul, smul_eq_mul]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_signR, one_mul]
  exact hu k l

theorem reflection_bound (m : J) (N n : ℕ) (hn : N ≤ n) (i : ℕ) :
    |2*D.row i (D.spike m n)-D.row i (D.tail m N)| +
      D.row i (D.fill (pick m) N) ≤ D.rho := by
  have hu : ∀ k l, |D.ev k l ((2:ℝ) • D.spike m n-D.tail m N)| +
                       |D.ev k l (D.fill (pick m) N)| ≤ 1 := by
    intro k l
    simp only [map_sub,map_smul,smul_eq_mul,D.eval_spike,D.eval_tail,D.eval_fill]
    by_cases hmk : m = k
    · subst k
      simp only [pick, if_true, true_and, abs_one, sub_self]
      by_cases hN : N ≤ l
      · rw [if_pos hN,if_pos hN]
        split_ifs <;> norm_num
      · simp [hN,show n ≠ l by omega,abs_signR]
    · by_cases hN : N ≤ l <;> simp [hmk,Ne.symm hmk,pick,hN,abs_signR]
  simpa only [map_sub,map_smul,smul_eq_mul] using D.two_sided _ _ hu i

def other (m : J) (v : J → ℝ) :=
  ∑ j, if j = m then (0 : ℝ) else (-v j)*D.theta j

theorem coeff_eq (m : J) (v : J → ℝ) (hm : v m = 1) :
    D.coeff D.infRow v = D.theta m-D.other m v := by
  rw [eq_sub_iff_add_eq]
  unfold coeff other
  rw [← Finset.sum_add_distrib]
  calc
    _ = ∑ j, if j = m then D.theta j else 0 := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : j = m
      · simp [hj,hm,theta]
      · simp [hj,theta]
    _ = _ := by simp

/-! ## Finite averages of tails

At each finite row only one summand may be large. The control at the
limit row is kept separately. We never interchange the two limits. -/
theorem sum_of_tails (m : J) (v : J → ℝ) (hm : v m = 1) (hv : ∀ j, |v j| ≤ 1)
    {c δ : ℝ} (hd : 0 < δ)
    (rows : ∀ i, |D.coeff (D.row i) v| < c)
    (lim : |D.coeff D.infRow v| < c) (n : ℕ) :
    ∃ x : X, (∀ᶠ l in atTop, D.ev m l x = (n:ℝ)) ∧
      |D.infRow x - (n:ℝ)*D.coeff D.infRow v| ≤ (n:ℝ)*δ ∧
      (∀ i, |D.row i x| ≤ (n:ℝ)*c + D.rho) ∧
      (∀ᶠ i in atTop, |D.row i x| ≤ (n:ℝ)*c) := by
  induction n with
  | zero =>
    have h : 0 ≤ D.rho := by simpa using D.upper 0 (by simp) 0
    exact ⟨0, by simp [h]⟩
  | succ n ih =>
    obtain ⟨x, hx, hq, hr, ht⟩ := ih
    obtain ⟨I,hI⟩ := eventually_atTop.1 ht
    have front : ∀ᶠ N in atTop, ∀ i ∈ Finset.range I,
        |D.row i (D.blend v N)| < c := by
      apply (eventually_all_finset _).2
      intro i _
      exact (D.blend_limit (D.row_bd i) v).abs.eventually_lt_const (rows i)
    have hlim := D.blend_limit D.inf_bd v
    obtain ⟨N,hn,hN,hc⟩ := (front.and ((Metric.tendsto_nhds.mp hlim δ hd).and
      (hlim.abs.eventually_lt_const lim))).exists
    rw [Real.dist_eq] at hN
    refine ⟨x + D.blend v N, ?_, ?_, ?_, ?_⟩
    · filter_upwards [hx, eventually_ge_atTop N] with l hl hNl
      simp [hl,D.eval_blend,hNl,hm]
    · rw [map_add,Nat.cast_succ]
      have h := abs_add_le (D.infRow x - (n:ℝ)*D.coeff D.infRow v)
        (D.infRow (D.blend v N) - D.coeff D.infRow v)
      rw [show D.infRow x + D.infRow (D.blend v N) - ((n:ℝ)+1)*D.coeff D.infRow v =
        D.infRow x - (n:ℝ)*D.coeff D.infRow v +
        (D.infRow (D.blend v N) - D.coeff D.infRow v) by ring]
      linarith only [h,hN,hq]
    · intro i
      rw [map_add,Nat.cast_succ]
      apply (abs_add_le _ _).trans
      rcases lt_or_ge i I with hi|hi
      · linarith only [hr i,hn i (Finset.mem_range.mpr hi)]
      · have hb := D.upper (D.blend v N) (by
          intro k l
          rw [D.eval_blend]; split
          · exact hv k
          · norm_num) i
        linarith only [hb,hI i hi,lim,abs_nonneg (D.coeff D.infRow v)]
    · filter_upwards [ht, (D.converges (D.blend v N)).abs.eventually_lt_const hc]
        with i hxi hyi
      rw [map_add,Nat.cast_succ]
      exact (abs_add_le _ _).trans (by linarith only [hxi,hyi])

theorem average_of_tails (m : J) (v : J → ℝ) (hm : v m = 1) (hv : ∀ j, |v j| ≤ 1)
    {B s δ : ℝ} (hB : B < s) (hd : 0 < δ)
    (rows : ∀ i, |D.coeff (D.row i) v| ≤ B)
    (lim : |D.coeff D.infRow v| ≤ B) :
    ∃ f : X, (∀ᶠ l in atTop, D.ev m l f = 1) ∧
      |D.infRow f - D.coeff D.infRow v| < δ ∧ (∀ i, |D.row i f| < s) := by
  obtain ⟨c,hc,hcs⟩ := exists_between hB
  obtain ⟨n,hn⟩ := exists_nat_gt (max 0 (D.rho / (s-c)))
  obtain ⟨hn0,hbig⟩ := max_lt_iff.mp hn
  have hrho := (div_lt_iff₀ (sub_pos.mpr hcs)).mp hbig
  obtain ⟨x,hx,hq,hr,_⟩ := D.sum_of_tails m v hm hv (δ:=δ/2) (by positivity)
    (fun i => (rows i).trans_lt hc) (lim.trans_lt hc) n
  refine ⟨(n:ℝ)⁻¹ • x, ?_, ?_, ?_⟩
  · filter_upwards [hx] with l hl
    rw [map_smul, smul_eq_mul, hl, inv_mul_cancel₀ hn0.ne']
  · rw [map_smul,smul_eq_mul,show (n:ℝ)⁻¹*D.infRow x - D.coeff D.infRow v =
        (n:ℝ)⁻¹*(D.infRow x - (n:ℝ)*D.coeff D.infRow v) by
          rw [mul_sub,← mul_assoc,inv_mul_cancel₀ hn0.ne',one_mul],
        abs_mul,abs_of_pos (inv_pos.mpr hn0),inv_mul_lt_iff₀ hn0]
    linarith only [hq,mul_pos hn0 hd]
  · intro i
    rw [map_smul,smul_eq_mul,abs_mul,abs_of_pos (inv_pos.mpr hn0),inv_mul_lt_iff₀ hn0]
    linarith only [hr i,hrho]

/-- Reflection at a single isolated point after the average has been chosen. -/
theorem limit_test (m : J) (f : X) (hm : ∀ᶠ l in atTop, D.ev m l f = 1)
    {s : ℝ} (hs : 1 < s) (hrow : ∀ i, |D.row i f| < s)
    (hinf : |D.infRow f| < s) :
    2*s ≤ |2*D.infRow f+(s-1)*D.theta m|+(s-1)*(D.rho-(D.Q-D.theta m)) := by
  by_contra! h
  have hfill := D.fill_limit (pick m)
  rw [D.weighted_pick] at hfill
  have hp : Tendsto (fun N => D.infRow (D.tail m N)) atTop (𝓝 (D.theta m)) :=
    D.tail_limit D.inf_bd m
  have hlim := (((tendsto_const_nhds (x:=2*D.infRow f)).add (hp.const_mul (s-1))).abs).add
      ((tendsto_const_nhds (x:=D.rho) |>.sub hfill).const_mul (s-1))
  obtain ⟨N,hN⟩ := (hlim.eventually_lt_const h).exists
  let L := |2*D.infRow f+(s-1)*D.infRow (D.tail m N)|+
    (s-1)*(D.rho-D.infRow (D.fill (pick m) N))
  change L < 2*s at hN
  obtain ⟨d,hd,hds⟩ := exists_between (show max |D.infRow f| (L/2) < s from
      max_lt hinf (by rw [div_lt_iff₀ (by norm_num : (0:ℝ) < 2),mul_comm];exact hN))
  obtain ⟨hd1,hd2⟩ := max_lt_iff.mp hd
  obtain ⟨I,hI⟩ := eventually_atTop.1 ((D.converges f).abs.eventually_lt_const hd1)
  have hc : ∀ᶠ c in 𝓝[<] s, ∀ i ∈ Finset.range I, |D.row i f| < c := by
    apply (eventually_all_finset _).2
    intro i _
    exact mem_nhdsWithin_of_mem_nhds (lt_mem_nhds (hrow i))
  have hcd : ∀ᶠ c in 𝓝[<] s, d < c := mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hds)
  have hcs : ∀ᶠ c in 𝓝[<] s, c < s := self_mem_nhdsWithin
  obtain ⟨c,hf,hdc,hcs'⟩ := (hc.and (hcd.and hcs)).exists
  have hall : ∀ i, |D.row i f| < c := by
    intro i
    rcases lt_or_ge i I with hi|hi
    · exact hf i (Finset.mem_range.mpr hi)
    · exact (hI i hi).trans hdc
  have hsmall : ∀ᶠ n in atTop, ∀ i, |D.row i f+(s-1)*D.row i (D.spike m n)| < c := by
    have hi : ∀ i, Tendsto (fun n => D.row i f+(s-1)*D.row i (D.spike m n))
        atTop (𝓝 (D.row i f)) := by
      intro i
      simpa only [mul_zero,add_zero] using (tendsto_const_nhds (x := D.row i f)).add
        (((D.summable_spike (D.row_bd i) m).of_abs.tendsto_atTop_zero).const_mul (s-1))
    have hj : Tendsto (fun i => |2*D.row i f+(s-1)*D.row i (D.tail m N)|+
        (s-1)*(D.rho-D.row i (D.fill (pick m) N))) atTop (𝓝 L) :=
      (((D.converges f).const_mul 2).add ((D.converges (D.tail m N)).const_mul (s-1))).abs.add
        ((tendsto_const_nhds.sub (D.converges (D.fill (pick m) N))).const_mul (s-1))
    exact patch_rows (N := N) hi hall hj (by rw [mul_comm];exact (div_lt_iff₀ (by norm_num : (0:ℝ) < 2)).mp (hd2.trans hdc))
      (fun n hn i => spike_bound _ _ _ _ _ _ hs.le (D.reflection_bound m N n hn i))
  obtain ⟨n, hn, hfn, hle⟩ := (hsmall.and (hm.and (eventually_ge_atTop N))).exists
  let u := f+(s-1) • D.spike m n
  have hu : D.ev m n u = s := by simp [u,hfn,D.eval_spike]
  obtain ⟨i,hi⟩ := D.lower u m n c (by rw [hu,abs_of_pos (by linarith : 0 < s)];exact hcs')
  simp only [u,map_add,map_smul,smul_eq_mul] at hi
  exact (not_lt_of_ge (hn i).le) hi

/-- This replaces the earlier two-gap test. No hypothesis B ≥ Sₘ occurs. -/
theorem averaged_witness (m : J) (v : J → ℝ) (hm : v m = 1) (hv : ∀ j, |v j| ≤ 1)
    (B : ℝ) (hB : 1 < B) (hlim : |D.coeff D.infRow v| ≤ B)
    (hgap : |2*D.coeff D.infRow v+(B-1)*D.theta m| +
          (B-1)*(D.rho-(D.Q-D.theta m)) < 2*B) :
    ∃ i : ℕ, B < |D.coeff (D.row i) v| := by
  by_contra! hno
  have hcont : Continuous (fun s : ℝ =>
      |2*D.coeff D.infRow v+(s-1)*D.theta m|+
      (s-1)*(D.rho-(D.Q-D.theta m))-2*s) := by fun_prop
  have hnear : ∀ᶠ s in 𝓝[>] B,
      |2*D.coeff D.infRow v+(s-1)*D.theta m|+
      (s-1)*(D.rho-(D.Q-D.theta m))-2*s < 0 :=
    (hcont.continuousAt.continuousWithinAt (x := B)
      (s := Set.Ioi B)).eventually (gt_mem_nhds (sub_neg.mpr hgap))
  have hright : ∀ᶠ s in 𝓝[>] B, B < s := self_mem_nhdsWithin
  obtain ⟨s,hgap',hs⟩ := (hnear.and hright).exists
  have hc : Continuous (fun u : ℝ =>
      |2*u+(s-1)*D.theta m|+(s-1)*(D.rho-(D.Q-D.theta m))) := by fun_prop
  have ok : ∀ᶠ u in 𝓝 (D.coeff D.infRow v),
      |2*u+(s-1)*D.theta m|+(s-1)*(D.rho-(D.Q-D.theta m)) < 2*s ∧ |u| < s :=
    (hc.continuousAt.eventually (gt_mem_nhds (sub_neg.mp hgap'))).and
      (continuous_abs.continuousAt.eventually (gt_mem_nhds (hlim.trans_lt hs)))
  obtain ⟨δ,hd,hδ⟩ := Metric.eventually_nhds_iff.mp ok
  obtain ⟨f,hf,hclose,hr⟩ := D.average_of_tails m v hm hv hs hd hno hlim
  have hh := hδ (by rw [Real.dist_eq];exact hclose : dist (D.infRow f) (D.coeff D.infRow v) < δ)
  exact (not_lt_of_ge (D.limit_test m f hf (hB.trans hs) hr hh.2)) hh.1

/-- The averaged one- or two-interval test. -/
theorem lemma_one (m : J) (v : J → ℝ)
    (hm : v m = 1) (hv : ∀ j, |v j| ≤ 1)
    (hp : 0 ≤ D.theta m) (hp1 : D.theta m < 1)
    (hu0 : 0 ≤ D.other m v) (hu : D.other m v ≤ D.theta m)
    (t : ℝ) (ht : D.rho < t) (hD : 0 < t-D.Q-2+2*D.theta m) :
    ∃ i : ℕ, (t-D.Q+2*D.other m v)/(t-D.Q-2+2*D.theta m) <
       |∑ j, v j * D.alpha (D.row i) j| := by
  let B := (t-D.Q+2*D.other m v)/(t-D.Q-2+2*D.theta m)
  have he : B * (t-D.Q-2+2*D.theta m) = t-D.Q+2*D.other m v :=
    div_mul_cancel₀ _ (ne_of_gt hD)
  have hB : 1 < B := by
    unfold B; rw [lt_div_iff₀ hD];linarith only [hp1,hu0]
  apply D.averaged_witness m v hm hv B hB
  · rw [D.coeff_eq m v hm, abs_of_nonneg (sub_nonneg.mpr hu)]
    linarith only [hu0,hp1,hB]
  · rw [D.coeff_eq m v hm, abs_of_nonneg (add_nonneg
      (mul_nonneg (by norm_num) (sub_nonneg.mpr hu)) (mul_nonneg (sub_nonneg.mpr hB.le) hp))]
    have hpos := mul_pos (sub_pos.mpr hB) (sub_pos.mpr ht)
    linarith only [he,hpos]

end Model
end MixedTails

end

/-! The concrete normed spaces c and the sup-direct sum of three copies of c.
Use 0-based indexing for the isolated points. -/
open Filter Topology
open scoped OnePoint
noncomputable section
namespace MixedTails

abbrev Seq := C(OnePoint ℕ, ℝ)
abbrev Three := Fin 3 → Seq

lemma at_infty (f : Seq) : Tendsto (fun n : ℕ => f n) atTop (𝓝 (f ∞)) := by
  have h := ((OnePoint.continuous_iff f).mp f.continuous).1
  rwa [coclosedCompact_eq_cocompact, cocompact_eq_cofinite, Nat.cofinite_eq_atTop] at h

lemma seq_norm_bound (f : Seq) (c : ℝ) (hf : ∀ n : ℕ, |f n| ≤ c) :
    ‖f‖ ≤ c := by
  rw [ContinuousMap.norm_le_of_nonempty, OnePoint.forall]
  simp only [Real.norm_eq_abs]
  exact ⟨le_of_tendsto (at_infty f).abs (Eventually.of_forall hf), hf⟩

/-- Every tail is constructed as an actual continuous function, including at ∞. -/
def cut (N : ℕ) : Seq :=
  OnePoint.continuousMapMk
    ⟨fun n : ℕ => if N ≤ n then (1:ℝ) else 0, continuous_of_discreteTopology⟩ 1 (by
      rw [coclosedCompact_eq_cocompact,cocompact_eq_cofinite,Nat.cofinite_eq_atTop]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop N] with n hn
      exact (if_pos hn).symm)

lemma cut_val (N n : ℕ) : cut N n = if N ≤ n then 1 else 0 := rfl
lemma cut_inf (N : ℕ) : cut N ∞ = 1 := rfl

def tail3 (j : Fin 3) (N : ℕ) : Three :=
  fun k => if j = k then cut N else 0

def evalSeq (x : OnePoint ℕ) : Seq →ₗ[ℝ] ℝ := (ContinuousMap.evalCLM ℝ x).toLinearMap

def model3 (T : Three →L[ℝ] Seq) (hT : ∀ f, ‖f‖ ≤ ‖T f‖) : Model (Fin 3) Three where
  ev j n := (evalSeq n).comp (LinearMap.proj j)
  tail := tail3
  row i := (evalSeq i).comp T.toLinearMap
  infRow := (evalSeq ∞).comp T.toLinearMap
  rho := ‖T‖
  eval_tail := by
    intro j k N n
    change tail3 j N k n = _
    by_cases hj : j = k <;> simp [tail3,hj,cut_val]
  converges f := at_infty (T f)
  upper := by
    intro f hf i
    change |T f (i : OnePoint ℕ)| ≤ ‖T‖
    have hu : ‖f‖ ≤ 1 := by
      apply (pi_norm_le_iff_of_nonneg zero_le_one).2
      exact fun j => seq_norm_bound (f j) 1 (hf j)
    rw [← Real.norm_eq_abs]
    exact ((T f).norm_coe_le_norm _).trans ((T.le_opNorm f).trans
      (mul_le_of_le_one_right (norm_nonneg T) hu))
  lower := by
    intro f k n c hc
    change c < |f k (n : OnePoint ℕ)| at hc
    change ∃ i : ℕ, c < |T f i|
    by_contra! hno
    rw [← Real.norm_eq_abs] at hc
    exact (not_lt_of_ge (((f k).norm_coe_le_norm _).trans
      ((norm_le_pi_norm f k).trans ((hT f).trans (seq_norm_bound (T f) c hno))))) hc

end MixedTails

end

/-! Correctness of the sign rule for prescribed finite rows. -/
open Filter Topology
open scoped OnePoint
noncomputable section
namespace MixedTails
namespace Model
variable {J X : Type*} [DecidableEq J] [AddCommGroup X] [Module ℝ X] (D : Model J X)

theorem scale_bound {L : X →ₗ[ℝ] ℝ} (hL : D.isBoundedRow L) (x : X)
    {c : ℝ} (hc : 0 < c) (hu : ∀ j n, |D.ev j n x| ≤ c) :
    |L x| ≤ c * D.rho := by
  have he : |L (c⁻¹ • x)| ≤ D.rho := by
    refine hL _ ?_
    intro j n
    rw [map_smul, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hc),
      inv_mul_le_iff₀ hc, mul_one]
    exact hu j n
  rwa [map_smul, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hc),
       inv_mul_le_iff₀ hc] at he

variable [Fintype J]

/-- Joint bound for the isolated and limit coefficients of a single row. -/
theorem row_total {L : X →ₗ[ℝ] ℝ} (hL : D.isBoundedRow L) :
    D.mass L + ∑ j, |D.alpha L j| ≤ D.rho := by
  let v := fun j => signR (D.alpha L j)
  have he : D.coeff L v = ∑ j, |D.alpha L j| := by simp [v,coeff,signR_mul]
  rw [← he]
  apply le_of_tendsto ((D.pref_limit hL).add (D.blend_limit hL v))
  filter_upwards with n
  rw [← map_add]
  refine (le_abs_self _).trans (hL _ ?_)
  intro k l
  by_cases hn : n ≤ l
  · simp [D.eval_pref,D.eval_blend,hn,not_lt.mpr hn,v,abs_signR]
  · simp [D.eval_pref,D.eval_blend,hn,lt_of_not_ge hn,abs_signR]

def initial (x : X) (N : ℕ) :=
  ∑ j, ∑ n ∈ Finset.range N, D.ev j n x • D.spike j n

theorem eval_initial (x : X) (N : ℕ) (k : J) (l : ℕ) :
    D.ev k l (D.initial x N) = if l < N then D.ev k l x else 0 := by
  unfold initial
  rw [map_sum,Finset.sum_eq_single k]
  · simp [D.eval_spike,Finset.sum_ite_eq']
  · intro j _ hj
    simp [D.eval_spike,hj]
  · simp

theorem initial_bound (L : X →ₗ[ℝ] ℝ) (x : X)
    (hu : ∀ j n, |D.ev j n x| ≤ 1) (N : ℕ) :
    |L (D.initial x N)| ≤ L (D.pref L N) := by
  simp only [initial,pref,map_sum,map_smul,smul_eq_mul,D.segment_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro j _
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro n _
  rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (hu j n)

theorem residual_limit {L : X →ₗ[ℝ] ℝ} (hL : D.isBoundedRow L)
    (x : X) (p : J → ℝ)
    (hc : ∀ j, Tendsto (fun n => D.ev j n x) atTop (𝓝 (p j))) :
    Tendsto (fun N => L (x-(D.initial x N + D.blend p N))) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.2
  intro ε hε
  let δ := ε / (|D.rho|+1)
  have hd : 0 < δ := by unfold δ; positivity
  have hlim : δ * D.rho < ε := by
    have hlt : D.rho < |D.rho|+1 := by linarith [le_abs_self D.rho]
    exact (mul_lt_mul_of_pos_left hlt hd).trans_eq
      (div_mul_cancel₀ _ (by positivity : |D.rho|+1 ≠ 0))
  have he : ∀ᶠ n in atTop, ∀ j, |D.ev j n x-p j| < δ := by
    apply eventually_all.2
    intro j
    simpa only [Real.dist_eq] using (Metric.tendsto_nhds.1 (hc j) δ hd)
  obtain ⟨N,hN⟩ := eventually_atTop.1 he
  filter_upwards [eventually_ge_atTop N] with n hn
  rw [Real.dist_eq,sub_zero]
  refine lt_of_le_of_lt (D.scale_bound hL _ hd ?_) hlim
  intro k l
  simp only [map_sub,map_add,D.eval_initial,D.eval_blend]
  by_cases h : n ≤ l
  · rw [if_neg (not_lt.mpr h),if_pos h,zero_add]
    exact (hN l (hn.trans h) k).le
  · simp [h,lt_of_not_ge h,hd.le]

/-- The bound on a continuous vector that is needed in place of a measure
representation theorem. -/
theorem remainder {L : X →ₗ[ℝ] ℝ} (hL : D.isBoundedRow L)
    (x : X) (p : J → ℝ)
    (hc : ∀ j, Tendsto (fun n => D.ev j n x) atTop (𝓝 (p j)))
    (hu : ∀ j n, |D.ev j n x| ≤ 1) :
    |L x - D.coeff L p| ≤ D.mass L := by
  have hi : Tendsto (fun N => L (D.initial x N)) atTop (𝓝 (L x - D.coeff L p)) := by
    have hh := (tendsto_const_nhds (x := L x) |>.sub (D.blend_limit hL p)).sub
      (D.residual_limit hL x p hc)
    rw [sub_zero] at hh
    refine hh.congr' ?_
    filter_upwards with n
    rw [map_sub,map_add]; ring
  exact le_of_tendsto_of_tendsto hi.abs (D.pref_limit hL)
    (Eventually.of_forall (D.initial_bound L x hu))

/-- Subtracting a scalar combination of the endpoint coefficients. -/
theorem shifted_bound {L : X →ₗ[ℝ] ℝ} (hL : D.isBoundedRow L)
    (x : X) (p : J → ℝ)
    (hc : ∀ j, Tendsto (fun n => D.ev j n x) atTop (𝓝 (p j)))
    (hu : ∀ j n, |D.ev j n x| ≤ 1)
    (s : ℝ) (v : J → ℝ) (hv : ∀ j, |p j - s * v j| ≤ 1) :
    |L x - s * D.coeff L v| ≤ D.rho := by
  -- Shift the continuous tails and use the limiting values at the endpoints.
  have hlim : Tendsto (fun N => |L (x - s • D.blend v N)|) atTop
      (𝓝 |L x - s * D.coeff L v|) := by
    simp only [map_sub,map_smul,smul_eq_mul]
    exact ((tendsto_const_nhds (x := L x)).sub
      ((D.blend_limit hL v).const_mul s)).abs
  by_contra! h
  have he : ∀ᶠ δ in 𝓝[>] (0:ℝ), (1+δ)*D.rho < |L x - s * D.coeff L v| := by
    have hc : Continuous (fun δ : ℝ => (1+δ)*D.rho) := by fun_prop
    exact (hc.continuousAt.continuousWithinAt (x := 0) (s := Set.Ioi 0)).eventually
      (gt_mem_nhds (by simpa using h : (1+(0:ℝ))*D.rho < |L x - s * D.coeff L v|))
  have hd : ∀ᶠ δ in 𝓝[>] (0:ℝ), 0 < δ := self_mem_nhdsWithin
  obtain ⟨δ,hd0,hδ⟩ := (hd.and he).exists
  have hf : ∀ᶠ l in atTop, ∀ j, |D.ev j l x - s * v j| < 1+δ := by
    apply eventually_all.2
    intro j
    exact ((hc j).sub (tendsto_const_nhds (x:= s * v j))).abs.eventually_lt_const
      (by linarith only [hv j,hd0])
  obtain ⟨N,hN⟩ := eventually_atTop.1 hf
  obtain ⟨n,hn,hlarge⟩ := ((eventually_ge_atTop N).and (hlim.eventually_const_lt hδ)).exists
  apply (not_lt_of_ge (D.scale_bound hL (x-s • D.blend v n)
    (show 0 < 1+δ by positivity) ?_)) hlarge
  intro j l
  simp only [map_sub,map_smul,smul_eq_mul,D.eval_blend]
  by_cases hnl : n ≤ l
  · rw [if_pos hnl]; exact (hN l (hn.trans hnl) j).le
  · rw [if_neg hnl,mul_zero,sub_zero];linarith only [hu j l,hd0]

/-- Only this assumption, established below from surjectivity, is needed
for the inverse tests. The index r is a finite output coordinate. -/
def CanLift :=
  ∀ (I : Finset ℕ) (g : ℕ → ℝ), (∀ r, |g r| ≤ 1) →
  ∃ (x : X) (p : J → ℝ), (∀ j n, |D.ev j n x| ≤ 1) ∧
    (∀ j, Tendsto (fun n => D.ev j n x) atTop (𝓝 (p j))) ∧
    D.infRow x = 1 ∧ ∀ r ∈ I, D.row r x = g r

def Escapes (d : J → ℝ) (r : ℕ) (v : J → ℝ) (t : ℝ) : Prop :=
  ∀ B : ℝ, 0 < B → B < |D.coeff (D.row r) v| →
     ∃ j, 1 < |1-d j-((t-1)/B)*v j|

def admissible (d : J → ℝ) :=
  (∀ j, 0 ≤ d j ∧ d j ≤ 2) ∧ (∑ j, D.theta j * d j) ≤ D.Q-1

theorem finite_signs (hLift : D.CanLift) (t : ℝ) (ht : D.rho < t) (ht1 : 1 < t)
    (I : Finset ℕ) (v : ℕ → J → ℝ) :
    ∃ d : J → ℝ, D.admissible d ∧ ∀ r ∈ I, D.Escapes d r (v r) t := by
  let g := fun r => - signR (D.coeff (D.row r) (v r))
  obtain ⟨x,p,hu,hc,hω,hg⟩ := hLift I g (by intro r; simp [g,abs_signR])
  refine ⟨fun j => 1-p j, ⟨?_,?_⟩,?_⟩
  · intro j
    have h := abs_le.mp (le_of_tendsto (hc j).abs (Eventually.of_forall (hu j)))
    change 0 ≤ 1 - p j ∧ 1 - p j ≤ 2
    constructor <;> linarith only [h.1,h.2]
  · have h := (le_abs_self _).trans (D.remainder D.inf_bd x p hc hu)
    rw [hω] at h
    simp only [coeff] at h
    simp only [Q, theta, mul_sub, mul_one, Finset.sum_sub_distrib]
    simp_rw [mul_comm (p _) _] at h
    linarith only [h]
  · intro r hr B hB hval
    change ∃ j, 1 < |1-(1-p j)-((t-1)/B)*v r j|
    by_contra hno
    let s := (t-1)/B
    have hs : 0 < s := div_pos (sub_pos.mpr ht1) hB
    have hw : ∀ j, |p j - s * v r j| ≤ 1 := by
      intro j
      have h := le_of_not_gt (fun h => hno ⟨j,h⟩)
      simpa only [sub_sub_cancel,s] using h
    have hh := D.shifted_bound (D.row_bd r) x p hc hu s (v r) hw
    rw [hg r hr] at hh
    have hb : s * B = t-1 := div_mul_cancel₀ _ hB.ne'
    have hgt := mul_lt_mul_of_pos_left hval hs
    let a := D.coeff (D.row r) (v r)
    change |-signR a - s*a| ≤ D.rho at hh
    change s*B < s*|a| at hgt
    unfold signR at hh
    split at hh
    · rename_i h
      rw [abs_of_nonneg h] at hgt
      linarith only [ht,hb,hgt,(abs_le.mp hh).1]
    · rename_i h
      rw [abs_of_neg (not_le.mp h)] at hgt
      linarith only [ht,hb,hgt,(abs_le.mp hh).2]

end Model

def set_values (I : Finset ℕ) (g : ℕ → ℝ) : Seq :=
  OnePoint.continuousMapMk
    ⟨fun n : ℕ => if n ∈ I then g n else (1:ℝ), continuous_of_discreteTopology⟩ 1 (by
      rw [coclosedCompact_eq_cocompact,cocompact_eq_cofinite,Nat.cofinite_eq_atTop]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop (I.sup id)] with n hn
      have hni : n ∉ I := fun h => (not_le.mpr hn) (Finset.le_sup (f := id) h)
      exact (if_neg hni).symm)

theorem lift_three (T : Three →L[ℝ] Seq) (hT : ∀ f, ‖f‖ ≤ ‖T f‖)
    (hs : Function.Surjective T) : (model3 T hT).CanLift := by
  intro I g hg
  have hn : ‖set_values I g‖ ≤ 1 := by
    apply seq_norm_bound
    intro n
    change |if n ∈ I then g n else (1:ℝ)| ≤ 1
    split
    · exact hg n
    · norm_num
  obtain ⟨x,hx⟩ := hs (set_values I g)
  refine ⟨x, fun j => x j ∞, ?_, fun j => at_infty (x j), ?_, ?_⟩
  · intro j n
    change |x j n| ≤ 1
    rw [← Real.norm_eq_abs]
    rw [← hx] at hn
    exact ((x j).norm_coe_le_norm _).trans ((norm_le_pi_norm x j).trans ((hT x).trans hn))
  · change T x ∞ = 1
    rw [hx]; rfl
  · intro r hr
    change T x r = g r
    rw [hx]; exact if_pos hr

end MixedTails

end

/-! Mixed witnesses, the inverse sign rule, and the collision argument. -/
noncomputable section
namespace MixedTails
open Model
abbrev Idx := Fin 3

def H (t c : ℝ) := 2-(t-1)/c
def mixed (m k : Idx) (w : ℝ) (j : Idx) := pick m j - w*pick k j

lemma mix_at {m k : Idx} (hmk : m ≠ k) (w : ℝ) :
    mixed m k w m = 1 ∧ mixed m k w k = -w := by
  simp [mixed,pick,hmk,Ne.symm hmk]

lemma mix_other {m k j : Idx} (hm : j ≠ m) (hk : j ≠ k) (w : ℝ) :
    mixed m k w j = 0 := by simp [mixed,pick,hm,hk]

lemma sum_three {m n k : Idx} (hmn : m ≠ n) (hmk : m ≠ k) (hnk : n ≠ k)
    (f : Idx → ℝ) : ∑ j, f j = f m + f n + f k := by
  have he : (Finset.univ : Finset Idx) = {m,n,k} := by
    ext j
    simp only [Finset.mem_univ,Finset.mem_insert,Finset.mem_singleton,true_iff]
    unfold Idx at *
    omega
  rw [he]
  simp [hmn,hmk,hnk,add_assoc]

lemma H_mono {t a b : ℝ} (ht : 1 < t) (ha : 0 < a) (hab : a ≤ b) :
    H t a ≤ H t b := by
  unfold H
  exact sub_le_sub_left (div_le_div_of_nonneg_left (sub_nonneg.mpr ht.le) ha hab) _

namespace Model
variable {X : Type*} [AddCommGroup X] [Module ℝ X] (D : Model Idx X)

def a (r : ℕ) (j : Idx) := D.alpha (D.row r) j

theorem abc_bound {m n k : Idx} (hmn : m ≠ n) (hmk : m ≠ k) (hnk : n ≠ k) (r : ℕ) :
    |D.a r m| + |D.a r n| + |D.a r k| ≤ D.rho := by
  have hb := D.row_total (D.row_bd r)
  have hp : 0 ≤ D.mass (D.row r) := by
    apply Finset.sum_nonneg
    intro j _
    exact tsum_nonneg (fun _ => abs_nonneg _)
  rw [sum_three hmn hmk hnk] at hb
  unfold a
  linarith only [hb,hp]

theorem coeff_pick (r : ℕ) (m : Idx) :
    D.coeff (D.row r) (pick m) = D.a r m := by
  simp [coeff,pick,ite_mul,a]

theorem coeff_mixed (r : ℕ) (m k : Idx) (w : ℝ) :
    D.coeff (D.row r) (mixed m k w) = D.a r m - w*D.a r k := by
  rw [← D.coeff_pick r m, ← D.coeff_pick r k]
  simp [coeff,mixed,sub_mul,Finset.sum_sub_distrib,Finset.mul_sum,mul_assoc]

theorem force_one {t c : ℝ} {d : Idx → ℝ} {r : ℕ} {m : Idx}
    (ht : 1 < t) (hc : 0 < c) (hd : D.admissible d)
    (he : D.Escapes d r (pick m) t) (ha : c < |D.a r m|) :
    H t c < d m := by
  rw [← D.coeff_pick] at ha
  obtain ⟨j,hj⟩ := he c hc ha
  by_contra! hno
  have hp := div_pos (sub_pos.mpr ht) hc
  have hb := hd.1 j
  unfold H at hno
  apply (not_lt_of_ge _ hj)
  apply abs_le.mpr
  by_cases hm : j = m
  · subst j
    simp only [pick,if_true,mul_one]
    constructor <;> linarith only [hno,hp,hb.1]
  · simp only [pick,if_neg hm,mul_zero,sub_zero]
    constructor <;> linarith only [hb.1,hb.2]

theorem force_mixed {t B w : ℝ} {d : Idx → ℝ} {r : ℕ} {m k : Idx}
    (hmk : m ≠ k) (ht : 1 < t) (hB : 0 < B) (hw : 0 ≤ w) (hd : D.admissible d)
    (he : D.Escapes d r (mixed m k w) t)
    (ha : B < |D.a r m-w*D.a r k|) (hk : w*((t-1)/B) ≤ d k) :
    H t B < d m := by
  rw [← D.coeff_mixed] at ha
  obtain ⟨j,hj⟩ := he B hB ha
  by_contra! hno
  have hp := div_pos (sub_pos.mpr ht) hB
  have hb := hd.1 j
  unfold H at hno
  apply (not_lt_of_ge _ hj)
  apply abs_le.mpr
  by_cases hm : j = m
  · subst j
    rw [(mix_at hmk w).1,mul_one]
    constructor <;> linarith only [hno,hp,hb.1]
  · by_cases hjk : j = k
    · subst j
      rw [(mix_at hmk w).2]
      constructor <;> linarith only [hk,hb.2,mul_nonneg hw hp.le]
    · rw [mix_other hm hjk,mul_zero,sub_zero]
      constructor <;> linarith only [hb.1,hb.2]

theorem three_signs (hLift : D.CanLift) {t : ℝ} (ht : D.rho < t) (ht1 : 1 < t)
    {r s l : ℕ} (hrs : r ≠ s) (hrl : r ≠ l) (hsl : s ≠ l)
    (v₀ v₁ v₂ : Idx → ℝ) :
    ∃ d : Idx → ℝ, D.admissible d ∧ D.Escapes d r v₀ t ∧
                   D.Escapes d s v₁ t ∧ D.Escapes d l v₂ t := by
  let V := fun i : ℕ => if i = r then v₀ else if i = s then v₁ else v₂
  obtain ⟨d,hd,h⟩ := D.finite_signs hLift t ht ht1 {r,s,l} V
  refine ⟨d,hd,?_,?_,?_⟩
  · simpa only [V,if_true] using h r (by simp)
  · simpa [V,Ne.symm hrs] using h s (by simp)
  · simpa [V,Ne.symm hrl,Ne.symm hsl] using h l (by simp)


structure Levels (t : ℝ) (c : Idx → ℝ) : Prop where
  positive : ∀ j, 0 < c j
  signs : ∀ j, 0 ≤ D.theta j
  total : t ≤ ∑ j, c j
  cost : D.Q-1 < ∑ j, D.theta j*H t (c j)

/-- In this theorem, the first point may correspond to a mixed difference.
With w=0 it also handles three distinct original points. -/
theorem incompatible (hLift : D.CanLift) {t : ℝ} (ht : D.rho < t) (ht1 : 1 < t)
    {c : Idx → ℝ} (levels : D.Levels t c)
    {m n k : Idx} (hmn : m ≠ n) (hmk : m ≠ k) (hnk : n ≠ k)
    {r s l : ℕ} (hrs : r ≠ s) (hrl : r ≠ l) (hsl : s ≠ l)
    {B w : ℝ} (hB : c m ≤ B) (hw : 0 ≤ w)
    (hcost : w*((t-1)/B) ≤ max 0 (H t (c k)))
    (ha : B < |D.a r m-w*D.a r k|)
    (hb : c n < |D.a s n|) (hc : c k < |D.a l k|) : False := by
  obtain ⟨d,hd,h₀,h₁,h₂⟩ :=
    D.three_signs hLift ht ht1 hrs hrl hsl (mixed m k w) (pick n) (pick k)
  have dn := D.force_one ht1 (levels.positive n) hd h₁ hb
  have dk := D.force_one ht1 (levels.positive k) hd h₂ hc
  have dm := D.force_mixed hmk ht1 ((levels.positive m).trans_le hB) hw hd h₀ ha
    (hcost.trans (max_le (hd.1 k).1 dk.le))
  have dm' := (H_mono ht1 (levels.positive m) hB).trans_lt dm
  have hbudget := hd.2
  have hlevel := levels.cost
  rw [sum_three hmn hmk hnk] at hbudget hlevel
  have hsum := add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left dm'.le (levels.signs m))
    (mul_le_mul_of_nonneg_left dn.le (levels.signs n)))
    (mul_le_mul_of_nonneg_left dk.le (levels.signs k))
  exact (not_lt_of_ge (hsum.trans hbudget)) hlevel

/-- A parameter certificate for the ordered pair (i,j), where k is the third block. -/
structure Parameter (t : ℝ) (c : Idx → ℝ) (i j k : Idx) (w : ℝ) : Prop where
  den : 0 < t-D.Q-2+2*D.theta i
  third : 0 < D.theta k
  value : w = ((t-c j)*(t-D.Q-2+2*D.theta i)-(t-D.Q))/(2*D.theta k)
  small : D.theta i < 1
  low : 0 ≤ w
  high : w ≤ 1/2
  size : w*D.theta k ≤ D.theta i
  expense : w*((t-1)/(t-c j)) ≤ H t (c k)

theorem other_mixed {i k : Idx} (hik : i ≠ k) (w : ℝ) :
    D.other i (mixed i k w) = w*D.theta k := by
  unfold other
  rw [Finset.sum_eq_single k]
  · rw [if_neg (Ne.symm hik), (mix_at hik w).2,neg_neg]
  · intro j _ hj
    by_cases h : j = i
    · simp [h]
    · simp [h,mix_other h hj]
  · simp

theorem new_point {t w : ℝ} {c : Idx → ℝ} (ht : D.rho < t) (levels : D.Levels t c)
    {i j k : Idx} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    {P : ℕ} (hP : c j < |D.a P j|) (par : D.Parameter t c i j k w) :
    ∃ r : ℕ, r ≠ P ∧ t-c j < |D.a r i-w*D.a r k| := by
  have hw : w ≤ 1 := by linarith only [par.high]
  have hv : ∀ l, |mixed i k w l| ≤ 1 := by
    intro l
    by_cases hi : l = i
    · rw [hi,(mix_at hik w).1,abs_one]
    by_cases hk : l = k
    · rw [hk,(mix_at hik w).2,abs_neg,abs_of_nonneg par.low]; exact hw
    · simp [mix_other hi hk]
  have he : (t - D.Q + 2 * D.other i (mixed i k w)) /
      (t-D.Q-2+2*D.theta i) = t-c j := by
    rw [D.other_mixed hik,div_eq_iff par.den.ne']
    have hthird := par.third
    have hvw := (eq_div_iff (by positivity : 2*D.theta k ≠ 0)).mp par.value
    linarith only [hvw]
  have hsize : D.other i (mixed i k w) ≤ D.theta i := by
    rw [D.other_mixed hik]; exact par.size
  have hp0 : 0 ≤ D.other i (mixed i k w) := by
    rw [D.other_mixed hik];exact mul_nonneg par.low par.third.le
  obtain ⟨r, hr⟩ := D.lemma_one i (mixed i k w) (mix_at hik w).1 hv
    (levels.signs i) par.small hp0 hsize t ht par.den

  rw [he] at hr
  change t-c j < |D.coeff (D.row r) (mixed i k w)| at hr
  rw [D.coeff_mixed] at hr
  refine ⟨r,?_,hr⟩
  intro h
  subst r
  have hu := abs_sub (D.a P i) (w*D.a P k)
  rw [abs_mul, abs_of_nonneg par.low] at hu
  linarith only [hu,hr,hP,ht,D.abc_bound hij hik hjk P,
    mul_le_of_le_one_left (abs_nonneg (D.a P k)) hw]


/-- Lemma 2: both ordered mixed tests are used. Only one of the new
coordinates needs to avoid the original coordinate R of the third block. -/
theorem lemma_two (hLift : D.CanLift) {t : ℝ} (ht : D.rho < t) (ht1 : 1 < t)
    {c : Idx → ℝ} (levels : D.Levels t c)
    {m n k : Idx} (hmn : m ≠ n) (hmk : m ≠ k) (hnk : n ≠ k)
    {P R : ℕ} (hm : c m < |D.a P m|) (hn : c n < |D.a P n|)
    (hk : c k < |D.a R k|)
    {w z : ℝ} (pa : D.Parameter t c m n k w) (pb : D.Parameter t c n m k z) :
    False := by
  have hb := D.abc_bound hmn hmk hnk P
  have hPR : P ≠ R := by
    intro h
    subst R
    have hc := levels.total
    rw [sum_three hmn hmk hnk] at hc
    linarith only [hm,hn,hk,hb,ht,hc]
  have hmn' : c m + c n < t := by
    linarith only [hm,hn,hb,ht,abs_nonneg (D.a P k)]
  obtain ⟨r, hrP, hr⟩ := D.new_point ht levels hmn hmk hnk hn pa
  obtain ⟨s, hsP, hs⟩ := D.new_point ht levels hmn.symm hnk hmk hm pb
  have hrs : r ≠ s := by
    intro he
    subst s
    have hu := abs_sub (D.a r m) (w*D.a r k)
    have hv := abs_sub (D.a r n) (z*D.a r k)
    rw [abs_mul, abs_of_nonneg pa.low] at hu
    rw [abs_mul, abs_of_nonneg pb.low] at hv
    have hwz : w+z ≤ 1 := by linarith only [pa.high,pb.high]
    linarith only [hmn',hr,hs,hu,hv,ht,D.abc_bound hmn hmk hnk r,
      mul_le_of_le_one_left (abs_nonneg (D.a r k)) hwz]
  by_cases h : r = R
  · have hsR : s ≠ R := by rw [← h]; exact hrs.symm
    exact D.incompatible hLift ht ht1 levels hmn.symm hnk hmk hsP hsR hPR
      (show c n ≤ t-c m by linarith only [hmn']) pb.low
      (pb.expense.trans (le_max_right _ _)) hs hm hk
  · exact D.incompatible hLift ht ht1 levels hmn hmk hnk hrP h hPR
      (show c m ≤ t-c n by linarith only [hmn']) pa.low
      (pa.expense.trans (le_max_right _ _)) hr hn hk

/-- Uniform conditional formulation of Step 6. Parameters need only be
given for pairs whose levels sum to strictly less than t. -/
theorem step_six (hLift : D.CanLift) {t : ℝ} (ht : D.rho < t) (ht1 : 1 < t)
    {c : Idx → ℝ} (levels : D.Levels t c)
    (points : ∀ i, ∃ r : ℕ, c i < |D.a r i|)
    (params : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → c i+c j < t →
      ∃ w, D.Parameter t c i j k w) : False := by
  have collision : ∀ m n k, m ≠ n → m ≠ k → n ≠ k →
      ∀ P R, c m < |D.a P m| → c n < |D.a P n| → c k < |D.a R k| → False := by
    intro m n k hmn hmk hnk P R hm hn hk
    have hlt : c m+c n < t := by
      linarith only [D.abc_bound hmn hmk hnk P,ht,hm,hn,abs_nonneg (D.a P k)]
    obtain ⟨w, hw⟩ := params m n k hmn hmk hnk hlt
    obtain ⟨z, hz⟩ := params n m k hmn.symm hnk hmk (by rw [add_comm]; exact hlt)
    exact D.lemma_two hLift ht ht1 levels hmn hmk hnk hm hn hk hw hz
  obtain ⟨r,hr⟩ := points 0
  obtain ⟨s,hs⟩ := points 1
  obtain ⟨l,hl⟩ := points 2
  by_cases hrs : r = s
  · subst s; exact collision 0 1 2 (by decide) (by decide) (by decide) r l hr hs hl
  by_cases hrl : r = l
  · subst l; exact collision 0 2 1 (by decide) (by decide) (by decide) r s hr hl hs
  by_cases hsl : s = l
  · subst l; exact collision 1 2 0 (by decide) (by decide) (by decide) s r hs hl hr
  apply D.incompatible hLift ht ht1 levels (m := 0) (n := 1) (k := 2)
    (by decide) (by decide) (by decide) hrs hrl hsl
    (B := c 0) (w := 0) le_rfl le_rfl _ _ hs hl
  · rw [zero_mul]; exact le_max_left _ _
  · simpa only [zero_mul,sub_zero] using hr

end Model

theorem step_six_three (T : Three →L[ℝ] Seq) (hT : ∀ f, ‖f‖ ≤ ‖T f‖)
    (hs : Function.Surjective T) (t : ℝ) (ht : ‖T‖ < t) (ht1 : 1 < t)
    (c : Idx → ℝ) :
    let D := model3 T hT
    D.Levels t c →
    (∀ i, ∃ r : ℕ, c i < |D.a r i|) →
    (∀ i j k, i ≠ j → i ≠ k → j ≠ k → c i+c j < t →
      ∃ w, D.Parameter t c i j k w) → False := by
  intro D levels points params
  exact D.step_six (lift_three T hT hs) ht ht1 levels points params

end MixedTails

end

/-! ## Barrier -/

open Filter Topology
noncomputable section
namespace MixedTails
namespace Model

variable {X : Type*} [AddCommGroup X] [Module ℝ X] (D : Model Idx X)

/-- Reflection applied with spike height t itself, so no escape lemma for
the unmodified tails is needed. -/
theorem barrier (m : Idx) {t l : ℝ} (ht : D.rho < t) (ht1 : 1 < t)
    (hl : 0 ≤ l) (hl1 : l ≤ 1) :
    2*t ≤ |(t+1)*D.theta m-2*l*(D.Q-D.theta m)| +
                   (t-1)*(D.rho-(D.Q-D.theta m)) := by
  let F := fun N => D.tail m N - l • D.fill (pick m) N
  have hf : ∀ N k n, |D.ev k n (F N)| ≤ 1 := by
    intro N k n
    simp only [F,map_sub,map_smul,smul_eq_mul,D.eval_tail,D.eval_fill]
    by_cases hN : N ≤ n
    · by_cases hmk : m = k
      · subst k; simp [hN,pick]
      · simp [hN,hmk,Ne.symm hmk,pick,abs_of_nonneg hl,hl1]
    · simp [hN,abs_mul,abs_signR,abs_of_nonneg hl,hl1]
  have hL := D.fill_limit (pick m)
  rw [D.weighted_pick] at hL
  have hP : Tendsto (fun N => D.infRow (D.tail m N)) atTop (𝓝 (D.theta m)) :=
    D.tail_limit D.inf_bd m
  have hF : Tendsto (fun N => D.infRow (F N)) atTop
      (𝓝 (D.theta m-l*(D.Q-D.theta m))) := by
    simp only [F,map_sub,map_smul,smul_eq_mul]
    exact hP.sub (hL.const_mul l)
  have he := (((hF.const_mul 2).add (hP.const_mul (t-1))).abs).add
    ((tendsto_const_nhds (x := D.rho) |>.sub hL).const_mul (t-1))
  rw [show (t+1)*D.theta m-2*l*(D.Q-D.theta m) =
      2*(D.theta m-l*(D.Q-D.theta m))+(t-1)*D.theta m by ring]
  apply ge_of_tendsto he
  refine Eventually.of_forall fun N => ?_
  let L := |2*D.infRow (F N)+(t-1)*D.infRow (D.tail m N)|+
    (t-1)*(D.rho-D.infRow (D.fill (pick m) N))
  change 2*t ≤ L
  by_contra! h
  obtain ⟨c,hc,hct⟩ := exists_between
    (show max D.rho (L/2) < t from max_lt ht (by rw [div_lt_iff₀ (by norm_num : (0:ℝ) < 2),mul_comm]; exact h))
  obtain ⟨hr,hlc⟩ := max_lt_iff.mp hc
  have hu : ∀ᶠ n in atTop, ∀ i,
      |D.row i (F N)+(t-1)*D.row i (D.spike m n)| < c := by
    have hrow : ∀ i, Tendsto (fun n => D.row i (F N)+(t-1)*D.row i (D.spike m n))
        atTop (𝓝 (D.row i (F N))) := by
      intro i
      simpa only [mul_zero,add_zero] using (tendsto_const_nhds (x := D.row i (F N))).add
        (((D.summable_spike (D.row_bd i) m).of_abs.tendsto_atTop_zero).const_mul (t-1))
    have hj := ((((D.converges (F N)).const_mul 2).add
      ((D.converges (D.tail m N)).const_mul (t-1))).abs).add
      ((tendsto_const_nhds (x := D.rho) |>.sub (D.converges (D.fill (pick m) N))).const_mul (t-1))
    exact patch_rows (N := N) (L := L) hrow (fun i => (D.upper _ (hf N) i).trans_lt hr)
      hj (by rw [mul_comm]; exact (div_lt_iff₀ (by norm_num : (0:ℝ) < 2)).mp hlc) (fun n hn i =>
        spike_bound _ _ _ _ _ _ ht1.le (D.reflection_bound m N n hn i))
  obtain ⟨n,hn,hle⟩ := (hu.and (eventually_ge_atTop N)).exists
  have hev : D.ev m n (F N+(t-1) • D.spike m n) = t := by
    simp [F,D.eval_tail,D.eval_fill,D.eval_spike,pick,hle]
  have hlt : c < |D.ev m n (F N+(t-1) • D.spike m n)| := by
    rw [hev,abs_of_pos (by linarith only [ht1] : 0 < t)]; exact hct
  obtain ⟨i,hi⟩ := D.lower _ m n _ hlt
  rw [map_add,map_smul,smul_eq_mul] at hi
  exact not_lt_of_ge (hn i).le hi

theorem alternative (m : Idx) {b : ℝ} (hb : b*b = 3) (hp : 0 < b)
    (ht : D.rho < 2+b) (hm : 0 ≤ D.theta m) :
    D.Q-D.theta m < 1 ∨ D.Q-2*D.theta m < b/3 := by
  by_contra! hn
  obtain ⟨hr, hw⟩ := hn
  have ht1 : 1 < 2+b := by linarith
  have hgap := mul_lt_mul_of_pos_left ht (sub_pos.mpr ht1)
  by_cases h : (2+b+1)*D.theta m ≤ 2*(D.Q-D.theta m)
  · have den : 0 < 2*(D.Q-D.theta m) := by linarith
    let l := (2+b+1)*D.theta m/(2*(D.Q-D.theta m))
    have lb : 0 ≤ l := div_nonneg (mul_nonneg (by linarith) hm) den.le
    have ub : l ≤ 1 := (div_le_one den).mpr h
    have hq := D.barrier m ht ht1 lb ub
    have he : 2*l*(D.Q-D.theta m) = (2+b+1)*D.theta m := by
      rw [mul_comm 2, mul_assoc]
      exact div_mul_cancel₀ _ den.ne'
    rw [he,sub_self,abs_zero] at hq
    linarith only [hb,hgap,hq,mul_le_mul_of_nonneg_left hr (sub_nonneg.mpr ht1.le)]
  · have hq := D.barrier m ht ht1 zero_le_one le_rfl
    rw [abs_of_nonneg (by linarith only [h] :
        0 ≤ (2+b+1)*D.theta m-2*1*(D.Q-D.theta m))] at hq
    linarith only [hb,hgap,hq,mul_le_mul_of_nonneg_left hw
      (show 0 ≤ 2+b+1 by linarith only [hp])]

end Model
end MixedTails
end

/-! ## Tests -/

noncomputable section
namespace MixedTails
open Model
def C (e p : ℝ) : ℝ := (2+e)/(e+2*p)

lemma C_pos {e p : ℝ} (he : 0 < e) (hp : 0 ≤ p) : 0 < C e p := by
  unfold C; positivity

lemma C_mul {e p : ℝ} (he : 0 < e) (hp : 0 ≤ p) : C e p * (e+2*p) = 2+e :=
  div_mul_cancel₀ _ (by positivity)

lemma H_C {e p t : ℝ} (he : 0 < e) (_hp : 0 ≤ p) :
    H t (C e p)*(2+e) = 2*(2+e)-(t-1)*(e+2*p) := by
  unfold H C
  rw [div_div_eq_mul_div,sub_mul,div_mul_cancel₀ _ (by positivity)]

lemma H_eq {t p : ℝ} (hp : 0 < p) : H t p * p = 2*p-(t-1) := by
  unfold H; rw [sub_mul,div_mul_cancel₀ _ hp.ne']

namespace Model
variable {X : Type*} [AddCommGroup X] [Module ℝ X] (D : Model Idx X)

structure Ready (t : ℝ) : Prop where
  lift : D.CanLift
  upper : D.rho < t
  one : 1 < t
  signs : ∀ i, 0 ≤ D.theta i

def Hit (m : Idx) (c : ℝ) := ∃ i : ℕ, c < |D.a i m|

theorem single_tail {e t p : ℝ} {m : Idx} (R : D.Ready t)
    (hQ : t-D.Q = 2+e) (he : 0 < e) (hm : D.theta m = p)
    (hC : p < 1) : D.Hit m (C e p) := by
  have hp := R.signs m
  have ho : D.other m (pick m) = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    by_cases hj : j = m <;> simp [hj,pick]
  have hv : ∀ j, |pick m j| ≤ 1 := by
    intro j; unfold pick; split <;> norm_num
  have hD : 0 < t-D.Q-2+2*D.theta m := by linarith only [he,hp,hQ]
  have heq : (t-D.Q+2*D.other m (pick m))/(t-D.Q-2+2*D.theta m) = C e p := by
    rw [hQ,ho,hm, mul_zero,add_zero, show (2:ℝ)+e-2=e by ring]; rfl
  obtain ⟨i,hi⟩ := D.lemma_one m (pick m) (by simp [pick]) hv hp
    (by rw [hm];exact hC) ho.ge (ho.trans_le hp) _ R.upper hD

  rw [heq] at hi
  exact ⟨i,by rw [← D.coeff_pick]; exact hi⟩

theorem budget {t : ℝ} (R : D.Ready t) : 1 ≤ D.Q := by
  obtain ⟨d,hd,_⟩ := D.finite_signs R.lift t R.upper R.one ∅ (fun _ => pick 0)
  have hp := Finset.sum_nonneg (s := Finset.univ)
    (f := fun j => D.theta j * d j) (fun j _ => mul_nonneg (R.signs j) (hd.1 j).1)
  linarith only [hp,hd.2]

theorem pair {t c f : ℝ} (R : D.Ready t) (hc : 0 < c) (hf : 0 < f)
    (h0 : D.Hit 0 c) (h1 : D.Hit 1 f) (ht : t ≤ c+f)
    (hcost : D.Q-1 < D.theta 0*H t c+D.theta 1*H t f) : False := by
  obtain ⟨r,hr⟩ := h0
  obtain ⟨s,hs⟩ := h1
  have hrs : r ≠ s := by
    intro he; subst s
    have hu := D.abc_bound (m:=0) (n:=1) (k:=2) (by decide) (by decide) (by decide) r
    linarith only [hr,hs,hu,ht,R.upper,abs_nonneg (D.a r 2)]
  let v := fun i => if i = r then pick (0:Idx) else pick (1:Idx)
  obtain ⟨d,hd,hw⟩ := D.finite_signs R.lift t R.upper R.one {r,s} v
  have hr' : D.Escapes d r (pick 0) t := by simpa [v] using hw r (by simp)
  have hs' : D.Escapes d s (pick 1) t := by simpa [v,hrs.symm] using hw s (by simp)
  have hu := hd.2
  rw [sum_three (m:=0) (n:=1) (k:=2) (by decide) (by decide) (by decide)] at hu
  linarith only [hu,hcost,mul_nonneg (R.signs 2) (hd.1 2).1,
    mul_le_mul_of_nonneg_left (D.force_one R.one hc hd hr' hr).le (R.signs 0),
    mul_le_mul_of_nonneg_left (D.force_one R.one hf hd hs' hs).le (R.signs 1)]

end Model
end MixedTails
end

/-! ## Numbers -/

noncomputable section
namespace MixedTails
set_option maxHeartbeats 1000000

structure Facts (b e x y z : ℝ) : Prop where
  sq : b*b = 3
  lo : 1.73205 ≤ b
  hi : b ≤ 1.73206
  ep : 0 < e
  base : 1 ≤ b-e
  order : 0 ≤ x
  xy : x ≤ y
  yz : y ≤ z
  mass : x+y+z ≤ b-e

variable {b e x y z : ℝ}

lemma root_bound (hb : b*b = 3) (hp : 0 < b) : 1.73205 ≤ b ∧ b ≤ 1.73206 := by
  constructor
  · by_contra! h
    linarith only [hb,mul_pos (sub_pos.mpr h) (show 0 < 1.73205+b by linarith)]
  · by_contra! h
    linarith only [hb,mul_pos (sub_pos.mpr h) (show 0 < b+1.73206 by linarith)]

lemma harm {p q V d f : ℝ} (hv : 0 < V) (hp : 0 < p) (hq : 0 < q)
    (hd : p*d = V) (hf : q*f = V) (hs : d+f ≤ 1.07*V) (hb : b ≤ 1.73206) :
    2+b ≤ p+q := by
  have hh : V*(q+p) ≤ 1.07*V*(p*q) := by
    linarith only [mul_le_mul_of_nonneg_right hs (mul_pos hp hq).le,
      congrArg (fun a => a*q) hd,congrArg (fun a => a*p) hf]
  have h1 : q+p ≤ 1.07*(p*q) := by
    rw [mul_comm (1.07:ℝ) V,mul_assoc V] at hh
    exact le_of_mul_le_mul_left hh hv
  have h2 : (p+q)*4 ≤ (p+q)*(1.07*(p+q)) := by
    linarith only [sq_nonneg (p-q),h1]
  linarith only [le_of_mul_le_mul_left h2 (add_pos hp hq),hb]

lemma harmC (F : Facts b e x y z) (hs : (e+2*x)+(e+2*y) ≤ 1.07*(2+e)) :
    2+b ≤ C e x + C e y ∧ 1 < H (2+b) (C e x)+H (2+b) (C e y) := by
  have hx := F.order
  have hy := hx.trans F.xy
  have he := F.ep
  have hv : 0 < 2+e := by positivity
  constructor
  · exact harm hv (C_pos he hx) (C_pos he hy) (C_mul he hx) (C_mul he hy) hs F.hi
  · apply lt_of_mul_lt_mul_right _ hv.le
    have hg : (2+b-1)*((e+2*x)+(e+2*y)) ≤ 2.73206*(1.07*(2+e)) :=
      mul_le_mul (by linarith only [F.hi]) hs (by positivity) (by norm_num)
    linarith only [H_C (t:=2+b) he hx,H_C (t:=2+b) he hy,hg,hv]

lemma small_basic (F : Facts b e x y z) (ha : x ≤ 1-b/3) (hr : b-e-x < 1) :
    0 < x ∧ (e+2*x)+(e+2*y) ≤ 1.07*(2+e) ∧
    0 < H (2+b) (C e y) := by
  have he := F.ep
  have hx := F.order
  have hy := hx.trans F.xy
  have h2 : e+2*y ≤ 1.733 := by linarith only [F.mass,F.yz,hx,F.hi]
  refine ⟨by linarith only [hr,F.base],?_,?_⟩
  · linarith only [F.hi,ha,F.mass,F.yz,hr]
  · have h3 : 1.55 ≤ C e y := by
      unfold C; rw [le_div_iff₀ (by positivity)]
      linarith only [hr,F.mass,F.yz,h2]
    have h4 : 0 < H (2+b) 1.55 := by
      linarith only [H_eq (t:=2+b) (p:=1.55) (by norm_num),F.hi]
    exact h4.trans_le (H_mono (by linarith only [F.lo]) (by norm_num) h3)

end MixedTails
end

/-! ## Small -/

noncomputable section
namespace MixedTails
open Model
variable {X : Type*} [AddCommGroup X] [Module ℝ X] {D : Model Idx X}
variable {b e x y z : ℝ}

structure Data (D : Model Idx X) (b e x y z : ℝ)  : Prop extends Facts b e x y z where
  R : D.Ready (2+b)
  Q : D.Q = b-e
  X0 : D.theta 0 = x
  X1 : D.theta 1 = y
  X2 : D.theta 2 = z

namespace Data
lemma V (P : Data D b e x y z) : 2+b-D.Q = 2+e := by linarith only [P.Q]

theorem step_seven (P : Data D b e x y z) (ha : x ≤ 1-b/3) (hr : b-e-x < 1) : False := by
  obtain ⟨hx,hh,hyc⟩ := small_basic P.toFacts ha hr
  have he := P.ep
  have hit := D.single_tail P.R P.V he P.X0 (by linarith only [ha,P.lo])
  have hit1 := D.single_tail P.R P.V he P.X1 (by linarith only [P.mass,P.yz,hr])
  obtain ⟨hs,hcost⟩ := harmC P.toFacts hh
  apply D.pair P.R (C_pos he P.order) (C_pos he (P.order.trans P.xy)) hit hit1 hs
  rw [P.X0,P.X1,P.Q]
  linarith only [hr,mul_lt_mul_of_pos_left hcost hx,mul_le_mul_of_nonneg_right P.xy hyc.le]

end Data
end MixedTails
end

/-! ## Near -/

noncomputable section
namespace MixedTails
open Model
variable {b e x y z p : ℝ}

structure Near (b e x y z : ℝ) : Prop extends Facts b e x y z where
  big : 1-b/3 < x
  close : b-e-2*x < b/3

namespace Near
lemma ep' (P : Near b e x y z) : e < 0.465 := by
  linarith only [P.mass,P.big,P.xy,P.yz,P.hi]
lemma xlo (P : Near b e x y z) : b/3-e/2 < x := by linarith only [P.close]
lemma zhi (P : Near b e x y z) : z < b/3 := by
  linarith only [P.mass,P.close,P.xy]
lemma xp (P : Near b e x y z) : 0.422 < x := by linarith only [P.big,P.hi]

/-- The interval [1-b/3,b/3] gives p(1-p) ≥ (b-1)/3.
One affine inequality now covers both the sum and the mixed test. -/
lemma endpoint (P : Near b e x y z) (hp : x ≤ p) (hz : p ≤ z) :
    (1-b)*p + (2-e)/3 ≤ p*H (2+b) (C e p) := by
  have hb : 0 < 1+b := by linarith only [P.lo]
  have hv : 0 < 2+e := by linarith only [P.ep]
  have hprod : (b-1)/3 ≤ p*(1-p) := by
    linarith only [P.sq,mul_nonneg (sub_nonneg.mpr (P.big.le.trans hp))
      (sub_nonneg.mpr (hz.trans P.zhi.le))]
  apply le_of_mul_le_mul_right _ hv
  have hh := H_C (t:=2+b) P.ep (P.order.trans hp)
  linarith only [congrArg (fun u => p*u) hh, mul_le_mul_of_nonneg_left hprod hb.le,
    P.sq,sq_nonneg e]

lemma lowC (P : Near b e x y z) (hp : x ≤ p) (hz : p ≤ z) : 1.5 ≤ C e p := by
  have h : 0 < e+2*p := by linarith only [hp,P.ep,P.xp]
  unfold C; rw [le_div_iff₀ h];linarith only [hz,P.zhi,P.hi,P.ep']

lemma triple_budget (P : Near b e x y z) :
    b-e-1 < x*H (2+b) (C e x)+y*H (2+b) (C e y)+z*H (2+b) (C e z) := by
  have hb : 0 < b-1 := by linarith only [P.lo]
  linarith only [P.endpoint le_rfl (P.xy.trans P.yz),P.endpoint P.xy P.yz,
    P.endpoint (P.xy.trans P.yz) le_rfl,mul_le_mul_of_nonneg_left P.mass hb.le,
    P.sq,mul_pos hb P.ep]

end Near
end MixedTails
end

/-! ## Slope -/

noncomputable section
namespace MixedTails
set_option maxHeartbeats 1500000
variable {b e x y z p : ℝ}

/-- AM-GM with a single square. r = λ / B. -/
lemma slope_bound {i j q B r t V : ℝ} (ht : 0 < t) (hj : 0 < j) (hB : 0 < B)
    (hs : i+j ≤ 2*(b-p)) (hq : q*j = V) (hb : B = t-q)
    (hr : 2*p*r*B = B*i-V) :
    t*p*r ≤ t*(b-p)-2*V := by
  have hh : 4*V*B ≤ t*(B*j+V) := by
    rw [hb,← hq]
    linarith only [mul_nonneg hj.le (sq_nonneg (t-2*q))]
  apply le_of_mul_le_mul_right _ hB
  linarith only [hh,congrArg (fun a => t*a) hr,
    mul_le_mul_of_nonneg_left hs (mul_pos ht hB).le]

lemma slope_cost (P : Near b e x y z) (hp : x ≤ p) (hz : p ≤ z)
    {r : ℝ} (hr : (2+b)*p*r ≤ (2+b)*(b-p)-2*(2+e)) :
    r ≤ 0.2 ∧ r*(2+b-1) ≤ H (2+b) (C e p) := by
  have hp0 : 0 < p := by linarith only [P.xp,hp]
  have ht : 0 < 2+b := by linarith only [P.lo]
  have he := P.ep
  constructor
  · apply le_of_mul_le_mul_left _ (mul_pos ht hp0)
    linarith only [hr,P.sq,mul_le_mul_of_nonneg_right P.lo hp0.le,P.xlo,hp,P.hi,P.xp]
  · have hm : p*r ≤ b-p-2*(2+e)*(2-b) := by
      apply le_of_mul_le_mul_left _ ht
      linarith only [hr,P.sq,congrArg (fun u => e*u) P.sq]
    apply le_of_mul_le_mul_left _ hp0
    have hc := mul_le_mul_of_nonneg_left hm (show 0 ≤ 1+b by linarith only [P.lo])
    linarith only [hc,P.endpoint hp hz,P.sq,congrArg (fun u => e*u) P.sq,
      P.xlo,hp,P.lo,he,mul_le_mul_of_nonneg_right P.lo he.le]

structure Fit (b e a p B h : ℝ) : Prop where
  low : 0 ≤ (B*(e+2*a)-(2+e))/(2*p)
  high : (B*(e+2*a)-(2+e))/(2*p) ≤ 1/2
  size : (B*(e+2*a)-(2+e))/(2*p)*p ≤ a
  expense : (B*(e+2*a)-(2+e))/(2*p)*((2+b-1)/B) ≤ h

lemma fit_of_bound (P : Near b e x y z) {a B h : ℝ} (ha : x ≤ a) (hp : x ≤ p)
    (hz : p ≤ z) (hc : C e a ≤ B)
    (hu : B*(e+2*a)-(2+e) ≤ 2*p*(1/2))
    (hv : (B*(e+2*a)-(2+e))*(2+b-1) ≤ 2*p*B*h) :
    Fit b e a p B h := by
  have he := P.ep
  have ha0 := P.order.trans ha
  have hp0 : 0 < p := by linarith only [hp,P.xp]
  have hB : 0 < B := (C_pos he ha0).trans_le hc
  have hd : 0 < 2*p := by positivity
  have hhigh := (div_le_iff₀ hd).mpr (show B*(e+2*a)-(2+e) ≤ 1/2*(2*p) by
    linarith only [hu])
  refine ⟨div_nonneg ?_ hd.le,hhigh,?_,?_⟩
  · exact sub_nonneg.mpr ((div_le_iff₀ (by positivity : 0 < e+2*a)).mp hc)
  · linarith only [mul_le_mul_of_nonneg_right hhigh hp0.le,hz,P.zhi,P.hi,ha,P.xp]
  · rw [div_mul_div_comm,div_le_iff₀ (mul_pos hd hB)]
    linarith only [hv]

lemma main_mix (P : Near b e x y z) {a q : ℝ} (ha : x ≤ a) (hq : x ≤ q) (hqz : q ≤ z)
    (hp : x ≤ p) (hz : p ≤ z) (hm : a+q+p ≤ b-e)
    (hc : C e a ≤ 2+b-C e q) :
    Fit b e a p (2+b-C e q) (H (2+b) (C e p)) := by
  let B := 2+b-C e q
  let r := (B*(e+2*a)-(2+e))/(2*p*B)
  have hp0 : 0 < p := by linarith only [P.xp,hp]
  have he := P.ep
  have hB : 0 < B := (C_pos he (P.order.trans ha)).trans_le hc
  have ht : 0 < 2+b := by linarith only [P.lo]
  have hj : 0 < e+2*q := by linarith only [P.xp,hq,he]
  have hb' : B ≤ 2.5 := by
    have hq' : 1.5 ≤ C e q := by
      unfold C; rw [le_div_iff₀ hj]; linarith only [hqz,P.zhi,P.hi,P.ep']
    unfold B; linarith only [hq',P.hi]
  have heq : 2*p*r*B = B*(e+2*a)-(2+e) := by
    rw [mul_assoc,mul_comm r,← mul_assoc]
    exact mul_div_cancel₀ _ (by positivity)
  have hr := slope_bound (i:=e+2*a) (p:=p) (b:=b) ht hj hB
    (by linarith only [hm]) (C_mul he (P.order.trans hq)) rfl heq
  obtain ⟨h1,h2⟩ := slope_cost P hp hz hr
  apply fit_of_bound P ha hp hz hc
  · change B*(e+2*a)-(2+e) ≤ _
    rw [← heq,mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith only [mul_le_mul_of_nonneg_right h1 hB.le,hb'])
      (by positivity)
  · change (B*(e+2*a)-(2+e))*(2+b-1) ≤ 2*p*B*_
    rw [← heq]
    linarith only [mul_le_mul_of_nonneg_left h2 (show 0 ≤ 2*p*B by positivity)]

end MixedTails
end

/-! ## Complete -/

noncomputable section
namespace MixedTails
open Model
variable {X : Type*} [AddCommGroup X] [Module ℝ X] {D : Model Idx X}
variable {b e x y z : ℝ}

lemma cases3 (i : Idx) : i = 0 ∨ i = 1 ∨ i = 2 := by unfold Idx at *; omega

namespace Data
lemma between (P : Data D b e x y z) (i : Idx) :
    x ≤ D.theta i ∧ D.theta i ≤ z := by
  rcases cases3 i with h|h|h
  · rw [h,P.X0]; exact ⟨le_rfl,P.xy.trans P.yz⟩
  · rw [h,P.X1]; exact ⟨P.xy,P.yz⟩
  · rw [h,P.X2]; exact ⟨P.xy.trans P.yz,le_rfl⟩

lemma total (P : Data D b e x y z) {i j k : Idx} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    D.theta i+D.theta j+D.theta k ≤ b-e := by
  rw [← sum_three hij hik hjk, sum_three (m:=0) (n:=1) (k:=2) (by decide)
    (by decide) (by decide),P.X0,P.X1,P.X2]
  exact P.mass

lemma finish (P : Data D b e x y z) (N : Near b e x y z)
    (c : Idx → ℝ) (cp : ∀ i, 0 < c i)
    (hs : 2+b ≤ c 0+c 1+c 2)
    (hcost : b-e-1 < x*H (2+b) (c 0)+y*H (2+b) (c 1)+z*H (2+b) (c 2))
    (hit : ∀ i, D.Hit i (c i))
    (fit : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → c i+c j < 2+b →
      Fit b e (D.theta i) (D.theta k) (2+b-c j) (H (2+b) (c k))) : False := by
  apply D.step_six P.R.lift P.R.upper P.R.one (c:=c) _ hit
  · intro i j k hij hik hjk h
    have f := fit i j k hij hik hjk h
    have heq : 2+b-D.Q-2+2*D.theta i = e+2*D.theta i := by rw [P.V]; ring
    let l := ((2+b-c j)*(e+2*D.theta i)-(2+e))/(2*D.theta k)
    refine ⟨l,?_,?_,?_,?_,f.low,f.high,f.size,f.expense⟩
    · linarith only [heq,P.ep,P.R.signs i]
    · linarith only [(P.between k).1,N.xp]
    · rw [heq,P.V]
    · linarith only [(P.between i).2,N.zhi,P.hi]
  · refine ⟨cp,P.R.signs,?_,?_⟩
    · rw [sum_three (m:=0) (n:=1) (k:=2) (by decide) (by decide) (by decide)]
      exact hs
    · rw [sum_three (m:=0) (n:=1) (k:=2) (by decide) (by decide) (by decide),
        P.X0,P.X1,P.X2,P.Q]
      exact hcost

theorem step_eight (P : Data D b e x y z) (ha : 1-b/3 < x) (hw : b-e-2*x < b/3) : False := by
  have N : Near b e x y z := ⟨P.toFacts,ha,hw⟩
  let c := fun i => C e (D.theta i)
  apply P.finish N c (fun i => C_pos P.ep (P.R.signs i))
  · unfold c; rw [P.X0,P.X1,P.X2]
    linarith only [N.lowC le_rfl (P.xy.trans P.yz), N.lowC P.xy P.yz,
      N.lowC (P.xy.trans P.yz) le_rfl,P.hi]
  · unfold c; rw [P.X0,P.X1,P.X2]; exact N.triple_budget
  · intro i
    exact D.single_tail P.R P.V P.ep rfl (by linarith only [(P.between i).2,N.zhi,P.hi])
  · intro i j k hij hik hjk hs
    have hle : c i ≤ 2+b-c j := by linarith only [hs]
    exact main_mix N (P.between i).1 (P.between j).1 (P.between j).2
      (P.between k).1 (P.between k).2 (P.total hij hik hjk) hle

end Data

namespace Model

/-- No normalized model with sorted nonnegative limit coefficients can
have an upper bound below 2 + √3. -/
theorem ordered (hlift : D.CanLift) (hx : 0 ≤ D.theta 0)
    (hxy : D.theta 0 ≤ D.theta 1) (hyz : D.theta 1 ≤ D.theta 2)
    (hb : b*b = 3) (hp : 0 < b) : 2+b ≤ D.rho := by
  by_contra! h
  have signs : ∀ i, 0 ≤ D.theta i := by
    intro i
    rcases cases3 i with hi|hi|hi
    · rw [hi]; exact hx
    · rw [hi]; exact hx.trans hxy
    · rw [hi]; exact (hx.trans hxy).trans hyz
  have R : D.Ready (2+b) := ⟨hlift,h,by linarith only [hp],signs⟩
  have ha := D.alternative 0 hb hp h hx
  have hm : D.theta 0 + D.theta 1 + D.theta 2 ≤ D.Q := by
    have hm0 : 0 ≤ D.mass D.infRow :=
      Finset.sum_nonneg fun _ _ => tsum_nonneg fun _ => abs_nonneg _
    unfold Q
    rw [sum_three (m:=0) (n:=1) (k:=2) (by decide) (by decide) (by decide)]
    linarith only [hm0]
  obtain ⟨blo,bhi⟩ := root_bound hb hp
  have he : 0 < b-D.Q := by
    rcases ha with hr|hw
    · by_cases hc : D.theta 0 ≤ 1-b/3
      · linarith only [hr,hc,blo]
      · linarith only [hr,hm,hxy,hyz,blo]
    · linarith only [hw,hm,hxy,hyz]
  have P : Data D b (b-D.Q) (D.theta 0) (D.theta 1) (D.theta 2) :=
    ⟨⟨hb,blo,bhi,he,by linarith only [D.budget R],hx,hxy,hyz,by linarith only [hm]⟩,
      R,by ring,rfl,rfl,rfl⟩
  rcases le_or_gt (D.theta 0) (1-b/3) with hc|hc
  · apply P.step_seven hc
    rcases ha with hr|hw
    · linarith only [hr]
    · linarith only [hc,hw]
  · apply P.step_eight hc
    rcases ha with hr|hw
    · linarith only [hr,hc]
    · linarith only [hw]

end Model
end MixedTails
end

/-! ## Normalize -/

open Filter Topology
noncomputable section
namespace MixedTails

lemma order_three (f : Idx → ℝ) :
    ∃ i j k : Idx, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ f i ≤ f j ∧ f j ≤ f k := by
  rcases le_total (f 0) (f 1) with a|a
  · rcases le_total (f 1) (f 2) with b|b
    · exact ⟨0,1,2,by decide,by decide,by decide,a,b⟩
    · rcases le_total (f 0) (f 2) with c|c
      · exact ⟨0,2,1,by decide,by decide,by decide,c,b⟩
      · exact ⟨2,0,1,by decide,by decide,by decide,c,a⟩
  · rcases le_total (f 0) (f 2) with b|b
    · exact ⟨1,0,2,by decide,by decide,by decide,a,b⟩
    · rcases le_total (f 1) (f 2) with c|c
      · exact ⟨1,2,0,by decide,by decide,by decide,c,b⟩
      · exact ⟨2,1,0,by decide,by decide,by decide,c,a⟩

lemma sorted_perm (f : Idx → ℝ) :
    ∃ π : Equiv.Perm Idx, f (π 0) ≤ f (π 1) ∧ f (π 1) ≤ f (π 2) := by
  obtain ⟨i,j,k,hij,hik,hjk,ha,hb⟩ := order_three f
  let g : Idx → Idx := fun m => if m = 0 then i else if m = 1 then j else k
  have hg : Function.Injective g := by
    intro m n
    rcases cases3 m with a|a|a <;> rcases cases3 n with b|b|b <;>
      rw [a,b] <;> simp [g,hij,hik,hjk,hij.symm,hik.symm,hjk.symm]
  refine ⟨Equiv.ofBijective g ⟨hg,Finite.surjective_of_injective hg⟩,?_⟩
  change f (g 0) ≤ f (g 1) ∧ f (g 1) ≤ f (g 2)
  exact ⟨ha,hb⟩

namespace Model
variable {X : Type*} [AddCommGroup X] [Module ℝ X] (D : Model Idx X)
  (π : Equiv.Perm Idx)

def orientation (j : Idx) := signR (D.theta (π j))

lemma abs_orientation (j : Idx) : |D.orientation π j| = 1 := abs_signR _

/-- Change coordinates of X, keeping the rows, including the limit row, fixed. -/
def reorder : Model Idx X where
  ev j n := D.orientation π j • D.ev (π j) n
  tail j N := D.orientation π j • D.tail (π j) N
  row := D.row
  infRow := D.infRow
  rho := D.rho
  eval_tail := by
    intro j k N n
    rw [LinearMap.smul_apply,map_smul,smul_eq_mul,smul_eq_mul,D.eval_tail]
    simp only [π.injective.eq_iff]
    by_cases h : j = k ∧ N ≤ n
    · rw [if_pos h,h.1,mul_one]
      unfold orientation signR
      split <;> norm_num
    · simp [h]
  converges := D.converges
  upper := by
    intro f h i
    apply D.upper f _ i
    intro k n
    obtain ⟨j,rfl⟩ := π.surjective k
    simpa only [LinearMap.smul_apply,smul_eq_mul,abs_mul,abs_orientation,one_mul] using h j n
  lower := by
    intro f j n c h
    apply D.lower f (π j) n c
    simpa only [LinearMap.smul_apply,smul_eq_mul,abs_mul,abs_orientation,one_mul] using h

lemma reorder_theta (j : Idx) : (D.reorder π).theta j = |D.theta (π j)| := by
  have ht := (D.tail_limit D.inf_bd (π j)).const_mul (D.orientation π j)
  apply tendsto_nhds_unique ((D.reorder π).tail_limit (D.reorder π).inf_bd j)
  change Tendsto (fun n => D.infRow (D.orientation π j • D.tail (π j) n))
    atTop (𝓝 |D.theta (π j)|)
  simp only [map_smul,smul_eq_mul]
  rw [← signR_mul (D.theta (π j))]
  exact ht

lemma reorder_lift (hl : D.CanLift) : (D.reorder π).CanLift := by
  intro I g hg
  obtain ⟨f,p,hu,hc,hω,hg'⟩ := hl I g hg
  refine ⟨f,fun j => D.orientation π j*p (π j),?_,?_,hω,hg'⟩
  · intro j n
    change |(D.orientation π j • D.ev (π j) n) f| ≤ 1
    rw [LinearMap.smul_apply,smul_eq_mul,abs_mul,abs_orientation,one_mul]
    exact hu _ _
  · intro j
    exact (hc (π j)).const_mul (D.orientation π j)

theorem lower_bound (hl : D.CanLift) : 2+Real.sqrt 3 ≤ D.rho := by
  obtain ⟨σ,ha,hb⟩ := sorted_perm (fun j => |D.theta j|)
  apply ordered (D.reorder_lift σ hl) _ _ _ (Real.mul_self_sqrt (by norm_num)) (by positivity)
  · rw [D.reorder_theta]; exact abs_nonneg _
  · rw [D.reorder_theta,D.reorder_theta]; exact ha
  · rw [D.reorder_theta,D.reorder_theta]; exact hb
end Model

theorem expansive_lower_bound (T : Three →L[ℝ] Seq) (hT : ∀ f, ‖f‖ ≤ ‖T f‖)
    (hs : Function.Surjective T) : 2+Real.sqrt 3 ≤ ‖T‖ :=
  (model3 T hT).lower_bound (lift_three T hT hs)

def distortion {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (T : E ≃L[ℝ] F) :=
  ‖T.toContinuousLinearMap‖ * ‖T.symm.toContinuousLinearMap‖

/-- Pointwise Banach–Mazur lower bound, with no restrictions on signs,
ordering or normalization of the real Banach-space isomorphism. -/
theorem distortion_lower_bound (T : Three ≃L[ℝ] Seq) :
    2+Real.sqrt 3 ≤ distortion T := by
  let a := ‖T.symm.toContinuousLinearMap‖
  let S := a • T.toContinuousLinearMap
  have h0 : 0 ≤ a := norm_nonneg T.symm.toContinuousLinearMap
  have hT : ∀ f, ‖f‖ ≤ a * ‖T f‖ := by
    intro f
    have hh := T.symm.toContinuousLinearMap.le_opNorm (T f)
    change ‖T.symm (T f)‖ ≤ _ at hh
    rwa [T.symm_apply_apply] at hh
  have ha : a ≠ 0 := by
    intro h
    have hf := hT (1 : Three)
    rw [h,zero_mul,norm_one] at hf
    exact not_le_of_gt zero_lt_one hf
  have hS : ∀ f, ‖f‖ ≤ ‖S f‖ := by
    intro f
    change ‖f‖ ≤ ‖a • T f‖
    have he := norm_smul a (T f)
    rw [Real.norm_eq_abs,abs_of_nonneg h0] at he
    exact (hT f).trans he.ge
  have hs : Function.Surjective S := by
    intro g
    refine ⟨T.symm (a⁻¹ • g),?_⟩
    change a • T (T.symm (a⁻¹ • g)) = g
    rw [T.apply_symm_apply,smul_inv_smul₀ ha]
  have h := expansive_lower_bound S hS hs
  unfold S at h
  have he := ContinuousLinearMap.opNorm_smul_le a T.toContinuousLinearMap
  rw [Real.norm_eq_abs,abs_of_nonneg h0,mul_comm a] at he
  exact h.trans he

end MixedTails
end

/-! ## Interval -/

section
open Filter Topology Ordinal
open scoped OnePoint
noncomputable section
namespace MixedTails
namespace Interval
abbrev O := Ordinal.{0}
abbrev W := (Ordinal.omega0 : O)
abbrev K := Set.Icc (1 : O) (W * 3)
abbrev I := OnePoint ℕ
abbrev U := Idx × I

lemma last_end : W+W+W = W*3 := by
  have h : W * (↑(3:ℕ) : O) = W+W+W := by
    change W * (↑(Nat.succ (Nat.succ (Nat.succ 0))) : O) = _
    simp only [Ordinal.natCast_succ,Ordinal.mul_succ,Nat.cast_zero,mul_zero,zero_add]
  simpa only [Nat.cast_ofNat] using h.symm

def block (d : O) : C(I,O) :=
  OnePoint.continuousMapMk
    ⟨fun n : ℕ => d + (↑(n+1) : O),continuous_of_discreteTopology⟩ (d+W) (by
      rw [coclosedCompact_eq_cocompact,cocompact_eq_cofinite,Nat.cofinite_eq_atTop]
      apply tendsto_order.mpr
      constructor
      · intro a ha
        obtain ⟨v,hv,hl⟩ := (Ordinal.lt_add_iff omega0_ne_zero).mp ha
        obtain ⟨m,rfl⟩ := Ordinal.lt_omega0.mp hv
        filter_upwards [eventually_ge_atTop m] with n hn
        exact hl.trans_lt ((add_lt_add_iff_left d).mpr (Nat.cast_lt.mpr (Nat.lt_succ_of_le hn)))
      · intro a ha
        exact Eventually.of_forall fun n => ((add_lt_add_iff_left d).mpr (nat_lt_omega0 (n+1))).trans ha)

lemma block_nat (d : O) (n : ℕ) : block d n = d + (↑(n+1) : O) := rfl
lemma block_end (d : O) : block d ∞ = d+W := rfl

lemma block_range (d : O) (s : I) : d < block d s ∧ block d s ≤ d+W := by
  induction s using OnePoint.rec with
  | infty =>
    rw [block_end]
    exact ⟨lt_add_of_pos_right _ omega0_pos,le_rfl⟩
  | coe n =>
    rw [block_nat]
    exact ⟨lt_add_of_pos_right _ (by simpa only [Nat.cast_zero] using (Nat.cast_lt (α:=O)).mpr (Nat.succ_pos n)),
      (add_lt_add_iff_left d).mpr (nat_lt_omega0 (n+1)) |>.le⟩

lemma block_inj (d : O) : Function.Injective (block d) := by
  intro s t
  induction s using OnePoint.rec with
  | infty =>
    induction t using OnePoint.rec with
    | infty => simp
    | coe n =>
      intro he
      have hh := (add_lt_add_iff_left d).mpr (nat_lt_omega0 (n+1))
      exact (hh.ne' he).elim
  | coe n =>
    induction t using OnePoint.rec with
    | infty =>
      intro he
      have hh := (add_lt_add_iff_left d).mpr (nat_lt_omega0 (n+1))
      exact (hh.ne he).elim
    | coe m =>
      intro he
      rw [block_nat,block_nat] at he
      have h := Nat.cast_injective (R:=O) (add_left_cancel he)
      rw [Nat.succ.inj h]

lemma block_onto {d a : O} (h : d < a) (h' : a ≤ d+W) : ∃ s : I, block d s = a := by
  rcases h'.lt_or_eq with ha|ha
  · have he := Ordinal.add_sub_cancel_of_le h.le
    have hv : a-d < W := (add_lt_add_iff_left d).mp (he.trans_lt ha)
    obtain ⟨m,hm⟩ := Ordinal.lt_omega0.mp hv
    rw [hm] at he
    cases m with
    | zero =>
      rw [Nat.cast_zero,add_zero] at he
      exact (h.ne he).elim
    | succ n => exact ⟨(n:I),he⟩
  · exact ⟨∞,ha.symm⟩

def start (j : Idx) : O := if j = 0 then 0 else if j = 1 then W else W+W
lemma st0 : start 0 = 0 := rfl
lemma st1 : start 1 = W := rfl
lemma st2 : start 2 = W+W := rfl

lemma start_le {i j : Idx} (h : i < j) : start i+W ≤ start j := by
  have h' : W ≤ W+W := (lt_add_of_pos_right W omega0_pos).le
  rcases cases3 i with hi|hi|hi <;> rcases cases3 j with hj|hj|hj <;>
    rw [hi,hj] at h ⊢ <;> first | exact (by revert h; decide) | simp only [st0,st1,st2,zero_add,le_refl,h']

lemma right_le (i : Idx) : start i+W ≤ W*3 := by
  have h1 : W ≤ W+W := (lt_add_of_pos_right W omega0_pos).le
  have h2 : W+W ≤ W+W+W := (lt_add_of_pos_right _ omega0_pos).le
  rw [← last_end]
  rcases cases3 i with hi|hi|hi
  · rw [hi,st0,zero_add]; exact h1.trans h2
  · rw [hi,st1]; exact h2
  · rw [hi,st2]

def join (q : U) : K := ⟨block (start q.1) q.2,by
  obtain ⟨hl,hr⟩ := block_range (start q.1) q.2
  exact ⟨Ordinal.one_le_iff_ne_zero.mpr (ne_of_gt (lt_of_le_of_lt (show (0:O) ≤ _ from bot_le) hl)),
    hr.trans (right_le _)⟩⟩

lemma join_lt (i j : Idx) (s t : I) (h : i < j) :
    block (start i) s < block (start j) t :=
  ((block_range _ _).2.trans (start_le h)).trans_lt (block_range _ _).1

lemma join_inj : Function.Injective join := by
  rintro ⟨i,s⟩ ⟨j,t⟩ h
  have hh : block (start i) s = block (start j) t := congrArg Subtype.val h
  rcases lt_trichotomy i j with hi|hi|hi
  · exact ((join_lt i j s t hi).ne hh).elim
  · subst j; rw [block_inj _ hh]
  · exact ((join_lt j i t s hi).ne' hh).elim

lemma join_surj : Function.Surjective join := by
  rintro ⟨a,hl,hr⟩
  rcases le_or_gt a W with h|h
  · have ha : (0:O) < a := lt_of_lt_of_le zero_lt_one hl
    obtain ⟨s,hs⟩ := block_onto ha (by rw [zero_add]; exact h)
    exact ⟨(0,s),Subtype.ext hs⟩
  rcases le_or_gt a (W+W) with h'|h'
  · obtain ⟨s,hs⟩ := block_onto h h'
    exact ⟨(1,s),Subtype.ext hs⟩
  · rw [← last_end] at hr
    obtain ⟨s,hs⟩ := block_onto h' hr
    exact ⟨(2,s),Subtype.ext hs⟩

def decompose : U ≃ₜ K :=
  Continuous.homeoOfEquivCompactToT2 (f:=Equiv.ofBijective join ⟨join_inj,join_surj⟩) (by
    change Continuous join
    apply Continuous.subtype_mk
    exact continuous_prod_of_discrete_left.mpr fun i => (block (start i)).continuous)

end Interval
end MixedTails
end

/-! ## Distance -/

noncomputable section
namespace MixedTails
open Interval

def readBlocks : C(K,ℝ) ≃ₗᵢ[ℝ] Three where
  toFun f j := ⟨fun s => f (decompose (j,s)),
    f.continuous.comp (decompose.continuous.comp (continuous_const.prodMk continuous_id))⟩
  invFun x := ⟨fun a => x (decompose.symm a).1 (decompose.symm a).2,by
    have hc : Continuous (fun q : U => x q.1 q.2) :=
      continuous_prod_of_discrete_left.mpr fun j => (x j).continuous
    exact hc.comp decompose.symm.continuous⟩
  left_inv := by
    intro f; ext a
    change f (decompose ((decompose.symm a).1,(decompose.symm a).2)) = f a
    rw [Prod.mk.eta,decompose.apply_symm_apply]
  right_inv := by
    intro x; ext j s
    change x (decompose.symm (decompose (j,s))).1 (decompose.symm (decompose (j,s))).2 = x j s
    rw [decompose.symm_apply_apply]
  map_add' := by intro f g; rfl
  map_smul' := by intro k f; rfl
  norm_map' := by
    intro f
    let x : Three := fun j => ⟨fun s => f (decompose (j,s)),
      f.continuous.comp (decompose.continuous.comp (continuous_const.prodMk continuous_id))⟩
    change ‖x‖ = ‖f‖
    apply le_antisymm
    · apply (pi_norm_le_iff_of_nonneg (norm_nonneg f)).mpr
      exact fun j => ((x j).norm_le (norm_nonneg f)).mpr fun s => f.norm_coe_le_norm _
    · apply (f.norm_le (norm_nonneg x)).mpr
      intro a
      obtain ⟨⟨j,s⟩,rfl⟩ := decompose.surjective a
      exact ((x j).norm_coe_le_norm s).trans (norm_le_pi_norm x j)

theorem precompose_le {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (L : E ≃ₗᵢ[ℝ] F) (T : F ≃L[ℝ] G) :
    distortion (L.toContinuousLinearEquiv.trans T) ≤ distortion T := by
  let S := L.toContinuousLinearEquiv.trans T
  have ht : ‖S.toContinuousLinearMap‖ ≤ ‖T.toContinuousLinearMap‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T.toContinuousLinearMap)
    intro f
    change ‖T (L f)‖ ≤ _
    have h := T.toContinuousLinearMap.le_opNorm (L f)
    rwa [L.norm_map] at h
  have hs : ‖S.symm.toContinuousLinearMap‖ ≤ ‖T.symm.toContinuousLinearMap‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T.symm.toContinuousLinearMap)
    intro g
    change ‖L.symm (T.symm g)‖ ≤ _
    rw [L.symm.norm_map]
    exact T.symm.toContinuousLinearMap.le_opNorm g
  exact mul_le_mul ht hs (norm_nonneg S.symm.toContinuousLinearMap) (norm_nonneg T.toContinuousLinearMap)

theorem ordinal_distortion (T : C(Set.Icc (1:Ordinal.{0}) (Ordinal.omega0*3),ℝ) ≃L[ℝ] Seq) :
    2+Real.sqrt 3 ≤ ‖T.toContinuousLinearMap‖*‖T.symm.toContinuousLinearMap‖ :=
  (distortion_lower_bound _).trans (precompose_le readBlocks.symm T)

/-- Multiplicative Banach–Mazur distance with values in [0,∞].
The empty infimum is +∞. -/
def banachMazur (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] : ENNReal :=
  ⨅ T : E ≃L[ℝ] F, ENNReal.ofReal (distortion T)

theorem lower_three : ENNReal.ofReal (2+Real.sqrt 3) ≤ banachMazur Three Seq :=
  le_iInf fun T => ENNReal.ofReal_le_ofReal (distortion_lower_bound T)

theorem lower_ordinal :
    ENNReal.ofReal (2+Real.sqrt 3) ≤
    banachMazur C(Set.Icc (1:Ordinal.{0}) (Ordinal.omega0*3),ℝ) C(OnePoint ℕ,ℝ) :=
  le_iInf fun T => ENNReal.ofReal_le_ofReal (ordinal_distortion T)

end MixedTails
end


end

#print axioms MixedTails.Model.average_of_tails
#print axioms MixedTails.Model.averaged_witness
#print axioms MixedTails.Model.shifted_bound
#print axioms MixedTails.Model.finite_signs
#print axioms MixedTails.Model.lemma_one
#print axioms MixedTails.Data.step_seven
#print axioms MixedTails.Data.step_eight
#print axioms MixedTails.ordinal_distortion
