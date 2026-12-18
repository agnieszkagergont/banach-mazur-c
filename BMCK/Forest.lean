import BMCK.Audit
import Mathlib.Topology.ContinuousMap.ZeroAtInfty
import Mathlib.Tactic.LinearCombination

open Filter Topology
open scoped OnePoint ZeroAtInfty
noncomputable section
namespace Forest

abbrev Cc (B : Type*) [TopologicalSpace B] := C(B, ℝ)
abbrev Up (G B : Type*) := OnePoint (G × B)
abbrev Grid (G : Type*) := OnePoint (G × ℕ)
abbrev Seq := Cc (OnePoint ℕ)

variable {G B : Type*} [TopologicalSpace G] [DiscreteTopology G]
variable [TopologicalSpace B] [CompactSpace B] [T2Space B]

lemma pt {K : Type*} [TopologicalSpace K] [CompactSpace K] (f : Cc K) (x : K) :
    |f x| ≤ ‖f‖ := by simpa only [Real.norm_eq_abs] using f.norm_coe_le_norm x

lemma sup_le {K : Type*} [TopologicalSpace K] [CompactSpace K] {f : Cc K} {r : ℝ}
    (hr : 0 ≤ r) (h : ∀ x, |f x| ≤ r) : ‖f‖ ≤ r :=
  (f.norm_le hr).mpr (by simpa only [Real.norm_eq_abs] using h)

def row (x : Cc (Up G B)) (i : G) : Cc B :=
  ⟨fun z => x (i,z), x.continuous.comp (OnePoint.continuous_coe.comp
    (continuous_const.prodMk continuous_id))⟩

omit [CompactSpace B] in
lemma tail (x : Cc (Up G B)) {e : ℝ} (he : 0 < e) :
    ∀ᶠ i : G in cofinite, ∀ z : B, |x (i,z) - x ∞| < e := by
  have ht := ((OnePoint.continuous_iff _).mp x.continuous).1
  rw [coclosedCompact_eq_cocompact] at ht
  obtain ⟨s,hs,hh⟩ := mem_cocompact.mp (Metric.tendsto_nhds.mp ht e he)
  filter_upwards [(hs.image continuous_fst).finite_of_discrete.eventually_cofinite_nmem] with i hi z
  simpa only [Real.dist_eq] using hh (show (i,z) ∈ sᶜ from
    fun h => hi ⟨(i,z),h,rfl⟩)

def glue (r : ℝ) (f : G → Cc B)
    (ht : ∀ e : ℝ, 0 < e → ∀ᶠ i in cofinite, ∀ z, |f i z - r| < e) : Cc (Up G B) :=
  OnePoint.continuousMapMk
    ⟨fun p : G × B => f p.1 p.2, continuous_prod_of_discrete_left.mpr fun i => (f i).continuous⟩
    r (by
      rw [coclosedCompact_eq_cocompact]
      apply Metric.tendsto_nhds.mpr
      intro e he
      let S := {i | ¬ ∀ z, |f i z - r| < e}
      have hs : S.Finite := eventually_cofinite.mp (ht e he)
      apply mem_cocompact.mpr
      refine ⟨S ×ˢ Set.univ,hs.isCompact.prod isCompact_univ,?_⟩
      rintro ⟨i,z⟩ hi
      have hh : ∀ z, |f i z - r| < e := by
        by_contra hn
        exact hi ⟨hn,Set.mem_univ _⟩
      exact (Real.dist_eq _ _).trans_lt (hh z))

lemma flatTail {I : Type*} [TopologicalSpace I] [DiscreteTopology I]
    (x : Cc (OnePoint I)) {e : ℝ} (he : 0 < e) :
    ∀ᶠ i : I in cofinite, |x i-x ∞| < e := by
  simpa only [Real.dist_eq] using Metric.tendsto_nhds.mp
    ((OnePoint.continuous_iff_from_discrete _).mp x.continuous) e he

lemma uniform {I J : Type*} (P : I × J → Prop) (h : ∀ᶠ p in cofinite, P p) :
    ∀ᶠ i in cofinite, ∀ j, P (i,j) := by
  filter_upwards [((eventually_cofinite.mp h).image Prod.fst).eventually_cofinite_nmem] with i hi j
  by_contra hn
  exact hi ⟨(i,j),hn,rfl⟩

lemma flatten {I J : Type*} (P : I × J → Prop) (h : ∀ᶠ i in cofinite, ∀ j, P (i,j))
    (h' : ∀ i, ∀ᶠ j in cofinite, P (i,j)) : ∀ᶠ p in cofinite, P p := by
  have hh := (eventually_cofinite.mp h).biUnion (t:=fun i => Prod.mk i '' {j | ¬ P (i,j)})
    (fun i _ => (eventually_cofinite.mp (h' i)).image _)
  filter_upwards [hh.eventually_cofinite_nmem] with p hp
  by_contra hn
  exact hp (Set.mem_biUnion (show p.1 ∈ {i | ¬ ∀ j, P (i,j)} from fun hh => hn (hh p.2))
    ⟨p.2,hn,rfl⟩)

lemma cofInj {I J : Type*} {g : I → J} (hg : Function.Injective g) :
    Tendsto g cofinite cofinite := by
  intro s hs
  exact Set.Finite.preimage (f:=g) hg.injOn (show sᶜ.Finite from hs)

lemma flatRow {I : Type*} {f : I × ℕ → ℝ} {a : ℝ} (ht : Tendsto f cofinite (𝓝 a)) (i : I) :
    Tendsto (fun n : ℕ => f (i,n+1)) cofinite (𝓝 a) :=
  ht.comp (cofInj (g:=fun n : ℕ => (i,n+1)) (by simp [Function.Injective]))

/-- An edge description includes all boundary conditions and a pointwise path estimate. -/
structure Chart (K : Type*) [TopologicalSpace K] [CompactSpace K] (n : ℕ) where
  root : K
  src : ℕ → K
  dst : ℕ → K
  null : ∀ f : Cc K, Tendsto (fun j => f (dst j) - f (src j)) cofinite (𝓝 0)
  lift : ∀ (r : ℝ) (d : ℕ → ℝ), Tendsto d cofinite (𝓝 0) →
    ∃ f : Cc K, f root = r ∧ ∀ j, f (dst j) - f (src j) = d j
  path : ∀ (f : Cc K) (v R : ℝ), 0 ≤ R →
    (∀ j, |f (dst j) - f (src j) - v| ≤ R) →
    ∀ x, ∃ l : ℝ, 0 ≤ l ∧ l ≤ n ∧ |f x - f root - l*v| ≤ l*R

namespace Chart

def first : Chart (OnePoint ℕ) 1 where
  root := ∞
  src := fun _ => ∞
  dst := fun n => n
  null f := by
    simpa using (((OnePoint.continuous_iff_from_discrete _).mp f.continuous).sub
      (tendsto_const_nhds (x:=f ∞)))
  lift r d hd := by
    refine ⟨OnePoint.continuousMapMkDiscrete (fun j => r+d j) r (by
      simpa using (tendsto_const_nhds (x:=r)).add hd), rfl, ?_⟩
    intro j
    change r+d j-r=d j
    ring
  path f v R _ hh x := by
    induction x using OnePoint.rec with
    | infty => exact ⟨0,le_rfl,by simp,by simp⟩
    | coe j => exact ⟨1,by norm_num,by simp,by simpa using hh j⟩

variable {n : ℕ} (C : Chart B n)
def edge (f : Cc B) (j : ℕ) := f (C.dst j) - f (C.src j)
omit [T2Space B] in
lemma bound (f : Cc B) (x : B) {r : ℝ} (hr : 0 ≤ r) (h : ∀ j, |C.edge f j| ≤ r) :
    |f x - f C.root| ≤ n*r := by
  obtain ⟨l,_,hl,hx⟩ := C.path f 0 r hr (by simpa [edge] using h) x
  simpa using hx.trans (mul_le_mul_of_nonneg_right hl hr)

def raw (x : Cc (Up G B)) (p : G × ℕ) : ℝ :=
  match p.2 with
  | 0 => x (p.1,C.root)-x ∞
  | j+1 => C.edge (row x p.1) j

lemma raw_null (x : Cc (Up G B)) : Tendsto (C.raw x) cofinite (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro e he
  simp only [Real.dist_eq,sub_zero]
  apply flatten
  · filter_upwards [tail x (show 0 < e/2 by linarith)] with i hi j
    cases j with
    | zero => exact (hi C.root).trans (by linarith)
    | succ j =>
      change |x (i,C.dst j)-x (i,C.src j)| < e
      exact abs_lt.mpr (by constructor <;> linarith [(abs_lt.mp (hi (C.dst j))).1,
        (abs_lt.mp (hi (C.dst j))).2,(abs_lt.mp (hi (C.src j))).1,(abs_lt.mp (hi (C.src j))).2])
  · intro i
    rw [Nat.cofinite_eq_atTop]
    have h := Metric.tendsto_nhds.mp (C.null (row x i)) e he
    rw [Nat.cofinite_eq_atTop] at h
    obtain ⟨N,hN⟩ := eventually_atTop.mp h
    filter_upwards [eventually_ge_atTop (N+1)] with j hj
    cases j with
    | zero => omega
    | succ j => simpa [raw,edge,Real.dist_eq] using hN j (by omega)
end Chart
end Forest
namespace Forest.Chart
variable {G B : Type*} [TopologicalSpace G] [DiscreteTopology G]
variable [TopologicalSpace B] [CompactSpace B] [T2Space B] {n : ℕ} (C : Chart B n)

lemma realize (r : ℝ) (d : G × ℕ → ℝ) (hd : Tendsto d cofinite (𝓝 0)) :
    ∃ x : Cc (Up G B), x ∞ = r ∧ ∀ p, C.raw x p = d p := by
  choose f hf he using fun i => C.lift (r+d (i,0)) (fun j => d (i,j+1)) (flatRow hd i)
  have ht : ∀ e : ℝ, 0 < e → ∀ᶠ i in cofinite, ∀ z, |f i z - r| < e := by
    intro e hp
    let a := e/((n:ℝ)+1)
    have ha : 0 < a := by unfold a; positivity
    have H := uniform _ (Metric.tendsto_nhds.mp hd a ha)
    simp only [Real.dist_eq,sub_zero] at H
    filter_upwards [H] with i hi z
    have hb := C.bound (f i) z ha.le (fun j => by
      unfold edge
      rw [he i j]
      exact (hi (j+1)).le)
    have h0 : |f i C.root-r| < a := by rw [hf,add_sub_cancel_left]; exact hi 0
    exact (abs_sub_le _ (f i C.root) _).trans_lt ((add_lt_add_of_le_of_lt hb h0).trans_eq
      (by unfold a; field_simp; ring))
  refine ⟨glue r f ht,rfl,?_⟩
  rintro ⟨i,_|j⟩
  · change f i C.root - r = _
    rw [hf,add_sub_cancel_left]
  · exact he i j

def parent (p : G × ℕ) : Up G B :=
  match p.2 with
  | 0 => ∞
  | j+1 => ↑(p.1, C.src j)

def child (p : G × ℕ) : Up G B :=
  match p.2 with
  | 0 => ↑(p.1,C.root)
  | j+1 => ↑(p.1,C.dst j)

omit [T2Space B] [DiscreteTopology G] in
lemma raw_eq (x : Cc (Up G B)) (p : G × ℕ) :
    x (C.child p) - x (C.parent p) = C.raw x p := by
  rcases p with ⟨i,_|j⟩ <;> rfl

def step : Chart (Up ℕ B) (n+1) where
  root := ∞
  src := fun j => C.parent (Nat.pairEquiv.symm j)
  dst := fun j => C.child (Nat.pairEquiv.symm j)
  null f := by
    simp_rw [C.raw_eq]
    exact (C.raw_null f).comp (cofInj Nat.pairEquiv.symm.injective)
  lift r d hd := by
    obtain ⟨x,hx,h⟩ := C.realize r (fun p => d (Nat.pairEquiv p))
      (hd.comp (cofInj Nat.pairEquiv.injective))
    exact ⟨x,hx,fun j => by rw [C.raw_eq,h,Nat.pairEquiv.apply_symm_apply]⟩
  path f v R hr h x := by
    have hp (p : ℕ × ℕ) : |C.raw f p - v| ≤ R := by
      simpa only [Equiv.symm_apply_apply, C.raw_eq] using h (Nat.pairEquiv p)
    induction x using OnePoint.rec with
    | infty => exact ⟨0,le_rfl,by positivity,by simp⟩
    | coe p =>
      obtain ⟨l,h0,hl,hx⟩ := C.path (row f p.1) v R hr (fun j => hp (p.1,j+1)) p.2
      change |f (p.1,p.2) - f (p.1,C.root) - l*v| ≤ _ at hx
      have hy : |f (p.1,C.root) - f ∞ - v| ≤ R := hp (p.1,0)
      refine ⟨l+1,by linarith,by push_cast; linarith,?_⟩
      change |f (p.1,p.2)- f ∞ - (l+1)*v| ≤ _
      rw [show f (p.1,p.2)- f ∞ - (l+1)*v =
        (f (p.1,p.2)-f (p.1,C.root)-l*v) + (f (p.1,C.root)-f ∞-v) by ring,add_mul,one_mul]
      exact (abs_add_le ..).trans (add_le_add hx hy)
end Forest.Chart

namespace Forest
open MixedTails
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

def Exact (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (t : ℝ) :=
  IsLeast (Set.range (fun T : E ≃L[ℝ] F =>
    ‖T.toContinuousLinearMap‖ * ‖T.symm.toContinuousLinearMap‖)) t
def Upper (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (t : ℝ) :=
  ∃ T : E ≃L[ℝ] F, (∀ x, ‖T x‖ ≤ t*‖x‖) ∧ (∀ y, ‖T.symm y‖ ≤ ‖y‖)

theorem upperOfLinear (T : E →ₗ[ℝ] F) {t : ℝ} (h : ∀ x, ‖T x‖ ≤ t*‖x‖)
    (lo : ∀ x, ‖x‖ ≤ ‖T x‖) (onto : Function.Surjective T) : Upper E F t := by
  have hi : Function.Injective T := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    apply norm_le_zero_iff.mp
    simpa [hx] using lo x
  let e := LinearEquiv.ofBijective T ⟨hi,onto⟩
  have hl (y : F) : ‖e.symm y‖ ≤ ‖y‖ := by
    simpa only [e.apply_symm_apply] using (show ‖e.symm y‖ ≤ ‖e (e.symm y)‖ from lo (e.symm y))
  exact ⟨e.toContinuousLinearEquivOfBounds t 1 h (by simpa using hl),h,hl⟩

theorem exactOfBounds [Nontrivial E] {t : ℝ} (ht : 0 ≤ t) (u : Upper E F t)
    (h : ∀ T : E →L[ℝ] F, (∀ f, ‖f‖ ≤ ‖T f‖) → Function.Surjective T → t ≤ ‖T‖) :
    Exact E F t := by
  have lo (T : E ≃L[ℝ] F) : t ≤ distortion T := by
    let a := ‖T.symm.toContinuousLinearMap‖
    let S := a • T.toContinuousLinearMap
    have h0 : 0 ≤ a := norm_nonneg _
    have hT (f : E) : ‖f‖ ≤ a * ‖T f‖ := by
      have hh := T.symm.toContinuousLinearMap.le_opNorm (T f)
      change ‖T.symm (T f)‖ ≤ _ at hh
      rwa [T.symm_apply_apply] at hh
    have ha : a ≠ 0 := by
      intro hz
      obtain ⟨x,hx⟩ := exists_ne (0:E)
      exact (norm_pos_iff.mpr hx).not_le (by simpa [hz] using hT x)
    have hS (f : E) : ‖f‖ ≤ ‖S f‖ := by
      change ‖f‖ ≤ ‖a • T f‖
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg h0]
      exact hT f
    have hs : Function.Surjective S := by
      intro g
      refine ⟨T.symm (a⁻¹ • g),?_⟩
      change a • T (T.symm (a⁻¹ • g)) = g
      rw [T.apply_symm_apply,smul_inv_smul₀ ha]
    have he := ContinuousLinearMap.opNorm_smul_le a T.toContinuousLinearMap
    rw [Real.norm_eq_abs,abs_of_nonneg h0,mul_comm a] at he
    exact (h S hS hs).trans he
  obtain ⟨T,hT,hS⟩ := u
  have h1 := T.toContinuousLinearMap.opNorm_le_bound ht hT
  have h2 := T.symm.toContinuousLinearMap.opNorm_le_bound zero_le_one
    (by simpa using hS)
  refine ⟨⟨T,le_antisymm ?_ (lo T)⟩,?_⟩
  · exact (mul_le_mul h1 h2 (norm_nonneg _) ht).trans_eq (mul_one _)
  · rintro _ ⟨U,rfl⟩
    exact lo U
end Forest
