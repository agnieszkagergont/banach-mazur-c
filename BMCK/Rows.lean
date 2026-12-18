import BMCK.Gain
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
open Filter Topology
open scoped OnePoint ZeroAtInfty
noncomputable section
namespace Forest
set_option linter.unusedSectionVars false

variable {B : Type*} [TopologicalSpace B] [CompactSpace B]
variable {P : Type*} [Fintype P] [TopologicalSpace P] [DiscreteTopology P]
variable {J : Type*} [Fintype J] [Nonempty J] {n : ℕ}

def read (P B : Type*) [Fintype P] [TopologicalSpace P] [DiscreteTopology P]
    [TopologicalSpace B] [CompactSpace B] : Cc (P × B) ≃ₗᵢ[ℝ] (P → Cc B) where
  toFun f i := ⟨fun z => f (i,z),f.continuous.comp (continuous_const.prodMk continuous_id)⟩
  invFun x := ⟨fun p => x p.1 p.2,continuous_prod_of_discrete_left.mpr fun i => (x i).continuous⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' f := by
    let x := fun i : P => (⟨fun z => f (i,z),
      f.continuous.comp (continuous_const.prodMk continuous_id)⟩ : Cc B)
    change ‖x‖ = ‖f‖
    apply le_antisymm
    · exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i =>
        sup_le (norm_nonneg _) fun z => pt f (i,z)
    · exact sup_le (norm_nonneg _) fun p =>
        (pt (x p.1) p.2).trans (norm_le_pi_norm x p.1)

def readMany (n k : ℕ) : Cc (Many n k) ≃ₗᵢ[ℝ] (Fin k → Cc (Ord n)) :=
  (pull (Segments.finite (W^n) k)).trans (read _ _)

def readTarget (k : ℕ) : Cc (Many 1 k) ≃ₗᵢ[ℝ] (Fin k → Seq) :=
  ((pull (Segments.finite (W^1) k)).trans
    (pull ((Homeomorph.refl (Fin k)).prodCongr sequenceHomeo))).trans (read _ _)

section
variable [DecidableEq P]
def slice (i : P) (a : Cc B) : Cc (P × B) :=
  ⟨fun p => if p.1 = i then a p.2 else 0,
    continuous_prod_of_discrete_left.mpr fun j => by
      by_cases hj : j=i
      · simpa [hj] using a.continuous
      · simp [hj,continuous_const]⟩

@[simp] lemma slice_val (i j : P) (a : Cc B) (x : B) :
    slice i a (j,x) = if j=i then a x else 0 := rfl

lemma slice_depth (i : P) {a : Cc B} (d : Depth n a) : Depth n (slice i a) := by
  have hb (u : Cc B) (hu : Bit u) : Bit (slice i u) := by
    rintro ⟨j,x⟩
    by_cases hj : j=i
    · simpa [hj] using hu x
    · simp [hj]
  induction n generalizing a with
  | zero =>
    obtain ⟨ha,x,hx⟩ := d
    exact ⟨hb _ ha,(i,x),by simp [hx]⟩
  | succ n ih =>
    obtain ⟨ha,w,hw,hd⟩ := d
    refine ⟨hb _ ha, fun l => slice i (w l),?_,fun l => ⟨?_,ih (hd l).2⟩⟩
    · rintro l m hlm ⟨j,x⟩
      by_cases hj : j=i
      · simpa [hj] using hw l m hlm x
      · simp [hj]
    · rintro ⟨j,x⟩
      by_cases hj : j=i
      · simpa [hj] using (hd l).1 x
      · simp [hj]
end

def heads : (P → ℝ) →ₗ[ℝ] Cc (P × B) where
  toFun a := ⟨fun p => a p.1,continuous_of_discreteTopology.comp continuous_fst⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable [Nonempty P]
lemma blank {D : Type*} [Fintype D] (h : Fintype.card D < Fintype.card P)
    (L : D → Op (P × B) ℕ) (d : Depth n (1:Cc B)) :
    ∃ f v, Depth n v ∧ ‖f‖ ≤ 1 ∧ (∀ x, v x = 1 → f x = 1) ∧ ∀ j, L j f ∞ = 0 := by
  classical
  let M : (P → ℝ) →ₗ[ℝ] (D → ℝ) :=
    LinearMap.pi fun j =>
      (((ContinuousMap.evalCLM ℝ ∞).comp (L j)).toLinearMap.comp heads)
  have hc : LinearMap.ker M ≠ ⊥ :=
    LinearMap.ker_ne_bot_of_finrank_lt (by rwa [Module.finrank_pi,Module.finrank_pi])
  obtain ⟨x,hx,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hc
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ (fun j => |x j|) Finset.univ_nonempty
  have ha (j) : |x j| ≤ |x i| := hi j (Finset.mem_univ _)
  have hxi : x i ≠ 0 := by
    intro hz
    exact hne (funext fun j => abs_nonpos_iff.mp (by simpa [hz] using ha j))
  let a := (x i)⁻¹ • x
  have hm : M a = 0 := by rw [show a = _ from rfl, map_smul,LinearMap.mem_ker.mp hx,smul_zero]
  refine ⟨heads a,slice i 1,slice_depth i d,?_,?_,fun j => congrFun hm j⟩
  · apply sup_le zero_le_one
    intro p
    change |(x i)⁻¹ * x p.1| ≤ 1
    rw [abs_mul,abs_inv,inv_mul_le_iff₀ (abs_pos.mpr hxi),mul_one]
    exact ha _
  · rintro ⟨j,z⟩ hz
    by_cases hh : j=i
    · subst j
      exact inv_mul_cancel₀ hxi
    · simp [hh] at hz

def coord (T : Cc (P × B) →L[ℝ] (J → Seq)) (j : J) : Op (P × B) ℕ :=
  (ContinuousLinearMap.proj j).comp T

theorem setup (T : Cc (P × B) →L[ℝ] (J → Seq))
    (hl : ∀ x, ‖x‖ ≤ ‖T x‖) (hs : Function.Surjective T) :
    Tests (coord T) ‖T‖ ∧ 1 ≤ ‖T‖ ∧
    ∃ h, ‖h‖ ≤ 1 ∧ ∀ j, 1 ≤ |coord T j h ∞| := by
  have ht : Tests (coord T) ‖T‖ := by
    refine ⟨fun j x hx => ?_,fun x R hr hh => (hl x).trans_lt ((pi_norm_lt_iff hr).mpr hh)⟩
    exact (norm_le_pi_norm (T x) j).trans ((T.le_opNorm _).trans
      (mul_le_of_le_one_right (norm_nonneg _) hx))
  obtain ⟨h,hh⟩ := hs (fun j => 1)
  have hu : ‖h‖ ≤ 1 := (hl _).trans (by rw [hh];exact
    (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ => one_bound)
  have hq (j) : 1 ≤ |coord T j h ∞| := by change 1 ≤ |T h j ∞|; simp [hh]
  let j := Classical.arbitrary J
  exact ⟨ht,(hq j).trans ((pt _ ∞).trans (ht.1 j _ hu)),h,hu,hq⟩
theorem compare (T : Cc (P × B) →L[ℝ] (J → Seq)) (d : Depth (n+1) (1:Cc B))
    (hl : ∀ x, ‖x‖ ≤ ‖T x‖) (hs : Function.Surjective T) (hn : 1 ≤ n) :
    Rval n ≤ ‖T‖ ∧
    (Fintype.card J ≤ Fintype.card P → A n ≤ ‖T‖) ∧
    (Fintype.card J < Fintype.card P → Eval n ≤ ‖T‖) := by
  classical
  obtain ⟨ht,hr,h,hh,hq⟩ := setup T hl hs
  refine ⟨universal ht (slice_depth (Classical.arbitrary P) d) hr hh hq,?_,?_⟩
  · intro hcard
    let L := coord T
    have H (j : J) : ∃ f v, Depth (n+1) v ∧ ‖f‖ ≤ 1 ∧ (∀ x, v x = 1 → f x = 1) ∧
        ∀ l : {l : J // l ≠ j}, L l.val f ∞ = 0 :=
      blank (lt_of_lt_of_le (Fintype.card_subtype_lt (x:=j) (fun h => h rfl)) hcard)
        (fun l => L l.val) d
    choose f v hf using H
    let p (j : J) := |L j (f j) ∞|
    obtain ⟨i,_,hi⟩ := Finset.exists_min_image Finset.univ p Finset.univ_nonempty
    have hm (j) : p i ≤ p j := hi j (Finset.mem_univ _)
    have hz (j) : |L j (f i) ∞| ≤ p i := by
      by_cases hj : j=i
      · subst j; exact le_rfl
      · have hv : L j (f i) ∞ = 0 := (hf i).2.2.2 ⟨j,hj⟩
        rw [hv,abs_zero]
        exact abs_nonneg _
    rcases le_total (p i) 1 with hp|hp
    · exact balanced hn ht (hf i).1 le_rfl hr (y:=fun _ => h) (fun _ => hh) hq
        (hf i).2.1 (hf i).2.2.1 (fun j => (hz j).trans hp)
    · exact balanced hn ht (hf i).1 hp ((pt _ ∞).trans (ht.1 i _ (hf i).2.1))
        (y:=f) (fun j => (hf j).2.1) hm (hf i).2.1 (hf i).2.2.1 hz
  · intro hcard
    obtain ⟨f,v,hv,hf,hz,he⟩ := blank hcard (coord T) d
    exact surplus ht hv hr hh hq hf hz he

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem Upper.copies {t : ℝ} (u : Upper E F t) (ht : 0 ≤ t) :
    Upper (J → E) (J → F) t := by
  obtain ⟨e,he,h⟩ := u
  let p : (J → E) →ₗ[ℝ] (J → F) :=
    { toFun := fun x j => e (x j)
      map_add' := by intro x y;funext j; simp
      map_smul' := by intro a x;funext j; simp }
  refine upperOfLinear p ?_ ?_ ?_
  · intro x
    exact (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j =>
      (he (x j)).trans (mul_le_mul_of_nonneg_left (norm_le_pi_norm x j) ht)
  · intro x
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro j
    have hx := h (e (x j))
    rw [e.symm_apply_apply] at hx
    exact hx.trans (norm_le_pi_norm (p x) j)
  · exact fun y => ⟨fun j => e.symm (y j),funext fun j => e.apply_symm_apply _⟩

theorem Upper.move {E' F' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [NormedAddCommGroup F'] [NormedSpace ℝ F'] {t : ℝ} (u : Upper E F t)
    (i : E' ≃ₗᵢ[ℝ] E) (j : F' ≃ₗᵢ[ℝ] F) : Upper E' F' t := by
  obtain ⟨e,he,hl⟩ := u
  refine ⟨(i.toContinuousLinearEquiv.trans e).trans j.symm.toContinuousLinearEquiv,?_,?_⟩
  · intro x
    change ‖j.symm (e (i x))‖ ≤ _
    rw [LinearIsometryEquiv.norm_map]
    simpa using he (i x)
  · intro y
    change ‖i.symm (e.symm (j y))‖ ≤ _
    rw [LinearIsometryEquiv.norm_map]
    simpa using hl (j y)

theorem oneUpper (hn : 1 ≤ n) : Upper (Cc (Ord (n+1))) Seq (A n) := by
  obtain ⟨⟨c⟩,_⟩ := ordinalModel hn
  exact (c.upper (G:=ℕ) hn).move (pull (ordStep n)) (pull (discreteCongr Nat.pairEquiv).onePointCongr)

theorem diagonal {k : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    Exact (Cc (Many (n+1) k)) (Cc (Many 1 k)) (A n) := by
  haveI : Nonempty (Fin k) := ⟨⟨0,hk⟩⟩
  haveI : Nonempty (Ord (n+1)) :=
    ⟨⟨1,le_rfl,Ordinal.one_le_iff_ne_zero.mpr (Wpos _).ne'⟩⟩
  have h0 := zero_le_one.trans (Apos hn).le
  have u := ((oneUpper hn).copies (J:=Fin k) h0).move (read (Fin k) _) (LinearIsometryEquiv.refl ℝ _)
  have he : Exact (Cc (Fin k × Ord (n+1))) (Fin k → Seq) (A n) := by
    refine exactOfBounds h0 u ?_
    intro T hl hs
    exact (compare T (ordinalModel (Nat.succ_pos n)).2 hl hs hn).2.1 le_rfl
  exact he.move (pull (Segments.finite (W^(n+1)) k)) (readTarget k)
end Forest
end
#print axioms Forest.diagonal
