import BMCK.Splits
open Filter Topology
open scoped OnePoint ZeroAtInfty
noncomputable section
namespace Forest
set_option linter.unusedSectionVars false

structure Coordinates (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (n : ℕ) where
  head : E →ₗ[ℝ] F
  step : E →ₗ[ℝ] (ℕ → ℝ)
  null : ∀ x, Tendsto (step x) cofinite (𝓝 0)
  top : ∀ x, ‖head x‖ ≤ ‖x‖
  diff : ∀ x j, |step x j| ≤ 2*‖x‖
  recover : ∀ x r, 0 ≤ r → (∀ j, |step x j| ≤ r) → ‖x‖ ≤ ‖head x‖ + n*r
  onto : ∀ y d, Tendsto d cofinite (𝓝 0) → ∃ x, head x = y ∧ ∀ j, step x j = d j

variable {B : Type*} [TopologicalSpace B] [CompactSpace B] [T2Space B] {n : ℕ}

lemma diffLe {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (x : Cc X) (s t : X) : |x s - x t| ≤ 2*‖x‖ := by
  linarith [abs_sub (x s) (x t),pt x s,pt x t]

def Chart.full (C : Chart B n) : Coordinates (Cc B) ℝ n where
  head := (ContinuousMap.evalCLM ℝ C.root).toLinearMap
  step := {
    toFun := C.edge
    map_add' := by intro x y;funext i;simp [edge];ring
    map_smul' := by intro a x;funext i;simp [edge];ring }
  null := C.null
  top x := x.norm_coe_le_norm _
  diff x j := diffLe x _ _
  recover x r hr hh := by
    change ‖x‖ ≤ ‖x C.root‖ + n*r
    apply sup_le (by positivity)
    intro z
    rw [Real.norm_eq_abs]
    have h := abs_sub_le (x z) (x C.root) 0
    simp only [sub_zero] at h
    linarith [C.bound x z hr hh]
  onto := C.lift

def Chart.firstRow (C : Chart B n) : Cc (Up ℕ B) →ₗ[ℝ] Seq where
  toFun x := OnePoint.continuousMapMkDiscrete
    (fun i => x (i,C.root)) (x ∞) (by
      apply Metric.tendsto_nhds.mpr
      intro e he
      filter_upwards [tail x he] with i hi
      exact (Real.dist_eq ..).trans_lt (hi _))
  map_add' x y := by ext z;induction z using OnePoint.rec <;> rfl
  map_smul' c x := by ext z;induction z using OnePoint.rec <;> rfl

def Chart.rest (C : Chart B n) : Coordinates (Cc (Up ℕ B)) Seq n where
  head := C.firstRow
  step := {
    toFun := fun x j => C.edge (row x (Nat.unpair j).1) (Nat.unpair j).2
    map_add' := by intro x y;funext i;simp [edge,row];ring
    map_smul' := by intro a x;funext i;simp [edge,row];ring }
  null x := by
    refine (C.raw_null x).comp (cofInj (g:=fun j => ((Nat.unpair j).1,(Nat.unpair j).2+1)) ?_)
    intro i j h
    have f1 := congrArg Prod.fst h
    have f2 := congrArg Prod.snd h
    have e : Nat.unpair i = Nat.unpair j := Prod.ext f1 (Nat.succ.inj f2)
    exact Nat.pairEquiv.symm.injective e
  top x := by
    apply sup_le (norm_nonneg _)
    intro z
    induction z using OnePoint.rec with
    | infty => exact pt x ∞
    | coe i => exact pt x (i,C.root)
  diff x j := diffLe x _ _
  recover x r hr hh := by
    apply sup_le (by positivity)
    intro z
    induction z using OnePoint.rec with
    | infty => exact (pt (C.firstRow x) ∞).trans (le_add_of_nonneg_right (by positivity))
    | coe p =>
      have he := C.bound (row x p.1) p.2 hr (fun j => by
        simpa using (show |C.edge (row x (Nat.unpair (Nat.pair p.1 j)).1)
          (Nat.unpair (Nat.pair p.1 j)).2| ≤ r from hh (Nat.pair p.1 j)))
      have h := abs_sub_le (x p) (x (p.1,C.root)) 0
      simp only [sub_zero] at h
      exact h.trans ((add_le_add he (pt (C.firstRow x) (↑p.1))).trans_eq (add_comm ..))
  onto y d hd := by
    let a (p : ℕ × ℕ) := d (Nat.pair p.1 p.2)
    have ha : Tendsto a cofinite (𝓝 0) := hd.comp (cofInj Nat.pairEquiv.injective)
    choose f hf he using fun i : ℕ => C.lift (y i) (fun j => a (i,j))
      (ha.comp (cofInj (g:=fun j => (i,j)) (by simp [Function.Injective])))
    have ht : ∀ e : ℝ, 0 < e → ∀ᶠ i in cofinite, ∀ z, |f i z - y ∞| < e := by
      intro e hp
      let b := e/((n:ℝ)+1)
      have hb : 0 < b := by unfold b; positivity
      have H := uniform _ (Metric.tendsto_nhds.mp ha b hb)
      simp only [Real.dist_eq,sub_zero] at H
      filter_upwards [H,flatTail y hb] with i hi hy z
      have h := C.bound (f i) z hb.le (fun j => by
        unfold edge;rw [he i j];exact (hi j).le)
      rw [hf] at h
      exact (abs_sub_le _ (y i) _).trans_lt ((add_lt_add_of_le_of_lt h hy).trans_eq
        (by unfold b; field_simp; ring))
    refine ⟨glue (y ∞) f ht,?_,?_⟩
    · ext z
      induction z using OnePoint.rec with
      | infty => rfl
      | coe i => exact hf i
    · intro j
      exact (he _ _).trans (by unfold a;rw [Nat.pair_unpair])

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
lemma finiteRows {P Z : Type*} [Finite P] {x : P × ℕ → Z} {l : Filter Z}
    (h : ∀ i, Tendsto (fun j => x (i,j)) cofinite l) : Tendsto x cofinite l := by
  intro s hs
  exact flatten (fun p => x p ∈ s) (by simp) (fun i => h i hs)

def Coordinates.copies (P : Type*) [Fintype P] [Nonempty P] (D : Coordinates E F n) :
    Coordinates (P → E) (P → F) n := by
  let e := index (P × ℕ)
  refine {
    head := { toFun := fun x i => D.head (x i)
              map_add' := by intro x y;funext i;simp
              map_smul' := by intro a x;funext i;simp }
    step := { toFun := fun x j => D.step (x (e.symm j).1) (e.symm j).2
              map_add' := by intro x y;funext i;simp
              map_smul' := by intro a x;funext i;simp }
    null := fun x => (finiteRows (x:=fun p => D.step (x p.1) p.2) (fun i => D.null (x i))).comp
      (cofInj e.symm.injective)
    top := fun x => (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i =>
      (D.top (x i)).trans (norm_le_pi_norm x i)
    diff := fun x j => (D.diff _ _).trans (mul_le_mul_of_nonneg_left (norm_le_pi_norm x _) (by norm_num))
    recover := ?_
    onto := ?_ }
  · intro x r hr hh
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    apply (D.recover (x i) r hr fun j => ?_).trans
    · exact add_le_add_right (norm_le_pi_norm (fun i => D.head (x i)) i) _
    · simpa using (show |D.step (x (e.symm (e (i,j))).1) (e.symm (e (i,j))).2| ≤ r from hh (e (i,j)))
  · intro y d hd
    choose x hx hv using fun i => D.onto (y i) (fun j => d (e (i,j)))
      (hd.comp (cofInj (g:=fun j => e (i,j)) (by simp [Function.Injective])))
    refine ⟨x,funext hx,fun j => ?_⟩
    exact (hv _ _).trans (by simp)
end Forest
end
