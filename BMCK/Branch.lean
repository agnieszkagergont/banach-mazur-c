import BMCK.TopUpper
open Filter Topology
open scoped OnePoint ZeroAtInfty
noncomputable section
namespace Forest
set_option linter.unusedSectionVars false

variable {K B : Type*} [TopologicalSpace K] [CompactSpace K] [TopologicalSpace B] [CompactSpace B] [T2Space B]
def Sub (v a : Cc K) := ∀ x, a x = 0 → v x = 0
def Bit (a : Cc K) := ∀ x, a x = 0 ∨ a x = 1

def Apart {J : Type*} (f : J → Cc K) := ∀ i j, i ≠ j → ∀ x, f i x ≠ 0 → f j x = 0

def Depth : ℕ → Cc K → Prop
  | 0, a => Bit a ∧ ∃ x, a x = 1
  | n+1, a => Bit a ∧ ∃ b : ℕ → Cc K, Apart b ∧ ∀ j, Sub (b j) a ∧ Depth n (b j)

lemma Depth.bit {n : ℕ} {a : Cc K} (h : Depth n a) : Bit a := by
  cases n <;> exact h.1

lemma Sub.trans {a b c : Cc K} (hab : Sub a b) (hbc : Sub b c) : Sub a c :=
  fun x h => hab x (hbc x h)

lemma Bit.unit {a : Cc K} (h : Bit a) : ‖a‖ ≤ 1 := by
  apply sup_le zero_le_one
  intro x
  rcases h x with hx|hx <;> simp [hx]

lemma Bit.diff {a b : Cc K} (ha : Bit a) (hb : Bit b) (hs : Sub b a) :
    ‖(2:ℝ) • b - a‖ ≤ 1 := by
  apply sup_le zero_le_one
  intro x
  change |2*b x-a x| ≤ 1
  rcases ha x with hx|hx
  · simp [hx,hs x hx]
  · rcases hb x with hy|hy <;> rw [hx,hy] <;> norm_num

def cell {G : Type*} [TopologicalSpace G] [DiscreteTopology G] [DecidableEq G] (i : G)
    (f : Cc B) : Cc (Up G B) :=
  glue 0 (fun j => if j=i then f else 0) (by
    intro e he
    filter_upwards [eventually_cofinite_ne i] with j hj u
    simpa [hj] using he)

variable {G : Type*} [TopologicalSpace G] [DiscreteTopology G] [DecidableEq G]
@[simp] lemma cell_inf (i : G) (f : Cc B) : cell i f ∞ = 0 := rfl
@[simp] lemma cell_val (i j : G) (f : Cc B) (u : B) :
    cell i f (j,u) = if j=i then f u else 0 := by
  change (if j=i then f else (0:Cc B)) u = _
  split <;> rfl

lemma apart_cells (f : Cc B) : Apart (fun i : G => cell i f) := by
  intro i j h x
  induction x using OnePoint.rec with
  | infty => simp
  | coe p =>
    rcases p with ⟨l,u⟩
    by_cases hi : l=i
    · simp [hi,h]
    · simp [hi]

lemma cell_depth (i : G) {n : ℕ} {a : Cc B} (h : Depth n a) : Depth n (cell i a) := by
  induction n generalizing a with
  | zero =>
    obtain ⟨ha,x,hx⟩ := h
    refine ⟨?_,↑(i,x),by simp [hx]⟩
    intro z
    induction z using OnePoint.rec with
    | infty => simp
    | coe p =>
      rcases p with ⟨j,u⟩
      by_cases hj : j=i
      · simpa [hj] using ha u
      · simp [hj]
  | succ n ih =>
    obtain ⟨ha,b,hb,hc⟩ := h
    refine ⟨?_,fun j => cell i (b j),?_,fun j => ⟨?_,ih (hc j).2⟩⟩
    · intro z
      induction z using OnePoint.rec with
      | infty => simp
      | coe p =>
        rcases p with ⟨j,u⟩
        by_cases hj : j=i
        · simpa [hj] using ha u
        · simp [hj]
    · intro l m hl z
      induction z using OnePoint.rec with
      | infty => simp
      | coe p =>
        rcases p with ⟨j,u⟩
        by_cases hj : j=i
        · simpa [hj] using hb l m hl u
        · simp [hj]
    · intro z
      induction z using OnePoint.rec with
      | infty => simp
      | coe p =>
        rcases p with ⟨k,u⟩
        by_cases hk : k=i
        · simpa [hk] using (hc j).1 u
        · simp [hk]

lemma taller {n : ℕ} (h : Depth n (1:Cc B)) : Depth (n+1) (1:Cc (Up ℕ B)) := by
  refine ⟨fun _ => Or.inr rfl,fun i => cell i 1,apart_cells _,fun i => ⟨?_,cell_depth _ h⟩⟩
  intro x hx
  simp at hx

lemma depthOne : Depth 1 (1:Seq) := by
  let b : ℕ → Seq := fun i => OnePoint.continuousMapMkDiscrete
    (fun j => if j=i then 1 else 0) 0 (by
      refine (tendsto_const_nhds (x:=(0:ℝ))).congr' ?_
      filter_upwards [eventually_cofinite_ne i] with j hj
      simp [hj])
  have val (i j : ℕ) : b i j = if j=i then 1 else 0 := rfl
  have infv (i : ℕ) : b i ∞ = 0 := rfl
  refine ⟨fun _ => Or.inr rfl,b,?_,fun i => ⟨?_,?_,↑i,by simp [val]⟩⟩
  · intro l m hl z
    induction z using OnePoint.rec with
    | infty => simp [infv]
    | coe j =>
      by_cases hj : j=l
      · simp [hj,hl,val]
      · simp [hj,val]
  · intro x hx; simp at hx
  · intro x
    induction x using OnePoint.rec with
    | infty => simp [infv]
    | coe j => by_cases hj : j=i <;> simp [hj,val]

lemma weak {J : Type*} {v : J → Cc K} (ha : Apart v) (hv : ∀ j, ‖v j‖ ≤ 1)
    (L : Cc K →L[ℝ] ℝ) : Summable (fun j => L (v j)) := by
  classical
  rw [← summable_abs_iff]
  apply summable_of_sum_le (c:=‖L‖) (fun _ => abs_nonneg _)
  intro s
  let σ : J → ℝ := fun i => if 0 ≤ L (v i) then 1 else -1
  let g := ∑ i ∈ s, σ i • v i
  have hg : ‖g‖ ≤ 1 := by
    apply sup_le zero_le_one
    intro x
    simp only [g,ContinuousMap.sum_apply,ContinuousMap.smul_apply,smul_eq_mul]
    by_cases h : ∃ i ∈ s, v i x ≠ 0
    · obtain ⟨i,hi,hx⟩ := h
      rw [Finset.sum_eq_single_of_mem i hi (fun j _ hj => by rw [ha i j hj.symm x hx, mul_zero]),abs_mul]
      have hσ : |σ i| = 1 := by unfold σ; split <;> norm_num
      rw [hσ,one_mul]
      exact (pt _ _).trans (hv i)
    · push_neg at h
      rw [Finset.sum_eq_zero (fun i hi => by rw [h i hi, mul_zero]),abs_zero]
      exact zero_le_one
  have hL : L g = ∑ i ∈ s, |L (v i)| := by
    simp only [g,map_sum,map_smul,smul_eq_mul]
    refine Finset.sum_congr rfl ?_
    intro i _
    unfold σ
    split
    · rename_i h; rw [abs_of_nonneg h,one_mul]
    · rename_i h; rw [abs_of_neg (not_le.mp h),neg_one_mul]
  rw [← hL]
  exact (le_abs_self _).trans ((Real.norm_eq_abs _).ge.trans
    ((L.le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg _) hg)))

def On (a : Cc K) (L : Cc K →L[ℝ] ℝ) := ∀ x, Sub x a → L x = 0

lemma count_bad {J : Type*} {v : J → Cc K} (ha : Apart v)
    (L : Cc K →L[ℝ] ℝ) : {i | ¬ On (v i) L}.Countable := by
  classical
  have h (i : J) : ∃ x, Sub x (v i) ∧ ‖x‖ ≤ 1 ∧ (¬ On (v i) L → L x ≠ 0) := by
    by_cases hi : On (v i) L
    · exact ⟨0,fun _ _ => rfl,by simp,fun hn => (hn hi).elim⟩
    unfold On at hi
    push_neg at hi
    obtain ⟨x,hx,hx'⟩ := hi
    have hne : x ≠ 0 := by intro he; simp [he] at hx'
    have hpos := norm_pos_iff.mpr hne
    refine ⟨‖x‖⁻¹ • x,fun z hz => by simp [hx z hz],?_,fun _ => ?_⟩
    · exact (norm_smul (‖x‖⁻¹) x).le.trans (by
        rw [Real.norm_eq_abs,abs_of_pos (by positivity),inv_mul_cancel₀ hpos.ne'])
    · rw [map_smul,smul_eq_mul]; exact mul_ne_zero (inv_ne_zero hpos.ne') hx'
  choose x hs hb hn using h
  have hd : Apart x := fun i j h z hp => hs j z (ha i j h z (fun he => hp (hs i z he)))
  exact (weak hd hb L).countable_support.mono (fun i => hn i)

end Forest
