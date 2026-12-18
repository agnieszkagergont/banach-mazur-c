import BMCK.BlockTheorem
open Filter Topology
open scoped OnePoint ZeroAtInfty
noncomputable section
namespace Forest
set_option linter.unusedSectionVars false

open Ordinal
abbrev O := Ordinal.{0}
abbrev W : O := Ordinal.omega0
abbrev I (a : O) := Set.Icc (1 : O) a
abbrev Ord (n : ℕ) := I (W ^ n)
abbrev Many (n k : ℕ) := I (W ^ n * (k : O))

namespace Segments
variable {b : O}

def block (i : ℕ) (s : I b) : O := b * (i : O) + s.val

lemma bounds (i : ℕ) (s : I b) :
    b * (i:O) < block i s ∧ block i s ≤ b * ((i+1 : ℕ) : O) := by
  constructor
  · have hh := (add_lt_add_iff_left (b * (i:O))).mpr (lt_of_lt_of_le zero_lt_one s.property.1)
    rw [add_zero] at hh
    exact hh
  · rw [Ordinal.natCast_succ,Ordinal.mul_succ]
    exact (add_le_add_iff_left _).mpr s.property.2

lemma inc {i j : ℕ} (h : i ≤ j) : b * (i:O) ≤ b * (j:O) :=
  mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h) (Ordinal.zero_le b)

lemma block_lt {i j : ℕ} (s t : I b) (h : i < j) : block i s < block j t :=
  ((bounds i s).2.trans (inc h)).trans_lt (bounds j t).1

lemma injective : Function.Injective (fun p : ℕ × I b => block p.1 p.2) := by
  rintro ⟨i,s⟩ ⟨j,t⟩ (h : block i s = block j t)
  rcases lt_trichotomy i j with hi|hi|hi
  · exact ((block_lt s t hi).ne h).elim
  · subst j
    rw [show s=t from Subtype.ext ((add_left_cancel_iff).mp h)]
  · exact ((block_lt t s hi).ne' h).elim

lemma onto (k : ℕ) {a : O} (ha : 0 < a) (h : a ≤ b*(k : O)) :
    ∃ i : ℕ, i < k ∧ ∃ s : I b, block i s = a := by
  induction k with
  | zero =>
    rw [Nat.cast_zero,mul_zero] at h
    exact (not_lt_of_ge h ha).elim
  | succ k ih =>
    rcases le_or_gt a (b * (k : O)) with h'|h'
    · obtain ⟨i,hi,hs⟩ := ih h'
      exact ⟨i,Nat.lt_succ_of_lt hi,hs⟩
    · have he := Ordinal.add_sub_cancel_of_le h'.le
      rw [Ordinal.natCast_succ,Ordinal.mul_succ] at h
      refine ⟨k,Nat.lt_succ_self k,⟨a-b*k,?_,?_⟩,he⟩
      · apply Ordinal.one_le_iff_ne_zero.mpr
        intro hz
        rw [hz,add_zero] at he
        exact h'.ne he
      · exact (add_le_add_iff_left _).mp (he.trans_le h)

lemma cont (i : ℕ) : Continuous (block (b:=b) i) :=
  ((Ordinal.isNormal_iff_strictMono_and_continuous _).mp
    (Ordinal.isNormal_add_right (b * (i:O)))).2.comp continuous_subtype_val

lemma lower (i : ℕ) (s : I b) : 1 ≤ block i s :=
  Ordinal.one_le_iff_ne_zero.mpr (ne_of_gt ((Ordinal.zero_le _).trans_lt (bounds i s).1))

def finite (b : O) (k : ℕ) : Fin k × I b ≃ₜ I (b*(k:O)) := by
  let f : Fin k × I b → I (b*(k:O)) := fun p =>
    ⟨block p.1.val p.2,lower _ _,(bounds _ _).2.trans (inc p.1.isLt)⟩
  have hi : Function.Injective f := by
    rintro ⟨i,s⟩ ⟨j,t⟩ h
    have hh : (i.val,s) = (j.val,t) := injective (congrArg Subtype.val h)
    exact Prod.ext (Fin.ext (congrArg Prod.fst hh)) (show s=t from congrArg Prod.snd hh)
  have ho : Function.Surjective f := by
    rintro ⟨a,hl,hr⟩
    obtain ⟨i,hi,s,hs⟩ := onto k (zero_lt_one.trans_le hl) hr
    exact ⟨(⟨i,hi⟩,s),Subtype.ext hs⟩
  apply Continuous.homeoOfEquivCompactToT2 (f:=Equiv.ofBijective f ⟨hi,ho⟩)
  change Continuous f
  apply Continuous.subtype_mk
  exact continuous_prod_of_discrete_left.mpr fun i => cont i.val

lemma below (hb : 0 < b) (i : ℕ) (s : I b) : block i s < b * W :=
  (bounds _ _).2.trans_lt (Ordinal.mul_lt_mul_of_pos_left (nat_lt_omega0 _) hb)

lemma cofinal {a : O} (ha : a < b*W) : ∃ k : ℕ, a < b * (k:O) := by
  obtain ⟨d,hd,h⟩ := (Ordinal.lt_mul_of_limit Ordinal.isLimit_omega0).mp ha
  obtain ⟨k,rfl⟩ := Ordinal.lt_omega0.mp hd
  exact ⟨k,h⟩

def sweep (b : O) : C(Up ℕ (I b),O) :=
  OnePoint.continuousMapMk
    ⟨fun p : ℕ × I b => block p.1 p.2, continuous_prod_of_discrete_left.mpr cont⟩
    (b*W) (by
      rw [coclosedCompact_eq_cocompact]
      apply tendsto_order.mpr
      constructor
      · intro a ha
        obtain ⟨k,hk⟩ := cofinal ha
        apply mem_cocompact.mpr
        refine ⟨Set.Iio k ×ˢ Set.univ,(Set.finite_Iio k).isCompact.prod isCompact_univ,?_⟩
        rintro ⟨i,s⟩ hi
        have h : k ≤ i := le_of_not_gt (fun h => hi ⟨h,Set.mem_univ _⟩)
        exact (hk.trans_le (inc h)).trans (bounds i s).1
      · intro a ha
        exact Eventually.of_forall fun p => ((bounds p.1 p.2).2.trans
          (mul_le_mul_of_nonneg_left (nat_lt_omega0 _).le (Ordinal.zero_le _))).trans_lt ha)

def infinite (hb : 0 < b) : Up ℕ (I b) ≃ₜ I (b*W) := by
  let f : Up ℕ (I b) → I (b*W) := fun p => ⟨sweep b p,by
    induction p using OnePoint.rec with
    | infty => exact ⟨Ordinal.one_le_iff_ne_zero.mpr (ne_of_gt (mul_pos hb omega0_pos)),le_rfl⟩
    | coe p => exact ⟨lower _ _,(below hb _ _).le⟩⟩
  have hi : Function.Injective f := by
    intro x y h
    have e : sweep b x = sweep b y := congrArg Subtype.val h
    induction x using OnePoint.rec <;> induction y using OnePoint.rec
    · rfl
    · exact ((below hb _ _).ne' e).elim
    · exact ((below hb _ _).ne e).elim
    · rename_i p q
      exact congrArg OnePoint.some (injective (a₁:=p) (a₂:=q) e)
  have ho : Function.Surjective f := by
    rintro ⟨a,hl,hr⟩
    rcases hr.lt_or_eq with hh|hh
    · obtain ⟨k,hk⟩ := cofinal hh
      obtain ⟨i,_,s,hs⟩ := onto k (zero_lt_one.trans_le hl) hk.le
      exact ⟨↑(i,s),Subtype.ext hs⟩
    · exact ⟨∞,Subtype.ext hh.symm⟩
  apply Continuous.homeoOfEquivCompactToT2 (f:=Equiv.ofBijective f ⟨hi,ho⟩)
  exact (sweep b).continuous.subtype_mk _

end Segments
lemma Wpos (n : ℕ) : 0 < W ^ n := by
  induction n with
  | zero => rw [pow_zero]; exact zero_lt_one
  | succ n ih => rw [pow_succ]; exact mul_pos ih Ordinal.omega0_pos

def ordStep (n : ℕ) : Up ℕ (Ord n) ≃ₜ Ord (n+1) := by
  unfold Ord
  rw [pow_succ]
  exact Segments.infinite (Wpos n)

def sequenceHomeo : OnePoint ℕ ≃ₜ Ord 1 := by
  unfold Ord
  rw [pow_one]
  let g := MixedTails.Interval.block 0
  let f : OnePoint ℕ → I W := fun x => ⟨g x,by
    obtain ⟨hl,hr⟩ := MixedTails.Interval.block_range 0 x
    rw [zero_add] at hr
    exact ⟨Ordinal.one_le_iff_ne_zero.mpr hl.ne',hr⟩⟩
  have hi : Function.Injective f := by
    intro x y h
    exact MixedTails.Interval.block_inj 0 (congrArg Subtype.val h)
  have ho : Function.Surjective f := by
    rintro ⟨a,hl,hr⟩
    obtain ⟨s,hs⟩ := MixedTails.Interval.block_onto
      (zero_lt_one.trans_le hl) (by rw [zero_add]; exact hr)
    exact ⟨s,Subtype.ext hs⟩
  apply Continuous.homeoOfEquivCompactToT2 (f:=Equiv.ofBijective f ⟨hi,ho⟩)
  exact g.continuous.subtype_mk _

def discreteCongr {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [DiscreteTopology X] [DiscreteTopology Y] (e : X ≃ Y) : X ≃ₜ Y :=
  ⟨e,continuous_of_discreteTopology,continuous_of_discreteTopology⟩

section
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace X] [CompactSpace Y]

def pull (h : X ≃ₜ Y) : Cc Y ≃ₗᵢ[ℝ] Cc X where
  toFun f := ⟨fun x => f (h x),f.continuous.comp h.continuous⟩
  invFun f := ⟨fun x => f (h.symm x),f.continuous.comp h.symm.continuous⟩
  left_inv f := by ext x; exact congrArg f (h.apply_symm_apply x)
  right_inv f := by ext x; exact congrArg f (h.symm_apply_apply x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' f := by
    apply le_antisymm (sup_le (norm_nonneg _) (fun x => pt f (h x)))
    apply sup_le (norm_nonneg _)
    intro y
    obtain ⟨x,rfl⟩ := h.surjective y
    exact pt (⟨fun z => f (h z),f.continuous.comp h.continuous⟩ : Cc X) x

@[simp] lemma pull_apply (h : X ≃ₜ Y) (f : Cc Y) (x : X) : pull h f x = f (h x) := rfl

def Chart.transport {n : ℕ} (C : Chart X n) (h : X ≃ₜ Y) : Chart Y n where
  root := h C.root
  src := fun j => h (C.src j)
  dst := fun j => h (C.dst j)
  null f := C.null (pull h f)
  lift r d hd := by
    obtain ⟨f,hr,hf⟩ := C.lift r d hd
    exact ⟨pull h.symm f,by simp [hr],fun j => by simp [hf]⟩
  path f v R hr he y := by
    obtain ⟨x,rfl⟩ := h.surjective y
    exact C.path (pull h f) v R hr he x

lemma Depth.transport {n : ℕ} {a : Cc X} (hd : Depth n a) (h : X ≃ₜ Y) :
    Depth n (pull h.symm a) := by
  induction n generalizing a with
  | zero =>
    obtain ⟨ha,x,hx⟩ := hd
    exact ⟨fun y => ha (h.symm y),h x,by simp [hx]⟩
  | succ n ih =>
    obtain ⟨ha,b,hb,hc⟩ := hd
    exact ⟨fun y => ha (h.symm y),fun j => pull h.symm (b j),
      fun i j hij y => hb i j hij (h.symm y),
      fun j => ⟨fun y => (hc j).1 (h.symm y),ih (hc j).2⟩⟩
end

theorem ordinalModel {n : ℕ} (hn : 1 ≤ n) :
    Nonempty (Chart (Ord n) n) ∧ Depth n (1:Cc (Ord n)) := by
  induction n, hn using Nat.le_induction with
  | base => exact ⟨⟨Chart.first.transport sequenceHomeo⟩,depthOne.transport sequenceHomeo⟩
  | succ n hn ih =>
    obtain ⟨⟨c⟩,hd⟩ := ih
    exact ⟨⟨c.step.transport (ordStep n)⟩,(taller hd).transport (ordStep n)⟩

def gridToOrd : Grid ℕ ≃ₜ Ord 1 :=
  (discreteCongr Nat.pairEquiv).onePointCongr.trans sequenceHomeo

theorem ordinalExact {n : ℕ} (hn : 1 ≤ n) :
    Exact (Cc (Ord (n+1))) (Cc (Ord 1)) (A n) := by
  obtain ⟨⟨c⟩,hd⟩ := ordinalModel hn
  exact (compactExact (G:=ℕ) hn c hd).move (pull (ordStep n)) (pull gridToOrd)

end Forest
end
#print axioms Forest.ordinalExact
