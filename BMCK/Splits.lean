import BMCK.Bounds
open Filter Topology
open scoped OnePoint ZeroAtInfty
noncomputable section
namespace Forest
set_option linter.unusedSectionVars false

def index (X : Type*) [Countable X] [Infinite X] : X ≃ ℕ := by
  letI := Encodable.ofCountable X
  letI := Denumerable.ofEncodableOfInfinite X
  exact Denumerable.eqv X

def pairIso {E F E' F' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [NormedAddCommGroup F'] [NormedSpace ℝ F'] (i : E ≃ₗᵢ[ℝ] E') (j : F ≃ₗᵢ[ℝ] F') :
    (E × F) ≃ₗᵢ[ℝ] (E' × F') where
  toLinearEquiv := i.toLinearEquiv.prodCongr j.toLinearEquiv
  norm_map' x := by
    change max ‖i x.1‖ ‖j x.2‖ = max ‖x.1‖ ‖x.2‖
    simp

def flipIso (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] : (E × F) ≃ₗᵢ[ℝ] (F × E) where
  toLinearEquiv := LinearEquiv.prodComm ℝ E F
  norm_map' _ := max_comm .. 

def splitC (X Y : Type*) [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Y] [CompactSpace Y] : Cc (X ⊕ Y) ≃ₗᵢ[ℝ] (Cc X × Cc Y) where
  toFun f := (⟨fun x => f (Sum.inl x),f.continuous.comp continuous_inl⟩,
    ⟨fun y => f (Sum.inr y),f.continuous.comp continuous_inr⟩)
  invFun u := ⟨Sum.elim u.1 u.2,u.1.continuous.sumElim u.2.continuous⟩
  left_inv f := by ext x;cases x <;> rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' f := by
    let x : Cc X := ⟨fun t => f (Sum.inl t),f.continuous.comp continuous_inl⟩
    let y : Cc Y := ⟨fun t => f (Sum.inr t),f.continuous.comp continuous_inr⟩
    change max ‖x‖ ‖y‖ = ‖f‖
    apply le_antisymm
    · exact max_le (sup_le (norm_nonneg _) fun t => pt f (Sum.inl t))
        (sup_le (norm_nonneg _) fun t => pt f (Sum.inr t))
    · apply sup_le (by positivity)
      rintro (t|t)
      · exact (pt x t).trans (le_max_left ..)
      · exact (pt y t).trans (le_max_right ..)

def splitOrd (a b : O) : (I a ⊕ I b) ≃ₜ I (a+b) := by
  let f : I a → I (a+b) := fun x => ⟨x.1,x.2.1,x.2.2.trans (le_add_of_nonneg_right (Ordinal.zero_le _))⟩
  have gt (y : I b) : a < a+y.1 := by
    have hh := (add_lt_add_iff_left a).mpr (zero_lt_one.trans_le y.2.1)
    rwa [add_zero] at hh
  let g : I b → I (a+b) := fun y => ⟨a+y.1,
    Ordinal.one_le_iff_ne_zero.mpr ((Ordinal.zero_le _).trans_lt (gt y)).ne',
    (add_le_add_iff_left _).mpr y.2.2⟩
  have hi : Function.Injective (Sum.elim f g) := by
    rintro (x|x) (y|y) h
    · exact congrArg Sum.inl (Subtype.ext (show x.1 = y.1 from congrArg (@Subtype.val O (· ∈ Set.Icc 1 (a+b))) h))
    · exact ((x.2.2.trans_lt (gt y)).ne (congrArg Subtype.val h)).elim
    · exact ((y.2.2.trans_lt (gt x)).ne' (congrArg Subtype.val h)).elim
    · have he : a+x.1=a+y.1 := congrArg Subtype.val h
      exact congrArg Sum.inr (Subtype.ext (add_left_cancel he))
  have ho : Function.Surjective (Sum.elim f g) := by
    rintro ⟨c,hl,hr⟩
    rcases le_or_gt c a with h|h
    · exact ⟨Sum.inl ⟨c,hl,h⟩,rfl⟩
    · have he := Ordinal.add_sub_cancel_of_le h.le
      refine ⟨Sum.inr ⟨c-a,?_,(add_le_add_iff_left _).mp (he.trans_le hr)⟩,Subtype.ext he⟩
      apply Ordinal.one_le_iff_ne_zero.mpr
      intro hz
      rw [hz,add_zero] at he
      exact h.ne he
  apply Continuous.homeoOfEquivCompactToT2 (f:=Equiv.ofBijective (Sum.elim f g) ⟨hi,ho⟩)
  have hc : Continuous f := continuous_subtype_val.subtype_mk _
  have hd : Continuous g := (((Ordinal.isNormal_iff_strictMono_and_continuous _).mp
    (Ordinal.isNormal_add_right a)).2.comp continuous_subtype_val).subtype_mk _
  exact hc.sumElim hd

def splitMany (n j k : ℕ) :
    Cc (Many n (j+k)) ≃ₗᵢ[ℝ] (Cc (Many n j) × Cc (Many n k)) := by
  unfold Many
  rw [Nat.cast_add,mul_add]
  exact (pull (splitOrd _ _)).trans (splitC _ _)

lemma swallowPow (n l : ℕ) : W ^ 1 * (l : O) + W ^ (n+2) = W ^ (n+2) := by
  rw [pow_one]
  induction n with
  | zero =>
    rw [show 0+2=2 from rfl, pow_two,← mul_add,Ordinal.natCast_add_omega0]
  | succ n ih =>
    rw [pow_succ (n:=n+2)]
    have he : W^(n+2)*W = W^(n+2)+W^(n+2)*W := by
      conv => lhs;arg 2;rw [show W = 1+W from Ordinal.one_add_omega0.symm]
      rw [mul_add,mul_one]
    rw [he,← add_assoc,ih]

lemma swallow {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (l : ℕ) :
    W ^ 1 * (l:O) + W^(n+1)*(k:O) = W^(n+1)*(k:O) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  induction k, hk using Nat.le_induction with
  | base => rw [Nat.cast_one,mul_one];exact swallowPow n l
  | succ k _ ih => rw [Ordinal.natCast_succ,Ordinal.mul_succ,← add_assoc,ih]

def absorb {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (l : ℕ) :
    Cc (Many (n+1) k) ≃ₗᵢ[ℝ] (Cc (Many (n+1) k) × Cc (Many 1 l)) := by
  let i := (pull (splitOrd (W^1*(l:O)) (W^(n+1)*(k:O)))).trans (splitC _ _)
  rw [swallow hn hk l] at i
  exact i.trans (flipIso _ _)

def single : Cc (Many 1 1) ≃ₗᵢ[ℝ] Seq := by
  unfold Many
  rw [Nat.cast_one,mul_one,pow_one]
  exact Audit.seqInterval

def takeOne {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    Cc (Many (n+1) k) ≃ₗᵢ[ℝ] (Cc (Many (n+1) k) × Seq) :=
  (absorb hn hk 1).trans (pairIso (LinearIsometryEquiv.refl ℝ _) single)
end Forest
end
