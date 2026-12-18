import BMCK.ThreeLower
open Filter Topology
open scoped OnePoint ZeroAtInfty
noncomputable section
namespace Forest
set_option linter.unusedSectionVars false

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {t : ℝ} {k m n : ℕ}

theorem exactId (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E] :
    Exact E E 1 := by
  refine closeBounds zero_le_one ⟨ContinuousLinearEquiv.refl ℝ E,by simp,by simp⟩ (lowerTransfer ?_)
  intro T hl _
  obtain ⟨x,hx⟩ := exists_ne (0:E)
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hx)
  rw [one_mul]
  exact (hl _).trans (T.le_opNorm x)

lemma ordOneBlocks (hk : 1 ≤ k) : Nontrivial (Cc (Many 1 k)) := by
  haveI : Nonempty (Fin k) := ⟨⟨0,hk⟩⟩
  exact (readTarget k).symm.injective.nontrivial

theorem firstOne (hk : 3 ≤ k) :
    Exact (Cc (Many 1 k)) (Cc (Many 1 1)) (Rval 1) := by
  have h : Rval 1 = 2+Real.sqrt 3 := by norm_num [Rval]
  rw [h]
  unfold Many
  rw [pow_one,Nat.cast_one,mul_one]
  exact Audit.both_intervals k hk

theorem oneColumn (n : ℕ) (hk : 1 ≤ k) :
    Exact (Cc (Many (n+1) k)) (Cc (Many 1 1))
      (if k = 1 then A n else if k = 2 then Bval n else Rval (n+1)) := by
  split_ifs with h h2
  · subst k
    cases n with
    | zero =>
      haveI := ordOneBlocks (k:=1) le_rfl
      rw [show A 0 = 1 by norm_num [A]]
      exact exactId _
    | succ p => exact diagonal le_rfl (Nat.succ_pos p)
  · subst k
    cases n with
    | zero =>
      rw [show Bval 0 = 3 by norm_num [Bval]]
      exact exactC2
    | succ p => exact exactTwo (Nat.succ_pos p)
  · cases n with
    | zero => exact firstOne (by omega)
    | succ p => exact manyToOne (Nat.succ_pos p) (by omega)
end Forest
end

noncomputable section
namespace Forest
variable {N k : ℕ}

def AN (N : ℕ) : ℝ := N + Real.sqrt (((N:ℝ)-1)*(N+3))
def BN (N : ℕ) : ℝ := (2*N+3+Real.sqrt (4*(N:ℝ)^2+4*N-7))/2
def UN (N : ℕ) : ℝ := N+1+Real.sqrt ((N:ℝ)*(N+2))

def value (N k : ℕ) := if k = 1 then AN N else if k = 2 then BN N else UN N
theorem columnFormula (hN : 1 ≤ N) (hk : 1 ≤ k) :
    Exact (Cc (Many N k)) (Cc (Many 1 1)) (value N k) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hN)
  have he : AN (n+1) = A n ∧ BN (n+1) = Bval n := by
    unfold AN BN A Bval
    push_cast
    constructor <;> ring_nf
  unfold value
  rw [he.1,he.2]
  exact oneColumn n hk

/-- Theorem 1.1. The exact value is the minimum over all real continuous
linear equivalences onto the space of convergent sequences. -/
theorem main (hN : 1 ≤ N) (hk : 1 ≤ k) :
    IsLeast (Set.range (fun T : Cc (Many N k) ≃L[ℝ] C(OnePoint ℕ, ℝ) =>
        ‖T.toContinuousLinearMap‖ * ‖T.symm.toContinuousLinearMap‖)) (value N k) :=
  (columnFormula hN hk).move (LinearIsometryEquiv.refl ℝ _) single.symm
end Forest
end
#print axioms Forest.firstOne
#print axioms Forest.oneColumn
#print axioms Forest.columnFormula
#print axioms Forest.main
