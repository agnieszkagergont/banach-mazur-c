import BMCK.Weight
open Filter Topology
open scoped OnePoint ZeroAtInfty
noncomputable section
namespace Forest
set_option linter.unusedSectionVars false

variable {K : Type*} [TopologicalSpace K] [CompactSpace K] {n : ℕ}
    {v w h : Cc K} {ε : ℝ}

lemma wthree (T : Op K ℕ) (h1 : Sep v w) (h2 : Sep v h) (h3 : Sep w h) :
    wt T v+wt T w+wt T h ≤ wt T 1 := by
  by_contra! hbad
  obtain ⟨f,hf,hg,he⟩ := near T h (sub_pos.mpr hbad)
  have hl := loss T h1 hg zero_le_one zero_le_one
    (fun x hx => by simp [hf x (h2 x hx)]) (fun x hx => by simp [hf x (h3 x hx)])
  linarith

/-- Arbitrarily small clopen neighbourhoods containing a tree of depth n+1. -/
def Deep (n : ℕ) (v : Cc K) (p : K) :=
  ∀ (w : Cc K), Sub w v → Bit w → w p = 1 → ∀ (H : Cc K) (e : ℝ), 0 < e →
    ∃ a : Cc K, Sub a w ∧ Depth (n+1) a ∧ a p = 1 ∧ ∀ z, a z = 1 → |H z-H p| < e

variable {B : Type*} [TopologicalSpace B] [CompactSpace B] [T2Space B]
def upperTail (B : Type*) [TopologicalSpace B] [CompactSpace B] [T2Space B]
    (N : ℕ) : Cc (Up ℕ B) :=
  glue 1 (fun i : ℕ => if N ≤ i then 1 else 0) (by
    intro e he
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [eventually_ge_atTop N] with i hi x
    simpa [hi] using he)

lemma upperTailValue (N i : ℕ) (x : B) :
    upperTail B N (i,x) = if N ≤ i then 1 else 0 := by
  change (if N ≤ i then (1:Cc B) else 0) x = _
  split <;> rfl

lemma upperTailDepth (d : Depth n (1:Cc B)) (N : ℕ) : Depth (n+1) (upperTail B N) := by
  refine ⟨?_, fun j => cell (j+N) 1,?_,fun j => ⟨?_,cell_depth _ d⟩⟩
  · intro z
    induction z using OnePoint.rec with
    | infty => exact Or.inr rfl
    | coe p => rw [upperTailValue];split <;> simp
  · exact fun i j h => apart_cells (1:Cc B) (i+N) (j+N) (by omega)
  · intro z hz
    induction z using OnePoint.rec with
    | infty => rfl
    | coe p =>
      rw [upperTailValue] at hz
      rw [cell_val,if_neg (by intro h;rw [h,if_pos (by omega)] at hz;exact one_ne_zero hz)]

lemma deepSlice {k : ℕ} (i : Fin k) (d : Depth n (1:Cc B)) :
    Deep n (slice i (1:Cc (Up ℕ B))) (i,∞) := by
  intro w _ hw hp H e he
  let f : Cc (Up ℕ B) := read (Fin k) _ H i
  let g : Cc (Up ℕ B) := read (Fin k) _ w i
  have hh := (tail f he).and (tail g zero_lt_one)
  rw [Nat.cofinite_eq_atTop] at hh
  obtain ⟨N,hN⟩ := eventually_atTop.mp hh
  let a := slice i (upperTail B N)
  have aux (z) (ha : a z ≠ 0) : w z = 1 ∧ |H z-H (i,∞)| < e := by
    obtain ⟨l,z⟩ := z
    by_cases h : l=i
    · subst l
      induction z using OnePoint.rec with
      | infty => exact ⟨hp,by simpa using he⟩
      | coe p =>
        have hl : N ≤ p.1 := by
          by_contra hc
          apply ha
          rw [show a (i,↑p) = upperTail B N p from if_pos rfl,upperTailValue,if_neg hc]
        have hv : |w (i,↑p)-w (i,∞)| < 1 := (hN p.1 hl).2 p.2
        refine ⟨(hw _).resolve_left ?_, (hN p.1 hl).1 p.2⟩
        intro h0
        simp [h0,hp] at hv
    · simp [a,h] at ha
  refine ⟨a,?_,slice_depth i (upperTailDepth d N),?_,fun z hz => (aux z (by simp [hz])).2⟩
  · intro x hx;by_contra h;linarith [(aux x h).1]
  · change (if i=i then upperTail B N ∞ else 0) = 1
    rw [if_pos rfl];rfl

structure Three (K : Type*) [TopologicalSpace K] [CompactSpace K] (n : ℕ) where
  D : Fin 3 → Cc K
  p : Fin 3 → K
  bits : ∀ i, Bit (D i)
  sep : Apart D
  atp : ∀ i, D i (p i) = 1
  deep : ∀ i, Deep n (D i) (p i)

def Three.build {k : ℕ} (hk : 3 ≤ k) (d : Depth n (1:Cc B)) :
    Three (Fin k × Up ℕ B) n where
  D i := slice (Fin.castLE hk i) 1
  p i := (Fin.castLE hk i,∞)
  bits i := (slice_depth (Fin.castLE hk i) (taller d)).bit
  atp _ := by simp
  deep i := deepSlice (Fin.castLE hk i) d
  sep := by
    rintro i j hij ⟨l,x⟩
    by_cases hl : l=Fin.castLE hk i
    · have h : Fin.castLE hk i ≠ Fin.castLE hk j := fun he => hij (Fin.ext (congrArg (@Fin.val k) he))
      simp [hl,h]
    · simp [hl]

namespace Three
variable (D : Three K n) (T : Op K ℕ)
def values := {b | ∃ i v, Sub v (D.D i) ∧ Bit v ∧ v (D.p i) = 1 ∧ wt T v = b}
def least := sInf (D.values T)
lemma val (i : Fin 3) : wt T (D.D i) ∈ D.values T :=
  ⟨i,_,fun _ h => h,D.bits i,D.atp i,rfl⟩
lemma min_le {i : Fin 3} (h : Sub v (D.D i)) (hv : Bit v) (hp : v (D.p i) = 1) :
    D.least T ≤ wt T v := by
  refine csInf_le (s:=D.values T) ?_ ⟨i,v,h,hv,hp,rfl⟩
  refine ⟨0,?_⟩
  rintro a ⟨_,u,_,_,_,rfl⟩
  exact wnonneg T u
lemma min_nonneg : 0 ≤ D.least T := by
  apply le_csInf ⟨_,D.val T 0⟩
  rintro a ⟨_,u,_,_,_,rfl⟩
  exact wnonneg T u
lemma least_le (i : Fin 3) : D.least T ≤ wt T (D.D i) :=
  D.min_le T (fun _ hx => hx) (D.bits i) (D.atp i)
lemma three_min : 3*D.least T ≤ wt T 1 := by
  have h := wthree T (D.sep 0 1 (by decide)) (D.sep 0 2 (by decide)) (D.sep 1 2 (by decide))
  linarith [D.least_le T 0,D.least_le T 1,D.least_le T 2]

lemma pick (he : 0 < ε) : ∃ i v, Sub v (D.D i) ∧ Bit v ∧ v (D.p i) = 1 ∧ wt T v < D.least T+ε := by
  obtain ⟨a,⟨i,v,hv,hb,hp,rfl⟩,hh⟩ := exists_lt_of_csInf_lt ⟨_,D.val T 0⟩
    (lt_add_of_pos_right (D.least T) he)
  exact ⟨i,v,hv,hb,hp,hh⟩

lemma other (i : Fin 3) : ∃ j, i ≠ j ∧ 2*wt T (D.D j) ≤ wt T 1 := by
  obtain ⟨a,b,ha,hb,hab⟩ : ∃ a b : Fin 3, i ≠ a ∧ i ≠ b ∧ a ≠ b := by
    exact (by decide : ∀ i : Fin 3, ∃ a b : Fin 3, i ≠ a ∧ i ≠ b ∧ a ≠ b) i
  have h := wsum T (D.sep a b hab)
  rcases le_total (wt T (D.D a)) (wt T (D.D b)) with h'|h'
  · exact ⟨a,ha,by linarith⟩
  · exact ⟨b,hb,by linarith⟩
end Three
end Forest
end
