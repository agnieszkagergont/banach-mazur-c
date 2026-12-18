import BMCK.BM_Lower

/-!
# An interlaced pair construction

The first q output coordinates record q limits. For every remaining pair,
the average records an independent coordinate of the last sequence. The
half-difference records a scaled deviation from one of the first q limits.
-/
open Filter Topology
open scoped OnePoint
noncomputable section
namespace MixedTails.Pairs

abbrev Blocks (k : ℕ) := Fin k → Seq
abbrev pt (n : ℕ) : OnePoint ℕ := n
def tau := 2+Real.sqrt 3
def h := (1+Real.sqrt 3)/2
def a := 2-Real.sqrt 3
def d := (Real.sqrt 3-1)/2

lemma root : 1 < Real.sqrt 3 ∧ Real.sqrt 3 < 2 := by
  obtain ⟨hl,hu⟩ := root_bound (Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 3)) (by positivity)
  constructor <;> linarith
lemma tau_pos : 0 < tau := by unfold tau; positivity
lemma h_pos : 0 < h := by unfold h; positivity
lemma a_pos : 0 < a := sub_pos.mpr root.2
lemma d_pos : 0 < d := by unfold d; linarith only [root.1]
lemma at_eq : a*tau = 1 := by
  unfold a tau
  linarith only [Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 3)]
lemma dh_eq : 2*d*h = 1 := by
  unfold d h
  linarith only [Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 3)]
lemma row_T : 1+2*h = tau := by unfold h tau; ring
lemma row_S : a+2*d = 1 := by unfold a d; ring

def seqOf (v : ℕ → ℝ) (l : ℝ) (hlim : Tendsto v atTop (𝓝 l)) : Seq :=
  OnePoint.continuousMapMk ⟨v,continuous_of_discreteTopology⟩ l (by
    rw [coclosedCompact_eq_cocompact,cocompact_eq_cofinite,Nat.cofinite_eq_atTop]; exact hlim)

lemma seq_ext {f g : Seq} (hf : ∀ n : ℕ, f (pt n) = g (pt n)) : f = g := by
  apply ContinuousMap.ext
  rw [OnePoint.forall]
  exact ⟨tendsto_nhds_unique (at_infty f) ((at_infty g).congr (fun n => (hf n).symm)),hf⟩

def L (q r : ℕ) := q+2*r
def R (q r : ℕ) := q+2*r+1
def index {q : ℕ} (j : Fin q) (n : ℕ) := q*n+j.val
def tag {q : ℕ} (hq : 0 < q) (r : ℕ) : Fin q := ⟨r%q, Nat.mod_lt r hq⟩

variable {q : ℕ} (hq : 0 < q)

lemma index_tag (r : ℕ) : index (tag hq r) (r/q) = r := Nat.div_add_mod _ _
lemma index_div (j : Fin q) (n : ℕ) : index j n / q = n := by
  unfold index
  rw [Nat.mul_add_div (show q > 0 from Nat.zero_lt_of_lt j.isLt) n, Nat.div_eq_of_lt j.isLt,add_zero]
lemma tag_index (j : Fin q) (n : ℕ) : tag hq (index j n) = j := by
  apply Fin.ext
  exact (Nat.mul_add_mod q n j.val).trans (Nat.mod_eq_of_lt j.isLt)

lemma slots (q m : ℕ) :
    (∃ j : Fin q, m = j.val) ∨ (∃ r, m = L q r) ∨ ∃ r, m = R q r := by
  by_cases hm : m < q
  · exact Or.inl ⟨⟨m,hm⟩,rfl⟩
  right
  by_cases hc : (m-q)%2 = 0
  · exact Or.inl ⟨(m-q)/2,by unfold L; omega⟩
  · exact Or.inr ⟨(m-q)/2,by unfold R; omega⟩

def fluct (f : Blocks (q+1)) (r : ℕ) : ℝ :=
  f (tag hq r).castSucc (pt (r/q)) - f (tag hq r).castSucc ∞

lemma fluct_index (f : Blocks (q+1)) (j : Fin q) (n : ℕ) :
    fluct hq f (index j n) = f j.castSucc (pt n) - f j.castSucc ∞ := by
  rw [fluct,index_div,tag_index]

lemma fluct_limit (f : Blocks (q+1)) : Tendsto (fluct hq f) atTop (𝓝 0) := by
  apply tendsto_def.mpr
  intro U hU
  have huv : ∀ᶠ n in atTop, ∀ j ∈ (Finset.univ : Finset (Fin q)),
      f j.castSucc (pt n) - f j.castSucc ∞ ∈ U := by
    refine (eventually_all_finset _).mpr ?_
    intro j _
    have hj := (at_infty (f j.castSucc)).sub (tendsto_const_nhds (x:=f j.castSucc ∞))
    rw [sub_self] at hj
    exact hj.eventually hU
  obtain ⟨N,hN⟩ := eventually_atTop.mp huv
  change ∀ᶠ r in atTop, fluct hq f r ∈ U
  filter_upwards [eventually_ge_atTop (N*q)] with r hr
  exact hN (r/q) ((Nat.le_div_iff_mul_le hq).mpr hr) (tag hq r) (Finset.mem_univ _)

def interlace (u : Fin q → ℝ) (v w : ℕ → ℝ) (m : ℕ) :=
  if hm : m < q then u ⟨m,hm⟩ else
    if (m-q)%2 = 0 then v ((m-q)/2) else w ((m-q)/2)

lemma interlace_head (u : Fin q → ℝ) (v w : ℕ → ℝ) (j : Fin q) :
    interlace u v w j.val = u j := by simp [interlace,j.isLt]

lemma interlace_left (u : Fin q → ℝ) (v w : ℕ → ℝ) (r : ℕ) :
    interlace u v w (L q r) = v r := by
  unfold interlace L
  rw [dif_neg (by omega),if_pos (by omega),show (q+2*r-q)/2=r by omega]

lemma interlace_right (u : Fin q → ℝ) (v w : ℕ → ℝ) (r : ℕ) :
    interlace u v w (R q r) = w r := by
  unfold interlace R
  rw [dif_neg (by omega),if_neg (by omega),show (q+2*r+1-q)/2=r by omega]

lemma interlace_limit (u : Fin q → ℝ) {v w : ℕ → ℝ} {l : ℝ}
    (hv : Tendsto v atTop (𝓝 l)) (hw : Tendsto w atTop (𝓝 l)) :
    Tendsto (interlace u v w) atTop (𝓝 l) := by
  apply tendsto_def.mpr
  intro U hU
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((hv.eventually hU).and (hw.eventually hU))
  change ∀ᶠ m in atTop, interlace u v w m ∈ U
  filter_upwards [eventually_ge_atTop (q+2*N)] with m hm
  obtain ⟨hl,hr⟩ := hN ((m-q)/2) (by omega)
  rw [interlace,dif_neg (by omega : ¬ m < q)]
  split
  · exact hl
  · exact hr

def T (f : Blocks (q+1)) : Seq :=
  seqOf (interlace (fun j : Fin q => tau * f j.castSucc ∞)
    (fun r => f (Fin.last q) (pt r) + h*fluct hq f r)
    (fun r => f (Fin.last q) (pt r) - h*fluct hq f r)) (f (Fin.last q) ∞) (by
      apply interlace_limit
      · simpa only [mul_zero,add_zero] using
          (at_infty (f (Fin.last q))).add ((fluct_limit hq f).const_mul h)
      · simpa only [mul_zero,sub_zero] using
          (at_infty (f (Fin.last q))).sub ((fluct_limit hq f).const_mul h))

lemma T_head (f : Blocks (q+1)) (j : Fin q) :
    T hq f (pt j.val) = tau * f j.castSucc ∞ := by
  unfold T seqOf
  exact interlace_head (fun j : Fin q => tau * f j.castSucc ∞)
    (fun r => f (Fin.last q) (pt r) + h*fluct hq f r)
    (fun r => f (Fin.last q) (pt r) - h*fluct hq f r) j

lemma T_left (f : Blocks (q+1)) (r : ℕ) :
    T hq f (pt (L q r)) = f (Fin.last q) (pt r) + h*fluct hq f r :=
  interlace_left (fun j : Fin q => tau * f j.castSucc ∞)
    (fun r => f (Fin.last q) (pt r) + h*fluct hq f r)
    (fun r => f (Fin.last q) (pt r) - h*fluct hq f r) r

lemma T_right (f : Blocks (q+1)) (r : ℕ) :
    T hq f (pt (R q r)) = f (Fin.last q) (pt r) - h*fluct hq f r :=
  interlace_right (fun j : Fin q => tau * f j.castSucc ∞)
    (fun r => f (Fin.last q) (pt r) + h*fluct hq f r)
    (fun r => f (Fin.last q) (pt r) - h*fluct hq f r) r

lemma T_limit (f : Blocks (q+1)) : T hq f ∞ = f (Fin.last q) ∞ := rfl
end MixedTails.Pairs
end

/-! ## The inverse and both compositions -/

open Filter Topology
open scoped OnePoint
noncomputable section
namespace MixedTails.Pairs
variable {q : ℕ}

lemma sublimit (g : Seq) (m : ℕ → ℕ) (hm : ∀ n, n ≤ m n) :
    Tendsto (fun n => g (pt (m n))) atTop (𝓝 (g ∞)) :=
  (at_infty g).comp (tendsto_atTop_mono (f:=fun n : ℕ => n) hm tendsto_id)

lemma index_ge (j : Fin q) (n : ℕ) : n ≤ index j n := by
  have hh : 1 ≤ q := Nat.zero_lt_of_lt j.isLt
  have h' := Nat.mul_le_mul_right n hh
  unfold index; omega

def average (q : ℕ) (g : Seq) : Seq :=
  seqOf (fun r => (g (pt (L q r))+g (pt (R q r)))/2) (g ∞) (by
    have hu := sublimit g (L q) (by intro n; unfold L; omega)
    have hv := sublimit g (R q) (by intro n; unfold R; omega)
    have hh := (hu.add hv).div_const 2
    rw [show (g ∞+g ∞)/2 = g ∞ by ring] at hh
    exact hh)

def recover (g : Seq) (j : Fin q) : Seq :=
  seqOf (fun n => a*g (pt j.val)+d*(g (pt (L q (index j n))) - g (pt (R q (index j n)))))
    (a*g (pt j.val)) (by
      have hu := sublimit g (fun n => L q (index j n)) (by
        intro n; have := index_ge j n; unfold L; dsimp; omega)
      have hv := sublimit g (fun n => R q (index j n)) (by
        intro n; have := index_ge j n; unfold R; dsimp; omega)
      have hh := (tendsto_const_nhds (x:=a*g (pt j.val))).add ((hu.sub hv).const_mul d)
      simpa only [sub_self,mul_zero,add_zero] using hh)

def S (q : ℕ) (g : Seq) : Blocks (q+1) :=
  Fin.lastCases (motive:=fun _ => Seq) (average q g) (recover g)

lemma S_last (g : Seq) (r : ℕ) :
    S q g (Fin.last q) (pt r) = (g (pt (L q r))+g (pt (R q r)))/2 := by
  rw [S,Fin.lastCases_last]; rfl

lemma S_last_limit (g : Seq) : S q g (Fin.last q) ∞ = g ∞ := by
  rw [S,Fin.lastCases_last]; rfl

lemma S_val (g : Seq) (j : Fin q) (n : ℕ) :
    S q g j.castSucc (pt n) =
      a*g (pt j.val)+d*(g (pt (L q (index j n)))-g (pt (R q (index j n)))) := by
  rw [S,Fin.lastCases_castSucc]; rfl

lemma S_lim (g : Seq) (j : Fin q) : S q g j.castSucc ∞ = a*g (pt j.val) := by
  rw [S,Fin.lastCases_castSucc]; rfl

variable (hq : 0 < q)

lemma recovered_fluct (g : Seq) (r : ℕ) :
    fluct hq (S q g) r = d*(g (pt (L q r))-g (pt (R q r))) := by
  rw [fluct,S_val,S_lim,index_tag,add_sub_cancel_left]

lemma ST (f : Blocks (q+1)) : S q (T hq f) = f := by
  funext k
  induction k using Fin.lastCases with
  | last =>
    apply seq_ext; intro r
    rw [S_last,T_left,T_right]; ring
  | cast j =>
    apply seq_ext; intro n
    rw [S_val,T_head,T_left,T_right,fluct_index]
    linarith only [congrArg (fun z => z * f j.castSucc ∞) at_eq,
      congrArg (fun z => z*(f j.castSucc (pt n)-f j.castSucc ∞)) dh_eq]

lemma TS (g : Seq) : T hq (S q g) = g := by
  apply seq_ext
  intro m
  rcases slots q m with ⟨j,hj⟩|⟨r,hr⟩|⟨r,hr⟩
  · rw [hj,T_head,S_lim,← mul_assoc,mul_comm tau,at_eq,one_mul]
  · rw [hr,T_left,S_last,recovered_fluct]
    linarith only [congrArg (fun z => z*(g (pt (L q r))-g (pt (R q r)))) dh_eq]
  · rw [hr,T_right,S_last,recovered_fluct]
    linarith only [congrArg (fun z => z*(g (pt (L q r))-g (pt (R q r)))) dh_eq]

def linear (hq : 0 < q) : Seq ≃ₗ[ℝ] Blocks (q+1) where
  toFun := S q
  invFun := T hq
  left_inv := TS hq
  right_inv := ST hq
  map_add' := by
    intro g f
    funext j
    apply seq_ext; intro n
    change S q (g+f) j (pt n) = S q g j (pt n)+S q f j (pt n)
    induction j using Fin.lastCases with
    | last => simp only [S_last,ContinuousMap.add_apply]; ring
    | cast j => simp only [S_val,ContinuousMap.add_apply]; ring
  map_smul' := by
    intro c g
    funext j
    apply seq_ext; intro n
    change S q (c • g) j (pt n) = c*S q g j (pt n)
    induction j using Fin.lastCases with
    | last => simp only [S_last,ContinuousMap.smul_apply,smul_eq_mul]; ring
    | cast j => simp only [S_val,ContinuousMap.smul_apply,smul_eq_mul]; ring

end MixedTails.Pairs
end

/-! ## Norms, attainment and the exact distance for three blocks -/

open scoped OnePoint
noncomputable section
namespace MixedTails.Pairs

lemma add_norm {x y z M : ℝ} (hx : |x| ≤ M) (hy : |y| ≤ M) (hz : |z| ≤ M) :
    |x+h*(y-z)| ≤ tau*M ∧ |x-h*(y-z)| ≤ tau*M := by
  have hh : |h*(y-z)| ≤ h*(2*M) := by
    rw [abs_mul,abs_of_pos h_pos]
    apply mul_le_mul_of_nonneg_left _ h_pos.le
    linarith only [abs_sub y z,hy,hz]
  have hw : M+h*(2*M) = tau*M := by rw [← row_T]; ring
  exact ⟨(abs_add_le _ _).trans ((add_le_add hx hh).trans_eq hw),
    (abs_sub _ _).trans ((add_le_add hx hh).trans_eq hw)⟩

lemma inv_norm {x y z M : ℝ} (hx : |x| ≤ M) (hy : |y| ≤ M) (hz : |z| ≤ M) :
    |a*x+d*(y-z)| ≤ M := by
  have hw : a*M + d*(2*M) = M := by
    calc
      _ = (a+2*d)*M := by ring
      _ = M := by rw [row_S,one_mul]
  have h1 : |a*x| ≤ a*M := by
    rw [abs_mul,abs_of_pos a_pos]
    exact mul_le_mul_of_nonneg_left hx a_pos.le
  have h2 : |d*(y-z)| ≤ d*(2*M) := by
    rw [abs_mul,abs_of_pos d_pos]
    apply mul_le_mul_of_nonneg_left _ d_pos.le
    linarith only [abs_sub y z,hy,hz]
  exact (abs_add_le _ _).trans ((add_le_add h1 h2).trans_eq hw)

lemma pointwise (g : Seq) (n : OnePoint ℕ) : |g n| ≤ ‖g‖ := by
  rw [← Real.norm_eq_abs]
  exact g.norm_coe_le_norm _

lemma coord {k : ℕ} (f : Blocks k) (j : Fin k) (n : OnePoint ℕ) : |f j n| ≤ ‖f‖ :=
  (pointwise (f j) n).trans (norm_le_pi_norm f j)

lemma S_norm (q : ℕ) (g : Seq) : ‖S q g‖ ≤ ‖g‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg g)).mpr
  intro j
  apply seq_norm_bound
  intro n
  change |S q g j (pt n)| ≤ _
  induction j using Fin.lastCases with
  | last =>
    rw [S_last,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2),div_le_iff₀ (by norm_num : (0:ℝ)<2)]
    exact (abs_add_le _ _).trans ((add_le_add (pointwise _ _) (pointwise _ _)).trans_eq (by ring))
  | cast j =>
    rw [S_val]
    exact inv_norm (pointwise _ _) (pointwise _ _) (pointwise _ _)

variable {q : ℕ} (hq : 0 < q)

lemma T_norm (f : Blocks (q+1)) : ‖T hq f‖ ≤ tau*‖f‖ := by
  apply seq_norm_bound
  intro m
  change |T hq f (pt m)| ≤ _
  rcases slots q m with ⟨j,hj⟩|⟨r,hr⟩|⟨r,hr⟩
  · rw [hj,T_head,abs_mul,abs_of_pos tau_pos]
    exact mul_le_mul_of_nonneg_left (coord _ _ _) tau_pos.le
  · rw [hr,T_left,fluct]
    exact (add_norm (coord f (Fin.last q) (pt r))
      (coord f (tag hq r).castSucc (pt (r/q))) (coord f (tag hq r).castSucc ∞)).1
  · rw [hr,T_right,fluct]
    exact (add_norm (coord f (Fin.last q) (pt r))
      (coord f (tag hq r).castSucc (pt (r/q))) (coord f (tag hq r).castSucc ∞)).2

def iso (hq : 0 < q) : Blocks (q+1) ≃L[ℝ] Seq :=
  ((linear hq).toContinuousLinearEquivOfBounds 1 tau
    (fun g => by rw [one_mul]; exact S_norm q g) (T_norm hq)).symm

lemma norm_iso (hq : 0 < q) : ‖(iso hq).toContinuousLinearMap‖ = tau := by
  apply le_antisymm (ContinuousLinearMap.opNorm_le_bound _ tau_pos.le (T_norm hq))
  have hg := (iso hq).toContinuousLinearMap.le_opNorm (1 : Blocks (q+1))
  have hm := pointwise (T hq 1) (pt 0)
  have he := T_head hq (1 : Blocks (q+1)) ⟨0,hq⟩
  change T hq 1 (pt 0) = tau*1 at he
  rw [he,mul_one,abs_of_pos tau_pos] at hm
  rw [norm_one,mul_one] at hg
  exact hm.trans hg

lemma norm_inverse (hq : 0 < q) : ‖(iso hq).symm.toContinuousLinearMap‖ = 1 := by
  apply le_antisymm
  · exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun g => by
      rw [one_mul]; exact S_norm q g
  · have hg := (iso hq).symm.toContinuousLinearMap.le_opNorm (1 : Seq)
    have hm := coord (S q 1) (Fin.last q) ∞
    rw [S_last_limit] at hm
    change |(1 : ℝ)| ≤ _ at hm
    rw [abs_one] at hm
    rw [norm_one,mul_one] at hg
    exact hm.trans hg

theorem attained (hq : 0 < q) :
    distortion (iso hq) = 2+Real.sqrt 3 := by
  rw [distortion,norm_iso,norm_inverse,mul_one]; rfl

end MixedTails.Pairs

namespace MixedTails
open Interval
def optimum : C(K,ℝ) ≃L[ℝ] Seq :=
  readBlocks.toContinuousLinearEquiv.trans (Pairs.iso (q:=2) (by decide))

theorem optimum_attained : distortion optimum = 2+Real.sqrt 3 := by
  apply le_antisymm _ (ordinal_distortion optimum)
  exact (precompose_le readBlocks (Pairs.iso (q:=2) (by decide))).trans_eq
    (Pairs.attained (q:=2) (by decide))

/-- The non-logarithmic real Banach–Mazur distance between the specified spaces. -/
theorem exact_three :
    sInf (Set.range (distortion (E:=C(Set.Icc (1:Ordinal.{0}) (Ordinal.omega0*3),ℝ))
      (F:=C(OnePoint ℕ,ℝ)))) = 2+Real.sqrt 3 := by
  have hL : ∀ a ∈ Set.range (distortion (E:=C(K,ℝ)) (F:=Seq)), 2+Real.sqrt 3 ≤ a := by
    rintro a ⟨T,rfl⟩; exact ordinal_distortion T
  have mem : 2+Real.sqrt 3 ∈ Set.range (distortion (E:=C(K,ℝ)) (F:=Seq)) :=
    ⟨optimum,optimum_attained⟩
  exact le_antisymm (csInf_le ⟨2+Real.sqrt 3,hL⟩ mem) (le_csInf ⟨_,mem⟩ hL)

theorem exact_three_extended :
    banachMazur C(Set.Icc (1:Ordinal.{0}) (Ordinal.omega0*3),ℝ) C(OnePoint ℕ,ℝ)
    = ENNReal.ofReal (2+Real.sqrt 3) := by
  apply le_antisymm _ lower_ordinal
  rw [← optimum_attained]
  exact iInf_le (fun T => ENNReal.ofReal (distortion T)) optimum

end MixedTails
end

#print axioms MixedTails.optimum_attained
#print axioms MixedTails.exact_three
#print axioms MixedTails.exact_three_extended
