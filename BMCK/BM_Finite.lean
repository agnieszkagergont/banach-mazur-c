import BMCK.BM_Exact

/-! ## Reflection, sign changes and a single coordinate for any finite index set -/

open Filter Topology
noncomputable section
namespace MixedTails.Model
variable {k : ℕ} {X : Type*} [AddCommGroup X] [Module ℝ X] (D : Model (Fin k) X)

theorem barrierK (m : (Fin k)) {t l : ℝ} (ht : D.rho < t) (ht1 : 1 < t)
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

theorem alternativeK (m : (Fin k)) {b : ℝ} (hb : b*b = 3) (hp : 0 < b)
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
    have hq := D.barrierK m ht ht1 lb ub
    have he : 2*l*(D.Q-D.theta m) = (2+b+1)*D.theta m := by
      rw [mul_comm 2, mul_assoc]
      exact div_mul_cancel₀ _ den.ne'
    rw [he,sub_self,abs_zero] at hq
    linarith only [hb,hgap,hq,mul_le_mul_of_nonneg_left hr (sub_nonneg.mpr ht1.le)]
  · have hq := D.barrierK m ht ht1 zero_le_one le_rfl
    rw [abs_of_nonneg (by linarith only [h] :
        0 ≤ (2+b+1)*D.theta m-2*1*(D.Q-D.theta m))] at hq
    linarith only [hb,hgap,hq,mul_le_mul_of_nonneg_left hw
      (show 0 ≤ 2+b+1 by linarith only [hp])]

theorem force_oneK {t c : ℝ} {d : (Fin k) → ℝ} {r : ℕ} {m : (Fin k)}
    (ht : 1 < t) (hc : 0 < c) (hd : D.admissible d)
    (he : D.Escapes d r (pick m) t) (ha : c < |D.alpha (D.row r) m|) :
    H t c < d m := by
  have hcoef : D.coeff (D.row r) (pick m) = D.alpha (D.row r) m := by simp [coeff,pick,ite_mul]
  rw [← hcoef] at ha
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

variable (π : Equiv.Perm (Fin k))

def orientationK (j : (Fin k)) := signR (D.theta (π j))

lemma abs_orientationK (j : (Fin k)) : |D.orientationK π j| = 1 := abs_signR _

/-- Change coordinates of X, keeping the rows, including the limit row, fixed. -/
def reorderK : Model (Fin k) X where
  ev j n := D.orientationK π j • D.ev (π j) n
  tail j N := D.orientationK π j • D.tail (π j) N
  row := D.row
  infRow := D.infRow
  rho := D.rho
  eval_tail := by
    intro j k N n
    rw [LinearMap.smul_apply,map_smul,smul_eq_mul,smul_eq_mul,D.eval_tail]
    simp only [π.injective.eq_iff]
    by_cases h : j = k ∧ N ≤ n
    · rw [if_pos h,h.1,mul_one]
      unfold orientationK signR
      split <;> norm_num
    · simp [h]
  converges := D.converges
  upper := by
    intro f h i
    apply D.upper f _ i
    intro k n
    obtain ⟨j,rfl⟩ := π.surjective k
    simpa only [LinearMap.smul_apply,smul_eq_mul,abs_mul,abs_orientationK,one_mul] using h j n
  lower := by
    intro f j n c h
    apply D.lower f (π j) n c
    simpa only [LinearMap.smul_apply,smul_eq_mul,abs_mul,abs_orientationK,one_mul] using h

lemma reorderK_theta (j : (Fin k)) : (D.reorderK π).theta j = |D.theta (π j)| := by
  have ht := (D.tail_limit D.inf_bd (π j)).const_mul (D.orientationK π j)
  apply tendsto_nhds_unique ((D.reorderK π).tail_limit (D.reorderK π).inf_bd j)
  change Tendsto (fun n => D.infRow (D.orientationK π j • D.tail (π j) n))
    atTop (𝓝 |D.theta (π j)|)
  simp only [map_smul,smul_eq_mul]
  rw [← signR_mul (D.theta (π j))]
  exact ht

lemma reorderK_lift (hl : D.CanLift) : (D.reorderK π).CanLift := by
  intro I g hg
  obtain ⟨f,p,hu,hc,hω,hg'⟩ := hl I g hg
  refine ⟨f,fun j => D.orientationK π j*p (π j),?_,?_,hω,hg'⟩
  · intro j n
    change |(D.orientationK π j • D.ev (π j) n) f| ≤ 1
    rw [LinearMap.smul_apply,smul_eq_mul,abs_mul,abs_orientationK,one_mul]
    exact hu _ _
  · intro j
    exact (hc (π j)).const_mul (D.orientationK π j)

end MixedTails.Model
end

/-! ## Concrete model on k sequences -/

open Filter Topology
open scoped OnePoint
noncomputable section
namespace MixedTails
variable {k : ℕ}

def tailK (j : Fin k) (N : ℕ) : (Pairs.Blocks k) :=
  fun k => if j = k then cut N else 0

def modelK (T : (Pairs.Blocks k) →L[ℝ] Seq) (hT : ∀ f, ‖f‖ ≤ ‖T f‖) : Model (Fin k) (Pairs.Blocks k) where
  ev j n := (evalSeq n).comp (LinearMap.proj j)
  tail := tailK
  row i := (evalSeq i).comp T.toLinearMap
  infRow := (evalSeq ∞).comp T.toLinearMap
  rho := ‖T‖
  eval_tail := by
    intro j k N n
    change tailK j N k n = _
    by_cases hj : j = k <;> simp [tailK,hj,cut_val]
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

theorem liftK (T : (Pairs.Blocks k) →L[ℝ] Seq) (hT : ∀ f, ‖f‖ ≤ ‖T f‖)
    (hs : Function.Surjective T) : (modelK T hT).CanLift := by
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

/-! ## The two smallest coefficients for k at least four -/

open Filter Topology
noncomputable section
namespace MixedTails
namespace Model
variable {k : ℕ} {X : Type*} [AddCommGroup X] [Module ℝ X] (D : Model (Fin k) X)

private lemma two_sum {m n : Fin k} (hmn : m ≠ n) (f : Fin k → ℝ) (hf : ∀ i, 0 ≤ f i) :
    f m + f n ≤ ∑ j, f j := by
  have h := Finset.sum_le_sum_of_subset_of_nonneg (f := f)
    (Finset.subset_univ ({m,n} : Finset _)) (fun j _ _ => hf j)
  simpa [hmn] using h

private lemma half_hit {b : ℝ} (hb : b*b = 3) (hp : 0 < b)
    (ht : D.rho < 2+b) (he : D.Q < b) (i : Fin k) (hi : 0 ≤ D.theta i)
    (hy : D.theta i < 1/3) (hs : 3*D.theta i ≤ D.Q) :
    ∃ r : ℕ, (2+b)/2 < |D.alpha (D.row r) i| := by
  have ho : D.other i (pick i) = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    by_cases hj : j = i <;> simp [hj,pick]
  have hv : ∀ j, |pick i j| ≤ 1 := by
    intro j; unfold pick; split <;> norm_num
  have hD : 0 < 2+b-D.Q-2+2*D.theta i := by linarith only [he,hi]
  have hv2 : (2+b)/2 ≤ (2+b-D.Q+2*D.other i (pick i))/(2+b-D.Q-2+2*D.theta i) := by
    rw [ho,le_div_iff₀ hD]
    have h1 : 1 ≤ b := by linarith only [(root_bound hb hp).1]
    linarith only [hb,hy,mul_le_mul_of_nonneg_left hs hp.le,
      mul_le_mul_of_nonneg_right h1 hi]
  obtain ⟨r,hr⟩ := D.lemma_one i (pick i) (by simp [pick]) hv hi
    (by linarith only [hy]) ho.ge (ho.trans_le hi) _ ht hD
  exact ⟨r,by simpa [pick,ite_mul] using hv2.trans_lt hr⟩

private lemma two_min (hk : 4 ≤ k) (hnn : ∀ i, 0 ≤ D.theta i) :
    ∃ m n, m ≠ n ∧ D.theta m ≤ D.theta n ∧ D.theta m + 3*D.theta n ≤ D.Q := by
  letI : NeZero k := ⟨by omega⟩
  obtain ⟨m,_,hm⟩ := Finset.exists_min_image Finset.univ D.theta Finset.univ_nonempty
  let E := Finset.univ.erase m
  have hcard : 3 ≤ E.card := by
    unfold E
    rw [Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,Fintype.card_fin]
    omega
  obtain ⟨n,hn,hmin⟩ := Finset.exists_min_image E D.theta (Finset.card_pos.mp (by omega))
  refine ⟨m,n,(Finset.mem_erase.mp hn).1.symm,hm n (Finset.mem_univ _),?_⟩
  have hsum : ∑ _j ∈ E, D.theta n ≤ ∑ j ∈ E, D.theta j :=
    Finset.sum_le_sum hmin
  rw [Finset.sum_const,nsmul_eq_mul] at hsum
  have h3 : (3:ℝ) ≤ E.card := by exact_mod_cast hcard
  have hsmall := (mul_le_mul_of_nonneg_right h3 (hnn n)).trans hsum
  have hmass : 0 ≤ D.mass D.infRow :=
    Finset.sum_nonneg fun _ _ => tsum_nonneg fun _ => abs_nonneg _
  have hjoin : D.theta m + ∑ j ∈ E, D.theta j = ∑ j, D.theta j :=
    Finset.add_sum_erase _ _ (Finset.mem_univ _)
  unfold Q
  linarith only [hmass,hjoin,hsmall]

private theorem large_positive (hk : 4 ≤ k) (hl : D.CanLift) (hnn : ∀ i, 0 ≤ D.theta i)
    {b : ℝ} (hb : b*b = 3) (hp : 0 < b) : 2+b ≤ D.rho := by
  by_contra! ht
  have ht1 : 1 < 2+b := by linarith only [hp]
  obtain ⟨m,n,hmn,hxy,hsum⟩ := D.two_min hk hnn
  have hx := hnn m
  have hy := hnn n
  have hlow : 1 ≤ D.Q := by
    obtain ⟨d,hd,_⟩ := D.finite_signs hl _ ht ht1 ∅ (fun _ => pick m)
    have h := Finset.sum_nonneg (s := Finset.univ)
      (f := fun j => D.theta j * d j) (fun j _ => mul_nonneg (hnn j) (hd.1 j).1)
    linarith only [h,hd.2]
  obtain ⟨hbl,hbu⟩ := root_bound hb hp
  have hr : D.Q-D.theta m < 1 := by
    rcases D.alternativeK m hb hp ht hx with h|h
    · exact h
    · linarith only [h,hbu,hxy,hsum]
  have hy1 : D.theta n < 1/3 := by linarith only [hr,hsum]
  have he : D.Q < b := by linarith only [hr,hxy,hy1,hbl]
  obtain ⟨r,hR⟩ := D.half_hit hb hp ht he m hx (hxy.trans_lt hy1)
    (by linarith only [hsum,hx,hxy])
  obtain ⟨s,hS⟩ := D.half_hit hb hp ht he n hy hy1 (by linarith only [hsum,hx])
  have hrs : r ≠ s := by
    intro h; subst s
    have hu := D.row_total (D.row_bd r)
    have hw := two_sum hmn (fun i => |D.alpha (D.row r) i|) (fun _ => abs_nonneg _)
    have hz : 0 ≤ D.mass (D.row r) :=
      Finset.sum_nonneg fun _ _ => tsum_nonneg fun _ => abs_nonneg _
    linarith only [hu,hw,hz,hR,hS,ht]
  let v := fun i => if i = r then pick m else pick n
  obtain ⟨d,hd,hw⟩ := D.finite_signs hl _ ht ht1 {r,s} v
  have hr' : D.Escapes d r (pick m) (2+b) := by simpa [v] using hw r (by simp)
  have hs' : D.Escapes d s (pick n) (2+b) := by simpa [v,hrs.symm] using hw s (by simp)
  have hc : 0 < (2+b)/2 := by linarith only [hp]
  have hH : 1/2 < H (2+b) ((2+b)/2) := by
    unfold H
    rw [lt_sub_comm,div_lt_iff₀ hc]
    linarith only [hbu]
  have hm := hH.trans (D.force_oneK ht1 hc hd hr' hR)
  have hn := hH.trans (D.force_oneK ht1 hc hd hs' hS)
  have hw' := (two_sum hmn (fun i => D.theta i*d i)
    (fun i => mul_nonneg (hnn i) (hd.1 i).1)).trans hd.2
  linarith only [hw',hr,hxy,mul_le_mul_of_nonneg_left hm.le hx,
    mul_le_mul_of_nonneg_left hn.le hy]

theorem large_lower (hk : 4 ≤ k) (hl : D.CanLift) : 2+Real.sqrt 3 ≤ D.rho := by
  let π := Equiv.refl (Fin k)
  apply (D.reorderK π).large_positive hk (D.reorderK_lift π hl) _
    (Real.mul_self_sqrt (by norm_num)) (by positivity)
  intro j
  rw [D.reorderK_theta]
  exact abs_nonneg _
end Model

theorem large_distortion {k : ℕ} (hk : 4 ≤ k) (T : (Pairs.Blocks k) ≃L[ℝ] Seq) :
    2+Real.sqrt 3 ≤ distortion T := by
  letI : NeZero k := ⟨by omega⟩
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
    have hf := hT (1 : (Pairs.Blocks k))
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
  have h := (modelK S hS).large_lower hk (liftK S hS hs)
  unfold S at h
  have he := ContinuousLinearMap.opNorm_smul_le a T.toContinuousLinearMap
  rw [Real.norm_eq_abs,abs_of_nonneg h0,mul_comm a] at he
  exact h.trans he

theorem finite_distortion {k : ℕ} (hk : 3 ≤ k) (T : Pairs.Blocks k ≃L[ℝ] Seq) :
    2+Real.sqrt 3 ≤ distortion T := by
  by_cases h : k = 3
  · subst k; exact distortion_lower_bound T
  · exact large_distortion (by omega) T

end MixedTails
end

/-! ## Arbitrary finite ordinal intervals and their exact distance -/

open Filter Topology Ordinal
open scoped OnePoint
noncomputable section
namespace MixedTails
namespace Interval
abbrev Kk (k : ℕ) := Set.Icc (1 : O) (W * (k : O))
def startK {k : ℕ} (i : Fin k) := W * (i.val : O)

lemma step_nat (i : ℕ) : W * (i : O) + W = W * ((i+1 : ℕ) : O) := by
  rw [Ordinal.natCast_succ,Ordinal.mul_succ]

lemma increasing_nat {i j : ℕ} (h : i ≤ j) : W * (i : O) ≤ W * (j : O) :=
  mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h) omega0_pos.le

lemma exists_block (k : ℕ) {a : O} (ha : 0 < a) (h : a ≤ W*(k : O)) :
    ∃ i : ℕ, i < k ∧ ∃ s : I, block (W*(i : O)) s = a := by
  induction k with
  | zero =>
    rw [Nat.cast_zero,mul_zero] at h
    exact (not_lt_of_ge h ha).elim
  | succ k ih =>
    rcases le_or_gt a (W * (k : O)) with h'|h'
    · obtain ⟨i,hi,hs⟩ := ih h'
      exact ⟨i,Nat.lt_succ_of_lt hi,hs⟩
    · exact ⟨k,Nat.lt_succ_self k,block_onto h' (by rw [step_nat]; exact h)⟩

variable {k : ℕ}

def joinK (q : Fin k × I) : Kk k := ⟨block (startK q.1) q.2,by
  obtain ⟨hl,hr⟩ := block_range (startK q.1) q.2
  refine ⟨Ordinal.one_le_iff_ne_zero.mpr (ne_of_gt (lt_of_le_of_lt (show (0:O) ≤ _ from bot_le) hl)),
    hr.trans ?_⟩
  unfold startK
  rw [step_nat]
  exact increasing_nat q.1.isLt⟩

lemma joinK_lt (i j : Fin k) (s t : I) (h : i < j) :
    block (startK i) s < block (startK j) t := by
  have hh : startK i + W ≤ startK j := by
    unfold startK
    rw [step_nat]
    exact increasing_nat h
  exact ((block_range _ _).2.trans hh).trans_lt (block_range _ _).1

lemma joinK_inj : Function.Injective (joinK (k:=k)) := by
  rintro ⟨i,s⟩ ⟨j,t⟩ h
  have hh : block (startK i) s = block (startK j) t := congrArg Subtype.val h
  rcases lt_trichotomy i j with hi|hi|hi
  · exact ((joinK_lt i j s t hi).ne hh).elim
  · subst j; rw [block_inj _ hh]
  · exact ((joinK_lt j i t s hi).ne' hh).elim

lemma joinK_surj : Function.Surjective (joinK (k:=k)) := by
  rintro ⟨a,hl,hr⟩
  obtain ⟨i,hi,s,hs⟩ := exists_block k (lt_of_lt_of_le zero_lt_one hl) hr
  exact ⟨(⟨i,hi⟩,s),Subtype.ext hs⟩

def decomposeK (k : ℕ) : (Fin k × I) ≃ₜ Kk k :=
  Continuous.homeoOfEquivCompactToT2 (f:=Equiv.ofBijective joinK ⟨joinK_inj,joinK_surj⟩) (by
    change Continuous joinK
    apply Continuous.subtype_mk
    exact continuous_prod_of_discrete_left.mpr fun i => (block (startK i)).continuous)

end Interval
open Interval

def readBlocksK (k : ℕ) : C(Kk k,ℝ) ≃ₗᵢ[ℝ] (Pairs.Blocks k) where
  toFun f j := ⟨fun s => f ((decomposeK k) (j,s)),
    f.continuous.comp ((decomposeK k).continuous.comp (continuous_const.prodMk continuous_id))⟩
  invFun x := ⟨fun a => x ((decomposeK k).symm a).1 ((decomposeK k).symm a).2,by
    have hc : Continuous (fun q : Fin k × I => x q.1 q.2) :=
      continuous_prod_of_discrete_left.mpr fun j => (x j).continuous
    exact hc.comp (decomposeK k).symm.continuous⟩
  left_inv := by
    intro f; ext a
    change f ((decomposeK k) (((decomposeK k).symm a).1,((decomposeK k).symm a).2)) = f a
    rw [Prod.mk.eta,(decomposeK k).apply_symm_apply]
  right_inv := by
    intro x; ext j s
    change x ((decomposeK k).symm ((decomposeK k) (j,s))).1 ((decomposeK k).symm ((decomposeK k) (j,s))).2 = x j s
    rw [(decomposeK k).symm_apply_apply]
  map_add' := by intro f g; rfl
  map_smul' := by intro k f; rfl
  norm_map' := by
    intro f
    let x : (Pairs.Blocks k) := fun j => ⟨fun s => f ((decomposeK k) (j,s)),
      f.continuous.comp ((decomposeK k).continuous.comp (continuous_const.prodMk continuous_id))⟩
    change ‖x‖ = ‖f‖
    apply le_antisymm
    · apply (pi_norm_le_iff_of_nonneg (norm_nonneg f)).mpr
      exact fun j => ((x j).norm_le (norm_nonneg f)).mpr fun s => f.norm_coe_le_norm _
    · apply (f.norm_le (norm_nonneg x)).mpr
      intro a
      obtain ⟨⟨j,s⟩,rfl⟩ := (decomposeK k).surjective a
      exact ((x j).norm_coe_le_norm s).trans (norm_le_pi_norm x j)

theorem ordinal_distortion_finite {k : ℕ} (hk : 3 ≤ k) (T : C(Kk k,ℝ) ≃L[ℝ] Seq) :
    2+Real.sqrt 3 ≤ distortion T :=
  (finite_distortion hk _).trans (precompose_le (readBlocksK k).symm T)

theorem attained_finite (k : ℕ) (hk : 3 ≤ k) :
    ∃ T : C(Kk k,ℝ) ≃L[ℝ] Seq, distortion T = 2+Real.sqrt 3 := by
  obtain ⟨q,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
  have hq : 0 < q := by omega
  refine ⟨(readBlocksK (q+1)).toContinuousLinearEquiv.trans (Pairs.iso hq),
    le_antisymm ?_ (ordinal_distortion_finite hk _)⟩
  exact (precompose_le (readBlocksK _) (Pairs.iso hq)).trans_eq (Pairs.attained hq)

theorem exact_finite (k : ℕ) (hk : 3 ≤ k) :
    sInf (Set.range (distortion
      (E:=C(Set.Icc (1:Ordinal.{0}) (Ordinal.omega0*(k : Ordinal.{0})),ℝ))
      (F:=C(OnePoint ℕ,ℝ)))) = 2+Real.sqrt 3 := by
  have hL : ∀ a ∈ Set.range (distortion (E:=C(Kk k,ℝ)) (F:=Seq)), 2+Real.sqrt 3 ≤ a := by
    rintro a ⟨T,rfl⟩; exact ordinal_distortion_finite hk T
  have mem : 2+Real.sqrt 3 ∈ Set.range (distortion (E:=C(Kk k,ℝ)) (F:=Seq)) :=
    attained_finite k hk
  exact le_antisymm (csInf_le ⟨2+Real.sqrt 3,hL⟩ mem) (le_csInf ⟨_,mem⟩ hL)

theorem exact_finite_extended (k : ℕ) (hk : 3 ≤ k) :
    banachMazur C(Set.Icc (1:Ordinal.{0}) (Ordinal.omega0*(k : Ordinal.{0})),ℝ)
      C(OnePoint ℕ,ℝ) = ENNReal.ofReal (2+Real.sqrt 3) := by
  apply le_antisymm _ (le_iInf fun T => ENNReal.ofReal_le_ofReal (ordinal_distortion_finite hk T))
  obtain ⟨T,hT⟩ := attained_finite k hk
  rw [← hT]
  exact iInf_le (fun A => ENNReal.ofReal (distortion A)) T

end MixedTails
end

#print axioms MixedTails.Model.large_lower
#print axioms MixedTails.finite_distortion
#print axioms MixedTails.Interval.decomposeK
#print axioms MixedTails.readBlocksK
#print axioms MixedTails.ordinal_distortion_finite
#print axioms MixedTails.attained_finite
#print axioms MixedTails.exact_finite
#print axioms MixedTails.exact_finite_extended
