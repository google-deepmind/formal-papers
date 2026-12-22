module

public import PaperLib.InformationTheory.RateDistortion.Geometry
public import PaperLib.InformationTheory.RateDistortion.Operational
public import PaperLib.InformationTheory.ChannelCapacity.CodingTheorem

import Mathlib.Analysis.Convex.Mul
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Random-Coding Achievability for Direct Rate-Distortion

Non-asymptotic random-coding covering bound and asymptotic excess- and average-distortion
achievability theorems for finite-alphabet i.i.d. direct lossy source coding under separable
block distortions, proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- `InformationTheory.sum_pi_centered_sq`,
  `InformationTheory.exists_lossySourceCode_directExcessProb_le`,
  `InformationTheory.isDirectExcessAchievable_of_rateDistortion_le`,
  `InformationTheory.opDirectExcessRDF_le_rateDistortion`,
  `InformationTheory.opDirectRDF_le_rateDistortion`.

## References

* Photios A. Stavrou, Yanina Shkel, Marios Kountouris, *Indirect Rate Distortion Functions with
  $f$-Separable Distortion Criterion*, arXiv:2305.10549 (2023) (source licensed under CC BY
  4.0).
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open Filter Set

namespace InformationTheory

/-! ### Auxiliary product-measure moments and covering inequality -/

section ProductMomentsAndCovering

private lemma piSplit_toReal_rd {ι α : Type*} [Fintype ι] [DecidableEq ι] (μ : PMF α) (i : ι)
    (a : α) (rest : {k // k ≠ i} → α) :
    (PMF.pi (fun _ : ι ↦ μ) ((Equiv.piSplitAt i (fun _ ↦ α)).symm (a, rest))).toReal =
      (μ a).toReal * (PMF.pi (fun _ : {k // k ≠ i} ↦ μ) rest).toReal := by
  let eqv := (Equiv.piSplitAt i (fun _ ↦ α)).symm
  rw [PMF.pi_apply, PMF.pi_apply, ENNReal.toReal_prod, ENNReal.toReal_prod,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  have hi : eqv (a, rest) i = a := by simp [eqv]
  rw [hi]
  congr 1
  rw [← Finset.prod_coe_sort (Finset.univ.erase i)]
  let esub : ↥(Finset.univ.erase i) ≃ {k : ι // k ≠ i} :=
    { toFun := fun k ↦ ⟨k.val, (Finset.mem_erase.mp k.property).1⟩
      invFun := fun k ↦ ⟨k.val, Finset.mem_erase.mpr ⟨k.property, Finset.mem_univ _⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [← esub.symm.prod_comp]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  have hk : eqv (a, rest) k.val = rest k := by simp [eqv, k.property]
  change (μ (eqv (a, rest) k.val)).toReal = (μ (rest k)).toReal
  rw [hk]

private lemma sum_pi_eval_mul_rd {α : Type*} [Fintype α] (n : ℕ) (μ : PMF α) (g : α → ℝ)
    (i : Fin n) :
    (∑ w : Fin n → α, (PMF.pi (fun _ : Fin n ↦ μ) w).toReal * g (w i)) =
      ∑ a : α, (μ a).toReal * g a := by
  let eqv := (Equiv.piSplitAt i (fun _ : Fin n ↦ α)).symm
  rw [← eqv.sum_comp, Fintype.sum_prod_type]
  have hterm : ∀ (a : α) (rest : {k : Fin n // k ≠ i} → α),
      (PMF.pi (fun _ : Fin n ↦ μ) (eqv (a, rest))).toReal * g (eqv (a, rest) i) =
        ((μ a).toReal * g a) * (PMF.pi (fun _ : {k // k ≠ i} ↦ μ) rest).toReal := fun a rest ↦ by
    have hi : eqv (a, rest) i = a := by simp [eqv]
    rw [hi, piSplit_toReal_rd μ i a rest]
    ring
  simp_rw [hterm, ← Finset.mul_sum, (PMF.pi (fun _ : {k : Fin n // k ≠ i} ↦ μ)).sum_toReal_eq_one,
    mul_one]

private lemma sum_pi_pair_mul_rd {α : Type*} [Fintype α] {n : ℕ} (μ : PMF α) {i j : Fin n}
    (hne : j ≠ i) (G : α → α → ℝ) :
    (∑ w : Fin n → α, (PMF.pi (fun _ : Fin n ↦ μ) w).toReal * G (w i) (w j)) =
      ∑ a : α, ∑ b : α, (μ a).toReal * (μ b).toReal * G a b := by
  let eqv1 := (Equiv.piSplitAt i (fun _ : Fin n ↦ α)).symm
  let j₀ : {k : Fin n // k ≠ i} := ⟨j, hne⟩
  rw [← eqv1.sum_comp, Fintype.sum_prod_type]
  have hs1 : ∀ (a : α) (rest : {k : Fin n // k ≠ i} → α),
      (PMF.pi (fun _ : Fin n ↦ μ) (eqv1 (a, rest))).toReal *
          G (eqv1 (a, rest) i) (eqv1 (a, rest) j) =
        (μ a).toReal * ((PMF.pi (fun _ : {k // k ≠ i} ↦ μ) rest).toReal * G a (rest j₀)) :=
    fun a rest ↦ by
      have h1 : eqv1 (a, rest) i = a := by simp [eqv1]
      have h2 : eqv1 (a, rest) j = rest j₀ := by simp [eqv1, j₀, hne]
      rw [h1, h2, piSplit_toReal_rd μ i a rest]
      ring
  simp_rw [hs1, ← Finset.mul_sum]
  let eqv2 := (Equiv.piSplitAt j₀ (fun _ : {k : Fin n // k ≠ i} ↦ α)).symm
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have h2 : (∑ rest : {k : Fin n // k ≠ i} → α,
      (PMF.pi (fun _ : {k // k ≠ i} ↦ μ) rest).toReal * G a (rest j₀)) =
      ∑ b : α, (μ b).toReal * G a b := by
    rw [← eqv2.sum_comp, Fintype.sum_prod_type]
    have hs2 : ∀ (b : α) (rest2 : {u // u ≠ j₀} → α),
        (PMF.pi (fun _ : {k // k ≠ i} ↦ μ) (eqv2 (b, rest2))).toReal *
            G a (eqv2 (b, rest2) j₀) =
          ((μ b).toReal * G a b) * (PMF.pi (fun _ : {u // u ≠ j₀} ↦ μ) rest2).toReal :=
      fun b rest2 ↦ by
        have hj0 : eqv2 (b, rest2) j₀ = b := by simp [eqv2]
        rw [hj0, piSplit_toReal_rd μ j₀ b rest2]
        ring
    simp_rw [hs2, ← Finset.mul_sum, (PMF.pi (fun _ : {u // u ≠ j₀} ↦ μ)).sum_toReal_eq_one,
      mul_one]
  rw [h2, Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ ↦ by ring

/-- **Variance of an i.i.d. centered sum**: for a discrete distribution `μ : PMF α` and a
zero-mean function `g : α → ℝ` (`∑ a, (μ a).toReal * g a = 0`), the second moment of
`w ↦ ∑ i : Fin n, g (w i)` under `PMF.pi (fun _ : Fin n ↦ μ)` equals
`n * ∑ a, (μ a).toReal * g a ^ 2`. -/
theorem sum_pi_centered_sq {α : Type*} [Fintype α] (n : ℕ) (μ : PMF α) {g : α → ℝ}
    (hmean : ∑ a : α, (μ a).toReal * g a = 0) :
    (∑ w : Fin n → α, (PMF.pi (fun _ : Fin n ↦ μ) w).toReal * (∑ i : Fin n, g (w i)) ^ 2) =
      (n : ℝ) * ∑ a : α, (μ a).toReal * (g a) ^ 2 := by
  have hexp : ∀ w : Fin n → α,
      (PMF.pi (fun _ : Fin n ↦ μ) w).toReal * (∑ i : Fin n, g (w i)) ^ 2 =
        ∑ i : Fin n, ∑ j : Fin n,
          (PMF.pi (fun _ : Fin n ↦ μ) w).toReal * (g (w i) * g (w j)) := fun w ↦ by
    rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
  simp_rw [hexp]
  rw [Finset.sum_comm]
  have houter : ∀ i : Fin n,
      (∑ w : Fin n → α, ∑ j : Fin n,
          (PMF.pi (fun _ : Fin n ↦ μ) w).toReal * (g (w i) * g (w j))) =
        ∑ a : α, (μ a).toReal * (g a) ^ 2 := fun i ↦ by
    rw [Finset.sum_comm]
    have hpair : ∀ j : Fin n,
        (∑ w : Fin n → α, (PMF.pi (fun _ : Fin n ↦ μ) w).toReal * (g (w i) * g (w j))) =
          if j = i then ∑ a : α, (μ a).toReal * (g a) ^ 2 else 0 := fun j ↦ by
      by_cases hji : j = i
      · subst hji
        simp only [↓reduceIte, ← sq]
        exact sum_pi_eval_mul_rd n μ (fun a ↦ (g a) ^ 2) j
      · simp only [hji, ↓reduceIte]
        rw [sum_pi_pair_mul_rd μ hji (fun a b ↦ g a * g b)]
        have hfac : ∀ a : α, (∑ b : α, (μ a).toReal * (μ b).toReal * (g a * g b)) =
            ((μ a).toReal * g a) * ∑ b : α, (μ b).toReal * g b := fun a ↦ by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun b _ ↦ by ring
        simp_rw [hfac, ← Finset.sum_mul, hmean, zero_mul]
    simp_rw [hpair]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  simp_rw [houter]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Convexity covering bound `(1 - u * v) ^ M ≤ (1 - u) + Real.exp (-M * v)` for
`u ∈ [0, 1]`, `v ∈ [0, 1]`, and `M : ℕ` (Berger's random-coding covering lemma). -/
private lemma one_sub_mul_pow_le {u v : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (_hv0 : 0 ≤ v) (hv1 : v ≤ 1) (M : ℕ) :
    (1 - u * v) ^ M ≤ (1 - u) + Real.exp (-(M : ℝ) * v) := by
  have hconv := (convexOn_pow (𝕜 := ℝ) M).2 (show (1 : ℝ) ∈ Ici 0 by norm_num)
    (show 1 - v ∈ Ici (0 : ℝ) by exact sub_nonneg.mpr hv1) (sub_nonneg.mpr hu1) hu0 (by ring)
  simp only [smul_eq_mul, one_pow, mul_one] at hconv
  have harg : 1 - u + u * (1 - v) = 1 - u * v := by ring
  rw [harg] at hconv
  have hexp : (1 - v) ^ M ≤ Real.exp (-(M : ℝ) * v) := by
    have h1 : 1 - v ≤ Real.exp (-v) := by linarith [Real.add_one_le_exp (-v)]
    calc (1 - v) ^ M
        ≤ (Real.exp (-v)) ^ M := pow_le_pow_left₀ (sub_nonneg.mpr hv1) h1 M
      _ = Real.exp (-(M : ℝ) * v) := by
          rw [← Real.exp_natCast_mul]
          ring_nf
  have hpow_le : u * (1 - v) ^ M ≤ Real.exp (-(M : ℝ) * v) :=
    (mul_le_of_le_one_left (pow_nonneg (sub_nonneg.mpr hv1) M) hu1).trans hexp
  linarith

end ProductMomentsAndCovering

/-! ### Shannon random-coding achievability for direct rate-distortion -/

section DirectAchievability

variable {Z Y : Type*} [Fintype Z] [Fintype Y]

private def prodFunEquivRD (n : ℕ) (Z Y : Type*) :
    ((Fin n → Z) × (Fin n → Y)) ≃ (Fin n → Z × Y) where
  toFun zy i := (zy.1 i, zy.2 i)
  invFun w := (fun i ↦ (w i).1, fun i ↦ (w i).2)
  left_inv _ := rfl
  right_inv _ := rfl

private lemma pos_of_prod_pos_rd {n : ℕ} {u : Fin n → ℝ} (hu : ∀ j, 0 ≤ u j)
    (hprod : 0 < ∏ j : Fin n, u j) (i : Fin n) : 0 < u i :=
  lt_of_le_of_ne (hu i) (Ne.symm fun h0 ↦ hprod.ne' (Finset.prod_eq_zero (Finset.mem_univ i) h0))

/-- **Non-asymptotic random-coding covering bound for direct lossy source coding**: for any finite
source `q : PMF Z`, test channel `W : DiscreteChannel Z Y` with `expectedDistortion q W d ≤ D`,
blocklength `1 ≤ n`, codebook size `1 ≤ M`, distortion slack `0 < γ`, and rate slack `0 < η`,
there exists an `(n, M)` code `C` whose excess probability above `D + γ` is bounded by explicit
`O(1/n)` Chebyshev terms plus `exp(-M * exp(-n * (I(q, W) + η)))`. -/
theorem exists_lossySourceCode_directExcessProb_le {n M : ℕ} (hn : 1 ≤ n)
    (hM : 1 ≤ M) (q : PMF Z) (W : DiscreteChannel Z Y) (d : Z → Y → ℝ) {D γ η : ℝ}
    (hW : expectedDistortion q W d ≤ D) (hγ : 0 < γ) (hη : 0 < η) :
    ∃ C : LossySourceCode Z Y n M,
      directExcessProb q (separableBlockDistortion n d) (D + γ) C ≤
        (∑ w : Z × Y, (channelJointPMF q W w).toReal *
            (d w.1 w.2 - expectedDistortion q W d) ^ 2) / ((n : ℝ) * γ ^ 2) +
          (Real.log 2) ^ 2 * channelInfoVariance q W / ((n : ℝ) * η ^ 2) +
          Real.exp (-(M : ℝ) * Real.exp (-(n : ℝ) * (channelMutualInfoNat q W + η))) := by
  classical
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  let m₀ : Fin M := ⟨0, hM⟩
  let qY : PMF Y := channelOutputPMF q W
  let qYn : PMF (Fin n → Y) := iidProdLaw n qY
  let J : PMF (Z × Y) := channelJointPMF q W
  let Jn : PMF (Fin n → Z × Y) := PMF.pi fun _ : Fin n ↦ J
  let τ : ℝ := (n : ℝ) * (channelMutualInfoNat q W + η)
  let Ed : ℝ := expectedDistortion q W d
  let Vd : ℝ := ∑ w : Z × Y, (J w).toReal * (d w.1 w.2 - Ed) ^ 2
  have hDist_compl :
      (∑ w : Fin n → Z × Y,
          if D + γ < separableBlockDistortion n d (fun i ↦ (w i).1) (fun i ↦ (w i).2) then
            (Jn w).toReal else 0) ≤
        Vd / ((n : ℝ) * γ ^ 2) := by
    let gd : Z × Y → ℝ := fun u ↦ d u.1 u.2 - Ed
    have hgd_mean : ∑ u : Z × Y, (J u).toReal * gd u = 0 := by
      dsimp [gd, J, Ed]
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
        ← expectedDistortion_eq_sum_channelJointPMF, (channelJointPMF q W).sum_toReal_eq_one,
        one_mul, sub_self]
    have hvar := sum_pi_centered_sq n J hgd_mean
    have hnγ_pos : 0 < (n : ℝ) * γ := mul_pos hn_pos hγ
    have hpt : ∀ w : Fin n → Z × Y,
        (if D + γ < separableBlockDistortion n d (fun i ↦ (w i).1) (fun i ↦ (w i).2) then
            (Jn w).toReal else 0) * ((n : ℝ) * γ) ^ 2 ≤
          (Jn w).toReal * (∑ i : Fin n, gd (w i)) ^ 2 := fun w ↦ by
      split_ifs with hgt
      · rw [separableBlockDistortion_def, lt_div_iff₀ hn_pos] at hgt
        have hsum_gd : ∑ i : Fin n, gd (w i) =
            (∑ i : Fin n, d (w i).1 (w i).2) - (n : ℝ) * Ed := by
          dsimp [gd]
          simp [Finset.sum_sub_distrib]
        have hdiff : (n : ℝ) * γ ≤ ∑ i : Fin n, gd (w i) := by
          rw [hsum_gd]
          dsimp [Ed]
          nlinarith
        exact mul_le_mul_of_nonneg_left (by nlinarith [mul_self_le_mul_self hnγ_pos.le hdiff])
          ENNReal.toReal_nonneg
      · rw [zero_mul]
        exact mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)
    have hsum := (Finset.sum_le_sum fun w _ ↦ hpt w).trans_eq hvar
    rw [← Finset.sum_mul] at hsum
    rw [le_div_iff₀ (mul_pos hn_pos (sq_pos_of_pos hγ))]
    dsimp [Vd, gd] at hsum ⊢
    nlinarith
  have hInfo_compl :
      (∑ w : Fin n → Z × Y,
          if Real.exp τ * (qYn fun i ↦ (w i).2).toReal <
              (dmcExtend n W (fun i ↦ (w i).1) (fun i ↦ (w i).2)).toReal then
            (Jn w).toReal else 0) ≤
        (Real.log 2) ^ 2 * channelInfoVariance q W / ((n : ℝ) * η ^ 2) := by
    let gi : Z × Y → ℝ := fun u ↦
      Real.log 2 * channelInfoDensity q W u - channelMutualInfoNat q W
    have hgi_mean : ∑ u : Z × Y, (J u).toReal * gi u = 0 := by
      dsimp [gi, J]
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← mul_assoc, mul_comm _ (Real.log 2), mul_assoc,
        ← Finset.mul_sum, sum_channelJointPMF_mul_channelInfoDensity,
        ← channelMutualInfoNat_eq_log_two_mul_channelMutualInfo, ← Finset.sum_mul,
        (channelJointPMF q W).sum_toReal_eq_one, one_mul, sub_self]
    have hgi_var : ∑ u : Z × Y, (J u).toReal * (gi u) ^ 2 =
        (Real.log 2) ^ 2 * channelInfoVariance q W := by
      rw [channelInfoVariance_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      dsimp [gi, J]
      rw [channelMutualInfoNat_eq_log_two_mul_channelMutualInfo]
      ring
    have hvar := (sum_pi_centered_sq n J hgi_mean).trans (by rw [hgi_var])
    have hnη_pos : 0 < (n : ℝ) * η := mul_pos hn_pos hη
    have hpt : ∀ w : Fin n → Z × Y,
        (if Real.exp τ * (qYn fun i ↦ (w i).2).toReal <
              (dmcExtend n W (fun i ↦ (w i).1) (fun i ↦ (w i).2)).toReal then
            (Jn w).toReal else 0) * ((n : ℝ) * η) ^ 2 ≤
          (Jn w).toReal * (∑ i : Fin n, gi (w i)) ^ 2 := fun w ↦ by
      split_ifs with hgt
      · rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := Jn w)) with hJ0 | hJ_pos
        · simp [← hJ0]
        · let zf : Fin n → Z := fun i ↦ (w i).1
          let yf : Fin n → Y := fun i ↦ (w i).2
          have hJ_eq : Jn w =
              channelJointPMF (PMF.pi fun _ : Fin n ↦ q) (dmcExtend n W) (zf, yf) :=
            (channelJointPMF_pi_dmcExtend_apply n q W zf yf).symm
          have hprod : 0 < (∏ j : Fin n, (q (zf j)).toReal) *
              (∏ j : Fin n, (W (zf j) (yf j)).toReal) := by
            rw [hJ_eq, channelJointPMF_apply, PMF.pi_apply, dmcExtend_apply, PMF.pi_apply,
              ENNReal.toReal_mul, ENNReal.toReal_prod, ENNReal.toReal_prod] at hJ_pos
            exact hJ_pos
          have hq_pos := pos_of_prod_pos_rd (fun _ ↦ ENNReal.toReal_nonneg)
            (pos_of_mul_pos_left hprod (Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg))
          have hw_pos := pos_of_prod_pos_rd (fun _ ↦ ENNReal.toReal_nonneg)
            (pos_of_mul_pos_right hprod (Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg))
          have hqy_pos : ∀ i : Fin n, 0 < (qY (yf i)).toReal := fun i ↦ by
            dsimp [qY]
            rw [toReal_channelOutputPMF_apply]
            exact lt_of_lt_of_le (mul_pos (hq_pos i) (hw_pos i))
              (Finset.single_le_sum (f := fun z' : Z ↦ (q z').toReal * (W z' (yf i)).toReal)
                (fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
                (Finset.mem_univ (zf i)))
          have hqyn_pos : 0 < (qYn yf).toReal := by
            dsimp [qYn]
            rw [toReal_iidProdLaw_apply]
            exact Finset.prod_pos fun i _ ↦ hqy_pos i
          have hratio_gt : Real.exp τ < (dmcExtend n W zf yf).toReal / (qYn yf).toReal :=
            (lt_div_iff₀ hqyn_pos).mpr hgt
          have hlog_gt := Real.log_lt_log (Real.exp_pos τ) hratio_gt
          rw [Real.log_exp] at hlog_gt
          have hsum_gi : ∑ i : Fin n, gi (w i) =
              Real.log ((dmcExtend n W zf yf).toReal / (qYn yf).toReal) -
                (n : ℝ) * channelMutualInfoNat q W := by
            have hlog_prod : Real.log ((dmcExtend n W zf yf).toReal / (qYn yf).toReal) =
                ∑ i : Fin n, Real.log ((W (zf i) (yf i)).toReal / (qY (yf i)).toReal) := by
              dsimp [qYn]
              rw [dmcExtend_apply, PMF.pi_apply, toReal_iidProdLaw_apply, ENNReal.toReal_prod,
                ← Finset.prod_div_distrib,
                Real.log_prod fun i _ ↦ (div_pos (hw_pos i) (hqy_pos i)).ne']
            rw [hlog_prod]
            dsimp [gi, zf, yf]
            simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul]
            congr 1
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [channelInfoDensity_def, Real.logb,
              mul_div_cancel₀ _ (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne']
          have hdiff : (n : ℝ) * η ≤ ∑ i : Fin n, gi (w i) := by
            rw [hsum_gi]
            dsimp [τ] at hlog_gt
            linarith
          exact mul_le_mul_of_nonneg_left (by nlinarith [mul_self_le_mul_self hnη_pos.le hdiff])
            hJ_pos.le
      · rw [zero_mul]
        exact mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)
    have hsum := (Finset.sum_le_sum fun w _ ↦ hpt w).trans_eq hvar
    rw [← Finset.sum_mul] at hsum
    rw [le_div_iff₀ (mul_pos hn_pos (sq_pos_of_pos hη))]
    nlinarith
  -- Step 2: Random codebook construction and union bound over `cb : Fin M → (Fin n → Y)`.
  let good : (Fin n → Z) → (Fin n → Y) → Prop := fun z y ↦
    separableBlockDistortion n d z y ≤ D + γ
  let typ : (Fin n → Z) → (Fin n → Y) → Prop := fun z y ↦
    good z y ∧ (dmcExtend n W z y).toReal ≤ Real.exp τ * (qYn y).toReal
  let codeOf : (Fin M → (Fin n → Y)) → LossySourceCode Z Y n M := fun cb ↦
    { encoder := fun z ↦
        if h : ∃ m : Fin M, good z (cb m) then Classical.choose h else m₀
      decoder := cb }
  have hcode_miss : ∀ (cb : Fin M → (Fin n → Y)) (z : Fin n → Z),
      D + γ < separableBlockDistortion n d z ((codeOf cb).reconstruct z) →
        ∀ m : Fin M, ¬ typ z (cb m) := fun cb z hbad m htyp ↦ by
    have hex : ∃ m' : Fin M, good z (cb m') := ⟨m, htyp.1⟩
    have hspec : good z (cb (Classical.choose hex)) := Classical.choose_spec hex
    have hrec : (codeOf cb).reconstruct z = cb (Classical.choose hex) := by
      simp [LossySourceCode.reconstruct_def, codeOf, hex]
    rw [hrec] at hbad
    exact hbad.not_ge hspec
  let μcb : PMF (Fin M → (Fin n → Y)) := PMF.pi fun _ : Fin M ↦ qYn
  let u : (Fin n → Z) → ℝ := fun z ↦
    ∑ y : Fin n → Y, if typ z y then (dmcExtend n W z y).toReal else 0
  have hu0 : ∀ z, 0 ≤ u z := fun z ↦
    Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]
  have hu1 : ∀ z, u z ≤ 1 := fun z ↦ by
    refine (Finset.sum_le_sum fun y _ ↦ ?_).trans_eq (dmcExtend n W z).sum_toReal_eq_one
    split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg]
  let ptyp : (Fin n → Z) → ℝ := fun z ↦
    ∑ y : Fin n → Y, if typ z y then (qYn y).toReal else 0
  have hptyp_nn : ∀ z, 0 ≤ ptyp z := fun z ↦
    Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]
  have hptyp_le_one : ∀ z, ptyp z ≤ 1 := fun z ↦ by
    refine (Finset.sum_le_sum fun y _ ↦ ?_).trans_eq qYn.sum_toReal_eq_one
    split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg]
  have hptyp_ge : ∀ z, Real.exp (-τ) * u z ≤ ptyp z := fun z ↦ by
    dsimp [u, ptyp]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun y _ ↦ ?_
    split_ifs with hty
    · have hle := hty.2
      calc Real.exp (-τ) * (dmcExtend n W z y).toReal
          ≤ Real.exp (-τ) * (Real.exp τ * (qYn y).toReal) :=
            mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le
        _ = (Real.exp (-τ) * Real.exp τ) * (qYn y).toReal := by ring
        _ = (qYn y).toReal := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    · simp
  have hcb_z : ∀ z : Fin n → Z,
      (∑ cb : Fin M → (Fin n → Y),
          (μcb cb).toReal *
            if D + γ < separableBlockDistortion n d z ((codeOf cb).reconstruct z) then 1 else 0) ≤
        (1 - u z) + Real.exp (-(M : ℝ) * Real.exp (-τ)) := fun z ↦ by
    have hind : ∀ cb : Fin M → (Fin n → Y),
        (if D + γ < separableBlockDistortion n d z ((codeOf cb).reconstruct z) then
            (1 : ℝ) else 0) ≤
          ∏ m : Fin M, (1 - if typ z (cb m) then (1 : ℝ) else 0) := fun cb ↦ by
      split_ifs with hbad
      · have hall := hcode_miss cb z hbad
        have hprod1 : (∏ m : Fin M, (1 - if typ z (cb m) then (1 : ℝ) else 0)) = 1 := by
          refine Finset.prod_eq_one fun m _ ↦ ?_
          simp [hall m]
        linarith
      · exact Finset.prod_nonneg fun _ _ ↦ by split_ifs <;> norm_num
    have hsum_prod :
        (∑ cb : Fin M → (Fin n → Y),
            (μcb cb).toReal * ∏ m : Fin M, (1 - if typ z (cb m) then (1 : ℝ) else 0)) =
          (1 - ptyp z) ^ M := by
      have hterm : ∀ cb : Fin M → (Fin n → Y),
          (μcb cb).toReal * ∏ m : Fin M, (1 - if typ z (cb m) then (1 : ℝ) else 0) =
            ∏ m : Fin M, (qYn (cb m)).toReal * (1 - if typ z (cb m) then (1 : ℝ) else 0) :=
        fun cb ↦ by
          dsimp [μcb]
          rw [ENNReal.toReal_prod, ← Finset.prod_mul_distrib]
      simp_rw [hterm, ← Fintype.prod_sum fun (m : Fin M) (y : Fin n → Y) ↦
        (qYn y).toReal * (1 - if typ z y then (1 : ℝ) else 0)]
      have hfactor :
          (∑ y : Fin n → Y, (qYn y).toReal * (1 - if typ z y then (1 : ℝ) else 0)) =
            1 - ptyp z := by
        simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, qYn.sum_toReal_eq_one,
          mul_ite, mul_one, mul_zero]
        rfl
      simp only [hfactor, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hle1 :
        (∑ cb : Fin M → (Fin n → Y),
            (μcb cb).toReal *
              if D + γ < separableBlockDistortion n d z ((codeOf cb).reconstruct z) then 1 else 0) ≤
          (1 - ptyp z) ^ M := by
      rw [← hsum_prod]
      exact Finset.sum_le_sum fun cb _ ↦ mul_le_mul_of_nonneg_left (hind cb) ENNReal.toReal_nonneg
    have hv_le1 : Real.exp (-τ) ≤ 1 := by
      refine Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (Nat.cast_nonneg n) ?_))
      exact add_nonneg (channelMutualInfoNat_nonneg q W) hη.le
    have hpow_le : (1 - ptyp z) ^ M ≤ (1 - u z * Real.exp (-τ)) ^ M :=
      pow_le_pow_left₀ (sub_nonneg.mpr (hptyp_le_one z))
        (by linarith [hptyp_ge z]) M
    exact hle1.trans
      (hpow_le.trans (one_sub_mul_pow_le (hu0 z) (hu1 z) (Real.exp_pos _).le hv_le1 M))
  -- Step 3: Average over `z : Fin n → Z` and pick a winning codebook from `μcb`.
  let qn : PMF (Fin n → Z) := iidProdLaw n q
  have h1mu_le :
      (∑ z : Fin n → Z, (qn z).toReal * (1 - u z)) ≤
        Vd / ((n : ℝ) * γ ^ 2) +
          (Real.log 2) ^ 2 * channelInfoVariance q W / ((n : ℝ) * η ^ 2) := by
    have h1mu_eq : ∀ z : Fin n → Z,
        (qn z).toReal * (1 - u z) =
          ∑ y : Fin n → Y, if ¬ typ z y then
            (qn z).toReal * (dmcExtend n W z y).toReal else 0 := fun z ↦ by
      have hid : 1 - u z =
          ∑ y : Fin n → Y, if ¬ typ z y then (dmcExtend n W z y).toReal else 0 := by
        have hsplit : (∑ y : Fin n → Y, if typ z y then (dmcExtend n W z y).toReal else 0) +
            (∑ y : Fin n → Y, if ¬ typ z y then (dmcExtend n W z y).toReal else 0) =
            ∑ y : Fin n → Y, (dmcExtend n W z y).toReal := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          by_cases hty : typ z y <;> simp [hty]
        rw [(dmcExtend n W z).sum_toReal_eq_one] at hsplit
        dsimp [u]
        simp only [dmcExtend_apply, PMF.pi_apply] at hsplit ⊢
        linarith
      rw [hid, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      split_ifs <;> simp
    simp_rw [h1mu_eq]
    rw [← Fintype.sum_prod_type', ← (prodFunEquivRD n Z Y).symm.sum_comp]
    have hcongr : ∀ w : Fin n → Z × Y,
        (if ¬ typ (fun i ↦ (w i).1) (fun i ↦ (w i).2) then
            (qn (fun i ↦ (w i).1)).toReal *
              (dmcExtend n W (fun i ↦ (w i).1) (fun i ↦ (w i).2)).toReal
          else 0) ≤
          (if D + γ < separableBlockDistortion n d (fun i ↦ (w i).1) (fun i ↦ (w i).2) then
              (Jn w).toReal else 0) +
            (if Real.exp τ * (qYn fun i ↦ (w i).2).toReal <
                (dmcExtend n W (fun i ↦ (w i).1) (fun i ↦ (w i).2)).toReal then
              (Jn w).toReal else 0) := fun w ↦ by
      have hJw : (qn (fun i ↦ (w i).1)).toReal *
          (dmcExtend n W (fun i ↦ (w i).1) (fun i ↦ (w i).2)).toReal = (Jn w).toReal := by
        have hJ_eq := channelJointPMF_pi_dmcExtend_apply n q W (fun i ↦ (w i).1) (fun i ↦ (w i).2)
        change (PMF.pi (fun _ : Fin n ↦ q) _).toReal * _ = _
        rw [← ENNReal.toReal_mul, ← channelJointPMF_apply, hJ_eq]
      by_cases h1 : good (fun i ↦ (w i).1) (fun i ↦ (w i).2) <;>
        by_cases h2 : (dmcExtend n W (fun i ↦ (w i).1) (fun i ↦ (w i).2)).toReal ≤
          Real.exp τ * (qYn fun i ↦ (w i).2).toReal
      · have hty : typ (fun i ↦ (w i).1) (fun i ↦ (w i).2) := ⟨h1, h2⟩
        rw [ite_eq_right (not_not.mpr hty)]
        exact add_nonneg (by split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl])
          (by split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl])
      · have hnt : ¬ typ (fun i ↦ (w i).1) (fun i ↦ (w i).2) := fun ht ↦ h2 ht.2
        have hlt : Real.exp τ * (qYn fun i ↦ (w i).2).toReal <
            (dmcExtend n W (fun i ↦ (w i).1) (fun i ↦ (w i).2)).toReal := lt_of_not_ge h2
        rw [ite_eq_left hnt, ite_eq_left hlt, hJw]
        exact le_add_of_nonneg_left
          (by split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl])
      · have hnt : ¬ typ (fun i ↦ (w i).1) (fun i ↦ (w i).2) := fun ht ↦ h1 ht.1
        have hgt : D + γ < separableBlockDistortion n d (fun i ↦ (w i).1) (fun i ↦ (w i).2) :=
          lt_of_not_ge h1
        rw [ite_eq_left hnt, ite_eq_left hgt, hJw]
        exact le_add_of_nonneg_right
          (by split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl])
      · have hnt : ¬ typ (fun i ↦ (w i).1) (fun i ↦ (w i).2) := fun ht ↦ h1 ht.1
        have hgt : D + γ < separableBlockDistortion n d (fun i ↦ (w i).1) (fun i ↦ (w i).2) :=
          lt_of_not_ge h1
        rw [ite_eq_left hnt, ite_eq_left hgt, hJw]
        exact le_add_of_nonneg_right
          (by split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl])
    refine (Finset.sum_le_sum fun w _ ↦ hcongr w).trans ?_
    rw [Finset.sum_add_distrib]
    exact add_le_add hDist_compl hInfo_compl
  have havg_le :
      (∑ cb : Fin M → (Fin n → Y),
          (μcb cb).toReal * directExcessProb q (separableBlockDistortion n d) (D + γ) (codeOf cb)) ≤
        Vd / ((n : ℝ) * γ ^ 2) +
          (Real.log 2) ^ 2 * channelInfoVariance q W / ((n : ℝ) * η ^ 2) +
          Real.exp (-(M : ℝ) * Real.exp (-τ)) := by
    have hswap :
        (∑ cb : Fin M → (Fin n → Y),
            (μcb cb).toReal *
              directExcessProb q (separableBlockDistortion n d) (D + γ) (codeOf cb)) =
          ∑ z : Fin n → Z, (qn z).toReal *
            (∑ cb : Fin M → (Fin n → Y), (μcb cb).toReal *
              if D + γ < separableBlockDistortion n d z ((codeOf cb).reconstruct z) then
                1 else 0) := by
      have hL : ∀ cb, (μcb cb).toReal *
            directExcessProb q (separableBlockDistortion n d) (D + γ) (codeOf cb) =
          ∑ z : Fin n → Z, (μcb cb).toReal * (qn z).toReal *
            if D + γ < separableBlockDistortion n d z ((codeOf cb).reconstruct z) then 1 else 0 :=
        fun cb ↦ by
          rw [directExcessProb_def, Finset.mul_sum]
          refine Finset.sum_congr rfl fun z _ ↦ ?_
          split_ifs <;> simp [qn]
      simp_rw [hL]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun cb _ ↦ by ring
    rw [hswap]
    calc ∑ z : Fin n → Z, (qn z).toReal *
            (∑ cb : Fin M → (Fin n → Y), (μcb cb).toReal *
              if D + γ < separableBlockDistortion n d z ((codeOf cb).reconstruct z) then 1 else 0)
        ≤ ∑ z : Fin n → Z, (qn z).toReal *
            ((1 - u z) + Real.exp (-(M : ℝ) * Real.exp (-τ))) :=
          Finset.sum_le_sum fun z _ ↦ mul_le_mul_of_nonneg_left (hcb_z z) ENNReal.toReal_nonneg
      _ = (∑ z : Fin n → Z, (qn z).toReal * (1 - u z)) + Real.exp (-(M : ℝ) * Real.exp (-τ)) := by
          simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, qn.sum_toReal_eq_one, one_mul]
      _ ≤ Vd / ((n : ℝ) * γ ^ 2) +
            (Real.log 2) ^ 2 * channelInfoVariance q W / ((n : ℝ) * η ^ 2) +
            Real.exp (-(M : ℝ) * Real.exp (-τ)) := add_le_add h1mu_le le_rfl
  by_contra hall
  push Not at hall
  have hgt_sum :
      (∑ cb : Fin M → (Fin n → Y),
          (μcb cb).toReal * directExcessProb q (separableBlockDistortion n d) (D + γ) (codeOf cb)) >
        Vd / ((n : ℝ) * γ ^ 2) +
          (Real.log 2) ^ 2 * channelInfoVariance q W / ((n : ℝ) * η ^ 2) +
          Real.exp (-(M : ℝ) * Real.exp (-τ)) := by
    let bound := (∑ w : Z × Y, (channelJointPMF q W w).toReal *
        (d w.1 w.2 - expectedDistortion q W d) ^ 2) / ((n : ℝ) * γ ^ 2) +
      (Real.log 2) ^ 2 * channelInfoVariance q W / ((n : ℝ) * η ^ 2) +
      Real.exp (-(M : ℝ) * Real.exp (-(n : ℝ) * (channelMutualInfoNat q W + η)))
    have hstrict : ∃ cb₀ : Fin M → (Fin n → Y), (μcb cb₀).toReal > 0 := by
      by_contra hnone
      push Not at hnone
      have h0 : ∑ cb : Fin M → (Fin n → Y), (μcb cb).toReal ≤ 0 :=
        Finset.sum_nonpos fun cb _ ↦ hnone cb
      linarith [μcb.sum_toReal_eq_one]
    obtain ⟨cb₀, hcb₀⟩ := hstrict
    have hlt_cb₀ := hall (codeOf cb₀)
    have hle_all : ∀ cb : Fin M → (Fin n → Y), (μcb cb).toReal * bound ≤
        (μcb cb).toReal * directExcessProb q (separableBlockDistortion n d) (D + γ) (codeOf cb) :=
      fun cb ↦ mul_le_mul_of_nonneg_left (hall (codeOf cb)).le ENNReal.toReal_nonneg
    have hlt_cb₀' : (μcb cb₀).toReal * bound <
        (μcb cb₀).toReal * directExcessProb q (separableBlockDistortion n d) (D + γ) (codeOf cb₀) :=
      mul_lt_mul_of_pos_left hlt_cb₀ hcb₀
    have hsum_lt := Finset.sum_lt_sum (fun cb _ ↦ hle_all cb)
      ⟨cb₀, Finset.mem_univ cb₀, hlt_cb₀'⟩
    rw [← Finset.sum_mul, μcb.sum_toReal_eq_one, one_mul] at hsum_lt
    dsimp [bound, Vd, J, Ed, τ] at hsum_lt ⊢
    simpa [neg_mul] using hsum_lt
  exact havg_le.not_gt hgt_sum

private lemma nat_sqrt_sqrt_inv_tendsto_zero :
    Tendsto (fun n : ℕ ↦ 1 / ((Nat.sqrt (Nat.sqrt n) + 1 : ℕ) : ℝ)) atTop (nhds 0) := by
  refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
  obtain ⟨K, hK⟩ := exists_nat_one_div_lt hε
  refine ⟨((K + 1) * (K + 1)) * ((K + 1) * (K + 1)), fun n hn ↦ ?_⟩
  have h1 : K + 1 ≤ Nat.sqrt (Nat.sqrt n) := by
    have hs1 : (K + 1) * (K + 1) ≤ Nat.sqrt n := Nat.le_sqrt.mpr hn
    exact Nat.le_sqrt.mpr hs1
  have hle : (1 : ℝ) / ((Nat.sqrt (Nat.sqrt n) + 1 : ℕ) : ℝ) ≤ 1 / ((K : ℝ) + 1) := by
    refine one_div_le_one_div_of_le (by positivity) ?_
    have h1' : K + 1 ≤ Nat.sqrt (Nat.sqrt n) + 1 := h1.trans (Nat.le_succ _)
    exact_mod_cast h1'
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  exact hle.trans_lt (by simpa [Nat.cast_add, Nat.cast_one] using hK)

private lemma nat_sqrt_sqrt_sq_div_tendsto_zero :
    Tendsto (fun n : ℕ ↦ ((Nat.sqrt (Nat.sqrt n) + 1 : ℕ) : ℝ) ^ 2 / (n : ℝ)) atTop (nhds 0) := by
  have hmain : Tendsto (fun n : ℕ ↦ (12 : ℝ) * (1 / ((Nat.sqrt n + 1 : ℕ) : ℝ)))
      atTop (nhds 0) := by
    have hsqrt : Tendsto (fun n : ℕ ↦ 1 / ((Nat.sqrt n + 1 : ℕ) : ℝ)) atTop (nhds 0) := by
      refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
      obtain ⟨K, hK⟩ := exists_nat_one_div_lt hε
      refine ⟨(K + 1) * (K + 1), fun n hn ↦ ?_⟩
      have h1 : K + 1 ≤ Nat.sqrt n + 1 := (Nat.le_sqrt.mpr hn).trans (Nat.le_succ _)
      have hle : (1 : ℝ) / ((Nat.sqrt n + 1 : ℕ) : ℝ) ≤ 1 / ((K : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast h1)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
      exact hle.trans_lt (by simpa [Nat.cast_add, Nat.cast_one] using hK)
    have hm := (tendsto_const_nhds (x := (12 : ℝ))).mul hsqrt
    rwa [mul_zero] at hm
  refine squeeze_zero' ?_ ?_ hmain
  · exact Eventually.of_forall fun n ↦ by positivity
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    have hsq1 : (Nat.sqrt (Nat.sqrt n)) * (Nat.sqrt (Nat.sqrt n)) ≤ Nat.sqrt n :=
      Nat.sqrt_le (Nat.sqrt n)
    have hsq1_r : ((Nat.sqrt (Nat.sqrt n) : ℕ) : ℝ) ^ 2 ≤ (Nat.sqrt n : ℝ) := by
      rw [sq]
      exact_mod_cast hsq1
    have hss_le : ((Nat.sqrt (Nat.sqrt n) : ℕ) : ℝ) ≤ (Nat.sqrt n : ℝ) := by
      exact_mod_cast Nat.sqrt_le_self (Nat.sqrt n)
    have hnum_le : ((Nat.sqrt (Nat.sqrt n) + 1 : ℕ) : ℝ) ^ 2 ≤
        3 * ((Nat.sqrt n + 1 : ℕ) : ℝ) := by
      push_cast
      nlinarith
    have hden_ge : ((Nat.sqrt n + 1 : ℕ) : ℝ) ^ 2 ≤ 4 * (n : ℝ) := by
      have hle_sn : (Nat.sqrt n) * (Nat.sqrt n) ≤ n := Nat.sqrt_le n
      have hle_sn_r : (Nat.sqrt n : ℝ) ^ 2 ≤ (n : ℝ) := by rw [sq]; exact_mod_cast hle_sn
      have hsn_le_n : (Nat.sqrt n : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sqrt_le_self n
      have hn1_r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      push_cast
      nlinarith
    have hsn1_pos : (0 : ℝ) < ((Nat.sqrt n + 1 : ℕ) : ℝ) := by positivity
    rw [div_le_iff₀ hn_pos]
    have hstep : ((Nat.sqrt (Nat.sqrt n) + 1 : ℕ) : ℝ) ^ 2 * ((Nat.sqrt n + 1 : ℕ) : ℝ) ≤
        12 * (n : ℝ) := by
      nlinarith
    have hgoal : ((Nat.sqrt (Nat.sqrt n) + 1 : ℕ) : ℝ) ^ 2 * ((Nat.sqrt n + 1 : ℕ) : ℝ) ≤
        12 * (1 / ((Nat.sqrt n + 1 : ℕ) : ℝ)) * (n : ℝ) * ((Nat.sqrt n + 1 : ℕ) : ℝ) := by
      have hrhs : 12 * (1 / ((Nat.sqrt n + 1 : ℕ) : ℝ)) * (n : ℝ) * ((Nat.sqrt n + 1 : ℕ) : ℝ) =
          12 * (n : ℝ) := by
        field_simp [hsn1_pos.ne']
      linarith
    exact le_of_mul_le_mul_right hgoal hsn1_pos

private lemma exp_neg_exp_mul_nat_sqrt_sqrt_inv_tendsto_zero :
    Tendsto (fun n : ℕ ↦
      Real.exp (-Real.exp ((n : ℝ) * (1 / ((Nat.sqrt (Nat.sqrt n) + 1 : ℕ) : ℝ)))))
      atTop (nhds 0) := by
  have hub : Tendsto (fun n : ℕ ↦ ((Nat.sqrt (Nat.sqrt n) + 1 : ℕ) : ℝ) / (n : ℝ))
      atTop (nhds 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) ?_
      nat_sqrt_sqrt_sq_div_tendsto_zero
    filter_upwards [eventually_ge_atTop 1] with n _hn
    have hs1 : (1 : ℝ) ≤ ((Nat.sqrt (Nat.sqrt n) + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.succ_pos _
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n)
    nlinarith
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le) ?_ hub
  filter_upwards [eventually_ge_atTop 1] with n hn
  let s : ℝ := ((Nat.sqrt (Nat.sqrt n) + 1 : ℕ) : ℝ)
  have hs_pos : 0 < s := by dsimp [s]; positivity
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  let u : ℝ := (n : ℝ) * (1 / s)
  have hu_pos : 0 < u := mul_pos hn_pos (div_pos one_pos hs_pos)
  have heu : u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
  have h1 : Real.exp (-Real.exp u) ≤ Real.exp (-u) :=
    Real.exp_le_exp.mpr (neg_le_neg heu)
  have h2 : Real.exp (-u) ≤ 1 / u := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ hu_pos heu
  have h3 : 1 / u = s / (n : ℝ) := by
    dsimp [u]
    field_simp [hs_pos.ne', hn_pos.ne']
  exact (h1.trans h2).trans_eq h3

/-- **Asymptotic direct excess-distortion achievability**: if `(rdFeasibleChannels q d D).Nonempty`
and `rateDistortion q d D ≤ R`, then `(R, D)` is directly excess-distortion achievable. -/
theorem isDirectExcessAchievable_of_rateDistortion_le [Nonempty Y] (q : PMF Z) (d : Z → Y → ℝ)
    {D R : ℝ} (hfeas : (rdFeasibleChannels q d D).Nonempty) (hR : rateDistortion q d D ≤ R) :
    IsDirectExcessAchievable q (fun n ↦ separableBlockDistortion n d) R D := by
  obtain ⟨W, hW_mem, hW_opt⟩ :=
    exists_mem_rdFeasibleChannels_channelMutualInfoNat_eq_rateDistortion q d hfeas
  have hR0 : 0 ≤ R := (rateDistortion_nonneg hfeas).trans hR
  have hW_rate : channelMutualInfoNat q W ≤ R := hW_opt.trans_le hR
  refine ⟨hR0, fun γ hγ ↦ ?_⟩
  let s : ℕ → ℕ := fun n ↦ Nat.sqrt (Nat.sqrt n) + 1
  let η : ℕ → ℝ := fun n ↦ 1 / ((s n : ℕ) : ℝ)
  let M : ℕ → ℕ := fun n ↦ Nat.ceil (Real.exp ((n : ℝ) * (R + 2 * η n))) + 1
  have hη_pos : ∀ n : ℕ, 0 < η n := fun n ↦ by dsimp [η, s]; positivity
  have hM_pos : ∀ n : ℕ, 1 ≤ M n := fun n ↦ Nat.le_add_left 1 _
  have hex_code : ∀ n : ℕ, ∃ C : LossySourceCode Z Y n (M n),
      1 ≤ n →
        directExcessProb q (separableBlockDistortion n d) (D + γ) C ≤
          (∑ w : Z × Y, (channelJointPMF q W w).toReal *
              (d w.1 w.2 - expectedDistortion q W d) ^ 2) / ((n : ℝ) * γ ^ 2) +
            (Real.log 2) ^ 2 * channelInfoVariance q W / ((n : ℝ) * (η n) ^ 2) +
            Real.exp (-(M n : ℝ) * Real.exp (-(n : ℝ) * (channelMutualInfoNat q W + η n))) :=
    fun n ↦ by
      by_cases hn : 1 ≤ n
      · obtain ⟨C, hC⟩ := exists_lossySourceCode_directExcessProb_le hn (hM_pos n) q W d
          hW_mem hγ (hη_pos n)
        exact ⟨C, fun _ ↦ hC⟩
      · obtain ⟨y₀⟩ := ‹Nonempty Y›
        exact ⟨LossySourceCode.const Z Y n (M n) (hM_pos n) (fun _ ↦ y₀),
          fun hn' ↦ False.elim (hn hn')⟩
  choose C hC using hex_code
  refine ⟨M, C, fun n _ ↦ hM_pos n, ?_, ?_⟩
  · -- Rate limsup bound: `limsup (log (M n) / n) ≤ R`.
    have hη0 : Tendsto η atTop (nhds 0) := nat_sqrt_sqrt_inv_tendsto_zero
    have hlim_ub : Tendsto (fun n : ℕ ↦ R + 2 * η n + 2 * (1 / (n : ℝ))) atTop (nhds R) := by
      have h1 : Tendsto (fun n : ℕ ↦ R + 2 * η n) atTop (nhds R) := by
        simpa using tendsto_const_nhds.add (hη0.const_mul 2)
      have h2 : Tendsto (fun n : ℕ ↦ 2 * (1 / (n : ℝ))) atTop (nhds 0) := by
        have ht := (tendsto_const_nhds (x := (2 : ℝ))).mul tendsto_one_div_atTop_nhds_zero_nat
        rwa [mul_zero] at ht
      simpa using h1.add h2
    have hev_le : ∀ᶠ n : ℕ in atTop,
        Real.log (M n : ℝ) / (n : ℝ) ≤ R + 2 * η n + 2 * (1 / (n : ℝ)) := by
      filter_upwards [eventually_ge_atTop 1] with n hn1
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
      have hexp_ge1 : 1 ≤ Real.exp ((n : ℝ) * (R + 2 * η n)) :=
        Real.one_le_exp (mul_nonneg hn_pos.le (by linarith [hη_pos n]))
      have hM_le : (M n : ℝ) ≤ 3 * Real.exp ((n : ℝ) * (R + 2 * η n)) := by
        dsimp [M]
        push_cast
        have hc :=
          (Nat.ceil_lt_add_one (by positivity : 0 ≤ Real.exp ((n : ℝ) * (R + 2 * η n)))).le
        linarith
      have hlog_le : Real.log (M n : ℝ) ≤ Real.log 3 + (n : ℝ) * (R + 2 * η n) := by
        have hM_pos_r : (0 : ℝ) < M n := by exact_mod_cast hM_pos n
        calc Real.log (M n : ℝ)
            ≤ Real.log (3 * Real.exp ((n : ℝ) * (R + 2 * η n))) :=
              Real.log_le_log hM_pos_r hM_le
          _ = Real.log 3 + (n : ℝ) * (R + 2 * η n) := by
              rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
      have hlog3 : Real.log 3 ≤ 2 :=
        (Real.log_le_iff_le_exp (by norm_num)).mpr (by linarith [Real.add_one_le_exp (2 : ℝ)])
      rw [div_le_iff₀ hn_pos]
      have hrhs : (R + 2 * η n + 2 * (1 / (n : ℝ))) * (n : ℝ) =
          2 + (n : ℝ) * (R + 2 * η n) := by
        field_simp [hn_pos.ne']
        ring
      linarith
    rw [Filter.limsup_le_iff]
    intro y hy
    induction y using EReal.rec with
    | bot => exact False.elim ((EReal.bot_lt_coe R).not_gt hy)
    | top => exact Eventually.of_forall fun n ↦ EReal.coe_lt_top _
    | coe b =>
      have hrb : R < b := EReal.coe_lt_coe_iff.mp hy
      have hev_lt := hlim_ub.eventually (Iio_mem_nhds hrb)
      filter_upwards [hev_le, hev_lt] with n hle hlt
      exact EReal.coe_lt_coe_iff.mpr (hle.trans_lt hlt)
  · -- Excess probability `Tendsto ... 0`.
    let A₁ : ℝ := (∑ w : Z × Y, (channelJointPMF q W w).toReal *
        (d w.1 w.2 - expectedDistortion q W d) ^ 2) / γ ^ 2
    let A₂ : ℝ := (Real.log 2) ^ 2 * channelInfoVariance q W
    have ht1 : Tendsto (fun n : ℕ ↦ A₁ * (1 / (n : ℝ))) atTop (nhds 0) := by
      have h := (tendsto_const_nhds (x := A₁)).mul tendsto_one_div_atTop_nhds_zero_nat
      rwa [mul_zero] at h
    have ht2 : Tendsto (fun n : ℕ ↦ A₂ * (((s n : ℕ) : ℝ) ^ 2 / (n : ℝ))) atTop (nhds 0) := by
      have h := (tendsto_const_nhds (x := A₂)).mul nat_sqrt_sqrt_sq_div_tendsto_zero
      rwa [mul_zero] at h
    have ht3 : Tendsto (fun n : ℕ ↦ Real.exp (-Real.exp ((n : ℝ) * η n))) atTop (nhds 0) :=
      exp_neg_exp_mul_nat_sqrt_sqrt_inv_tendsto_zero
    have htsum : Tendsto (fun n : ℕ ↦ A₁ * (1 / (n : ℝ)) +
        A₂ * (((s n : ℕ) : ℝ) ^ 2 / (n : ℝ)) + Real.exp (-Real.exp ((n : ℝ) * η n)))
        atTop (nhds 0) := by
      simpa using (ht1.add ht2).add ht3
    refine squeeze_zero' (Eventually.of_forall fun n ↦ directExcessProb_nonneg _ _ _ _) ?_ htsum
    filter_upwards [eventually_ge_atTop 1] with n hn1
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
    have hs_pos : (0 : ℝ) < s n := by dsimp [s]; positivity
    have hCn := hC n hn1
    have hM_ge : Real.exp ((n : ℝ) * (R + 2 * η n)) ≤ (M n : ℝ) := by
      dsimp [M]
      push_cast
      linarith [Nat.le_ceil (Real.exp ((n : ℝ) * (R + 2 * η n)))]
    have hexp_term :
        Real.exp (-(M n : ℝ) * Real.exp (-(n : ℝ) * (channelMutualInfoNat q W + η n))) ≤
          Real.exp (-Real.exp ((n : ℝ) * η n)) := by
      refine Real.exp_le_exp.mpr ?_
      have hprod_ge : Real.exp ((n : ℝ) * η n) ≤
          (M n : ℝ) * Real.exp (-(n : ℝ) * (channelMutualInfoNat q W + η n)) := by
        calc Real.exp ((n : ℝ) * η n)
            ≤ Real.exp
                ((n : ℝ) * (R + 2 * η n) + (-(n : ℝ) * (channelMutualInfoNat q W + η n))) := by
              refine Real.exp_le_exp.mpr ?_
              nlinarith [hW_rate]
          _ = Real.exp ((n : ℝ) * (R + 2 * η n)) *
                Real.exp (-(n : ℝ) * (channelMutualInfoNat q W + η n)) := Real.exp_add _ _
          _ ≤ (M n : ℝ) * Real.exp (-(n : ℝ) * (channelMutualInfoNat q W + η n)) :=
              mul_le_mul_of_nonneg_right hM_ge (Real.exp_pos _).le
      linarith
    have hterm1 :
        (∑ w : Z × Y, (channelJointPMF q W w).toReal *
            (d w.1 w.2 - expectedDistortion q W d) ^ 2) / ((n : ℝ) * γ ^ 2) =
          A₁ * (1 / (n : ℝ)) := by
      dsimp [A₁]
      field_simp [hn_pos.ne', hγ.ne']
    have hterm2 :
        A₂ / ((n : ℝ) * (η n) ^ 2) = A₂ * (((s n : ℕ) : ℝ) ^ 2 / (n : ℝ)) := by
      dsimp [η]
      field_simp [hn_pos.ne', hs_pos.ne']
    exact hCn.trans (by rw [hterm1, hterm2]; linarith)

/-- Direct operational excess-distortion upper bound: whenever
`(rdFeasibleChannels q d D).Nonempty`,
`opDirectExcessRDF q (separableBlockDistortion · d) D ≤ (rateDistortion q d D : EReal)`. -/
theorem opDirectExcessRDF_le_rateDistortion [Nonempty Y] (q : PMF Z) (d : Z → Y → ℝ) {D : ℝ}
    (hfeas : (rdFeasibleChannels q d D).Nonempty) :
    opDirectExcessRDF q (fun n ↦ separableBlockDistortion n d) D ≤
      (rateDistortion q d D : EReal) :=
  opDirectExcessRDF_le_coe (isDirectExcessAchievable_of_rateDistortion_le q d hfeas le_rfl)

private lemma exists_abs_distortion_le {A B : Type*} [Finite A] [Finite B] (d : A → B → ℝ) :
    ∃ Δ : ℝ, 0 ≤ Δ ∧ ∀ a b, |d a b| ≤ Δ := by
  cases nonempty_fintype A
  cases nonempty_fintype B
  refine ⟨∑ ab : A × B, |d ab.1 ab.2|, Finset.sum_nonneg fun _ _ ↦ abs_nonneg _, fun a b ↦ ?_⟩
  exact Finset.single_le_sum (f := fun ab : A × B ↦ |d ab.1 ab.2|)
    (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ (a, b))

/-- Direct operational average-distortion upper bound: whenever
`(rdFeasibleChannels q d D).Nonempty`,
`opDirectRDF q (separableBlockDistortion · d) D ≤ (rateDistortion q d D : EReal)`. -/
theorem opDirectRDF_le_rateDistortion [Nonempty Y] (q : PMF Z) (d : Z → Y → ℝ) {D : ℝ}
    (hfeas : (rdFeasibleChannels q d D).Nonempty) :
    opDirectRDF q (fun n ↦ separableBlockDistortion n d) D ≤
      (rateDistortion q d D : EReal) := by
  obtain ⟨Δ, _, hΔ⟩ := exists_abs_distortion_le d
  have hev : ∀ᶠ n in atTop, ∀ x y, separableBlockDistortion n d x y ≤ Δ := by
    filter_upwards [eventually_ge_atTop 1] with n hn x y
    exact separableBlockDistortion_le_const hn (fun a b ↦ (le_abs_self _).trans (hΔ a b)) x y
  exact (opDirectRDF_le_opDirectExcessRDF q _ hev D).trans
    (opDirectExcessRDF_le_rateDistortion q d hfeas)

end DirectAchievability

end InformationTheory

end
