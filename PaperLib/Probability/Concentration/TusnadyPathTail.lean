module

public import PaperLib.Probability.Concentration.TusnadyDyadicTree
public import PaperLib.Probability.FunctionalLimit.Donsker

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Moments.Basic

/-!
# Root-to-Leaf Path Tail Inequalities and Haar Gaussian Array for Tusnády's Coupling

Proves the exponential tail bound `4 * exp (-2 * L - y / 288)` for the finite Schauder coupling
error along any root-to-leaf path in the depth-`L` dyadic tree, and constructs the i.i.d. standard
Gaussian Haar array `haarZ L` on `stdWienerMeasure`.

## Main declarations

* `pathGaussMeasure`, `pathCount`, `pathProj`, `measurePreserving_pathProj`,
  `dyadicTreeCount_eq_pathCount`: projection from the full dyadic tree to a single path.
* `dyadic_path_tail`: combined Piece 1 (Tusnády `301 + 36 z^2` error) + Piece 2 (martingale
  exponential + Hellinger path MGF) tail bound on `pathGaussMeasure L`.
* `dyadic_grid_point_tail`: direct pull-back of `dyadic_path_tail` to `dyadicTreeMeasure L`
  for any grid point `m < 2^L`.
* `dyadicUnitPt`, `haarZ`, `hasLaw_haarZ`: Haar midpoint residuals on `stdWienerMeasure` form an
  i.i.d. standard Gaussian array indexed by `DyadicIdx L`.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal ProbabilityTheory

namespace ProbabilityTheory

/-! ### Path projection and agreement with `dyadicTreeCount` -/

/-- Product of `L` i.i.d. standard Gaussians along a single root-to-leaf path. -/
noncomputable def pathGaussMeasure (L : ℕ) : Measure (Fin L → ℝ) :=
  Measure.pi fun _ : Fin L ↦ gaussianReal 0 1

instance isProbabilityMeasure_pathGaussMeasure (L : ℕ) :
    IsProbabilityMeasure (pathGaussMeasure L) := by
  unfold pathGaussMeasure; infer_instance

/-- Particle count along a fixed root-to-leaf path specified by binary directions `b : Fin L → Bool`
and path Gaussians `w : Fin L → ℝ`. -/
noncomputable def pathCount (n : ℕ) {L : ℕ} (b : Fin L → Bool) (w : Fin L → ℝ) : ℕ → ℕ
  | 0 => n
  | j + 1 =>
    if h : j < L then
      let parent := pathCount n b w j
      let split := dyadicSplit parent (w ⟨j, h⟩)
      if b ⟨j, h⟩ then parent - split else split
    else 0

@[simp]
lemma pathCount_zero (n : ℕ) {L : ℕ} (b : Fin L → Bool) (w : Fin L → ℝ) :
    pathCount n b w 0 = n := by simp [pathCount]

lemma measurable_pathCount (n L : ℕ) (b : Fin L → Bool) :
    ∀ j, Measurable (fun w : Fin L → ℝ ↦ pathCount n b w j)
  | 0 => measurable_const
  | j + 1 => by
    dsimp only [pathCount]
    split_ifs with h hb
    · have hsp : Measurable (fun w : Fin L → ℝ ↦ dyadicSplit (pathCount n b w j) (w ⟨j, h⟩)) :=
        measurable_uncurry_dyadicSplit.comp
          ((measurable_pathCount n L b j).prodMk (measurable_pi_apply (⟨j, h⟩ : Fin L)))
      exact (measurable_pathCount n L b j).sub hsp
    · exact measurable_uncurry_dyadicSplit.comp
        ((measurable_pathCount n L b j).prodMk (measurable_pi_apply (⟨j, h⟩ : Fin L)))
    · exact measurable_const

/-- Projection extracting the `L` Gaussians along the root-to-leaf path for `m < 2^L`. -/
def pathProj (L : ℕ) {m : ℕ} (hm : m < 2 ^ L) (z : DyadicIdx L → ℝ) : Fin L → ℝ :=
  fun j ↦ z ⟨j, ⟨m / 2 ^ (L - j.val), Nat.div_lt_of_lt_mul (by
    rw [← pow_add, show (L - j.val) + j.val = L by omega]; exact hm)⟩⟩

lemma pathProj_apply (L : ℕ) {m : ℕ} (hm : m < 2 ^ L) (z : DyadicIdx L → ℝ) (j : Fin L) :
    pathProj L hm z j =
      z ⟨j, ⟨m / 2 ^ (L - j.val), Nat.div_lt_of_lt_mul (by
        rw [← pow_add, show (L - j.val) + j.val = L by omega]; exact hm)⟩⟩ := by rfl

lemma measurePreserving_pathProj (L : ℕ) {m : ℕ} (hm : m < 2 ^ L) :
    MeasurePreserving (pathProj L hm) (dyadicTreeMeasure L) (pathGaussMeasure L) := by
  let ι : Fin L → DyadicIdx L := fun j ↦
    ⟨j, ⟨m / 2 ^ (L - j.val), Nat.div_lt_of_lt_mul (by
      rw [← pow_add, show (L - j.val) + j.val = L by omega]; exact hm)⟩⟩
  have hmeas : Measurable (pathProj L hm) :=
    Measurable.of_eval fun j ↦ measurable_pi_apply (ι j)
  refine ⟨hmeas, ?_⟩
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hs)]
  let t : DyadicIdx L → Set ℝ := fun p ↦ if p = ι p.1 then s p.1 else Set.univ
  have hpre : pathProj L hm ⁻¹' Set.univ.pi s = Set.univ.pi t := by
    ext z
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, pathProj, t]
    constructor
    · intro hz p
      split_ifs with hp
      · rw [hp]; exact hz p.1
      · trivial
    · intro hz j
      have := hz (ι j)
      simpa [ι] using this
  rw [hpre, dyadicTreeMeasure_def, Measure.pi_pi, Fintype.prod_sigma]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  let k₀ : Fin (2 ^ j.val) := (ι j).2
  rw [Finset.prod_eq_single k₀]
  · have hEq : (⟨j, k₀⟩ : DyadicIdx L) = ι j := rfl
    simp [t, hEq, ι]
  · intro k _ hkne
    have hEq : (⟨j, k₀⟩ : DyadicIdx L) = ι j := rfl
    have hne : (⟨j, k⟩ : DyadicIdx L) ≠ ι j := fun h ↦
      hkne (eq_of_heq (Sigma.mk.inj_iff.mp (h.trans hEq.symm)).2)
    simp [t, hne]
  · intro hk; exact absurd (Finset.mem_univ k₀) hk

lemma dyadicTreeCount_eq_pathCount (n L : ℕ) {m : ℕ} (hm : m < 2 ^ L) (z : DyadicIdx L → ℝ) :
    ∀ j ≤ L,
      dyadicTreeCount n z j (m / 2 ^ (L - j)) =
        pathCount n (fun i : Fin L ↦ dyadicBit L m i.val) (pathProj L hm z) j
  | 0, _ => by simp [Nat.div_eq_of_lt hm]
  | j + 1, hj => by
    have hjL : j < L := by omega
    have hk : m / 2 ^ (L - j) < 2 ^ j := Nat.div_lt_of_lt_mul (by
      rw [← pow_add, show (L - j) + j = L by omega]; exact hm)
    rw [dyadic_div_succ L m hjL]
    dsimp only [pathCount]
    rw [dite_eq_left hjL, ← dyadicTreeCount_eq_pathCount n L hm z j hjL.le]
    by_cases hb : dyadicBit L m j = true
    · simp only [hb, ↓reduceIte]
      exact dyadicTreeCount_right n hjL hk z
    · simp only [hb]
      exact dyadicTreeCount_left n hjL hk z

/-! ### Piece 1: Chi-squared MGF and Tusnády approximation error tail -/

private lemma lintegral_exp_sq_div_four_gaussian :
    ∫⁻ z : ℝ, ENNReal.ofReal (Real.exp (z ^ 2 / 4)) ∂(gaussianReal 0 1) ≤
      ENNReal.ofReal (Real.exp 1) := by
  have hm : Measurable (fun z : ℝ ↦ ENNReal.ofReal (Real.exp (z ^ 2 / 4))) :=
    ENNReal.measurable_ofReal.comp
      (Real.continuous_exp.measurable.comp ((continuous_id.pow 2).div_const 4).measurable)
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF 0 1) hm]
  have hpt : ∀ z : ℝ,
      gaussianPDF 0 1 z * ENNReal.ofReal (Real.exp (z ^ 2 / 4)) =
        ENNReal.ofReal (Real.sqrt 2) * gaussianPDF 0 2 z := fun z ↦ by
    simp only [gaussianPDF]
    rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _),
      ← ENNReal.ofReal_mul (Real.sqrt_nonneg 2)]
    congr 1
    simp only [gaussianPDFReal, sub_zero, NNReal.coe_one, NNReal.coe_ofNat, mul_one]
    have hsq : Real.sqrt (2 * Real.pi * 2) = Real.sqrt 2 * Real.sqrt (2 * Real.pi) := by
      rw [mul_comm (2 * Real.pi) 2, Real.sqrt_mul zero_le_two]
    have hsqrt2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
    rw [hsq, mul_inv, mul_assoc, ← Real.exp_add]
    have hexp : -z ^ 2 / 2 + z ^ 2 / 4 = -z ^ 2 / (2 * 2) := by ring
    rw [hexp, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hsqrt2_ne, one_mul]
  simp only [Pi.mul_apply]
  rw [lintegral_congr hpt]
  rw [lintegral_const_mul _ (measurable_gaussianPDF 0 2),
    lintegral_gaussianPDF_eq_one 0 (by norm_num : (2 : ℝ≥0) ≠ 0), mul_one]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left zero_le_two]; norm_num
  linarith [Real.add_one_le_exp (1 : ℝ)]

private lemma lintegral_exp_sum_sq_div_four :
    ∀ L : ℕ,
      ∫⁻ w : Fin L → ℝ, ENNReal.ofReal (Real.exp ((1 / 4 : ℝ) * ∑ i : Fin L, (w i) ^ 2))
          ∂(pathGaussMeasure L) ≤
        ENNReal.ofReal (Real.exp (L : ℝ))
  | 0 => by simp [pathGaussMeasure]
  | L + 1 => by
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (L + 1) ↦ ℝ) 0
    have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (L + 1) ↦ gaussianReal 0 1) 0
    rw [pathGaussMeasure, ← hmp.symm.lintegral_comp_emb e.symm.measurableEmbedding]
    have hsplit : ∀ pair : ℝ × (Fin L → ℝ),
        ENNReal.ofReal (Real.exp ((1 / 4 : ℝ) * ∑ i : Fin (L + 1), (e.symm pair i) ^ 2)) =
          ENNReal.ofReal (Real.exp (pair.1 ^ 2 / 4)) *
            ENNReal.ofReal (Real.exp ((1 / 4 : ℝ) * ∑ j : Fin L, (pair.2 j) ^ 2)) := by
      rintro ⟨z, w'⟩
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      congr 2
      rw [Fin.sum_univ_succ]
      have h0 : e.symm (z, w') 0 = z := by simp [e]
      have hs : ∀ j : Fin L, e.symm (z, w') j.succ = w' j := fun j ↦ by simp [e]
      simp only [h0, hs]
      ring
    rw [lintegral_congr hsplit]
    have hm1 : Measurable (fun z : ℝ ↦ ENNReal.ofReal (Real.exp (z ^ 2 / 4))) :=
      ENNReal.measurable_ofReal.comp
        (Real.continuous_exp.measurable.comp ((continuous_id.pow 2).div_const 4).measurable)
    have hm2 : Measurable (fun w' : Fin L → ℝ ↦
        ENNReal.ofReal (Real.exp ((1 / 4 : ℝ) * ∑ j : Fin L, (w' j) ^ 2))) :=
      ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
        (measurable_const.mul
          (Finset.measurable_sum _ fun j _ ↦ (measurable_pi_apply j).pow_const 2)))
    have hm_prod : Measurable (fun a : ℝ × (Fin L → ℝ) ↦
        ENNReal.ofReal (Real.exp (a.1 ^ 2 / 4)) *
          ENNReal.ofReal (Real.exp ((1 / 4 : ℝ) * ∑ j : Fin L, (a.2 j) ^ 2))) :=
      (hm1.comp measurable_fst).mul (hm2.comp measurable_snd)
    rw [lintegral_prod _ hm_prod.aemeasurable]
    simp_rw [lintegral_const_mul _ hm2]
    refine (lintegral_mono fun z ↦ mul_le_mul_right (lintegral_exp_sum_sq_div_four L) _).trans ?_
    rw [lintegral_mul_const _ hm1]
    refine (mul_le_mul_left lintegral_exp_sq_div_four_gaussian _).trans_eq ?_
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 2; push_cast; ring

private lemma path_piece1_tail (L n : ℕ) (b : Fin L → Bool) {c : Fin L → ℝ}
    (hc : ∀ i, 0 ≤ c i ∧ c i ≤ 1) (y : ℝ) :
    (pathGaussMeasure L).real
        {w | 733 * (L : ℝ) + y <
          |∑ i : Fin L, c i *
            ((dyadicSplit (pathCount n b w i.val) (w i) : ℝ) -
              ((pathCount n b w i.val : ℝ) / 2 +
                Real.sqrt (pathCount n b w i.val : ℝ) / 2 * w i))|} ≤
      Real.exp (-2 * (L : ℝ) - y / 144) := by
  let S : (Fin L → ℝ) → ℝ := fun w ↦ (1 / 4 : ℝ) * ∑ i : Fin L, (w i) ^ 2
  have hsub :
      {w : Fin L → ℝ | 733 * (L : ℝ) + y <
          |∑ i : Fin L, c i *
            ((dyadicSplit (pathCount n b w i.val) (w i) : ℝ) -
              ((pathCount n b w i.val : ℝ) / 2 +
                Real.sqrt (pathCount n b w i.val : ℝ) / 2 * w i))|} ⊆
        {w | ENNReal.ofReal (Real.exp (3 * (L : ℝ) + y / 144)) ≤
          ENNReal.ofReal (Real.exp (S w))} := by
    intro w hw
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
    have htri :
        |∑ i : Fin L, c i *
            ((dyadicSplit (pathCount n b w i.val) (w i) : ℝ) -
              ((pathCount n b w i.val : ℝ) / 2 +
                Real.sqrt (pathCount n b w i.val : ℝ) / 2 * w i))| ≤
          301 * (L : ℝ) + 36 * ∑ i : Fin L, (w i) ^ 2 := by
      calc
        |∑ i : Fin L, c i * _| ≤ ∑ i : Fin L, |c i * _| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin L, (301 + 36 * (w i) ^ 2) := Finset.sum_le_sum fun i _ ↦ by
          rw [abs_mul, abs_of_nonneg (hc i).1]
          exact (mul_le_of_le_one_left (abs_nonneg _) (hc i).2).trans
            (tusnady_binomial_normal_bound _ _)
        _ = 301 * (L : ℝ) + 36 * ∑ i : Fin L, (w i) ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, ← Finset.mul_sum]; ring
    simp only [Set.mem_ofPred_eq] at hw
    dsimp only [S]; linarith
  have hS_meas : Measurable (fun w : Fin L → ℝ ↦ ENNReal.ofReal (Real.exp (S w))) :=
    ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
      (measurable_const.mul
        (Finset.measurable_sum _ fun i _ ↦ (measurable_pi_apply i).pow_const 2)))
  have hmarkov := mul_meas_ge_le_lintegral₀ (μ := pathGaussMeasure L) hS_meas.aemeasurable
    (ENNReal.ofReal (Real.exp (3 * (L : ℝ) + y / 144)))
  have hmul : ENNReal.ofReal (Real.exp (3 * (L : ℝ) + y / 144)) *
      (pathGaussMeasure L) {w | 733 * (L : ℝ) + y <
          |∑ i : Fin L, c i *
            ((dyadicSplit (pathCount n b w i.val) (w i) : ℝ) -
              ((pathCount n b w i.val : ℝ) / 2 +
                Real.sqrt (pathCount n b w i.val : ℝ) / 2 * w i))|} ≤
      ENNReal.ofReal (Real.exp (L : ℝ)) :=
    (mul_le_mul_right (measure_mono hsub) _).trans
      (hmarkov.trans (lintegral_exp_sum_sq_div_four L))
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmul
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le,
    ENNReal.toReal_ofReal (Real.exp_pos _).le, ← measureReal_def] at hreal
  have hdiv := (le_div_iff₀' (Real.exp_pos (3 * (L : ℝ) + y / 144))).mpr hreal
  rw [← Real.exp_sub, show (L : ℝ) - (3 * (L : ℝ) + y / 144) = -2 * (L : ℝ) - y / 144 by ring]
    at hdiv
  exact hdiv

/-! ### Piece 2: Hellinger path MGF and martingale exponential identity -/

private lemma sq_add_div_sqrt_two_le (a b : ℝ) :
    (a + b / Real.sqrt 2) ^ 2 ≤ 3 * a ^ 2 + (3 / 4 : ℝ) * b ^ 2 := by
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have h3 : Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 := by rw [pow_succ, hsq2]
  have h4 : Real.sqrt 2 ^ 4 = 4 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsq2]; norm_num
  have hne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  have hdiff : 3 * a ^ 2 + (3 / 4 : ℝ) * b ^ 2 - (a + b / Real.sqrt 2) ^ 2 =
      (Real.sqrt 2 * a - b / 2) ^ 2 := by
    field_simp [hne]; ring_nf; simp only [hsq2, h3, h4]; ring
  linarith [sq_nonneg (Real.sqrt 2 * a - b / 2)]

private lemma sum_sqrt_sub_sq_le_twelve_mul (L n : ℕ) (b : Fin L → Bool) (w : Fin L → ℝ) :
    ∑ i : Fin L,
        (Real.sqrt (pathCount n b w i.val : ℝ) - Real.sqrt ((n : ℝ) / (2 : ℝ) ^ i.val)) ^ 2 ≤
      12 * ∑ i : Fin L,
        (Real.sqrt (pathCount n b w (i.val + 1) : ℝ) -
          Real.sqrt ((pathCount n b w i.val : ℝ) / 2)) ^ 2 := by
  let x : ℕ → ℝ := fun j ↦
    Real.sqrt (pathCount n b w j : ℝ) - Real.sqrt ((n : ℝ) / (2 : ℝ) ^ j)
  let Δ : ℕ → ℝ := fun j ↦
    Real.sqrt (pathCount n b w (j + 1) : ℝ) - Real.sqrt ((pathCount n b w j : ℝ) / 2)
  have hx0 : x 0 = 0 := by simp [x]
  have hstep : ∀ j : ℕ, x (j + 1) ^ 2 ≤ 3 * Δ j ^ 2 + (3 / 4 : ℝ) * x j ^ 2 := fun j ↦ by
    have hrec : x (j + 1) = Δ j + x j / Real.sqrt 2 := by
      dsimp only [x, Δ]
      have h1 : Real.sqrt (pathCount n b w j : ℝ) / Real.sqrt 2 =
          Real.sqrt ((pathCount n b w j : ℝ) / 2) :=
        (Real.sqrt_div (Nat.cast_nonneg _) 2).symm
      have h2 : Real.sqrt ((n : ℝ) / (2 : ℝ) ^ j) / Real.sqrt 2 =
          Real.sqrt ((n : ℝ) / (2 : ℝ) ^ (j + 1)) := by
        rw [← Real.sqrt_div (by positivity), div_div, pow_succ]
      rw [sub_div, h1, h2]; ring
    rw [hrec]; exact sq_add_div_sqrt_two_le (Δ j) (x j)
  have hsum_step :
      ∑ j ∈ Finset.range L, x (j + 1) ^ 2 ≤
        3 * ∑ j ∈ Finset.range L, Δ j ^ 2 + (3 / 4 : ℝ) * ∑ j ∈ Finset.range L, x j ^ 2 := by
    calc
      ∑ j ∈ Finset.range L, x (j + 1) ^ 2
        ≤ ∑ j ∈ Finset.range L, (3 * Δ j ^ 2 + (3 / 4 : ℝ) * x j ^ 2) :=
          Finset.sum_le_sum fun j _ ↦ hstep j
      _ = 3 * ∑ j ∈ Finset.range L, Δ j ^ 2 + (3 / 4 : ℝ) * ∑ j ∈ Finset.range L, x j ^ 2 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hshift : ∑ j ∈ Finset.range L, x j ^ 2 + x L ^ 2 =
      x 0 ^ 2 + ∑ j ∈ Finset.range L, x (j + 1) ^ 2 := by
    rw [← Finset.sum_range_succ, Finset.sum_range_succ']; ring
  have hle_shift : ∑ j ∈ Finset.range L, x j ^ 2 ≤ ∑ j ∈ Finset.range L, x (j + 1) ^ 2 := by
    rw [hx0, zero_pow two_ne_zero, zero_add] at hshift
    linarith [sq_nonneg (x L)]
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ x j ^ 2), Fin.sum_univ_eq_sum_range (fun j ↦ Δ j ^ 2)]
  linarith

private lemma pathCount_castSucc {L : ℕ} (n : ℕ) (b : Fin (L + 1) → Bool) (w : Fin (L + 1) → ℝ) :
    ∀ j ≤ L,
      pathCount n b w j = pathCount n (fun i : Fin L ↦ b i.castSucc)
        (fun i : Fin L ↦ w i.castSucc) j
  | 0, _ => rfl
  | j + 1, hj => by
    have hjL : j < L := by omega
    have hj1 : j < L + 1 := by omega
    simp only [pathCount, hjL, hj1, ↓reduceDIte, pathCount_castSucc n b w j hjL.le]
    rfl

private lemma piFinSuccAbove_last_symm_castSucc {L : ℕ} (z : ℝ) (w' : Fin L → ℝ) (i : Fin L) :
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (L + 1) ↦ ℝ) (Fin.last L)).symm (z, w')
      i.castSucc = w' i := by
  simp

private lemma piFinSuccAbove_last_symm_last {L : ℕ} (z : ℝ) (w' : Fin L → ℝ) :
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (L + 1) ↦ ℝ) (Fin.last L)).symm (z, w')
      (Fin.last L) = z := by
  simp

private lemma lintegral_exp_path_step_hellinger (n : ℕ) :
    ∀ (L : ℕ) (b : Fin L → Bool),
      ∫⁻ w : Fin L → ℝ,
          ENNReal.ofReal (Real.exp ((1 / 4 : ℝ) *
            ∑ i : Fin L,
              (Real.sqrt (pathCount n b w (i.val + 1) : ℝ) -
                Real.sqrt ((pathCount n b w i.val : ℝ) / 2)) ^ 2))
          ∂(pathGaussMeasure L) ≤
        ENNReal.ofReal (Real.exp (L : ℝ)) := by
  intro L
  induction L with
  | zero => intro _; simp [pathGaussMeasure]
  | succ L ih =>
    intro b
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (L + 1) ↦ ℝ) (Fin.last L)
    have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (L + 1) ↦ gaussianReal 0 1)
      (Fin.last L)
    rw [pathGaussMeasure, ← hmp.symm.lintegral_comp_emb e.symm.measurableEmbedding]
    let b' : Fin L → Bool := fun i ↦ b i.castSucc
    let pre : (Fin L → ℝ) → ℝ := fun w' ↦
      (1 / 4 : ℝ) * ∑ i : Fin L,
        (Real.sqrt (pathCount n b' w' (i.val + 1) : ℝ) -
          Real.sqrt ((pathCount n b' w' i.val : ℝ) / 2)) ^ 2
    let lastTerm : ℝ → (Fin L → ℝ) → ℝ := fun z w' ↦
      let m := pathCount n b' w' L
      let nxt := if b (Fin.last L) then m - dyadicSplit m z else dyadicSplit m z
      (1 / 4 : ℝ) * (Real.sqrt (nxt : ℝ) - Real.sqrt ((m : ℝ) / 2)) ^ 2
    have hsplit : ∀ pair : ℝ × (Fin L → ℝ),
        ENNReal.ofReal (Real.exp ((1 / 4 : ℝ) *
            ∑ i : Fin (L + 1),
              (Real.sqrt (pathCount n b (e.symm pair) (i.val + 1) : ℝ) -
                Real.sqrt ((pathCount n b (e.symm pair) i.val : ℝ) / 2)) ^ 2)) =
          ENNReal.ofReal (Real.exp (pre pair.2)) *
            ENNReal.ofReal (Real.exp (lastTerm pair.1 pair.2)) := by
      rintro ⟨z, w'⟩
      have hcast : (fun i : Fin L ↦ e.symm (z, w') i.castSucc) = w' :=
        funext fun i ↦ piFinSuccAbove_last_symm_castSucc z w' i
      have hlast : e.symm (z, w') (Fin.last L) = z := piFinSuccAbove_last_symm_last z w'
      have hpc : ∀ j ≤ L, pathCount n b (e.symm (z, w')) j = pathCount n b' w' j := fun j hj ↦ by
        rw [pathCount_castSucc n b (e.symm (z, w')) j hj, hcast]
      have hpc_last : pathCount n b (e.symm (z, w')) (L + 1) =
          if b (Fin.last L) then
            pathCount n b' w' L - dyadicSplit (pathCount n b' w' L) z
          else dyadicSplit (pathCount n b' w' L) z := by
        dsimp only [pathCount]
        rw [dite_eq_left (Nat.lt_succ_self L), hpc L le_rfl]
        have hfl : (⟨L, Nat.lt_succ_self L⟩ : Fin (L + 1)) = Fin.last L := rfl
        rw [hfl, hlast]
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, Fin.sum_univ_castSucc]
      congr 2
      have hsum_eq :
          ∑ i : Fin L,
              (Real.sqrt (pathCount n b (e.symm (z, w')) (i.castSucc.val + 1) : ℝ) -
                Real.sqrt ((pathCount n b (e.symm (z, w')) i.castSucc.val : ℝ) / 2)) ^ 2 =
            ∑ i : Fin L,
              (Real.sqrt (pathCount n b' w' (i.val + 1) : ℝ) -
                Real.sqrt ((pathCount n b' w' i.val : ℝ) / 2)) ^ 2 :=
        Finset.sum_congr rfl fun i _ ↦ by
          rw [Fin.val_castSucc, hpc (i.val + 1) i.isLt, hpc i.val i.isLt.le]
      rw [hsum_eq, Fin.val_last, hpc_last, hpc L le_rfl]
      dsimp only [pre, lastTerm]; ring
    rw [lintegral_congr hsplit]
    have hm_pre : Measurable (fun w' : Fin L → ℝ ↦ ENNReal.ofReal (Real.exp (pre w'))) :=
      ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
        (measurable_const.mul (Finset.measurable_sum _ fun i _ ↦
          (((Real.continuous_sqrt.measurable.comp
              ((measurable_of_countable _).comp (measurable_pathCount n L b' (i.val + 1)))).sub
            (Real.continuous_sqrt.measurable.comp
              (((measurable_of_countable _).comp
                (measurable_pathCount n L b' i.val)).div_const 2))).pow_const 2))))
    have hm_nxt : Measurable (fun pair : ℝ × (Fin L → ℝ) ↦
        if b (Fin.last L) then
          pathCount n b' pair.2 L - dyadicSplit (pathCount n b' pair.2 L) pair.1
        else dyadicSplit (pathCount n b' pair.2 L) pair.1) := by
      have hm_m : Measurable (fun pair : ℝ × (Fin L → ℝ) ↦ pathCount n b' pair.2 L) :=
        (measurable_pathCount n L b' L).comp measurable_snd
      have hm_sp : Measurable (fun pair : ℝ × (Fin L → ℝ) ↦
          dyadicSplit (pathCount n b' pair.2 L) pair.1) :=
        measurable_uncurry_dyadicSplit.comp (hm_m.prodMk measurable_fst)
      cases b (Fin.last L)
      · simpa using hm_sp
      · have hsub : Measurable (fun pair : ℝ × (Fin L → ℝ) ↦
            pathCount n b' pair.2 L - dyadicSplit (pathCount n b' pair.2 L) pair.1) :=
          hm_m.sub hm_sp
        simpa using hsub
    have hm_last : Measurable (fun pair : ℝ × (Fin L → ℝ) ↦
        ENNReal.ofReal (Real.exp (lastTerm pair.1 pair.2))) :=
      ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
        (measurable_const.mul
          (((Real.continuous_sqrt.measurable.comp ((measurable_of_countable _).comp hm_nxt)).sub
            (Real.continuous_sqrt.measurable.comp
              (((measurable_of_countable _).comp
                ((measurable_pathCount n L b' L).comp measurable_snd)).div_const 2))).pow_const 2)))
    have hm_prod : Measurable (fun a : ℝ × (Fin L → ℝ) ↦
        ENNReal.ofReal (Real.exp (pre a.2)) *
          ENNReal.ofReal (Real.exp (lastTerm a.1 a.2))) :=
      (hm_pre.comp measurable_snd).mul hm_last
    rw [lintegral_prod_symm _ hm_prod.aemeasurable]
    have hstep_le : ∀ w' : Fin L → ℝ,
        ∫⁻ z : ℝ, ENNReal.ofReal (Real.exp (pre w')) *
            ENNReal.ofReal (Real.exp (lastTerm z w')) ∂(gaussianReal 0 1) ≤
          ENNReal.ofReal (Real.exp (pre w')) * ENNReal.ofReal (Real.exp 1) := fun w' ↦ by
      let m := pathCount n b' w' L
      let g : ℕ → ℝ≥0∞ := fun k ↦
        ENNReal.ofReal (Real.exp ((1 / 4 : ℝ) * (Real.sqrt (k : ℝ) - Real.sqrt ((m : ℝ) / 2)) ^ 2))
      let step : ℝ → ℕ := fun z ↦ if b (Fin.last L) then m - dyadicSplit m z else dyadicSplit m z
      have hstep_meas : Measurable step := by
        dsimp only [step]
        cases b (Fin.last L)
        · simpa using measurable_dyadicSplit m
        · have hsub : Measurable (fun z : ℝ ↦ m - dyadicSplit m z) :=
            measurable_const.sub (measurable_dyadicSplit m)
          simpa using hsub
      have hlaw : HasLaw step Bin(m, halfUnit) (gaussianReal 0 1) := by
        dsimp only [step]
        cases b (Fin.last L)
        · simpa using hasLaw_dyadicSplit m
        · simpa using hasLaw_sub_dyadicSplit m
      have hcomp : (fun z : ℝ ↦ ENNReal.ofReal (Real.exp (lastTerm z w'))) =
          fun z ↦ g (step z) := rfl
      have hmz : Measurable (fun z : ℝ ↦ ENNReal.ofReal (Real.exp (lastTerm z w'))) :=
        (measurable_of_countable g).comp hstep_meas
      rw [lintegral_const_mul _ hmz]
      refine mul_le_mul_right ?_ _
      rw [hcomp, ← lintegral_map (measurable_of_countable g) hstep_meas, hlaw.map_eq]
      exact lintegral_exp_sqrt_binomial_sub_le m
    refine (lintegral_mono hstep_le).trans ?_
    rw [lintegral_mul_const _ hm_pre]
    refine (mul_le_mul_left (ih b') _).trans_eq ?_
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 2; push_cast; ring

private lemma lintegral_exp_path_hellinger_le (L n : ℕ) (b : Fin L → Bool) :
    ∫⁻ w : Fin L → ℝ,
        ENNReal.ofReal (Real.exp ((1 / 48 : ℝ) *
          ∑ i : Fin L,
            (Real.sqrt (pathCount n b w i.val : ℝ) -
              Real.sqrt ((n : ℝ) / (2 : ℝ) ^ i.val)) ^ 2))
        ∂(pathGaussMeasure L) ≤
      ENNReal.ofReal (Real.exp (L : ℝ)) := by
  refine (lintegral_mono fun w ↦ ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)).trans
    (lintegral_exp_path_step_hellinger n L b)
  linarith [sum_sqrt_sub_sq_le_twelve_mul L n b w]

private lemma lintegral_exp_mul_gaussianReal (t : ℝ) :
    ∫⁻ z : ℝ, ENNReal.ofReal (Real.exp (t * z)) ∂(gaussianReal 0 1) =
      ENNReal.ofReal (Real.exp (t ^ 2 / 2)) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_exp_mul_gaussianReal t)
      (.of_forall fun _ ↦ (Real.exp_pos _).le)]
  have hmgf := congrFun (mgf_id_gaussianReal (μ := 0) (v := 1)) t
  simp only [mgf, id_eq, zero_mul, zero_add, NNReal.coe_one, one_mul] at hmgf
  rw [hmgf]

private lemma lintegral_exp_path_martingale_eq_one (n : ℕ) (θ : ℝ) :
    ∀ (L : ℕ) (b : Fin L → Bool) (c : Fin L → ℝ),
      ∫⁻ w : Fin L → ℝ,
          ENNReal.ofReal (Real.exp
            (θ * ∑ i : Fin L,
                (c i * ((Real.sqrt (pathCount n b w i.val : ℝ) -
                  Real.sqrt ((n : ℝ) / (2 : ℝ) ^ i.val)) / 2)) * w i -
              (θ ^ 2 / 2) * ∑ i : Fin L,
                (c i * ((Real.sqrt (pathCount n b w i.val : ℝ) -
                  Real.sqrt ((n : ℝ) / (2 : ℝ) ^ i.val)) / 2)) ^ 2))
          ∂(pathGaussMeasure L) = 1 := by
  intro L
  induction L with
  | zero => intro _ _; simp [pathGaussMeasure]
  | succ L ih =>
    intro b c
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (L + 1) ↦ ℝ) (Fin.last L)
    have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (L + 1) ↦ gaussianReal 0 1)
      (Fin.last L)
    rw [pathGaussMeasure, ← hmp.symm.lintegral_comp_emb e.symm.measurableEmbedding]
    let b' : Fin L → Bool := fun i ↦ b i.castSucc
    let c' : Fin L → ℝ := fun i ↦ c i.castSucc
    let V' : Fin L → (Fin L → ℝ) → ℝ := fun i w' ↦
      c' i * ((Real.sqrt (pathCount n b' w' i.val : ℝ) - Real.sqrt ((n : ℝ) / (2 : ℝ) ^ i.val)) / 2)
    let Vlast : (Fin L → ℝ) → ℝ := fun w' ↦
      c (Fin.last L) * ((Real.sqrt (pathCount n b' w' L : ℝ) -
        Real.sqrt ((n : ℝ) / (2 : ℝ) ^ L)) / 2)
    let pre : (Fin L → ℝ) → ℝ := fun w' ↦
      θ * ∑ i : Fin L, V' i w' * w' i - (θ ^ 2 / 2) * ∑ i : Fin L, (V' i w') ^ 2
    let lastExp : ℝ → (Fin L → ℝ) → ℝ := fun z w' ↦
      θ * (Vlast w' * z) - (θ ^ 2 / 2) * (Vlast w') ^ 2
    have hsplit : ∀ pair : ℝ × (Fin L → ℝ),
        ENNReal.ofReal (Real.exp
            (θ * ∑ i : Fin (L + 1),
                (c i * ((Real.sqrt (pathCount n b (e.symm pair) i.val : ℝ) -
                  Real.sqrt ((n : ℝ) / (2 : ℝ) ^ i.val)) / 2)) * e.symm pair i -
              (θ ^ 2 / 2) * ∑ i : Fin (L + 1),
                (c i * ((Real.sqrt (pathCount n b (e.symm pair) i.val : ℝ) -
                  Real.sqrt ((n : ℝ) / (2 : ℝ) ^ i.val)) / 2)) ^ 2)) =
          ENNReal.ofReal (Real.exp (pre pair.2)) *
            ENNReal.ofReal (Real.exp (lastExp pair.1 pair.2)) := by
      rintro ⟨z, w'⟩
      have hcast : (fun i : Fin L ↦ e.symm (z, w') i.castSucc) = w' :=
        funext fun i ↦ piFinSuccAbove_last_symm_castSucc z w' i
      have hlast : e.symm (z, w') (Fin.last L) = z := piFinSuccAbove_last_symm_last z w'
      have hpc : ∀ j ≤ L, pathCount n b (e.symm (z, w')) j = pathCount n b' w' j := fun j hj ↦ by
        rw [pathCount_castSucc n b (e.symm (z, w')) j hj, hcast]
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, Fin.sum_univ_castSucc,
        Fin.sum_univ_castSucc]
      congr 2
      have hsum1 :
          ∑ i : Fin L,
              (c i.castSucc * ((Real.sqrt (pathCount n b (e.symm (z, w')) i.castSucc.val : ℝ) -
                Real.sqrt ((n : ℝ) / (2 : ℝ) ^ i.castSucc.val)) / 2)) * e.symm (z, w') i.castSucc =
            ∑ i : Fin L, V' i w' * w' i :=
        Finset.sum_congr rfl fun i _ ↦ by
          rw [Fin.val_castSucc, hpc i.val i.isLt.le, piFinSuccAbove_last_symm_castSucc]
      have hsum2 :
          ∑ i : Fin L,
              (c i.castSucc * ((Real.sqrt (pathCount n b (e.symm (z, w')) i.castSucc.val : ℝ) -
                Real.sqrt ((n : ℝ) / (2 : ℝ) ^ i.castSucc.val)) / 2)) ^ 2 =
            ∑ i : Fin L, (V' i w') ^ 2 :=
        Finset.sum_congr rfl fun i _ ↦ by
          rw [Fin.val_castSucc, hpc i.val i.isLt.le]
      rw [hsum1, hsum2, Fin.val_last, hpc L le_rfl, hlast]
      dsimp only [pre, lastExp, Vlast]; ring
    rw [lintegral_congr hsplit]
    have hm_V' : ∀ i : Fin L, Measurable (V' i) := fun i ↦
      measurable_const.mul
        (((Real.continuous_sqrt.measurable.comp
            ((measurable_of_countable _).comp (measurable_pathCount n L b' i.val))).sub
          measurable_const).div_const 2)
    have hm_Vlast : Measurable Vlast :=
      measurable_const.mul
        (((Real.continuous_sqrt.measurable.comp
            ((measurable_of_countable _).comp (measurable_pathCount n L b' L))).sub
          measurable_const).div_const 2)
    have hm_pre : Measurable (fun w' : Fin L → ℝ ↦ ENNReal.ofReal (Real.exp (pre w'))) :=
      ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
        ((measurable_const.mul (Finset.measurable_sum _ fun i _ ↦
          (hm_V' i).mul (measurable_pi_apply i))).sub
          (measurable_const.mul (Finset.measurable_sum _ fun i _ ↦ (hm_V' i).pow_const 2))))
    have hm_last : Measurable (fun pair : ℝ × (Fin L → ℝ) ↦
        ENNReal.ofReal (Real.exp (lastExp pair.1 pair.2))) :=
      ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
        ((measurable_const.mul ((hm_Vlast.comp measurable_snd).mul measurable_fst)).sub
          (measurable_const.mul ((hm_Vlast.comp measurable_snd).pow_const 2))))
    have hm_prod : Measurable (fun a : ℝ × (Fin L → ℝ) ↦
        ENNReal.ofReal (Real.exp (pre a.2)) *
          ENNReal.ofReal (Real.exp (lastExp a.1 a.2))) :=
      (hm_pre.comp measurable_snd).mul hm_last
    rw [lintegral_prod_symm _ hm_prod.aemeasurable]
    have hinner : ∀ w' : Fin L → ℝ,
        ∫⁻ z : ℝ, ENNReal.ofReal (Real.exp (pre w')) *
            ENNReal.ofReal (Real.exp (lastExp z w')) ∂(gaussianReal 0 1) =
          ENNReal.ofReal (Real.exp (pre w')) := fun w' ↦ by
      have hrew : (fun z : ℝ ↦ ENNReal.ofReal (Real.exp (lastExp z w'))) =
          fun z ↦ ENNReal.ofReal (Real.exp (-((θ * Vlast w') ^ 2 / 2))) *
            ENNReal.ofReal (Real.exp ((θ * Vlast w') * z)) := funext fun z ↦ by
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
        congr 2; dsimp only [lastExp]; ring
      have hmg : Measurable (fun z : ℝ ↦ ENNReal.ofReal (Real.exp ((θ * Vlast w') * z))) :=
        ENNReal.measurable_ofReal.comp
          (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id))
      have hmz : Measurable (fun z : ℝ ↦ ENNReal.ofReal (Real.exp (lastExp z w'))) :=
        hrew ▸ measurable_const.mul hmg
      rw [lintegral_const_mul _ hmz]
      have hgauss : ∫⁻ z : ℝ, ENNReal.ofReal (Real.exp (lastExp z w')) ∂(gaussianReal 0 1) = 1 := by
        rw [hrew, lintegral_const_mul _ hmg,
          lintegral_exp_mul_gaussianReal (θ * Vlast w'),
          ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
          ENNReal.ofReal_one]
      rw [hgauss, mul_one]
    simp_rw [hinner]
    exact ih b' c'

private lemma path_piece2_tail (L n : ℕ) (b : Fin L → Bool) {c : Fin L → ℝ}
    (hc : ∀ i, 0 ≤ c i ∧ c i ≤ 1) {y : ℝ} (hy : 0 ≤ y) :
    (pathGaussMeasure L).real
        {w | 30 * (L : ℝ) + y <
          |∑ i : Fin L,
            (c i * ((Real.sqrt (pathCount n b w i.val : ℝ) -
              Real.sqrt ((n : ℝ) / (2 : ℝ) ^ i.val)) / 2)) * w i|} ≤
      3 * Real.exp (-2 * (L : ℝ) - y / 16) := by
  let V : Fin L → (Fin L → ℝ) → ℝ := fun i w ↦
    c i * ((Real.sqrt (pathCount n b w i.val : ℝ) - Real.sqrt ((n : ℝ) / (2 : ℝ) ^ i.val)) / 2)
  let M : (Fin L → ℝ) → ℝ := fun w ↦ ∑ i : Fin L, V i w * w i
  let Q : (Fin L → ℝ) → ℝ := fun w ↦ ∑ i : Fin L, (V i w) ^ 2
  let R : ℝ := 36 * (L : ℝ) + 6 * y
  have hm_V : ∀ i : Fin L, Measurable (V i) := fun i ↦
    measurable_const.mul
      (((Real.continuous_sqrt.measurable.comp
          ((measurable_of_countable _).comp (measurable_pathCount n L b i.val))).sub
        measurable_const).div_const 2)
  have hm_M : Measurable M :=
    Finset.measurable_sum _ fun i _ ↦ (hm_V i).mul (measurable_pi_apply i)
  have hm_Q : Measurable Q :=
    Finset.measurable_sum _ fun i _ ↦ (hm_V i).pow_const 2
  -- Bad variance event `B = {w | R < Q w}`
  have hB : (pathGaussMeasure L).real {w | R < Q w} ≤ Real.exp (-2 * (L : ℝ) - y / 2) := by
    have hsub : {w : Fin L → ℝ | R < Q w} ⊆
        {w | ENNReal.ofReal (Real.exp (3 * (L : ℝ) + y / 2)) ≤
          ENNReal.ofReal (Real.exp ((1 / 48 : ℝ) *
            ∑ i : Fin L,
              (Real.sqrt (pathCount n b w i.val : ℝ) -
                Real.sqrt ((n : ℝ) / (2 : ℝ) ^ i.val)) ^ 2))} := by
      intro w hw
      refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
      have hQ_le : Q w ≤ (1 / 4 : ℝ) *
          ∑ i : Fin L,
            (Real.sqrt (pathCount n b w i.val : ℝ) -
                Real.sqrt ((n : ℝ) / (2 : ℝ) ^ i.val)) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        dsimp only [V]
        have hci : (c i) ^ 2 ≤ 1 := by nlinarith [(hc i).1, (hc i).2]
        have hsq : (c i * ((Real.sqrt (pathCount n b w i.val : ℝ) -
            Real.sqrt ((n : ℝ) / (2 : ℝ) ^ i.val)) / 2)) ^ 2 =
            (c i) ^ 2 * ((1 / 4 : ℝ) *
              (Real.sqrt (pathCount n b w i.val : ℝ) -
                  Real.sqrt ((n : ℝ) / (2 : ℝ) ^ i.val)) ^ 2) := by
          ring
        rw [hsq]
        exact mul_le_of_le_one_left (by positivity) hci
      simp only [Set.mem_ofPred_eq] at hw
      dsimp only [R] at hw; linarith
    have hm_hell : Measurable (fun w : Fin L → ℝ ↦
        ENNReal.ofReal (Real.exp ((1 / 48 : ℝ) *
          ∑ i : Fin L,
            (Real.sqrt (pathCount n b w i.val : ℝ) -
              Real.sqrt ((n : ℝ) / (2 : ℝ) ^ i.val)) ^ 2))) :=
      ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
        (measurable_const.mul (Finset.measurable_sum _ fun i _ ↦
          (((Real.continuous_sqrt.measurable.comp
              ((measurable_of_countable _).comp (measurable_pathCount n L b i.val))).sub
            measurable_const).pow_const 2))))
    have hmarkov := mul_meas_ge_le_lintegral₀ (μ := pathGaussMeasure L) hm_hell.aemeasurable
      (ENNReal.ofReal (Real.exp (3 * (L : ℝ) + y / 2)))
    have hmul : ENNReal.ofReal (Real.exp (3 * (L : ℝ) + y / 2)) *
        (pathGaussMeasure L) {w | R < Q w} ≤ ENNReal.ofReal (Real.exp (L : ℝ)) :=
      (mul_le_mul_right (measure_mono hsub) _).trans
        (hmarkov.trans (lintegral_exp_path_hellinger_le L n b))
    have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmul
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le,
      ENNReal.toReal_ofReal (Real.exp_pos _).le, ← measureReal_def] at hreal
    have hdiv := (le_div_iff₀' (Real.exp_pos (3 * (L : ℝ) + y / 2))).mpr hreal
    rw [← Real.exp_sub, show (L : ℝ) - (3 * (L : ℝ) + y / 2) = -2 * (L : ℝ) - y / 2 by ring]
      at hdiv
    exact hdiv
  -- Martingale tail helper for sign `s ∈ {1, -1}`
  have hmart : ∀ s : ℝ, s ^ 2 = 1 →
      (pathGaussMeasure L).real {w | 30 * (L : ℝ) + y < s * M w ∧ Q w ≤ R} ≤
        Real.exp (-2 * (L : ℝ) - y / 16) := fun s hs2 ↦ by
    let θ : ℝ := s / 12
    have hθ2 : θ ^ 2 / 2 = 1 / 288 := by dsimp only [θ]; rw [div_pow, hs2]; norm_num
    have hsub : {w : Fin L → ℝ | 30 * (L : ℝ) + y < s * M w ∧ Q w ≤ R} ⊆
        {w | ENNReal.ofReal (Real.exp (2 * (L : ℝ) + y / 16)) ≤
          ENNReal.ofReal (Real.exp (θ * M w - (θ ^ 2 / 2) * Q w))} := by
      intro w ⟨hw1, hw2⟩
      refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
      have hθM : θ * M w = (s * M w) / 12 := by dsimp only [θ]; ring
      rw [hθM, hθ2]
      dsimp only [R] at hw2
      linarith [Nat.cast_nonneg (α := ℝ) L]
    have hm_exp : Measurable (fun w : Fin L → ℝ ↦
        ENNReal.ofReal (Real.exp (θ * M w - (θ ^ 2 / 2) * Q w))) :=
      ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
        ((measurable_const.mul hm_M).sub (measurable_const.mul hm_Q)))
    have hmarkov := mul_meas_ge_le_lintegral₀ (μ := pathGaussMeasure L) hm_exp.aemeasurable
      (ENNReal.ofReal (Real.exp (2 * (L : ℝ) + y / 16)))
    have hmul : ENNReal.ofReal (Real.exp (2 * (L : ℝ) + y / 16)) *
        (pathGaussMeasure L) {w | 30 * (L : ℝ) + y < s * M w ∧ Q w ≤ R} ≤ 1 :=
      (mul_le_mul_right (measure_mono hsub) _).trans
        (hmarkov.trans (lintegral_exp_path_martingale_eq_one n θ L b c).le)
    have hreal := ENNReal.toReal_mono ENNReal.one_ne_top hmul
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le, ENNReal.toReal_one,
      ← measureReal_def] at hreal
    have hdiv := (le_div_iff₀' (Real.exp_pos (2 * (L : ℝ) + y / 16))).mpr hreal
    rw [one_div, ← Real.exp_neg, show -(2 * (L : ℝ) + y / 16) = -2 * (L : ℝ) - y / 16 by ring]
      at hdiv
    exact hdiv
  have hpos := hmart 1 (by norm_num)
  have hneg := hmart (-1) (by norm_num)
  have hunion : {w : Fin L → ℝ | 30 * (L : ℝ) + y < |M w|} ⊆
      ({w | 30 * (L : ℝ) + y < 1 * M w ∧ Q w ≤ R} ∪
        {w | 30 * (L : ℝ) + y < (-1) * M w ∧ Q w ≤ R}) ∪
      {w | R < Q w} := by
    intro w hw
    simp only [Set.mem_ofPred_eq] at hw
    by_cases hQ : Q w ≤ R
    · left
      rcases le_total 0 (M w) with h0 | h0
      · left; exact ⟨by rw [abs_of_nonneg h0] at hw; linarith, hQ⟩
      · right; exact ⟨by rw [abs_of_nonpos h0] at hw; linarith, hQ⟩
    · right; exact lt_of_not_ge hQ
  have hB_le : Real.exp (-2 * (L : ℝ) - y / 2) ≤ Real.exp (-2 * (L : ℝ) - y / 16) :=
    Real.exp_le_exp.mpr (by linarith)
  calc
    (pathGaussMeasure L).real {w | 30 * (L : ℝ) + y < |M w|}
      ≤ (pathGaussMeasure L).real
          (({w | 30 * (L : ℝ) + y < 1 * M w ∧ Q w ≤ R} ∪
            {w | 30 * (L : ℝ) + y < (-1) * M w ∧ Q w ≤ R}) ∪ {w | R < Q w}) :=
          measureReal_mono hunion
    _ ≤ (pathGaussMeasure L).real
          ({w | 30 * (L : ℝ) + y < 1 * M w ∧ Q w ≤ R} ∪
            {w | 30 * (L : ℝ) + y < (-1) * M w ∧ Q w ≤ R}) +
        (pathGaussMeasure L).real {w | R < Q w} := measureReal_union_le _ _
    _ ≤ ((pathGaussMeasure L).real {w | 30 * (L : ℝ) + y < 1 * M w ∧ Q w ≤ R} +
          (pathGaussMeasure L).real {w | 30 * (L : ℝ) + y < (-1) * M w ∧ Q w ≤ R}) +
        (pathGaussMeasure L).real {w | R < Q w} :=
          add_le_add (measureReal_union_le _ _) le_rfl
    _ ≤ (Real.exp (-2 * (L : ℝ) - y / 16) + Real.exp (-2 * (L : ℝ) - y / 16)) +
        Real.exp (-2 * (L : ℝ) - y / 16) := by linarith
    _ = 3 * Real.exp (-2 * (L : ℝ) - y / 16) := by ring

/-! ### Combined root-to-leaf path tail and dyadic grid-point pull-back -/

/-- **Combined root-to-leaf path tail bound**: for any depth `L`, sample size `n`, direction
`b : Fin L → Bool`, weights `c : Fin L → ℝ` in `[0, 1]`, and `y ≥ 0`, the Schauder coupling
discrepancy along the path exceeds `763 * L + y` with probability at most
`4 * exp (-2 * L - y / 288)`. -/
theorem dyadic_path_tail (L n : ℕ) (b : Fin L → Bool) {c : Fin L → ℝ}
    (hc : ∀ i, 0 ≤ c i ∧ c i ≤ 1) {y : ℝ} (hy : 0 ≤ y) :
    (pathGaussMeasure L).real
        {w | 763 * (L : ℝ) + y <
          |∑ i : Fin L, c i *
            ((dyadicSplit (pathCount n b w i.val) (w i) : ℝ) -
              (pathCount n b w i.val : ℝ) / 2 -
              Real.sqrt ((n : ℝ) / (2 : ℝ) ^ i.val) / 2 * w i)|} ≤
      4 * Real.exp (-2 * (L : ℝ) - y / 288) := by
  let A : (Fin L → ℝ) → ℝ := fun w ↦
    ∑ i : Fin L, c i *
      ((dyadicSplit (pathCount n b w i.val) (w i) : ℝ) -
        ((pathCount n b w i.val : ℝ) / 2 + Real.sqrt (pathCount n b w i.val : ℝ) / 2 * w i))
  let B : (Fin L → ℝ) → ℝ := fun w ↦
    ∑ i : Fin L,
      (c i * ((Real.sqrt (pathCount n b w i.val : ℝ) -
        Real.sqrt ((n : ℝ) / (2 : ℝ) ^ i.val)) / 2)) * w i
  have hdecomp : ∀ w : Fin L → ℝ,
      ∑ i : Fin L, c i *
          ((dyadicSplit (pathCount n b w i.val) (w i) : ℝ) -
            (pathCount n b w i.val : ℝ) / 2 -
            Real.sqrt ((n : ℝ) / (2 : ℝ) ^ i.val) / 2 * w i) = A w + B w := fun w ↦ by
    dsimp only [A, B]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  simp_rw [hdecomp]
  have hsub : {w : Fin L → ℝ | 763 * (L : ℝ) + y < |A w + B w|} ⊆
      {w | 733 * (L : ℝ) + y / 2 < |A w|} ∪ {w | 30 * (L : ℝ) + y / 2 < |B w|} := by
    intro w hw
    simp only [Set.mem_ofPred_eq] at hw
    by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt] at hnot
    linarith [abs_add_le (A w) (B w)]
  have h1 := path_piece1_tail L n b hc (y / 2)
  have h2 := path_piece2_tail L n b hc (by linarith : 0 ≤ y / 2)
  have h1_eq : -2 * (L : ℝ) - (y / 2) / 144 = -2 * (L : ℝ) - y / 288 := by ring
  have h2_le : Real.exp (-2 * (L : ℝ) - (y / 2) / 16) ≤ Real.exp (-2 * (L : ℝ) - y / 288) :=
    Real.exp_le_exp.mpr (by linarith)
  rw [h1_eq] at h1
  calc
    (pathGaussMeasure L).real {w | 763 * (L : ℝ) + y < |A w + B w|}
      ≤ (pathGaussMeasure L).real
          ({w | 733 * (L : ℝ) + y / 2 < |A w|} ∪ {w | 30 * (L : ℝ) + y / 2 < |B w|}) :=
          measureReal_mono hsub
    _ ≤ (pathGaussMeasure L).real {w | 733 * (L : ℝ) + y / 2 < |A w|} +
        (pathGaussMeasure L).real {w | 30 * (L : ℝ) + y / 2 < |B w|} :=
          measureReal_union_le _ _
    _ ≤ Real.exp (-2 * (L : ℝ) - y / 288) + 3 * Real.exp (-2 * (L : ℝ) - y / 288) := by linarith
    _ = 4 * Real.exp (-2 * (L : ℝ) - y / 288) := by ring

/-- **Dyadic grid-point coupling tail bound on `dyadicTreeMeasure L`**: for any `m < 2^L` and
`y ≥ 0`, the Schauder coupling error at grid point `m / 2^L` exceeds `763 * L + y` with
probability at most `4 * exp (-2 * L - y / 288)`. -/
theorem dyadic_grid_point_tail (L n : ℕ) {m : ℕ} (hm : m < 2 ^ L) {y : ℝ} (hy : 0 ≤ y) :
    (dyadicTreeMeasure L).real
        {z | 763 * (L : ℝ) + y <
          |∑ j : Fin L, schauderWeight L j.val m *
            ((dyadicSplit (dyadicTreeCount n z j.val (m / 2 ^ (L - j.val)))
                (pathProj L hm z j) : ℝ) -
              (dyadicTreeCount n z j.val (m / 2 ^ (L - j.val)) : ℝ) / 2 -
              Real.sqrt ((n : ℝ) / (2 : ℝ) ^ j.val) / 2 * pathProj L hm z j)|} ≤
      4 * Real.exp (-2 * (L : ℝ) - y / 288) := by
  let b : Fin L → Bool := fun j ↦ dyadicBit L m j.val
  let c : Fin L → ℝ := fun j ↦ schauderWeight L j.val m
  have hc : ∀ j : Fin L, 0 ≤ c j ∧ c j ≤ 1 := fun j ↦
    ⟨schauderWeight_nonneg L j.val m, schauderWeight_le_one L j.isLt m⟩
  let S : Set (Fin L → ℝ) :=
    {w | 763 * (L : ℝ) + y <
      |∑ j : Fin L, c j *
        ((dyadicSplit (pathCount n b w j.val) (w j) : ℝ) -
          (pathCount n b w j.val : ℝ) / 2 -
          Real.sqrt ((n : ℝ) / (2 : ℝ) ^ j.val) / 2 * w j)|}
  have hS_meas : MeasurableSet S := by
    refine measurableSet_lt measurable_const (continuous_abs.measurable.comp
      (Finset.measurable_sum _ fun j _ ↦ measurable_const.mul ?_))
    have hm_pc : Measurable (fun w : Fin L → ℝ ↦ pathCount n b w j.val) :=
      measurable_pathCount n L b j.val
    have hm_sp : Measurable (fun w : Fin L → ℝ ↦ dyadicSplit (pathCount n b w j.val) (w j)) :=
      measurable_uncurry_dyadicSplit.comp (hm_pc.prodMk (measurable_pi_apply j))
    exact (((measurable_of_countable _).comp hm_sp).sub
      (((measurable_of_countable _).comp hm_pc).div_const 2)).sub
      (measurable_const.mul (measurable_pi_apply j))
  have hpre : pathProj L hm ⁻¹' S =
      {z | 763 * (L : ℝ) + y <
        |∑ j : Fin L, schauderWeight L j.val m *
          ((dyadicSplit (dyadicTreeCount n z j.val (m / 2 ^ (L - j.val)))
              (pathProj L hm z j) : ℝ) -
            (dyadicTreeCount n z j.val (m / 2 ^ (L - j.val)) : ℝ) / 2 -
            Real.sqrt ((n : ℝ) / (2 : ℝ) ^ j.val) / 2 * pathProj L hm z j)|} := by
    ext z
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, S, c]
    have hsum :
        (∑ j : Fin L, schauderWeight L j.val m *
            ((dyadicSplit (pathCount n b (pathProj L hm z) j.val) (pathProj L hm z j) : ℝ) -
              (pathCount n b (pathProj L hm z) j.val : ℝ) / 2 -
              Real.sqrt ((n : ℝ) / (2 : ℝ) ^ j.val) / 2 * pathProj L hm z j)) =
          ∑ j : Fin L, schauderWeight L j.val m *
            ((dyadicSplit (dyadicTreeCount n z j.val (m / 2 ^ (L - j.val)))
                (pathProj L hm z j) : ℝ) -
              (dyadicTreeCount n z j.val (m / 2 ^ (L - j.val)) : ℝ) / 2 -
              Real.sqrt ((n : ℝ) / (2 : ℝ) ^ j.val) / 2 * pathProj L hm z j) :=
      Finset.sum_congr rfl fun j _ ↦ by
        rw [dyadicTreeCount_eq_pathCount n L hm z j.val j.isLt.le]
    rw [hsum]
  rw [← hpre, (measurePreserving_pathProj L hm).measureReal_preimage hS_meas.nullMeasurableSet]
  exact dyadic_path_tail L n b hc hy

/-! ### Haar Gaussian array on `stdWienerMeasure` -/

section HaarGaussian

/-- Dyadic grid point `k / 2^j` as an element of `unitInterval`. -/
noncomputable def dyadicUnitPt (j k : ℕ) (hk : k ≤ 2 ^ j) : unitInterval :=
  ⟨(k : ℝ) / (2 ^ j : ℝ),
    ⟨by positivity, (div_le_one (by positivity)).mpr (by exact_mod_cast hk)⟩⟩

/-- Value coercion of `dyadicUnitPt`. -/
@[simp]
lemma dyadicUnitPt_coe (j k : ℕ) (hk : k ≤ 2 ^ j) :
    ((dyadicUnitPt j k hk : unitInterval) : ℝ) = (k : ℝ) / (2 ^ j : ℝ) := by rfl

/-- Refining a level-`j` dyadic grid point to level `L ≥ j`. -/
lemma dyadicUnitPt_refine (j L k : ℕ) (hjL : j ≤ L) (hk : k ≤ 2 ^ j) :
    dyadicUnitPt j k hk =
      dyadicUnitPt L (k * 2 ^ (L - j)) (by
        calc k * 2 ^ (L - j) ≤ 2 ^ j * 2 ^ (L - j) := Nat.mul_le_mul_right _ hk
        _ = 2 ^ L := by rw [← pow_add, Nat.add_sub_of_le hjL]) := by
  apply Subtype.ext
  simp only [dyadicUnitPt_coe, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  have hpow : (2 : ℝ) ^ L = (2 : ℝ) ^ j * (2 : ℝ) ^ (L - j) := by
    rw [← pow_add, Nat.add_sub_of_le hjL]
  rw [hpow]
  field_simp

/-- Normalized Haar midpoint residuals of a continuous path `γ ∈ C(unitInterval, ℝ)` at all
internal nodes of the depth-`L` dyadic tree. -/
noncomputable def haarZ (L : ℕ) (γ : C(unitInterval, ℝ)) (p : DyadicIdx L) : ℝ :=
  Real.sqrt ((2 : ℝ) ^ (p.1.val + 2)) *
    (γ (dyadicUnitPt (p.1.val + 1) (2 * p.2.val + 1) (by rw [pow_succ]; omega)) -
      (γ (dyadicUnitPt p.1.val p.2.val p.2.isLt.le) +
        γ (dyadicUnitPt p.1.val (p.2.val + 1) p.2.isLt)) / 2)

/-- Coordinate evaluation of `haarZ`. -/
lemma haarZ_apply (L : ℕ) (γ : C(unitInterval, ℝ)) (p : DyadicIdx L) :
    haarZ L γ p =
      Real.sqrt ((2 : ℝ) ^ (p.1.val + 2)) *
        (γ (dyadicUnitPt (p.1.val + 1) (2 * p.2.val + 1) (by rw [pow_succ]; omega)) -
          (γ (dyadicUnitPt p.1.val p.2.val p.2.isLt.le) +
            γ (dyadicUnitPt p.1.val (p.2.val + 1) p.2.isLt)) / 2) := by rfl

lemma measurable_haarZ (L : ℕ) : Measurable (haarZ L) :=
  Measurable.of_eval fun _ ↦
    measurable_const.mul ((ContinuousMap.measurable_eval _).sub
      (((ContinuousMap.measurable_eval _).add (ContinuousMap.measurable_eval _)).div_const 2))

private noncomputable def tentCov (a b s : ℝ) : ℝ :=
  min ((a + b) / 2) s - (min a s + min b s) / 2

private lemma tentCov_of_le_left {a b s : ℝ} (hab : a ≤ b) (hs : s ≤ a) :
    tentCov a b s = 0 := by
  have hm : s ≤ (a + b) / 2 := by linarith
  have hb : s ≤ b := hs.trans hab
  simp only [tentCov, min_eq_right hm, min_eq_right hs, min_eq_right hb]; ring

private lemma tentCov_of_left_half {a b s : ℝ} (h1 : a ≤ s) (h2 : s ≤ (a + b) / 2) :
    tentCov a b s = (s - a) / 2 := by
  have hb : s ≤ b := by linarith
  simp only [tentCov, min_eq_right h2, min_eq_left h1, min_eq_right hb]; ring

private lemma tentCov_of_right_half {a b s : ℝ} (h1 : (a + b) / 2 ≤ s) (h2 : s ≤ b) :
    tentCov a b s = (b - s) / 2 := by
  have ha : a ≤ s := by linarith
  simp only [tentCov, min_eq_left h1, min_eq_left ha, min_eq_right h2]; ring

private lemma tentCov_of_right_le {a b s : ℝ} (hab : a ≤ b) (hs : b ≤ s) :
    tentCov a b s = 0 := by
  have hm : (a + b) / 2 ≤ s := by linarith
  have ha : a ≤ s := hab.trans hs
  simp only [tentCov, min_eq_left hm, min_eq_left ha, min_eq_left hs]; ring

private lemma tentCov_mid_sub_avg_zero_of_le {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (h : d ≤ a ∨ (a ≤ c ∧ d ≤ (a + b) / 2) ∨ ((a + b) / 2 ≤ c ∧ d ≤ b) ∨ b ≤ c) :
    tentCov a b ((c + d) / 2) - (tentCov a b c + tentCov a b d) / 2 = 0 := by
  rcases h with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | h
  · rw [tentCov_of_le_left hab (by linarith), tentCov_of_le_left hab (by linarith),
      tentCov_of_le_left hab h]; ring
  · rw [tentCov_of_left_half (by linarith) (by linarith),
      tentCov_of_left_half h1 (by linarith), tentCov_of_left_half (by linarith) h2]; ring
  · rw [tentCov_of_right_half (by linarith) (by linarith),
      tentCov_of_right_half h1 (by linarith), tentCov_of_right_half (by linarith) h2]; ring
  · rw [tentCov_of_right_le hab (by linarith), tentCov_of_right_le hab h,
      tentCov_of_right_le hab (by linarith)]; ring

private lemma covariance_haarZ_eval (L : ℕ) (p : DyadicIdx L) (s : unitInterval) :
    cov[fun γ : C(unitInterval, ℝ) ↦ haarZ L γ p, fun γ ↦ γ s;
        (stdWienerMeasure : Measure C(unitInterval, ℝ))] =
      Real.sqrt ((2 : ℝ) ^ (p.1.val + 2)) *
        tentCov ((p.2.val : ℝ) / (2 ^ p.1.val : ℝ))
          (((p.2.val + 1 : ℕ) : ℝ) / (2 ^ p.1.val : ℝ)) s := by
  let W : Measure C(unitInterval, ℝ) := (stdWienerMeasure : Measure C(unitInterval, ℝ))
  have hW : IsWienerMeasure 1 W := isWienerMeasure_wienerMeasure 1
  let tm := dyadicUnitPt (p.1.val + 1) (2 * p.2.val + 1) (by rw [pow_succ]; omega)
  let ta := dyadicUnitPt p.1.val p.2.val p.2.isLt.le
  let tb := dyadicUnitPt p.1.val (p.2.val + 1) p.2.isLt
  have hm_m : MemLp (fun γ : C(unitInterval, ℝ) ↦ γ tm) 2 W := (hW.hasGaussianLaw_eval tm).memLp_two
  have hm_a : MemLp (fun γ : C(unitInterval, ℝ) ↦ γ ta) 2 W := (hW.hasGaussianLaw_eval ta).memLp_two
  have hm_b : MemLp (fun γ : C(unitInterval, ℝ) ↦ γ tb) 2 W := (hW.hasGaussianLaw_eval tb).memLp_two
  have hm_s : MemLp (fun γ : C(unitInterval, ℝ) ↦ γ s) 2 W := (hW.hasGaussianLaw_eval s).memLp_two
  have hadd : MemLp (fun γ : C(unitInterval, ℝ) ↦ γ ta + γ tb) 2 W := hm_a.add hm_b
  have havg : MemLp (fun γ : C(unitInterval, ℝ) ↦ (γ ta + γ tb) / 2) 2 W := by
    rw [show (fun γ : C(unitInterval, ℝ) ↦ (γ ta + γ tb) / 2) =
        fun γ ↦ (2 : ℝ)⁻¹ * (γ ta + γ tb) by ext γ; ring]
    exact hadd.const_mul (2 : ℝ)⁻¹
  change cov[fun γ ↦ Real.sqrt ((2 : ℝ) ^ (p.1.val + 2)) * (γ tm - (γ ta + γ tb) / 2),
      fun γ ↦ γ s; W] = _
  rw [covariance_const_mul_left, covariance_fun_sub_left hm_m havg hm_s]
  have hdiv : cov[fun γ : C(unitInterval, ℝ) ↦ (γ ta + γ tb) / 2, fun γ ↦ γ s; W] =
      (cov[fun γ ↦ γ ta, fun γ ↦ γ s; W] + cov[fun γ ↦ γ tb, fun γ ↦ γ s; W]) / 2 := by
    rw [show (fun γ : C(unitInterval, ℝ) ↦ (γ ta + γ tb) / 2) =
        fun γ ↦ (2 : ℝ)⁻¹ * (γ ta + γ tb) by ext γ; ring, covariance_const_mul_left]
    change (2 : ℝ)⁻¹ * cov[(fun γ ↦ γ ta) + (fun γ ↦ γ tb), fun γ ↦ γ s; W] = _
    rw [covariance_add_left hm_a hm_b hm_s]; ring
  rw [hdiv, hW.covariance_eval tm s, hW.covariance_eval ta s, hW.covariance_eval tb s]
  simp only [NNReal.coe_one, one_mul, tm, ta, tb, dyadicUnitPt_coe, tentCov]
  have hmid : (((2 * p.2.val + 1 : ℕ) : ℝ) / (2 ^ (p.1.val + 1) : ℝ)) =
      ((p.2.val : ℝ) / (2 ^ p.1.val : ℝ) + ((p.2.val + 1 : ℕ) : ℝ) / (2 ^ p.1.val : ℝ)) / 2 := by
    push_cast; rw [pow_succ]; ring
  rw [hmid]

private lemma covariance_haarZ_eq (L : ℕ) (p q : DyadicIdx L) :
    cov[fun γ : C(unitInterval, ℝ) ↦ haarZ L γ p, fun γ ↦ haarZ L γ q;
        (stdWienerMeasure : Measure C(unitInterval, ℝ))] =
      if p = q then 1 else 0 := by
  let W : Measure C(unitInterval, ℝ) := (stdWienerMeasure : Measure C(unitInterval, ℝ))
  have hW : IsWienerMeasure 1 W := isWienerMeasure_wienerMeasure 1
  have hmem_haar : ∀ r : DyadicIdx L, MemLp (fun γ : C(unitInterval, ℝ) ↦ haarZ L γ r) 2 W := by
    intro r
    have h1 := (hW.hasGaussianLaw_eval (dyadicUnitPt (r.1.val + 1) (2 * r.2.val + 1)
      (by rw [pow_succ]; omega))).memLp_two
    have h2 := (hW.hasGaussianLaw_eval (dyadicUnitPt r.1.val r.2.val r.2.isLt.le)).memLp_two
    have h3 := (hW.hasGaussianLaw_eval (dyadicUnitPt r.1.val (r.2.val + 1) r.2.isLt)).memLp_two
    have hadd : MemLp (fun γ : C(unitInterval, ℝ) ↦
        γ (dyadicUnitPt r.1.val r.2.val r.2.isLt.le) +
          γ (dyadicUnitPt r.1.val (r.2.val + 1) r.2.isLt)) 2 W := h2.add h3
    have havg : MemLp (fun γ : C(unitInterval, ℝ) ↦
        (γ (dyadicUnitPt r.1.val r.2.val r.2.isLt.le) +
          γ (dyadicUnitPt r.1.val (r.2.val + 1) r.2.isLt)) / 2) 2 W := by
      rw [show (fun γ : C(unitInterval, ℝ) ↦
          (γ (dyadicUnitPt r.1.val r.2.val r.2.isLt.le) +
            γ (dyadicUnitPt r.1.val (r.2.val + 1) r.2.isLt)) / 2) =
          fun γ ↦ (2 : ℝ)⁻¹ * (γ (dyadicUnitPt r.1.val r.2.val r.2.isLt.le) +
            γ (dyadicUnitPt r.1.val (r.2.val + 1) r.2.isLt)) by ext γ; ring]
      exact hadd.const_mul (2 : ℝ)⁻¹
    exact (h1.sub havg).const_mul _
  have hformula : ∀ r s : DyadicIdx L,
      cov[fun γ : C(unitInterval, ℝ) ↦ haarZ L γ r, fun γ ↦ haarZ L γ s; W] =
        Real.sqrt ((2 : ℝ) ^ (r.1.val + 2)) * Real.sqrt ((2 : ℝ) ^ (s.1.val + 2)) *
          (tentCov ((r.2.val : ℝ) / (2 ^ r.1.val : ℝ)) (((r.2.val + 1 : ℕ) : ℝ) / (2 ^ r.1.val : ℝ))
              ((((s.2.val : ℝ) / (2 ^ s.1.val : ℝ)) +
                (((s.2.val + 1 : ℕ) : ℝ) / (2 ^ s.1.val : ℝ))) / 2) -
            (tentCov ((r.2.val : ℝ) / (2 ^ r.1.val : ℝ)) (((r.2.val +
                1 : ℕ) : ℝ) / (2 ^ r.1.val : ℝ))
                ((s.2.val : ℝ) / (2 ^ s.1.val : ℝ)) +
              tentCov ((r.2.val : ℝ) / (2 ^ r.1.val : ℝ)) (((r.2.val +
                  1 : ℕ) : ℝ) / (2 ^ r.1.val : ℝ))
                (((s.2.val + 1 : ℕ) : ℝ) / (2 ^ s.1.val : ℝ))) / 2) := by
    intro r s
    let sm := dyadicUnitPt (s.1.val + 1) (2 * s.2.val + 1) (by rw [pow_succ]; omega)
    let sa := dyadicUnitPt s.1.val s.2.val s.2.isLt.le
    let sb := dyadicUnitPt s.1.val (s.2.val + 1) s.2.isLt
    have hm_m := (hW.hasGaussianLaw_eval sm).memLp_two
    have hm_a := (hW.hasGaussianLaw_eval sa).memLp_two
    have hm_b := (hW.hasGaussianLaw_eval sb).memLp_two
    have hadd : MemLp (fun γ : C(unitInterval, ℝ) ↦ γ sa + γ sb) 2 W := hm_a.add hm_b
    have havg : MemLp (fun γ : C(unitInterval, ℝ) ↦ (γ sa + γ sb) / 2) 2 W := by
      rw [show (fun γ : C(unitInterval, ℝ) ↦ (γ sa + γ sb) / 2) =
          fun γ ↦ (2 : ℝ)⁻¹ * (γ sa + γ sb) by ext γ; ring]
      exact hadd.const_mul (2 : ℝ)⁻¹
    change cov[fun γ ↦ haarZ L γ r,
        fun γ ↦ Real.sqrt ((2 : ℝ) ^ (s.1.val + 2)) * (γ sm - (γ sa + γ sb) / 2); W] = _
    rw [covariance_const_mul_right, covariance_fun_sub_right (hmem_haar r) hm_m havg]
    have hdiv : cov[fun γ ↦ haarZ L γ r, fun γ ↦ (γ sa + γ sb) / 2; W] =
        (cov[fun γ ↦ haarZ L γ r, fun γ ↦ γ sa; W] +
          cov[fun γ ↦ haarZ L γ r, fun γ ↦ γ sb; W]) / 2 := by
      rw [show (fun γ : C(unitInterval, ℝ) ↦ (γ sa + γ sb) / 2) =
          fun γ ↦ (2 : ℝ)⁻¹ * (γ sa + γ sb) by ext γ; ring, covariance_const_mul_right]
      change (2 : ℝ)⁻¹ * cov[fun γ ↦ haarZ L γ r, (fun γ ↦ γ sa) + (fun γ ↦ γ sb); W] = _
      rw [covariance_add_right (hmem_haar r) hm_a hm_b]; ring
    rw [hdiv, covariance_haarZ_eval L r sm, covariance_haarZ_eval L r sa,
      covariance_haarZ_eval L r sb]
    simp only [sm, sa, sb, dyadicUnitPt_coe]
    have hmid : (((2 * s.2.val + 1 : ℕ) : ℝ) / (2 ^ (s.1.val + 1) : ℝ)) =
        ((s.2.val : ℝ) / (2 ^ s.1.val : ℝ) + ((s.2.val + 1 : ℕ) : ℝ) / (2 ^ s.1.val : ℝ)) / 2 := by
      push_cast; rw [pow_succ]; ring
    rw [hmid]; ring
  have hzero_of_le : ∀ r s : DyadicIdx L, r ≠ s → r.1.val ≤ s.1.val →
      cov[fun γ : C(unitInterval, ℝ) ↦ haarZ L γ r, fun γ ↦ haarZ L γ s; W] = 0 := by
    intro r s hne hle
    rw [hformula r s]
    set a := (r.2.val : ℝ) / (2 ^ r.1.val : ℝ)
    set b := ((r.2.val + 1 : ℕ) : ℝ) / (2 ^ r.1.val : ℝ)
    set c := (s.2.val : ℝ) / (2 ^ s.1.val : ℝ)
    set d := ((s.2.val + 1 : ℕ) : ℝ) / (2 ^ s.1.val : ℝ)
    have hab : a ≤ b := div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ _) (by positivity)
    have hcd : c ≤ d := div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ _) (by positivity)
    have hcases : d ≤ a ∨ (a ≤ c ∧ d ≤ (a + b) / 2) ∨ ((a + b) / 2 ≤ c ∧ d ≤ b) ∨ b ≤ c := by
      rcases eq_or_lt_of_le hle with heq | hlt
      · have hkne : r.2.val ≠ s.2.val := by
          intro hk
          apply hne
          rcases r with ⟨⟨jr, hjr⟩, ⟨kr, hkr⟩⟩
          rcases s with ⟨⟨js, hjs⟩, ⟨ks, hks⟩⟩
          dsimp only at heq hk
          subst heq; subst hk; rfl
        have hpos : (0 : ℝ) < (2 ^ r.1.val : ℝ) := by positivity
        have hpow_eq : (2 ^ s.1.val : ℝ) = (2 ^ r.1.val : ℝ) := by rw [heq]
        rcases lt_or_gt_of_ne hkne with hkl | hkl
        · right; right; right
          change ((r.2.val + 1 : ℕ) : ℝ) / (2 ^ r.1.val : ℝ) ≤ (s.2.val : ℝ) / (2 ^ s.1.val : ℝ)
          rw [hpow_eq]
          exact div_le_div_of_nonneg_right (by exact_mod_cast hkl) hpos.le
        · left
          change ((s.2.val + 1 : ℕ) : ℝ) / (2 ^ s.1.val : ℝ) ≤ (r.2.val : ℝ) / (2 ^ r.1.val : ℝ)
          rw [hpow_eq]
          exact div_le_div_of_nonneg_right (by exact_mod_cast hkl) hpos.le
      · let e : ℕ := s.1.val - (r.1.val + 1)
        have hpow_nat : 2 ^ s.1.val = 2 ^ (r.1.val + 1) * 2 ^ e := by
          rw [← pow_add, show r.1.val + 1 + e = s.1.val by omega]
        have hpow_r : (2 : ℝ) ^ s.1.val = 2 * (2 : ℝ) ^ r.1.val * (2 : ℝ) ^ e := by
          have : (2 : ℝ) ^ s.1.val = (2 : ℝ) ^ (r.1.val + 1) * (2 : ℝ) ^ e := by
            exact_mod_cast hpow_nat
          rw [this, pow_succ]; ring
        have hpos : (0 : ℝ) < (2 ^ s.1.val : ℝ) := by positivity
        have ha_eq : a = ((2 * r.2.val * 2 ^ e : ℕ) : ℝ) / (2 ^ s.1.val : ℝ) := by
          dsimp only [a]; rw [hpow_r]; push_cast; field_simp
        have hm_eq : (a + b) / 2 = (((2 * r.2.val + 1) * 2 ^ e : ℕ) : ℝ) / (2 ^ s.1.val : ℝ) := by
          dsimp only [a, b]; rw [hpow_r]; push_cast; field_simp; ring
        have hb_eq : b = (((2 * r.2.val + 2) * 2 ^ e : ℕ) : ℝ) / (2 ^ s.1.val : ℝ) := by
          dsimp only [b]; rw [hpow_r]; push_cast; field_simp
        have hnat : s.2.val + 1 ≤ 2 * r.2.val * 2 ^ e ∨
            (2 * r.2.val * 2 ^ e ≤ s.2.val ∧ s.2.val + 1 ≤ (2 * r.2.val + 1) * 2 ^ e) ∨
            ((2 * r.2.val + 1) * 2 ^ e ≤ s.2.val ∧ s.2.val + 1 ≤ (2 * r.2.val + 2) * 2 ^ e) ∨
            (2 * r.2.val + 2) * 2 ^ e ≤ s.2.val := by omega
        rcases hnat with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩ | h1
        · left; rw [ha_eq]; exact div_le_div_of_nonneg_right (by exact_mod_cast h1) hpos.le
        · right; left; rw [hm_eq, ha_eq]
          exact ⟨div_le_div_of_nonneg_right (by exact_mod_cast h1) hpos.le,
            div_le_div_of_nonneg_right (by exact_mod_cast h2) hpos.le⟩
        · right; right; left; rw [hm_eq, hb_eq]
          exact ⟨div_le_div_of_nonneg_right (by exact_mod_cast h1) hpos.le,
            div_le_div_of_nonneg_right (by exact_mod_cast h2) hpos.le⟩
        · right; right; right; rw [hb_eq]
          exact div_le_div_of_nonneg_right (by exact_mod_cast h1) hpos.le
    rw [tentCov_mid_sub_avg_zero_of_le hab hcd hcases, mul_zero]
  split_ifs with heq
  · subst heq
    rw [hformula p p]
    set a := (p.2.val : ℝ) / (2 ^ p.1.val : ℝ)
    set b := ((p.2.val + 1 : ℕ) : ℝ) / (2 ^ p.1.val : ℝ)
    have hab : a ≤ b := div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ _) (by positivity)
    rw [tentCov_of_le_left hab le_rfl, tentCov_of_right_le hab le_rfl,
      tentCov_of_left_half (by linarith) le_rfl]
    have hdiff : ((a + b) / 2 - a) / 2 = 1 / (2 : ℝ) ^ (p.1.val + 2) := by
      dsimp only [a, b]; push_cast; rw [pow_add]; field_simp; ring
    rw [add_zero, zero_div, sub_zero, hdiff, Real.mul_self_sqrt (by positivity),
      mul_one_div_cancel (by positivity)]
  · rcases le_total p.1.val q.1.val with hle | hle
    · exact hzero_of_le p q heq hle
    · rw [covariance_comm]; exact hzero_of_le q p (Ne.symm heq) hle

/-- **Exact i.i.d. standard Gaussian law of the Haar array** `haarZ L` under `stdWienerMeasure`. -/
theorem hasLaw_haarZ (L : ℕ) :
    HasLaw (haarZ L) (dyadicTreeMeasure L) (stdWienerMeasure : Measure C(unitInterval, ℝ)) := by
  let W : Measure C(unitInterval, ℝ) := (stdWienerMeasure : Measure C(unitInterval, ℝ))
  have hW : IsWienerMeasure 1 W := isWienerMeasure_wienerMeasure 1
  let J : Finset unitInterval :=
    Finset.univ.image fun r : Fin (2 ^ L + 1) ↦ dyadicUnitPt L r.val (Nat.lt_succ_iff.mp r.isLt)
  have hmemJ : ∀ (j k : ℕ) (hjL : j ≤ L) (hk : k ≤ 2 ^ j), dyadicUnitPt j k hk ∈ J := by
    intro j k hjL hk
    rw [dyadicUnitPt_refine j L k hjL hk]
    have hlt : k * 2 ^ (L - j) < 2 ^ L + 1 := by
      have hle : k * 2 ^ (L - j) ≤ 2 ^ L := calc
        k * 2 ^ (L - j) ≤ 2 ^ j * 2 ^ (L - j) := Nat.mul_le_mul_right _ hk
        _ = 2 ^ L := by rw [← pow_add, Nat.add_sub_of_le hjL]
      omega
    exact Finset.mem_image.mpr ⟨⟨k * 2 ^ (L - j), hlt⟩, Finset.mem_univ _, rfl⟩
  let A : (J → ℝ) →ₗ[ℝ] (DyadicIdx L → ℝ) :=
    { toFun := fun x p ↦
        Real.sqrt ((2 : ℝ) ^ (p.1.val + 2)) *
          (x ⟨dyadicUnitPt (p.1.val + 1) (2 * p.2.val + 1) (by rw [pow_succ]; omega),
                hmemJ (p.1.val + 1) (2 * p.2.val + 1) p.1.isLt (by rw [pow_succ]; omega)⟩ -
            (x ⟨dyadicUnitPt p.1.val p.2.val p.2.isLt.le,
                  hmemJ p.1.val p.2.val p.1.isLt.le p.2.isLt.le⟩ +
              x ⟨dyadicUnitPt p.1.val (p.2.val + 1) p.2.isLt,
                  hmemJ p.1.val (p.2.val + 1) p.1.isLt.le p.2.isLt⟩) / 2)
      map_add' := fun x y ↦ by ext p; simp only [Pi.add_apply]; ring
      map_smul' := fun c x ↦ by
        ext p; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  have hcomp : haarZ L = A.toContinuousLinearMap ∘ ContinuousMap.evalFinset J := by
    ext γ p
    simp only [Function.comp_apply, LinearMap.coe_toContinuousLinearMap', haarZ_apply, A,
      LinearMap.coe_mk, AddHom.coe_mk, ContinuousMap.evalFinset_apply]
  have hgauss : HasGaussianLaw (haarZ L) W := by
    rw [hcomp]
    exact (hW.hasGaussianLaw_evalFinset J).map_of_measurable A.toContinuousLinearMap
      A.toContinuousLinearMap.continuous.measurable
  have hindep : iIndepFun (fun p γ ↦ haarZ L γ p) W :=
    hgauss.iIndepFun_of_covariance_eq_zero fun p q hpq ↦ by
      rw [covariance_haarZ_eq L p q, ite_eq_right_iff.mpr fun h ↦ absurd h hpq]
  have hcoord : ∀ p : DyadicIdx L, W.map (fun γ ↦ haarZ L γ p) = gaussianReal 0 1 := by
    intro p
    have hgp : HasGaussianLaw (fun γ ↦ haarZ L γ p) W := hgauss.eval p
    rw [hgp.map_eq_gaussianReal]
    have hmean : ∫ γ, haarZ L γ p ∂W = 0 := by
      let tm := dyadicUnitPt (p.1.val + 1) (2 * p.2.val + 1) (by rw [pow_succ]; omega)
      let ta := dyadicUnitPt p.1.val p.2.val p.2.isLt.le
      let tb := dyadicUnitPt p.1.val (p.2.val + 1) p.2.isLt
      have hi_m : Integrable (fun γ : C(unitInterval, ℝ) ↦ γ tm) W :=
        (hW.hasGaussianLaw_eval tm).memLp_two.integrable one_le_two
      have hi_a : Integrable (fun γ : C(unitInterval, ℝ) ↦ γ ta) W :=
        (hW.hasGaussianLaw_eval ta).memLp_two.integrable one_le_two
      have hi_b : Integrable (fun γ : C(unitInterval, ℝ) ↦ γ tb) W :=
        (hW.hasGaussianLaw_eval tb).memLp_two.integrable one_le_two
      have hi_ab : Integrable (fun γ : C(unitInterval, ℝ) ↦ γ ta + γ tb) W := hi_a.add hi_b
      change ∫ γ, Real.sqrt ((2 : ℝ) ^ (p.1.val + 2)) * (γ tm - (γ ta + γ tb) / 2) ∂W = 0
      rw [integral_const_mul, integral_sub hi_m (hi_ab.div_const 2),
        integral_div, integral_add hi_a hi_b,
        hW.integral_eval tm, hW.integral_eval ta, hW.integral_eval tb]
      norm_num
    have hvar : Var[fun γ ↦ haarZ L γ p; W] = 1 := by
      have hmeas_p : AEMeasurable (fun γ : C(unitInterval, ℝ) ↦ haarZ L γ p) W :=
        ((measurable_pi_apply p).comp (measurable_haarZ L)).aemeasurable
      rw [← covariance_self hmeas_p, covariance_haarZ_eq L p p]
      simp
    rw [hmean, hvar, Real.toNNReal_one]
  refine ⟨(measurable_haarZ L).aemeasurable, ?_⟩
  change W.map (fun γ p ↦ haarZ L γ p) = dyadicTreeMeasure L
  have hm_eval : ∀ p : DyadicIdx L, AEMeasurable (fun γ : C(unitInterval, ℝ) ↦ haarZ L γ p) W :=
    fun p ↦ ((measurable_pi_apply p).comp (measurable_haarZ L)).aemeasurable
  rw [dyadicTreeMeasure_def, hindep.map_fun_eq_pi_map hm_eval]
  congr 1; funext p; exact hcoord p

end HaarGaussian

end ProbabilityTheory
