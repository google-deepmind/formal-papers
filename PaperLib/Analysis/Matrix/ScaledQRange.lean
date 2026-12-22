module

public import PaperLib.Analysis.Matrix.QNumericalRange

import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Nesting, Strict Interior Inclusion, and $2 \times 2$ Evaluations of the Scaled $q$-Numerical Range

Building on `PaperLib.Analysis.Matrix.QNumericalRange`, this module establishes the
Li--Mehta--Rodman non-strict and strict interior nesting theorems for $\Omega_r(A)$, the
non-scalar interior-closure identity $\overline{\mathrm{int}(\Omega_q(A))} = \Omega_q(A)$,
the spectral interior characterization $\sigma(A) \subseteq \mathrm{int}(\Omega_r(A)) \iff
A \notin \mathbb{C} I$, and the exact evaluations of $W_r(E_{0,1})$, $w_q(E_{0,1})$,
$\Omega_q(2 E_{0,1})$, and $\sup_{z \in \Omega_q(2 E_{0,1})} |z|$ for the rank-one $2 \times 2$
nilpotent shift.

## Main declarations

- `Matrix.scaledQNumericalRange_subset_of_le`,
  `Matrix.not_scaledQNumericalRange_one_subset_of_card_eq_one`,
  `Matrix.numericalRange_subset_interior_scaledQNumericalRange`,
  `Matrix.scaledQNumericalRange_subset_interior_of_lt`,
  `Matrix.closure_interior_scaledQNumericalRange_eq`,
  `Matrix.spectrum_subset_interior_scaledQNumericalRange_iff`.
- `Matrix.qNumericalRange_single_zero_one_fin_two`,
  `Matrix.qNumericalRadius_single_zero_one_fin_two`,
  `Matrix.l2_opNorm_single_zero_one_two_fin_two`,
  `Matrix.scaledQNumericalRange_single_zero_one_two_fin_two`,
  `Matrix.sSup_norm_scaledQNumericalRange_single_zero_one_two_fin_two`
  (matching `Complex.uniformNormOn id` by definition).

## References

* Mohamed Amine Aouichaoui, Ryan O'Loughlin, *Sharp spectral constants for scaled $q$-numerical
  ranges*, arXiv:2608.09866 (2026) (source licensed under CC0 1.0).
-/

public section

noncomputable section

open Set
open scoped Matrix.Norms.L2Operator InnerProductSpace

namespace Matrix

/-! ### Private Orthonormal-Combination and Convex-Disk Helpers -/

section PrivateHelpers

private lemma norm_eq_one_of_sq {E : Type*} [SeminormedAddCommGroup E] {x : E}
    (h : ‖x‖ ^ 2 = 1) : ‖x‖ = 1 := by nlinarith [norm_nonneg x]

private lemma norm_eq_one_of_inner_self_eq_one {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {x : E} (h : ⟪x, x⟫_ℂ = 1) : ‖x‖ = 1 := by
  have hre : (⟪x, x⟫_ℂ).re = 1 := by rw [h]; simp
  rw [inner_self_eq_norm_sq_to_K] at hre
  simp only [Complex.coe_algebraMap, ← Complex.ofReal_pow, Complex.ofReal_re] at hre
  exact norm_eq_one_of_sq hre

private lemma inner_self_of_norm_eq_one {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {x : E} (hx : ‖x‖ = 1) : ⟪x, x⟫_ℂ = 1 := by
  rw [inner_self_eq_norm_sq_to_K, hx]; norm_num

private lemma norm_inv_smul_unit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {v : E} (hv : v ≠ 0) : ‖(‖v‖ : ℂ)⁻¹ • v‖ = 1 := by
  have hpos := norm_pos_iff.mpr hv
  rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hpos.le, inv_mul_cancel₀ hpos.ne']

private lemma inner_inv_smul_self {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {w : E} (hw : w ≠ 0) : ⟪(‖w‖ : ℂ)⁻¹ • w, w⟫_ℂ = (‖w‖ : ℂ) := by
  have hw_pos := norm_pos_iff.mpr hw
  rw [inner_smul_left, Complex.conj_inv, Complex.conj_ofReal, inner_self_eq_norm_sq_to_K]
  simp [sq, hw_pos.ne']

private lemma norm_smul_add_smul_eq_one {n : Type*} [Fintype n]
    {x u : EuclideanSpace ℂ n} (hx : ‖x‖ = 1) (hu : ‖u‖ = 1) (hxu : ⟪x, u⟫_ℂ = 0)
    {α β : ℂ} (hnorm : ‖α‖ ^ 2 + ‖β‖ ^ 2 = 1) : ‖α • x + β • u‖ = 1 := by
  have hxx := inner_self_of_norm_eq_one hx; have huu := inner_self_of_norm_eq_one hu
  have hux : ⟪u, x⟫_ℂ = 0 := by rw [← inner_conj_symm, hxu, map_zero]
  refine norm_eq_one_of_inner_self_eq_one ?_
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    hxx, huu, hxu, hux, mul_one, mul_zero, add_zero, zero_add]
  rw [Complex.mul_conj, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq,
    ← Complex.ofReal_add, hnorm, Complex.ofReal_one]

private lemma norm_sub_ofReal_smul {n : Type*} [Fintype n] {x y : EuclideanSpace ℂ n}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) {t : ℝ} (ht : ‖t‖ ≤ 1) (hyx : ⟪y, x⟫_ℂ = (t : ℂ)) :
    ‖y - (t : ℂ) • x‖ = Real.sqrt (1 - t ^ 2) := by
  have hnn : 0 ≤ 1 - t ^ 2 := sub_nonneg.mpr (by nlinarith [abs_le.mp (Real.norm_eq_abs t ▸ ht)])
  have hsq : ‖y - (t : ℂ) • x‖ ^ 2 = Real.sqrt (1 - t ^ 2) ^ 2 := by
    rw [@norm_sub_sq ℂ _ _ _ _ y ((t : ℂ) • x), hy, norm_smul, Complex.norm_real, hx, mul_one,
      inner_smul_right, hyx, ← Complex.ofReal_mul, RCLike.re_to_complex, Complex.ofReal_re,
      Real.sq_sqrt hnn, Real.norm_eq_abs, sq_abs]
    ring
  nlinarith [norm_nonneg (y - (t : ℂ) • x), Real.sqrt_nonneg (1 - t ^ 2)]

private lemma exists_unit_orth {n : Type*} [Fintype n] (hn : 2 ≤ Fintype.card n)
    (x : EuclideanSpace ℂ n) : ∃ u : EuclideanSpace ℂ n, ‖u‖ = 1 ∧ ⟪x, u⟫_ℂ = 0 := by
  let S := Submodule.span ℂ ({x} : Set (EuclideanSpace ℂ n))
  have hS_le : Module.finrank ℂ S ≤ 1 := (finrank_span_le_card ({x} : Set _)).trans (by simp)
  have hsum := S.finrank_add_finrank_orthogonal; rw [finrank_euclideanSpace] at hsum
  obtain ⟨v, hv_ne⟩ := Module.finrank_pos_iff_exists_ne_zero.mp
    (by omega : 0 < Module.finrank ℂ Sᗮ)
  refine ⟨(‖(v : EuclideanSpace ℂ n)‖ : ℂ)⁻¹ • (v : EuclideanSpace ℂ n),
    norm_inv_smul_unit fun h ↦ hv_ne (Subtype.ext h), ?_⟩
  rw [inner_smul_right,
    Submodule.inner_right_of_mem_orthogonal (Submodule.subset_span (Set.mem_singleton x))
      v.property,
    mul_zero]

private lemma inner_toEuclideanLin_eq_dotProduct {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m n ℂ) (x : EuclideanSpace ℂ m) (y : EuclideanSpace ℂ n) :
    ⟪x, A.toEuclideanLin y⟫_ℂ = star x.ofLp ⬝ᵥ A *ᵥ y.ofLp := by
  simp only [PiLp.inner_apply, toLpLin_apply, RCLike.inner_apply, ← RCLike.star_def, dotProduct,
    Pi.star_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

private lemma closedBall_subset_of_convex_circle {S : Set ℂ} (hconv : Convex ℝ S)
    (c R : ℂ) (hcirc : ∀ ζ : ℂ, ‖ζ‖ = 1 → c + R * ζ ∈ S) :
    Metric.closedBall c ‖R‖ ⊆ S := by
  intro w hw; rw [Metric.mem_closedBall, dist_eq_norm] at hw
  by_cases hR0 : R = 0
  · rw [hR0, norm_zero, norm_le_zero_iff, sub_eq_zero] at hw
    simpa [hw, hR0] using hcirc 1 (by simp)
  · have hR_pos := norm_pos_iff.mpr hR0
    let t := ‖w - c‖ / ‖R‖
    have ht0 : 0 ≤ t := div_nonneg (norm_nonneg _) hR_pos.le
    have ht1 : t ≤ 1 := (div_le_one hR_pos).mpr hw
    let η : ℂ := if w = c then 1 else (w - c) / (‖w - c‖ : ℂ)
    have hη_norm : ‖η‖ = 1 := by
      by_cases hwc : w = c
      · simp [η, hwc]
      · have hpos := norm_pos_iff.mpr (sub_ne_zero.mpr hwc)
        simp [η, hwc, Complex.norm_real, hpos.ne']
    let ζ := η * ((‖R‖ : ℂ) / R)
    have hζ_norm : ‖ζ‖ = 1 := by
      rw [norm_mul, hη_norm, one_mul, norm_div, Complex.norm_real,
        Real.norm_of_nonneg hR_pos.le, div_self hR_pos.ne']
    have hwc_eq : w - c = (t : ℂ) * (R * ζ) := by
      rw [show R * ζ = (‖R‖ : ℂ) * η by
        dsimp only [ζ]; rw [mul_comm R, mul_assoc, div_mul_cancel₀ _ hR0, mul_comm]]
      by_cases hwc : w = c
      · simp [t, hwc]
      · have hpos := norm_pos_iff.mpr (sub_ne_zero.mpr hwc)
        simp only [t, η, hwc, ↓reduceIte, Complex.ofReal_div]
        field_simp [Complex.ofReal_ne_zero.mpr hR_pos.ne', Complex.ofReal_ne_zero.mpr hpos.ne']
    have hw_eq : w = ((1 + t) / 2 : ℝ) • (c + R * ζ) + ((1 - t) / 2 : ℝ) • (c + R * (-ζ)) := by
      calc w = c + (t : ℂ) * (R * ζ) := by rw [← hwc_eq]; ring
        _ = ((1 + t) / 2 : ℝ) • (c + R * ζ) + ((1 - t) / 2 : ℝ) • (c + R * (-ζ)) := by
            simp only [Complex.real_smul]; push_cast; ring
    rw [hw_eq]
    exact hconv (hcirc ζ hζ_norm) (hcirc (-ζ) (by rw [norm_neg, hζ_norm]))
      (by linarith) (by linarith) (by ring)

private lemma sSup_norm_closedBall_zero {R : ℝ} (hR : 0 ≤ R) :
    sSup (norm '' Metric.closedBall (0 : ℂ) R) = R := by
  refine le_antisymm (csSup_le (Nonempty.image _ ⟨0, Metric.mem_closedBall_self hR⟩) fun _ hz ↦ ?_)
    ?_
  · obtain ⟨w, hw, rfl⟩ := hz; rwa [Metric.mem_closedBall, dist_zero_right] at hw
  · exact le_csSup ((isCompact_closedBall (0 : ℂ) R).image continuous_norm).isBounded.bddAbove
      ⟨(R : ℂ), by rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_real,
        Real.norm_of_nonneg hR], by rw [Complex.norm_real, Real.norm_of_nonneg hR]⟩

end PrivateHelpers

/-! ### Nesting, Non-Scalar Strict Interior Inclusion, and Spectral Characterization -/

section NestingAndInterior

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma closedBall_subset_qNumericalRange_of_unit_orth (A : Matrix n n ℂ)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) {x u : EuclideanSpace ℂ n}
    (hx : ‖x‖ = 1) (hu : ‖u‖ = 1) (hxu : ⟪x, u⟫_ℂ = 0) :
    Metric.closedBall ((r : ℂ) * ⟪x, A.toEuclideanLin x⟫_ℂ)
        (Real.sqrt (1 - r ^ 2) * ‖⟪u, A.toEuclideanLin x⟫_ℂ‖) ⊆
      A.qNumericalRange (r : ℂ) := by
  let s := Real.sqrt (1 - r ^ 2); have hxx := inner_self_of_norm_eq_one hx
  have hux : ⟪u, x⟫_ℂ = 0 := by rw [← inner_conj_symm, hxu, map_zero]
  let c := (r : ℂ) * ⟪x, A.toEuclideanLin x⟫_ℂ; let d := (s : ℂ) * ⟪u, A.toEuclideanLin x⟫_ℂ
  rw [show Real.sqrt (1 - r ^ 2) * ‖⟪u, A.toEuclideanLin x⟫_ℂ‖ = ‖d‖ by
    rw [show d = (s : ℂ) * ⟪u, A.toEuclideanLin x⟫_ℂ from rfl, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _)]]
  refine closedBall_subset_of_convex_circle (convex_qNumericalRange (r : ℂ) A) c d fun ζ hζ ↦ ?_
  let y := (r : ℂ) • x + ((s : ℂ) * star ζ) • u
  have hy : ‖y‖ = 1 := norm_smul_add_smul_eq_one hx hu hxu <| by
    rw [Complex.norm_real, norm_mul, Complex.norm_real, norm_star, hζ, mul_one,
      Real.norm_of_nonneg hr0, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt (by nlinarith)]; ring
  have hyx : ⟪y, x⟫_ℂ = (r : ℂ) := by
    rw [inner_add_left, inner_smul_left, inner_smul_left, Complex.conj_ofReal, hxx, hux,
      mul_one, mul_zero, add_zero]
  have hyAx : ⟪y, A.toEuclideanLin x⟫_ℂ = c + d * ζ := by
    rw [inner_add_left, inner_smul_left, inner_smul_left, Complex.conj_ofReal, map_mul,
      Complex.conj_ofReal, ← Complex.star_def, star_star]; dsimp only [c, d]; ring
  exact mem_qNumericalRange_iff.mpr ⟨x, y, hx, hy, hyx, hyAx⟩

private lemma exists_unit_orth_decomp_of_qNumericalRange {A : Matrix n n ℂ} {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t < 1) {w : ℂ} (hw : w ∈ A.qNumericalRange (t : ℂ)) :
    ∃ x u : EuclideanSpace ℂ n, ‖x‖ = 1 ∧ ‖u‖ = 1 ∧ ⟪x, u⟫_ℂ = 0 ∧
      w = (t : ℂ) * ⟪x, A.toEuclideanLin x⟫_ℂ +
        (Real.sqrt (1 - t ^ 2) : ℂ) * ⟪u, A.toEuclideanLin x⟫_ℂ := by
  obtain ⟨x, y, hx, hy, hyx, rfl⟩ := mem_qNumericalRange_iff.mp hw
  let s_t := Real.sqrt (1 - t ^ 2); have hs_t_pos : 0 < s_t := Real.sqrt_pos.mpr (by nlinarith)
  let u := (s_t : ℂ)⁻¹ • (y - (t : ℂ) • x)
  have hu : ‖u‖ = 1 := by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hs_t_pos.le,
      norm_sub_ofReal_smul hx hy (by simpa [Real.norm_of_nonneg ht0] using ht1.le) hyx,
      inv_mul_cancel₀ hs_t_pos.ne']
  have hxu : ⟪x, u⟫_ℂ = 0 := by
    have hyx' : ⟪x, y⟫_ℂ = (t : ℂ) := by rw [← inner_conj_symm, hyx, Complex.conj_ofReal]
    rw [inner_smul_right, inner_sub_right, inner_smul_right, hyx', inner_self_of_norm_eq_one hx,
      mul_one, sub_self, mul_zero]
  have hy_eq : y = (t : ℂ) • x + (s_t : ℂ) • u := by
    dsimp only [u]; rw [smul_inv_smul₀ (Complex.ofReal_ne_zero.mpr hs_t_pos.ne'), add_sub_cancel]
  refine ⟨x, u, hx, hu, hxu, ?_⟩
  conv_lhs => rw [hy_eq]
  rw [inner_add_left, inner_smul_left, inner_smul_left, Complex.conj_ofReal, Complex.conj_ofReal]

private lemma rescale_mem_qNumericalRange {r t s_t : ℝ} {z c₁ c₂ : ℂ} (ht_ne : (t : ℂ) ≠ 0)
    (hw : (t : ℂ) * z = (t : ℂ) * c₁ + (s_t : ℂ) * c₂) :
    (r : ℂ) * z = (r : ℂ) * c₁ + ((r / t * s_t : ℝ) : ℂ) * c₂ := by
  have h1 : (t : ℂ) * ((r : ℂ) * z) = (r : ℂ) * ((t : ℂ) * z) := by ring
  rw [hw] at h1; apply mul_left_cancel₀ ht_ne
  calc (t : ℂ) * ((r : ℂ) * z) = (r : ℂ) * ((t : ℂ) * c₁ + (s_t : ℂ) * c₂) := h1
    _ = (t : ℂ) * ((r : ℂ) * c₁ + ((r / t * s_t : ℝ) : ℂ) * c₂) := by
        push_cast; field_simp [ht_ne]

private lemma mem_interior_scaled_of_mul_mem_interior {A : Matrix n n ℂ} {r : ℝ} (hr : 0 < r)
    {z : ℂ} (hz : (r : ℂ) * z ∈ interior (A.qNumericalRange (r : ℂ))) :
    z ∈ interior (A.scaledQNumericalRange (r : ℂ)) := by
  have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior ((r : ℂ) * z) hz
  have hball_scaled : Metric.ball z (ε / r) ⊆ A.scaledQNumericalRange (r : ℂ) := by
    intro w hw; rw [Metric.mem_ball, dist_eq_norm] at hw
    rw [mem_scaledQNumericalRange_iff_mul_mem hr_ne]; refine interior_subset (hball ?_)
    rw [Metric.mem_ball, dist_eq_norm,
      show (r : ℂ) * w - (r : ℂ) * z = (r : ℂ) * (w - z) by ring, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hr.le]
    exact (mul_lt_mul_of_pos_left hw hr).trans_eq (mul_div_cancel₀ ε hr.ne')
  exact interior_maximal hball_scaled Metric.isOpen_ball (Metric.mem_ball_self (div_pos hε hr))

/-- **Non-strict nesting of scaled $q$-numerical ranges**: for `2 ≤ Fintype.card n` and
`0 < r ≤ t ≤ 1`, `A.scaledQNumericalRange (t : ℂ) ⊆ A.scaledQNumericalRange (r : ℂ)`. -/
theorem scaledQNumericalRange_subset_of_le (hn : 2 ≤ Fintype.card n) {r t : ℝ}
    (hr : 0 < r) (hrt : r ≤ t) (ht : t ≤ 1) (A : Matrix n n ℂ) :
    A.scaledQNumericalRange (t : ℂ) ⊆ A.scaledQNumericalRange (r : ℂ) := by
  have ht_pos : 0 < t := lt_of_lt_of_le hr hrt
  have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht_pos.ne'
  intro z hz; rw [mem_scaledQNumericalRange_iff_mul_mem hr_ne]
  rw [mem_scaledQNumericalRange_iff_mul_mem ht_ne] at hz
  rcases eq_or_lt_of_le ht with rfl | ht_lt
  · rw [Complex.ofReal_one, one_mul, qNumericalRange_one_eq_numericalRange,
      mem_numericalRange_iff] at hz
    obtain ⟨x, hx, rfl⟩ := hz; obtain ⟨u, hu, hxu⟩ := exists_unit_orth hn x
    exact (closedBall_subset_qNumericalRange_of_unit_orth A hr.le hrt hx hu hxu)
      (Metric.mem_closedBall_self (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)))
  · obtain ⟨x, u, hx, hu, hxu, hw⟩ := exists_unit_orth_decomp_of_qNumericalRange ht_pos.le ht_lt hz
    have hrz := rescale_mem_qNumericalRange (r := r) ht_ne hw
    have hrad_le : (r / t) * Real.sqrt (1 - t ^ 2) ≤ Real.sqrt (1 - r ^ 2) := by
      refine le_of_pow_le_pow_left₀ two_ne_zero (Real.sqrt_nonneg _) ?_
      rw [mul_pow, Real.sq_sqrt (by nlinarith), Real.sq_sqrt (by nlinarith)]
      have hdiv : r ^ 2 / t ^ 2 ≤ 1 := (div_le_one (sq_pos_of_pos ht_pos)).mpr (by nlinarith)
      calc (r / t) ^ 2 * (1 - t ^ 2) = r ^ 2 / t ^ 2 - r ^ 2 := by field_simp [ht_pos.ne']
        _ ≤ 1 - r ^ 2 := by linarith
    refine (closedBall_subset_qNumericalRange_of_unit_orth A hr.le (hrt.trans ht) hx hu hxu) ?_
    rw [Metric.mem_closedBall, dist_eq_norm, hrz, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (mul_nonneg (div_nonneg hr.le ht_pos.le) (Real.sqrt_nonneg _))]
    exact mul_le_mul_of_nonneg_right hrad_le (norm_nonneg _)

/-- Dimension sharpness for nesting on cardinality `1`. -/
theorem not_scaledQNumericalRange_one_subset_of_card_eq_one (hn : Fintype.card n = 1)
    {q : ℂ} (hq : ‖q‖ < 1) (A : Matrix n n ℂ) :
    ¬ A.scaledQNumericalRange 1 ⊆ A.scaledQNumericalRange q := by
  have hne : (A.scaledQNumericalRange 1).Nonempty := by
    rw [scaledQNumericalRange_one_eq_numericalRange, numericalRange_nonempty_iff]
    exact Fintype.card_pos_iff.mp (by omega)
  have hemp : A.scaledQNumericalRange q = ∅ := by
    rw [scaledQNumericalRange_def, qNumericalRange_eq_empty_of_card_eq_one hn hq, image_empty]
  rw [hemp, subset_empty_iff]; exact hne.ne_empty

private lemma mem_interior_qNumericalRange_zero_of_nonscalar (hn : 2 ≤ Fintype.card n)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) {B : Matrix n n ℂ}
    (hns : ¬ ∃ c : ℂ, B = c • (1 : Matrix n n ℂ)) {x : EuclideanSpace ℂ n} (hx : ‖x‖ = 1)
    (hxBx : ⟪x, B.toEuclideanLin x⟫_ℂ = 0) :
    (0 : ℂ) ∈ interior (B.qNumericalRange (r : ℂ)) := by
  let s := Real.sqrt (1 - r ^ 2); have hs_pos : 0 < s := Real.sqrt_pos.mpr (by nlinarith)
  have hxx := inner_self_of_norm_eq_one hx
  by_cases hcase1 :
      ∃ u : EuclideanSpace ℂ n, ‖u‖ = 1 ∧ ⟪x, u⟫_ℂ = 0 ∧ ⟪u, B.toEuclideanLin x⟫_ℂ ≠ 0
  · obtain ⟨u, hu, hxu, huBx⟩ := hcase1
    have hsub := closedBall_subset_qNumericalRange_of_unit_orth B hr0.le hr1.le hx hu hxu
    rw [hxBx, mul_zero] at hsub
    exact interior_maximal (Metric.ball_subset_closedBall.trans hsub) Metric.isOpen_ball
      (Metric.mem_ball_self (mul_pos hs_pos (norm_pos_iff.mpr huBx)))
  · push Not at hcase1
    have hBx0 : B.toEuclideanLin x = 0 := by
      by_contra hne
      let u := (‖B.toEuclideanLin x‖ : ℂ)⁻¹ • B.toEuclideanLin x
      have huBx := hcase1 u (norm_inv_smul_unit hne)
        (by dsimp only [u]; rw [inner_smul_right, hxBx, mul_zero])
      rw [show u = (‖B.toEuclideanLin x‖ : ℂ)⁻¹ • B.toEuclideanLin x from rfl,
        inner_inv_smul_self hne] at huBx
      exact Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr hne).ne' huBx
    have hv_ex : ∃ v : EuclideanSpace ℂ n, ‖v‖ = 1 ∧ ⟪x, v⟫_ℂ = 0 ∧ B.toEuclideanLin v ≠ 0 := by
      by_contra hnot; push Not at hnot; apply hns; refine ⟨0, ?_⟩
      rw [zero_smul]; apply toEuclideanLin.injective; rw [map_zero]; ext1 y
      let w := y - ⟪x, y⟫_ℂ • x
      have hxw : ⟪x, w⟫_ℂ = 0 := by
        dsimp only [w]; rw [inner_sub_right, inner_smul_right, hxx, mul_one, sub_self]
      have hBw : B.toEuclideanLin w = 0 := by
        by_cases hw0 : w = 0
        · simp [hw0]
        · have hBv := hnot ((‖w‖ : ℂ)⁻¹ • w) (norm_inv_smul_unit hw0)
            (by rw [inner_smul_right, hxw, mul_zero])
          rw [map_smul, smul_eq_zero] at hBv
          exact hBv.resolve_left
            (inv_ne_zero (Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr hw0).ne'))
      rw [show y = ⟪x, y⟫_ℂ • x + w by dsimp only [w]; abel, map_add, map_smul, hBx0, smul_zero,
        zero_add, hBw, LinearMap.zero_apply]
    obtain ⟨v, hv, hxv, hBv_ne⟩ := hv_ex
    have hvx : ⟪v, x⟫_ℂ = 0 := by rw [← inner_conj_symm, hxv, map_zero]
    have hvv := inner_self_of_norm_eq_one hv
    let b := ⟪x, B.toEuclideanLin v⟫_ℂ; let d := ⟪v, B.toEuclideanLin v⟫_ℂ
    let w_perp := B.toEuclideanLin v - b • x - d • v
    have hxw_p : ⟪x, w_perp⟫_ℂ = 0 := by
      dsimp only [w_perp, b]; rw [inner_sub_right, inner_sub_right, inner_smul_right,
        inner_smul_right, hxx, hxv, mul_one, mul_zero, sub_self, sub_zero]
    have hvw_p : ⟪v, w_perp⟫_ℂ = 0 := by
      dsimp only [w_perp, d]; rw [inner_sub_right, inner_sub_right, inner_smul_right,
        inner_smul_right, hvx, hvv, mul_zero, sub_zero, mul_one, sub_self]
    by_cases hb0 : b = 0
    · by_cases hd0 : d = 0
      · have hw_eq : B.toEuclideanLin v = w_perp := by
          dsimp only [w_perp]; rw [hb0, hd0, zero_smul, zero_smul, sub_zero, sub_zero]
        have hw_ne : w_perp ≠ 0 := hw_eq ▸ hBv_ne
        let w := (‖w_perp‖ : ℂ)⁻¹ • w_perp; let c2 := 1 / Real.sqrt 2
        have hc2_sq : c2 ^ 2 = 1 / 2 := by
          dsimp only [c2]; rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
        let x' := (c2 : ℂ) • x + (c2 : ℂ) • v
        have hx' : ‖x'‖ = 1 := norm_smul_add_smul_eq_one hx hv hxv <| by
          rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), hc2_sq]; ring
        have hwx : ⟪w, x⟫_ℂ = 0 := by
          dsimp only [w]; rw [inner_smul_left, ← inner_conj_symm, hxw_p, map_zero, mul_zero]
        have hwv : ⟪w, v⟫_ℂ = 0 := by
          dsimp only [w]; rw [inner_smul_left, ← inner_conj_symm, hvw_p, map_zero, mul_zero]
        have hx'w : ⟪x', w⟫_ℂ = 0 := by
          rw [← inner_conj_symm, inner_add_right, inner_smul_right, inner_smul_right, hwx, hwv,
            mul_zero, add_zero, map_zero]
        have hBx' : B.toEuclideanLin x' = (c2 : ℂ) • w_perp := by
          dsimp only [x']; rw [map_add, map_smul, map_smul, hBx0, smul_zero, zero_add, hw_eq]
        have hx'Bx' : ⟪x', B.toEuclideanLin x'⟫_ℂ = 0 := by
          rw [hBx', inner_smul_right, inner_add_left, inner_smul_left, inner_smul_left,
            Complex.conj_ofReal, hxw_p, hvw_p, mul_zero, add_zero, mul_zero]
        have hR : 0 < s * ‖⟪w, B.toEuclideanLin x'⟫_ℂ‖ := by
          rw [hBx', inner_smul_right, inner_inv_smul_self hw_ne, norm_mul, Complex.norm_real,
            Complex.norm_real, Real.norm_of_nonneg (by positivity),
            Real.norm_of_nonneg (norm_nonneg _)]
          exact mul_pos hs_pos (mul_pos (by positivity) (norm_pos_iff.mpr hw_ne))
        have hsub := closedBall_subset_qNumericalRange_of_unit_orth B hr0.le hr1.le hx'
          (norm_inv_smul_unit hw_ne) hx'w
        rw [hx'Bx', mul_zero] at hsub
        exact interior_maximal (Metric.ball_subset_closedBall.trans hsub) Metric.isOpen_ball
          (Metric.mem_ball_self hR)
      · let t₀ := s / 2; have ht₀_pos : 0 < t₀ := by positivity
        have hs_le1 : s ≤ 1 := Real.sqrt_le_one.mpr (sub_le_self _ (sq_nonneg r))
        have ht₀_lt : t₀ < 1 := by dsimp only [t₀]; linarith
        have ht₀_sq_lt : t₀ ^ 2 < 1 - r ^ 2 := by
          dsimp only [t₀, s]; nlinarith [Real.sq_sqrt (show 0 ≤ 1 - r ^ 2 by nlinarith), hs_pos]
        let a₀ := Real.sqrt (1 - t₀ ^ 2); have ha₀_pos : 0 < a₀ := Real.sqrt_pos.mpr (by nlinarith)
        have ha₀_sq : a₀ ^ 2 = 1 - t₀ ^ 2 := Real.sq_sqrt (by nlinarith)
        let x_t := (a₀ : ℂ) • x + (t₀ : ℂ) • v; let u_t := (-(t₀ : ℂ)) • x + (a₀ : ℂ) • v
        have hnorm_at : ‖(a₀ : ℂ)‖ ^ 2 + ‖(t₀ : ℂ)‖ ^ 2 = 1 := by
          rw [Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg ha₀_pos.le,
            Real.norm_of_nonneg ht₀_pos.le, ha₀_sq]; ring
        have hxt : ‖x_t‖ = 1 := norm_smul_add_smul_eq_one hx hv hxv hnorm_at
        have hut : ‖u_t‖ = 1 :=
          norm_smul_add_smul_eq_one hx hv hxv (by simpa [norm_neg, add_comm] using hnorm_at)
        have hxt_ut : ⟪x_t, u_t⟫_ℂ = 0 := by
          simp only [x_t, u_t, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
            hxx, hvv, hxv, hvx, mul_one, mul_zero, add_zero, zero_add, Complex.conj_ofReal]; ring
        have hBxt : B.toEuclideanLin x_t = (t₀ : ℂ) • B.toEuclideanLin v := by
          dsimp only [x_t]; rw [map_add, map_smul, map_smul, hBx0, smul_zero, zero_add]
        have hxt_val : ⟪x_t, B.toEuclideanLin x_t⟫_ℂ = ((t₀ ^ 2 : ℝ) : ℂ) * d := by
          rw [hBxt, inner_smul_right, inner_add_left, inner_smul_left, inner_smul_left,
            Complex.conj_ofReal, Complex.conj_ofReal]
          change (t₀ : ℂ) * ((a₀ : ℂ) * b + (t₀ : ℂ) * d) = _
          rw [hb0, mul_zero, zero_add, Complex.ofReal_pow]; ring
        have hut_val : ⟪u_t, B.toEuclideanLin x_t⟫_ℂ = ((t₀ * a₀ : ℝ) : ℂ) * d := by
          rw [hBxt, inner_smul_right, inner_add_left, inner_smul_left, inner_smul_left,
            map_neg, Complex.conj_ofReal, Complex.conj_ofReal]
          change (t₀ : ℂ) * (-(t₀ : ℂ) * b + (a₀ : ℂ) * d) = _
          rw [hb0, mul_zero, zero_add, Complex.ofReal_mul]; ring
        have hrad_gt : ‖(r : ℂ) * ⟪x_t, B.toEuclideanLin x_t⟫_ℂ‖ <
            s * ‖⟪u_t, B.toEuclideanLin x_t⟫_ℂ‖ := by
          rw [hxt_val, hut_val, ← mul_assoc, norm_mul, norm_mul, norm_mul, Complex.norm_real,
            Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hr0.le,
            Real.norm_of_nonneg (sq_nonneg t₀), Real.norm_of_nonneg (mul_pos ht₀_pos ha₀_pos).le]
          have hrt_lt : r * t₀ < s * a₀ := by
            refine lt_of_pow_lt_pow_left₀ 2 (mul_nonneg hs_pos.le ha₀_pos.le) ?_
            rw [mul_pow, mul_pow, Real.sq_sqrt (by nlinarith), ha₀_sq]; nlinarith
          calc r * t₀ ^ 2 * ‖d‖ = (r * t₀) * (t₀ * ‖d‖) := by ring
            _ < (s * a₀) * (t₀ * ‖d‖) :=
                mul_lt_mul_of_pos_right hrt_lt (mul_pos ht₀_pos (norm_pos_iff.mpr hd0))
            _ = s * (t₀ * a₀ * ‖d‖) := by ring
        have hsub := closedBall_subset_qNumericalRange_of_unit_orth B hr0.le hr1.le hxt hut hxt_ut
        exact interior_maximal (Metric.ball_subset_closedBall.trans hsub) Metric.isOpen_ball
          (by simpa [Metric.mem_ball, dist_zero_left] using hrad_gt)
    · have hb_pos := norm_pos_iff.mpr hb0
      let M := ‖b‖ ^ 2 + 4 * (‖d‖ + 1) ^ 2; have hM_pos : 0 < M := by positivity
      let t₀ := ‖b‖ / Real.sqrt M
      have ht₀_pos : 0 < t₀ := div_pos hb_pos (Real.sqrt_pos.mpr hM_pos)
      have ht₀_sq : t₀ ^ 2 = ‖b‖ ^ 2 / M := by dsimp only [t₀]; rw [div_pow, Real.sq_sqrt hM_pos.le]
      have ht₀_lt : t₀ < 1 := by
        have hsq : t₀ ^ 2 < 1 := by
          rw [ht₀_sq, div_lt_one hM_pos]; dsimp only [M]
          linarith [show 0 < 4 * (‖d‖ + 1) ^ 2 by positivity]
        nlinarith [sq_nonneg t₀]
      let a₀ := Real.sqrt (1 - t₀ ^ 2); have ha₀_pos : 0 < a₀ := Real.sqrt_pos.mpr (by nlinarith)
      have ha₀_eq : a₀ = 2 * (‖d‖ + 1) / Real.sqrt M := by
        have h1 : 1 - t₀ ^ 2 = (2 * (‖d‖ + 1) / Real.sqrt M) ^ 2 := by
          rw [ht₀_sq, div_pow, Real.sq_sqrt hM_pos.le]; dsimp only [M]
          field_simp [hM_pos.ne']; ring
        dsimp only [a₀]; rw [h1, Real.sqrt_sq (by positivity)]
      let c₀ := ((r * t₀ ^ 2 : ℝ) : ℂ) * d; let R_c := ((r * a₀ * t₀ : ℝ) : ℂ) * b
      have hR_norm : ‖R_c‖ = r * a₀ * t₀ * ‖b‖ := by
        dsimp only [R_c]; rw [norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (mul_nonneg (mul_nonneg hr0.le ha₀_pos.le) ht₀_pos.le)]
      have hR₀_gt : ‖c₀‖ < ‖R_c‖ := by
        rw [hR_norm, show ‖c₀‖ = r * t₀ ^ 2 * ‖d‖ by
          dsimp only [c₀]
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg hr0.le (sq_nonneg t₀))]]
        have htd : t₀ * ‖d‖ < a₀ * ‖b‖ := by
          rw [ha₀_eq]; dsimp only [t₀]
          have hlt : ‖b‖ * ‖d‖ < 2 * (‖d‖ + 1) * ‖b‖ := by nlinarith [hb_pos, norm_nonneg d]
          calc ‖b‖ / Real.sqrt M * ‖d‖ = ‖b‖ * ‖d‖ / Real.sqrt M := by ring
            _ < 2 * (‖d‖ + 1) * ‖b‖ / Real.sqrt M :=
                div_lt_div_of_pos_right hlt (Real.sqrt_pos.mpr hM_pos)
            _ = 2 * (‖d‖ + 1) / Real.sqrt M * ‖b‖ := by ring
        calc r * t₀ ^ 2 * ‖d‖ = (r * t₀) * (t₀ * ‖d‖) := by ring
          _ < (r * t₀) * (a₀ * ‖b‖) := mul_lt_mul_of_pos_left htd (mul_pos hr0 ht₀_pos)
          _ = r * a₀ * t₀ * ‖b‖ := by ring
      have hcircle (η : ℂ) (hη : ‖η‖ = 1) : c₀ + R_c * η ∈ B.qNumericalRange (r : ℂ) := by
        let x_η := (a₀ : ℂ) • x + ((t₀ : ℂ) * η) • v
        have hη_sq : star η * η = 1 := by
          rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hη]; norm_num
        have hxη : ‖x_η‖ = 1 := norm_smul_add_smul_eq_one hx hv hxv <| by
          rw [Complex.norm_real, norm_mul, Complex.norm_real, hη, mul_one,
            Real.norm_of_nonneg ha₀_pos.le, Real.norm_of_nonneg ht₀_pos.le,
            Real.sq_sqrt (by nlinarith)]; ring
        have hBxη : B.toEuclideanLin x_η = ((t₀ : ℂ) * η) • B.toEuclideanLin v := by
          dsimp only [x_η]; rw [map_add, map_smul, map_smul, hBx0, smul_zero, zero_add]
        have hval : (r : ℂ) * ⟪x_η, B.toEuclideanLin x_η⟫_ℂ = c₀ + R_c * η := by
          rw [hBxη, inner_smul_right, inner_add_left, inner_smul_left, inner_smul_left,
            map_mul, Complex.conj_ofReal, Complex.conj_ofReal, ← Complex.star_def]
          change (r : ℂ) * (((t₀ : ℂ) * η) * ((a₀ : ℂ) * b + (t₀ : ℂ) * star η * d)) = _
          dsimp only [c₀, R_c]
          calc (r : ℂ) * (((t₀ : ℂ) * η) * ((a₀ : ℂ) * b + (t₀ : ℂ) * star η * d))
              = (r : ℂ) * (t₀ : ℂ) ^ 2 * (star η * η) * d +
                  ((r : ℂ) * (a₀ : ℂ) * (t₀ : ℂ)) * b * η := by ring
            _ = ((r * t₀ ^ 2 : ℝ) : ℂ) * d + ((r * a₀ * t₀ : ℝ) : ℂ) * b * η := by
                rw [hη_sq, mul_one]; push_cast; ring
        obtain ⟨u_η, hu_η, hxu_η⟩ := exists_unit_orth hn x_η
        rw [← hval]
        exact (closedBall_subset_qNumericalRange_of_unit_orth B hr0.le hr1.le hxη hu_η hxu_η)
          (Metric.mem_closedBall_self (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)))
      exact interior_maximal (Metric.ball_subset_closedBall.trans
        (closedBall_subset_of_convex_circle (convex_qNumericalRange (r : ℂ) B) c₀ R_c hcircle))
        Metric.isOpen_ball (by simpa [Metric.mem_ball, dist_zero_left] using hR₀_gt)

/-- **Classical numerical range lies in the interior of every scaled $q$-numerical range**
for non-scalar matrices (`0 < r < 1`, `2 ≤ Fintype.card n`). -/
theorem numericalRange_subset_interior_scaledQNumericalRange (hn : 2 ≤ Fintype.card n)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) {A : Matrix n n ℂ}
    (hns : ¬ ∃ c : ℂ, A = c • (1 : Matrix n n ℂ)) :
    A.numericalRange ⊆ interior (A.scaledQNumericalRange (r : ℂ)) := by
  intro mu hmu; obtain ⟨x, hx, rfl⟩ := mem_numericalRange_iff.mp hmu
  let lam := ⟪x, A.toEuclideanLin x⟫_ℂ; let B := A - lam • (1 : Matrix n n ℂ)
  have hB_ns : ¬ ∃ c : ℂ, B = c • (1 : Matrix n n ℂ) := by
    rintro ⟨c, hc⟩; apply hns; refine ⟨c + lam, ?_⟩; rw [add_smul, ← hc]; simp [B]
  have hxBx : ⟪x, B.toEuclideanLin x⟫_ℂ = 0 := by
    rw [map_sub, map_smul, toEuclideanLin, toLpLin_one, LinearMap.sub_apply,
      LinearMap.smul_apply, LinearMap.id_apply, inner_sub_right, inner_smul_right,
      inner_self_of_norm_eq_one hx, mul_one, sub_self]
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior 0
    (mem_interior_qNumericalRange_zero_of_nonscalar hn hr0 hr1 hB_ns hx hxBx)
  have hB_eq : B.qNumericalRange (r : ℂ) =
      (fun w ↦ w - (r : ℂ) * lam) '' A.qNumericalRange (r : ℂ) := by
    simpa [B, sub_eq_add_neg, neg_smul, mul_neg] using
      qNumericalRange_smul_add_smul_one 1 (-lam) (r : ℂ) A
  refine mem_interior_scaled_of_mul_mem_interior hr0 ?_
  refine interior_maximal ?_ Metric.isOpen_ball (Metric.mem_ball_self hε)
  intro w hw; rw [Metric.mem_ball, dist_eq_norm] at hw
  have hmem_B : w - (r : ℂ) * lam ∈ B.qNumericalRange (r : ℂ) :=
    interior_subset (hball (by rw [Metric.mem_ball, dist_zero_right]; exact hw))
  rw [hB_eq] at hmem_B; obtain ⟨v, hv, heq⟩ := hmem_B
  rwa [show w = v by linear_combination -heq]

/-- **Strict interior nesting for non-scalar matrices (Li–Mehta–Rodman, Theorem 2.5)**. -/
theorem scaledQNumericalRange_subset_interior_of_lt (hn : 2 ≤ Fintype.card n) {r t : ℝ}
    (hr : 0 < r) (hrt : r < t) (ht : t ≤ 1) {A : Matrix n n ℂ}
    (hns : ¬ ∃ c : ℂ, A = c • (1 : Matrix n n ℂ)) :
    A.scaledQNumericalRange (t : ℂ) ⊆ interior (A.scaledQNumericalRange (r : ℂ)) := by
  have ht_pos := lt_trans hr hrt; have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht_pos.ne'
  rcases eq_or_lt_of_le ht with rfl | ht_lt
  · rw [Complex.ofReal_one, scaledQNumericalRange_one_eq_numericalRange]
    exact numericalRange_subset_interior_scaledQNumericalRange hn hr hrt hns
  · intro z hz; rw [mem_scaledQNumericalRange_iff_mul_mem ht_ne] at hz
    obtain ⟨x, u, hx, hu, hxu, hw⟩ := exists_unit_orth_decomp_of_qNumericalRange ht_pos.le ht_lt hz
    let s_t := Real.sqrt (1 - t ^ 2); have hs_t_pos : 0 < s_t := Real.sqrt_pos.mpr (by nlinarith)
    by_cases huAx : ⟪u, A.toEuclideanLin x⟫_ℂ = 0
    · rw [huAx, mul_zero, add_zero] at hw; rw [mul_left_cancel₀ ht_ne hw]
      exact numericalRange_subset_interior_scaledQNumericalRange hn hr (hrt.trans ht_lt) hns
        (mem_numericalRange_iff.mpr ⟨x, hx, rfl⟩)
    · have hrz := rescale_mem_qNumericalRange (r := r) ht_ne hw
      have hrad_lt : (r / t) * s_t < Real.sqrt (1 - r ^ 2) := by
        refine lt_of_pow_lt_pow_left₀ 2 (Real.sqrt_nonneg _) ?_
        rw [mul_pow, Real.sq_sqrt (by nlinarith), Real.sq_sqrt (by nlinarith)]
        have hdiv : r ^ 2 / t ^ 2 < 1 := (div_lt_one (sq_pos_of_pos ht_pos)).mpr (by nlinarith)
        calc (r / t) ^ 2 * (1 - t ^ 2) = r ^ 2 / t ^ 2 - r ^ 2 := by field_simp [ht_pos.ne']
          _ < 1 - r ^ 2 := by linarith
      have hmem := closedBall_subset_qNumericalRange_of_unit_orth A hr.le (hrt.trans ht_lt).le
        hx hu hxu
      have hdist_lt : dist ((r : ℂ) * z) ((r : ℂ) * ⟪x, A.toEuclideanLin x⟫_ℂ) <
          Real.sqrt (1 - r ^ 2) * ‖⟪u, A.toEuclideanLin x⟫_ℂ‖ := by
        rw [dist_eq_norm, hrz, add_sub_cancel_left, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (mul_nonneg (div_nonneg hr.le ht_pos.le) hs_t_pos.le)]
        exact mul_lt_mul_of_pos_right hrad_lt (norm_pos_iff.mpr huAx)
      exact mem_interior_scaled_of_mul_mem_interior hr
        (interior_maximal (Metric.ball_subset_closedBall.trans hmem) Metric.isOpen_ball hdist_lt)

/-- **Closure of interior of the scaled $q$-numerical range** for non-scalar `A`. -/
theorem closure_interior_scaledQNumericalRange_eq (hn : 2 ≤ Fintype.card n) {q : ℂ}
    (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) {A : Matrix n n ℂ}
    (hns : ¬ ∃ c : ℂ, A = c • (1 : Matrix n n ℂ)) :
    closure (interior (A.scaledQNumericalRange q)) = A.scaledQNumericalRange q := by
  rw [scaledQNumericalRange_eq_norm (norm_ne_zero_iff.mp hq0.ne')]
  have hint_ne : (interior (A.scaledQNumericalRange (‖q‖ : ℂ))).Nonempty := by
    obtain ⟨z, hz⟩ := numericalRange_nonempty_iff (A := A).mpr
      (Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card n))
    exact ⟨z, numericalRange_subset_interior_scaledQNumericalRange hn hq0 hq1 hns hz⟩
  rw [(convex_scaledQNumericalRange (‖q‖ : ℂ) A).closure_interior_eq_closure_of_nonempty_interior
      hint_ne,
    (isCompact_scaledQNumericalRange (‖q‖ : ℂ) A).isClosed.closure_eq]

/-- **Spectrum in the interior of the scaled $q$-numerical range**. -/
theorem spectrum_subset_interior_scaledQNumericalRange_iff (hn : 2 ≤ Fintype.card n)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (A : Matrix n n ℂ) :
    spectrum ℂ A ⊆ interior (A.scaledQNumericalRange (r : ℂ)) ↔
      ¬ ∃ c : ℂ, A = c • (1 : Matrix n n ℂ) := by
  constructor
  · intro hsub ⟨c, hc⟩
    have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr0.ne'
    have hr_le : ‖(r : ℂ)‖ ≤ 1 := by simpa [Real.norm_of_nonneg hr0.le] using hr1.le
    have hrange : A.scaledQNumericalRange (r : ℂ) = {c} := by
      rw [hc, scaledQNumericalRange_smul_one hn hr_ne hr_le c]
    have hc_spec : c ∈ spectrum ℂ A := by
      rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, hc, sub_self]
      intro hunit; obtain ⟨i₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card n)
      have hdet := (Matrix.isUnit_iff_isUnit_det _).mp hunit
      rw [@Matrix.det_zero n _ _ ℂ _ ⟨i₀⟩] at hdet; exact not_isUnit_zero hdet
    have hc_int := hsub hc_spec; rwa [hrange, interior_singleton] at hc_int
  · intro hns mu hmu; rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one] at hmu
    have hdet : (mu • (1 : Matrix n n ℂ) - A).det = 0 := by
      by_contra hne; exact hmu ((Matrix.isUnit_iff_isUnit_det _).mpr (Ne.isUnit hne))
    obtain ⟨v, hv_ne, hv0⟩ := exists_mulVec_eq_zero_iff.mpr hdet
    have hAv : A *ᵥ v = mu • v := by
      rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero] at hv0; exact hv0.symm
    exact numericalRange_subset_interior_scaledQNumericalRange hn hr0 hr1 hns
      (mem_numericalRange_of_mulVec_eq_smul hAv hv_ne)

end NestingAndInterior

/-! ### Exact $q$-Numerical Range and Radius of Rank-One $2 \times 2$ Shift -/

section RankOneTwoByTwo

/-- Exact $q$-numerical range of `Matrix.single 0 1 1` in $M_2(\mathbb{C})$ for `0 ≤ r ≤ 1`. -/
theorem qNumericalRange_single_zero_one_fin_two {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    (Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℂ)).qNumericalRange (r : ℂ) =
      Metric.closedBall (0 : ℂ) ((1 + Real.sqrt (1 - r ^ 2)) / 2) := by
  let E : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single 0 1 1
  let s := Real.sqrt (1 - r ^ 2); let R := (1 + s) / 2
  have hnn : 0 ≤ 1 - r ^ 2 := by nlinarith
  have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
  have hs_le1 : s ≤ 1 := Real.sqrt_le_one.mpr (by nlinarith)
  have hR_pos : 0 < R := by dsimp only [R]; linarith
  have hR_le1 : R ≤ 1 := by dsimp only [R]; linarith
  have hE_form (x y : EuclideanSpace ℂ (Fin 2)) :
      ⟪y, E.toEuclideanLin x⟫_ℂ = star (y 0) * x 1 := by
    rw [inner_toEuclideanLin_eq_dotProduct]; simp [E, dotProduct, mulVec, Fin.sum_univ_two]
  have hcircle (ζ : ℂ) (hζ : ‖ζ‖ = 1) : (0 : ℂ) + (R : ℂ) * ζ ∈ E.qNumericalRange (r : ℂ) := by
    let p₁ := Real.sqrt R; let p₂ := Real.sqrt (1 - R)
    have hp₁_sq : p₁ ^ 2 = R := Real.sq_sqrt hR_pos.le
    have hp₂_sq : p₂ ^ 2 = 1 - R := Real.sq_sqrt (by linarith)
    have hprod_sq : (2 * p₁ * p₂) ^ 2 = r ^ 2 := by
      have h1 : 4 * R * (1 - R) = r ^ 2 := by dsimp only [R, s]; nlinarith [Real.sq_sqrt hnn]
      calc (2 * p₁ * p₂) ^ 2 = 4 * p₁ ^ 2 * p₂ ^ 2 := by ring
        _ = 4 * R * (1 - R) := by rw [hp₁_sq, hp₂_sq]
        _ = r ^ 2 := h1
    have hprod : 2 * p₁ * p₂ = r := by
      have hpos : 0 ≤ 2 * p₁ * p₂ := by positivity
      nlinarith [hr0, hpos]
    have hnorm_pair (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a ^ 2 + b ^ 2 = 1) :
        ‖(!₂[(a : ℂ), (b : ℂ) * ζ] : EuclideanSpace ℂ (Fin 2))‖ = 1 := norm_eq_one_of_sq <| by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      change ‖(a : ℂ)‖ ^ 2 + ‖(b : ℂ) * ζ‖ ^ 2 = 1
      rw [norm_mul, hζ, mul_one, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg ha, Real.norm_of_nonneg hb, hab]
    let x : EuclideanSpace ℂ (Fin 2) := !₂[(p₂ : ℂ), (p₁ : ℂ) * ζ]
    let y : EuclideanSpace ℂ (Fin 2) := !₂[(p₁ : ℂ), (p₂ : ℂ) * ζ]
    have hyx : ⟪y, x⟫_ℂ = (r : ℂ) := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      simp only [x, y, RCLike.inner_apply, cons_val_zero, cons_val_one, Complex.conj_ofReal,
        map_mul, ← Complex.star_def]
      have hζ_sq : star ζ * ζ = 1 := by
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hζ]; norm_num
      calc (p₂ : ℂ) * (p₁ : ℂ) + (p₁ : ℂ) * ζ * ((p₂ : ℂ) * star ζ)
          = (p₁ : ℂ) * (p₂ : ℂ) + (p₁ : ℂ) * (p₂ : ℂ) * (star ζ * ζ) := by ring
        _ = ((2 * p₁ * p₂ : ℝ) : ℂ) := by rw [hζ_sq, mul_one]; push_cast; ring
        _ = (r : ℂ) := by rw [hprod]
    have hyEx : ⟪y, E.toEuclideanLin x⟫_ℂ = (0 : ℂ) + (R : ℂ) * ζ := by
      rw [hE_form, zero_add]; change star (p₁ : ℂ) * ((p₁ : ℂ) * ζ) = (R : ℂ) * ζ
      rw [Complex.star_def, Complex.conj_ofReal, ← mul_assoc, ← sq, ← Complex.ofReal_pow, hp₁_sq]
    exact mem_qNumericalRange_iff.mpr ⟨x, y,
      hnorm_pair p₂ p₁ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (by linarith),
      hnorm_pair p₁ p₂ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (by linarith), hyx, hyEx⟩
  have hR_norm : ‖(R : ℂ)‖ = R := by rw [Complex.norm_real, Real.norm_of_nonneg hR_pos.le]
  refine Subset.antisymm ?_ ?_
  · rintro z hz; obtain ⟨x, y, hx, hy, hyx, rfl⟩ := mem_qNumericalRange_iff.mp hz
    rw [Metric.mem_closedBall, dist_zero_right, hE_form, norm_mul, norm_star]
    let a := ‖y 0‖; let a' := ‖y 1‖; let b' := ‖x 0‖; let b := ‖x 1‖
    have hx_sq : b' ^ 2 + b ^ 2 = 1 := by
      have h := EuclideanSpace.norm_sq_eq x; rw [hx, one_pow, Fin.sum_univ_two] at h; exact h.symm
    have hy_sq : a ^ 2 + a' ^ 2 = 1 := by
      have h := EuclideanSpace.norm_sq_eq y; rw [hy, one_pow, Fin.sum_univ_two] at h; exact h.symm
    have hr_le : r ≤ a * b' + a' * b := by
      have hinner : ⟪y, x⟫_ℂ = star (y 0) * x 0 + star (y 1) * x 1 := by
        rw [PiLp.inner_apply, Fin.sum_univ_two]; simp only [RCLike.inner_apply, ← RCLike.star_def]
        ring
      rw [show r = ‖⟪y, x⟫_ℂ‖ by rw [hyx, Complex.norm_real, Real.norm_of_nonneg hr0], hinner]
      refine (norm_add_le _ _).trans ?_; simp only [norm_mul, norm_star]; rfl
    have hlag : (a * b - a' * b') ^ 2 = (a ^ 2 + a' ^ 2) * (b' ^ 2 + b ^ 2) -
        (a * b' + a' * b) ^ 2 := by ring
    rw [hx_sq, hy_sq, mul_one] at hlag
    have hdiff_sq : (a * b - a' * b') ^ 2 ≤ s ^ 2 := by
      rw [Real.sq_sqrt hnn]; nlinarith [sq_nonneg (a * b' + a' * b - r)]
    have hdiff_le : a * b - a' * b' ≤ s := by nlinarith [hs_nn]
    have hsum_le : a * b + a' * b' ≤ 1 := by nlinarith [sq_nonneg (a - b), sq_nonneg (a' - b')]
    change a * b ≤ R; dsimp only [R]; linarith
  · rw [show (1 + Real.sqrt (1 - r ^ 2)) / 2 = ‖(R : ℂ)‖ from hR_norm.symm]
    exact closedBall_subset_of_convex_circle (convex_qNumericalRange (r : ℂ) E) 0 (R : ℂ) hcircle

/-- Exact $q$-numerical radius of `Matrix.single 0 1 1` in $M_2(\mathbb{C})$ for `‖q‖ ≤ 1`. -/
theorem qNumericalRadius_single_zero_one_fin_two {q : ℂ} (hq : ‖q‖ ≤ 1) :
    (Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℂ)).qNumericalRadius q =
      (1 + Real.sqrt (1 - ‖q‖ ^ 2)) / 2 := by
  let E : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single 0 1 1
  have hnorm_img : norm '' E.qNumericalRange q = norm '' E.qNumericalRange (‖q‖ : ℂ) := by
    by_cases hq0 : q = 0
    · simp [hq0]
    · rw [qNumericalRange_eq_image_norm hq0, Set.image_image]
      refine Set.image_congr fun w _ ↦ ?_
      have hpos := norm_pos_iff.mpr hq0
      rw [norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg hpos.le, div_self hpos.ne',
        one_mul]
  rw [qNumericalRadius_def, hnorm_img, qNumericalRange_single_zero_one_fin_two (norm_nonneg q) hq]
  exact sSup_norm_closedBall_zero (by linarith [Real.sqrt_nonneg (1 - ‖q‖ ^ 2)])

/-- The `2 × 2` nilpotent shift `Matrix.single 0 1 (2 : ℂ)` has Euclidean operator norm `2`. -/
theorem l2_opNorm_single_zero_one_two_fin_two :
    ‖Matrix.single (0 : Fin 2) (1 : Fin 2) (2 : ℂ)‖ = 2 := by
  have hsmul : Matrix.single (0 : Fin 2) (1 : Fin 2) (2 : ℂ) =
      (2 : ℂ) • Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℂ) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [hsmul, norm_smul, Complex.norm_ofNat, l2_opNorm_single_zero_one_fin_two, mul_one]

/-- Exact scaled $q$-numerical range of `N = Matrix.single 0 1 (2 : ℂ)` for `0 < ‖q‖ ≤ 1`. -/
theorem scaledQNumericalRange_single_zero_one_two_fin_two {q : ℂ} (hq0 : 0 < ‖q‖)
    (hq1 : ‖q‖ ≤ 1) :
    (Matrix.single (0 : Fin 2) (1 : Fin 2) (2 : ℂ)).scaledQNumericalRange q =
      Metric.closedBall (0 : ℂ) ((1 + Real.sqrt (1 - ‖q‖ ^ 2)) / ‖q‖) := by
  have hN_eq : Matrix.single (0 : Fin 2) (1 : Fin 2) (2 : ℂ) =
      (2 : ℂ) • Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℂ) +
        (0 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [scaledQNumericalRange_eq_norm (norm_ne_zero_iff.mp hq0.ne'), hN_eq,
    scaledQNumericalRange_smul_add_smul_one 2 0 (Complex.ofReal_ne_zero.mpr hq0.ne'),
    scaledQNumericalRange_def, qNumericalRange_single_zero_one_fin_two (norm_nonneg q) hq1,
    Set.image_image]
  ext z; simp only [mem_image, Metric.mem_closedBall, dist_zero_right]; constructor
  · rintro ⟨w, hw, rfl⟩
    rw [add_zero, norm_mul, norm_mul, Complex.norm_ofNat, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg hq0.le]
    have hle : 2 * (‖q‖⁻¹ * ‖w‖) ≤ 2 * (‖q‖⁻¹ * ((1 + Real.sqrt (1 - ‖q‖ ^ 2)) / 2)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw (inv_nonneg.mpr hq0.le)) zero_le_two
    linarith [show 2 * (‖q‖⁻¹ * ((1 + Real.sqrt (1 - ‖q‖ ^ 2)) / 2)) =
      (1 + Real.sqrt (1 - ‖q‖ ^ 2)) / ‖q‖ by field_simp [hq0.ne']]
  · intro hz; refine ⟨((‖q‖ : ℂ) / 2) * z, ?_, ?_⟩
    · rw [norm_mul, norm_div, Complex.norm_real, Complex.norm_ofNat, Real.norm_of_nonneg hq0.le]
      calc ‖q‖ / 2 * ‖z‖ ≤ ‖q‖ / 2 * ((1 + Real.sqrt (1 - ‖q‖ ^ 2)) / ‖q‖) :=
            mul_le_mul_of_nonneg_left hz (by positivity)
        _ = (1 + Real.sqrt (1 - ‖q‖ ^ 2)) / 2 := by field_simp [hq0.ne']
    · have hr_ne : (‖q‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq0.ne'
      simp only [add_zero]; field_simp [hr_ne]

/-- Exact supremum radius of `N.scaledQNumericalRange q` for `N = Matrix.single 0 1 (2 : ℂ)` and
`0 < ‖q‖ ≤ 1` (equal to `Complex.uniformNormOn id (N.scaledQNumericalRange q)` by
definition). -/
theorem sSup_norm_scaledQNumericalRange_single_zero_one_two_fin_two {q : ℂ} (hq0 : 0 < ‖q‖)
    (hq1 : ‖q‖ ≤ 1) :
    sSup (norm '' (Matrix.single (0 : Fin 2) (1 : Fin 2) (2 : ℂ)).scaledQNumericalRange q) =
      (1 + Real.sqrt (1 - ‖q‖ ^ 2)) / ‖q‖ := by
  rw [scaledQNumericalRange_single_zero_one_two_fin_two hq0 hq1]
  exact sSup_norm_closedBall_zero (div_nonneg (by linarith [Real.sqrt_nonneg (1 - ‖q‖ ^ 2)]) hq0.le)

end RankOneTwoByTwo

end Matrix
