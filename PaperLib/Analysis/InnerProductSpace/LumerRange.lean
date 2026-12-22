module

public import PaperLib.Analysis.InnerProductSpace.DouglasFactorization
public import PaperLib.Analysis.InnerProductSpace.NumericalRange
public import PaperLib.Geometry.Convex.SupportFunction

import Mathlib.Algebra.Polynomial.AlgebraMap
import TauCeti.Analysis.Normed.Lp.Diagonal.Basic
import TauCeti.Analysis.Normed.Operator.DunfordPettis.Basic
import TauCeti.Topology.Algebra.Module.WeakSpace.Basic
import TauCeti.Topology.Algebra.Module.WeakSpace.DiagonalNet
import TauCeti.Topology.Algebra.Module.WeakSpace.GammaConvergence
import TauCeti.Topology.Algebra.Module.WeakSpace.Semicontinuity

/-!
# Lumer's Numerical-Range Theorems, Support-Function Characterization, and Compactness

This module develops Lumer's geometric and algebraic theory of the numerical range $W(T)$ and
numerical radius $w(T)$ of bounded linear operators on Hilbert spaces over $\mathbb{R}$ or
$\mathbb{C}$:

1. **Support function and Lumer's limit formula**: for a bounded operator $T \in \mathcal{B}(H)$ on
   a nontrivial complex inner product space $H$, we define the real-part supremum
   `ContinuousLinearMap.supRe` ($T.\mathrm{supRe} = \sup \{\mathrm{Re}\,z : z \in W(T)\}$) and
   bundle $\overline{W(T)}$ as
   `ContinuousLinearMap.numericalRangeConvexBody T : ConvexBody ℂ`.
   We prove Lumer's operator-norm formula
   $\lim_{t \to +\infty} (\|t I + T\| - t) = T.\mathrm{supRe}$
   (`ContinuousLinearMap.tendsto_norm_smul_one_add_sub`,
   `ContinuousLinearMap.supRe_eq_norm_add_smul_sub`), identify `supRe` on rotated operators
   `ζ • T` with `ConvexBody.supportFun` via `Complex.reMulDual`, characterize inclusion and
   equality of closed numerical ranges via `supRe`, and derive
   `w(T) = \sup_{\|\zeta\| = 1} (\zeta T).\mathrm{supRe}`.
2. **Finite-dimensional compactness, attainment, and polynomial spectral inclusion**: when
   `[FiniteDimensional 𝕜 E]`, $W(T)$ is compact and closed (`isCompact_numericalRange`,
   `isClosed_numericalRange`), both $w(T)$ and $T.\mathrm{supRe}$ are attained on $W(T)$ when
   `[Nontrivial E]`, $\sigma(T) \subseteq W(T)$, and for every complex Hilbert space and polynomial
   $p \in \mathbb{C}[X]$, $p(\sigma(T)) \subseteq \overline{W(p(T))}$.
3. **Lumer's non-closed numerical range theorem for compact operators**: on an infinite-dimensional
   complete Hilbert space (`¬ FiniteDimensional 𝕜 H`), every compact operator $K$ satisfies
   $0 \in \overline{W(K)}$ (`zero_mem_closure_numericalRange_of_isCompactOperator`); hence if
   $0 \notin W(K)$, then $W(K)$ is not closed (`not_isClosed_numericalRange_of_isCompactOperator`).
4. **Lumer's theorem on unital linear contractions and isometries**: every unital (`Φ 1 = 1`)
   contractive $\mathbb{C}$-linear map `Φ : (H₁ →L[ℂ] H₁) →ₗ[ℂ] (H₂ →L[ℂ] H₂)` decreases `supRe`,
   shrinks $\overline{W(\cdot)}$, and contracts $w(\cdot)$; consequently every unital linear
   isometry (including non-multiplicative maps and non-surjective isometric `AlgHom`s) preserves
   `supRe`, $\overline{W(\cdot)}$, and $w(\cdot)$ (and $W(\cdot)$ in finite dimensions), and any
   isometric `AlgHom` preserves these invariants on `Polynomial.aeval A p`.
5. **Concrete witnesses**: on `lp (fun _ : ℕ ↦ 𝕜) 2`, `invSuccDiagLp` is compact with
   $0 \notin W(\mathrm{invSuccDiagLp})$, hence non-closed numerical range (explicitly
   `Ioc 0 1` with closure `Icc 0 1` over $\mathbb{C}$); on `EuclideanSpace ℂ (Fin 2)` and
   `PiLp 2`, matrix transpose `transposeCLMFinTwo` (non-multiplicative unital linear isometry)
   and diagonal duplication `diagPiTwoAlgHom` (non-surjective unital isometric `AlgHom`) preserve
   numerical ranges, whereas negation `-id` and non-unitary diagonal conjugation demonstrate
   sharpness of `Φ 1 = 1` and `‖Φ A‖ ≤ ‖A‖`.

## Main declarations

- `Complex.reMulDual`, `Complex.eq_reMulDual`: identification of `StrongDual ℝ ℂ` with
  `z ↦ (ζ * z).re`.
- `ContinuousLinearMap.supRe`, `ContinuousLinearMap.tendsto_norm_smul_one_add_sub`,
  `ContinuousLinearMap.supRe_eq_norm_add_smul_sub`: Lumer's real-part supremum and operator-norm
  directional-derivative limit.
- `ContinuousLinearMap.numericalRangeConvexBody`,
  `ContinuousLinearMap.supRe_eq_supportFun_numericalRangeConvexBody`,
  `ContinuousLinearMap.closure_numericalRange_subset_iff_forall_supRe_le`,
  `ContinuousLinearMap.closure_numericalRange_eq_iff_forall_supRe_eq`,
  `ContinuousLinearMap.numericalRadius_eq_sSup_supRe`: convex-body packaging of
  $\overline{W(T)}$ and support-function characterizations.
- `ContinuousLinearMap.isCompact_numericalRange`, `ContinuousLinearMap.isClosed_numericalRange`,
  `ContinuousLinearMap.exists_mem_numericalRange_norm_eq_numericalRadius`,
  `ContinuousLinearMap.exists_mem_numericalRange_re_eq_supRe`,
  `ContinuousLinearMap.spectrum_subset_numericalRange_of_finiteDimensional`,
  `ContinuousLinearMap.image_eval_spectrum_subset_closure_numericalRange_aeval`: finite-dimensional
  compactness/attainment and polynomial spectral inclusions.
- `ContinuousLinearMap.zero_mem_closure_numericalRange_of_isCompactOperator`,
  `ContinuousLinearMap.not_isClosed_numericalRange_of_isCompactOperator`: Lumer's theorem on
  non-closed numerical ranges of compact operators.
- `ContinuousLinearMap.supRe_map_le_of_map_one_of_norm_le`,
  `ContinuousLinearMap.closure_numericalRange_map_subset_of_map_one_of_norm_le`,
  `ContinuousLinearMap.closure_numericalRange_map_eq_of_map_one_of_norm_eq`,
  `ContinuousLinearMap.closure_numericalRange_aeval_eq_of_algHom`: Lumer's numerical-range
  preservation theorems for unital contractive and isometric maps and algebra homomorphisms.
- `ContinuousLinearMap.not_isClosed_numericalRange_invSuccDiagLp`,
  `ContinuousLinearMap.numericalRange_invSuccDiagLp_complex`,
  `ContinuousLinearMap.transposeCLMFinTwo`, `ContinuousLinearMap.diagPiTwoAlgHom`: concrete
  positive and sharpness witnesses.

## References

* Thomas Ransford, Nathan Walsh, *Norms of polynomials of the Volterra operator*,
  arXiv:2206.09947 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Topology
open scoped ComplexConjugate ENNReal InnerProductSpace NNReal Polynomial

/-! ### Complex Dual Representation -/

namespace Complex

/-- The real continuous linear functional `z ↦ (ζ * z).re` on `ℂ`. -/
noncomputable def reMulDual (ζ : ℂ) : StrongDual ℝ ℂ :=
  ζ.re • Complex.reCLM - ζ.im • Complex.imCLM

lemma reMulDual_def (ζ : ℂ) :
    reMulDual ζ = ζ.re • Complex.reCLM - ζ.im • Complex.imCLM := rfl

@[simp, grind =] lemma reMulDual_apply (ζ z : ℂ) : reMulDual ζ z = (ζ * z).re := by
  simp only [reMulDual, sub_apply, smul_apply, Complex.reCLM_apply, Complex.imCLM_apply,
    smul_eq_mul, Complex.mul_re]

@[simp, grind =] lemma reMulDual_zero : reMulDual 0 = 0 := by
  ext z; simp

@[simp, grind =] lemma reMulDual_one : reMulDual 1 = Complex.reCLM := by
  ext z; simp

@[simp] lemma reMulDual_smul_real (c : ℝ) (ζ : ℂ) :
    reMulDual ((c : ℂ) * ζ) = c • reMulDual ζ := by
  ext z; simp [mul_assoc]

/-- Every real continuous linear functional on `ℂ` has the form `reMulDual ζ` for
`ζ = Complex.mk (f 1) (-f Complex.I)`. -/
lemma eq_reMulDual (f : StrongDual ℝ ℂ) :
    f = reMulDual (Complex.mk (f 1) (-f Complex.I)) := by
  ext z
  have hz : z = z.re • (1 : ℂ) + z.im • Complex.I := by
    simp [Complex.real_smul]
  conv_lhs => rw [hz]
  simp only [map_add, map_smul, smul_eq_mul, reMulDual_apply, Complex.mul_re]
  ring

end Complex

namespace ContinuousLinearMap

/-! ### Real-Part Supremum, Lumer's Limit Formula, and the Numerical-Range Convex Body -/

section SupRe

variable {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The real-part supremum `supRe T := sSup (Complex.re '' T.numericalRange)` of an operator
`T : H →L[ℂ] H` (defaulting to `0` when `H` is subsingleton). -/
noncomputable def supRe (T : H →L[ℂ] H) : ℝ :=
  sSup (Complex.re '' T.numericalRange)

lemma supRe_def (T : H →L[ℂ] H) :
    T.supRe = sSup (Complex.re '' T.numericalRange) := rfl

/-- On a subsingleton space, `T.supRe = 0`. -/
lemma supRe_eq_zero_of_subsingleton [Subsingleton H] (T : H →L[ℂ] H) : T.supRe = 0 := by
  simp [supRe_def, T.numericalRange_eq_empty_of_subsingleton]

end SupRe

section SupReNormed

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

lemma bddAbove_re_image_numericalRange (T : H →L[ℂ] H) :
    BddAbove (Complex.re '' T.numericalRange) :=
  ⟨‖T‖, fun _ ⟨z, hz, hre⟩ ↦
    hre ▸ (Complex.re_le_norm z).trans (norm_le_opNorm_of_mem_numericalRange hz)⟩

/-- Every unit vector `x` satisfies `(⟪x, T x⟫_ℂ).re ≤ T.supRe`. -/
lemma re_inner_le_supRe (T : H →L[ℂ] H) {x : H} (hx : ‖x‖ = 1) :
    (⟪x, T x⟫_ℂ).re ≤ T.supRe :=
  le_csSup T.bddAbove_re_image_numericalRange
    ⟨⟪x, T x⟫_ℂ, T.inner_apply_self_mem_numericalRange hx, rfl⟩

/-- Every `z ∈ T.numericalRange` satisfies `z.re ≤ T.supRe`. -/
lemma re_le_supRe_of_mem_numericalRange {T : H →L[ℂ] H} {z : ℂ} (hz : z ∈ T.numericalRange) :
    z.re ≤ T.supRe :=
  le_csSup T.bddAbove_re_image_numericalRange ⟨z, hz, rfl⟩

/-- Every `z ∈ closure T.numericalRange` satisfies `z.re ≤ T.supRe`. -/
lemma re_le_supRe_of_mem_closure_numericalRange {T : H →L[ℂ] H} {z : ℂ}
    (hz : z ∈ closure T.numericalRange) : z.re ≤ T.supRe := by
  have hsub : T.numericalRange ⊆ {w : ℂ | w.re ≤ T.supRe} :=
    fun _ hw ↦ re_le_supRe_of_mem_numericalRange hw
  have hclosed : IsClosed {w : ℂ | w.re ≤ T.supRe} :=
    isClosed_le Complex.continuous_re continuous_const
  exact closure_minimal hsub hclosed hz

/-- On a nontrivial space, `T.supRe ≤ c` iff `(⟪x, T x⟫_ℂ).re ≤ c` for all unit vectors `x`. -/
theorem supRe_le_iff [Nontrivial H] {T : H →L[ℂ] H} {c : ℝ} :
    T.supRe ≤ c ↔ ∀ x : H, ‖x‖ = 1 → (⟪x, T x⟫_ℂ).re ≤ c := by
  refine ⟨fun h x hx ↦ (T.re_inner_le_supRe hx).trans h, fun h ↦ ?_⟩
  refine csSup_le (T.numericalRange_nonempty.image Complex.re) ?_
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨x, hx, rfl⟩ := mem_numericalRange_iff.mp hz
  exact h x hx

/-- For every `T : H →L[ℂ] H`, `T.supRe ≤ T.numericalRadius`. -/
theorem supRe_le_numericalRadius (T : H →L[ℂ] H) : T.supRe ≤ T.numericalRadius := by
  by_cases hH : Subsingleton H
  · rw [supRe_eq_zero_of_subsingleton, numericalRadius_eq_zero_of_subsingleton]
  · have : Nontrivial H := not_subsingleton_iff_nontrivial.mp hH
    refine T.supRe_le_iff.mpr fun x hx ↦ ?_
    have hq := T.norm_inner_apply_self_le_numericalRadius x
    rw [hx, one_pow, mul_one] at hq
    exact (Complex.re_le_norm _).trans hq

/-- On a nontrivial space, `|T.supRe| ≤ ‖T‖`. -/
theorem abs_supRe_le_opNorm [Nontrivial H] (T : H →L[ℂ] H) : |T.supRe| ≤ ‖T‖ := by
  obtain ⟨z, hz⟩ := T.numericalRange_nonempty
  have hlo : -‖T‖ ≤ T.supRe := by
    have hz_le := norm_le_opNorm_of_mem_numericalRange hz
    linarith [Complex.abs_re_le_norm z, neg_abs_le z.re,
      re_le_supRe_of_mem_numericalRange hz]
  exact abs_le.mpr ⟨hlo, T.supRe_le_numericalRadius.trans T.numericalRadius_le_opNorm⟩

/-- Positive homogeneity of `supRe` under nonnegative real scalar multiplication. -/
theorem supRe_smul_of_nonneg (T : H →L[ℂ] H) {c : ℝ} (hc : 0 ≤ c) :
    ((c : ℂ) • T).supRe = c * T.supRe := by
  by_cases hH : Subsingleton H
  · rw [supRe_eq_zero_of_subsingleton, supRe_eq_zero_of_subsingleton, mul_zero]
  · have : Nontrivial H := not_subsingleton_iff_nontrivial.mp hH
    rcases hc.eq_or_lt with rfl | hc_pos
    · simp only [Complex.ofReal_zero, zero_smul, zero_mul]
      refine le_antisymm (supRe_le_iff.mpr fun x _ ↦ by simp) ?_
      obtain ⟨u, hu⟩ := exists_ne (0 : H)
      have hu1 : ‖(‖u‖⁻¹ : ℂ) • u‖ = 1 := by
        rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_norm,
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu)]
      simpa using (0 : H →L[ℂ] H).re_inner_le_supRe hu1
    · refine le_antisymm ?_ ?_
      · refine supRe_le_iff.mpr fun x hx ↦ ?_
        simp only [smul_apply, inner_smul_right, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero]
        exact mul_le_mul_of_nonneg_left (T.re_inner_le_supRe hx) hc_pos.le
      · rw [← le_inv_mul_iff₀ hc_pos]
        refine supRe_le_iff.mpr fun x hx ↦ ?_
        rw [le_inv_mul_iff₀ hc_pos]
        have h1 := ((c : ℂ) • T).re_inner_le_supRe hx
        rwa [smul_apply, inner_smul_right, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero] at h1

/-- Subadditivity of `supRe` on a nontrivial space. -/
theorem supRe_add_le [Nontrivial H] (S T : H →L[ℂ] H) :
    (S + T).supRe ≤ S.supRe + T.supRe :=
  supRe_le_iff.mpr fun x hx ↦ by
    rw [add_apply, inner_add_right, Complex.add_re]
    exact add_le_add (S.re_inner_le_supRe hx) (T.re_inner_le_supRe hx)

/-- Shifting `T` by `c • 1` adds `c.re` to `T.supRe`. -/
@[simp] theorem supRe_add_smul_one [Nontrivial H] (T : H →L[ℂ] H) (c : ℂ) :
    (T + c • (1 : H →L[ℂ] H)).supRe = T.supRe + c.re := by
  refine le_antisymm (supRe_le_iff.mpr fun x hx ↦ ?_) ?_
  · rw [add_apply, smul_apply, one_def, id_apply, inner_add_right, inner_smul_right,
      inner_self_eq_norm_sq_to_K, hx, RCLike.ofReal_one, one_pow, mul_one, Complex.add_re]
    linarith [T.re_inner_le_supRe hx]
  · rw [← le_sub_iff_add_le]
    refine T.supRe_le_iff.mpr fun x hx ↦ ?_
    rw [le_sub_iff_add_le]
    have hmem := (T + c • (1 : H →L[ℂ] H)).re_inner_le_supRe hx
    rwa [add_apply, smul_apply, one_def, id_apply, inner_add_right, inner_smul_right,
      inner_self_eq_norm_sq_to_K, hx, RCLike.ofReal_one, one_pow, mul_one,
      Complex.add_re] at hmem

/-- **Lumer's directional-derivative formula**: on any nontrivial complex normed inner product
space, `lim_{t → +∞} (‖t • 1 + T‖ - t) = T.supRe`. -/
theorem tendsto_norm_smul_one_add_sub [Nontrivial H] (T : H →L[ℂ] H) :
    Tendsto (fun t : ℝ ↦ ‖(t : ℂ) • (1 : H →L[ℂ] H) + T‖ - t) atTop (𝓝 T.supRe) := by
  set M : ℝ := ‖T‖
  have hlo : ∀ᶠ t : ℝ in atTop, T.supRe ≤ ‖(t : ℂ) • (1 : H →L[ℂ] H) + T‖ - t := by
    filter_upwards [eventually_gt_atTop M] with t _
    refine T.supRe_le_iff.mpr fun x hx ↦ ?_
    have hre : t + (⟪x, T x⟫_ℂ).re ≤ ‖((t : ℂ) • (1 : H →L[ℂ] H) + T) x‖ := by
      have h1 : (⟪x, ((t : ℂ) • (1 : H →L[ℂ] H) + T) x⟫_ℂ).re = t + (⟪x, T x⟫_ℂ).re := by
        rw [add_apply, smul_apply, one_def, id_apply, inner_add_right, inner_smul_right,
          inner_self_eq_norm_sq_to_K, hx, RCLike.ofReal_one, one_pow, mul_one,
          Complex.add_re, Complex.ofReal_re]
      calc t + (⟪x, T x⟫_ℂ).re
          = (⟪x, ((t : ℂ) • (1 : H →L[ℂ] H) + T) x⟫_ℂ).re := h1.symm
        _ ≤ ‖⟪x, ((t : ℂ) • (1 : H →L[ℂ] H) + T) x⟫_ℂ‖ := Complex.re_le_norm _
        _ ≤ ‖x‖ * ‖((t : ℂ) • (1 : H →L[ℂ] H) + T) x‖ := norm_inner_le_norm _ _
        _ = ‖((t : ℂ) • (1 : H →L[ℂ] H) + T) x‖ := by rw [hx, one_mul]
    have hnorm : ‖((t : ℂ) • (1 : H →L[ℂ] H) + T) x‖ ≤ ‖(t : ℂ) • (1 : H →L[ℂ] H) + T‖ := by
      simpa [hx] using ((t : ℂ) • (1 : H →L[ℂ] H) + T).le_opNorm x
    linarith
  have hhi : ∀ᶠ t : ℝ in atTop,
      ‖(t : ℂ) • (1 : H →L[ℂ] H) + T‖ - t ≤ T.supRe + M ^ 2 / t := by
    filter_upwards [eventually_gt_atTop (max (2 * M) 1)] with t ht
    have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one (le_trans (le_max_right _ _) ht.le)
    have htM : 2 * M < t := lt_of_le_of_lt (le_max_left _ _) ht
    have hM_le : -M ≤ T.supRe := by linarith [neg_abs_le T.supRe, abs_supRe_le_opNorm T]
    have hts_nn : 0 ≤ t + T.supRe := by linarith
    have hR_nn : 0 ≤ t + T.supRe + M ^ 2 / t := by positivity
    suffices ‖(t : ℂ) • (1 : H →L[ℂ] H) + T‖ ≤ t + T.supRe + M ^ 2 / t by linarith
    refine opNorm_le_bound _ hR_nn fun x ↦ ?_
    by_cases hx0 : x = 0
    · simp [hx0]
    · set u : H := (‖x‖⁻¹ : ℂ) • x
      have hu : ‖u‖ = 1 := by
        rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_norm,
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx0)]
      have hxu : x = (‖x‖ : ℂ) • u := by
        have hne : (‖x‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hx0)
        dsimp only [u]
        rw [smul_smul, mul_inv_cancel₀ hne, one_smul]
      suffices ‖((t : ℂ) • (1 : H →L[ℂ] H) + T) u‖ ≤ t + T.supRe + M ^ 2 / t by
        calc ‖((t : ℂ) • (1 : H →L[ℂ] H) + T) x‖
            = ‖x‖ * ‖((t : ℂ) • (1 : H →L[ℂ] H) + T) u‖ := by
              conv_lhs => rw [hxu, map_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs,
                abs_norm]
          _ ≤ ‖x‖ * (t + T.supRe + M ^ 2 / t) :=
              mul_le_mul_of_nonneg_left this (norm_nonneg x)
          _ = (t + T.supRe + M ^ 2 / t) * ‖x‖ := mul_comm _ _
      refine (sq_le_sq₀ (norm_nonneg _) hR_nn).mp ?_
      have hsq_id : ‖((t : ℂ) • (1 : H →L[ℂ] H) + T) u‖ ^ 2 =
          t ^ 2 + 2 * t * (⟪u, T u⟫_ℂ).re + ‖T u‖ ^ 2 := by
        rw [add_apply, smul_apply, one_def, id_apply,
          @norm_add_sq ℂ H _ _ _ ((t : ℂ) • u) (T u), norm_smul, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos ht_pos, hu, mul_one, inner_smul_left,
          Complex.conj_ofReal, RCLike.re_to_complex, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero]
        ring
      have hre_u : (⟪u, T u⟫_ℂ).re ≤ T.supRe := T.re_inner_le_supRe hu
      have hTu_le : ‖T u‖ ^ 2 ≤ M ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (by simpa [hu] using T.le_opNorm u) 2
      have h1 : t ^ 2 + 2 * t * (⟪u, T u⟫_ℂ).re + ‖T u‖ ^ 2 ≤
          t ^ 2 + 2 * t * T.supRe + M ^ 2 := by
        nlinarith [ht_pos.le]
      have h2 : M ^ 2 ≤ 2 * (t + T.supRe) * (M ^ 2 / t) := by
        have hmul : t * (M ^ 2 / t) = M ^ 2 := mul_div_cancel₀ _ ht_pos.ne'
        nlinarith [div_nonneg (sq_nonneg M) ht_pos.le]
      have h3 : t ^ 2 + 2 * t * T.supRe + M ^ 2 ≤ (t + T.supRe + M ^ 2 / t) ^ 2 := by
        nlinarith [sq_nonneg T.supRe, sq_nonneg (M ^ 2 / t)]
      linarith
  have htend_hi := (tendsto_const_nhds (x := T.supRe)).add
    ((tendsto_const_nhds (x := M ^ 2)).div_atTop tendsto_id)
  rw [add_zero] at htend_hi
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_const_nhds (x := T.supRe))
    htend_hi hlo hhi

/-- Limit-value form of Lumer's directional-derivative formula:
`T.supRe = lim_{t → +∞} (‖t • 1 + T‖ - t)`. -/
theorem supRe_eq_norm_add_smul_sub [Nontrivial H] (T : H →L[ℂ] H) :
    T.supRe = limUnder atTop (fun t : ℝ ↦ ‖(t : ℂ) • (1 : H →L[ℂ] H) + T‖ - t) :=
  (tendsto_norm_smul_one_add_sub T).limUnder_eq.symm

/-! ### Numerical Range Convex Body and Support-Function Characterizations -/

/-- The closure of the numerical range of `T : H →L[ℂ] H` on a nontrivial normed complex inner
product space, bundled as a `ConvexBody ℂ`. -/
noncomputable def numericalRangeConvexBody [Nontrivial H] (T : H →L[ℂ] H) : ConvexBody ℂ where
  carrier := closure T.numericalRange
  convex' := T.convex_numericalRange.closure
  isCompact' := T.isBounded_numericalRange.isCompact_closure
  nonempty' := T.numericalRange_nonempty.closure

lemma numericalRangeConvexBody_def [Nontrivial H] (T : H →L[ℂ] H) :
    (T.numericalRangeConvexBody : Set ℂ) = closure T.numericalRange := rfl

@[simp, grind =] lemma coe_numericalRangeConvexBody [Nontrivial H] (T : H →L[ℂ] H) :
    (T.numericalRangeConvexBody : Set ℂ) = closure T.numericalRange := rfl

@[simp, grind =] lemma mem_numericalRangeConvexBody [Nontrivial H] (T : H →L[ℂ] H) (z : ℂ) :
    z ∈ T.numericalRangeConvexBody ↔ z ∈ closure T.numericalRange := Iff.rfl

/-- Support function of `T.numericalRangeConvexBody` at `Complex.reMulDual ζ` equals
`(ζ • T).supRe`. -/
theorem supRe_eq_supportFun_numericalRangeConvexBody [Nontrivial H] (T : H →L[ℂ] H) (ζ : ℂ) :
    (ζ • T).supRe = T.numericalRangeConvexBody.supportFun (Complex.reMulDual ζ) := by
  set K := T.numericalRangeConvexBody
  refine le_antisymm ?_ ?_
  · refine supRe_le_iff.mpr fun x hx ↦ ?_
    have hmem : ⟪x, T x⟫_ℂ ∈ K := subset_closure (T.inner_apply_self_mem_numericalRange hx)
    have hle := K.apply_le_supportFun (Complex.reMulDual ζ) hmem
    simpa [smul_apply, inner_smul_right] using hle
  · refine K.supportFun_le_iff.mpr fun z hz ↦ ?_
    have hsub : T.numericalRange ⊆ {w : ℂ | Complex.reMulDual ζ w ≤ (ζ • T).supRe} := by
      intro w hw
      simp only [Set.mem_ofPred_eq, Complex.reMulDual_apply]
      have hw_smul : ζ * w ∈ (ζ • T).numericalRange := by
        rw [numericalRange_smul]
        exact ⟨w, hw, rfl⟩
      exact re_le_supRe_of_mem_numericalRange hw_smul
    have hclosed : IsClosed {w : ℂ | Complex.reMulDual ζ w ≤ (ζ • T).supRe} :=
      isClosed_le (Complex.reMulDual ζ).continuous continuous_const
    exact closure_minimal hsub hclosed hz

/-- Support function of `T.numericalRangeConvexBody` at `Complex.reCLM` equals `T.supRe`. -/
theorem supRe_eq_supportFun_reCLM [Nontrivial H] (T : H →L[ℂ] H) :
    T.supRe = T.numericalRangeConvexBody.supportFun Complex.reCLM := by
  simpa using T.supRe_eq_supportFun_numericalRangeConvexBody 1

/-- Order characterization of `numericalRangeConvexBody` across possibly distinct nontrivial
Hilbert spaces via `supRe` along unit directions. -/
theorem numericalRangeConvexBody_le_iff_forall_supRe_le
    {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [Nontrivial H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [Nontrivial H₂]
    (T : H₁ →L[ℂ] H₁) (S : H₂ →L[ℂ] H₂) :
    T.numericalRangeConvexBody ≤ S.numericalRangeConvexBody ↔
      ∀ ζ : ℂ, ‖ζ‖ = 1 → (ζ • T).supRe ≤ (ζ • S).supRe := by
  rw [ConvexBody.le_iff_forall_supportFun_le]
  refine ⟨fun h ζ _ ↦ ?_, fun h f ↦ ?_⟩
  · rw [T.supRe_eq_supportFun_numericalRangeConvexBody ζ,
      S.supRe_eq_supportFun_numericalRangeConvexBody ζ]
    exact h (Complex.reMulDual ζ)
  · rw [Complex.eq_reMulDual f]
    set ζ : ℂ := Complex.mk (f 1) (-f Complex.I)
    by_cases hζ : ζ = 0
    · simp [hζ]
    · have hnorm_pos : 0 < ‖ζ‖ := norm_pos_iff.mpr hζ
      set u : ℂ := (‖ζ‖⁻¹ : ℝ) • ζ
      have hu_norm : ‖u‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnorm_pos.le),
          inv_mul_cancel₀ hnorm_pos.ne']
      have hf_eq : Complex.reMulDual ζ = ‖ζ‖ • Complex.reMulDual u := by
        rw [← Complex.reMulDual_smul_real]
        congr 1
        dsimp only [u]
        rw [Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul,
          mul_inv_cancel₀ hnorm_pos.ne', Complex.ofReal_one, one_mul]
      rw [hf_eq, T.numericalRangeConvexBody.supportFun_smul_of_nonneg _ hnorm_pos.le,
        S.numericalRangeConvexBody.supportFun_smul_of_nonneg _ hnorm_pos.le,
        ← T.supRe_eq_supportFun_numericalRangeConvexBody u,
        ← S.supRe_eq_supportFun_numericalRangeConvexBody u]
      exact mul_le_mul_of_nonneg_left (h u hu_norm) hnorm_pos.le

/-- Support-function characterization of containment `closure T.numericalRange ⊆ closure
S.numericalRange` across possibly distinct nontrivial complex inner product spaces. -/
theorem closure_numericalRange_subset_iff_forall_supRe_le
    {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [Nontrivial H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [Nontrivial H₂]
    (T : H₁ →L[ℂ] H₁) (S : H₂ →L[ℂ] H₂) :
    closure T.numericalRange ⊆ closure S.numericalRange ↔
      ∀ ζ : ℂ, ‖ζ‖ = 1 → (ζ • T).supRe ≤ (ζ • S).supRe :=
  numericalRangeConvexBody_le_iff_forall_supRe_le T S

/-- Support-function characterization of equality `closure T.numericalRange = closure
S.numericalRange` across possibly distinct nontrivial complex inner product spaces. -/
theorem closure_numericalRange_eq_iff_forall_supRe_eq
    {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [Nontrivial H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [Nontrivial H₂]
    (T : H₁ →L[ℂ] H₁) (S : H₂ →L[ℂ] H₂) :
    closure T.numericalRange = closure S.numericalRange ↔
      ∀ ζ : ℂ, ‖ζ‖ = 1 → (ζ • T).supRe = (ζ • S).supRe := by
  rw [Set.Subset.antisymm_iff, closure_numericalRange_subset_iff_forall_supRe_le,
    closure_numericalRange_subset_iff_forall_supRe_le]
  exact ⟨fun ⟨h1, h2⟩ ζ hζ ↦ le_antisymm (h1 ζ hζ) (h2 ζ hζ),
    fun h ↦ ⟨fun ζ hζ ↦ (h ζ hζ).le, fun ζ hζ ↦ (h ζ hζ).ge⟩⟩

/-- If `closure T.numericalRange ⊆ closure S.numericalRange`, then
`T.numericalRadius ≤ S.numericalRadius`. -/
theorem numericalRadius_le_of_closure_numericalRange_subset
    {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    {T : H₁ →L[ℂ] H₁} {S : H₂ →L[ℂ] H₂}
    (hsub : closure T.numericalRange ⊆ closure S.numericalRange) :
    T.numericalRadius ≤ S.numericalRadius := by
  refine (numericalRadius_le_iff S.numericalRadius_nonneg).mpr fun x hx ↦ ?_
  have hz_mem : ⟪x, T x⟫_ℂ ∈ closure S.numericalRange :=
    hsub (subset_closure (T.inner_apply_self_mem_numericalRange hx))
  have hS_sub : S.numericalRange ⊆ Metric.closedBall (0 : ℂ) S.numericalRadius := fun w hw ↦ by
    rw [Metric.mem_closedBall, dist_zero_right, numericalRadius_def]
    exact le_csSup S.bddAbove_norm_image_numericalRange ⟨w, hw, rfl⟩
  have hmem := closure_minimal hS_sub Metric.isClosed_closedBall hz_mem
  rwa [Metric.mem_closedBall, dist_zero_right] at hmem

/-- Lumer's dual formula for the numerical radius: on any nontrivial complex inner product space,
`T.numericalRadius = sSup ((fun ζ : ℂ ↦ (ζ • T).supRe) '' Metric.sphere 0 1)`. -/
theorem numericalRadius_eq_sSup_supRe [Nontrivial H] (T : H →L[ℂ] H) :
    T.numericalRadius = sSup ((fun ζ : ℂ ↦ (ζ • T).supRe) '' Metric.sphere (0 : ℂ) 1) := by
  have hne : ((fun ζ : ℂ ↦ (ζ • T).supRe) '' Metric.sphere (0 : ℂ) 1).Nonempty :=
    ⟨((1 : ℂ) • T).supRe, 1, by simp, rfl⟩
  have hbdd : ∀ r ∈ (fun ζ : ℂ ↦ (ζ • T).supRe) '' Metric.sphere (0 : ℂ) 1,
      r ≤ T.numericalRadius := by
    rintro _ ⟨ζ, hζ, rfl⟩
    rw [Metric.mem_sphere, dist_zero_right] at hζ
    calc (ζ • T).supRe ≤ (ζ • T).numericalRadius := supRe_le_numericalRadius _
      _ = ‖ζ‖ * T.numericalRadius := numericalRadius_smul ζ T
      _ = T.numericalRadius := by rw [hζ, one_mul]
  have hsup_nn : 0 ≤ sSup ((fun ζ : ℂ ↦ (ζ • T).supRe) '' Metric.sphere (0 : ℂ) 1) := by
    obtain ⟨u₀, hu₀⟩ := exists_ne (0 : H)
    set x₀ : H := (‖u₀‖⁻¹ : ℂ) • u₀
    have hx₀ : ‖x₀‖ = 1 := by
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu₀)]
    by_cases h1 : 0 ≤ T.supRe
    · exact h1.trans (le_csSup ⟨T.numericalRadius, hbdd⟩ ⟨1, by simp, by simp⟩)
    · have hneg : 0 ≤ ((-1 : ℂ) • T).supRe := by
        have ha : (⟪x₀, T x₀⟫_ℂ).re < 0 := (T.re_inner_le_supRe hx₀).trans_lt (not_le.mp h1)
        have hb : (⟪x₀, ((-1 : ℂ) • T) x₀⟫_ℂ).re = -(⟪x₀, T x₀⟫_ℂ).re := by
          simp [inner_neg_right]
        have hc := ((-1 : ℂ) • T).re_inner_le_supRe hx₀
        linarith
      exact hneg.trans (le_csSup ⟨T.numericalRadius, hbdd⟩ ⟨-1, by simp, rfl⟩)
  refine le_antisymm ?_ (csSup_le hne hbdd)
  refine (numericalRadius_le_iff hsup_nn).mpr fun x hx ↦ ?_
  by_cases hz : ⟪x, T x⟫_ℂ = 0
  · rw [hz, norm_zero]
    exact hsup_nn
  · set z : ℂ := ⟪x, T x⟫_ℂ
    set ζ : ℂ := (‖z‖⁻¹ : ℝ) • conj z
    have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
    have hζ_norm : ‖ζ‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hz_pos.le), RCLike.norm_conj,
        inv_mul_cancel₀ hz_pos.ne']
    have hmul : (ζ * z).re = ‖z‖ := by
      dsimp only [ζ]
      rw [Complex.real_smul, mul_assoc, Complex.conj_mul', ← Complex.ofReal_pow,
        ← Complex.ofReal_mul, Complex.ofReal_re, sq, ← mul_assoc, inv_mul_cancel₀ hz_pos.ne',
        one_mul]
    calc ‖z‖ = (⟪x, (ζ • T) x⟫_ℂ).re := by
          rw [smul_apply, inner_smul_right, hmul]
      _ ≤ (ζ • T).supRe := (ζ • T).re_inner_le_supRe hx
      _ ≤ sSup ((fun ξ : ℂ ↦ (ξ • T).supRe) '' Metric.sphere (0 : ℂ) 1) :=
          le_csSup ⟨T.numericalRadius, hbdd⟩ ⟨ζ, by simpa using hζ_norm, rfl⟩

end SupReNormed

/-! ### Finite-Dimensional Compactness, Attainment, and Spectral Inclusion -/

section FiniteDimensional

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- On a finite-dimensional inner product space, the numerical range `T.numericalRange` is
compact. -/
theorem isCompact_numericalRange [FiniteDimensional 𝕜 E] (T : E →L[𝕜] E) :
    IsCompact T.numericalRange := by
  have : ProperSpace E := FiniteDimensional.proper_rclike 𝕜 E
  have hcont : Continuous (fun x : E ↦ ⟪x, T x⟫_𝕜) :=
    continuous_inner.comp (continuous_id.prodMk T.continuous)
  exact (isCompact_sphere (0 : E) 1).image hcont

/-- On a finite-dimensional inner product space, the numerical range `T.numericalRange` is
closed. -/
theorem isClosed_numericalRange [FiniteDimensional 𝕜 E] (T : E →L[𝕜] E) :
    IsClosed T.numericalRange :=
  T.isCompact_numericalRange.isClosed

/-- On a nontrivial finite-dimensional inner product space, the numerical radius is attained on
`T.numericalRange`. -/
theorem exists_mem_numericalRange_norm_eq_numericalRadius [FiniteDimensional 𝕜 E] [Nontrivial E]
    (T : E →L[𝕜] E) : ∃ z ∈ T.numericalRange, ‖z‖ = T.numericalRadius := by
  obtain ⟨z, hz_mem, hz_max⟩ :=
    T.isCompact_numericalRange.exists_isMaxOn T.numericalRange_nonempty
      continuous_norm.continuousOn
  refine ⟨z, hz_mem, le_antisymm ?_ ?_⟩
  · exact le_csSup T.bddAbove_norm_image_numericalRange ⟨z, hz_mem, rfl⟩
  · exact csSup_le (T.numericalRange_nonempty.image norm) fun _ ⟨w, hw, hnw⟩ ↦
      hnw ▸ hz_max hw

/-- On a nontrivial finite-dimensional complex inner product space, `T.supRe` is attained on
`T.numericalRange`. -/
theorem exists_mem_numericalRange_re_eq_supRe {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] [Nontrivial H] (T : H →L[ℂ] H) :
    ∃ z ∈ T.numericalRange, z.re = T.supRe := by
  obtain ⟨z, hz_mem, hz_max⟩ :=
    T.isCompact_numericalRange.exists_isMaxOn T.numericalRange_nonempty
      Complex.continuous_re.continuousOn
  exact ⟨z, hz_mem, le_antisymm (re_le_supRe_of_mem_numericalRange hz_mem)
    (csSup_le (T.numericalRange_nonempty.image Complex.re) fun _ ⟨w, hw, hr⟩ ↦
      hr ▸ hz_max hw)⟩

/-- On a finite-dimensional complex Hilbert space, `spectrum ℂ T ⊆ T.numericalRange`. -/
theorem spectrum_subset_numericalRange_of_finiteDimensional {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] (T : H →L[ℂ] H) :
    spectrum ℂ T ⊆ T.numericalRange := by
  have : CompleteSpace H := FiniteDimensional.completeSpace ℂ H
  simpa only [T.isClosed_numericalRange.closure_eq] using T.spectrum_subset_closure_numericalRange

end FiniteDimensional

section PolynomialSpectrum

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- For every polynomial `p : ℂ[X]` and `T : H →L[ℂ] H` on a complete complex Hilbert space,
`p.eval '' spectrum ℂ T ⊆ closure (Polynomial.aeval T p).numericalRange`. -/
theorem image_eval_spectrum_subset_closure_numericalRange_aeval (T : H →L[ℂ] H) (p : ℂ[X]) :
    (fun μ : ℂ ↦ p.eval μ) '' spectrum ℂ T ⊆ closure (Polynomial.aeval T p).numericalRange := by
  rintro _ ⟨μ, hμ, rfl⟩
  exact (Polynomial.aeval T p).spectrum_subset_closure_numericalRange
    (spectrum.subset_polynomial_aeval T p ⟨μ, hμ, rfl⟩)

/-- For every `μ ∈ spectrum ℂ T` and `p : ℂ[X]`,
`‖p.eval μ‖ ≤ (Polynomial.aeval T p).numericalRadius`. -/
theorem norm_eval_le_numericalRadius_aeval {T : H →L[ℂ] H} {μ : ℂ} (hμ : μ ∈ spectrum ℂ T)
    (p : ℂ[X]) : ‖p.eval μ‖ ≤ (Polynomial.aeval T p).numericalRadius :=
  norm_le_numericalRadius_of_mem_spectrum (spectrum.subset_polynomial_aeval T p ⟨μ, hμ, rfl⟩)

end PolynomialSpectrum

/-! ### Lumer's Theorem: Non-Closed Numerical Range of Compact Operators -/

section CompactNumericalRange

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- Every infinite-dimensional complete Hilbert space admits an orthonormal sequence `ℕ → H`. -/
theorem exists_orthonormal_seq_of_not_finiteDimensional (hH : ¬ FiniteDimensional 𝕜 H) :
    ∃ u : ℕ → H, Orthonormal 𝕜 u := by
  obtain ⟨w, b, -⟩ := exists_hilbertBasis 𝕜 H
  have hw_inf : Infinite w := by
    by_contra hfin
    rw [not_infinite_iff_finite] at hfin
    have hfin_span : FiniteDimensional 𝕜 (Submodule.span 𝕜 (Set.range (b : w → H))) :=
      FiniteDimensional.span_of_finite 𝕜 (Set.finite_range _)
    have hclosed : IsClosed (Submodule.span 𝕜 (Set.range (b : w → H)) : Set H) :=
      Submodule.isClosed_of_finiteDimensional _
    have htop : Submodule.span 𝕜 (Set.range (b : w → H)) = ⊤ := by
      rw [← hclosed.submodule_topologicalClosure_eq]
      exact b.dense_span
    have hfin_top : FiniteDimensional 𝕜 (⊤ : Submodule 𝕜 H) := htop ▸ hfin_span
    exact hH (Module.Finite.equiv (Submodule.topEquiv (R := 𝕜) (M := H)))
  let e := Infinite.natEmbedding w
  exact ⟨fun n ↦ b (e n), b.orthonormal.comp _ e.injective⟩

/-- A compact operator sends every orthonormal sequence in a complete Hilbert space to a norm-null
sequence. -/
theorem tendsto_apply_of_orthonormal_of_isCompactOperator {G : Type*} [NormedAddCommGroup G]
    [NormedSpace 𝕜 G] {u : ℕ → H} (hu : Orthonormal 𝕜 u) {K : H →L[𝕜] G}
    (hK : IsCompactOperator K) : Tendsto (fun n ↦ K (u n)) atTop (𝓝 0) := by
  have hw : Tendsto (fun n ↦ toWeakSpace 𝕜 H (u n)) atTop (𝓝 (toWeakSpace 𝕜 H 0)) := by
    refine TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mpr fun f ↦ ?_
    obtain ⟨v, rfl⟩ := (InnerProductSpace.toDual 𝕜 H).surjective f
    have hsum : Summable fun n ↦ ‖⟪u n, v⟫_𝕜‖ ^ 2 := hu.inner_products_summable v
    have ht0 : Tendsto (fun n ↦ ‖⟪u n, v⟫_𝕜‖ ^ 2) atTop (𝓝 0) := hsum.tendsto_atTop_zero
    have hnorm0 : Tendsto (fun n ↦ ‖InnerProductSpace.toDual 𝕜 H v (u n)‖) atTop (𝓝 0) := by
      have ht_abs : Tendsto (fun n ↦ ‖⟪u n, v⟫_𝕜‖) atTop (𝓝 0) := by
        simpa [Real.sqrt_sq (norm_nonneg _)] using ht0.sqrt
      refine ht_abs.congr fun n ↦ ?_
      rw [InnerProductSpace.toDual_apply_apply, norm_inner_symm]
    simpa only [map_zero] using tendsto_zero_iff_norm_tendsto_zero.mpr hnorm0
  simpa only [map_zero] using (ContinuousLinearMap.isDunfordPettis_def.mp hK.isDunfordPettis) hw

/-- **Lumer's theorem (compact operator accumulation at `0`)**: if `H` is an infinite-dimensional
complete Hilbert space and `K : H →L[𝕜] H` is a compact operator, then
`(0 : 𝕜) ∈ closure K.numericalRange`. -/
theorem zero_mem_closure_numericalRange_of_isCompactOperator (hH : ¬ FiniteDimensional 𝕜 H)
    {K : H →L[𝕜] H} (hK : IsCompactOperator K) :
    (0 : 𝕜) ∈ closure K.numericalRange := by
  obtain ⟨u, hu⟩ := exists_orthonormal_seq_of_not_finiteDimensional (𝕜 := 𝕜) hH
  have hKu : Tendsto (fun n ↦ K (u n)) atTop (𝓝 0) :=
    tendsto_apply_of_orthonormal_of_isCompactOperator hu hK
  have hq0 : Tendsto (fun n ↦ ⟪u n, K (u n)⟫_𝕜) atTop (𝓝 (0 : 𝕜)) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) (by simpa using hKu.norm)
    simpa [hu.1 n] using norm_inner_le_norm (u n) (K (u n))
  exact mem_closure_of_tendsto hq0
    (Eventually.of_forall fun n ↦ K.inner_apply_self_mem_numericalRange (hu.1 n))

/-- **Lumer's theorem (non-closed numerical range)**: if `H` is an infinite-dimensional complete
Hilbert space, `K : H →L[𝕜] H` is compact, and `(0 : 𝕜) ∉ K.numericalRange`, then
`K.numericalRange` is not closed. -/
theorem not_isClosed_numericalRange_of_isCompactOperator (hH : ¬ FiniteDimensional 𝕜 H)
    {K : H →L[𝕜] H} (hK : IsCompactOperator K) (h0 : (0 : 𝕜) ∉ K.numericalRange) :
    ¬ IsClosed K.numericalRange := fun hclosed ↦
  h0 (hclosed.closure_eq ▸ zero_mem_closure_numericalRange_of_isCompactOperator hH hK)

/-- Quadratic-form version of Lumer's non-closed numerical range theorem: if `H` is
infinite-dimensional complete, `K : H →L[𝕜] H` is compact, and `⟪x, K x⟫_𝕜 ≠ 0` for every unit
vector `x`, then `K.numericalRange` is not closed. -/
theorem not_isClosed_numericalRange_of_isCompactOperator_of_inner_ne_zero
    (hH : ¬ FiniteDimensional 𝕜 H) {K : H →L[𝕜] H} (hK : IsCompactOperator K)
    (hquad : ∀ x : H, ‖x‖ = 1 → ⟪x, K x⟫_𝕜 ≠ 0) :
    ¬ IsClosed K.numericalRange :=
  not_isClosed_numericalRange_of_isCompactOperator hH hK fun h0 ↦ by
    obtain ⟨x, hx, hxq⟩ := mem_numericalRange_iff.mp h0
    exact hquad x hx hxq

end CompactNumericalRange

/-! ### Lumer's Numerical-Range Preservation Theorems for Unital Contractions and Isometries -/

section LumerPreservation

variable {H₁ H₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [Nontrivial H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [Nontrivial H₂]

/-- **Lumer's support-function contraction theorem**: any unital (`Φ 1 = 1`) contractive
`ℂ`-linear map `Φ : (H₁ →L[ℂ] H₁) →ₗ[ℂ] (H₂ →L[ℂ] H₂)` satisfies `(Φ A).supRe ≤ A.supRe`. -/
theorem supRe_map_le_of_map_one_of_norm_le
    (Φ : (H₁ →L[ℂ] H₁) →ₗ[ℂ] (H₂ →L[ℂ] H₂))
    (h1 : Φ 1 = 1) (hnorm : ∀ A : H₁ →L[ℂ] H₁, ‖Φ A‖ ≤ ‖A‖) (A : H₁ →L[ℂ] H₁) :
    (Φ A).supRe ≤ A.supRe := by
  refine le_of_tendsto_of_tendsto (tendsto_norm_smul_one_add_sub (Φ A))
    (tendsto_norm_smul_one_add_sub A) (Eventually.of_forall fun t ↦ ?_)
  have hrew : (t : ℂ) • (1 : H₂ →L[ℂ] H₂) + Φ A = Φ ((t : ℂ) • (1 : H₁ →L[ℂ] H₁) + A) := by
    rw [map_add, map_smul, h1]
  dsimp only
  rw [hrew]
  exact sub_le_sub_right (hnorm _) t

/-- **Lumer's closed-numerical-range inclusion theorem**: any unital contractive `ℂ`-linear map
`Φ : (H₁ →L[ℂ] H₁) →ₗ[ℂ] (H₂ →L[ℂ] H₂)` satisfies
`closure (Φ A).numericalRange ⊆ closure A.numericalRange`. -/
theorem closure_numericalRange_map_subset_of_map_one_of_norm_le
    (Φ : (H₁ →L[ℂ] H₁) →ₗ[ℂ] (H₂ →L[ℂ] H₂))
    (h1 : Φ 1 = 1) (hnorm : ∀ A : H₁ →L[ℂ] H₁, ‖Φ A‖ ≤ ‖A‖) (A : H₁ →L[ℂ] H₁) :
    closure (Φ A).numericalRange ⊆ closure A.numericalRange := by
  rw [closure_numericalRange_subset_iff_forall_supRe_le]
  intro ζ _
  rw [← map_smul Φ ζ A]
  exact supRe_map_le_of_map_one_of_norm_le Φ h1 hnorm (ζ • A)

/-- Any unital contractive `ℂ`-linear map decreases the numerical radius:
`(Φ A).numericalRadius ≤ A.numericalRadius`. -/
theorem numericalRadius_map_le_of_map_one_of_norm_le
    (Φ : (H₁ →L[ℂ] H₁) →ₗ[ℂ] (H₂ →L[ℂ] H₂))
    (h1 : Φ 1 = 1) (hnorm : ∀ A : H₁ →L[ℂ] H₁, ‖Φ A‖ ≤ ‖A‖) (A : H₁ →L[ℂ] H₁) :
    (Φ A).numericalRadius ≤ A.numericalRadius :=
  numericalRadius_le_of_closure_numericalRange_subset
    (closure_numericalRange_map_subset_of_map_one_of_norm_le Φ h1 hnorm A)

/-- Finite-dimensional numerical-range inclusion under a unital contractive `ℂ`-linear map:
`(Φ A).numericalRange ⊆ A.numericalRange`. -/
theorem numericalRange_map_subset_of_map_one_of_norm_le
    [FiniteDimensional ℂ H₁] [FiniteDimensional ℂ H₂]
    (Φ : (H₁ →L[ℂ] H₁) →ₗ[ℂ] (H₂ →L[ℂ] H₂))
    (h1 : Φ 1 = 1) (hnorm : ∀ A : H₁ →L[ℂ] H₁, ‖Φ A‖ ≤ ‖A‖) (A : H₁ →L[ℂ] H₁) :
    (Φ A).numericalRange ⊆ A.numericalRange := by
  have hsub := closure_numericalRange_map_subset_of_map_one_of_norm_le Φ h1 hnorm A
  rwa [(Φ A).isClosed_numericalRange.closure_eq, A.isClosed_numericalRange.closure_eq] at hsub

/-- **Lumer's support-function preservation theorem**: any unital `ℂ`-linear isometry preserves
`supRe`. -/
theorem supRe_map_eq_of_map_one_of_norm_eq
    (Φ : (H₁ →L[ℂ] H₁) →ₗ[ℂ] (H₂ →L[ℂ] H₂))
    (h1 : Φ 1 = 1) (hnorm : ∀ A : H₁ →L[ℂ] H₁, ‖Φ A‖ = ‖A‖) (A : H₁ →L[ℂ] H₁) :
    (Φ A).supRe = A.supRe := by
  have hfun : (fun t : ℝ ↦ ‖(t : ℂ) • (1 : H₂ →L[ℂ] H₂) + Φ A‖ - t) =
      (fun t : ℝ ↦ ‖(t : ℂ) • (1 : H₁ →L[ℂ] H₁) + A‖ - t) := funext fun t ↦ by
    rw [show (t : ℂ) • (1 : H₂ →L[ℂ] H₂) + Φ A = Φ ((t : ℂ) • (1 : H₁ →L[ℂ] H₁) + A) by
      rw [map_add, map_smul, h1], hnorm]
  have ht := tendsto_norm_smul_one_add_sub (Φ A)
  rw [hfun] at ht
  exact tendsto_nhds_unique ht (tendsto_norm_smul_one_add_sub A)

/-- **Lumer's theorem (closed numerical range preservation)**: any unital `ℂ`-linear isometry
`Φ : (H₁ →L[ℂ] H₁) →ₗ[ℂ] (H₂ →L[ℂ] H₂)` preserves the closure of the numerical range:
`closure (Φ A).numericalRange = closure A.numericalRange`. -/
theorem closure_numericalRange_map_eq_of_map_one_of_norm_eq
    (Φ : (H₁ →L[ℂ] H₁) →ₗ[ℂ] (H₂ →L[ℂ] H₂))
    (h1 : Φ 1 = 1) (hnorm : ∀ A : H₁ →L[ℂ] H₁, ‖Φ A‖ = ‖A‖) (A : H₁ →L[ℂ] H₁) :
    closure (Φ A).numericalRange = closure A.numericalRange := by
  rw [closure_numericalRange_eq_iff_forall_supRe_eq]
  intro ζ _
  rw [← map_smul Φ ζ A]
  exact supRe_map_eq_of_map_one_of_norm_eq Φ h1 hnorm (ζ • A)

/-- Any unital `ℂ`-linear isometry preserves the numerical radius. -/
theorem numericalRadius_map_eq_of_map_one_of_norm_eq
    (Φ : (H₁ →L[ℂ] H₁) →ₗ[ℂ] (H₂ →L[ℂ] H₂))
    (h1 : Φ 1 = 1) (hnorm : ∀ A : H₁ →L[ℂ] H₁, ‖Φ A‖ = ‖A‖) (A : H₁ →L[ℂ] H₁) :
    (Φ A).numericalRadius = A.numericalRadius := by
  have heq := closure_numericalRange_map_eq_of_map_one_of_norm_eq Φ h1 hnorm A
  exact le_antisymm
    (numericalRadius_le_of_closure_numericalRange_subset heq.le)
    (numericalRadius_le_of_closure_numericalRange_subset heq.symm.le)

/-- On finite-dimensional spaces, any unital `ℂ`-linear isometry preserves the numerical range
verbatim: `(Φ A).numericalRange = A.numericalRange`. -/
theorem numericalRange_map_eq_of_map_one_of_norm_eq
    [FiniteDimensional ℂ H₁] [FiniteDimensional ℂ H₂]
    (Φ : (H₁ →L[ℂ] H₁) →ₗ[ℂ] (H₂ →L[ℂ] H₂))
    (h1 : Φ 1 = 1) (hnorm : ∀ A : H₁ →L[ℂ] H₁, ‖Φ A‖ = ‖A‖) (A : H₁ →L[ℂ] H₁) :
    (Φ A).numericalRange = A.numericalRange := by
  have heq := closure_numericalRange_map_eq_of_map_one_of_norm_eq Φ h1 hnorm A
  rwa [(Φ A).isClosed_numericalRange.closure_eq, A.isClosed_numericalRange.closure_eq] at heq

/-- Unital `LinearIsometry` form of Lumer's theorem: `closure (Φ A).numericalRange = closure
A.numericalRange`. -/
theorem closure_numericalRange_linearIsometry_eq
    (Φ : (H₁ →L[ℂ] H₁) →ₗᵢ[ℂ] (H₂ →L[ℂ] H₂))
    (h1 : Φ 1 = 1) (A : H₁ →L[ℂ] H₁) :
    closure (Φ A).numericalRange = closure A.numericalRange :=
  closure_numericalRange_map_eq_of_map_one_of_norm_eq Φ.toLinearMap h1 Φ.norm_map A

/-- Unital `LinearIsometry` form of numerical-radius preservation. -/
theorem numericalRadius_linearIsometry_eq
    (Φ : (H₁ →L[ℂ] H₁) →ₗᵢ[ℂ] (H₂ →L[ℂ] H₂))
    (h1 : Φ 1 = 1) (A : H₁ →L[ℂ] H₁) :
    (Φ A).numericalRadius = A.numericalRadius :=
  numericalRadius_map_eq_of_map_one_of_norm_eq Φ.toLinearMap h1 Φ.norm_map A

/-- Finite-dimensional unital `LinearIsometry` form of numerical-range preservation. -/
theorem numericalRange_linearIsometry_eq
    [FiniteDimensional ℂ H₁] [FiniteDimensional ℂ H₂]
    (Φ : (H₁ →L[ℂ] H₁) →ₗᵢ[ℂ] (H₂ →L[ℂ] H₂))
    (h1 : Φ 1 = 1) (A : H₁ →L[ℂ] H₁) :
    (Φ A).numericalRange = A.numericalRange :=
  numericalRange_map_eq_of_map_one_of_norm_eq Φ.toLinearMap h1 Φ.norm_map A

/-- Contractive unital `ℂ`-algebra homomorphism form of Lumer's numerical-range inclusion. -/
theorem closure_numericalRange_algHom_subset
    (Φ : (H₁ →L[ℂ] H₁) →ₐ[ℂ] (H₂ →L[ℂ] H₂))
    (hnorm : ∀ A : H₁ →L[ℂ] H₁, ‖Φ A‖ ≤ ‖A‖) (A : H₁ →L[ℂ] H₁) :
    closure (Φ A).numericalRange ⊆ closure A.numericalRange :=
  closure_numericalRange_map_subset_of_map_one_of_norm_le Φ.toLinearMap Φ.map_one hnorm A

/-- Contractive unital `ℂ`-algebra homomorphism form of numerical-radius contraction. -/
theorem numericalRadius_algHom_le
    (Φ : (H₁ →L[ℂ] H₁) →ₐ[ℂ] (H₂ →L[ℂ] H₂))
    (hnorm : ∀ A : H₁ →L[ℂ] H₁, ‖Φ A‖ ≤ ‖A‖) (A : H₁ →L[ℂ] H₁) :
    (Φ A).numericalRadius ≤ A.numericalRadius :=
  numericalRadius_map_le_of_map_one_of_norm_le Φ.toLinearMap Φ.map_one hnorm A

/-- Isometric unital `ℂ`-algebra homomorphism form of closed numerical-range preservation. -/
theorem closure_numericalRange_algHom_eq
    (Φ : (H₁ →L[ℂ] H₁) →ₐ[ℂ] (H₂ →L[ℂ] H₂))
    (hnorm : ∀ A : H₁ →L[ℂ] H₁, ‖Φ A‖ = ‖A‖) (A : H₁ →L[ℂ] H₁) :
    closure (Φ A).numericalRange = closure A.numericalRange :=
  closure_numericalRange_map_eq_of_map_one_of_norm_eq Φ.toLinearMap Φ.map_one hnorm A

/-- Isometric unital `ℂ`-algebra homomorphism form of numerical-radius preservation. -/
theorem numericalRadius_algHom_eq
    (Φ : (H₁ →L[ℂ] H₁) →ₐ[ℂ] (H₂ →L[ℂ] H₂))
    (hnorm : ∀ A : H₁ →L[ℂ] H₁, ‖Φ A‖ = ‖A‖) (A : H₁ →L[ℂ] H₁) :
    (Φ A).numericalRadius = A.numericalRadius :=
  numericalRadius_map_eq_of_map_one_of_norm_eq Φ.toLinearMap Φ.map_one hnorm A

/-- Finite-dimensional isometric unital `ℂ`-algebra homomorphism form of numerical-range
preservation. -/
theorem numericalRange_algHom_eq
    [FiniteDimensional ℂ H₁] [FiniteDimensional ℂ H₂]
    (Φ : (H₁ →L[ℂ] H₁) →ₐ[ℂ] (H₂ →L[ℂ] H₂))
    (hnorm : ∀ A : H₁ →L[ℂ] H₁, ‖Φ A‖ = ‖A‖) (A : H₁ →L[ℂ] H₁) :
    (Φ A).numericalRange = A.numericalRange :=
  numericalRange_map_eq_of_map_one_of_norm_eq Φ.toLinearMap Φ.map_one hnorm A

/-- Polynomial functional calculus under a contractive unital `ℂ`-algebra homomorphism shrinks
closed numerical ranges:
`closure (Polynomial.aeval (Φ A) p).numericalRange ⊆
  closure (Polynomial.aeval A p).numericalRange`. -/
theorem closure_numericalRange_aeval_subset_of_algHom
    (Φ : (H₁ →L[ℂ] H₁) →ₐ[ℂ] (H₂ →L[ℂ] H₂))
    (hnorm : ∀ B : H₁ →L[ℂ] H₁, ‖Φ B‖ ≤ ‖B‖) (A : H₁ →L[ℂ] H₁) (p : ℂ[X]) :
    closure (Polynomial.aeval (Φ A) p).numericalRange ⊆
      closure (Polynomial.aeval A p).numericalRange := by
  rw [Polynomial.aeval_algHom_apply Φ A p]
  exact closure_numericalRange_algHom_subset Φ hnorm (Polynomial.aeval A p)

/-- Polynomial functional calculus under a contractive unital `ℂ`-algebra homomorphism decreases
the numerical radius. -/
theorem numericalRadius_aeval_le_of_algHom
    (Φ : (H₁ →L[ℂ] H₁) →ₐ[ℂ] (H₂ →L[ℂ] H₂))
    (hnorm : ∀ B : H₁ →L[ℂ] H₁, ‖Φ B‖ ≤ ‖B‖) (A : H₁ →L[ℂ] H₁) (p : ℂ[X]) :
    (Polynomial.aeval (Φ A) p).numericalRadius ≤ (Polynomial.aeval A p).numericalRadius :=
  numericalRadius_le_of_closure_numericalRange_subset
    (closure_numericalRange_aeval_subset_of_algHom Φ hnorm A p)

/-- Polynomial functional calculus under an isometric unital `ℂ`-algebra homomorphism preserves
closed numerical ranges. -/
theorem closure_numericalRange_aeval_eq_of_algHom
    (Φ : (H₁ →L[ℂ] H₁) →ₐ[ℂ] (H₂ →L[ℂ] H₂))
    (hnorm : ∀ B : H₁ →L[ℂ] H₁, ‖Φ B‖ = ‖B‖) (A : H₁ →L[ℂ] H₁) (p : ℂ[X]) :
    closure (Polynomial.aeval (Φ A) p).numericalRange =
      closure (Polynomial.aeval A p).numericalRange := by
  rw [Polynomial.aeval_algHom_apply Φ A p]
  exact closure_numericalRange_algHom_eq Φ hnorm (Polynomial.aeval A p)

/-- Polynomial functional calculus under an isometric unital `ℂ`-algebra homomorphism preserves
the numerical radius. -/
theorem numericalRadius_aeval_eq_of_algHom
    (Φ : (H₁ →L[ℂ] H₁) →ₐ[ℂ] (H₂ →L[ℂ] H₂))
    (hnorm : ∀ B : H₁ →L[ℂ] H₁, ‖Φ B‖ = ‖B‖) (A : H₁ →L[ℂ] H₁) (p : ℂ[X]) :
    (Polynomial.aeval (Φ A) p).numericalRadius = (Polynomial.aeval A p).numericalRadius := by
  rw [Polynomial.aeval_algHom_apply Φ A p]
  exact numericalRadius_algHom_eq Φ hnorm (Polynomial.aeval A p)

/-- Finite-dimensional polynomial functional calculus under an isometric unital `ℂ`-algebra
homomorphism preserves numerical ranges. -/
theorem numericalRange_aeval_eq_of_algHom
    [FiniteDimensional ℂ H₁] [FiniteDimensional ℂ H₂]
    (Φ : (H₁ →L[ℂ] H₁) →ₐ[ℂ] (H₂ →L[ℂ] H₂))
    (hnorm : ∀ B : H₁ →L[ℂ] H₁, ‖Φ B‖ = ‖B‖) (A : H₁ →L[ℂ] H₁) (p : ℂ[X]) :
    (Polynomial.aeval (Φ A) p).numericalRange = (Polynomial.aeval A p).numericalRange := by
  rw [Polynomial.aeval_algHom_apply Φ A p]
  exact numericalRange_algHom_eq Φ hnorm (Polynomial.aeval A p)

end LumerPreservation

/-! ### Concrete Positive and Sharpness Witnesses -/

section CompactWitness

/-- For any `𝕜` with `[RCLike 𝕜]`, the Hilbert sequence space `lp (fun _ : ℕ ↦ 𝕜) 2` is
infinite-dimensional. -/
theorem not_finiteDimensional_lp_two_rclike {𝕜 : Type*} [RCLike 𝕜] :
    ¬ FiniteDimensional 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2) := by
  intro hfin
  let d : ℕ := Module.finrank 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2)
  have hli : LinearIndependent 𝕜
      (fun i : Fin (d + 1) ↦ lp.single (E := fun _ : ℕ ↦ 𝕜) 2 (i : ℕ) (1 : 𝕜)) :=
    (lp.linearIndependent_single_one (ι := ℕ) (𝕜 := 𝕜) (p := 2)).comp _ Fin.val_injective
  have hle := hli.fintype_card_le_finrank
  rw [Fintype.card_fin] at hle
  omega

private lemma antitone_inv_succ_nnreal_lumer : Antitone (fun n : ℕ ↦ ((n + 1 : ℝ≥0)⁻¹)) :=
  fun _ _ hmn ↦ inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)

/-- The diagonal compact operator `invSuccDiagLp` on `lp (fun _ : ℕ ↦ 𝕜) 2` is compact. -/
theorem isCompactOperator_invSuccDiagLp {𝕜 : Type*} [RCLike 𝕜] :
    IsCompactOperator (invSuccDiagLp (𝕜 := 𝕜)) := by
  let d : lp (fun _ : ℕ ↦ 𝕜) ∞ := lp.ofAntitone 𝕜 antitone_inv_succ_nnreal_lumer
  have heq : invSuccDiagLp (𝕜 := 𝕜) = lp.diagonalCLM (p := 2) d := by
    ext u n
    simp [invSuccDiagLp_apply, d]
  rw [heq]
  have hd : Tendsto (fun n : ℕ ↦ ‖d n‖) cofinite (𝓝 0) := by
    rw [Nat.cofinite_eq_atTop]
    have hnorm : (fun n : ℕ ↦ ‖d n‖) = fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ := by
      ext n
      rw [lp.norm_ofAntitone_apply]
      push_cast
      rfl
    rw [hnorm]
    exact tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  exact lp.isCompactOperator_diagonalCLM d hd

private lemma inner_invSuccDiagLp_self {𝕜 : Type*} [RCLike 𝕜] (x : lp (fun _ : ℕ ↦ 𝕜) 2) :
    ⟪x, invSuccDiagLp x⟫_𝕜 = ∑' n : ℕ, (((n + 1 : ℝ)⁻¹ * ‖x n‖ ^ 2 : ℝ) : 𝕜) := by
  have hsum : HasSum (fun n : ℕ ↦ ⟪x n, invSuccDiagLp x n⟫_𝕜) ⟪x, invSuccDiagLp x⟫_𝕜 :=
    lp.hasSum_inner x (invSuccDiagLp x)
  rw [← hsum.tsum_eq]
  refine tsum_congr fun n ↦ ?_
  rw [invSuccDiagLp_apply, RCLike.inner_apply]
  calc ((n + 1 : 𝕜)⁻¹ * x n) * starRingEnd 𝕜 (x n)
      = (n + 1 : 𝕜)⁻¹ * (x n * starRingEnd 𝕜 (x n)) := by ring
    _ = (((n + 1 : ℝ)⁻¹ : ℝ) : 𝕜) * ((‖x n‖ ^ 2 : ℝ) : 𝕜) := by
        rw [RCLike.mul_conj, ← RCLike.ofReal_pow]
        push_cast
        rfl
    _ = (((n + 1 : ℝ)⁻¹ * ‖x n‖ ^ 2 : ℝ) : 𝕜) := by
        rw [← RCLike.ofReal_mul]

private lemma summable_invSucc_mul_norm_sq {𝕜 : Type*} [RCLike 𝕜] (x : lp (fun _ : ℕ ↦ 𝕜) 2) :
    Summable fun n : ℕ ↦ (n + 1 : ℝ)⁻¹ * ‖x n‖ ^ 2 := by
  have hx_sum : Summable fun n : ℕ ↦ ‖x n‖ ^ 2 := by
    simpa [Real.rpow_two] using (lp.memℓp x).summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
  refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_) hx_sum
  have hinv_le : (n + 1 : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith : (1 : ℝ) ≤ n + 1)
  nlinarith [sq_nonneg ‖x n‖]

/-- Every element of `(invSuccDiagLp (𝕜 := 𝕜)).numericalRange` has strictly positive real part. -/
theorem re_pos_of_mem_numericalRange_invSuccDiagLp {𝕜 : Type*} [RCLike 𝕜] {z : 𝕜}
    (hz : z ∈ (invSuccDiagLp (𝕜 := 𝕜)).numericalRange) : 0 < RCLike.re z := by
  obtain ⟨x, hx, rfl⟩ := mem_numericalRange_iff.mp hz
  have hs := summable_invSucc_mul_norm_sq x
  have hsum_re : RCLike.re ⟪x, invSuccDiagLp x⟫_𝕜 = ∑' n : ℕ, (n + 1 : ℝ)⁻¹ * ‖x n‖ ^ 2 := by
    rw [inner_invSuccDiagLp_self]
    have hsum_K : HasSum (fun n : ℕ ↦ (((n + 1 : ℝ)⁻¹ * ‖x n‖ ^ 2 : ℝ) : 𝕜))
        (((∑' n : ℕ, (n + 1 : ℝ)⁻¹ * ‖x n‖ ^ 2 : ℝ) : 𝕜)) := by
      simpa [RCLike.real_smul_eq_coe_mul] using
        (ContinuousLinearMap.toSpanSingleton ℝ (1 : 𝕜)).hasSum hs.hasSum
    rw [hsum_K.tsum_eq, RCLike.ofReal_re]
  rw [hsum_re]
  have hnn : 0 ≤ ∑' n : ℕ, (n + 1 : ℝ)⁻¹ * ‖x n‖ ^ 2 := tsum_nonneg fun _ ↦ by positivity
  refine lt_of_le_of_ne hnn (Ne.symm fun h0 ↦ ?_)
  have hall : ∀ n : ℕ, (n + 1 : ℝ)⁻¹ * ‖x n‖ ^ 2 = 0 := fun n ↦
    le_antisymm (h0 ▸ Summable.le_tsum hs n fun _ _ ↦ by positivity) (by positivity)
  have hx0 : x = 0 := lp.ext (funext fun n ↦ by
    have hterm := hall n
    have hpos : (0 : ℝ) < (n + 1 : ℝ)⁻¹ := by positivity
    rw [mul_eq_zero] at hterm
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (hterm.resolve_left hpos.ne')))
  rw [hx0, norm_zero] at hx
  exact zero_ne_one hx

/-- `0` does not lie in `(invSuccDiagLp (𝕜 := 𝕜)).numericalRange`. -/
theorem zero_notMem_numericalRange_invSuccDiagLp {𝕜 : Type*} [RCLike 𝕜] :
    (0 : 𝕜) ∉ (invSuccDiagLp (𝕜 := 𝕜)).numericalRange := fun h0 ↦ by
  have hp := re_pos_of_mem_numericalRange_invSuccDiagLp h0
  simp at hp

/-- `0` lies in the closure of `(invSuccDiagLp (𝕜 := 𝕜)).numericalRange`. -/
theorem zero_mem_closure_numericalRange_invSuccDiagLp {𝕜 : Type*} [RCLike 𝕜] :
    (0 : 𝕜) ∈ closure (invSuccDiagLp (𝕜 := 𝕜)).numericalRange :=
  zero_mem_closure_numericalRange_of_isCompactOperator
    not_finiteDimensional_lp_two_rclike isCompactOperator_invSuccDiagLp

/-- Positive witness for Lumer's theorem: `invSuccDiagLp` is a compact operator on `ℓ²(ℕ, 𝕜)` whose
numerical range is not closed. -/
theorem not_isClosed_numericalRange_invSuccDiagLp {𝕜 : Type*} [RCLike 𝕜] :
    ¬ IsClosed (invSuccDiagLp (𝕜 := 𝕜)).numericalRange :=
  not_isClosed_numericalRange_of_isCompactOperator
    not_finiteDimensional_lp_two_rclike isCompactOperator_invSuccDiagLp
    zero_notMem_numericalRange_invSuccDiagLp

/-- Exact numerical range of `invSuccDiagLp` over `ℂ`:
`(invSuccDiagLp (𝕜 := ℂ)).numericalRange = ((↑) : ℝ → ℂ) '' Set.Ioc 0 1`. -/
theorem numericalRange_invSuccDiagLp_complex :
    (invSuccDiagLp (𝕜 := ℂ)).numericalRange = ((↑) : ℝ → ℂ) '' Set.Ioc 0 1 := by
  ext z
  simp only [Set.mem_image, Set.mem_Ioc]
  constructor
  · intro hz
    have hz_pos : 0 < z.re := re_pos_of_mem_numericalRange_invSuccDiagLp hz
    have hz_im : z.im = 0 :=
      (isSelfAdjoint_iff_im_eq_zero_on_numericalRange _).mp isSelfAdjoint_invSuccDiagLp z hz
    have hz_le : z.re ≤ 1 := by
      obtain ⟨x, hx, rfl⟩ := mem_numericalRange_iff.mp hz
      have hnorm_le : ‖invSuccDiagLp (𝕜 := ℂ) x‖ ≤ 1 := by
        have h1 : ‖invSuccDiagLp (𝕜 := ℂ)‖ ≤ 1 := by
          let d : lp (fun _ : ℕ ↦ ℂ) ∞ := lp.ofAntitone ℂ antitone_inv_succ_nnreal_lumer
          have heq : invSuccDiagLp (𝕜 := ℂ) = lp.diagonalCLM (p := 2) d := by
            ext u n; simp [invSuccDiagLp_apply, d]
          rw [heq, lp.norm_diagonalCLM]
          refine lp.norm_le_of_forall_le zero_le_one fun n ↦ ?_
          rw [lp.norm_ofAntitone_apply]
          exact inv_le_one_of_one_le₀ (by linarith : (1 : ℝ) ≤ n + 1)
        calc ‖invSuccDiagLp (𝕜 := ℂ) x‖ ≤ ‖invSuccDiagLp (𝕜 := ℂ)‖ * ‖x‖ :=
              (invSuccDiagLp (𝕜 := ℂ)).le_opNorm x
          _ ≤ 1 * 1 := mul_le_mul h1 hx.le (norm_nonneg x) zero_le_one
          _ = 1 := one_mul 1
      have hre_norm : (⟪x, invSuccDiagLp (𝕜 := ℂ) x⟫_ℂ).re ≤ ‖⟪x, invSuccDiagLp (𝕜 := ℂ) x⟫_ℂ‖ :=
        Complex.re_le_norm _
      have hcs : ‖⟪x, invSuccDiagLp (𝕜 := ℂ) x⟫_ℂ‖ ≤ ‖x‖ * ‖invSuccDiagLp (𝕜 := ℂ) x‖ :=
        norm_inner_le_norm _ _
      rw [hx, one_mul] at hcs
      linarith
    exact ⟨z.re, ⟨hz_pos, hz_le⟩, Complex.ext rfl hz_im.symm⟩
  · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
    have hmem_single : ∀ n : ℕ, (((n + 1 : ℝ)⁻¹ : ℝ) : ℂ) ∈
        (invSuccDiagLp (𝕜 := ℂ)).numericalRange := fun n ↦ by
      refine mem_numericalRange_iff.mpr ⟨lp.single 2 n (1 : ℂ), ?_, ?_⟩
      · simp [lp.norm_single]
      · rw [inner_invSuccDiagLp_self, tsum_eq_single n]
        · simp
        · intro m hm
          rw [lp.single_apply_ne 2 n 1 hm]
          simp
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt ht0
    have hn_le : (n + 1 : ℝ)⁻¹ ≤ t := by
      rw [one_div] at hn
      exact hn.le
    have h0_mem : (1 : ℂ) ∈ (invSuccDiagLp (𝕜 := ℂ)).numericalRange := by
      simpa using hmem_single 0
    have hn_mem : (((n + 1 : ℝ)⁻¹ : ℝ) : ℂ) ∈ (invSuccDiagLp (𝕜 := ℂ)).numericalRange :=
      hmem_single n
    rcases lt_or_eq_of_le hn_le with hlt | rfl
    · set a : ℝ := (n + 1 : ℝ)⁻¹
      have hden : 0 < 1 - a := by linarith
      set θ : ℝ := (t - a) / (1 - a)
      have hθ0 : 0 ≤ θ := div_nonneg (by linarith) hden.le
      have hθ1 : θ ≤ 1 := (div_le_one hden).mpr (by linarith)
      have hcomb : (1 - θ) • (a : ℂ) + θ • (1 : ℂ) = (t : ℂ) := by
        apply Complex.ext
        · simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, sub_zero, Complex.one_re]
          have h1a : 1 - a ≠ 0 := hden.ne'
          simp only [θ]
          field_simp [h1a]
          ring
        · simp [Complex.real_smul]
      rw [← hcomb]
      exact (invSuccDiagLp (𝕜 := ℂ)).convex_numericalRange hn_mem h0_mem (by linarith) hθ0
        (by linarith)
    · exact hn_mem

/-- Exact closure of the numerical range of `invSuccDiagLp` over `ℂ`:
`closure (invSuccDiagLp (𝕜 := ℂ)).numericalRange = ((↑) : ℝ → ℂ) '' Set.Icc 0 1`. -/
theorem closure_numericalRange_invSuccDiagLp_complex :
    closure (invSuccDiagLp (𝕜 := ℂ)).numericalRange = ((↑) : ℝ → ℂ) '' Set.Icc 0 1 := by
  rw [numericalRange_invSuccDiagLp_complex]
  have himg : closure (((↑) : ℝ → ℂ) '' Set.Ioc (0 : ℝ) 1) =
      ((↑) : ℝ → ℂ) '' Set.Icc (0 : ℝ) 1 := by
    refine le_antisymm ?_ ?_
    · refine closure_minimal (Set.image_mono Set.Ioc_subset_Icc_self) ?_
      exact (isCompact_Icc.image Complex.continuous_ofReal).isClosed
    · rintro _ ⟨t, ⟨ht0, ht1⟩, rfl⟩
      have ht_cl : t ∈ closure (Set.Ioc (0 : ℝ) 1) := by
        rw [closure_Ioc zero_ne_one]
        exact ⟨ht0, ht1⟩
      exact image_closure_subset_closure_image Complex.continuous_ofReal ⟨t, ht_cl, rfl⟩
  exact himg

end CompactWitness

section LumerWitnesses

/-- Coordinatewise complex conjugation as an antiunitary involution on
`EuclideanSpace ℂ (Fin 2)`. -/
noncomputable def conjFinTwoEquiv :
    EuclideanSpace ℂ (Fin 2) ≃ₗᵢ⋆[ℂ] EuclideanSpace ℂ (Fin 2) where
  toFun x := WithLp.toLp 2 (fun i ↦ conj (x.ofLp i))
  invFun x := WithLp.toLp 2 (fun i ↦ conj (x.ofLp i))
  map_add' x y := by ext i; simp
  map_smul' c x := by ext i; simp
  left_inv x := by ext i; simp
  right_inv x := by ext i; simp
  norm_map' x := by
    change ‖WithLp.toLp 2 (fun i ↦ conj (x.ofLp i))‖ = ‖x‖
    simp only [PiLp.norm_eq_of_L2, RCLike.norm_conj]

lemma conjFinTwoEquiv_def (x : EuclideanSpace ℂ (Fin 2)) :
    conjFinTwoEquiv x = WithLp.toLp 2 (fun i ↦ conj (x.ofLp i)) := rfl

@[simp, grind =] lemma conjFinTwoEquiv_apply (x : EuclideanSpace ℂ (Fin 2)) (i : Fin 2) :
    (conjFinTwoEquiv x).ofLp i = conj (x.ofLp i) := rfl

@[simp, grind =] lemma conjFinTwoEquiv_symm : conjFinTwoEquiv.symm = conjFinTwoEquiv := rfl

@[simp] lemma conjFinTwoEquiv_apply_apply (x : EuclideanSpace ℂ (Fin 2)) :
    conjFinTwoEquiv (conjFinTwoEquiv x) = x := by
  ext i; simp

/-- The matrix transpose on `EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)`, realized
as `A ↦ J ∘ A† ∘ J` via coordinatewise conjugation `J`: a unital `ℂ`-linear isometry that is not
an algebra homomorphism. -/
noncomputable def transposeCLMFinTwo :
    (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) →ₗ[ℂ]
      (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) where
  toFun A := (conjFinTwoEquiv : EuclideanSpace ℂ (Fin 2) →L⋆[ℂ] EuclideanSpace ℂ (Fin 2)).comp
    (A.adjoint.comp (conjFinTwoEquiv : EuclideanSpace ℂ (Fin 2) →L⋆[ℂ] EuclideanSpace ℂ (Fin 2)))
  map_add' A B := by
    ext x i
    simp [map_add]
  map_smul' c A := by
    ext x i
    simp [map_smulₛₗ]

lemma transposeCLMFinTwo_def
    (A : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) :
    transposeCLMFinTwo A =
      (conjFinTwoEquiv : EuclideanSpace ℂ (Fin 2) →L⋆[ℂ] EuclideanSpace ℂ (Fin 2)).comp
        (A.adjoint.comp
          (conjFinTwoEquiv : EuclideanSpace ℂ (Fin 2) →L⋆[ℂ] EuclideanSpace ℂ (Fin 2))) := rfl

@[simp, grind =] lemma transposeCLMFinTwo_apply
    (A : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
    (x : EuclideanSpace ℂ (Fin 2)) :
    transposeCLMFinTwo A x = conjFinTwoEquiv (A.adjoint (conjFinTwoEquiv x)) := rfl

@[simp] theorem transposeCLMFinTwo_one : transposeCLMFinTwo 1 = 1 := by
  ext x i
  simp [adjoint_one]

/-- Matrix transpose `transposeCLMFinTwo` is an operator-norm isometry. -/
theorem norm_transposeCLMFinTwo
    (A : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) :
    ‖transposeCLMFinTwo A‖ = ‖A‖ := by
  have hadj : ‖A.adjoint‖ = ‖A‖ := LinearIsometryEquiv.norm_map _ A
  refine le_antisymm ?_ ?_
  · refine opNorm_le_bound _ (norm_nonneg A) fun x ↦ ?_
    rw [transposeCLMFinTwo_apply, conjFinTwoEquiv.norm_map]
    calc ‖A.adjoint (conjFinTwoEquiv x)‖
        ≤ ‖A.adjoint‖ * ‖conjFinTwoEquiv x‖ := A.adjoint.le_opNorm _
      _ = ‖A‖ * ‖x‖ := by rw [hadj, conjFinTwoEquiv.norm_map]
  · rw [← hadj]
    refine opNorm_le_bound _ (norm_nonneg (transposeCLMFinTwo A)) fun x ↦ ?_
    have hnorm : ‖A.adjoint x‖ = ‖transposeCLMFinTwo A (conjFinTwoEquiv x)‖ := by
      rw [transposeCLMFinTwo_apply, conjFinTwoEquiv.norm_map, conjFinTwoEquiv_apply_apply]
    rw [hnorm]
    calc ‖transposeCLMFinTwo A (conjFinTwoEquiv x)‖
        ≤ ‖transposeCLMFinTwo A‖ * ‖conjFinTwoEquiv x‖ := (transposeCLMFinTwo A).le_opNorm _
      _ = ‖transposeCLMFinTwo A‖ * ‖x‖ := by rw [conjFinTwoEquiv.norm_map]

/-- `transposeCLMFinTwo` is not multiplicative (`¬ ∀ A B, transposeCLMFinTwo (A * B) = ...`),
showing that Lumer's theorem applies to non-multiplicative unital linear isometries. -/
theorem not_mul_transposeCLMFinTwo :
    ∃ A B : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2),
      transposeCLMFinTwo (A * B) ≠ transposeCLMFinTwo A * transposeCLMFinTwo B := by
  let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 1
  let A : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
    InnerProductSpace.rankOne ℂ e₀ e₁
  let B : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
    InnerProductSpace.rankOne ℂ e₁ e₁
  refine ⟨A, B, fun h ↦ ?_⟩
  have h1 := congrArg (fun T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) ↦
    (T e₀).ofLp 1) h
  have horth := EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := Fin 2)
  have h10 : ⟪e₁, e₀⟫_ℂ = 0 := horth.2 (by decide)
  have h00 : ⟪e₀, e₀⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, horth.1 0, RCLike.ofReal_one, one_pow]
  have he₁ : ‖e₁‖ = 1 := horth.1 1
  have hAB : A * B = A := by
    ext x i
    simp [A, B, mul_def, InnerProductSpace.rankOne_apply, he₁]
  have hce₀ : conjFinTwoEquiv e₀ = e₀ := by
    ext i; fin_cases i <;> simp [e₀]
  have hL : (transposeCLMFinTwo (A * B) e₀).ofLp 1 = 1 := by
    rw [hAB, transposeCLMFinTwo_apply]
    simp only [A, InnerProductSpace.adjoint_rankOne, InnerProductSpace.rankOne_apply]
    rw [hce₀, h00, one_smul]
    simp [e₁]
  have hR : ((transposeCLMFinTwo A * transposeCLMFinTwo B) e₀).ofLp 1 = 0 := by
    simp [mul_def, comp_apply, transposeCLMFinTwo_apply, B, InnerProductSpace.rankOne_apply,
      hce₀, h10]
  rw [hL, hR] at h1
  exact one_ne_zero h1

/-- Positive Lumer witness: matrix transpose `transposeCLMFinTwo` preserves every numerical range
and numerical radius on `EuclideanSpace ℂ (Fin 2)` (in particular on `jordanShiftFinTwo`). -/
theorem numericalRange_transposeCLMFinTwo
    (A : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) :
    (transposeCLMFinTwo A).numericalRange = A.numericalRange :=
  numericalRange_map_eq_of_map_one_of_norm_eq transposeCLMFinTwo
    transposeCLMFinTwo_one norm_transposeCLMFinTwo A

/-- Positive Lumer witness: the transpose of `jordanShiftFinTwo` has numerical radius `1 / 2`. -/
theorem numericalRadius_transposeCLMFinTwo_jordanShift :
    (transposeCLMFinTwo jordanShiftFinTwo).numericalRadius = 1 / 2 := by
  rw [numericalRadius_map_eq_of_map_one_of_norm_eq transposeCLMFinTwo
    transposeCLMFinTwo_one norm_transposeCLMFinTwo, numericalRadius_jordanShiftFinTwo]

/-- Diagonal duplication `A ↦ (x₀, x₁) ↦ (A x₀, A x₁)` as a unital `ℂ`-algebra homomorphism from
`H →L[ℂ] H` into `(PiLp 2 fun _ : Fin 2 ↦ H) →L[ℂ] (PiLp 2 fun _ : Fin 2 ↦ H)`. -/
noncomputable def diagPiTwoAlgHom (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] :
    (H →L[ℂ] H) →ₐ[ℂ] (PiLp 2 (fun _ : Fin 2 ↦ H) →L[ℂ] PiLp 2 (fun _ : Fin 2 ↦ H)) where
  toFun A := LinearMap.mkContinuous
    { toFun := fun x ↦ WithLp.toLp 2 (fun i ↦ A (x.ofLp i))
      map_add' := fun x y ↦ by ext i; simp
      map_smul' := fun c x ↦ by ext i; simp }
    ‖A‖
    fun x ↦ by
      refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg A) (norm_nonneg x))).mp ?_
      rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (A.le_opNorm _) 2
  map_one' := by ext x i; rfl
  map_mul' A B := by ext x i; rfl
  map_zero' := by ext x i; rfl
  map_add' A B := by ext x i; rfl
  commutes' c := by ext x i; rfl

lemma diagPiTwoAlgHom_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A : H →L[ℂ] H) (x : PiLp 2 (fun _ : Fin 2 ↦ H)) :
    diagPiTwoAlgHom H A x = WithLp.toLp 2 (fun i ↦ A (x.ofLp i)) := rfl

@[simp, grind =] lemma diagPiTwoAlgHom_apply {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (A : H →L[ℂ] H) (x : PiLp 2 (fun _ : Fin 2 ↦ H)) (i : Fin 2) :
    (diagPiTwoAlgHom H A x).ofLp i = A (x.ofLp i) := rfl

/-- `diagPiTwoAlgHom H` is an isometry: `‖diagPiTwoAlgHom H A‖ = ‖A‖`. -/
theorem norm_diagPiTwoAlgHom {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A : H →L[ℂ] H) : ‖diagPiTwoAlgHom H A‖ = ‖A‖ := by
  refine le_antisymm ?_ ?_
  · refine opNorm_le_bound _ (norm_nonneg A) fun x ↦ ?_
    refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg A) (norm_nonneg x))).mp ?_
    rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [diagPiTwoAlgHom_apply, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (A.le_opNorm _) 2
  · refine opNorm_le_bound _ (norm_nonneg (diagPiTwoAlgHom H A)) fun v ↦ ?_
    let x : PiLp 2 (fun _ : Fin 2 ↦ H) := WithLp.toLp 2 (fun i ↦ if i = 0 then v else 0)
    have hx_norm : ‖x‖ = ‖v‖ := by
      have hsq : ‖x‖ ^ 2 = ‖v‖ ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2]
        simp [x, Fin.sum_univ_two]
      exact (sq_eq_sq₀ (norm_nonneg x) (norm_nonneg v)).mp hsq
    have hAx_norm : ‖diagPiTwoAlgHom H A x‖ = ‖A v‖ := by
      have hsq : ‖diagPiTwoAlgHom H A x‖ ^ 2 = ‖A v‖ ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2]
        simp [x, Fin.sum_univ_two]
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
    rw [← hAx_norm, ← hx_norm]
    exact (diagPiTwoAlgHom H A).le_opNorm x

/-- On a nontrivial space `H`, `diagPiTwoAlgHom H` is not surjective. -/
theorem not_surjective_diagPiTwoAlgHom {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [Nontrivial H] :
    ¬ Function.Surjective (diagPiTwoAlgHom H) := by
  intro hsurj
  let P₀ : PiLp 2 (fun _ : Fin 2 ↦ H) →L[ℂ] PiLp 2 (fun _ : Fin 2 ↦ H) :=
    LinearMap.mkContinuous
      { toFun := fun x ↦ WithLp.toLp 2 (fun i ↦ if i = 0 then x.ofLp 0 else 0)
        map_add' := fun x y ↦ by ext i; fin_cases i <;> simp
        map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp }
      1
      fun x ↦ by
        rw [one_mul]
        refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
        rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Fin.sum_univ_two]
        simp
  obtain ⟨A, hA⟩ := hsurj P₀
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  let x₀ : PiLp 2 (fun _ : Fin 2 ↦ H) := WithLp.toLp 2 (fun i ↦ if i = 0 then v else 0)
  let x₁ : PiLp 2 (fun _ : Fin 2 ↦ H) := WithLp.toLp 2 (fun i ↦ if i = 1 then v else 0)
  have h0 : A v = v := by
    have h := congrArg (fun T : PiLp 2 (fun _ : Fin 2 ↦ H) →L[ℂ] PiLp 2 (fun _ : Fin 2 ↦ H) ↦
      (T x₀).ofLp 0) hA
    simpa [P₀, x₀] using h
  have h1 : A v = 0 := by
    have h := congrArg (fun T : PiLp 2 (fun _ : Fin 2 ↦ H) →L[ℂ] PiLp 2 (fun _ : Fin 2 ↦ H) ↦
      (T x₁).ofLp 1) hA
    simpa [P₀, x₁] using h
  exact hv (h0.symm.trans h1)

/-- Positive witness of a non-surjective unital isometric `ℂ`-algebra homomorphism preserving
polynomial numerical ranges and radii across distinct Hilbert spaces `H` and
`PiLp 2 (fun _ : Fin 2 ↦ H)`. -/
theorem closure_numericalRange_diagPiTwoAlgHom_aeval {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [Nontrivial H] (A : H →L[ℂ] H) (p : ℂ[X]) :
    closure (Polynomial.aeval (diagPiTwoAlgHom H A) p).numericalRange =
      closure (Polynomial.aeval A p).numericalRange :=
  closure_numericalRange_aeval_eq_of_algHom (diagPiTwoAlgHom H) norm_diagPiTwoAlgHom A p

/-- Sharpness witness for `Φ 1 = 1`: on `EuclideanSpace ℂ (Fin 2)`, the negation map
`A ↦ -A` is a surjective `ℂ`-linear isometry preserving `numericalRadius`,
yet `Φ 1 ≠ 1` and `(Φ 1).supRe < (1).supRe` with disjoint numerical ranges. -/
theorem exists_linearIsometryEquiv_not_map_one_not_numericalRange_eq_finTwo :
    ∃ Φ : (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) ≃ₗᵢ[ℂ]
        (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)),
      Φ 1 ≠ 1 ∧
      (∀ A, (Φ A).numericalRadius = A.numericalRadius) ∧
      (Φ 1).supRe ≠ (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)).supRe ∧
      closure (Φ 1).numericalRange ≠
        closure (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)).numericalRange := by
  let Φ : (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) ≃ₗᵢ[ℂ]
      (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) :=
    { toFun := fun A ↦ -A
      invFun := fun A ↦ -A
      map_add' := neg_add
      map_smul' := fun c A ↦ by simp
      left_inv := neg_neg
      right_inv := neg_neg
      norm_map' := norm_neg }
  refine ⟨Φ, ?_, ?_, ?_, ?_⟩
  · intro h
    have h0 := congrArg (fun T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) ↦
      (T (EuclideanSpace.single 0 1)).ofLp 0) h
    simp [Φ] at h0
    norm_num at h0
  · intro A
    change (-A).numericalRadius = A.numericalRadius
    exact numericalRadius_neg A
  · change (-1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)).supRe ≠
      (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)).supRe
    have hL : (-1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)).supRe = -1 := by
      have heq : (-1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) =
          0 + (-1 : ℂ) • 1 := by simp
      rw [heq, supRe_add_smul_one]
      have h0 : (0 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)).supRe = 0 := by
        simp [supRe_def, numericalRange_zero]
      rw [h0]
      norm_num
    have hR : (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)).supRe = 1 := by
      have heq : (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) =
          0 + (1 : ℂ) • 1 := by simp
      rw [heq, supRe_add_smul_one]
      have h0 : (0 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)).supRe = 0 := by
        simp [supRe_def, numericalRange_zero]
      rw [h0]
      norm_num
    rw [hL, hR]
    norm_num
  · change closure (-1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)).numericalRange ≠
      closure (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)).numericalRange
    rw [numericalRange_neg, numericalRange_one]
    intro h
    have hmem : (-1 : ℂ) ∈ closure ({(1 : ℂ)} : Set ℂ) := by
      rw [← h]
      exact subset_closure (by simp)
    rw [isClosed_singleton.closure_eq, Set.mem_singleton_iff] at hmem
    norm_num at hmem

/-- Sharpness witness for contractivity `‖Φ A‖ ≤ ‖A‖`: on `EuclideanSpace ℂ (Fin 2)`,
non-unitary similarity conjugation `A ↦ S ∘L A ∘L S⁻¹` by `diag(2, 1)` is a unital `ℂ`-algebra
automorphism (`Φ 1 = 1`), yet violates `‖Φ A‖ ≤ ‖A‖`, `closure (Φ A).numericalRange ⊆ closure
A.numericalRange`, and `(Φ A).numericalRadius ≤ A.numericalRadius` at `A = jordanShiftFinTwo`. -/
theorem exists_algEquiv_not_norm_le_not_closure_numericalRange_subset_finTwo :
    ∃ (Φ : (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) ≃ₐ[ℂ]
        (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)))
      (A : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)),
      ¬ ‖Φ A‖ ≤ ‖A‖ ∧
      ¬ closure (Φ A).numericalRange ⊆ closure A.numericalRange ∧
      ¬ (Φ A).numericalRadius ≤ A.numericalRadius := by
  let S_clm : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
    LinearMap.mkContinuous
      { toFun := fun x ↦ WithLp.toLp 2 (fun i ↦ if i = 0 then (2 : ℂ) * x.ofLp 0 else x.ofLp 1)
        map_add' := fun x y ↦ by ext i; fin_cases i <;> simp [mul_add]
        map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp; ring }
      2
      fun x ↦ by
        refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg zero_le_two (norm_nonneg _))).mp ?_
        rw [mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two,
          Fin.sum_univ_two]
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp]
        have h1 : ¬((1 : Fin 2) = 0) := by decide
        simp only [↓reduceIte, h1, norm_mul, Complex.norm_ofNat]
        nlinarith [sq_nonneg ‖x.ofLp 0‖, sq_nonneg ‖x.ofLp 1‖]
  let S_inv_clm : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
    LinearMap.mkContinuous
      { toFun := fun x ↦ WithLp.toLp 2 (fun i ↦ if i = 0 then (2 : ℂ)⁻¹ * x.ofLp 0 else x.ofLp 1)
        map_add' := fun x y ↦ by ext i; fin_cases i <;> simp [mul_add]
        map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp; ring }
      1
      fun x ↦ by
        rw [one_mul]
        refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
        rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Fin.sum_univ_two]
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp]
        have h1 : ¬((1 : Fin 2) = 0) := by decide
        simp only [↓reduceIte, h1, norm_mul, norm_inv, Complex.norm_ofNat]
        nlinarith [sq_nonneg ‖x.ofLp 0‖, sq_nonneg ‖x.ofLp 1‖]
  let S : EuclideanSpace ℂ (Fin 2) ≃L[ℂ] EuclideanSpace ℂ (Fin 2) :=
    { toFun := S_clm
      invFun := S_inv_clm
      map_add' := S_clm.map_add
      map_smul' := S_clm.map_smul
      left_inv := fun x ↦ by ext i; fin_cases i <;> simp [S_clm, S_inv_clm]
      right_inv := fun x ↦ by ext i; fin_cases i <;> simp [S_clm, S_inv_clm]
      continuous_toFun := S_clm.continuous
      continuous_invFun := S_inv_clm.continuous }
  let Φ : (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) ≃ₐ[ℂ]
      (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) :=
    { toFun := fun A ↦ (S : _ →L[ℂ] _) ∘L A ∘L (S.symm : _ →L[ℂ] _)
      invFun := fun B ↦ (S.symm : _ →L[ℂ] _) ∘L B ∘L (S : _ →L[ℂ] _)
      left_inv := fun A ↦ by ext x i; simp
      right_inv := fun B ↦ by ext x i; simp
      map_mul' := fun A B ↦ by ext x i; simp [mul_def]
      map_add' := fun A B ↦ by ext x i; simp
      map_smul' := fun c A ↦ by ext x i; simp }
  let J : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) := jordanShiftFinTwo
  have hΦJ : Φ J = (2 : ℂ) • J := by
    let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
    let e₁ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 1
    have hinner1 : ∀ y : EuclideanSpace ℂ (Fin 2), ⟪e₁, y⟫_ℂ = y.ofLp 1 := fun y ↦ by
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      simp [e₁]
    have hS0 : S e₀ = (2 : ℂ) • e₀ := by
      ext k; fin_cases k <;> simp [S, S_clm, e₀]
    ext x i
    have hSy : (S.symm x).ofLp 1 = x.ofLp 1 := by
      change (S_inv_clm x).ofLp 1 = x.ofLp 1
      simp [S_inv_clm]
    simp only [Φ, AlgEquiv.coe_mk, Equiv.coe_fn_mk, comp_apply, ContinuousLinearEquiv.coe_coe,
      smul_apply]
    change (S (J (S.symm x))).ofLp i = ((2 : ℂ) • J x).ofLp i
    rw [show J (S.symm x) = ⟪e₁, S.symm x⟫_ℂ • e₀ by
      simp [J, jordanShiftFinTwo_def, InnerProductSpace.rankOne_apply, e₀, e₁]]
    rw [show J x = ⟪e₁, x⟫_ℂ • e₀ by
      simp [J, jordanShiftFinTwo_def, InnerProductSpace.rankOne_apply, e₀, e₁]]
    rw [map_smul, hS0, hinner1, hinner1, hSy, smul_smul, smul_smul, mul_comm]
  have hnorm_J : ‖J‖ = 1 := norm_jordanShiftFinTwo
  have hrad_J : J.numericalRadius = 1 / 2 := numericalRadius_jordanShiftFinTwo
  have hrad_ΦJ : (Φ J).numericalRadius = 1 := by
    rw [hΦJ, numericalRadius_smul, hrad_J]
    norm_num
  have hnorm_ΦJ : ‖Φ J‖ = 2 := by
    rw [hΦJ, norm_smul, hnorm_J]
    norm_num
  refine ⟨Φ, J, ?_, ?_, ?_⟩
  · rw [hnorm_ΦJ, hnorm_J]; norm_num
  · intro hsub
    have hrad := numericalRadius_le_of_closure_numericalRange_subset hsub
    linarith
  · linarith

end LumerWitnesses

end ContinuousLinearMap
