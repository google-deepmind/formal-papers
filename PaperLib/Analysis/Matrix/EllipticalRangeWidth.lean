module

public import PaperLib.Analysis.Matrix.NumericalRangeWidth
public import PaperLib.Analysis.Matrix.NumericalRangeTwo
public import PaperLib.Analysis.Matrix.SchurTriangular

/-!
# Elliptical Width Bounds and Dimension-Two Numerical Range Geometry

This module establishes the dimension-two real inner-product ellipse-minimizer characterization
`InnerProductSpace.exists_sphere_minimizer_complexWidth_eq_complexIndiameter`, the exact
coincidence $\omega(Y) = \delta(Y)$ of numerical-range width and indiameter for $2 \times 2$
complex matrices (on `Fin 2` and arbitrary two-element index types) and bounded operators on
two-dimensional complex inner product spaces, the explicit inradius formula
$\varepsilon\begin{pmatrix} \tau & y \\ x & \tau \end{pmatrix} = \frac{1}{2}||x| - |y||$,
the contraction inequality $\delta(T) \le \|T\|$ in dimension two, and the scalar-perturbation
bounds $\delta(T_{\mathcal{S}}) \le \|T - \lambda I\|$,
$\delta(T_{\mathcal{S}}) \le \mathrm{dist}(T, \mathbb{C} I)$ (for two-dimensional Hilbert
subspaces $\mathcal{S}$), as well as $\delta_2(X) \le \|X - \lambda I\|_{2 \to 2}$ and
$\delta_2(X) \le \mathrm{dist}(X, \mathbb{C} I)$ for arbitrary finite square matrices.

## Main declarations

- `InnerProductSpace.exists_sphere_minimizer_complexWidth_eq_complexIndiameter`: unit-sphere
  minimizer orthogonality and exact equality $\omega(L(\overline{B})) = \delta(L(\overline{B}))
  = 2 \|L x_0\|$ for injective real-linear maps $L: E \to \mathbb{C}$ from a two-dimensional
  real inner product space.
- `Matrix.numericalRangeWidth_eq_numericalRangeIndiameter_fin_two`,
  `Matrix.numericalRangeWidth_eq_numericalRangeIndiameter_of_card_eq_two`: equality
  $\omega(Y) = \delta(Y)$ for every $2 \times 2$ complex matrix $Y$.
- `Matrix.numericalRangeInradius_fin_two_const_diag`: exact inradius
  $\varepsilon\begin{pmatrix} \tau & y \\ x & \tau \end{pmatrix} = \frac{1}{2}||x| - |y||$.
- `Matrix.numericalRangeIndiameter_le_l2_opNorm_fin_two`,
  `Matrix.numericalRangeIndiameter_le_l2_opNorm_of_card_eq_two`: contraction bound
  $\delta(Y) \le \|Y\|_{2 \to 2}$ for every $2 \times 2$ complex matrix $Y$.
- `Matrix.ellipticalWidth_le_l2_opNorm_sub_smul_one`, `Matrix.ellipticalWidth_le_infDist_scalar`:
  elliptical width bounds $\delta_2(X) \le \|X - \lambda I\|_{2 \to 2}$ and
  $\delta_2(X) \le \mathrm{dist}(X, \mathbb{C} I)$ for $X \in M_{n \times n}(\mathbb{C})$.
- `ContinuousLinearMap.complexWidth_numericalRange_eq_complexIndiameter`,
  `ContinuousLinearMap.complexIndiameter_numericalRange_le_opNorm`,
  `ContinuousLinearMap.complexIndiameter_compression_le_opNorm_sub_smul_one`,
  `ContinuousLinearMap.complexIndiameter_compression_le_infDist_scalar`: operator-level
  width–indiameter equality, contraction inequality, and two-dimensional compression bounds on
  complex Hilbert spaces.

## Source correspondence

-
  `InnerProductSpace.exists_sphere_minimizer_complexWidth_eq_complexIndiameter`.
-
  `Matrix.numericalRangeWidth_eq_numericalRangeIndiameter_fin_two`,
  `Matrix.numericalRangeWidth_eq_numericalRangeIndiameter_of_card_eq_two`,
  `Matrix.numericalRangeInradius_fin_two_const_diag`,
  `Matrix.numericalRangeIndiameter_le_l2_opNorm_fin_two`,
  `Matrix.numericalRangeIndiameter_le_l2_opNorm_of_card_eq_two`,
  `Matrix.ellipticalWidth_le_l2_opNorm_sub_smul_one`,
  `Matrix.ellipticalWidth_le_infDist_scalar`.
-
  `ContinuousLinearMap.complexWidth_numericalRange_eq_complexIndiameter`,
  `ContinuousLinearMap.complexIndiameter_numericalRange_le_opNorm`,
  `ContinuousLinearMap.complexIndiameter_compression_le_opNorm_sub_smul_one`,
  `ContinuousLinearMap.complexIndiameter_compression_le_infDist_scalar`.

## References

* Jean-Christophe Bourin, Eun-Young Lee, *Eigenvalue inequalities for positive block matrices
  with the inradius of the numerical range*, arXiv:2111.15180 (2021) (source licensed under CC
  BY 4.0).
-/

public section

noncomputable section

open Set
open scoped Matrix.Norms.L2Operator InnerProductSpace ComplexOrder

/-! ### Dimension-Two Real Inner Product Space Ellipse Geometry -/

namespace InnerProductSpace

/-- For an injective `ℝ`-linear map `L : E →ₗ[ℝ] ℂ` from a two-dimensional real inner product
space `E`, there exists a unit-sphere minimizer `x₀` of `‖L ·‖` satisfying the orthogonality
identity `⟪L x₀, L y⟫_ℝ = ‖L x₀‖ ^ 2 * ⟪x₀, y⟫_ℝ` for all `y : E`, and the elliptical disk
`L '' Metric.closedBall 0 1` has both width and indiameter equal to `2 * ‖L x₀‖`. -/
theorem exists_sphere_minimizer_complexWidth_eq_complexIndiameter
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (hE : Module.finrank ℝ E = 2) (L : E →ₗ[ℝ] ℂ) (hL_inj : Function.Injective L) :
    ∃ x₀ : E,
      ‖x₀‖ = 1 ∧
      (∀ x : E, ‖x‖ = 1 → ‖L x₀‖ ≤ ‖L x‖) ∧
      (∀ y : E, ⟪L x₀, L y⟫_ℝ = ‖L x₀‖ ^ 2 * ⟪x₀, y⟫_ℝ) ∧
      Set.complexWidth (L '' Metric.closedBall 0 1) = 2 * ‖L x₀‖ ∧
      Set.complexIndiameter (L '' Metric.closedBall 0 1) = 2 * ‖L x₀‖ := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by omega)
  have hfinC : Module.finrank ℝ ℂ = 2 := by
    simpa using Module.finrank_eq_card_basis Complex.basisOneI
  have hL_bij : Function.Bijective L :=
    ⟨hL_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by rw [hE, hfinC])).mp
      hL_inj⟩
  let eL : E ≃ₗ[ℝ] ℂ := LinearEquiv.ofBijective L hL_bij
  have hS_comp : IsCompact (Metric.sphere (0 : E) 1) := isCompact_sphere 0 1
  have hS_ne : (Metric.sphere (0 : E) 1).Nonempty := by
    let b := stdOrthonormalBasis ℝ E
    let i0 : Fin (Module.finrank ℝ E) := ⟨0, by omega⟩
    exact ⟨b i0, by rw [Metric.mem_sphere, dist_zero_right]; exact b.orthonormal.1 i0⟩
  have hcont : Continuous (fun x : E ↦ ‖L x‖) :=
    continuous_norm.comp L.continuous_of_finiteDimensional
  obtain ⟨x₀, hx₀S, hx₀_min⟩ := hS_comp.exists_isMinOn hS_ne hcont.continuousOn
  have hx₀_norm : ‖x₀‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hx₀S
  have hx₀_ne : x₀ ≠ 0 := fun h0 ↦ by simp [h0] at hx₀_norm
  set r : ℝ := ‖L x₀‖
  have hr_pos : 0 < r := norm_pos_iff.mpr fun h0 ↦ hx₀_ne (hL_inj (h0.trans (map_zero L).symm))
  have hmin_all (x : E) (hx : ‖x‖ = 1) : r ≤ ‖L x‖ :=
    hx₀_min (by simpa [Metric.mem_sphere, dist_zero_right] using hx)
  have hscale_bound (v : E) : r ^ 2 * ‖v‖ ^ 2 ≤ ‖L v‖ ^ 2 := by
    by_cases hv : v = 0
    · simp [hv]
    · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
      have hu : ‖‖v‖⁻¹ • v‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le), inv_mul_cancel₀ hv_pos.ne']
      have hru : r ≤ ‖L (‖v‖⁻¹ • v)‖ := hmin_all _ hu
      rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le)] at hru
      have hmul : r * ‖v‖ ≤ ‖L v‖ := by
        have := mul_le_mul_of_nonneg_right hru hv_pos.le
        rw [mul_comm (‖v‖⁻¹) ‖L v‖, mul_assoc, inv_mul_cancel₀ hv_pos.ne', mul_one] at this
        exact this
      nlinarith [norm_nonneg (L v), mul_nonneg hr_pos.le (norm_nonneg v)]
  have horth (y : E) : ⟪L x₀, L y⟫_ℝ = r ^ 2 * ⟪x₀, y⟫_ℝ := by
    set c : ℝ := ⟪L x₀, L y⟫_ℝ - r ^ 2 * ⟪x₀, y⟫_ℝ
    set A : ℝ := ‖L y‖ ^ 2 - r ^ 2 * ‖y‖ ^ 2
    have hquad (t : ℝ) : 0 ≤ 2 * t * c + t ^ 2 * A := by
      have h1 := hscale_bound (x₀ + t • y)
      rw [map_add, map_smul, norm_add_sq_real, norm_add_sq_real, norm_smul, norm_smul,
        Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, inner_smul_right, inner_smul_right,
        hx₀_norm, one_pow] at h1
      change r ^ 2 * (1 + 2 * (t * ⟪x₀, y⟫_ℝ) + t ^ 2 * ‖y‖ ^ 2) ≤
        r ^ 2 + 2 * (t * ⟪L x₀, L y⟫_ℝ) + t ^ 2 * ‖L y‖ ^ 2 at h1
      dsimp only [c, A]
      linarith
    by_contra hc
    have hc' : c ≠ 0 := sub_ne_zero.mpr hc
    have hden : 0 < |A| + 1 := by positivity
    have hq := hquad (-c / (|A| + 1))
    have hA_le : A ≤ |A| + 1 := (le_abs_self A).trans (by linarith)
    have hsq_nonneg : 0 ≤ (c / (|A| + 1)) ^ 2 := sq_nonneg _
    have hmulA : (c / (|A| + 1)) ^ 2 * A ≤ (c / (|A| + 1)) ^ 2 * (|A| + 1) :=
      mul_le_mul_of_nonneg_left hA_le hsq_nonneg
    have hsimp : 2 * (-c / (|A| + 1)) * c + (-c / (|A| + 1)) ^ 2 * (|A| + 1) =
        -(c ^ 2 / (|A| + 1)) := by
      field_simp [hden.ne']
      ring
    have hc_sq : 0 < c ^ 2 / (|A| + 1) := div_pos (sq_pos_of_ne_zero hc') hden
    nlinarith
  let Λ : Set ℂ := L '' Metric.closedBall 0 1
  have hΛ_ne : Λ.Nonempty := ⟨L 0, 0, Metric.mem_closedBall_self zero_le_one, rfl⟩
  have hΛ_comp : IsCompact Λ := (isCompact_closedBall 0 1).image L.continuous_of_finiteDimensional
  have hΛ_bd : Bornology.IsBounded Λ := hΛ_comp.isBounded
  have hball_sub : Metric.closedBall (0 : ℂ) ((2 * r) / 2) ⊆ Λ := by
    intro z hz
    rw [mul_div_cancel_left₀ _ two_ne_zero, Metric.mem_closedBall, dist_zero_right] at hz
    refine ⟨eL.symm z, ?_, eL.apply_symm_apply z⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq := hscale_bound (eL.symm z)
    change r ^ 2 * ‖eL.symm z‖ ^ 2 ≤ ‖eL (eL.symm z)‖ ^ 2 at hsq
    rw [eL.apply_symm_apply] at hsq
    have hr_sq_pos : 0 < r ^ 2 := sq_pos_of_pos hr_pos
    have hz_sq : ‖z‖ ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (norm_nonneg z) hz 2
    have hnorm_sq : ‖eL.symm z‖ ^ 2 ≤ 1 := by
      nlinarith
    nlinarith [norm_nonneg (eL.symm z)]
  have h_indiam_ge : 2 * r ≤ Set.complexIndiameter Λ :=
    Set.le_complexIndiameter_of_closedBall_subset hΛ_bd (by positivity) hball_sub
  let u : ℂ := L x₀ / (r : ℂ)
  have hu : ‖u‖ = 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr_pos.le, div_self hr_pos.ne']
  have hdir_le : Set.complexDirectionalWidth Λ u ≤ 2 * r := by
    rw [Set.complexDirectionalWidth_of_nonempty_isBounded hΛ_ne hΛ_bd]
    have hbound (y : E) (hy : ‖y‖ ≤ 1) : |(star u * L y).re| ≤ r := by
      have hre : (star u * L y).re = r * ⟪x₀, y⟫_ℝ := by
        have h1 : star u * L y = ((1 / r : ℝ) : ℂ) * (star (L x₀) * L y) := by
          simp only [u, star_div₀, RCLike.star_def, Complex.conj_ofReal]
          push_cast
          ring
        rw [h1, Complex.re_ofReal_mul, RCLike.star_def, Complex.mul_re, Complex.conj_re,
          Complex.conj_im]
        have hinner : (L x₀).re * (L y).re - -(L x₀).im * (L y).im = ⟪L x₀, L y⟫_ℝ := by
          simp [Complex.inner, mul_comm]
        rw [hinner, horth y]
        field_simp [hr_pos.ne']
      rw [hre, abs_mul, abs_of_pos hr_pos]
      have hcs : |⟪x₀, y⟫_ℝ| ≤ 1 := by
        calc |⟪x₀, y⟫_ℝ| ≤ ‖x₀‖ * ‖y‖ := abs_real_inner_le_norm x₀ y
          _ = ‖y‖ := by rw [hx₀_norm, one_mul]
          _ ≤ 1 := hy
      nlinarith
    have hsup : sSup ((fun z : ℂ ↦ (star u * z).re) '' Λ) ≤ r := by
      refine csSup_le (hΛ_ne.image _) ?_
      rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right] at hy
      exact (le_abs_self _).trans (hbound y hy)
    have hinf : -r ≤ sInf ((fun z : ℂ ↦ (star u * z).re) '' Λ) := by
      refine le_csInf (hΛ_ne.image _) ?_
      rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right] at hy
      exact neg_le_of_abs_le (hbound y hy)
    linarith
  have hw_le : Set.complexWidth Λ ≤ 2 * r :=
    (Set.complexWidth_le_complexDirectionalWidth hΛ_ne hΛ_bd hu).trans hdir_le
  have h_indiam_le : Set.complexIndiameter Λ ≤ Set.complexWidth Λ :=
    Set.complexIndiameter_le_complexWidth Λ
  exact ⟨x₀, hx₀_norm, hmin_all, horth, by linarith, by linarith⟩

end InnerProductSpace

namespace Matrix

/-! ### Private Helpers for Dimension-Two Elliptical Geometry -/

private lemma isStarNormal_numericalRangeWidth_eq_zero {Y : Matrix (Fin 2) (Fin 2) ℂ}
    (hY : IsStarNormal Y) : Y.numericalRangeWidth = 0 := by
  by_cases hscal : ∃ c : ℂ, Y = c • (1 : Matrix (Fin 2) (Fin 2) ℂ)
  · obtain ⟨c, rfl⟩ := hscal
    have hrew : c • (1 : Matrix (Fin 2) (Fin 2) ℂ) =
        (0 : ℂ) • (0 : Matrix (Fin 2) (Fin 2) ℂ) + c • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by simp
    rw [hrew, numericalRangeWidth_smul_add_smul_one, norm_zero, zero_mul]
  · push Not at hscal
    obtain ⟨μ₀, μ₁, -, hseg, -, -, -, -, -⟩ :=
      Matrix.exists_distinct_numericalRange_eq_segment_of_isStarNormal (A := Y) hscal
    rw [numericalRangeWidth_def, hseg, Set.complexWidth_segment_eq_zero]

/-! ### Dimension-Two Numerical Range Width and Indiameter -/

/-- For every `2 × 2` complex matrix `Y`, its numerical range width equals its indiameter:
`ω(Y) = δ(Y)`. -/
theorem numericalRangeWidth_eq_numericalRangeIndiameter_fin_two (Y : Matrix (Fin 2) (Fin 2) ℂ) :
    Y.numericalRangeWidth = Y.numericalRangeIndiameter := by
  by_cases hnorm : IsStarNormal Y
  · have hw : Y.numericalRangeWidth = 0 := isStarNormal_numericalRangeWidth_eq_zero hnorm
    linarith [numericalRangeIndiameter_nonneg Y, numericalRangeIndiameter_le_numericalRangeWidth Y]
  · obtain ⟨e, hW, -, -⟩ :=
      Matrix.numericalRange_eq_image_affine_closedBall_of_not_isStarNormal hnorm
    have himg : Y.numericalRange =
        (fun z : ℂ ↦ (1 : ℂ) * z + e 0) ''
          (e.linear.toLinearMap '' Metric.closedBall 0 1) := by
      rw [hW]
      ext z
      simp only [Set.mem_image, one_mul, exists_exists_and_eq_and]
      refine ⟨fun ⟨x, hx, h⟩ ↦ ⟨x, hx, ?_⟩, fun ⟨x, hx, h⟩ ↦ ⟨x, hx, ?_⟩⟩
      · rw [← h]
        have hv := e.map_vadd 0 x
        rw [vadd_eq_add, add_zero, vadd_eq_add] at hv
        exact hv.symm
      · rw [← h]
        have hv := e.map_vadd 0 x
        rw [vadd_eq_add, add_zero, vadd_eq_add] at hv
        exact hv
    obtain ⟨_, -, -, -, hwL, hdL⟩ :=
      InnerProductSpace.exists_sphere_minimizer_complexWidth_eq_complexIndiameter
        (by simp [finrank_euclideanSpace]) e.linear.toLinearMap e.linear.injective
    rw [numericalRangeWidth_def, numericalRangeIndiameter_def, himg,
      Set.complexWidth_image_unit_mul_add _ norm_one (e 0),
      Set.complexIndiameter_image_unit_mul_add _ norm_one (e 0), hwL, hdL]

/-- For a `2 × 2` matrix `!![τ, y; x, τ]` with constant diagonal, the numerical range inradius
equals `|‖x‖ - ‖y‖| / 2`. -/
theorem numericalRangeInradius_fin_two_const_diag (τ x y : ℂ) :
    (!![τ, y; x, τ]).numericalRangeInradius = |‖x‖ - ‖y‖| / 2 := by
  let Y₀ : Matrix (Fin 2) (Fin 2) ℂ := !![0, y; x, 0]
  have hdecomp : (!![τ, y; x, τ] : Matrix (Fin 2) (Fin 2) ℂ) =
      (1 : ℂ) • Y₀ + τ • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Y₀]
  rw [numericalRangeInradius_def, hdecomp, numericalRangeIndiameter_smul_add_smul_one,
    norm_one, one_mul]
  congr 1
  by_cases hnorm_eq : ‖x‖ = ‖y‖
  · rw [hnorm_eq, sub_self, abs_zero]
    have hnormY₀ : IsStarNormal Y₀ := by
      rw [isStarNormal_iff, commute_iff_eq, star_eq_conjTranspose]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Y₀, Matrix.mul_apply, Fin.sum_univ_two, Complex.mul_conj, Complex.conj_mul',
          Complex.normSq_eq_norm_sq, hnorm_eq]
    have hw : Y₀.numericalRangeWidth = 0 := isStarNormal_numericalRangeWidth_eq_zero hnormY₀
    linarith [numericalRangeIndiameter_nonneg Y₀,
      numericalRangeIndiameter_le_numericalRangeWidth Y₀]
  · let a : ℂ := (y + x) / 2
    let b : ℂ := Complex.I * (y - x) / 2
    let L : ℂ →ₗ[ℝ] ℂ :=
      { toFun := fun t ↦ (t.re : ℂ) * a + (t.im : ℂ) * b
        map_add' := fun t s ↦ by
          simp only [Complex.add_re, Complex.add_im, Complex.ofReal_add]
          ring
        map_smul' := fun c t ↦ by
          simp only [Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
            Complex.ofReal_im, RingHom.id_apply, zero_mul, sub_zero, add_zero, Complex.ofReal_mul]
          ring }
    have hW_eq : Y₀.numericalRange = L '' Metric.closedBall 0 1 := by
      rw [Matrix.numericalRange_eq_image_blochLinear_sphere Y₀]
      have htr : Y₀.trace = 0 := by simp [Y₀, Matrix.trace]
      ext z
      simp only [htr, zero_div, zero_add, Set.mem_image, Metric.mem_sphere, Metric.mem_closedBall,
        dist_zero_right]
      constructor
      · rintro ⟨r, hr, rfl⟩
        have hr_sq : r 0 ^ 2 + r 1 ^ 2 + r 2 ^ 2 = 1 := by
          have h := EuclideanSpace.norm_sq_eq r
          rw [hr, one_pow, Fin.sum_univ_three] at h
          simp only [Real.norm_eq_abs, sq_abs] at h
          linarith
        refine ⟨⟨r 1, r 2⟩, ?_, ?_⟩
        · have hle : ‖(⟨r 1, r 2⟩ : ℂ)‖ ^ 2 ≤ 1 := by
            rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
            nlinarith [sq_nonneg (r 0)]
          nlinarith [norm_nonneg (⟨r 1, r 2⟩ : ℂ)]
        · simp [L, blochLinear_apply, Y₀, a, b]
      · rintro ⟨t, ht, rfl⟩
        have ht_sq : t.re ^ 2 + t.im ^ 2 ≤ 1 := by
          have h := Complex.normSq_eq_norm_sq t
          rw [Complex.normSq_apply] at h
          nlinarith [norm_nonneg t]
        have hsub_nn : 0 ≤ 1 - (t.re ^ 2 + t.im ^ 2) := by linarith
        let r := WithLp.toLp 2 ![Real.sqrt (1 - (t.re ^ 2 + t.im ^ 2)), t.re, t.im]
        refine ⟨r, ?_, ?_⟩
        · have hr_sq : ‖r‖ ^ 2 = 1 := by
            rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
            simp only [r, cons_val_zero, cons_val_one, cons_val_two, Matrix.head_cons,
              Matrix.tail_cons, Real.norm_eq_abs, sq_abs, Real.sq_sqrt hsub_nn]
            ring
          nlinarith [norm_nonneg r]
        · simp [L, blochLinear_apply, Y₀, a, b, r]
    set A : ℝ := a.re ^ 2 + a.im ^ 2
    set B : ℝ := b.re ^ 2 + b.im ^ 2
    set C : ℝ := a.re * b.re + a.im * b.im
    set D : ℝ := a.re * b.im - a.im * b.re
    set s₁ : ℝ := (‖y‖ + ‖x‖) / 2
    set s₂ : ℝ := |‖x‖ - ‖y‖| / 2
    have hx_sq : x.re ^ 2 + x.im ^ 2 = ‖x‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    have hy_sq : y.re ^ 2 + y.im ^ 2 = ‖y‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    have ha_re : a.re = (y.re + x.re) / 2 := by dsimp only [a]; simp
    have ha_im : a.im = (y.im + x.im) / 2 := by dsimp only [a]; simp
    have hb_re : b.re = -(y.im - x.im) / 2 := by dsimp only [b]; simp
    have hb_im : b.im = (y.re - x.re) / 2 := by dsimp only [b]; simp
    have hs₂_sq : s₂ ^ 2 = (‖x‖ - ‖y‖) ^ 2 / 4 := by
      dsimp only [s₂]; rw [div_pow, sq_abs]; norm_num
    have hAB_sum : A + B = s₁ ^ 2 + s₂ ^ 2 := by
      have hab_calc : A + B = (x.re ^ 2 + x.im ^ 2 + (y.re ^ 2 + y.im ^ 2)) / 2 := by
        dsimp only [A, B]
        rw [ha_re, ha_im, hb_re, hb_im]
        ring
      rw [hab_calc, hx_sq, hy_sq, hs₂_sq]
      dsimp only [s₁]
      ring
    have hD_calc : D = (y.re ^ 2 + y.im ^ 2 - (x.re ^ 2 + x.im ^ 2)) / 4 := by
      dsimp only [D]
      rw [ha_re, ha_im, hb_re, hb_im]
      ring
    have hD_prod : D ^ 2 = s₁ ^ 2 * s₂ ^ 2 := by
      rw [hD_calc, hx_sq, hy_sq, hs₂_sq]
      dsimp only [s₁]
      ring
    have hLagrange : A * B - C ^ 2 = D ^ 2 := by
      dsimp only [A, B, C, D]; ring
    have hs₂_pos : 0 < s₂ := div_pos (abs_pos.mpr (sub_ne_zero.mpr hnorm_eq)) two_pos
    have hs₁_pos : 0 < s₁ := by
      dsimp only [s₁]
      have hx_nn : 0 ≤ ‖x‖ := norm_nonneg x
      have hy_nn : 0 ≤ ‖y‖ := norm_nonneg y
      rcases hx_nn.eq_or_lt with hx0 | hxp
      · have hyp : 0 < ‖y‖ := lt_of_le_of_ne hy_nn fun hy0 ↦ hnorm_eq (hx0.symm.trans hy0)
        linarith
      · linarith
    have hs₂_le : s₂ ≤ s₁ := by
      dsimp only [s₁, s₂]
      have hx_nn : 0 ≤ ‖x‖ := norm_nonneg x
      have hy_nn : 0 ≤ ‖y‖ := norm_nonneg y
      rcases le_total ‖x‖ ‖y‖ with hxy | hyx
      · rw [abs_of_nonpos (sub_nonpos.mpr hxy)]; linarith
      · rw [abs_of_nonneg (sub_nonneg.mpr hyx)]; linarith
    have hnormL_sq (t : ℂ) :
        ‖L t‖ ^ 2 = A * t.re ^ 2 + 2 * C * t.re * t.im + B * t.im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      dsimp only [L, A, B, C, LinearMap.coe_mk, AddHom.coe_mk]
      simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im]
      ring
    have hL_inj : Function.Injective L := by
      rw [injective_iff_map_eq_zero]
      intro t ht
      have hsq0 : ‖L t‖ ^ 2 = 0 := by simp [ht]
      rw [hnormL_sq] at hsq0
      have hAB_pos : 0 < A + B := by rw [hAB_sum]; positivity
      have hs_prod_pos : 0 < s₁ ^ 2 * s₂ ^ 2 :=
        mul_pos (sq_pos_of_pos hs₁_pos) (sq_pos_of_pos hs₂_pos)
      have hid : (A + B) * (A * t.re ^ 2 + 2 * C * t.re * t.im + B * t.im ^ 2) =
          (A * t.re + C * t.im) ^ 2 + (C * t.re + B * t.im) ^ 2 +
            (A * B - C ^ 2) * (t.re ^ 2 + t.im ^ 2) := by ring
      rw [hsq0, mul_zero, hLagrange, hD_prod] at hid
      have hKZ : s₁ ^ 2 * s₂ ^ 2 * (t.re ^ 2 + t.im ^ 2) ≤ 0 := by
        linarith [sq_nonneg (A * t.re + C * t.im), sq_nonneg (C * t.re + B * t.im)]
      have ht01 : t.re ^ 2 + t.im ^ 2 = 0 :=
        le_antisymm (nonpos_of_mul_nonpos_right hKZ hs_prod_pos)
          (add_nonneg (sq_nonneg _) (sq_nonneg _))
      have ht0_sq : t.re ^ 2 = 0 := le_antisymm (by linarith [sq_nonneg t.im]) (sq_nonneg _)
      have ht1_sq : t.im ^ 2 = 0 := le_antisymm (by linarith [sq_nonneg t.re]) (sq_nonneg _)
      exact Complex.ext (sq_eq_zero_iff.mp ht0_sq) (sq_eq_zero_iff.mp ht1_sq)
    have hfinC : Module.finrank ℝ ℂ = 2 := by
      simpa using Module.finrank_eq_card_basis Complex.basisOneI
    obtain ⟨t₀, ht₀_norm, ht₀_min, horth, -, hdL⟩ :=
      InnerProductSpace.exists_sphere_minimizer_complexWidth_eq_complexIndiameter hfinC L hL_inj
    have ht₀_sq : t₀.re ^ 2 + t₀.im ^ 2 = 1 := by
      have h := Complex.normSq_eq_norm_sq t₀
      rw [ht₀_norm, one_pow, Complex.normSq_apply] at h
      linarith
    let t₁ : ℂ := Complex.I * t₀
    have ht₁_norm : ‖t₁‖ = 1 := by simp [t₁, ht₀_norm]
    have ht₁_re : t₁.re = -t₀.im := by simp [t₁]
    have ht₁_im : t₁.im = t₀.re := by simp [t₁]
    have horth_t : ⟪t₀, t₁⟫_ℝ = 0 := by
      simp only [Complex.inner, Complex.mul_re, Complex.conj_re, Complex.conj_im, ht₁_re, ht₁_im]
      ring
    have horth_Lt : ⟪L t₀, L t₁⟫_ℝ = 0 := by
      rw [horth t₁, horth_t, mul_zero]
    have hsum_sq : ‖L t₀‖ ^ 2 + ‖L t₁‖ ^ 2 = s₁ ^ 2 + s₂ ^ 2 := by
      rw [hnormL_sq t₀, hnormL_sq t₁, ← hAB_sum, ht₁_re, ht₁_im]
      have hpoly : A * t₀.re ^ 2 + 2 * C * t₀.re * t₀.im + B * t₀.im ^ 2 +
          (A * (-t₀.im) ^ 2 + 2 * C * (-t₀.im) * t₀.re + B * t₀.re ^ 2) =
          (A + B) * (t₀.re ^ 2 + t₀.im ^ 2) := by ring
      rw [hpoly, ht₀_sq, mul_one]
    have hprod_sq : ‖L t₀‖ ^ 2 * ‖L t₁‖ ^ 2 = s₁ ^ 2 * s₂ ^ 2 := by
      rw [← hD_prod]
      have hdet : ((L t₀).re * (L t₁).re + (L t₀).im * (L t₁).im) ^ 2 +
          ((L t₀).re * (L t₁).im - (L t₀).im * (L t₁).re) ^ 2 =
          ((L t₀).re ^ 2 + (L t₀).im ^ 2) * ((L t₁).re ^ 2 + (L t₁).im ^ 2) := by ring
      have hre_im : (L t₀).re * (L t₁).im - (L t₀).im * (L t₁).re =
          (t₀.re ^ 2 + t₀.im ^ 2) * D := by
        dsimp only [L, D, LinearMap.coe_mk, AddHom.coe_mk]
        simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, ht₁_re, ht₁_im]
        ring
      have hinner_zero : (L t₀).re * (L t₁).re + (L t₀).im * (L t₁).im = 0 := by
        simpa [Complex.inner, mul_comm] using horth_Lt
      have hnorm0 : (L t₀).re ^ 2 + (L t₀).im ^ 2 = ‖L t₀‖ ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      have hnorm1 : (L t₁).re ^ 2 + (L t₁).im ^ 2 = ‖L t₁‖ ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      rw [← hnorm0, ← hnorm1, ← hdet, hinner_zero, hre_im, ht₀_sq, one_mul]
      ring
    have hr_le : ‖L t₀‖ ≤ ‖L t₁‖ := ht₀_min t₁ ht₁_norm
    have hr_sq_le : ‖L t₀‖ ^ 2 ≤ ‖L t₁‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hr_le 2
    have hfactor : (‖L t₀‖ ^ 2 - s₂ ^ 2) * (‖L t₀‖ ^ 2 - s₁ ^ 2) = 0 := by
      calc (‖L t₀‖ ^ 2 - s₂ ^ 2) * (‖L t₀‖ ^ 2 - s₁ ^ 2)
          = ‖L t₀‖ ^ 2 * ‖L t₀‖ ^ 2 - (s₁ ^ 2 + s₂ ^ 2) * ‖L t₀‖ ^ 2 + s₁ ^ 2 * s₂ ^ 2 := by ring
        _ = ‖L t₀‖ ^ 2 * ‖L t₀‖ ^ 2 - (‖L t₀‖ ^ 2 + ‖L t₁‖ ^ 2) * ‖L t₀‖ ^ 2 +
              ‖L t₀‖ ^ 2 * ‖L t₁‖ ^ 2 := by rw [hsum_sq, hprod_sq]
        _ = 0 := by ring
    have hs_sq_le : s₂ ^ 2 ≤ s₁ ^ 2 := pow_le_pow_left₀ hs₂_pos.le hs₂_le 2
    have hr_sq_eq : ‖L t₀‖ ^ 2 = s₂ ^ 2 := by
      rcases mul_eq_zero.mp hfactor with h0 | h1
      · exact sub_eq_zero.mp h0
      · have hu1 : ‖L t₀‖ ^ 2 = s₁ ^ 2 := sub_eq_zero.mp h1
        linarith
    have hr_eq : ‖L t₀‖ = s₂ := by
      have hsq_eq : ‖L t₀‖ ^ 2 = s₂ ^ 2 := hr_sq_eq
      rw [sq_eq_sq₀ (norm_nonneg _) hs₂_pos.le] at hsq_eq
      exact hsq_eq
    rw [numericalRangeIndiameter_def, hW_eq, hdL, hr_eq]
    dsimp only [s₂]
    ring

/-! ### Contraction and Scalar-Perturbation Bounds -/

private lemma l2_opNorm_conjTranspose_mul_mul_unitary_le {n : Type*} [Fintype n] [DecidableEq n]
    {U : Matrix n n ℂ} (hU : U ∈ unitaryGroup n ℂ) (X : Matrix n n ℂ) :
    ‖Uᴴ * X * U‖ ≤ ‖X‖ := by
  have h1 : Uᴴ * U = 1 := by simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp hU
  have h2 : U * Uᴴ = 1 := by simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp hU
  have hU_isom (v : EuclideanSpace ℂ n) : ‖U.toEuclideanLin v‖ = ‖v‖ := by
    have hinner : ⟪U.toEuclideanLin v, U.toEuclideanLin v⟫_ℂ = ⟪v, v⟫_ℂ := by
      rw [← LinearMap.adjoint_inner_left, ← toEuclideanLin_conjTranspose_eq_adjoint]
      have hmul : Uᴴ.toEuclideanLin (U.toEuclideanLin v) = v := by
        have hlin : (Uᴴ * U).toEuclideanLin v = v := by simp [h1]
        simpa [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same] using hlin
      rw [hmul]
    have hsq : ‖U.toEuclideanLin v‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ), hinner]
    nlinarith [norm_nonneg (U.toEuclideanLin v), norm_nonneg v]
  have hUh_isom (v : EuclideanSpace ℂ n) : ‖Uᴴ.toEuclideanLin v‖ = ‖v‖ := by
    have hinner : ⟪Uᴴ.toEuclideanLin v, Uᴴ.toEuclideanLin v⟫_ℂ = ⟪v, v⟫_ℂ := by
      rw [← LinearMap.adjoint_inner_left, ← toEuclideanLin_conjTranspose_eq_adjoint,
        conjTranspose_conjTranspose]
      have hmul : U.toEuclideanLin (Uᴴ.toEuclideanLin v) = v := by
        have hlin : (U * Uᴴ).toEuclideanLin v = v := by simp [h2]
        simpa [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same] using hlin
      rw [hmul]
    have hsq : ‖Uᴴ.toEuclideanLin v‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ), hinner]
    nlinarith [norm_nonneg (Uᴴ.toEuclideanLin v), norm_nonneg v]
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg X) fun v ↦ ?_
  change ‖(Uᴴ * X * U).toEuclideanLin v‖ ≤ ‖X‖ * ‖v‖
  have hcomp : (Uᴴ * X * U).toEuclideanLin v =
      Uᴴ.toEuclideanLin (X.toEuclideanLin (U.toEuclideanLin v)) := by
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
  rw [hcomp, hUh_isom]
  calc ‖X.toEuclideanLin (U.toEuclideanLin v)‖ ≤ ‖X‖ * ‖U.toEuclideanLin v‖ :=
        Matrix.l2_opNorm_mulVec X (U.toEuclideanLin v)
    _ = ‖X‖ * ‖v‖ := by rw [hU_isom]

private lemma l2_opNorm_conjTranspose_mul_mul_unitary {n : Type*} [Fintype n] [DecidableEq n]
    {U : Matrix n n ℂ} (hU : U ∈ unitaryGroup n ℂ) (X : Matrix n n ℂ) :
    ‖Uᴴ * X * U‖ = ‖X‖ := by
  refine le_antisymm (l2_opNorm_conjTranspose_mul_mul_unitary_le hU X) ?_
  have hUh : Uᴴ ∈ unitaryGroup n ℂ := by
    rw [← star_eq_conjTranspose]
    exact Unitary.star_mem hU
  have h2 : U * Uᴴ = 1 := by simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp hU
  have hid : X = (Uᴴ)ᴴ * (Uᴴ * X * U) * Uᴴ := by
    rw [conjTranspose_conjTranspose]
    calc X = (U * Uᴴ) * X * (U * Uᴴ) := by rw [h2, Matrix.one_mul, Matrix.mul_one]
      _ = U * (Uᴴ * X * U) * Uᴴ := by simp only [Matrix.mul_assoc]
  conv_lhs => rw [hid]
  exact l2_opNorm_conjTranspose_mul_mul_unitary_le hUh (Uᴴ * X * U)

/-- Every `2 × 2` complex matrix `Y` satisfies `δ(Y) ≤ ‖Y‖`. -/
theorem numericalRangeIndiameter_le_l2_opNorm_fin_two (Y : Matrix (Fin 2) (Fin 2) ℂ) :
    Y.numericalRangeIndiameter ≤ ‖Y‖ := by
  obtain ⟨U, hU, hT_tri⟩ := Matrix.exists_mem_unitaryGroup_isUpperTriangular Y
  let T : Matrix (Fin 2) (Fin 2) ℂ := star U * Y * U
  have hT_eq : T = Uᴴ * Y * U := by simp [T, star_eq_conjTranspose]
  have h10 : T 1 0 = 0 := hT_tri (show (0 : Fin 2) < 1 by decide)
  rw [← numericalRangeIndiameter_conjTranspose_mul_mul_unitary hU Y, ← hT_eq,
    ← l2_opNorm_conjTranspose_mul_mul_unitary hU Y, ← hT_eq]
  let τ : ℂ := (T 0 0 + T 1 1) / 2
  let d : ℂ := (T 0 0 - T 1 1) / 2
  let T₀ : Matrix (Fin 2) (Fin 2) ℂ := !![d, T 0 1; 0, -d]
  have hT₀_eq : (1 : ℂ) • T + (-τ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) = T₀ := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [T₀, τ, d, h10] <;> ring
  have hT₀_ind : T.numericalRangeIndiameter = T₀.numericalRangeIndiameter := by
    have h := numericalRangeIndiameter_smul_add_smul_one (1 : ℂ) (-τ) T
    rw [norm_one, one_mul, hT₀_eq] at h
    exact h.symm
  rw [hT₀_ind]
  refine (numericalRangeIndiameter_le_numericalRangeWidth T₀).trans ?_
  obtain ⟨u, hu, horth⟩ : ∃ u : ℂ, ‖u‖ = 1 ∧ (star u * d).re = 0 := by
    by_cases hd0 : d = 0
    · exact ⟨1, norm_one, by simp [hd0]⟩
    · refine ⟨Complex.I * d / ((‖d‖ : ℝ) : ℂ), ?_, ?_⟩
      · rw [norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, norm_norm,
          div_self (norm_ne_zero_iff.mpr hd0)]
      · have hnorm0 : ((‖d‖ : ℝ) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hd0)
        have hcalc : star (Complex.I * d / ((‖d‖ : ℝ) : ℂ)) * d =
            ((-Complex.I * (star d * d)) / ((‖d‖ : ℝ) : ℂ)) := by
          simp only [star_div₀, star_mul, RCLike.star_def, Complex.conj_I, Complex.conj_ofReal]
          ring
        rw [hcalc, RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
          neg_mul, neg_div, Complex.neg_re]
        have hpure : (Complex.I * (((‖d‖ ^ 2 : ℝ) : ℂ)) / ((‖d‖ : ℝ) : ℂ)).re = 0 := by
          have : Complex.I * (((‖d‖ ^ 2 : ℝ) : ℂ)) / ((‖d‖ : ℝ) : ℂ) =
              Complex.I * ((‖d‖ : ℝ) : ℂ) := by
            push_cast; field_simp [hnorm0]
          rw [this, Complex.mul_re, Complex.I_re, Complex.I_im,
            Complex.ofReal_re, Complex.ofReal_im]
          ring
        rw [hpure, neg_zero]
  have hne : T₀.numericalRange.Nonempty := Matrix.numericalRange_nonempty_iff.mpr inferInstance
  have hb : Bornology.IsBounded T₀.numericalRange := (Matrix.isCompact_numericalRange T₀).isBounded
  have hw_le : T₀.numericalRangeWidth ≤ ‖T 0 1‖ := by
    rw [numericalRangeWidth_def]
    refine (Set.complexWidth_le_complexDirectionalWidth hne hb hu).trans ?_
    rw [Set.complexDirectionalWidth_of_nonempty_isBounded hne hb]
    have hbound (z : ℂ) (hz : z ∈ T₀.numericalRange) : |(star u * z).re| ≤ ‖T 0 1‖ / 2 := by
      rw [Matrix.numericalRange_eq_image_blochLinear_sphere] at hz
      obtain ⟨r, hr, rfl⟩ := hz
      rw [Metric.mem_sphere, dist_zero_right] at hr
      have hr_sq : r 0 ^ 2 + r 1 ^ 2 + r 2 ^ 2 = 1 := by
        have h := EuclideanSpace.norm_sq_eq r
        rw [hr, one_pow, Fin.sum_univ_three] at h
        simp only [Real.norm_eq_abs, sq_abs] at h
        linarith
      have htr : T₀.trace = 0 := by simp [T₀, Matrix.trace]
      have hbloch : T₀.trace / 2 + blochLinear T₀ r =
          (r 0 : ℂ) * d + ((r 1 : ℂ) + (r 2 : ℂ) * Complex.I) * (T 0 1 / 2) := by
        rw [htr, zero_div, zero_add, blochLinear_apply]
        simp only [T₀, of_apply, cons_val', cons_val_zero, cons_val_one, empty_val',
          cons_val_fin_one]
        ring
      dsimp only
      rw [hbloch, mul_add, Complex.add_re]
      have h1 : (star u * ((r 0 : ℂ) * d)).re = 0 := by
        have : star u * ((r 0 : ℂ) * d) = (r 0 : ℂ) * (star u * d) := by ring
        rw [this, Complex.re_ofReal_mul, horth, mul_zero]
      rw [h1, zero_add]
      have hnorm_c : ‖(r 1 : ℂ) + (r 2 : ℂ) * Complex.I‖ ≤ 1 := by
        have hsq : ‖(r 1 : ℂ) + (r 2 : ℂ) * Complex.I‖ ^ 2 ≤ 1 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
          simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
            Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
          nlinarith [sq_nonneg (r 0)]
        nlinarith [norm_nonneg ((r 1 : ℂ) + (r 2 : ℂ) * Complex.I)]
      calc |(star u * (((r 1 : ℂ) + (r 2 : ℂ) * Complex.I) * (T 0 1 / 2))).re|
          ≤ ‖star u * (((r 1 : ℂ) + (r 2 : ℂ) * Complex.I) * (T 0 1 / 2))‖ :=
            Complex.abs_re_le_norm _
        _ = ‖u‖ * (‖(r 1 : ℂ) + (r 2 : ℂ) * Complex.I‖ * (‖T 0 1‖ / 2)) := by
            rw [norm_mul, norm_star, norm_mul, norm_div, Complex.norm_ofNat]
        _ ≤ 1 * (‖T 0 1‖ / 2) := by
            rw [hu, one_mul]
            exact mul_le_mul_of_nonneg_right hnorm_c
              (div_nonneg (norm_nonneg (T 0 1)) zero_le_two)
        _ = ‖T 0 1‖ / 2 := by ring
    have hsup : sSup ((fun z : ℂ ↦ (star u * z).re) '' T₀.numericalRange) ≤ ‖T 0 1‖ / 2 := by
      refine csSup_le (hne.image _) ?_
      rintro _ ⟨z, hz, rfl⟩
      exact (le_abs_self _).trans (hbound z hz)
    have hinf : -(‖T 0 1‖ / 2) ≤ sInf ((fun z : ℂ ↦ (star u * z).re) '' T₀.numericalRange) := by
      refine le_csInf (hne.image _) ?_
      rintro _ ⟨z, hz, rfl⟩
      exact neg_le_of_abs_le (hbound z hz)
    linarith
  have hentry : ‖T 0 1‖ ≤ ‖T‖ := by
    let e₁ : EuclideanSpace ℂ (Fin 2) := !₂[0, 1]
    have he₁ : ‖e₁‖ = 1 := by
      have hsq : ‖e₁‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp [e₁]
      nlinarith [norm_nonneg e₁]
    have hvec := Matrix.l2_opNorm_mulVec T e₁
    rw [he₁, mul_one] at hvec
    have hcomp : ‖T 0 1‖ ≤ ‖T.toEuclideanLin e₁‖ := by
      have h0 := PiLp.norm_apply_le (T.toEuclideanLin e₁) 0
      simpa [e₁, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two] using h0
    exact hcomp.trans hvec
  exact hw_le.trans hentry

/-! ### General Two-Element Index Types -/

private lemma numericalRange_submatrix_equiv {ι m : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype m] [DecidableEq m] (e : ι ≃ m) (Y : Matrix ι ι ℂ) :
    (Y.submatrix e.symm e.symm).numericalRange = Y.numericalRange := by
  refine Set.Subset.antisymm (Matrix.numericalRange_submatrix_subset Y e.symm.toEmbedding) ?_
  have hY : Y = (Y.submatrix e.symm e.symm).submatrix e e := by
    ext i j; simp
  conv_lhs => rw [hY]
  exact Matrix.numericalRange_submatrix_subset (Y.submatrix e.symm e.symm) e.toEmbedding

private lemma l2_opNorm_submatrix_equiv_le {ι m : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype m] [DecidableEq m] (e : ι ≃ m) (Y : Matrix ι ι ℂ) :
    ‖Y.submatrix e.symm e.symm‖ ≤ ‖Y‖ := by
  let Y' := Y.submatrix e.symm e.symm
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg Y) fun w ↦ ?_
  change ‖Y'.toEuclideanLin w‖ ≤ ‖Y‖ * ‖w‖
  let v : EuclideanSpace ℂ ι := WithLp.toLp 2 (w ∘ e)
  have hv_norm : ‖v‖ = ‖w‖ := by
    have hsq : ‖v‖ ^ 2 = ‖w‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      simpa [v] using Equiv.sum_comp e (fun j : m ↦ ‖w j‖ ^ 2)
    nlinarith [norm_nonneg v, norm_nonneg w]
  have hYv_norm : ‖Y'.toEuclideanLin w‖ = ‖Y.toEuclideanLin v‖ := by
    have hsq : ‖Y'.toEuclideanLin w‖ ^ 2 = ‖Y.toEuclideanLin v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, ← Equiv.sum_comp e.symm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      congr 2
      simp only [Y', v, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        Matrix.submatrix_apply, Function.comp_apply, WithLp.ofLp_toLp]
      exact (Finset.sum_congr rfl fun k _ ↦ by simp).trans
        (Equiv.sum_comp e.symm (fun i : ι ↦ Y (e.symm j) i * w (e i)))
    nlinarith [norm_nonneg (Y'.toEuclideanLin w), norm_nonneg (Y.toEuclideanLin v)]
  rw [hYv_norm, ← hv_norm]
  exact Matrix.l2_opNorm_mulVec Y v

/-- For any two-element index type `ι` and complex matrix `Y : Matrix ι ι ℂ`, its numerical range
width equals its indiameter: `ω(Y) = δ(Y)`. -/
theorem numericalRangeWidth_eq_numericalRangeIndiameter_of_card_eq_two
    {ι : Type*} [Fintype ι] [DecidableEq ι] (hcard : Fintype.card ι = 2)
    (Y : Matrix ι ι ℂ) :
    Y.numericalRangeWidth = Y.numericalRangeIndiameter := by
  let e : ι ≃ Fin 2 := Fintype.equivFinOfCardEq hcard
  have hW := numericalRange_submatrix_equiv e Y
  rw [numericalRangeWidth_def, numericalRangeIndiameter_def, ← hW]
  exact numericalRangeWidth_eq_numericalRangeIndiameter_fin_two (Y.submatrix e.symm e.symm)

/-- For any two-element index type `ι` and complex matrix `Y : Matrix ι ι ℂ`, its numerical range
indiameter is at most its Euclidean operator norm: `δ(Y) ≤ ‖Y‖`. -/
theorem numericalRangeIndiameter_le_l2_opNorm_of_card_eq_two
    {ι : Type*} [Fintype ι] [DecidableEq ι] (hcard : Fintype.card ι = 2)
    (Y : Matrix ι ι ℂ) :
    Y.numericalRangeIndiameter ≤ ‖Y‖ := by
  let e : ι ≃ Fin 2 := Fintype.equivFinOfCardEq hcard
  have hW := numericalRange_submatrix_equiv e Y
  rw [numericalRangeIndiameter_def, ← hW, ← numericalRangeIndiameter_def]
  exact (numericalRangeIndiameter_le_l2_opNorm_fin_two (Y.submatrix e.symm e.symm)).trans
    (l2_opNorm_submatrix_equiv_le e Y)

section EllipticalWidthBounds

variable {n : Type*} [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
private lemma exists_submodule_finrank_two_aux (h2 : 2 ≤ Fintype.card n) :
    ∃ S : Submodule ℂ (EuclideanSpace ℂ n), Module.finrank ℂ S = 2 := by
  classical
  obtain ⟨i₀, i₁, hne⟩ := Fintype.one_lt_card_iff.mp (lt_of_lt_of_le (by norm_num) h2)
  let v : Fin 2 → EuclideanSpace ℂ n :=
    ![WithLp.toLp 2 (Pi.single i₀ 1), WithLp.toLp 2 (Pi.single i₁ 1)]
  have hv_lin : LinearIndependent ℂ v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have h0 := congr_arg (fun w : EuclideanSpace ℂ n ↦ w i₀) hg
    have h1 := congr_arg (fun w : EuclideanSpace ℂ n ↦ w i₁) hg
    simp only [Fin.sum_univ_two, v, cons_val_zero, cons_val_one, PiLp.add_apply,
      PiLp.smul_apply, Pi.single_apply, smul_eq_mul, PiLp.zero_apply] at h0 h1
    intro j
    fin_cases j
    · simp only [Fin.isValue, hne, ↓reduceIte, mul_zero, add_zero, mul_one] at h0
      exact h0
    · simp only [Fin.isValue, hne.symm, ↓reduceIte, mul_zero, zero_add, mul_one] at h1
      exact h1
  refine ⟨Submodule.span ℂ (Set.range v), ?_⟩
  rw [finrank_span_eq_card hv_lin]
  simp

private lemma l2_opNorm_compressionMatrix_le (A : Matrix n n ℂ)
    (S : Submodule ℂ (EuclideanSpace ℂ n)) {k : ℕ} (hk : Module.finrank ℂ S = k) :
    ‖(Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) A).compressionMatrixOfFinrank S hk‖ ≤ ‖A‖ := by
  let B := (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) A).compressionMatrixOfFinrank S hk
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun w ↦ ?_
  change ‖B.toEuclideanLin w‖ ≤ ‖A‖ * ‖w‖
  let V := S.euclideanIsometryOfFinrank hk
  have hB : Matrix.toEuclideanCLM (n := Fin k) (𝕜 := ℂ) B =
      (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) A).compression V.toContinuousLinearMap :=
    ContinuousLinearMap.toEuclideanCLM_compressionMatrixOfFinrank _ S hk
  have hBw : B.toEuclideanLin w =
      ((Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) A).compression V.toContinuousLinearMap) w :=
    congrArg (fun f ↦ f w) hB
  rw [hBw, ContinuousLinearMap.compression_apply]
  have hadj : ‖V.toContinuousLinearMap.adjoint‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ ?_
    rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← inner_self_eq_norm_sq (𝕜 := ℂ),
      ← inner_self_eq_norm_sq (𝕜 := ℂ), ContinuousLinearMap.adjoint_inner_left]
    have hcs := norm_inner_le_norm (𝕜 := ℂ) (V (V.toContinuousLinearMap.adjoint z)) z
    rw [V.norm_map] at hcs
    have habs : ‖⟪V.toContinuousLinearMap (V.toContinuousLinearMap.adjoint z), z⟫_ℂ‖ =
        ‖V.toContinuousLinearMap.adjoint z‖ ^ 2 := by
      rw [← ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]
      simp
    change ‖⟪V.toContinuousLinearMap (V.toContinuousLinearMap.adjoint z), z⟫_ℂ‖ ≤
      ‖V.toContinuousLinearMap.adjoint z‖ * ‖z‖ at hcs
    rw [habs] at hcs
    rw [← ContinuousLinearMap.adjoint_inner_left, inner_self_eq_norm_sq (𝕜 := ℂ),
      inner_self_eq_norm_sq (𝕜 := ℂ)]
    nlinarith [norm_nonneg (V.toContinuousLinearMap.adjoint z), norm_nonneg z]
  change ‖V.toContinuousLinearMap.adjoint (A.toEuclideanLin (V w))‖ ≤ ‖A‖ * ‖w‖
  calc ‖V.toContinuousLinearMap.adjoint (A.toEuclideanLin (V w))‖
      ≤ ‖V.toContinuousLinearMap.adjoint‖ * ‖A.toEuclideanLin (V w)‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ 1 * (‖A‖ * ‖V w‖) :=
        mul_le_mul hadj (Matrix.l2_opNorm_mulVec A (V w)) (norm_nonneg _) zero_le_one
    _ = ‖A‖ * ‖w‖ := by rw [V.norm_map, one_mul]

/-- For every matrix `X : Matrix n n ℂ` and every scalar `lam : ℂ`,
`δ₂(X) ≤ ‖X - lam • 1‖`. -/
theorem ellipticalWidth_le_l2_opNorm_sub_smul_one (X : Matrix n n ℂ) (lam : ℂ) :
    X.ellipticalWidth ≤ ‖X - lam • (1 : Matrix n n ℂ)‖ := by
  have hshift : (1 : ℂ) • X + (-lam) • (1 : Matrix n n ℂ) = X - lam • 1 := by
    rw [one_smul, neg_smul, sub_eq_add_neg]
  have hcov := ellipticalWidth_smul_add_smul_one (1 : ℂ) (-lam) X
  rw [norm_one, one_mul, hshift] at hcov
  rw [← hcov, ellipticalWidth_def]
  split_ifs with h2
  · obtain ⟨S₀, hS₀⟩ := exists_submodule_finrank_two_aux h2
    refine csSup_le ⟨_, ⟨S₀, hS₀, rfl⟩⟩ ?_
    rintro _ ⟨S, hS, rfl⟩
    exact (numericalRangeIndiameter_le_l2_opNorm_fin_two _).trans
      (l2_opNorm_compressionMatrix_le (X - lam • 1) S hS)
  · exact norm_nonneg _

/-- For every matrix `X : Matrix n n ℂ`, `δ₂(X)` is bounded above by the operator-norm distance
from `X` to the scalar matrices `ℂ • 1`. -/
theorem ellipticalWidth_le_infDist_scalar (X : Matrix n n ℂ) :
    X.ellipticalWidth ≤ Metric.infDist X (Set.range fun lam : ℂ ↦ lam • (1 : Matrix n n ℂ)) := by
  have hne : (Set.range fun lam : ℂ ↦ lam • (1 : Matrix n n ℂ)).Nonempty :=
    ⟨0, 0, zero_smul _ _⟩
  rw [Metric.infDist_eq_iInf]
  refine le_ciInf ?_
  rintro ⟨_, lam, rfl⟩
  rw [dist_eq_norm]
  exact ellipticalWidth_le_l2_opNorm_sub_smul_one X lam

end EllipticalWidthBounds

end Matrix

/-! ### Complex Hilbert Space Operator Bounds -/

namespace ContinuousLinearMap

private lemma opNorm_compression_isometry_le {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (A : E →L[ℂ] E) (V : F →ₗᵢ[ℂ] E) :
    ‖A.compression V.toContinuousLinearMap‖ ≤ ‖A‖ := by
  have hadj : ‖V.toContinuousLinearMap.adjoint‖ ≤ 1 := by
    rw [LinearIsometryEquiv.norm_map]
    exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
      rw [one_mul, LinearIsometry.coe_toContinuousLinearMap, V.norm_map]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun w ↦ ?_
  rw [ContinuousLinearMap.compression_apply]
  calc ‖V.toContinuousLinearMap.adjoint (A (V w))‖
      ≤ ‖V.toContinuousLinearMap.adjoint‖ * ‖A (V w)‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ 1 * (‖A‖ * ‖V w‖) :=
        mul_le_mul hadj (A.le_opNorm (V w)) (norm_nonneg _) zero_le_one
    _ = ‖A‖ * ‖w‖ := by rw [V.norm_map, one_mul]

/-- For every bounded linear operator `T` on a two-dimensional complex inner product space `E`, the
width of its numerical range equals its indiameter. -/
theorem complexWidth_numericalRange_eq_complexIndiameter
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (hE : Module.finrank ℂ E = 2) (T : E →L[ℂ] E) :
    Set.complexWidth T.numericalRange = Set.complexIndiameter T.numericalRange := by
  have : FiniteDimensional ℂ E := Module.finite_of_finrank_pos (by omega)
  let U : EuclideanSpace ℂ (Fin 2) ≃ₗᵢ[ℂ] E :=
    ((stdOrthonormalBasis ℂ E).reindex (finCongr hE)).repr.symm
  let S : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
    (U.symm : E →L[ℂ] EuclideanSpace ℂ (Fin 2)) ∘L T ∘L
      (U : EuclideanSpace ℂ (Fin 2) →L[ℂ] E)
  let Y : Matrix (Fin 2) (Fin 2) ℂ :=
    (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)).symm S
  have hYS : Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) Y = S :=
    (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)).apply_symm_apply S
  have hW : Y.numericalRange = T.numericalRange := by
    calc Y.numericalRange
        = (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) Y).numericalRange := by
          ext z
          simp [Matrix.mem_numericalRange_iff, ContinuousLinearMap.mem_numericalRange_iff]
          rfl
      _ = S.numericalRange := by rw [hYS]
      _ = T.numericalRange := ContinuousLinearMap.numericalRange_linearIsometryEquiv_conj U T
  rw [← hW, ← Matrix.numericalRangeWidth_def, ← Matrix.numericalRangeIndiameter_def]
  exact Matrix.numericalRangeWidth_eq_numericalRangeIndiameter_fin_two Y

/-- For every bounded linear operator `T` on a two-dimensional complex inner product space `E`, the
indiameter of its numerical range is at most its operator norm. -/
theorem complexIndiameter_numericalRange_le_opNorm
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (hE : Module.finrank ℂ E = 2) (T : E →L[ℂ] E) :
    Set.complexIndiameter T.numericalRange ≤ ‖T‖ := by
  have : FiniteDimensional ℂ E := Module.finite_of_finrank_pos (by omega)
  let U : EuclideanSpace ℂ (Fin 2) ≃ₗᵢ[ℂ] E :=
    ((stdOrthonormalBasis ℂ E).reindex (finCongr hE)).repr.symm
  let S : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
    (U.symm : E →L[ℂ] EuclideanSpace ℂ (Fin 2)) ∘L T ∘L
      (U : EuclideanSpace ℂ (Fin 2) →L[ℂ] E)
  let Y : Matrix (Fin 2) (Fin 2) ℂ :=
    (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)).symm S
  have hYS : Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) Y = S :=
    (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)).apply_symm_apply S
  have hW : Y.numericalRange = T.numericalRange := by
    calc Y.numericalRange
        = (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) Y).numericalRange := by
          ext z
          simp [Matrix.mem_numericalRange_iff, ContinuousLinearMap.mem_numericalRange_iff]
          rfl
      _ = S.numericalRange := by rw [hYS]
      _ = T.numericalRange := ContinuousLinearMap.numericalRange_linearIsometryEquiv_conj U T
  have hnorm : ‖Y‖ ≤ ‖T‖ := by
    rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) fun v ↦ ?_
    have hYv : Y.toEuclideanLin v = S v := congrArg (fun f ↦ f v) hYS
    change ‖Y.toEuclideanLin v‖ ≤ ‖T‖ * ‖v‖
    rw [hYv]
    change ‖U.symm (T (U v))‖ ≤ ‖T‖ * ‖v‖
    rw [U.symm.norm_map]
    calc ‖T (U v)‖ ≤ ‖T‖ * ‖U v‖ := T.le_opNorm (U v)
      _ = ‖T‖ * ‖v‖ := by rw [U.norm_map]
  rw [← hW, ← Matrix.numericalRangeIndiameter_def]
  exact (Matrix.numericalRangeIndiameter_le_l2_opNorm_fin_two Y).trans hnorm

/-- For any bounded linear operator `T` on a complex Hilbert space `E`, any two-dimensional closed
subspace `S`, and any scalar `lam : ℂ`, the numerical-range indiameter of the compression of `T` to
`S` is at most `‖T - lam • 1‖`. -/
theorem complexIndiameter_compression_le_opNorm_sub_smul_one
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (T : E →L[ℂ] E) (S : Submodule ℂ E) [CompleteSpace S]
    (hS : Module.finrank ℂ S = 2) (lam : ℂ) :
    Set.complexIndiameter (T.compression S.subtypeL).numericalRange ≤
      ‖T - lam • (1 : E →L[ℂ] E)‖ := by
  have hshift :
      ((T - lam • (1 : E →L[ℂ] E)).compression S.subtypeL).numericalRange =
        (fun z : ℂ ↦ (1 : ℂ) * z + (-lam)) '' (T.compression S.subtypeL).numericalRange := by
    rw [compression_sub, compression_smul, compression_one_submodule,
      numericalRange_sub_smul_one]
    ext z
    simp [sub_eq_add_neg]
  have hind : Set.complexIndiameter (T.compression S.subtypeL).numericalRange =
      Set.complexIndiameter
        ((T - lam • (1 : E →L[ℂ] E)).compression S.subtypeL).numericalRange := by
    rw [hshift, Set.complexIndiameter_image_unit_mul_add _ norm_one (-lam)]
  rw [hind]
  exact (complexIndiameter_numericalRange_le_opNorm hS _).trans
    (opNorm_compression_isometry_le (T - lam • (1 : E →L[ℂ] E)) S.subtypeₗᵢ)

/-- For any bounded linear operator `T` on a complex Hilbert space `E` and any two-dimensional
closed subspace `S`, the numerical-range indiameter of the compression of `T` to `S` is bounded
above by the operator-norm distance from `T` to the scalar operators `ℂ • 1`. -/
theorem complexIndiameter_compression_le_infDist_scalar
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (T : E →L[ℂ] E) (S : Submodule ℂ E) [CompleteSpace S]
    (hS : Module.finrank ℂ S = 2) :
    Set.complexIndiameter (T.compression S.subtypeL).numericalRange ≤
      Metric.infDist T (Set.range fun lam : ℂ ↦ lam • (1 : E →L[ℂ] E)) := by
  have hne : (Set.range fun lam : ℂ ↦ lam • (1 : E →L[ℂ] E)).Nonempty :=
    ⟨0, 0, zero_smul _ _⟩
  rw [Metric.infDist_eq_iInf]
  refine le_ciInf ?_
  rintro ⟨_, lam, rfl⟩
  rw [dist_eq_norm]
  exact complexIndiameter_compression_le_opNorm_sub_smul_one T S hS lam

end ContinuousLinearMap
