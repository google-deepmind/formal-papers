module

public import PaperLib.Analysis.ConvexPolyhedronSobolev.FacetGaussGreen

import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Facet-Wise L^2 Divergence Identity and Multiplicative Trace Inequality on Polyhedra

This module establishes the facet-wise $L^2$ divergence identity and resulting multiplicative
trace inequalities for $C^1$ scalar functions on bounded open convex polyhedra with pairwise
distinct unit outer normals, together with an exact one-dimensional unit-interval witness.

## Main declarations

* `FiniteElement.sum_facet_width_mul_setIntegral_sq_eq`: facet-wise $L^2$ divergence identity
  $\sum_i (c_i - \langle x_0, \nu_i \rangle) \int_{\Gamma_i} w^2 \, \mathrm{d}\mathcal{H}^{n-1}
  = \int_\Omega (n w^2 + 2 w \langle x - x_0, \nabla w \rangle)$.
* `FiniteElement.facet_width_mul_setIntegral_sq_le`: single-facet $L^2$ lower-bound inequality
  when $\langle x_0, \nu_i \rangle \le c_i$ for every facet index $i$.
* `FiniteElement.setIntegral_polyhedronFacet_sq_le`: multiplicative $L^2$ trace bound
  $\int_{\Gamma_{i_0}} w^2 \, \mathrm{d}\mathcal{H}^{n-1} \le h_{i_0}^{-1} (n \|w\|_{L^2(\Omega)}^2
  + 2 \, \mathrm{diam} \, \|w\|_{L^2(\Omega)} \|\nabla w\|_{L^2(\Omega)})$ (in Cauchy--Schwarz
  integrand form).
* `FiniteElement.unitInterval_polyhedronTrace_witness`: exact and sharp one-dimensional unit
  interval witness on $(0, 1) \subset \mathbb{R}$.

## References

* Omar Lakkis, Tristan Pryer, *An adaptive finite element method for the infinity Laplacian*,
  arXiv:1311.3930 (2013) (source licensed under CC BY 3.0).
-/

public section

noncomputable section

open Bornology InnerProductSpace MeasureTheory Module Set TauCeti
open scoped ContDiff ENNReal Gradient RealInnerProductSpace

namespace FiniteElement

section PolyhedronTrace

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F] {ι : Type*}

omit [MeasurableSpace F] [BorelSpace F] in
/-- Pointwise trace of the Fréchet derivative of the radial field `x ↦ w(x)^2 • (x - x₀)`. -/
private lemma trace_fderiv_sq_smul_sub {w : F → ℝ} (hw : ContDiff ℝ 1 w) (x₀ x : F) :
    LinearMap.trace ℝ F (fderiv ℝ (fun y : F ↦ (w y ^ 2) • (y - x₀)) x : F →ₗ[ℝ] F) =
      (finrank ℝ F : ℝ) * w x ^ 2 + 2 * w x * ⟪x - x₀, ∇ w x⟫_ℝ := by
  let b := stdOrthonormalBasis ℝ F
  have hdw : HasFDerivAt w (toDual ℝ F (∇ w x)) x :=
    (hw.differentiable one_ne_zero x).hasGradientAt.hasFDerivAt
  have hdw2 : HasFDerivAt (fun y : F ↦ w y ^ 2) ((2 * w x) • toDual ℝ F (∇ w x)) x := by
    have hfn : (fun y : F ↦ w y ^ 2) = fun y ↦ w y * w y := by ext y; ring
    rw [hfn]
    refine (HasFDerivAt.mul hdw hdw).congr_fderiv ?_
    ext v
    simp only [add_apply, smul_apply, smul_eq_mul]
    ring
  have hdsub : HasFDerivAt (fun y : F ↦ y - x₀) (ContinuousLinearMap.id ℝ F) x :=
    (hasFDerivAt_id x).sub_const x₀
  have hdΦ : HasFDerivAt (fun y : F ↦ (w y ^ 2) • (y - x₀))
      ((w x ^ 2) • ContinuousLinearMap.id ℝ F +
        ((2 * w x) • toDual ℝ F (∇ w x)).smulRight (x - x₀)) x :=
    HasFDerivAt.smul hdw2 hdsub
  rw [hdΦ.fderiv, LinearMap.trace_eq_sum_inner _ b]
  have hlin : ∑ k, ⟪b k, (((w x ^ 2) • ContinuousLinearMap.id ℝ F +
      ((2 * w x) • toDual ℝ F (∇ w x)).smulRight (x - x₀)) : F →L[ℝ] F) (b k)⟫_ℝ =
      (∑ k, ⟪b k, ((w x ^ 2) • ContinuousLinearMap.id ℝ F) (b k)⟫_ℝ) +
      (∑ k, ⟪b k, (((2 * w x) • toDual ℝ F (∇ w x)).smulRight (x - x₀)) (b k)⟫_ℝ) := by
    simp only [add_apply, inner_add_right, Finset.sum_add_distrib]
  have h1 : ∑ k, ⟪b k, ((w x ^ 2) • ContinuousLinearMap.id ℝ F) (b k)⟫_ℝ =
      (finrank ℝ F : ℝ) * w x ^ 2 := by
    have hb1 : ∀ k, ⟪b k, b k⟫_ℝ = 1 := fun k ↦ by
      rw [real_inner_self_eq_norm_sq, b.orthonormal.1 k, one_pow]
    simp [inner_smul_right]
  have h2 : ∑ k, ⟪b k, (((2 * w x) • toDual ℝ F (∇ w x)).smulRight (x - x₀)) (b k)⟫_ℝ =
      2 * w x * ⟪x - x₀, ∇ w x⟫_ℝ := by
    simp only [ContinuousLinearMap.smulRight_apply, smul_apply,
      toDual_apply_apply, smul_eq_mul, inner_smul_right]
    have hcomm : ∑ k, 2 * w x * ⟪∇ w x, b k⟫_ℝ * ⟪b k, x - x₀⟫_ℝ =
        2 * w x * ∑ k, ⟪x - x₀, b k⟫_ℝ * ⟪b k, ∇ w x⟫_ℝ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [real_inner_comm (∇ w x) (b k), real_inner_comm (b k) (x - x₀)]
      ring
    rw [hcomm, b.sum_inner_mul_inner]
  change ∑ k, ⟪b k, (((w x ^ 2) • ContinuousLinearMap.id ℝ F +
      ((2 * w x) • toDual ℝ F (∇ w x)).smulRight (x - x₀)) : F →L[ℝ] F) (b k)⟫_ℝ = _
  rw [hlin, h1, h2]

omit [MeasurableSpace F] [BorelSpace F] in
/-- Continuity of the gradient of a `C^1` scalar function. -/
private lemma continuous_gradient_of_contDiff_one {w : F → ℝ} (hw : ContDiff ℝ 1 w) :
    Continuous (∇ w) := by
  have hfd : Continuous (fderiv ℝ w) := hw.continuous_fderiv one_ne_zero
  have heq : ∇ w = fun x ↦ (toDual ℝ F).symm (fderiv ℝ w x) := by ext x; rfl
  rw [heq]
  fun_prop

/-- Any continuous scalar function is integrable on a bounded open convex polyhedron. -/
private lemma integrableOn_openPolyhedron_of_continuous {ν : ι → F} {c : ι → ℝ}
    (hbdd : IsBounded (openPolyhedron ν c)) {f : F → ℝ} (hf : Continuous f) :
    IntegrableOn f (openPolyhedron ν c) :=
  (hf.continuousOn.integrableOn_compact hbdd.isCompact_closure).mono_set subset_closure

/-- **Facet-wise `L^2` divergence identity on bounded open convex polyhedra.**
For any finite unit-normal half-space presentation `(ν, c)` with pairwise distinct outer normals
cutting out a bounded open convex polyhedron `Ω = openPolyhedron ν c`, any `w ∈ C^1(F; ℝ)`, and
any anchor `x₀ ∈ F`,
`∑ i, (c i - ⟪x₀, ν i⟫_ℝ) * ∫ x in polyhedronFacet ν c i, w x ^ 2 ∂μHE[finrank ℝ F - 1] =
∫ x in openPolyhedron ν c, ((finrank ℝ F : ℝ) * w x ^ 2 + 2 * w x * ⟪x - x₀, ∇ w x⟫_ℝ)`. -/
theorem sum_facet_width_mul_setIntegral_sq_eq [Fintype ι] {ν : ι → F} (hν : ∀ i, ‖ν i‖ = 1)
    (hdist : Pairwise fun i j ↦ ν i ≠ ν j) (c : ι → ℝ)
    (hbdd : IsBounded (openPolyhedron ν c)) {w : F → ℝ} (hw : ContDiff ℝ 1 w) (x₀ : F) :
    ∑ i : ι, (c i - ⟪x₀, ν i⟫_ℝ) *
        ∫ x in polyhedronFacet ν c i, w x ^ 2 ∂μHE[finrank ℝ F - 1] =
      ∫ x in openPolyhedron ν c,
        ((finrank ℝ F : ℝ) * w x ^ 2 + 2 * w x * ⟪x - x₀, ∇ w x⟫_ℝ) := by
  let Φ : F → F := fun x ↦ (w x ^ 2) • (x - x₀)
  have hΦ : ContDiff ℝ 1 Φ := (hw.pow 2).smul (contDiff_id.sub contDiff_const)
  have hgg := setIntegral_openPolyhedron_trace_fderiv hν hdist c hbdd hΦ
  have hlhs : ∀ x : F, LinearMap.trace ℝ F (fderiv ℝ Φ x : F →ₗ[ℝ] F) =
      (finrank ℝ F : ℝ) * w x ^ 2 + 2 * w x * ⟪x - x₀, ∇ w x⟫_ℝ :=
    trace_fderiv_sq_smul_sub hw x₀
  simp_rw [hlhs] at hgg
  rw [hgg]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← integral_const_mul]
  refine setIntegral_congr_fun (measurableSet_polyhedronFacet ν c i) fun x hx ↦ ?_
  have hxi : ⟪x, ν i⟫_ℝ = c i := hx.2
  simp only [Φ, real_inner_smul_left, inner_sub_left, hxi]
  ring

/-- **Single-facet `L^2` lower-bound inequality on bounded open convex polyhedra.**
When the anchor `x₀` satisfies `⟪x₀, ν i⟫_ℝ ≤ c i` for every `i` (in particular, whenever
`x₀ ∈ closure (openPolyhedron ν c)`), every facet term in the `L^2` divergence identity is
nonnegative and hence bounded above by the bulk integral. -/
theorem facet_width_mul_setIntegral_sq_le [Finite ι] {ν : ι → F} (hν : ∀ i, ‖ν i‖ = 1)
    (hdist : Pairwise fun i j ↦ ν i ≠ ν j) (c : ι → ℝ)
    (hbdd : IsBounded (openPolyhedron ν c)) {w : F → ℝ} (hw : ContDiff ℝ 1 w)
    {x₀ : F} (hx₀ : ∀ i : ι, ⟪x₀, ν i⟫_ℝ ≤ c i) (i₀ : ι) :
    (c i₀ - ⟪x₀, ν i₀⟫_ℝ) *
        ∫ x in polyhedronFacet ν c i₀, w x ^ 2 ∂μHE[finrank ℝ F - 1] ≤
      ∫ x in openPolyhedron ν c,
        ((finrank ℝ F : ℝ) * w x ^ 2 + 2 * w x * ⟪x - x₀, ∇ w x⟫_ℝ) := by
  let _ := Fintype.ofFinite ι
  rw [← sum_facet_width_mul_setIntegral_sq_eq hν hdist c hbdd hw x₀]
  refine Finset.single_le_sum
    (f := fun i : ι ↦ (c i - ⟪x₀, ν i⟫_ℝ) *
      ∫ x in polyhedronFacet ν c i, w x ^ 2 ∂μHE[finrank ℝ F - 1])
    (fun i _ ↦ ?_) (Finset.mem_univ i₀)
  exact mul_nonneg (sub_nonneg.2 (hx₀ i)) (integral_nonneg fun _ ↦ sq_nonneg _)

/-- **Multiplicative `L^2` trace inequality on bounded open convex polyhedra.**
If `0 < h_i ≤ c i₀ - ⟪x₀, ν i₀⟫_ℝ` and `‖x - x₀‖ ≤ diam` for all `x ∈ openPolyhedron ν c`, then
the squared `L^2` facet integral on `polyhedronFacet ν c i₀` is bounded by
`h_i⁻¹ * ((finrank ℝ F : ℝ) * ∫_Ω w^2 + 2 * diam * ∫_Ω |w| * ‖∇ w‖)`. -/
theorem setIntegral_polyhedronFacet_sq_le [Finite ι] {ν : ι → F} (hν : ∀ i, ‖ν i‖ = 1)
    (hdist : Pairwise fun i j ↦ ν i ≠ ν j) (c : ι → ℝ)
    (hbdd : IsBounded (openPolyhedron ν c)) {w : F → ℝ} (hw : ContDiff ℝ 1 w)
    {x₀ : F} (hx₀ : ∀ i : ι, ⟪x₀, ν i⟫_ℝ ≤ c i) (i₀ : ι)
    {h_i diam : ℝ} (hpos : 0 < h_i) (hh_le : h_i ≤ c i₀ - ⟪x₀, ν i₀⟫_ℝ)
    (hdiam : ∀ x ∈ openPolyhedron ν c, ‖x - x₀‖ ≤ diam) :
    ∫ x in polyhedronFacet ν c i₀, w x ^ 2 ∂μHE[finrank ℝ F - 1] ≤
      h_i⁻¹ * ((finrank ℝ F : ℝ) * (∫ x in openPolyhedron ν c, w x ^ 2) +
        2 * diam * (∫ x in openPolyhedron ν c, |w x| * ‖∇ w x‖)) := by
  have hfacet_nonneg : 0 ≤ ∫ x in polyhedronFacet ν c i₀, w x ^ 2 ∂μHE[finrank ℝ F - 1] :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have hgrad_cont : Continuous (∇ w) := continuous_gradient_of_contDiff_one hw
  have hint1 : IntegrableOn (fun x ↦ (finrank ℝ F : ℝ) * w x ^ 2) (openPolyhedron ν c) :=
    integrableOn_openPolyhedron_of_continuous hbdd (continuous_const.mul (hw.continuous.pow 2))
  have hint2 : IntegrableOn (fun x ↦ 2 * w x * ⟪x - x₀, ∇ w x⟫_ℝ) (openPolyhedron ν c) :=
    integrableOn_openPolyhedron_of_continuous hbdd
      ((continuous_const.mul hw.continuous).mul
        ((continuous_id.sub continuous_const).inner hgrad_cont))
  have hint3 : IntegrableOn (fun x ↦ 2 * diam * (|w x| * ‖∇ w x‖)) (openPolyhedron ν c) :=
    integrableOn_openPolyhedron_of_continuous hbdd
      (continuous_const.mul (hw.continuous.abs.mul hgrad_cont.norm))
  have hbulk_le :
      ∫ x in openPolyhedron ν c,
        ((finrank ℝ F : ℝ) * w x ^ 2 + 2 * w x * ⟪x - x₀, ∇ w x⟫_ℝ) ≤
      (finrank ℝ F : ℝ) * (∫ x in openPolyhedron ν c, w x ^ 2) +
        2 * diam * (∫ x in openPolyhedron ν c, |w x| * ‖∇ w x‖) := by
    rw [integral_add hint1 hint2, integral_const_mul, ← integral_const_mul (2 * diam)]
    refine add_le_add (le_refl _) ?_
    refine setIntegral_mono_on hint2 hint3 (isOpen_openPolyhedron ν c).measurableSet fun x hx ↦ ?_
    have hcs : |⟪x - x₀, ∇ w x⟫_ℝ| ≤ ‖x - x₀‖ * ‖∇ w x‖ := abs_real_inner_le_norm _ _
    have hmul : |w x| * |⟪x - x₀, ∇ w x⟫_ℝ| ≤ |w x| * (diam * ‖∇ w x‖) :=
      mul_le_mul_of_nonneg_left
        (hcs.trans (mul_le_mul_of_nonneg_right (hdiam x hx) (norm_nonneg _))) (abs_nonneg _)
    calc 2 * w x * ⟪x - x₀, ∇ w x⟫_ℝ
        ≤ |2 * w x * ⟪x - x₀, ∇ w x⟫_ℝ| := le_abs_self _
      _ = 2 * (|w x| * |⟪x - x₀, ∇ w x⟫_ℝ|) := by
          rw [abs_mul, abs_mul, abs_of_pos two_pos]; ring
      _ ≤ 2 * (|w x| * (diam * ‖∇ w x‖)) :=
          mul_le_mul_of_nonneg_left hmul two_pos.le
      _ = 2 * diam * (|w x| * ‖∇ w x‖) := by ring
  have hchain : h_i * ∫ x in polyhedronFacet ν c i₀, w x ^ 2 ∂μHE[finrank ℝ F - 1] ≤
      (finrank ℝ F : ℝ) * (∫ x in openPolyhedron ν c, w x ^ 2) +
        2 * diam * (∫ x in openPolyhedron ν c, |w x| * ‖∇ w x‖) :=
    (mul_le_mul_of_nonneg_right hh_le hfacet_nonneg).trans
      ((facet_width_mul_setIntegral_sq_le hν hdist c hbdd hw hx₀ i₀).trans hbulk_le)
  exact (le_inv_mul_iff₀ hpos).2 hchain

/-- **Exact one-dimensional unit-interval witness.**
On the unit interval `(0, 1) ⊂ EuclideanSpace ℝ (Fin 1)` with anchor `x₀ = 0`, right facet
`i₀ = Sum.inl 0`, `h_i = 1`, `diam = 1`, and constant test function `w ≡ 1`, the facet-wise
`L^2` divergence identity evaluates to `1 = 1` and both `facet_width_mul_setIntegral_sq_le` and
`setIntegral_polyhedronFacet_sq_le` hold with exact equality. -/
theorem unitInterval_polyhedronTrace_witness :
    let ν := unitCubeNormal 1
    let c := unitCubeThreshold 1
    let w : EuclideanSpace ℝ (Fin 1) → ℝ := fun _ ↦ 1
    (∑ i : Fin 1 ⊕ Fin 1, (c i - ⟪(0 : EuclideanSpace ℝ (Fin 1)), ν i⟫_ℝ) *
        ∫ x in polyhedronFacet ν c i, w x ^ 2
          ∂μHE[finrank ℝ (EuclideanSpace ℝ (Fin 1)) - 1] = 1) ∧
    (∫ x in openPolyhedron ν c,
        ((finrank ℝ (EuclideanSpace ℝ (Fin 1)) : ℝ) * w x ^ 2 +
          2 * w x * ⟪x - (0 : EuclideanSpace ℝ (Fin 1)), ∇ w x⟫_ℝ) = 1) ∧
    (∫ x in polyhedronFacet ν c (Sum.inl 0), w x ^ 2
        ∂μHE[finrank ℝ (EuclideanSpace ℝ (Fin 1)) - 1] =
      (1 : ℝ)⁻¹ * ((finrank ℝ (EuclideanSpace ℝ (Fin 1)) : ℝ) *
        (∫ x in openPolyhedron ν c, w x ^ 2) +
        2 * 1 * (∫ x in openPolyhedron ν c, |w x| * ‖∇ w x‖))) := by
  intro ν c w
  have hν : ∀ i, ‖ν i‖ = 1 := norm_unitCubeNormal 1
  have hdist : Pairwise fun i j ↦ ν i ≠ ν j := pairwise_ne_unitCubeNormal 1
  have hbdd : IsBounded (openPolyhedron ν c) :=
    (nonempty_and_isBounded_openPolyhedron_unitCube 1).2
  have hw : ContDiff ℝ 1 w := contDiff_const
  have hgrad0 : ∀ x, ∇ w x = 0 := fun x ↦ (hasGradientAt_const x (1 : ℝ)).gradient
  have hfacet_int : ∀ i : Fin 1 ⊕ Fin 1,
      ∫ x in polyhedronFacet ν c i, w x ^ 2
        ∂μHE[finrank ℝ (EuclideanSpace ℝ (Fin 1)) - 1] = 1 := by
    intro i
    have hfr : finrank ℝ (EuclideanSpace ℝ (Fin 1)) - 1 = 0 := by simp
    rw [hfr]
    simp only [w, one_pow, integral_const, Measure.real, Measure.restrict_apply_univ, smul_eq_mul,
      mul_one]
    rw [euclideanHausdorffMeasure_polyhedronFacet_unitCube (n := 0) i]
    simp
  have hsum_eq : ∑ i : Fin 1 ⊕ Fin 1, (c i - ⟪(0 : EuclideanSpace ℝ (Fin 1)), ν i⟫_ℝ) *
      ∫ x in polyhedronFacet ν c i, w x ^ 2
        ∂μHE[finrank ℝ (EuclideanSpace ℝ (Fin 1)) - 1] = 1 := by
    have hc_inl : c (Sum.inl 0) = 1 := rfl
    have hc_inr : c (Sum.inr 0) = 0 := rfl
    simp only [inner_zero_left, sub_zero, hfacet_int, mul_one, Fintype.sum_sum_type,
      Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, hc_inl, hc_inr]
    norm_num
  have hbulk_eq : ∫ x in openPolyhedron ν c,
      ((finrank ℝ (EuclideanSpace ℝ (Fin 1)) : ℝ) * w x ^ 2 +
        2 * w x * ⟪x - (0 : EuclideanSpace ℝ (Fin 1)), ∇ w x⟫_ℝ) = 1 := by
    rw [← sum_facet_width_mul_setIntegral_sq_eq hν hdist c hbdd hw 0, hsum_eq]
  have hvol_one : ∫ x in openPolyhedron ν c, w x ^ 2 = 1 := by
    have hcongr : ∫ x in openPolyhedron ν c,
        ((finrank ℝ (EuclideanSpace ℝ (Fin 1)) : ℝ) * w x ^ 2 +
          2 * w x * ⟪x - (0 : EuclideanSpace ℝ (Fin 1)), ∇ w x⟫_ℝ) =
        ∫ x in openPolyhedron ν c, w x ^ 2 := by
      refine setIntegral_congr_fun (isOpen_openPolyhedron ν c).measurableSet fun x _ ↦ ?_
      simp [hgrad0 x]
    rw [← hcongr, hbulk_eq]
  have hgrad_int0 : ∫ x in openPolyhedron ν c, |w x| * ‖∇ w x‖ = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun x _ ↦ ?_
    simp [hgrad0 x]
  refine ⟨hsum_eq, hbulk_eq, ?_⟩
  rw [hfacet_int (Sum.inl 0), hvol_one, hgrad_int0]
  simp

end PolyhedronTrace

end FiniteElement

end
