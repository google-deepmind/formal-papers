module

public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Convolution
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import TauCeti.Analysis.InnerProductSpace.Harmonic.Subharmonic
public import TauCeti.Analysis.InnerProductSpace.Harmonic.Weyl

import Mathlib.Analysis.Calculus.FDeriv.Norm
import Mathlib.Analysis.Convex.Deriv
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.Deriv.Second
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Analysis.Convex.Strong
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.InnerProductSpace.Harmonic.MeanValue.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Convolution
import TauCeti.Analysis.PDE.PoissonIntegral.Ball
import TauCeti.Analysis.Sobolev.WeakDeriv.Laplacian
import TauCeti.MeasureTheory.Constructions.HaarToSphere
import TauCeti.MeasureTheory.Group.Integral
import TauCeti.MeasureTheory.Measure.OpenPos
import TauCeti.Topology.MetricSpace.Thickening

/-!
# Distributional Subharmonic Functions and $C^2$/Convexity Bridges

This module develops distributionally subharmonic functions on open subsets of a
finite-dimensional real inner product space $E$ with respect to an additive Haar measure $\mu$,
and establishes the bridges connecting distributional subharmonicity, classical $C^2$
subharmonicity ($\Delta u \ge 0$), convexity, and continuous subharmonicity
(`TauCeti.SubharmonicOn`).

## Main declarations

* `InnerProductSpace.DistributionalSubharmonicOn` (with `_def`, `.mono`, `.congr_ae`, `.add`,
  `.const_smul`, `weaklyHarmonicOn_iff_distributionalSubharmonicOn_and_neg`): distributional
  subharmonicity via nonnegative test functions in $\mathcal{D}(\Omega, \mathbb{R})$.
* `ContDiffOn.distributionalSubharmonicOn_iff_laplacian_nonneg`,
  `ContDiffOn.convexOn_iff_forall_fderiv_fderiv_nonneg`,
  `ContDiffOn.laplacian_nonneg_of_convexOn`: $C^2$ Laplacian and Hessian bridges.
* `TauCeti.SubharmonicOn.le_average_toSphere`, `TauCeti.SubharmonicOn.le_setAverage_ball`,
  `ContDiffOn.subharmonicOn_iff_laplacian_nonneg`: full sphere and ball
  sub-mean-value inequalities and $C^2$ equivalence.
* `InnerProductSpace.subharmonicOn_iff_distributionalSubharmonicOn`,
  `ConvexOn.distributionalSubharmonicOn`: equivalence of continuous and distributional
  subharmonicity, and distributional subharmonicity of arbitrary convex functions.
* `InnerProductSpace.radialMollifier`,
  `TauCeti.SubharmonicOn.exists_smooth_subharmonic_approx`: radial smooth mollification and
  uniform approximation from above by smooth subharmonic functions.
* Planar witnesses on $\mathbb{R}^2$: quadratic convex $\|x\|^2$, non-smooth convex $\|x\|$, and
  non-convex subharmonic $\max(x_0^2 - x_1^2, 0)$.
-/

@[expose] public section

noncomputable section

open InnerProductSpace Laplacian MeasureTheory Metric Set Filter Topology TopologicalSpace
open ContinuousLinearMap (lsmul)
open scoped Distributions Convolution ContDiff ENNReal NNReal

namespace InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] {μ : Measure E} {Ω : Opens E} {u v : E → ℝ}

/-!
## Distributional Subharmonicity: Definition and Basic API
-/

/-- A function `u : E → ℝ` is **distributionally subharmonic** on an open set `Ω` with respect
to `μ` if `u` is locally integrable on `Ω` and `0 ≤ ∫ x, Δ (φ : E → ℝ) x * u x ∂μ`
for every nonnegative test function `φ ∈ 𝓓(Ω, ℝ)`.

Local integrability on `Ω` is included in the definition so that the Bochner integral is well
behaved rather than taking the junk value `0` on non-integrable functions. -/
def DistributionalSubharmonicOn (μ : Measure E) (Ω : Opens E) (u : E → ℝ) : Prop :=
  LocallyIntegrableOn u Ω μ ∧
    ∀ φ : 𝓓(Ω, ℝ), (∀ x, 0 ≤ φ x) → 0 ≤ ∫ x, Δ (φ : E → ℝ) x * u x ∂μ

/-- Definitional characterization of `DistributionalSubharmonicOn`. -/
theorem distributionalSubharmonicOn_def :
    DistributionalSubharmonicOn μ Ω u ↔
      LocallyIntegrableOn u Ω μ ∧
        ∀ φ : 𝓓(Ω, ℝ), (∀ x, 0 ≤ φ x) →
          0 ≤ ∫ x, Δ (φ : E → ℝ) x * u x ∂μ :=
  Iff.rfl

/-- A distributionally subharmonic function on `Ω` is locally integrable on `Ω`. -/
theorem DistributionalSubharmonicOn.locallyIntegrableOn
    (hu : DistributionalSubharmonicOn μ Ω u) : LocallyIntegrableOn u Ω μ :=
  hu.1

/-- The defining integral inequality for a distributionally subharmonic function tested against a
nonnegative test function. -/
theorem DistributionalSubharmonicOn.nonneg_integral_laplacian_mul
    (hu : DistributionalSubharmonicOn μ Ω u) {φ : 𝓓(Ω, ℝ)} (hφ : ∀ x, 0 ≤ φ x) :
    0 ≤ ∫ x, Δ (φ : E → ℝ) x * u x ∂μ :=
  hu.2 φ hφ

/-- Distributional subharmonicity is local: it restricts to every smaller open set `Ω' ≤ Ω`. -/
theorem DistributionalSubharmonicOn.mono {Ω' : Opens E}
    (hu : DistributionalSubharmonicOn μ Ω u) (hΩ : Ω' ≤ Ω) :
    DistributionalSubharmonicOn μ Ω' u :=
  ⟨hu.locallyIntegrableOn.mono_set hΩ, fun φ hφ ↦
    hu.nonneg_integral_laplacian_mul
      (φ := ⟨φ, φ.contDiff, φ.hasCompactSupport, φ.tsupport_subset.trans hΩ⟩) hφ⟩

/-- Modifying a function on a `μ`-null subset of `Ω` preserves distributional subharmonicity. -/
theorem DistributionalSubharmonicOn.congr_ae (hu : DistributionalSubharmonicOn μ Ω u)
    (huv : u =ᵐ[μ.restrict Ω] v) : DistributionalSubharmonicOn μ Ω v := by
  refine ⟨hu.locallyIntegrableOn.congr huv, fun φ hφ ↦ ?_⟩
  have heq :
      (fun x ↦ Δ (φ : E → ℝ) x * u x) =ᵐ[μ] fun x ↦ Δ (φ : E → ℝ) x * v x := by
    filter_upwards [ae_imp_of_ae_restrict huv] with x hx
    by_cases hxΩ : x ∈ (Ω : Set E)
    · rw [hx hxΩ]
    · have hΔ0 : Δ (φ : E → ℝ) x = 0 := image_eq_zero_of_notMem_tsupport fun h ↦
        hxΩ (φ.tsupport_subset (TauCeti.tsupport_laplacian_subset _ h))
      simp [hΔ0]
  rw [← integral_congr_ae heq]
  exact hu.nonneg_integral_laplacian_mul hφ

/-- The zero function is distributionally subharmonic on every open set. -/
@[simp]
theorem distributionalSubharmonicOn_zero : DistributionalSubharmonicOn μ Ω 0 :=
  ⟨locallyIntegrableOn_zero, fun _ _ ↦ by simp⟩

/-- A nonnegative scalar multiple of a distributionally subharmonic function is distributionally
subharmonic. -/
theorem DistributionalSubharmonicOn.const_smul (hu : DistributionalSubharmonicOn μ Ω u)
    {c : ℝ} (hc : 0 ≤ c) : DistributionalSubharmonicOn μ Ω (c • u) := by
  refine ⟨hu.locallyIntegrableOn.smul c, fun φ hφ ↦ ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm _ c, integral_const_mul]
  exact mul_nonneg hc (hu.nonneg_integral_laplacian_mul hφ)

section OpensMeasurable

variable [OpensMeasurableSpace E]

private theorem integrable_laplacian_mul (hu : LocallyIntegrableOn u Ω μ) (φ : 𝓓(Ω, ℝ)) :
    Integrable (fun x ↦ Δ (φ : E → ℝ) x * u x) μ := by
  simpa only [TestFunction.laplacianCLM_apply, smul_eq_mul] using
    TestFunction.integrable_smul (LineDeriv.laplacianCLM ℝ E (𝓓(Ω, ℝ)) φ) hu

/-- The sum of two distributionally subharmonic functions is distributionally subharmonic. -/
theorem DistributionalSubharmonicOn.add (hu : DistributionalSubharmonicOn μ Ω u)
    (hv : DistributionalSubharmonicOn μ Ω v) : DistributionalSubharmonicOn μ Ω (u + v) := by
  refine ⟨hu.locallyIntegrableOn.add hv.locallyIntegrableOn, fun φ hφ ↦ ?_⟩
  simp only [Pi.add_apply, mul_add]
  rw [integral_add (integrable_laplacian_mul hu.locallyIntegrableOn φ)
    (integrable_laplacian_mul hv.locallyIntegrableOn φ)]
  exact add_nonneg (hu.nonneg_integral_laplacian_mul hφ) (hv.nonneg_integral_laplacian_mul hφ)

end OpensMeasurable

section Haar

variable [BorelSpace E] [μ.IsAddHaarMeasure]

/-- Every constant function is distributionally subharmonic on every open set. -/
@[simp]
theorem distributionalSubharmonicOn_const (c : ℝ) :
    DistributionalSubharmonicOn μ Ω (fun _ ↦ c) := by
  refine ⟨locallyIntegrableOn_const _, fun φ _ ↦ ?_⟩
  have h1 : ContDiffOn ℝ 2 (fun _ : E ↦ c) Ω := contDiffOn_const
  have hint := h1.integral_laplacian_smul_eq_integral_smul_laplacian (μ := μ) φ
  simp only [smul_eq_mul, laplacian_const, Pi.zero_apply, mul_zero, integral_zero] at hint
  rw [hint]

end Haar

/-- Every weakly harmonic real-valued function is distributionally subharmonic. -/
theorem _root_.TauCeti.WeaklyHarmonicOn.distributionalSubharmonicOn
    (hu : TauCeti.WeaklyHarmonicOn μ Ω u) : DistributionalSubharmonicOn μ Ω u :=
  ⟨hu.locallyIntegrableOn, fun φ _ ↦ by
    simpa only [smul_eq_mul] using (hu.integral_laplacian_smul_eq_zero φ).ge⟩

/-- A function `u` is weakly harmonic on `Ω` if and only if both `u` and `-u` are
distributionally subharmonic on `Ω`. -/
theorem weaklyHarmonicOn_iff_distributionalSubharmonicOn_and_neg [OpensMeasurableSpace E] :
    TauCeti.WeaklyHarmonicOn μ Ω u ↔
      DistributionalSubharmonicOn μ Ω u ∧ DistributionalSubharmonicOn μ Ω (-u) := by
  refine ⟨fun hu ↦
    ⟨hu.distributionalSubharmonicOn, hu.neg.distributionalSubharmonicOn⟩, ?_⟩
  rintro ⟨hu, hnu⟩
  refine TauCeti.weaklyHarmonicOn_iff.2 ⟨hu.locallyIntegrableOn, fun φ ↦ ?_⟩
  have hpos : ∀ ψ : 𝓓(Ω, ℝ), (∀ x, 0 ≤ ψ x) →
      ∫ x, Δ (ψ : E → ℝ) x * u x ∂μ = 0 := by
    intro ψ hψ
    have h2 := hnu.nonneg_integral_laplacian_mul hψ
    simp only [Pi.neg_apply, mul_neg, integral_neg, neg_nonneg] at h2
    exact le_antisymm h2 (hu.nonneg_integral_laplacian_mul hψ)
  -- Decompose `φ` as `(φ + C • χ) - C • χ` with both terms nonnegative.
  obtain ⟨χ, hχs, hχr, hχ1, hχc, hχΩ⟩ :=
    φ.hasCompactSupport.isCompact.exists_contDiff_cutoff Ω.isOpen φ.tsupport_subset
  obtain ⟨M, hM⟩ := φ.hasCompactSupport.isCompact.exists_bound_of_continuousOn
    φ.contDiff.continuous.continuousOn
  set C : ℝ := max M 0
  let χD : 𝓓(Ω, ℝ) := ⟨χ, hχs, hχc, hχΩ⟩
  have hχD_nonneg : ∀ x, 0 ≤ (C • χD) x :=
    fun x ↦ mul_nonneg (le_max_right M 0) (hχr ⟨x, rfl⟩).1
  have hφ_nonneg : ∀ x, 0 ≤ (φ + C • χD) x := fun x ↦ by
    by_cases hx : x ∈ tsupport (φ : E → ℝ)
    · have h1 : χ x = 1 := interior_subset (hχ1 hx)
      have hMle : ‖φ x‖ ≤ C := (hM x hx).trans (le_max_left M 0)
      have hle := (abs_le.1 (by simpa [Real.norm_eq_abs] using hMle)).1
      simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, χD, TestFunction.coe_mk, h1, mul_one]; linarith
    · simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, χD, TestFunction.coe_mk, image_eq_zero_of_notMem_tsupport hx, zero_add]
      exact mul_nonneg (le_max_right M 0) (hχr ⟨x, rfl⟩).1
  have hsum := hpos (φ + C • χD) hφ_nonneg
  have hΔ : ∀ x, Δ ((φ + C • χD : 𝓓(Ω, ℝ)) : E → ℝ) x =
      Δ (φ : E → ℝ) x + Δ ((C • χD : 𝓓(Ω, ℝ)) : E → ℝ) x := fun x ↦
    (φ.contDiff.of_le (by simp)).contDiffAt.laplacian_add
      ((C • χD).contDiff.of_le (by simp)).contDiffAt
  simp only [hΔ, add_mul] at hsum
  rw [integral_add (integrable_laplacian_mul hu.locallyIntegrableOn φ)
    (integrable_laplacian_mul hu.locallyIntegrableOn (C • χD)),
    hpos (C • χD) hχD_nonneg, add_zero] at hsum
  simpa only [smul_eq_mul] using hsum

/-- Subtracting a weakly harmonic function from a distributionally subharmonic function preserves
distributional subharmonicity. -/
theorem DistributionalSubharmonicOn.sub_weaklyHarmonicOn [OpensMeasurableSpace E]
    (hu : DistributionalSubharmonicOn μ Ω u) {h : E → ℝ}
    (hh : TauCeti.WeaklyHarmonicOn μ Ω h) : DistributionalSubharmonicOn μ Ω (u - h) := by
  rw [sub_eq_add_neg]
  exact hu.add hh.neg.distributionalSubharmonicOn

/-!
## $C^2$ Subharmonicity and Convexity Bridges
-/

section C2Bridge

variable [BorelSpace E] [μ.IsAddHaarMeasure]

/-- A $C^2$ function on `Ω` with nonnegative Laplacian on `Ω` is distributionally subharmonic on
`Ω`. -/
theorem _root_.ContDiffOn.distributionalSubharmonicOn_of_laplacian_nonneg
    (hu : ContDiffOn ℝ 2 u Ω) (hΔ : ∀ x ∈ (Ω : Set E), 0 ≤ Δ u x) :
    DistributionalSubharmonicOn μ Ω u := by
  refine ⟨hu.continuousOn.locallyIntegrableOn Ω.isOpen.measurableSet, fun φ hφ ↦ ?_⟩
  have hgreen := hu.integral_laplacian_smul_eq_integral_smul_laplacian (μ := μ) φ
  simp only [smul_eq_mul] at hgreen
  rw [hgreen]
  refine integral_nonneg fun x ↦ ?_
  by_cases hx : x ∈ (Ω : Set E)
  · exact mul_nonneg (hφ x) (hΔ x hx)
  · have hφ0 : φ x = 0 := φ.zero_on_compl hx
    simp [hφ0]

/-- A $C^2$ function on `Ω` that is distributionally subharmonic on `Ω` has nonnegative Laplacian
at every point of `Ω`. -/
theorem DistributionalSubharmonicOn.laplacian_nonneg_of_contDiffOn
    (hsub : DistributionalSubharmonicOn μ Ω u) (hu : ContDiffOn ℝ 2 u Ω) :
    ∀ x ∈ (Ω : Set E), 0 ≤ Δ u x := by
  intro x hx
  by_contra! hlt
  have hcont : ContinuousOn (Δ u) Ω := hu.continuousOn_laplacian Ω.isOpen
  obtain ⟨r, hr, hrΩ⟩ := Metric.isOpen_iff.1 Ω.isOpen x hx
  obtain ⟨s, hs, hslt⟩ := Metric.mem_nhds_iff.1
    ((hcont.continuousAt (Ω.isOpen.mem_nhds hx)).eventually (gt_mem_nhds hlt))
  set R := min r s / 2
  have hR : 0 < R := half_pos (lt_min hr hs)
  have hRrs : R < min r s := half_lt_self (lt_min hr hs)
  have hRΩ : closedBall x R ⊆ (Ω : Set E) :=
    (closedBall_subset_ball hRrs).trans ((ball_subset_ball (min_le_left r s)).trans hrΩ)
  let b : ContDiffBump x := ⟨R / 2, R, half_pos hR, half_lt_self hR⟩
  let φ : 𝓓(Ω, ℝ) :=
    ⟨b, b.contDiff, b.hasCompactSupport, by rw [b.tsupport_eq]; exact hRΩ⟩
  have hgreen := hu.integral_laplacian_smul_eq_integral_smul_laplacian (μ := μ) φ
  simp only [smul_eq_mul] at hgreen
  have hint_nonneg : 0 ≤ ∫ y, φ y * Δ u y ∂μ :=
    hgreen ▸ hsub.nonneg_integral_laplacian_mul fun y ↦ b.nonneg' y
  have hnonpos : ∀ y, φ y * Δ u y ≤ 0 := fun y ↦ by
    by_cases hy : y ∈ closedBall x R
    · exact mul_nonpos_of_nonneg_of_nonpos (b.nonneg' y)
        (hslt ((closedBall_subset_ball hRrs).trans (ball_subset_ball (min_le_right r s)) hy)).le
    · have hφ0 : φ y = 0 := image_eq_zero_of_notMem_tsupport
        (by change y ∉ tsupport (b : E → ℝ); rwa [b.tsupport_eq])
      simp [hφ0]
  have hprod_cont : Continuous (fun y ↦ -(φ y * Δ u y)) :=
    ((φ.contDiff.continuous.continuousOn).mul hcont).neg.continuous_of_tsupport_subset Ω.isOpen
      fun y hy ↦ φ.tsupport_subset (tsupport_mul_subset_left (f := (φ : E → ℝ)) (g := Δ u)
        ((tsupport_neg _).subset hy))
  have hae : (fun y ↦ -(φ y * Δ u y)) =ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun y ↦ neg_nonneg.mpr (hnonpos y))
      (hprod_cont.integrable_of_hasCompactSupport (φ.hasCompactSupport.mul_right).neg)).1
      (by
        rw [integral_neg]
        exact neg_eq_zero.mpr (le_antisymm (integral_nonpos hnonpos) hint_nonneg))
  have hae_univ : (fun y ↦ -(φ y * Δ u y)) =ᵐ[μ.restrict univ] 0 := by
    simpa only [Measure.restrict_univ] using hae
  have hx0 : -(φ x * Δ u x) = 0 := Measure.eqOn_open_of_ae_eq hae_univ isOpen_univ
    hprod_cont.continuousOn continuousOn_const (mem_univ x)
  have hφx : φ x = 1 := b.one_of_mem_closedBall (mem_closedBall_self (half_pos hR).le)
  simp only [hφx, one_mul, neg_eq_zero] at hx0
  exact hlt.ne hx0

/-- For a $C^2$ function on `Ω`, distributional subharmonicity on `Ω` is equivalent to
nonnegativity of the Laplacian on `Ω`. -/
theorem _root_.ContDiffOn.distributionalSubharmonicOn_iff_laplacian_nonneg
    (hu : ContDiffOn ℝ 2 u Ω) :
    DistributionalSubharmonicOn μ Ω u ↔ ∀ x ∈ (Ω : Set E), 0 ≤ Δ u x :=
  ⟨fun h ↦ h.laplacian_nonneg_of_contDiffOn hu,
    fun h ↦ hu.distributionalSubharmonicOn_of_laplacian_nonneg h⟩

end C2Bridge

section C2Convexity

omit [FiniteDimensional ℝ E] [MeasurableSpace E] in
/-- A $C^2$ function on a convex open set `Ω` with nonnegative second directional derivatives
`D²u(x)(v, v) ≥ 0` everywhere on `Ω` is convex on `Ω`. -/
theorem _root_.ContDiffOn.convexOn_of_forall_fderiv_fderiv_nonneg
    (hΩ : Convex ℝ (Ω : Set E)) (hu : ContDiffOn ℝ 2 u Ω)
    (hhes : ∀ x ∈ (Ω : Set E), ∀ v : E, 0 ≤ fderiv ℝ (fderiv ℝ u) x v v) :
    ConvexOn ℝ (Ω : Set E) u := by
  refine ⟨hΩ, fun x hx y hy a b ha hb hab ↦ ?_⟩
  let γ : ℝ → E := fun t ↦ x + t • (y - x)
  have hγ_smooth : ContDiff ℝ 2 γ := contDiff_const.add (contDiff_id.smul contDiff_const)
  have hIcc : Icc (0 : ℝ) 1 ⊆ γ ⁻¹' (Ω : Set E) := fun t ht ↦ by
    have hseg : γ t = (1 - t) • x + t • y := by
      simp only [γ, smul_sub, sub_smul, one_smul]; abel
    rw [mem_preimage, hseg]; exact hΩ hx hy (sub_nonneg.mpr ht.2) ht.1 (by ring)
  let g : ℝ → ℝ := u ∘ γ
  have hopen : IsOpen (γ ⁻¹' (Ω : Set E)) := Ω.isOpen.preimage hγ_smooth.continuous
  have hg_cd : ContDiffOn ℝ 2 g (γ ⁻¹' (Ω : Set E)) :=
    hu.comp hγ_smooth.contDiffOn fun _ h ↦ h
  have hg_diff2 : DifferentiableOn ℝ (deriv g) (interior (Icc (0 : ℝ) 1)) := fun t ht ↦
    (((hg_cd.contDiffAt (hopen.mem_nhds (hIcc (interior_subset ht)))).derivWithin (m := 1)
      (by norm_num)).differentiableAt one_ne_zero).differentiableWithinAt
  have hg_d2_nonneg : ∀ t ∈ interior (Icc (0 : ℝ) 1), 0 ≤ deriv^[2] g t := fun t ht ↦ by
    have htΩ : γ t ∈ (Ω : Set E) := hIcc (interior_subset ht)
    have hcomp := TauCeti.iteratedDeriv_two_comp (f := u) (γ := γ) (t := t)
      (hu.contDiffAt (Ω.isOpen.mem_nhds htΩ)) hγ_smooth.contDiffAt
    have hγ' : deriv γ t = y - x := by
      have h1 :
          HasDerivAt (fun s : ℝ ↦ x + s • (y - x)) ((0 : E) + (1 : ℝ) • (y - x)) t :=
        (hasDerivAt_const t x).add ((hasDerivAt_id' t).smul_const (y - x))
      simpa [γ] using h1.deriv
    have hγ'' : iteratedDeriv 2 γ t = 0 := by simp [γ, TauCeti.iteratedDeriv_two_const_add_smul]
    rw [← iteratedDeriv_eq_iterate]; rw [hγ', hγ'', map_zero, add_zero] at hcomp
    exact hcomp ▸ hhes (γ t) htΩ (y - x)
  have hg_conv := convexOn_of_deriv2_nonneg (convex_Icc (0 : ℝ) 1)
    (hg_cd.continuousOn.mono hIcc)
    ((hg_cd.differentiableOn (by norm_num)).mono (interior_subset.trans hIcc))
    hg_diff2 hg_d2_nonneg
  have hpt : γ (a • (0 : ℝ) + b • (1 : ℝ)) = a • x + b • y := by
    simp only [γ, smul_eq_mul, mul_zero, mul_one, zero_add, smul_sub]
    calc x + (b • y - b • x) = (1 - b) • x + b • y := by rw [sub_smul, one_smul]; abel
      _ = a • x + b • y := by rw [show 1 - b = a by linarith]
  simpa only [g, Function.comp_apply, hpt, show γ 0 = x by simp [γ],
    show γ 1 = y by simp [γ]] using
      hg_conv.2 (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) ha hb hab

omit [FiniteDimensional ℝ E] [MeasurableSpace E] in
/-- A $C^2$ function on a convex open set `Ω` is convex on `Ω` if and only if its second
directional derivatives `D²u(x)(v, v)` are nonnegative for all `x ∈ Ω` and `v : E`. -/
theorem _root_.ContDiffOn.convexOn_iff_forall_fderiv_fderiv_nonneg
    (hΩ : Convex ℝ (Ω : Set E)) (hu : ContDiffOn ℝ 2 u Ω) :
    ConvexOn ℝ (Ω : Set E) u ↔
      ∀ x ∈ (Ω : Set E), ∀ v : E, 0 ≤ fderiv ℝ (fderiv ℝ u) x v v :=
  ⟨fun hc x hx ↦ hc.fderiv_fderiv_self_nonneg (Ω.isOpen.mem_nhds hx)
      (eventually_of_mem (Ω.isOpen.mem_nhds hx) fun y hy ↦
        (hu.contDiffAt (Ω.isOpen.mem_nhds hy)).differentiableAt (by norm_num)),
    fun hh ↦ hu.convexOn_of_forall_fderiv_fderiv_nonneg hΩ hh⟩

omit [MeasurableSpace E] in
/-- A $C^2$ convex function on an open set `Ω` has nonnegative Laplacian at every point of `Ω`. -/
theorem _root_.ContDiffOn.laplacian_nonneg_of_convexOn (hu : ContDiffOn ℝ 2 u Ω)
    (hconv : ConvexOn ℝ (Ω : Set E) u) : ∀ x ∈ (Ω : Set E), 0 ≤ Δ u x := by
  intro x hx
  rw [TauCeti.laplacian_eq_traceL, ContinuousLinearMap.traceL_apply]
  exact Finset.sum_nonneg fun i _ ↦
    hconv.fderiv_fderiv_self_nonneg (Ω.isOpen.mem_nhds hx)
      (eventually_of_mem (Ω.isOpen.mem_nhds hx) fun y hy ↦
        (hu.contDiffAt (Ω.isOpen.mem_nhds hy)).differentiableAt (by norm_num))
      (stdOrthonormalBasis ℝ E i)

/-- A $C^2$ convex function on an open set `Ω` is distributionally subharmonic on `Ω`. -/
theorem _root_.ContDiffOn.distributionalSubharmonicOn_of_convexOn [BorelSpace E]
    [μ.IsAddHaarMeasure] (hu : ContDiffOn ℝ 2 u Ω) (hconv : ConvexOn ℝ (Ω : Set E) u) :
    DistributionalSubharmonicOn μ Ω u :=
  hu.distributionalSubharmonicOn_of_laplacian_nonneg (hu.laplacian_nonneg_of_convexOn hconv)

end C2Convexity

end InnerProductSpace

/-!
## Full Sub-Mean-Value Inequality and $C^2$ Equivalence for `TauCeti.SubharmonicOn`
-/

namespace TauCeti

open InnerProductSpace Laplacian MeasureTheory Metric Set Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {u : E → ℝ} {U : Set E}

/-- **Full sphere sub-mean-value inequality (integral form).** If `u` is continuous subharmonic
on `U` and `closedBall x₀ R ⊆ U` with `0 ≤ R`, then
`μ.toSphere.real univ * u x₀ ≤ ∫ θ ∈ S, u (x₀ + R • θ) ∂μ.toSphere`. -/
theorem SubharmonicOn.mul_le_integral_toSphere (hu : SubharmonicOn u U)
    {x₀ : E} {R : ℝ} (hR : 0 ≤ R) (hsub : closedBall x₀ R ⊆ U) :
    μ.toSphere.real univ * u x₀ ≤
      ∫ θ : sphere (0 : E) 1, u (x₀ + R • (θ : E)) ∂μ.toSphere := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · have : IsEmpty (sphere (0 : E) 1) :=
      ⟨fun θ ↦ by simpa [Subsingleton.elim (θ : E) 0] using norm_eq_of_mem_sphere θ⟩
    simp [integral_of_isEmpty, Measure.eq_zero_of_isEmpty]
  rcases hR.eq_or_lt with rfl | hR
  · simp [integral_const]
  obtain ⟨h, hh, hhc, hhu⟩ :=
    exists_harmonicOnNhd_ball_continuousOn_closedBall_eqOn_sphere
      (hu.continuousOn.mono (sphere_subset_closedBall.trans hsub))
  have hle_center : u x₀ ≤ h x₀ :=
    (hu.mono (ball_subset_closedBall.trans hsub)).le_of_le_sphere
      (hu.continuousOn.mono hsub) hh hhc (fun y hy ↦ (hhu hy).ge) x₀ (mem_closedBall_self hR.le)
  have hΦc : ContinuousOn (fun s : ℝ ↦ ∫ θ : sphere (0 : E) 1,
      h (x₀ + s • (θ : E)) ∂μ.toSphere) (Icc 0 R) :=
    (hhc.comp (continuousOn_const.add continuousOn_id) fun y hy ↦ by
      simpa [mem_closedBall, dist_eq_norm] using hy).integral_toSphere_smul
  have hconst : ∀ s ∈ Ioo (0 : ℝ) R,
      ∫ θ : sphere (0 : E) 1, h (x₀ + s • (θ : E)) ∂μ.toSphere =
        μ.toSphere.real univ * h x₀ := fun s hs ↦ by
    simpa [smul_eq_mul] using (hh.mono (closedBall_subset_ball hs.2)).integral_toSphere_eq
      (μ := μ) hs.1.le
  have hlim : Tendsto (fun s : ℝ ↦ ∫ θ : sphere (0 : E) 1,
      h (x₀ + s • (θ : E)) ∂μ.toSphere) (𝓝[<] R)
      (𝓝 (∫ θ : sphere (0 : E) 1, h (x₀ + R • (θ : E)) ∂μ.toSphere)) :=
    ((continuousWithinAt_Ioo_iff_Iio hR).mp
      ((hΦc R ⟨hR.le, le_rfl⟩).mono Ioo_subset_Icc_self)).tendsto
  have hlim_const : Tendsto
      (fun s : ℝ ↦ ∫ θ : sphere (0 : E) 1, h (x₀ + s • (θ : E)) ∂μ.toSphere)
      (𝓝[<] R) (𝓝 (μ.toSphere.real univ * h x₀)) := tendsto_const_nhds.congr'
    (eventually_of_mem (Ioo_mem_nhdsLT hR) fun s hs ↦ (hconst s hs).symm)
  have hR_u : ∫ θ : sphere (0 : E) 1, h (x₀ + R • (θ : E)) ∂μ.toSphere =
      ∫ θ : sphere (0 : E) 1, u (x₀ + R • (θ : E)) ∂μ.toSphere :=
    integral_congr_ae (ae_of_all _ fun θ ↦ hhu (by
      rw [mem_sphere, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_eq_of_mem_sphere θ,
        mul_one, Real.norm_of_nonneg hR.le]))
  calc μ.toSphere.real univ * u x₀ ≤ μ.toSphere.real univ * h x₀ :=
        mul_le_mul_of_nonneg_left hle_center measureReal_nonneg
    _ = ∫ θ : sphere (0 : E) 1, u (x₀ + R • (θ : E)) ∂μ.toSphere :=
        (tendsto_nhds_unique hlim_const hlim).trans hR_u

/-- **Full sphere sub-mean-value inequality (average form).** If `u` is continuous subharmonic
on `U` and `closedBall x₀ R ⊆ U` with `0 ≤ R`, then `u x₀` is at most the sphere average of
`u` over `sphere x₀ R`. -/
theorem SubharmonicOn.le_average_toSphere [Nontrivial E] (hu : SubharmonicOn u U)
    {x₀ : E} {R : ℝ} (hR : 0 ≤ R) (hsub : closedBall x₀ R ⊆ U) :
    u x₀ ≤ ⨍ θ : sphere (0 : E) 1, u (x₀ + R • (θ : E)) ∂μ.toSphere := by
  have : NeZero μ.toSphere := ⟨μ.toSphere_ne_zero⟩
  have hpos : 0 < μ.toSphere.real univ := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos (Measure.measure_univ_ne_zero.mpr μ.toSphere_ne_zero)
      (measure_lt_top (μ := μ.toSphere) (s := univ)).ne
  rw [average_eq, smul_eq_mul, le_inv_mul_iff₀ hpos]
  exact hu.mul_le_integral_toSphere hR hsub

/-- **Full ball sub-mean-value inequality (integral form).** If `u` is continuous subharmonic on
`U` and `closedBall x₀ R ⊆ U`, then
`μ.real (ball x₀ R) * u x₀ ≤ ∫ y in ball x₀ R, u y ∂μ`. -/
theorem SubharmonicOn.mul_le_setIntegral_ball (hu : SubharmonicOn u U)
    {x₀ : E} {R : ℝ} (hsub : closedBall x₀ R ⊆ U) :
    μ.real (ball x₀ R) * u x₀ ≤ ∫ y in ball x₀ R, u y ∂μ := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · rw [setIntegral_congr_fun measurableSet_ball (g := fun _ ↦ u x₀)
      fun y _ ↦ congrArg u (Subsingleton.elim y x₀), setIntegral_const, smul_eq_mul]
  rcases le_or_gt R 0 with hR | hR
  · rw [ball_eq_empty.2 hR]; simp
  have huc : ContinuousOn (fun y ↦ u (x₀ + y)) (closedBall (0 : E) R) :=
    (hu.continuousOn.mono hsub).comp (continuousOn_const.add continuousOn_id) fun y hy ↦ by
      simpa [mem_closedBall, dist_eq_norm] using hy
  have hint : IntegrableOn (fun y ↦ u (y + x₀)) (ball (0 : E) R) μ :=
    (((hu.continuousOn.mono hsub).comp (continuousOn_id.add continuousOn_const) fun y hy ↦ by
      simpa [mem_closedBall, dist_eq_norm, add_comm] using hy).integrableOn_compact
      (isCompact_closedBall 0 R)).mono_set ball_subset_closedBall
  have hcont : ContinuousOn (fun s : ℝ ↦ s ^ (Module.finrank ℝ E - 1) *
      ∫ θ : sphere (0 : E) 1, u (x₀ + s • (θ : E)) ∂μ.toSphere) (Icc 0 R) :=
    (continuousOn_pow _).mul huc.integral_toSphere_smul
  have hpow : IntegrableOn (fun s : ℝ ↦ s ^ (Module.finrank ℝ E - 1)) (Ioo 0 R) :=
    (continuous_pow _).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hint_ball :
      ∫ y in ball x₀ R, u y ∂μ = ∫ s in Ioo 0 R, s ^ (Module.finrank ℝ E - 1) *
        ∫ θ : sphere (0 : E) 1, u (x₀ + s • (θ : E)) ∂μ.toSphere := by
    rw [setIntegral_ball_eq_setIntegral_ball_zero_add u x₀ R,
      setIntegral_ball_zero_eq_integral_Ioo (μ := μ) hint]
    refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
    simp [add_comm, smul_eq_mul]
  rw [Measure.addHaar_real_ball_center μ x₀ R,
    ← integral_Ioo_pow_mul_toSphere_real_univ (μ := μ), mul_assoc,
    ← integral_mul_const, hint_ball]
  refine setIntegral_mono_on (hpow.mul_const _)
    ((hcont.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self) measurableSet_Ioo
    fun s hs ↦ mul_le_mul_of_nonneg_left
      (hu.mul_le_integral_toSphere hs.1.le ((closedBall_subset_closedBall hs.2.le).trans hsub))
      (pow_nonneg hs.1.le _)

/-- **Full ball sub-mean-value inequality (average form).** If `u` is continuous subharmonic
on `U` and `closedBall x₀ R ⊆ U` with `0 < R`, then
`u x₀ ≤ ⨍ y in ball x₀ R, u y ∂μ`. -/
theorem SubharmonicOn.le_setAverage_ball (hu : SubharmonicOn u U)
    {x₀ : E} {R : ℝ} (hR : 0 < R) (hsub : closedBall x₀ R ⊆ U) :
    u x₀ ≤ ⨍ y in ball x₀ R, u y ∂μ := by
  have hpos : 0 < μ.real (ball x₀ R) := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos (measure_ball_pos μ x₀ hR).ne' measure_ball_lt_top.ne
  rw [setAverage_eq, smul_eq_mul, le_inv_mul_iff₀ hpos]
  exact hu.mul_le_setIntegral_ball hsub

/-- A $C^2$ continuous subharmonic function on an open set `U` has nonnegative Laplacian at every
point of `U`. -/
theorem SubharmonicOn.laplacian_nonneg_of_contDiffOn (hu : SubharmonicOn u U) (hU : IsOpen U)
    (hcd : ContDiffOn ℝ 2 u U) : ∀ x ∈ U, 0 ≤ Δ u x := by
  intro x hx
  rcases subsingleton_or_nontrivial E with hE | hE
  · have hconst : u = fun _ ↦ u x := funext fun y ↦ congrArg u (Subsingleton.elim y x)
    rw [hconst, laplacian_const]
    rfl
  by_contra! hlt
  let μ : Measure E := volume
  set d := Module.finrank ℝ E
  have hd : 0 < (d : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  have hcont : ContinuousOn (Δ u) U := hcd.continuousOn_laplacian hU
  obtain ⟨r, hr, hrΩ⟩ := Metric.isOpen_iff.1 hU x hx
  obtain ⟨s, hs, hslt⟩ := Metric.mem_nhds_iff.1
    ((hcont.continuousAt (hU.mem_nhds hx)).eventually
      (gt_mem_nhds (by linarith : Δ u x < Δ u x / 2)))
  set R := min r s / 2
  have hR : 0 < R := half_pos (lt_min hr hs)
  have hRU : ball x R ⊆ U :=
    (ball_subset_ball ((half_lt_self (lt_min hr hs)).le.trans (min_le_left r s))).trans hrΩ
  have hRs : ball x R ⊆ ball x s :=
    ball_subset_ball ((half_lt_self (lt_min hr hs)).le.trans (min_le_right r s))
  set c : ℝ := (-Δ u x) / (4 * (d : ℝ))
  have hc : 0 < c := div_pos (neg_pos.mpr hlt) (by positivity)
  let w : E → ℝ := fun y ↦ -(u y + c * ‖y - x‖ ^ 2)
  have hq_cd : ContDiff ℝ 2 (fun y : E ↦ c * ‖y - x‖ ^ 2) :=
    contDiff_const.mul ((contDiff_id.sub contDiff_const).norm_sq ℝ)
  have hw_cd : ContDiffOn ℝ 2 w (ball x R) := ((hcd.mono hRU).add hq_cd.contDiffOn).neg
  have hΔnorm :
      ∀ y : E, Δ (fun z : E ↦ c * ‖z - x‖ ^ 2) y = 2 * (d : ℝ) * c := fun y ↦ by
    have hsmul : (fun z : E ↦ c * ‖z - x‖ ^ 2) = c • (fun z : E ↦ ‖z - x‖ ^ 2) := rfl
    have hq : ContDiffAt ℝ 2 (fun z : E ↦ ‖z - x‖ ^ 2) y :=
      ((contDiff_id.sub contDiff_const).norm_sq ℝ).contDiffAt
    rw [hsmul, laplacian_smul c hq]
    change c * Δ (fun z : E ↦ ‖z - x‖ ^ 2) y = 2 * (d : ℝ) * c
    have htr : (fun z : E ↦ ‖z - x‖ ^ 2) = fun z ↦ ‖z + (-x)‖ ^ 2 := by
      ext z; rw [sub_eq_add_neg]
    rw [htr, laplacian_comp_add_right (fun z : E ↦ ‖z‖ ^ 2) (-x)]
    dsimp only; rw [laplacian_norm_sq]; simp [d]; ring
  have hΔw : ∀ y ∈ ball x R, 0 ≤ Δ w y := fun y hy ↦ by
    have hsum : Δ w y = -(Δ u y + 2 * (d : ℝ) * c) := by
      rw [show w = -(u + fun z : E ↦ c * ‖z - x‖ ^ 2) by rfl, laplacian_neg,
        Pi.neg_apply, (hcd.contDiffAt (hU.mem_nhds (hRU hy))).laplacian_add hq_cd.contDiffAt,
        hΔnorm]
    rw [hsum, neg_nonneg]
    have hy1 : Δ u y < Δ u x / 2 := hslt (hRs hy)
    have h2dc : 2 * (d : ℝ) * c = -Δ u x / 2 := by simp only [c]; field_simp; ring
    linarith
  have hsmall : ∀ ρ ∈ Ioo (0 : ℝ) R, ⨍ y in ball x ρ, u y ∂μ < u x := fun ρ hρ ↦ by
    have hρR : closedBall x ρ ⊆ ball x R := closedBall_subset_ball hρ.2
    have hw_avg : w x ≤ ⨍ y in ball x ρ, w y ∂μ := le_setAverage_ball_of_laplacian_nonneg
      (hw_cd.mono (ball_subset_closedBall.trans hρR)) (hw_cd.continuousOn.mono hρR)
      (fun y hy ↦ hΔw y (hρR (ball_subset_closedBall hy))) hρ.1
    have hui : IntegrableOn u (ball x ρ) μ :=
      ((hu.continuousOn.mono (hρR.trans hRU)).integrableOn_compact
        (isCompact_closedBall x ρ)).mono_set ball_subset_closedBall
    have hni : IntegrableOn (fun y : E ↦ c * ‖y - x‖ ^ 2) (ball x ρ) μ :=
      (hq_cd.continuous.continuousOn.integrableOn_compact
        (isCompact_closedBall x ρ)).mono_set ball_subset_closedBall
    have hw_eq : ⨍ y in ball x ρ, w y ∂μ =
        -(⨍ y in ball x ρ, u y ∂μ + ⨍ y in ball x ρ, c * ‖y - x‖ ^ 2 ∂μ) := by
      change ⨍ y in ball x ρ, (-(u + fun z ↦ c * ‖z - x‖ ^ 2)) y ∂μ = _
      rw [average_neg, average_add hui hni]
    have hpos_int : 0 < ⨍ y in ball x ρ, c * ‖y - x‖ ^ 2 ∂μ := by
      have hμ : 0 < μ.real (ball x ρ) := by
        rw [measureReal_def]
        exact ENNReal.toReal_pos (measure_ball_pos μ x hρ.1).ne' measure_ball_lt_top.ne
      rw [setAverage_eq, smul_eq_mul, mul_pos_iff_of_pos_left (inv_pos.mpr hμ)]
      obtain ⟨v, hv⟩ := exists_ne x
      have hvx : v - x ≠ 0 := sub_ne_zero.mpr hv
      let y₀ : E := x + (ρ / (2 * ‖v - x‖)) • (v - x)
      have hy₀_mem : y₀ ∈ ball x ρ := by
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg (div_nonneg hρ.1.le (mul_nonneg two_pos.le (norm_nonneg _)))]
        have hnv : ‖v - x‖ ≠ 0 := norm_ne_zero_iff.mpr hvx
        calc ρ / (2 * ‖v - x‖) * ‖v - x‖ = ρ / 2 := by field_simp
          _ < ρ := half_lt_self hρ.1
      have hy₀_ne : y₀ ≠ x := fun heq ↦ by
        have hzero : (ρ / (2 * ‖v - x‖)) • (v - x) = 0 := by simpa [y₀] using heq
        rcases smul_eq_zero.mp hzero with h0 | h0
        · exact (div_pos hρ.1 (mul_pos two_pos (norm_pos_iff.mpr hvx))).ne' h0
        · exact hvx h0
      by_contra! hle
      have hint0 : ∫ y in ball x ρ, c * ‖y - x‖ ^ 2 ∂μ = 0 :=
        le_antisymm hle (setIntegral_nonneg measurableSet_ball fun y _ ↦ by positivity)
      have hae := (integral_eq_zero_iff_of_nonneg_ae
        (ae_of_all _ fun y ↦ by positivity) hni).1 hint0
      have heq0 : c * ‖y₀ - x‖ ^ 2 = 0 := Measure.eqOn_open_of_ae_eq hae isOpen_ball
        hq_cd.continuous.continuousOn continuousOn_const hy₀_mem
      exact (mul_pos hc (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hy₀_ne)))).ne' heq0
    rw [show w x = -u x by simp [w], hw_eq] at hw_avg
    linarith
  obtain ⟨ρ, hle, hρ⟩ :=
    ((hu.frequently_le_setAverage x hx).and_eventually (Ioo_mem_nhdsGT hR)).exists
  exact (hsmall ρ hρ).not_ge hle

/-- For a $C^2$ function on an open set `U`, `TauCeti.SubharmonicOn u U` is equivalent to
nonnegativity of the Laplacian on `U`. -/
theorem _root_.ContDiffOn.subharmonicOn_iff_laplacian_nonneg (hU : IsOpen U)
    (hcd : ContDiffOn ℝ 2 u U) : SubharmonicOn u U ↔ ∀ x ∈ U, 0 ≤ Δ u x :=
  ⟨fun hu ↦ hu.laplacian_nonneg_of_contDiffOn hU hcd, hcd.subharmonicOn_of_laplacian_nonneg hU⟩

end TauCeti

/-!
## Mollification, Radial Majorization, and Equivalence of Subharmonicity Notions
-/

namespace InnerProductSpace

open TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {Ω : Opens E} {u : E → ℝ}

/-- Distributional subharmonicity with respect to any additive Haar measure `μ` is equivalent to
distributional subharmonicity with respect to `volume`. -/
theorem distributionalSubharmonicOn_iff_volume :
    DistributionalSubharmonicOn μ Ω u ↔ DistributionalSubharmonicOn volume Ω u := by
  let a : ℝ≥0 := Measure.addHaarScalarFactor μ volume
  have ha : 0 < (a : ℝ) := Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure μ volume
  have ha_ne : (a : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 (NNReal.coe_ne_zero.1 ha.ne')
  have hμ : μ = (a : ℝ≥0∞) • volume := by
    simpa only [a, Measure.coe_nnreal_smul] using Measure.isAddLeftInvariant_eq_smul μ volume
  have hloc : LocallyIntegrableOn u Ω μ ↔ LocallyIntegrableOn u Ω volume := by
    constructor <;> intro h x hx <;> obtain ⟨s, hs, hs_int⟩ := h x hx
    · exact ⟨s, hs, by rwa [IntegrableOn, hμ, Measure.restrict_smul,
        integrable_smul_measure ha_ne ENNReal.coe_ne_top] at hs_int⟩
    · exact ⟨s, hs, by rwa [IntegrableOn, hμ, Measure.restrict_smul,
        integrable_smul_measure ha_ne ENNReal.coe_ne_top]⟩
  have hint : ∀ φ : 𝓓(Ω, ℝ), ∫ x, Δ (φ : E → ℝ) x * u x ∂μ =
      (a : ℝ) * ∫ x, Δ (φ : E → ℝ) x * u x ∂volume := fun φ ↦ by
    rw [hμ, integral_smul_measure, ENNReal.coe_toReal, smul_eq_mul]
  constructor <;> rintro ⟨h1, h2⟩
  · refine ⟨hloc.1 h1, fun φ hφ ↦ nonneg_of_mul_nonneg_right ?_ ha⟩
    simpa only [hint] using h2 φ hφ
  · exact ⟨hloc.2 h1, fun φ hφ ↦ by rw [hint]; exact mul_nonneg ha.le (h2 φ hφ)⟩

/-- Convolving a locally integrable distributionally subharmonic function with any nonnegative,
compactly supported smooth kernel preserves nonnegativity of the Laplacian on any subdomain where
the translated kernel support stays inside `Ω`. -/
private theorem laplacian_convolution_nonneg_of_nonneg_kernel
    (hsub : DistributionalSubharmonicOn μ Ω u) {κ : E → ℝ} (hκs : ContDiff ℝ ∞ κ)
    (hκc : HasCompactSupport κ) (hκn : ∀ x, 0 ≤ κ x) {r : ℝ}
    (hκsupp : tsupport κ ⊆ closedBall 0 r) {f : E → ℝ} (hf : Integrable f μ)
    {y : E} (hyΩ : closedBall y r ⊆ Ω) (hfu : EqOn f u (closedBall y r)) :
    0 ≤ Δ (κ ⋆[lsmul ℝ ℝ, μ] f) y := by
  let g : E → ℝ := fun t ↦ κ (y - t)
  have hg_supp : tsupport g ⊆ closedBall y r := closure_minimal (fun t ht ↦ by
    have hball := hκsupp (subset_tsupport κ ht)
    rw [mem_closedBall_zero_iff, ← dist_eq_norm] at hball
    exact mem_closedBall'.2 hball) isClosed_closedBall
  let ψ : 𝓓(Ω, ℝ) := ⟨g, hκs.comp (contDiff_const.sub contDiff_id),
    (isCompact_closedBall y r).of_isClosed_subset (isClosed_tsupport _) hg_supp,
    hg_supp.trans hyΩ⟩
  have hΔg : ∀ t, Δ g t = Δ κ (y - t) := fun t ↦ by
    have hcomp : g = (fun s ↦ κ (s + y)) ∘ (LinearIsometryEquiv.neg ℝ (E := E)) := by
      ext s; simp [g, neg_add_eq_sub]
    rw [hcomp, laplacian_comp_linearIsometryEquiv_right, laplacian_comp_add_right]
    simp [neg_add_eq_sub]
  have hnonneg : 0 ≤ ∫ t, Δ (ψ : E → ℝ) t * u t ∂μ :=
    hsub.nonneg_integral_laplacian_mul (fun t ↦ hκn (y - t))
  rw [← convolution_flip,
    HasCompactSupport.laplacian_convolution_right _ hκc hf.locallyIntegrable
      (hκs.of_le (by simp)), convolution_def]
  refine hnonneg.trans_eq (integral_congr_ae (ae_of_all _ fun t ↦ ?_))
  simp only [ContinuousLinearMap.flip_apply, ContinuousLinearMap.lsmul_apply, smul_eq_mul,
    show (ψ : E → ℝ) = g from rfl, hΔg]
  by_cases ht : t ∈ closedBall y r
  · rw [hfu ht]
  · have hκ0 : Δ κ (y - t) = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ ht (by
      have h' := hκsupp (tsupport_laplacian_subset κ h)
      rw [mem_closedBall_zero_iff, ← dist_eq_norm] at h'; exact mem_closedBall'.2 h')
    rw [hκ0, zero_mul, zero_mul]

/-- The Laplacian of a normalized-bump mollification of a distributionally subharmonic function `u`
is nonnegative at `y` whenever `closedBall y φ.rOut ⊆ Ω` and `f` agrees with `u` on that
ball. -/
theorem DistributionalSubharmonicOn.laplacian_normed_convolution_nonneg
    (hsub : DistributionalSubharmonicOn μ Ω u) (φ : ContDiffBump (0 : E)) {f : E → ℝ}
    (hf : Integrable f μ) {y : E} (hyΩ : closedBall y φ.rOut ⊆ Ω)
    (hfu : EqOn f u (closedBall y φ.rOut)) :
    0 ≤ Δ (φ.normed μ ⋆[lsmul ℝ ℝ, μ] f) y :=
  laplacian_convolution_nonneg_of_nonneg_kernel hsub φ.contDiff_normed
    φ.hasCompactSupport_normed φ.nonneg_normed φ.tsupport_normed_eq.subset hf hyΩ hfu

/-- A continuous distributionally subharmonic function on `Ω` satisfies the sub-mean-value
inequality (`TauCeti.SubharmonicOn`). -/
theorem DistributionalSubharmonicOn.subharmonicOn_of_continuousOn
    (hsub : DistributionalSubharmonicOn μ Ω u) (huc : ContinuousOn u Ω) :
    SubharmonicOn u Ω := by
  refine ⟨huc, fun x₀ hx₀ ↦ ?_⟩
  obtain ⟨r₀, hr₀, hr₀Ω⟩ := nhds_basis_closedBall.mem_iff.1 (Ω.isOpen.mem_nhds hx₀)
  set R : ℝ := r₀ / 3
  have hR : 0 < R := by positivity
  have hxΩ : closedBall x₀ (3 * R) ⊆ Ω := by rw [show 3 * R = r₀ by ring]; exact hr₀Ω
  set K : Set E := closedBall x₀ (3 * R)
  set f : E → ℝ := K.indicator u
  have hf : Integrable f μ :=
    (hsub.locallyIntegrableOn.integrableOn_compact_subset hxΩ
      (isCompact_closedBall x₀ _)).integrable_indicator measurableSet_closedBall
  let φ : ℕ → ContDiffBump (0 : E) := ContDiffBump.shrinking hR
  have hφR : ∀ n, (φ n).rOut ≤ R := fun n ↦ by
    simp only [φ, ContDiffBump.rOut_shrinking]
    exact div_le_self hR.le (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  have hφ0 : Tendsto (fun n ↦ (φ n).rOut) atTop (𝓝 0) :=
    ContDiffBump.tendsto_rOut_shrinking hR
  let U : ℕ → E → ℝ := fun n ↦ (φ n).normed μ ⋆[lsmul ℝ ℝ, μ] f
  have hU_cd : ∀ n, ContDiff ℝ ∞ (U n) := fun n ↦
    (φ n).hasCompactSupport_normed.contDiff_convolution_left (lsmul ℝ ℝ)
      (φ n).contDiff_normed hf.locallyIntegrable
  have hsub_ball : ∀ n, ∀ y ∈ ball x₀ (2 * R),
      closedBall y (φ n).rOut ⊆ ball x₀ (3 * R) := fun n y hy z hz ↦ by
    rw [mem_ball] at hy ⊢; linarith [dist_triangle z y x₀, mem_closedBall.1 hz, hφR n]
  have hΔU : ∀ n, ∀ y ∈ ball x₀ (2 * R), 0 ≤ Δ (U n) y := fun n y hy ↦
    hsub.laplacian_normed_convolution_nonneg (φ n) hf
      ((hsub_ball n y hy).trans (ball_subset_closedBall.trans hxΩ))
      fun z hz ↦ indicator_of_mem (ball_subset_closedBall (hsub_ball n y hy hz)) u
  have hunif : TendstoUniformlyOn U f atTop (ball x₀ R) := by
    have hth : thickening R (ball x₀ R) ⊆ K := fun z hz ↦ by
      obtain ⟨y, hy, hyz⟩ := mem_thickening_iff.1 hz
      rw [mem_ball] at hy; rw [mem_closedBall]; linarith [dist_triangle z y x₀, hyz.le]
    exact ContDiffBump.tendstoUniformlyOn_normed_convolution hφ0 hR
      (((isCompact_closedBall x₀ (3 * R)).uniformContinuousOn_of_continuous
        (huc.mono hxΩ)).mono hth |>.congr fun z hz ↦ (indicator_of_mem (hth hz) u).symm)
  refine (eventually_of_mem (Ioo_mem_nhdsGT hR) fun ρ hρ ↦ ?_).frequently
  have hρ_sub : closedBall x₀ ρ ⊆ ball x₀ R := closedBall_subset_ball hρ.2
  have hρ2 : closedBall x₀ ρ ⊆ ball x₀ (2 * R) :=
    hρ_sub.trans (ball_subset_ball (by linarith))
  have hU_avg : ∀ n, U n x₀ ≤ ⨍ y in ball x₀ ρ, U n y ∂volume := fun n ↦ by
    have hU_avg_μ : U n x₀ ≤ ⨍ y in ball x₀ ρ, U n y ∂μ :=
      le_setAverage_ball_of_laplacian_nonneg
        (((hU_cd n).of_le (by simp)).contDiffOn.mono (ball_subset_closedBall.trans hρ2))
        ((hU_cd n).continuous.continuousOn)
        (fun y hy ↦ hΔU n y (hρ2 (ball_subset_closedBall hy))) hρ.1
    let a : ℝ≥0 := Measure.addHaarScalarFactor μ volume
    have ha : 0 < (a : ℝ) := Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure μ volume
    have hμ : μ = (a : ℝ≥0∞) • volume := by
      simpa only [a, Measure.coe_nnreal_smul] using Measure.isAddLeftInvariant_eq_smul μ volume
    have havg_eq : ⨍ y in ball x₀ ρ, U n y ∂μ = ⨍ y in ball x₀ ρ, U n y ∂volume := by
      rw [hμ, setAverage_eq, setAverage_eq, Measure.restrict_smul, integral_smul_measure,
        measureReal_def, smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul,
        ENNReal.toReal_mul, ENNReal.coe_toReal, ← measureReal_def]
      simp only [smul_eq_mul]; field_simp [ha.ne']
    rwa [havg_eq] at hU_avg_μ
  have hlim_left : Tendsto (fun n ↦ U n x₀) atTop (𝓝 (u x₀)) := by
    have hfx : f x₀ = u x₀ := indicator_of_mem (mem_closedBall_self (by positivity)) u
    simpa [hfx] using hunif.tendsto_at (mem_ball_self hR)
  have hlim_right : Tendsto (fun n ↦ ⨍ y in ball x₀ ρ, U n y ∂volume) atTop
      (𝓝 (⨍ y in ball x₀ ρ, u y ∂volume)) := by
    have hui : IntegrableOn u (ball x₀ ρ) volume :=
      ((huc.mono ((hρ2.trans (ball_subset_closedBall.trans
        (closedBall_subset_closedBall (by linarith)))).trans hxΩ)).integrableOn_compact
        (isCompact_closedBall x₀ ρ)).mono_set ball_subset_closedBall
    have hμpos : 0 < (volume : Measure E).real (ball x₀ ρ) := by
      rw [measureReal_def]
      exact ENNReal.toReal_pos (measure_ball_pos volume x₀ hρ.1).ne' measure_ball_lt_top.ne
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.1 hunif (ε / 2) (half_pos hε)] with n hn
    have hUn_int : IntegrableOn (U n) (ball x₀ ρ) volume :=
      ((hU_cd n).continuous.continuousOn.integrableOn_compact
        (isCompact_closedBall x₀ ρ)).mono_set ball_subset_closedBall
    rw [Real.dist_eq, ← average_sub hUn_int hui, setAverage_eq, smul_eq_mul, abs_mul,
      abs_of_pos (inv_pos.mpr hμpos)]
    calc ((volume : Measure E).real (ball x₀ ρ))⁻¹ *
            |∫ y in ball x₀ ρ, (U n - u) y ∂volume|
        ≤ ((volume : Measure E).real (ball x₀ ρ))⁻¹ *
            ∫ y in ball x₀ ρ, ‖(U n - u) y‖ ∂volume := by
          gcongr
          simpa only [Real.norm_eq_abs] using
            norm_integral_le_integral_norm (fun y ↦ (U n - u) y)
      _ ≤ ((volume : Measure E).real (ball x₀ ρ))⁻¹ *
            ∫ _ in ball x₀ ρ, (ε / 2) ∂volume := by
          refine mul_le_mul_of_nonneg_left (setIntegral_mono_on (hUn_int.sub hui).norm
            (integrableOn_const measure_ball_lt_top.ne) measurableSet_ball fun y hy ↦ ?_)
            (by positivity)
          have hyK : y ∈ K := mem_closedBall.2 ((mem_ball.1
            (hρ_sub (ball_subset_closedBall hy))).le.trans (by linarith))
          have hfy : f y = u y := indicator_of_mem hyK u
          simpa only [Pi.sub_apply, hfy, dist_eq_norm, norm_sub_rev] using
            (hn y (hρ_sub (ball_subset_closedBall hy))).le
      _ = ε / 2 := by simp [smul_eq_mul]; field_simp
      _ < ε := half_lt_self hε
  exact le_of_tendsto_of_tendsto hlim_left hlim_right (Eventually.of_forall hU_avg)

/-- Every continuous subharmonic function (`TauCeti.SubharmonicOn`) on an open set `Ω` is
distributionally subharmonic on `Ω`. -/
theorem _root_.TauCeti.SubharmonicOn.distributionalSubharmonicOn
    (hu : SubharmonicOn u Ω) : DistributionalSubharmonicOn μ Ω u := by
  rw [distributionalSubharmonicOn_iff_volume]
  refine ⟨hu.continuousOn.locallyIntegrableOn Ω.isOpen.measurableSet, fun φ hφ ↦ ?_⟩
  obtain ⟨δ, hδ, hδΩ⟩ :=
    φ.hasCompactSupport.isCompact.exists_cthickening_subset_open Ω.isOpen φ.tsupport_subset
  set K : Set E := cthickening δ (tsupport (φ : E → ℝ))
  have hKc : IsCompact K := φ.hasCompactSupport.isCompact.cthickening
  set f : E → ℝ := K.indicator u
  have hf_int : Integrable f volume :=
    ((hu.continuousOn.mono hδΩ).integrableOn_compact hKc).integrable_indicator
      isClosed_cthickening.measurableSet
  set W : Opens E := ⟨thickening (δ / 2) (tsupport (φ : E → ℝ)), isOpen_thickening⟩
  have hφW : tsupport (φ : E → ℝ) ⊆ (W : Set E) := self_subset_thickening (half_pos hδ) _
  let r₀ : ℝ := δ / 4
  have hr₀ : 0 < r₀ := by positivity
  let b : ℕ → ContDiffBump (0 : E) := ContDiffBump.shrinking hr₀
  have hb0 : Tendsto (fun n ↦ (b n).rOut) atTop (𝓝 0) :=
    ContDiffBump.tendsto_rOut_shrinking hr₀
  have hbR : ∀ n, (b n).rOut ≤ δ / 4 := fun n ↦ by
    simp only [b, ContDiffBump.rOut_shrinking, r₀]
    exact div_le_self (by positivity) (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  let un : ℕ → E → ℝ := fun n ↦ (b n).normed volume ⋆[lsmul ℝ ℝ, volume] f
  have hun_cd : ∀ n, ContDiff ℝ ∞ (un n) := fun n ↦
    (b n).hasCompactSupport_normed.contDiff_convolution_left (lsmul ℝ ℝ)
      (b n).contDiff_normed hf_int.locallyIntegrable
  have hun_sub : ∀ n, SubharmonicOn (un n) W := fun n ↦ by
    refine ⟨(hun_cd n).continuous.continuousOn, fun y hy ↦ ?_⟩
    refine (eventually_of_mem (Ioo_mem_nhdsGT hr₀) fun ρ hρ ↦ ?_).frequently
    have hmemK : ∀ t ∈ tsupport ((b n).normed volume),
        ∀ z ∈ closedBall y ρ, z - t ∈ K := fun t ht z hz ↦ by
      rw [(b n).tsupport_normed_eq, mem_closedBall_zero_iff] at ht
      obtain ⟨w, hw, hyw⟩ := mem_thickening_iff.1 hy
      refine mem_cthickening_of_dist_le (z - t) w δ _ hw ?_
      have hzt : dist (z - t) z = ‖t‖ := by rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]
      have hzy : dist z y ≤ ρ := mem_closedBall.1 hz
      have htr : ‖t‖ ≤ δ / 4 := ht.trans (hbR n)
      have hρδ : ρ ≤ δ / 4 := hρ.2.le
      linarith [dist_triangle (z - t) z w, dist_triangle z y w, hyw.le]
    have hballK : ∀ t ∈ tsupport ((b n).normed volume), closedBall (y - t) ρ ⊆ K :=
      fun t ht z hz ↦ by
        simpa [add_sub_cancel_right] using hmemK t ht (z + t) (by
          rw [mem_closedBall, dist_eq_norm] at hz ⊢
          simpa only [sub_eq_add_neg, neg_add, neg_neg, add_assoc, add_comm,
            add_left_comm] using hz)
    have hpt : ∀ t ∈ tsupport ((b n).normed volume),
        u (y - t) ≤ ⨍ z in ball y ρ, f (z - t) ∂volume := fun t ht ↦ by
      have hsub_avg : u (y - t) ≤ ⨍ z in ball (y - t) ρ, u z ∂volume :=
        hu.le_setAverage_ball hρ.1 ((hballK t ht).trans hδΩ)
      have hcongr :
          ⨍ z in ball (y - t) ρ, u z ∂volume = ⨍ z in ball y ρ, f (z - t) ∂volume := by
        rw [setAverage_eq, setAverage_eq, Measure.addHaar_real_ball_center volume (y - t) ρ,
          Measure.addHaar_real_ball_center volume y ρ]
        congr 1
        have htr :
            ∫ z in ball (y - t) ρ, u z ∂volume = ∫ z in ball y ρ, u (z - t) ∂volume := by
          rw [← integral_indicator measurableSet_ball, ← integral_indicator measurableSet_ball,
            ← integral_sub_right_eq_self (μ := volume)
              (fun z ↦ (ball (y - t) ρ).indicator u z) t]
          exact integral_congr_ae (ae_of_all _ fun z ↦ by
            simp [indicator, mem_ball, dist_eq_norm, sub_sub_eq_add_sub])
        rw [htr]
        exact setIntegral_congr_fun measurableSet_ball fun z hz ↦
          (indicator_of_mem (hmemK t ht z (ball_subset_closedBall hz)) u).symm
      exact hsub_avg.trans_eq hcongr
    have hF_int : Integrable (fun p : E × E ↦ (b n).normed volume p.1 * f (p.2 - p.1))
        (volume.prod (volume.restrict (ball y ρ))) := by
      obtain ⟨M, hM⟩ := hKc.exists_bound_of_continuousOn (hu.continuousOn.mono hδΩ)
      refine Integrable.mono' (((b n).integrable_normed).mul_prod
        (integrableOn_const measure_ball_lt_top.ne :
          Integrable (fun _ : E ↦ max M 0) (volume.restrict (ball y ρ)))) ?_ ?_
      · let _ := Classical.decPred (· ∈ K)
        have hfm : Measurable f := by
          have hmp := (hu.continuousOn.mono hδΩ).measurable_piecewise
            (continuousOn_const (c := (0 : ℝ))) isClosed_cthickening.measurableSet
          rwa [show f = Set.piecewise K u 0 by ext z; by_cases hz : z ∈ K <;> simp [f, hz]]
        exact (((b n).continuous_normed.measurable.comp measurable_fst).mul
          (hfm.comp (measurable_snd.sub measurable_fst))).aestronglyMeasurable
      · filter_upwards with p
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ((b n).nonneg_normed p.1)]
        refine mul_le_mul_of_nonneg_left ?_ ((b n).nonneg_normed p.1)
        by_cases hmem : p.2 - p.1 ∈ K
        · simp only [f, indicator_of_mem hmem]
          exact (hM _ hmem).trans (le_max_left M 0)
        · simp [f, indicator_of_notMem hmem]
    have hcongr_u : ∀ t, (b n).normed volume t * u (y - t) =
        (b n).normed volume t * f (y - t) := fun t ↦ by
      by_cases ht : t ∈ tsupport ((b n).normed volume)
      · simp only [f, indicator_of_mem (hballK t ht (mem_closedBall_self hρ.1.le))]
      · simp [image_eq_zero_of_notMem_tsupport ht]
    have hleft_int : Integrable (fun t ↦ (b n).normed volume t * u (y - t)) volume := by
      simp_rw [hcongr_u]
      simpa [ContinuousLinearMap.lsmul_apply, smul_eq_mul] using
        ((b n).hasCompactSupport_normed.convolutionExists_left (lsmul ℝ ℝ)
          (b n).continuous_normed hf_int.locallyIntegrable y).integrable
    have hright_int : Integrable
        (fun t ↦ (b n).normed volume t * ⨍ z in ball y ρ, f (z - t) ∂volume) volume := by
      rw [show (fun t ↦ (b n).normed volume t * ⨍ z in ball y ρ, f (z - t) ∂volume) =
        fun t ↦ ((volume : Measure E).real (ball y ρ))⁻¹ *
          ∫ z in ball y ρ, (b n).normed volume t * f (z - t) ∂volume by
        ext t; rw [setAverage_eq, smul_eq_mul, integral_const_mul]; ring]
      exact hF_int.integral_prod_left.const_mul _
    have hFubini :
        ∫ t, (b n).normed volume t * (∫ z in ball y ρ, f (z - t) ∂volume) ∂volume =
          ∫ z in ball y ρ, un n z ∂volume := by
      have hswap := integral_integral_swap (f := fun t z ↦ (b n).normed volume t * f (z - t))
        hF_int
      simp only [integral_const_mul] at hswap
      simpa [un, convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul] using hswap
    calc un n y = ∫ t, (b n).normed volume t * u (y - t) ∂volume := by
          simp only [un, convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
          exact integral_congr_ae (ae_of_all _ fun t ↦ (hcongr_u t).symm)
      _ ≤ ∫ t, (b n).normed volume t * ⨍ z in ball y ρ, f (z - t) ∂volume ∂volume := by
          refine integral_mono hleft_int hright_int fun t ↦ ?_
          by_cases ht : t ∈ tsupport ((b n).normed volume)
          · exact mul_le_mul_of_nonneg_left (hpt t ht) ((b n).nonneg_normed t)
          · simp [image_eq_zero_of_notMem_tsupport ht]
      _ = ⨍ z in ball y ρ, un n z ∂volume := by
          simp_rw [setAverage_eq, smul_eq_mul, mul_left_comm ((b n).normed volume _)]
          rw [integral_const_mul, hFubini]
  have hun_Δ : ∀ n, ∀ y ∈ (W : Set E), 0 ≤ Δ (un n) y := fun n ↦
    (hun_sub n).laplacian_nonneg_of_contDiffOn W.isOpen (((hun_cd n).of_le (by simp)).contDiffOn)
  let φW : 𝓓(W, ℝ) := ⟨φ, φ.contDiff, φ.hasCompactSupport, hφW⟩
  have hΔ_nonneg : ∀ n, 0 ≤ ∫ x, Δ (φ : E → ℝ) x * un n x ∂volume := fun n ↦ by
    have hgreen :=
      (((hun_cd n).of_le (by simp)).contDiffOn).integral_laplacian_smul_eq_integral_smul_laplacian
        (μ := volume) φW
    simp only [smul_eq_mul] at hgreen
    change ∫ x, Δ (φ : E → ℝ) x * un n x ∂volume =
      ∫ x, φ x * Δ (un n) x ∂volume at hgreen
    rw [hgreen]; refine integral_nonneg fun x ↦ ?_
    by_cases hx : x ∈ (W : Set E)
    · exact mul_nonneg (hφ x) (hun_Δ n x hx)
    · simp [image_eq_zero_of_notMem_tsupport fun h ↦ hx (hφW h)]
  have hunif : TendstoUniformlyOn un f atTop (tsupport (φ : E → ℝ)) := by
    have hth : thickening (δ / 2) (tsupport (φ : E → ℝ)) ⊆ K :=
      (thickening_subset_cthickening _ _).trans (cthickening_mono (by linarith) _)
    exact ContDiffBump.tendstoUniformlyOn_normed_convolution hb0 (half_pos hδ)
      ((hKc.uniformContinuousOn_of_continuous (hu.continuousOn.mono hδΩ)).mono hth |>.congr
        fun z hz ↦ (indicator_of_mem (hth hz) u).symm)
  have hlim : Tendsto (fun n ↦ ∫ x, Δ (φ : E → ℝ) x * un n x ∂volume) atTop
      (𝓝 (∫ x, Δ (φ : E → ℝ) x * u x ∂volume)) := by
    have hΔφ_cont : Continuous (Δ (φ : E → ℝ)) :=
      (φ.contDiff.of_le (by simp)).continuous_laplacian
    have hΔφ_supp : HasCompactSupport (Δ (φ : E → ℝ)) :=
      HasCompactSupport.of_support_subset_isCompact φ.hasCompactSupport.isCompact
        (subset_tsupport _ |>.trans (tsupport_laplacian_subset _))
    obtain ⟨MΔ, hMΔ⟩ := φ.hasCompactSupport.isCompact.exists_bound_of_continuousOn
      hΔφ_cont.continuousOn
    have hMΔ' : ∀ x, ‖Δ (φ : E → ℝ) x‖ ≤ max MΔ 0 := fun x ↦ by
      by_cases hx : x ∈ tsupport (φ : E → ℝ)
      · exact (hMΔ x hx).trans (le_max_left MΔ 0)
      · simp [image_eq_zero_of_notMem_tsupport fun h ↦ hx (tsupport_laplacian_subset _ h)]
    rw [Metric.tendsto_nhds]; intro ε hε
    set C : ℝ := (max MΔ 0 + 1) * ((volume : Measure E).real (tsupport (φ : E → ℝ)) + 1)
    have hC : 0 < C := by positivity
    filter_upwards [Metric.tendstoUniformlyOn_iff.1 hunif (ε / (2 * C)) (by positivity)] with n hn
    have hint1 : Integrable (fun x ↦ Δ (φ : E → ℝ) x * un n x) volume :=
      (hΔφ_cont.mul (hun_cd n).continuous).integrable_of_hasCompactSupport hΔφ_supp.mul_right
    have hint2 : Integrable (fun x ↦ Δ (φ : E → ℝ) x * u x) volume :=
      integrable_laplacian_mul (hu.continuousOn.locallyIntegrableOn Ω.isOpen.measurableSet) φ
    have h_int_diff :
        ∫ x, Δ (φ : E → ℝ) x * un n x ∂volume -
          ∫ x, Δ (φ : E → ℝ) x * u x ∂volume =
          ∫ x in tsupport (φ : E → ℝ), Δ (φ : E → ℝ) x * (un n x - u x) ∂volume := by
      rw [← integral_sub hint1 hint2, ← setIntegral_eq_integral_of_forall_compl_eq_zero]
      · refine setIntegral_congr_fun (isClosed_tsupport _).measurableSet fun x _ ↦ by ring
      · intro x hx
        simp [image_eq_zero_of_notMem_tsupport fun h ↦ hx (tsupport_laplacian_subset _ h)]
    rw [Real.dist_eq, h_int_diff]
    have hint_d : IntegrableOn (fun x ↦ Δ (φ : E → ℝ) x * (un n x - u x))
        (tsupport (φ : E → ℝ)) volume := (hint1.sub hint2).integrableOn.congr_fun
      (fun x _ ↦ by dsimp only [Pi.sub_apply]; ring) (isClosed_tsupport _).measurableSet
    calc |∫ x in tsupport (φ : E → ℝ), Δ (φ : E → ℝ) x * (un n x - u x) ∂volume|
        ≤ ∫ x in tsupport (φ : E → ℝ),
            ‖Δ (φ : E → ℝ) x * (un n x - u x)‖ ∂volume := by
          simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
            (fun x ↦ Δ (φ : E → ℝ) x * (un n x - u x))
      _ ≤ ∫ _ in tsupport (φ : E → ℝ), (max MΔ 0 + 1) * (ε / (2 * C)) ∂volume := by
          refine setIntegral_mono_on hint_d.norm
            (integrableOn_const φ.hasCompactSupport.isCompact.measure_lt_top.ne)
            (isClosed_tsupport _).measurableSet fun x hx ↦ ?_
          have hfx : f x = u x :=
            indicator_of_mem (mem_cthickening_of_dist_le x x δ _ hx (by simpa using hδ.le)) u
          have hux : ‖un n x - u x‖ < ε / (2 * C) := by
            simpa only [hfx, dist_eq_norm, norm_sub_rev] using hn x hx
          rw [norm_mul]
          exact mul_le_mul ((hMΔ' x).trans (by linarith)) hux.le (norm_nonneg _) (by positivity)
      _ = (max MΔ 0 + 1) * (ε / (2 * C)) *
            (volume : Measure E).real (tsupport (φ : E → ℝ)) := by simp [smul_eq_mul, mul_comm]
      _ ≤ (max MΔ 0 + 1) * (ε / (2 * C)) *
            ((volume : Measure E).real (tsupport (φ : E → ℝ)) + 1) := by gcongr; linarith
      _ = ε / 2 := by simp only [C]; field_simp
      _ < ε := half_lt_self hε
  exact ge_of_tendsto hlim (Eventually.of_forall hΔ_nonneg)

/-- For a continuous function on an open set `Ω`, `TauCeti.SubharmonicOn u Ω` is equivalent to
`DistributionalSubharmonicOn μ Ω u`. -/
theorem subharmonicOn_iff_distributionalSubharmonicOn (huc : ContinuousOn u Ω) :
    SubharmonicOn u Ω ↔ DistributionalSubharmonicOn μ Ω u :=
  ⟨fun h ↦ h.distributionalSubharmonicOn, fun h ↦ h.subharmonicOn_of_continuousOn huc⟩

/-- Every convex function on an open set `Ω` is distributionally subharmonic on `Ω`, without any
differentiability assumption. -/
theorem _root_.ConvexOn.distributionalSubharmonicOn (hconv : ConvexOn ℝ (Ω : Set E) u) :
    DistributionalSubharmonicOn μ Ω u :=
  (hconv.subharmonicOn Ω.isOpen).distributionalSubharmonicOn

/-!
## Radial Smooth Mollification and Approximation from Above
-/

/-- Unnormalized radial smooth kernel of radius `r > 0`, given by
`x ↦ Real.smoothTransition ((r ^ 2 - ‖x‖ ^ 2) / r ^ 2)`. -/
def radialMollifierBase (r : ℝ) (x : E) : ℝ :=
  Real.smoothTransition ((r ^ 2 - ‖x‖ ^ 2) / r ^ 2)

/-- Normalized radial smooth mollifier of radius `r > 0` with respect to an additive Haar measure
`μ`. -/
def radialMollifier (μ : Measure E) (r : ℝ) (x : E) : ℝ :=
  (∫ y, radialMollifierBase r y ∂μ)⁻¹ * radialMollifierBase r x

section RadialMollifier

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [μ.IsAddHaarMeasure] in
/-- The unnormalized radial kernel `radialMollifierBase r` is nonnegative everywhere. -/
theorem radialMollifierBase_nonneg (r : ℝ) (x : E) : 0 ≤ radialMollifierBase r x :=
  Real.smoothTransition.nonneg _

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [μ.IsAddHaarMeasure] in
/-- The unnormalized radial kernel `radialMollifierBase r` is `C^∞` on `E`. -/
theorem radialMollifierBase_contDiff (r : ℝ) :
    ContDiff ℝ ∞ (radialMollifierBase (E := E) r) :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.sub (contDiff_norm_sq ℝ)).div_const _)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [μ.IsAddHaarMeasure] in
/-- The support of `radialMollifierBase r` for `r > 0` is `ball 0 r`. -/
theorem support_radialMollifierBase {r : ℝ} (hr : 0 < r) :
    Function.support (radialMollifierBase (E := E) r) = ball (0 : E) r := by
  ext x
  rw [Function.mem_support, radialMollifierBase, ne_eq, Real.smoothTransition.zero_iff_nonpos,
    not_le, div_pos_iff_of_pos_right (sq_pos_of_pos hr), sub_pos, mem_ball_zero_iff]
  exact ⟨fun h ↦ by nlinarith [norm_nonneg x],
    fun h ↦ sq_lt_sq' (by linarith [norm_nonneg x]) h⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [μ.IsAddHaarMeasure] in
/-- The topological support of `radialMollifierBase r` for `r > 0` lies in `closedBall 0 r`. -/
theorem tsupport_radialMollifierBase_subset {r : ℝ} (hr : 0 < r) :
    tsupport (radialMollifierBase (E := E) r) ⊆ closedBall (0 : E) r := by
  rw [tsupport, support_radialMollifierBase hr, closure_ball (0 : E) hr.ne']

omit [MeasurableSpace E] [BorelSpace E] [μ.IsAddHaarMeasure] in
/-- For `r > 0`, `radialMollifierBase r` has compact support. -/
theorem hasCompactSupport_radialMollifierBase {r : ℝ} (hr : 0 < r) :
    HasCompactSupport (radialMollifierBase (E := E) r) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E) r)
    ((support_radialMollifierBase hr).subset.trans ball_subset_closedBall)

/-- For `r > 0`, the integral of `radialMollifierBase r` against `μ` is strictly positive. -/
theorem integral_radialMollifierBase_pos {r : ℝ} (hr : 0 < r) :
    0 < ∫ y, radialMollifierBase r y ∂μ := by
  have hcont := (radialMollifierBase_contDiff (E := E) r).continuous
  have hint := hcont.integrable_of_hasCompactSupport (μ := μ)
    (hasCompactSupport_radialMollifierBase (E := E) hr)
  by_contra! hle
  have hae : radialMollifierBase (E := E) r =ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ (radialMollifierBase_nonneg r)) hint).1
      (le_antisymm hle (integral_nonneg (radialMollifierBase_nonneg r)))
  have hae_univ : radialMollifierBase (E := E) r =ᵐ[μ.restrict univ] 0 := by
    simpa only [Measure.restrict_univ] using hae
  have h0 : radialMollifierBase (E := E) r 0 = 0 := Measure.eqOn_open_of_ae_eq
    hae_univ isOpen_univ hcont.continuousOn continuousOn_const (mem_univ (0 : E))
  simp [radialMollifierBase, div_self (sq_pos_of_pos hr).ne'] at h0

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
/-- The normalized radial mollifier `radialMollifier μ r` is nonnegative everywhere. -/
theorem radialMollifier_nonneg (r : ℝ) (x : E) : 0 ≤ radialMollifier μ r x :=
  mul_nonneg (inv_nonneg.mpr (integral_nonneg (radialMollifierBase_nonneg r)))
    (radialMollifierBase_nonneg r x)

omit [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
/-- The normalized radial mollifier `radialMollifier μ r` is `C^∞` on `E`. -/
theorem radialMollifier_contDiff (r : ℝ) : ContDiff ℝ ∞ (radialMollifier μ r) :=
  contDiff_const.mul (radialMollifierBase_contDiff r)

omit [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
/-- The topological support of `radialMollifier μ r` for `r > 0` lies in `closedBall 0 r`. -/
theorem tsupport_radialMollifier_subset {r : ℝ} (hr : 0 < r) :
    tsupport (radialMollifier μ r) ⊆ closedBall (0 : E) r :=
  (tsupport_mul_subset_right (f := fun _ : E ↦ (∫ y, radialMollifierBase r y ∂μ)⁻¹)
    (g := radialMollifierBase r)).trans (tsupport_radialMollifierBase_subset hr)

omit [BorelSpace E] [μ.IsAddHaarMeasure] in
/-- For `r > 0`, `radialMollifier μ r` has compact support. -/
theorem hasCompactSupport_radialMollifier {r : ℝ} (hr : 0 < r) :
    HasCompactSupport (radialMollifier μ r) :=
  (hasCompactSupport_radialMollifierBase (E := E) hr).mul_left

/-- For `r > 0`, `radialMollifier μ r` has total integral `1`. -/
theorem integral_radialMollifier {r : ℝ} (hr : 0 < r) :
    ∫ x, radialMollifier μ r x ∂μ = 1 := by
  simp only [radialMollifier, integral_const_mul]
  exact inv_mul_cancel₀ (integral_radialMollifierBase_pos (μ := μ) hr).ne'

omit [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
/-- On `s • θ` (`θ ∈ sphere 0 1`), `radialMollifier μ r (s • θ)` depends only on `s`. -/
private theorem radialMollifier_smul_sphere (r s : ℝ) (θ : sphere (0 : E) 1) :
    radialMollifier μ r (s • (θ : E)) = (∫ y, radialMollifierBase r y ∂μ)⁻¹ *
      Real.smoothTransition ((r ^ 2 - s ^ 2) / r ^ 2) := by
  simp only [radialMollifier, radialMollifierBase, norm_smul, norm_eq_of_mem_sphere θ, mul_one,
    Real.norm_eq_abs, sq_abs]

end RadialMollifier

/-- **Radial mollifier majorization.** If `u` is continuous subharmonic on `Ω`, `0 < r`,
`closedBall y r ⊆ Ω`, and an integrable function `f` agrees with `u` on `closedBall y r`, then
`u y ≤ (radialMollifier μ r ⋆[lsmul ℝ ℝ, μ] f) y`. -/
theorem _root_.TauCeti.SubharmonicOn.le_radialMollifier_convolution (hu : SubharmonicOn u Ω)
    {r : ℝ} (hr : 0 < r) {f : E → ℝ} (hf : Integrable f μ) {y : E}
    (hyΩ : closedBall y r ⊆ Ω) (hfu : EqOn f u (closedBall y r)) :
    u y ≤ (radialMollifier μ r ⋆[lsmul ℝ ℝ, μ] f) y := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · have heq : (radialMollifier μ r ⋆[lsmul ℝ ℝ, μ] f) y = u y := by
      rw [convolution_def, show (∫ t, ContinuousLinearMap.lsmul ℝ ℝ (radialMollifier μ r t)
          (f (y - t)) ∂μ) = ∫ t, radialMollifier μ r t * u y ∂μ from
        integral_congr_ae (ae_of_all _ fun t ↦ by
          simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
          rw [hfu (by rw [Subsingleton.elim (y - t) y]; exact mem_closedBall_self hr.le),
            Subsingleton.elim (y - t) y]),
        integral_mul_const, integral_radialMollifier hr, one_mul]
    exact heq.ge
  have hκ_int : Integrable (radialMollifier μ r) μ :=
    (radialMollifier_contDiff r).continuous.integrable_of_hasCompactSupport
      (hasCompactSupport_radialMollifier hr)
  have hprod_int : Integrable (fun t ↦ radialMollifier μ r t * f (y - t)) μ := by
    simpa [ContinuousLinearMap.lsmul_apply, smul_eq_mul] using
      ((hasCompactSupport_radialMollifier hr).convolutionExists_left (lsmul ℝ ℝ)
        (radialMollifier_contDiff r).continuous hf.locallyIntegrable y).integrable
  have hneg_sphere : ∀ s ∈ Ioo (0 : ℝ) r,
      ∫ θ : sphere (0 : E) 1, f (y - s • (θ : E)) ∂μ.toSphere =
        ∫ θ : sphere (0 : E) 1, u (y + s • (θ : E)) ∂μ.toSphere := fun s hs ↦ by
    have hneg_mem : ∀ x ∈ sphere (0 : E) 1,
        (LinearIsometryEquiv.neg ℝ (E := E)) x ∈ sphere (0 : E) 1 := fun x hx ↦ by
      simpa only [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map] using hx
    let gneg : sphere (0 : E) 1 ≃ᵐ sphere (0 : E) 1 :=
      { toFun := Subtype.map (LinearIsometryEquiv.neg ℝ (E := E)) hneg_mem
        invFun := Subtype.map (LinearIsometryEquiv.neg ℝ (E := E)) hneg_mem
        left_inv := fun θ ↦ Subtype.ext (neg_neg _)
        right_inv := fun θ ↦ Subtype.ext (neg_neg _)
        measurable_toFun :=
          (LinearIsometryEquiv.neg ℝ (E := E)).continuous.measurable.subtype_map hneg_mem
        measurable_invFun :=
          (LinearIsometryEquiv.neg ℝ (E := E)).continuous.measurable.subtype_map hneg_mem }
    have hgneg_mp : MeasurePreserving gneg μ.toSphere μ.toSphere := by
      refine ⟨gneg.measurable, ?_⟩
      change Measure.map (Subtype.map (LinearIsometryEquiv.neg ℝ (E := E)) hneg_mem) μ.toSphere =
        μ.toSphere
      rw [LinearIsometryEquiv.map_toSphere]
      have hmap : Measure.map (⇑(LinearIsometryEquiv.neg ℝ (E := E))) μ = μ :=
        Measure.map_neg_eq_self μ
      rw [hmap]
    have heq_f : (fun θ : sphere (0 : E) 1 ↦ f (y - s • (θ : E))) =
        fun θ ↦ u (y + s • (gneg θ : E)) := by
      ext θ
      have hmem : y - s • (θ : E) ∈ closedBall y r := by
        rw [mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
          norm_eq_of_mem_sphere θ, mul_one, Real.norm_of_nonneg hs.1.le]
        exact hs.2.le
      rw [hfu hmem, show (gneg θ : E) = -(θ : E) from rfl, smul_neg, sub_eq_add_neg]
    rw [heq_f, ← hgneg_mp.integral_comp'
      (g := fun θ : sphere (0 : E) 1 ↦ u (y + s • (θ : E)))]
  let g : ℝ → ℝ := fun s ↦ s ^ (Module.finrank ℝ E - 1) *
    ((∫ y, radialMollifierBase r y ∂μ)⁻¹ * Real.smoothTransition ((r ^ 2 - s ^ 2) / r ^ 2))
  have hrad_polar : ∫ x, radialMollifier μ r x ∂μ =
      ∫ s in Ioi (0 : ℝ), (g s * μ.toSphere.real univ) := by
    rw [TauCeti.integral_eq_integral_Ioi_integral_toSphere (μ := μ) _ hκ_int]
    refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
    simp_rw [radialMollifier_smul_sphere, integral_const, smul_eq_mul, g]; ring
  have hg_cont : Continuous g :=
    (continuous_pow _).mul (continuous_const.mul (Real.smoothTransition.continuous.comp
      ((continuous_const.sub (continuous_pow 2)).div_const _)))
  have hg_zero : ∀ s, r ≤ s → g s = 0 := fun s hs ↦ by
    simp [g, Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (sq_le_sq' (by linarith [hr.le, hs]) hs)) (sq_nonneg r))]
  have hg_nonneg : ∀ s, 0 ≤ s → 0 ≤ g s := fun s hs ↦
    mul_nonneg (pow_nonneg hs _) (mul_nonneg
      (inv_nonneg.mpr (integral_nonneg (radialMollifierBase_nonneg r)))
      (Real.smoothTransition.nonneg _))
  have hconv_polar : (radialMollifier μ r ⋆[lsmul ℝ ℝ, μ] f) y =
      ∫ s in Ioi (0 : ℝ), g s *
        ∫ θ : sphere (0 : E) 1, f (y - s • (θ : E)) ∂μ.toSphere := by
    rw [convolution_def]
    simp_rw [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
    rw [TauCeti.integral_eq_integral_Ioi_integral_toSphere (μ := μ) _ hprod_int]
    refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
    simp_rw [radialMollifier_smul_sphere, integral_const_mul, g]; ring
  have hIoi_eq_Ioo : ∀ h : ℝ → ℝ,
      ∫ s in Ioi (0 : ℝ), g s * h s = ∫ s in Ioo (0 : ℝ) r, g s * h s := fun h ↦ by
    rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioo]
    congr 1; ext s
    by_cases hs : s ∈ Ioo (0 : ℝ) r
    · simp [indicator_of_mem hs, indicator_of_mem (Ioo_subset_Ioi_self hs)]
    · rw [indicator_of_notMem hs]
      by_cases hs0 : s ∈ Ioi (0 : ℝ)
      · exact by simp [indicator_of_mem hs0, hg_zero s (not_lt.1 fun hlt ↦ hs ⟨hs0, hlt⟩)]
      · simp [indicator_of_notMem hs0]
  have hlow_polar : ∫ s in Ioo (0 : ℝ) r, g s * (μ.toSphere.real univ * u y) ≤
      (radialMollifier μ r ⋆[lsmul ℝ ℝ, μ] f) y := by
    rw [hconv_polar, hIoi_eq_Ioo]
    have hint1 : IntegrableOn (fun s ↦ g s * (μ.toSphere.real univ * u y)) (Ioo 0 r) :=
      ((hg_cont.mul continuous_const).continuousOn.integrableOn_compact
        isCompact_Icc).mono_set Ioo_subset_Icc_self
    have hsph_c : ContinuousOn (fun s : ℝ ↦
        ∫ θ : sphere (0 : E) 1, u (y + s • (θ : E)) ∂μ.toSphere) (Icc 0 r) :=
      ((hu.continuousOn.mono hyΩ).comp (continuousOn_const.add continuousOn_id) fun z hz ↦ by
        simpa [mem_closedBall, dist_eq_norm] using hz).integral_toSphere_smul
    have hint2 : IntegrableOn (fun s ↦ g s *
        ∫ θ : sphere (0 : E) 1, f (y - s • (θ : E)) ∂μ.toSphere) (Ioo 0 r) :=
      (((hg_cont.continuousOn.mul hsph_c).integrableOn_compact isCompact_Icc).mono_set
        Ioo_subset_Icc_self).congr_fun (fun s hs ↦ by simp [hneg_sphere s hs]) measurableSet_Ioo
    refine setIntegral_mono_on hint1 hint2 measurableSet_Ioo fun s hs ↦ ?_
    refine mul_le_mul_of_nonneg_left ?_ (hg_nonneg s hs.1.le)
    rw [hneg_sphere s hs]
    exact hu.mul_le_integral_toSphere hs.1.le ((closedBall_subset_closedBall hs.2.le).trans hyΩ)
  rw [← hIoi_eq_Ioo,
    show (fun s : ℝ ↦ g s * (μ.toSphere.real univ * u y)) =
      fun s ↦ (g s * μ.toSphere.real univ) * u y by ext s; ring,
    integral_mul_const, ← hrad_polar, integral_radialMollifier hr, one_mul] at hlow_polar
  exact hlow_polar

/-- The Laplacian of a radial smooth mollification of a distributionally subharmonic function `u`
is nonnegative at `y` whenever `closedBall y r ⊆ Ω` and `f` agrees with `u` on
`closedBall y r`. -/
theorem DistributionalSubharmonicOn.laplacian_radialMollifier_convolution_nonneg
    (hsub : DistributionalSubharmonicOn μ Ω u) {r : ℝ} (hr : 0 < r) {f : E → ℝ}
    (hf : Integrable f μ) {y : E} (hyΩ : closedBall y r ⊆ Ω)
    (hfu : EqOn f u (closedBall y r)) :
    0 ≤ Δ (radialMollifier μ r ⋆[lsmul ℝ ℝ, μ] f) y :=
  laplacian_convolution_nonneg_of_nonneg_kernel hsub (radialMollifier_contDiff r)
    (hasCompactSupport_radialMollifier hr) (radialMollifier_nonneg r)
    (tsupport_radialMollifier_subset hr) hf hyΩ hfu

/-- **Smooth subharmonic approximation from above.** Let `u` be continuous subharmonic
(`TauCeti.SubharmonicOn`) on an open set `Ω`, and let `W` be a relatively compact open subset
with `closure W ⊆ Ω`. Then there exists a sequence `v : ℕ → E → ℝ` of globally `C^∞`
functions such that on `W`:
1. `0 ≤ Δ (v n) x` for all `x ∈ W` (so each `v n` is `SubharmonicOn` and distributionally
   subharmonic on `W`);
2. `u x ≤ v n x` for all `x ∈ W` (approximation from above);
3. `TendstoUniformlyOn v u atTop W` (uniform convergence on `W`). -/
theorem _root_.TauCeti.SubharmonicOn.exists_smooth_subharmonic_approx
    (hu : SubharmonicOn u Ω) {W : Opens E} (hWc : IsCompact (closure (W : Set E)))
    (hWΩ : closure (W : Set E) ⊆ Ω) :
    ∃ v : ℕ → E → ℝ,
      (∀ n, ContDiff ℝ ∞ (v n)) ∧
      (∀ n, ∀ x ∈ (W : Set E), 0 ≤ Δ (v n) x) ∧
      (∀ n, ∀ x ∈ (W : Set E), u x ≤ v n x) ∧
      TendstoUniformlyOn v u atTop W := by
  let μ : Measure E := volume
  obtain ⟨δ, hδ, hδΩ⟩ := hWc.exists_cthickening_subset_open Ω.isOpen hWΩ
  set K : Set E := cthickening δ (closure (W : Set E))
  have hKc : IsCompact K := hWc.cthickening
  set f : E → ℝ := K.indicator u
  have hf_int : Integrable f μ :=
    ((hu.continuousOn.mono hδΩ).integrableOn_compact hKc).integrable_indicator
      isClosed_cthickening.measurableSet
  let r : ℕ → ℝ := fun n ↦ δ / ((n : ℝ) + 2)
  have hr_pos : ∀ n, 0 < r n := fun n ↦ by positivity
  have hr_le : ∀ n, r n ≤ δ := fun n ↦
    div_le_self hδ.le (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  have hr_lim : Tendsto r atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  let v : ℕ → E → ℝ := fun n ↦ radialMollifier μ (r n) ⋆[lsmul ℝ ℝ, μ] f
  have hsub_K : ∀ n, ∀ x ∈ (W : Set E), closedBall x (r n) ⊆ K := fun n x hx z hz ↦
    mem_cthickening_of_dist_le z x δ _ (subset_closure hx) ((mem_closedBall.1 hz).trans (hr_le n))
  have hf_eq : ∀ n, ∀ x ∈ (W : Set E), EqOn f u (closedBall x (r n)) := fun n x hx z hz ↦
    indicator_of_mem (hsub_K n x hx hz) u
  have hsub_dist : DistributionalSubharmonicOn μ Ω u := hu.distributionalSubharmonicOn
  refine ⟨v,
    fun n ↦ (hasCompactSupport_radialMollifier (hr_pos n)).contDiff_convolution_left
      (lsmul ℝ ℝ) (radialMollifier_contDiff (r n)) hf_int.locallyIntegrable,
    fun n x hx ↦ hsub_dist.laplacian_radialMollifier_convolution_nonneg (hr_pos n) hf_int
      ((hsub_K n x hx).trans hδΩ) (hf_eq n x hx),
    fun n x hx ↦ hu.le_radialMollifier_convolution (hr_pos n) hf_int
      ((hsub_K n x hx).trans hδΩ) (hf_eq n x hx), ?_⟩
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨η, hη, hηu⟩ := Metric.uniformContinuousOn_iff.1
    (hKc.uniformContinuousOn_of_continuous (hu.continuousOn.mono hδΩ)) (ε / 2) (half_pos hε)
  filter_upwards [hr_lim.eventually (gt_mem_nhds hη)] with n hn x hx
  have hint_f : Integrable (fun t ↦ radialMollifier μ (r n) t * f (x - t)) μ := by
    simpa [ContinuousLinearMap.lsmul_apply, smul_eq_mul] using
      ((hasCompactSupport_radialMollifier (hr_pos n)).convolutionExists_left (lsmul ℝ ℝ)
        (radialMollifier_contDiff (r n)).continuous hf_int.locallyIntegrable x).integrable
  have hint_ux : Integrable (fun t ↦ radialMollifier μ (r n) t * u x) μ :=
    ((radialMollifier_contDiff (r n)).continuous.integrable_of_hasCompactSupport
      (hasCompactSupport_radialMollifier (hr_pos n))).mul_const _
  have hdiff_eq : ∀ t, radialMollifier μ (r n) t * f (x - t) - radialMollifier μ (r n) t * u x =
      radialMollifier μ (r n) t * (u (x - t) - u x) := fun t ↦ by
    by_cases ht : t ∈ closedBall (0 : E) (r n)
    · have hxt : x - t ∈ closedBall x (r n) := by
        simpa [mem_closedBall, dist_eq_norm] using mem_closedBall_zero_iff.1 ht
      rw [hf_eq n x hx hxt]; ring
    · simp [image_eq_zero_of_notMem_tsupport fun h ↦
        ht (tsupport_radialMollifier_subset (hr_pos n) h)]
  have hcongr : v n x - u x = ∫ t, radialMollifier μ (r n) t * (u (x - t) - u x) ∂μ := by
    rw [show v n x - u x = ∫ t, radialMollifier μ (r n) t * f (x - t) ∂μ -
        ∫ t, radialMollifier μ (r n) t * u x ∂μ by
      simp only [v, convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul,
        integral_mul_const, integral_radialMollifier (hr_pos n), one_mul],
      ← integral_sub hint_f hint_ux]
    exact integral_congr_ae (ae_of_all _ hdiff_eq)
  rw [dist_comm, Real.dist_eq, hcongr]
  calc |∫ t, radialMollifier μ (r n) t * (u (x - t) - u x) ∂μ|
      ≤ ∫ t, ‖radialMollifier μ (r n) t * (u (x - t) - u x)‖ ∂μ := by
        simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
          (fun t ↦ radialMollifier μ (r n) t * (u (x - t) - u x))
    _ ≤ ∫ t, radialMollifier μ (r n) t * (ε / 2) ∂μ := by
        refine integral_mono ((hint_f.sub hint_ux).congr (ae_of_all _ hdiff_eq)).norm
          (((radialMollifier_contDiff (r n)).continuous.integrable_of_hasCompactSupport
            (hasCompactSupport_radialMollifier (hr_pos n))).mul_const _) fun t ↦ ?_
        by_cases ht : t ∈ closedBall (0 : E) (r n)
        · have hxt : x - t ∈ closedBall x (r n) := by
            simpa [mem_closedBall, dist_eq_norm] using mem_closedBall_zero_iff.1 ht
          have hxK : x ∈ K :=
            mem_cthickening_of_dist_le x x δ _ (subset_closure hx) (by simpa using hδ.le)
          have hdist : dist (x - t) x < η := by
            rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]
            exact (mem_closedBall_zero_iff.1 ht).trans_lt hn
          have hle := (hηu (x - t) (hsub_K n x hx hxt) x hxK hdist).le
          rw [norm_mul, Real.norm_of_nonneg (radialMollifier_nonneg (r n) t), Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left hle (radialMollifier_nonneg (r n) t)
        · simp [image_eq_zero_of_notMem_tsupport fun h ↦
            ht (tsupport_radialMollifier_subset (hr_pos n) h)]
    _ = ε / 2 := by rw [integral_mul_const, integral_radialMollifier (hr_pos n), one_mul]
    _ < ε := half_lt_self hε

/-!
## Planar Witnesses on $\mathbb{R}^2$
-/

section PlanarWitnesses

open Gradient in
private theorem laplacian_coord_sq_fin2 (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    Δ (fun y : EuclideanSpace ℝ (Fin 2) ↦ y i ^ 2) x = 2 := by
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj i
  have hL : ContDiffAt ℝ 2 (⇑L) x := L.contDiff.contDiffAt
  have hΔL : Δ (⇑L) x = 0 := by
    rw [TauCeti.laplacian_eq_traceL,
      show fderiv ℝ (⇑L) = fun _ ↦ L from funext fun _ ↦ L.fderiv,
      fderiv_const_apply, map_zero]
  have hgradL : ∇ (⇑L) x = EuclideanSpace.basisFun (Fin 2) ℝ i := by
    refine ext_inner_right ℝ fun v ↦ ?_
    rw [inner_gradient_left, L.fderiv]; simp [L, EuclideanSpace.inner_single_left]
  rw [show (fun y : EuclideanSpace ℝ (Fin 2) ↦ y i ^ 2) = fun y ↦ L y * L y by
      funext y; simp [L, sq],
    hL.laplacian_fun_mul hL, hΔL, hgradL, real_inner_self_eq_norm_sq,
    (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal.norm_eq_one, one_pow]
  ring

/-- The squared Euclidean norm `x ↦ ‖x‖ ^ 2` on `ℝ²` is globally convex, smooth, and
distributionally subharmonic, yet not weakly harmonic (since `Δ (‖·‖ ^ 2) = 4`). -/
theorem planar_norm_sq_subharmonic_not_weaklyHarmonic :
    let u : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ ‖x‖ ^ 2
    ConvexOn ℝ univ u ∧ DistributionalSubharmonicOn volume ⊤ u ∧
      SubharmonicOn u univ ∧ ¬ TauCeti.WeaklyHarmonicOn volume ⊤ u := by
  intro u
  have hconv : ConvexOn ℝ univ u := convexOn_univ_norm.pow (fun x _ ↦ norm_nonneg x) 2
  refine ⟨hconv, hconv.distributionalSubharmonicOn, hconv.subharmonicOn isOpen_univ,
    fun hw ↦ ?_⟩
  have h0 := (((TauCeti.harmonicOnNhd_iff_weaklyHarmonicOn
    (continuous_norm.pow 2).continuousOn).2 hw) 0 (mem_univ _)).2.eq_of_nhds
  rw [laplacian_norm_sq (E := EuclideanSpace ℝ (Fin 2)) 0, finrank_euclideanSpace_fin] at h0
  norm_num at h0

/-- The Euclidean norm `x ↦ ‖x‖` on `ℝ²` is a non-`C¹` (hence non-`C²`) convex function
that is globally `SubharmonicOn` and `DistributionalSubharmonicOn`. -/
theorem planar_norm_nonsmooth_distributionalSubharmonic :
    let u : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ ‖x‖
    ConvexOn ℝ univ u ∧ DistributionalSubharmonicOn volume ⊤ u ∧
      SubharmonicOn u univ ∧ ¬ DifferentiableAt ℝ u 0 := by
  intro u
  have hconv : ConvexOn ℝ univ u := convexOn_univ_norm
  exact ⟨hconv, hconv.distributionalSubharmonicOn, hconv.subharmonicOn isOpen_univ,
    not_differentiableAt_norm_zero (EuclideanSpace ℝ (Fin 2))⟩

/-- The function `u(x) = max (x₀ ^ 2 - x₁ ^ 2) 0` on `ℝ²` is globally `SubharmonicOn` and
`DistributionalSubharmonicOn` (as the pointwise maximum of a harmonic function and `0`), yet is
not convex on `ℝ²`. -/
theorem planar_max_harmonic_nonconvex_subharmonic :
    let u : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ max (x 0 ^ 2 - x 1 ^ 2) 0
    DistributionalSubharmonicOn volume ⊤ u ∧
      SubharmonicOn u univ ∧ ¬ ConvexOn ℝ univ u := by
  intro u
  let h : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ x 0 ^ 2 - x 1 ^ 2
  have h0 : ContDiff ℝ 2 (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0 ^ 2) :=
    ((EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff).pow 2
  have h1 : ContDiff ℝ 2 (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1 ^ 2) :=
    ((EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff).pow 2
  have hharm : HarmonicOnNhd h univ := fun x _ ↦ ⟨(h0.sub h1).contDiffAt, Eventually.of_forall
    fun y ↦ by
      rw [show h = (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0 ^ 2) - fun z ↦ z 1 ^ 2 from rfl,
        (h0.contDiffAt (x := y)).laplacian_sub (h1.contDiffAt (x := y)),
        laplacian_coord_sq_fin2 0 y, laplacian_coord_sq_fin2 1 y, sub_self]; rfl⟩
  have hsub : SubharmonicOn u univ :=
    hharm.subharmonicOn.sup ((convexOn_const 0 convex_univ).subharmonicOn isOpen_univ) isOpen_univ
  refine ⟨hsub.distributionalSubharmonicOn, hsub, fun hc ↦ ?_⟩
  let p : EuclideanSpace ℝ (Fin 2) := !₂[1, -1]
  let q : EuclideanSpace ℝ (Fin 2) := !₂[1, 1]
  have hmid := hc.2 (mem_univ p) (mem_univ q) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  rw [show (1 / 2 : ℝ) • p + (1 / 2 : ℝ) • q = !₂[1, 0] by
    ext i; fin_cases i <;> simp [p, q]; norm_num] at hmid
  simp [u, p, q] at hmid; norm_num at hmid

end PlanarWitnesses

end InnerProductSpace
