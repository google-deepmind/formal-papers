module

public import PaperLib.Analysis.CoronaCauchyBeltrami.BeltramiPullback.Quasiconformal
public import PaperLib.Analysis.HarmonicMapping.Basic

import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# `(K, K')`-Elliptic, Elliptic Harmonic, and `K`-Quasiregular Harmonic Mappings

This module develops the theory of planar `(K, K')`-elliptic mappings (Finn--Serrin 1958),
`(K, K')`-elliptic harmonic mappings, `K`-quasiregular harmonic mappings, and `K`-quasiconformal
harmonic mappings on planar domains `Ω ⊆ ℂ`:

1. **Operator norm and stretch factorization**: proves `‖fderiv ℝ f z‖ = maxDirectionalStretch f z`
   and the pointwise identity `maxDirectionalStretch f z * minDirectionalStretch f z =
   complexJacobian f z` when `‖∂_{\bar z} f z‖ ≤ ‖∂_z f z‖`.
2. **Elliptic and quasiregular harmonic predicates**: defines `Complex.IsEllipticOn`,
   `Complex.IsEllipticHarmonicOn`, `Complex.IsQuasiregularHarmonicOn`, and
   `Complex.IsQuasiconformalHarmonicOn`, bridges almost-everywhere differential inequalities on
   open domains to pointwise inequalities for $C^1$ and harmonic maps, and proves the full
   equivalences between `K`-quasiregular harmonic, `(K, 0)`-elliptic harmonic, and analytic
   `K`-quasiregular (`Complex.IsKQuasiregularOn`) / `K`-quasiconformal
   (`Complex.IsQuasiconformalHomeomorphOn`) mappings.
3. **Chen--Ponnusamy (2020) characterization (Lemma H)**: proves the sharp algebraic bound
   `‖∂_{\bar z} f z‖ ≤ ((K - 1) / (K + 1)) * ‖∂_z f z‖ + √K' / (K + 1)` and maximal-stretch
   transfer `maxDirectionalStretch f z ≤ K * lam + √K'` under `minDirectionalStretch f z ≤ lam`,
   together with the full converse equivalence for sense-preserving $C^1$ mappings.
4. **Non-holomorphic positive and negative witnesses**: verifies all predicates on
   `Complex.affineBeltramiMap` (`‖c‖ < 1`) and refutes them on `conj` and the zero map.

## Main declarations

* `Complex.norm_fderiv_eq_maxDirectionalStretch`,
  `Complex.maxDirectionalStretch_mul_minDirectionalStretch_eq_complexJacobian`: operator-norm and
  stretch-determinant identities.
* `Complex.IsEllipticOn`, `Complex.IsEllipticHarmonicOn`, `Complex.IsQuasiregularHarmonicOn`,
  `Complex.IsQuasiconformalHarmonicOn`: definitions, projections, monotonicity, open-domain
  `a.e.`-to-pointwise bridges, and full equivalences with `IsKQuasiregularOn` and
  `IsQuasiconformalHomeomorphOn`.
* `Complex.norm_planarWirtingerDerivBar_le_of_norm_fderiv_sq_le`,
  `Complex.maxDirectionalStretch_le_mul_minDirectionalStretch_add_sqrt`,
  `Complex.exists_isEllipticOn_iff_contDiffOn`: Chen--Ponnusamy (2020) characterization of
  `(K, K')`-elliptic $C^1$ mappings.
* `Complex.isEllipticHarmonicOn_affineBeltramiMap`,
  `Complex.isQuasiconformalHarmonicOn_affineBeltramiMap`, `Complex.not_isEllipticOn_conj`,
  `Complex.not_isEllipticHarmonicOn_zero`: positive and negative witnesses.

## References

* Vasudevarao Allu, Rohit Kumar, *Landau-Bloch type theorem for elliptic and $K$-quasiregular
  harmonic mappings*, arXiv:2212.09021 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Complex

open Filter InnerProductSpace MeasureTheory Metric Real Set
open scoped ComplexConjugate Topology

section OperatorNormAndHelpers

/-- The operator norm of the real Fr\'echet derivative `fderiv ℝ f z` equals the maximal
directional stretch modulus `Complex.maxDirectionalStretch f z`. -/
theorem norm_fderiv_eq_maxDirectionalStretch (f : ℂ → ℂ) (z : ℂ) :
    ‖fderiv ℝ f z‖ = maxDirectionalStretch f z := by
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (maxDirectionalStretch_nonneg f z) fun v ↦ ?_
    rw [fderiv_apply_eq_planarWirtingerDeriv_add_planarWirtingerDerivBar,
      maxDirectionalStretch_apply]
    refine (norm_add_le _ _).trans_eq ?_
    rw [norm_mul, norm_mul, norm_conj]
    ring
  · obtain ⟨ξ, hξ, hval⟩ := (isGreatest_norm_fderiv_sphere_one f z).1
    dsimp only at hval
    rw [mem_sphere_zero_iff_norm] at hξ
    rw [← hval]
    simpa only [hξ, mul_one] using (fderiv ℝ f z).le_opNorm ξ

/-- Whenever `0 ≤ complexJacobian f z`, the product of the maximal and minimal directional stretch
moduli equals the complex Jacobian: `Λ_f(z) * λ_f(z) = J_f(z)`. -/
theorem maxDirectionalStretch_mul_minDirectionalStretch_eq_complexJacobian {f : ℂ → ℂ} {z : ℂ}
    (hJ : 0 ≤ complexJacobian f z) :
    maxDirectionalStretch f z * minDirectionalStretch f z = complexJacobian f z := by
  have hle : ‖planarWirtingerDerivBar f z‖ ≤ ‖planarWirtingerDeriv f z‖ := by
    rw [complexJacobian_apply, sub_nonneg, sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)] at hJ
    exact hJ
  rw [maxDirectionalStretch_apply, minDirectionalStretch_apply, complexJacobian_apply,
    abs_of_nonneg (sub_nonneg.mpr hle)]
  ring

/-- On an open domain `Ω`, an almost-everywhere inequality between two functions continuous on `Ω`
holds at every point of `Ω`. -/
private lemma forall_le_of_ae_restrict_open_of_continuousOn {Ω : Set ℂ} (hΩ : IsOpen Ω)
    {φ ψ : ℂ → ℝ} (hφ : ContinuousOn φ Ω) (hψ : ContinuousOn ψ Ω)
    (hae : ∀ᵐ z : ℂ ∂volume.restrict Ω, φ z ≤ ψ z) :
    ∀ z ∈ Ω, φ z ≤ ψ z := by
  intro z hz
  by_contra hlt
  push Not at hlt
  have hmem : ∀ᶠ w in 𝓝 z, w ∈ Ω := hΩ.mem_nhds hz
  have hlt_w : ∀ᶠ w in 𝓝 z, ψ w < φ w :=
    ContinuousAt.eventually_lt ((hψ z hz).continuousAt (hΩ.mem_nhds hz))
      ((hφ z hz).continuousAt (hΩ.mem_nhds hz)) hlt
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.mp (hmem.and hlt_w)
  have hfalse : ∀ᵐ w : ℂ ∂volume.restrict (ball z ε), False := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (fun w hw ↦ (hball w hw).1) hae,
      ae_restrict_mem measurableSet_ball] with w hle_w hw_ball
    exact not_lt_of_ge hle_w (hball w hw_ball).2
  have hvol0 : volume (ball z ε) = 0 := by
    simpa using (ae_iff.mp hfalse)
  exact (Metric.measure_ball_pos volume z hε).ne' hvol0

private lemma contDiffOn_one_of_harmonicOnNhd {f : ℂ → ℂ} {Ω : Set ℂ} (hf : HarmonicOnNhd f Ω) :
    ContDiffOn ℝ 1 f Ω :=
  fun z hz ↦ ((hf z hz).1.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).contDiffWithinAt

private lemma continuousOn_planarWirtingerDeriv_of_contDiffOn {f : ℂ → ℂ} {Ω : Set ℂ}
    (hΩ : IsOpen Ω) (hf : ContDiffOn ℝ 1 f Ω) : ContinuousOn (planarWirtingerDeriv f) Ω := by
  have hdf := hf.continuousOn_fderiv_of_isOpen hΩ le_rfl
  have heq : planarWirtingerDeriv f =
      fun z ↦ (2 : ℂ)⁻¹ * (fderiv ℝ f z 1 - I * fderiv ℝ f z I) :=
    funext (planarWirtingerDeriv_eq_fderiv f)
  rw [heq]
  exact continuousOn_const.mul ((hdf.clm_apply continuousOn_const).sub
    (continuousOn_const.mul (hdf.clm_apply continuousOn_const)))

private lemma continuousOn_planarWirtingerDerivBar_of_contDiffOn {f : ℂ → ℂ} {Ω : Set ℂ}
    (hΩ : IsOpen Ω) (hf : ContDiffOn ℝ 1 f Ω) : ContinuousOn (planarWirtingerDerivBar f) Ω := by
  have hdf := hf.continuousOn_fderiv_of_isOpen hΩ le_rfl
  have heq : planarWirtingerDerivBar f =
      fun z ↦ (2 : ℂ)⁻¹ * (fderiv ℝ f z 1 + I * fderiv ℝ f z I) :=
    funext (planarWirtingerDerivBar_eq_fderiv f)
  rw [heq]
  exact continuousOn_const.mul ((hdf.clm_apply continuousOn_const).add
    (continuousOn_const.mul (hdf.clm_apply continuousOn_const)))

private lemma continuousOn_complexJacobian_of_contDiffOn {f : ℂ → ℂ} {Ω : Set ℂ} (hΩ : IsOpen Ω)
    (hf : ContDiffOn ℝ 1 f Ω) : ContinuousOn (complexJacobian f) Ω := by
  have h1 := continuousOn_planarWirtingerDeriv_of_contDiffOn hΩ hf
  have h2 := continuousOn_planarWirtingerDerivBar_of_contDiffOn hΩ hf
  have heq : complexJacobian f =
      fun z ↦ ‖planarWirtingerDeriv f z‖ ^ 2 - ‖planarWirtingerDerivBar f z‖ ^ 2 :=
    funext (complexJacobian_apply f)
  rw [heq]
  exact (continuous_norm.comp_continuousOn h1).pow 2 |>.sub
    ((continuous_norm.comp_continuousOn h2).pow 2)

end OperatorNormAndHelpers

/-! ### `(K, K')`-elliptic, elliptic harmonic, and `K`-quasiregular harmonic mappings -/

section EllipticDefinitions

/-- A planar map `f : ℂ → ℂ` is *`(K, K')`-elliptic on `Ω`* if `1 ≤ K`, `0 ≤ K'`, `f` is
continuous and `ACL²` on `Ω` (`IsACLOn Ω f` and `‖fderiv ℝ f ·‖^2` locally integrable on `Ω`), `f`
is `ℝ`-differentiable a.e. on `Ω`, `J_f(z) > 0` a.e. on `Ω`, and
`‖fderiv ℝ f z‖^2 ≤ K * complexJacobian f z + K'` a.e. on `Ω`. -/
def IsEllipticOn (K K' : ℝ) (f : ℂ → ℂ) (Ω : Set ℂ) : Prop :=
  1 ≤ K ∧
    0 ≤ K' ∧
    ContinuousOn f Ω ∧
    IsACLOn Ω f ∧
    LocallyIntegrableOn (fun z : ℂ ↦ ‖fderiv ℝ f z‖ ^ 2) Ω volume ∧
    (∀ᵐ z : ℂ ∂volume.restrict Ω, DifferentiableAt ℝ f z) ∧
    (∀ᵐ z : ℂ ∂volume.restrict Ω, 0 < complexJacobian f z) ∧
    (∀ᵐ z : ℂ ∂volume.restrict Ω, ‖fderiv ℝ f z‖ ^ 2 ≤ K * complexJacobian f z + K')

/-- Explicit propositional formula for `Complex.IsEllipticOn`. -/
lemma isEllipticOn_def (K K' : ℝ) (f : ℂ → ℂ) (Ω : Set ℂ) :
    IsEllipticOn K K' f Ω =
      (1 ≤ K ∧
        0 ≤ K' ∧
        ContinuousOn f Ω ∧
        IsACLOn Ω f ∧
        LocallyIntegrableOn (fun z : ℂ ↦ ‖fderiv ℝ f z‖ ^ 2) Ω volume ∧
        (∀ᵐ z : ℂ ∂volume.restrict Ω, DifferentiableAt ℝ f z) ∧
        (∀ᵐ z : ℂ ∂volume.restrict Ω, 0 < complexJacobian f z) ∧
        (∀ᵐ z : ℂ ∂volume.restrict Ω,
          ‖fderiv ℝ f z‖ ^ 2 ≤ K * complexJacobian f z + K')) := rfl

/-- Definitional characterization of `Complex.IsEllipticOn`. -/
@[simp, grind =]
lemma isEllipticOn_iff {K K' : ℝ} {f : ℂ → ℂ} {Ω : Set ℂ} :
    IsEllipticOn K K' f Ω ↔
      1 ≤ K ∧
        0 ≤ K' ∧
        ContinuousOn f Ω ∧
        IsACLOn Ω f ∧
        LocallyIntegrableOn (fun z : ℂ ↦ ‖fderiv ℝ f z‖ ^ 2) Ω volume ∧
        (∀ᵐ z : ℂ ∂volume.restrict Ω, DifferentiableAt ℝ f z) ∧
        (∀ᵐ z : ℂ ∂volume.restrict Ω, 0 < complexJacobian f z) ∧
        (∀ᵐ z : ℂ ∂volume.restrict Ω,
          ‖fderiv ℝ f z‖ ^ 2 ≤ K * complexJacobian f z + K') := Iff.rfl

/-- Lower bound `1 ≤ K` projection for `Complex.IsEllipticOn`. -/
lemma IsEllipticOn.one_le {K K' : ℝ} {f : ℂ → ℂ} {Ω : Set ℂ} (h : IsEllipticOn K K' f Ω) :
    1 ≤ K := h.1

/-- Nonnegativity `0 ≤ K'` projection for `Complex.IsEllipticOn`. -/
lemma IsEllipticOn.nonneg {K K' : ℝ} {f : ℂ → ℂ} {Ω : Set ℂ} (h : IsEllipticOn K K' f Ω) :
    0 ≤ K' := h.2.1

/-- Continuity projection for `Complex.IsEllipticOn`. -/
lemma IsEllipticOn.continuousOn {K K' : ℝ} {f : ℂ → ℂ} {Ω : Set ℂ}
    (h : IsEllipticOn K K' f Ω) : ContinuousOn f Ω := h.2.2.1

/-- `IsACLOn Ω f` projection for `Complex.IsEllipticOn`. -/
lemma IsEllipticOn.isACLOn {K K' : ℝ} {f : ℂ → ℂ} {Ω : Set ℂ} (h : IsEllipticOn K K' f Ω) :
    IsACLOn Ω f := h.2.2.2.1

/-- Local $L^2$-gradient projection for `Complex.IsEllipticOn`. -/
lemma IsEllipticOn.locallyIntegrableOn {K K' : ℝ} {f : ℂ → ℂ} {Ω : Set ℂ}
    (h : IsEllipticOn K K' f Ω) :
    LocallyIntegrableOn (fun z : ℂ ↦ ‖fderiv ℝ f z‖ ^ 2) Ω volume := h.2.2.2.2.1

/-- Almost-everywhere `ℝ`-differentiability projection for `Complex.IsEllipticOn`. -/
lemma IsEllipticOn.ae_differentiableAt {K K' : ℝ} {f : ℂ → ℂ} {Ω : Set ℂ}
    (h : IsEllipticOn K K' f Ω) :
    ∀ᵐ z : ℂ ∂volume.restrict Ω, DifferentiableAt ℝ f z := h.2.2.2.2.2.1

/-- Almost-everywhere positive complex Jacobian projection for `Complex.IsEllipticOn`. -/
lemma IsEllipticOn.ae_complexJacobian_pos {K K' : ℝ} {f : ℂ → ℂ} {Ω : Set ℂ}
    (h : IsEllipticOn K K' f Ω) :
    ∀ᵐ z : ℂ ∂volume.restrict Ω, 0 < complexJacobian f z := h.2.2.2.2.2.2.1

/-- Almost-everywhere ellipticity inequality projection for `Complex.IsEllipticOn`. -/
lemma IsEllipticOn.ae_norm_fderiv_sq_le {K K' : ℝ} {f : ℂ → ℂ} {Ω : Set ℂ}
    (h : IsEllipticOn K K' f Ω) :
    ∀ᵐ z : ℂ ∂volume.restrict Ω, ‖fderiv ℝ f z‖ ^ 2 ≤ K * complexJacobian f z + K' :=
  h.2.2.2.2.2.2.2

/-- Parameter monotonicity in `K` and `K'` for `Complex.IsEllipticOn`. -/
theorem IsEllipticOn.mono {K₁ K₂ K₁' K₂' : ℝ} {f : ℂ → ℂ} {Ω : Set ℂ}
    (h : IsEllipticOn K₁ K₁' f Ω) (hK : K₁ ≤ K₂) (hK' : K₁' ≤ K₂') :
    IsEllipticOn K₂ K₂' f Ω := by
  refine ⟨h.one_le.trans hK, h.nonneg.trans hK', h.continuousOn, h.isACLOn,
    h.locallyIntegrableOn, h.ae_differentiableAt, h.ae_complexJacobian_pos, ?_⟩
  filter_upwards [h.ae_complexJacobian_pos, h.ae_norm_fderiv_sq_le] with z hJ hle
  nlinarith

/-- Domain monotonicity for `Complex.IsEllipticOn`. -/
theorem IsEllipticOn.mono_domain {K K' : ℝ} {f : ℂ → ℂ} {Ω₁ Ω₂ : Set ℂ}
    (h : IsEllipticOn K K' f Ω₂) (hsub : Ω₁ ⊆ Ω₂) :
    IsEllipticOn K K' f Ω₁ :=
  ⟨h.one_le, h.nonneg, h.continuousOn.mono hsub, h.isACLOn.mono hsub,
    h.locallyIntegrableOn.mono_set hsub,
    ae_restrict_of_ae_restrict_of_subset hsub h.ae_differentiableAt,
    ae_restrict_of_ae_restrict_of_subset hsub h.ae_complexJacobian_pos,
    ae_restrict_of_ae_restrict_of_subset hsub h.ae_norm_fderiv_sq_le⟩

/-- A planar map `f : ℂ → ℂ` is *`(K, K')`-elliptic harmonic on `Ω`* if it is sense-preserving on
`Ω`, harmonic on neighborhoods of `Ω`, and `(K, K')`-elliptic on `Ω`. -/
def IsEllipticHarmonicOn (K K' : ℝ) (f : ℂ → ℂ) (Ω : Set ℂ) : Prop :=
  IsSensePreservingOn f Ω ∧ HarmonicOnNhd f Ω ∧ IsEllipticOn K K' f Ω

/-- Explicit propositional formula for `Complex.IsEllipticHarmonicOn`. -/
lemma isEllipticHarmonicOn_def (K K' : ℝ) (f : ℂ → ℂ) (Ω : Set ℂ) :
    IsEllipticHarmonicOn K K' f Ω =
      (IsSensePreservingOn f Ω ∧ HarmonicOnNhd f Ω ∧ IsEllipticOn K K' f Ω) := rfl

/-- Definitional characterization of `Complex.IsEllipticHarmonicOn`. -/
@[simp, grind =]
lemma isEllipticHarmonicOn_iff {K K' : ℝ} {f : ℂ → ℂ} {Ω : Set ℂ} :
    IsEllipticHarmonicOn K K' f Ω ↔
      IsSensePreservingOn f Ω ∧ HarmonicOnNhd f Ω ∧ IsEllipticOn K K' f Ω := Iff.rfl

/-- Parameter monotonicity for `Complex.IsEllipticHarmonicOn`. -/
theorem IsEllipticHarmonicOn.mono {K₁ K₂ K₁' K₂' : ℝ} {f : ℂ → ℂ} {Ω : Set ℂ}
    (h : IsEllipticHarmonicOn K₁ K₁' f Ω) (hK : K₁ ≤ K₂) (hK' : K₁' ≤ K₂') :
    IsEllipticHarmonicOn K₂ K₂' f Ω :=
  ⟨h.1, h.2.1, h.2.2.mono hK hK'⟩

/-- Domain monotonicity for `Complex.IsEllipticHarmonicOn`. -/
theorem IsEllipticHarmonicOn.mono_domain {K K' : ℝ} {f : ℂ → ℂ} {Ω₁ Ω₂ : Set ℂ}
    (h : IsEllipticHarmonicOn K K' f Ω₂) (hsub : Ω₁ ⊆ Ω₂) :
    IsEllipticHarmonicOn K K' f Ω₁ :=
  ⟨fun z hz ↦ h.1 z (hsub hz), h.2.1.mono hsub, h.2.2.mono_domain hsub⟩

/-- A sense-preserving harmonic mapping on an open domain `Ω` satisfying `1 ≤ K`, `0 ≤ K'`, and the
pointwise ellipticity bound `‖fderiv ℝ f z‖^2 ≤ K * complexJacobian f z + K'` on `Ω` is
`(K, K')`-elliptic harmonic on `Ω`. -/
theorem isEllipticHarmonicOn_of_harmonicOnNhd {K K' : ℝ} {f : ℂ → ℂ} {Ω : Set ℂ}
    (hΩ : IsOpen Ω) (hK : 1 ≤ K) (hK' : 0 ≤ K')
    (hsense : IsSensePreservingOn f Ω) (hf : HarmonicOnNhd f Ω)
    (hle : ∀ z ∈ Ω, maxDirectionalStretch f z ^ 2 ≤ K * complexJacobian f z + K') :
    IsEllipticHarmonicOn K K' f Ω := by
  have hc1 : ContDiffOn ℝ 1 f Ω := contDiffOn_one_of_harmonicOnNhd hf
  have hcont_fderiv : ContinuousOn (fun z : ℂ ↦ ‖fderiv ℝ f z‖ ^ 2) Ω :=
    (continuous_norm.comp_continuousOn (hc1.continuousOn_fderiv_of_isOpen hΩ le_rfl)).pow 2
  refine ⟨hsense, hf, hK, hK', hc1.continuousOn, isACLOn_of_contDiffOn hc1,
    hcont_fderiv.locallyIntegrableOn hΩ.measurableSet, ?_, ?_, ?_⟩
  · rw [ae_restrict_iff' hΩ.measurableSet]
    exact Eventually.of_forall fun z hz ↦ (hf z hz).1.differentiableAt two_ne_zero
  · rw [ae_restrict_iff' hΩ.measurableSet]
    exact Eventually.of_forall fun z hz ↦
      isSensePreservingOn_iff_complexJacobian_pos.mp hsense z hz
  · rw [ae_restrict_iff' hΩ.measurableSet]
    exact Eventually.of_forall fun z hz ↦ by
      rw [norm_fderiv_eq_maxDirectionalStretch]
      exact hle z hz

/-- On an open domain `Ω`, `(K, K')`-elliptic harmonicity implies the pointwise bound
`maxDirectionalStretch f z ^ 2 ≤ K * complexJacobian f z + K'` everywhere on `Ω`. -/
theorem IsEllipticHarmonicOn.maxDirectionalStretch_sq_le {K K' : ℝ} {f : ℂ → ℂ} {Ω : Set ℂ}
    (hΩ : IsOpen Ω) (h : IsEllipticHarmonicOn K K' f Ω) :
    ∀ z ∈ Ω, maxDirectionalStretch f z ^ 2 ≤ K * complexJacobian f z + K' := by
  have hc1 : ContDiffOn ℝ 1 f Ω := contDiffOn_one_of_harmonicOnNhd h.2.1
  have hdf := hc1.continuousOn_fderiv_of_isOpen hΩ le_rfl
  have hJ_cont : ContinuousOn (fun z : ℂ ↦ K * complexJacobian f z + K') Ω :=
    (continuousOn_const.mul (continuousOn_complexJacobian_of_contDiffOn hΩ hc1)).add
      continuousOn_const
  intro z hz
  rw [← norm_fderiv_eq_maxDirectionalStretch]
  exact forall_le_of_ae_restrict_open_of_continuousOn hΩ
    ((continuous_norm.comp_continuousOn hdf).pow 2) hJ_cont h.2.2.ae_norm_fderiv_sq_le z hz

/-- A planar map `f : ℂ → ℂ` is *`K`-quasiregular harmonic on `Ω`* if `1 ≤ K`, `f` is
sense-preserving on `Ω`, harmonic on neighborhoods of `Ω`, and
`maxDirectionalStretch f z ≤ K * minDirectionalStretch f z` for every `z ∈ Ω`. -/
def IsQuasiregularHarmonicOn (K : ℝ) (f : ℂ → ℂ) (Ω : Set ℂ) : Prop :=
  1 ≤ K ∧
    IsSensePreservingOn f Ω ∧
    HarmonicOnNhd f Ω ∧
    ∀ z ∈ Ω, maxDirectionalStretch f z ≤ K * minDirectionalStretch f z

/-- Explicit propositional formula for `Complex.IsQuasiregularHarmonicOn`. -/
lemma isQuasiregularHarmonicOn_def (K : ℝ) (f : ℂ → ℂ) (Ω : Set ℂ) :
    IsQuasiregularHarmonicOn K f Ω =
      (1 ≤ K ∧
        IsSensePreservingOn f Ω ∧
        HarmonicOnNhd f Ω ∧
        ∀ z ∈ Ω, maxDirectionalStretch f z ≤ K * minDirectionalStretch f z) := rfl

/-- Definitional characterization of `Complex.IsQuasiregularHarmonicOn`. -/
@[simp, grind =]
lemma isQuasiregularHarmonicOn_iff {K : ℝ} {f : ℂ → ℂ} {Ω : Set ℂ} :
    IsQuasiregularHarmonicOn K f Ω ↔
      1 ≤ K ∧
        IsSensePreservingOn f Ω ∧
        HarmonicOnNhd f Ω ∧
        ∀ z ∈ Ω, maxDirectionalStretch f z ≤ K * minDirectionalStretch f z := Iff.rfl

/-- Parameter monotonicity for `Complex.IsQuasiregularHarmonicOn`. -/
theorem IsQuasiregularHarmonicOn.mono {K₁ K₂ : ℝ} {f : ℂ → ℂ} {Ω : Set ℂ}
    (h : IsQuasiregularHarmonicOn K₁ f Ω) (hK : K₁ ≤ K₂) :
    IsQuasiregularHarmonicOn K₂ f Ω :=
  ⟨h.1.trans hK, h.2.1, h.2.2.1, fun z hz ↦
    (h.2.2.2 z hz).trans (mul_le_mul_of_nonneg_right hK (minDirectionalStretch_nonneg f z))⟩

/-- Domain monotonicity for `Complex.IsQuasiregularHarmonicOn`. -/
theorem IsQuasiregularHarmonicOn.mono_domain {K : ℝ} {f : ℂ → ℂ} {Ω₁ Ω₂ : Set ℂ}
    (h : IsQuasiregularHarmonicOn K f Ω₂) (hsub : Ω₁ ⊆ Ω₂) :
    IsQuasiregularHarmonicOn K f Ω₁ :=
  ⟨h.1, fun z hz ↦ h.2.1 z (hsub hz), h.2.2.1.mono hsub,
    fun z hz ↦ h.2.2.2 z (hsub hz)⟩

/-- `K`-quasiregular harmonicity on `Ω` is equivalent to replacing the stretch-ratio bound
`Λ_f ≤ K * λ_f` with the quadratic distortion bound `Λ_f^2 ≤ K * J_f` everywhere on `Ω`. -/
theorem isQuasiregularHarmonicOn_iff_maxDirectionalStretch_sq_le {K : ℝ} {f : ℂ → ℂ} {Ω : Set ℂ} :
    IsQuasiregularHarmonicOn K f Ω ↔
      1 ≤ K ∧
        IsSensePreservingOn f Ω ∧
        HarmonicOnNhd f Ω ∧
        ∀ z ∈ Ω, maxDirectionalStretch f z ^ 2 ≤ K * complexJacobian f z := by
  refine and_congr_right fun _ ↦ and_congr_right fun hsense ↦ and_congr_right fun _ ↦ ?_
  refine forall₂_congr fun z hz ↦ ?_
  have hJ_pos : 0 < complexJacobian f z :=
    isSensePreservingOn_iff_complexJacobian_pos.mp hsense z hz
  have hΛ_pos : 0 < maxDirectionalStretch f z := by
    have hlt : ‖planarWirtingerDerivBar f z‖ < ‖planarWirtingerDeriv f z‖ := hsense z hz
    rw [maxDirectionalStretch_apply]
    linarith [norm_nonneg (planarWirtingerDerivBar f z)]
  rw [← maxDirectionalStretch_mul_minDirectionalStretch_eq_complexJacobian hJ_pos.le,
    sq, ← mul_assoc, mul_comm K (maxDirectionalStretch f z), mul_assoc,
    mul_le_mul_iff_right₀ hΛ_pos]

/-- On an open domain `Ω`, `K`-quasiregular harmonicity is equivalent to `(K, 0)`-elliptic
harmonicity. -/
theorem isQuasiregularHarmonicOn_iff_isEllipticHarmonicOn_zero {K : ℝ} {f : ℂ → ℂ} {Ω : Set ℂ}
    (hΩ : IsOpen Ω) :
    IsQuasiregularHarmonicOn K f Ω ↔ IsEllipticHarmonicOn K 0 f Ω := by
  constructor
  · intro h
    obtain ⟨hK, hsense, hf, hsq⟩ := isQuasiregularHarmonicOn_iff_maxDirectionalStretch_sq_le.mp h
    exact isEllipticHarmonicOn_of_harmonicOnNhd hΩ hK le_rfl hsense hf fun z hz ↦ by
      simpa only [add_zero] using hsq z hz
  · intro h
    refine isQuasiregularHarmonicOn_iff_maxDirectionalStretch_sq_le.mpr
      ⟨h.2.2.one_le, h.1, h.2.1, fun z hz ↦ ?_⟩
    simpa only [add_zero] using h.maxDirectionalStretch_sq_le hΩ z hz

/-- Every `K`-quasiregular harmonic map on an open domain `Ω` is `(K, 0)`-elliptic harmonic on
`Ω`. -/
theorem IsQuasiregularHarmonicOn.isEllipticHarmonicOn {K : ℝ} {f : ℂ → ℂ} {Ω : Set ℂ}
    (hΩ : IsOpen Ω) (h : IsQuasiregularHarmonicOn K f Ω) :
    IsEllipticHarmonicOn K 0 f Ω :=
  (isQuasiregularHarmonicOn_iff_isEllipticHarmonicOn_zero hΩ).mp h

/-- Every `K`-quasiregular harmonic map on an open domain `Ω` satisfies `IsKQuasiregularOn K f Ω`.
-/
theorem IsQuasiregularHarmonicOn.isKQuasiregularOn {K : ℝ} {f : ℂ → ℂ} {Ω : Set ℂ}
    (hΩ : IsOpen Ω) (h : IsQuasiregularHarmonicOn K f Ω) :
    IsKQuasiregularOn K f Ω := by
  have he := h.isEllipticHarmonicOn hΩ
  refine ⟨h.1, he.2.2.continuousOn, he.2.2.isACLOn, he.2.2.locallyIntegrableOn,
    he.2.2.ae_differentiableAt, ?_, ?_⟩
  · filter_upwards [he.2.2.ae_complexJacobian_pos] with z hz using hz.le
  · rw [ae_restrict_iff' hΩ.measurableSet]
    refine Eventually.of_forall fun z hz ↦ ?_
    have hlt : ‖planarWirtingerDerivBar f z‖ < ‖planarWirtingerDeriv f z‖ := h.2.1 z hz
    have hrat := h.2.2.2 z hz
    rw [maxDirectionalStretch_apply, minDirectionalStretch_apply,
      abs_of_nonneg (sub_nonneg.mpr hlt.le)] at hrat
    have hKpos : 0 < K + 1 := by linarith [h.1]
    rw [beltramiEccentricity_def, div_mul_eq_mul_div, le_div_iff₀ hKpos]
    linarith

/-- A planar map `f : ℂ → ℂ` is a *`K`-quasiconformal harmonic mapping from `Ω` onto `Ω'`* if it
is `K`-quasiregular harmonic on `Ω` and restricts to a homeomorphism `Ω ≃ₜ Ω'`. -/
def IsQuasiconformalHarmonicOn (K : ℝ) (f : ℂ → ℂ) (Ω Ω' : Set ℂ) : Prop :=
  IsQuasiregularHarmonicOn K f Ω ∧ ∃ e : Ω ≃ₜ Ω', ∀ z : Ω, (e z : ℂ) = f z.val

/-- Explicit propositional formula for `Complex.IsQuasiconformalHarmonicOn`. -/
lemma isQuasiconformalHarmonicOn_def (K : ℝ) (f : ℂ → ℂ) (Ω Ω' : Set ℂ) :
    IsQuasiconformalHarmonicOn K f Ω Ω' =
      (IsQuasiregularHarmonicOn K f Ω ∧ ∃ e : Ω ≃ₜ Ω', ∀ z : Ω, (e z : ℂ) = f z.val) := rfl

/-- Definitional characterization of `Complex.IsQuasiconformalHarmonicOn`. -/
@[simp, grind =]
lemma isQuasiconformalHarmonicOn_iff {K : ℝ} {f : ℂ → ℂ} {Ω Ω' : Set ℂ} :
    IsQuasiconformalHarmonicOn K f Ω Ω' ↔
      IsQuasiregularHarmonicOn K f Ω ∧ ∃ e : Ω ≃ₜ Ω', ∀ z : Ω, (e z : ℂ) = f z.val := Iff.rfl

/-- Parameter monotonicity for `Complex.IsQuasiconformalHarmonicOn`. -/
theorem IsQuasiconformalHarmonicOn.mono {K₁ K₂ : ℝ} {f : ℂ → ℂ} {Ω Ω' : Set ℂ}
    (h : IsQuasiconformalHarmonicOn K₁ f Ω Ω') (hK : K₁ ≤ K₂) :
    IsQuasiconformalHarmonicOn K₂ f Ω Ω' :=
  ⟨h.1.mono hK, h.2⟩

/-- Every `K`-quasiconformal harmonic mapping on an open domain `Ω` onto `Ω'` satisfies the
analytic Sobolev condition `Complex.IsQuasiconformalHomeomorphOn K f Ω Ω'`. -/
theorem IsQuasiconformalHarmonicOn.isQuasiconformalHomeomorphOn {K : ℝ} {f : ℂ → ℂ} {Ω Ω' : Set ℂ}
    (hΩ : IsOpen Ω) (h : IsQuasiconformalHarmonicOn K f Ω Ω') :
    IsQuasiconformalHomeomorphOn K f Ω Ω' := by
  have hqr := h.1.isKQuasiregularOn hΩ
  have he := h.1.isEllipticHarmonicOn hΩ
  exact ⟨h.1.1, h.2, hqr.2.2.1, hqr.2.2.2.1, hqr.2.2.2.2.1, he.2.2.ae_complexJacobian_pos,
    hqr.2.2.2.2.2.2⟩

end EllipticDefinitions

/-! ### Chen--Ponnusamy (2020) characterization of `(K, K')`-elliptic mappings -/

section ChenPonnusamyLemmaH

/-- Core pointwise Chen--Ponnusamy inequality: if `1 ≤ K`, `0 ≤ J_f(z)`, and
`‖Df(z)‖^2 ≤ K * J_f(z) + K'`, then
`‖∂_{\bar z} f(z)‖ ≤ ((K - 1) / (K + 1)) * ‖∂_z f(z)‖ + √K' / (K + 1)`. -/
theorem norm_planarWirtingerDerivBar_le_of_norm_fderiv_sq_le {K K' : ℝ} {f : ℂ → ℂ} {z : ℂ}
    (hK : 1 ≤ K) (hJ : 0 ≤ complexJacobian f z)
    (hle : ‖fderiv ℝ f z‖ ^ 2 ≤ K * complexJacobian f z + K') :
    ‖planarWirtingerDerivBar f z‖ ≤
      ((K - 1) / (K + 1)) * ‖planarWirtingerDeriv f z‖ + Real.sqrt K' / (K + 1) := by
  set a : ℝ := ‖planarWirtingerDeriv f z‖
  set b : ℝ := ‖planarWirtingerDerivBar f z‖
  have ha : 0 ≤ a := norm_nonneg _
  have hb : 0 ≤ b := norm_nonneg _
  have hba : b ≤ a := by
    rw [complexJacobian_apply, sub_nonneg, sq_le_sq₀ hb ha] at hJ
    exact hJ
  have hK1_pos : 0 < K + 1 := by linarith
  rw [norm_fderiv_eq_maxDirectionalStretch, maxDirectionalStretch_apply,
    complexJacobian_apply] at hle
  by_cases hsign : (K + 1) * b ≤ (K - 1) * a
  · calc
      b = ((K + 1) * b) / (K + 1) := by field_simp [hK1_pos.ne']
      _ ≤ ((K - 1) * a) / (K + 1) := div_le_div_of_nonneg_right hsign hK1_pos.le
      _ ≤ ((K - 1) / (K + 1)) * a + Real.sqrt K' / (K + 1) := by
            rw [div_mul_eq_mul_div]
            exact le_add_of_nonneg_right (div_nonneg (Real.sqrt_nonneg K') hK1_pos.le)
  · push Not at hsign
    have hdiff_pos : 0 < (K + 1) * b - (K - 1) * a := sub_pos.mpr hsign
    have hfactor : ((K + 1) * b - (K - 1) * a) * (a + b) =
        (a + b) ^ 2 - K * (a ^ 2 - b ^ 2) := by ring
    have hcomp : (K + 1) * b - (K - 1) * a ≤ a + b := by nlinarith
    have hsq : ((K + 1) * b - (K - 1) * a) ^ 2 ≤ K' := by
      calc
        ((K + 1) * b - (K - 1) * a) ^ 2
            = ((K + 1) * b - (K - 1) * a) * ((K + 1) * b - (K - 1) * a) := sq _
        _ ≤ ((K + 1) * b - (K - 1) * a) * (a + b) :=
              mul_le_mul_of_nonneg_left hcomp hdiff_pos.le
        _ = (a + b) ^ 2 - K * (a ^ 2 - b ^ 2) := hfactor
        _ ≤ K' := by linarith
    have hsqrt : (K + 1) * b - (K - 1) * a ≤ Real.sqrt K' := by
      calc
        (K + 1) * b - (K - 1) * a = Real.sqrt (((K + 1) * b - (K - 1) * a) ^ 2) :=
          (Real.sqrt_sq hdiff_pos.le).symm
        _ ≤ Real.sqrt K' := Real.sqrt_le_sqrt hsq
    calc
      b = ((K + 1) * b) / (K + 1) := by field_simp [hK1_pos.ne']
      _ ≤ ((K - 1) * a + Real.sqrt K') / (K + 1) := by
            exact div_le_div_of_nonneg_right (by linarith) hK1_pos.le
      _ = ((K - 1) / (K + 1)) * a + Real.sqrt K' / (K + 1) := by ring

/-- Pointwise maximal-stretch bound: if `1 ≤ K`, `0 ≤ J_f(z)`,
`‖Df(z)‖^2 ≤ K * J_f(z) + K'`, and `λ_f(z) ≤ lam`, then `Λ_f(z) ≤ K * lam + √K'`. -/
theorem maxDirectionalStretch_le_mul_minDirectionalStretch_add_sqrt {K K' lam : ℝ}
    {f : ℂ → ℂ} {z : ℂ} (hK : 1 ≤ K) (hJ : 0 ≤ complexJacobian f z)
    (hle : ‖fderiv ℝ f z‖ ^ 2 ≤ K * complexJacobian f z + K')
    (hlam : minDirectionalStretch f z ≤ lam) :
    maxDirectionalStretch f z ≤ K * lam + Real.sqrt K' := by
  have hb := norm_planarWirtingerDerivBar_le_of_norm_fderiv_sq_le hK hJ hle
  have hba : ‖planarWirtingerDerivBar f z‖ ≤ ‖planarWirtingerDeriv f z‖ := by
    rw [complexJacobian_apply, sub_nonneg, sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)] at hJ
    exact hJ
  have hmin : ‖planarWirtingerDeriv f z‖ - ‖planarWirtingerDerivBar f z‖ ≤ lam := by
    simpa [minDirectionalStretch_apply, abs_of_nonneg (sub_nonneg.mpr hba)] using hlam
  have hK1_pos : 0 < K + 1 := by linarith
  have hb_mul : (K + 1) * ‖planarWirtingerDerivBar f z‖ ≤
      (K - 1) * ‖planarWirtingerDeriv f z‖ + Real.sqrt K' := by
    have hmul := mul_le_mul_of_nonneg_left hb hK1_pos.le
    field_simp [hK1_pos.ne'] at hmul
    linarith
  have hmin_mul : (K + 1) * ‖planarWirtingerDeriv f z‖ -
      (K + 1) * ‖planarWirtingerDerivBar f z‖ ≤ (K + 1) * lam := by
    rw [← mul_sub]
    exact mul_le_mul_of_nonneg_left hmin hK1_pos.le
  have hdiff_id : (K + 1) * ‖planarWirtingerDeriv f z‖ -
      (K - 1) * ‖planarWirtingerDeriv f z‖ = 2 * ‖planarWirtingerDeriv f z‖ := by ring
  have ha2 : 2 * ‖planarWirtingerDeriv f z‖ ≤ (K + 1) * lam + Real.sqrt K' := by linarith
  have hsum_id : (K + 1) * ‖planarWirtingerDeriv f z‖ +
      (K - 1) * ‖planarWirtingerDeriv f z‖ = 2 * K * ‖planarWirtingerDeriv f z‖ := by ring
  have hsum : (K + 1) * maxDirectionalStretch f z ≤
      2 * K * ‖planarWirtingerDeriv f z‖ + Real.sqrt K' := by
    rw [maxDirectionalStretch_apply, mul_add]
    linarith
  have hK0 : 0 ≤ K := by linarith
  have haK : 2 * K * ‖planarWirtingerDeriv f z‖ ≤
      K * ((K + 1) * lam + Real.sqrt K') := by
    have hmul := mul_le_mul_of_nonneg_left ha2 hK0
    linarith
  have h_rhs : K * ((K + 1) * lam + Real.sqrt K') + Real.sqrt K' =
      (K + 1) * (K * lam + Real.sqrt K') := by ring
  have hcomb : (K + 1) * maxDirectionalStretch f z ≤ (K + 1) * (K * lam + Real.sqrt K') := by
    linarith
  exact le_of_mul_le_mul_left hcomb hK1_pos

/-- Almost-everywhere Chen--Ponnusamy inequality for any `(K, K')`-elliptic mapping. -/
theorem IsEllipticOn.ae_norm_planarWirtingerDerivBar_le {K K' : ℝ} {f : ℂ → ℂ} {Ω : Set ℂ}
    (h : IsEllipticOn K K' f Ω) :
    ∀ᵐ z : ℂ ∂volume.restrict Ω,
      ‖planarWirtingerDerivBar f z‖ ≤
        ((K - 1) / (K + 1)) * ‖planarWirtingerDeriv f z‖ + Real.sqrt K' / (K + 1) := by
  filter_upwards [h.ae_complexJacobian_pos, h.ae_norm_fderiv_sq_le] with z hJ hle
  exact norm_planarWirtingerDerivBar_le_of_norm_fderiv_sq_le h.one_le hJ.le hle

/-- Pointwise Chen--Ponnusamy inequality everywhere on an open domain `Ω` for $C^1$
`(K, K')`-elliptic mappings. -/
theorem IsEllipticOn.norm_planarWirtingerDerivBar_le_of_contDiffOn {K K' : ℝ} {f : ℂ → ℂ}
    {Ω : Set ℂ} (hΩ : IsOpen Ω) (hf : ContDiffOn ℝ 1 f Ω) (he : IsEllipticOn K K' f Ω) :
    ∀ z ∈ Ω, ‖planarWirtingerDerivBar f z‖ ≤
      ((K - 1) / (K + 1)) * ‖planarWirtingerDeriv f z‖ + Real.sqrt K' / (K + 1) := by
  have h1 : ContinuousOn (fun z ↦ ‖planarWirtingerDerivBar f z‖) Ω :=
    continuous_norm.comp_continuousOn (continuousOn_planarWirtingerDerivBar_of_contDiffOn hΩ hf)
  have h2 : ContinuousOn (fun z ↦
      ((K - 1) / (K + 1)) * ‖planarWirtingerDeriv f z‖ + Real.sqrt K' / (K + 1)) Ω :=
    (continuousOn_const.mul (continuous_norm.comp_continuousOn
      (continuousOn_planarWirtingerDeriv_of_contDiffOn hΩ hf))).add continuousOn_const
  exact forall_le_of_ae_restrict_open_of_continuousOn hΩ h1 h2 he.ae_norm_planarWirtingerDerivBar_le

/-- Pointwise maximal-stretch bound `Λ_f(z) ≤ K * lam + √K'` everywhere on an open domain `Ω` for
a $C^1$ `(K, K')`-elliptic mapping with `λ_f(z) ≤ lam`. -/
theorem IsEllipticOn.maxDirectionalStretch_le_of_contDiffOn {K K' lam : ℝ} {f : ℂ → ℂ}
    {Ω : Set ℂ} (hΩ : IsOpen Ω) (hf : ContDiffOn ℝ 1 f Ω) (he : IsEllipticOn K K' f Ω)
    {z : ℂ} (hz : z ∈ Ω) (hlam : minDirectionalStretch f z ≤ lam) :
    maxDirectionalStretch f z ≤ K * lam + Real.sqrt K' := by
  have hdf := hf.continuousOn_fderiv_of_isOpen hΩ le_rfl
  have hJ_cont := continuousOn_complexJacobian_of_contDiffOn hΩ hf
  have hK_cont : ContinuousOn (fun w ↦ K * complexJacobian f w + K') Ω :=
    (continuousOn_const.mul hJ_cont).add continuousOn_const
  have hJ_z : 0 ≤ complexJacobian f z := by
    have hneg : ∀ᵐ w : ℂ ∂volume.restrict Ω, (0 : ℝ) ≤ complexJacobian f w := by
      filter_upwards [he.ae_complexJacobian_pos] with w hw using hw.le
    exact forall_le_of_ae_restrict_open_of_continuousOn hΩ continuousOn_const hJ_cont hneg z hz
  have hle_z : ‖fderiv ℝ f z‖ ^ 2 ≤ K * complexJacobian f z + K' :=
    forall_le_of_ae_restrict_open_of_continuousOn hΩ
      ((continuous_norm.comp_continuousOn hdf).pow 2) hK_cont he.ae_norm_fderiv_sq_le z hz
  exact maxDirectionalStretch_le_mul_minDirectionalStretch_add_sqrt
    he.one_le hJ_z hle_z hlam

/-- Converse of Chen--Ponnusamy (2020) Lemma H: a sense-preserving $C^1$ mapping on an open
domain `Ω` satisfying `‖∂_{\bar z} f z‖ ≤ k₁ * ‖∂_z f z‖ + k₂` with `k₁ ∈ [0, 1)`
is `(K, K')`-elliptic on `Ω` for explicit parameters `K ≥ 1` and `K' ≥ 0`. -/
theorem exists_isEllipticOn_of_norm_planarWirtingerDerivBar_le {k₁ k₂ : ℝ} {f : ℂ → ℂ}
    {Ω : Set ℂ} (hΩ : IsOpen Ω) (hf : ContDiffOn ℝ 1 f Ω) (hsense : IsSensePreservingOn f Ω)
    (hk₁0 : 0 ≤ k₁) (hk₁1 : k₁ < 1)
    (hle : ∀ z ∈ Ω, ‖planarWirtingerDerivBar f z‖ ≤ k₁ * ‖planarWirtingerDeriv f z‖ + k₂) :
    ∃ K K' : ℝ, IsEllipticOn K K' f Ω := by
  let K : ℝ := 2 * (1 + k₁) / (1 - k₁)
  have h1k₁ : 0 < 1 - k₁ := sub_pos.mpr hk₁1
  have h1pk₁ : 0 < 1 + k₁ := by linarith
  have hK : 1 ≤ K := by
    rw [le_div_iff₀ h1k₁]
    linarith
  have hcoeff_pos : 0 < (1 + k₁) ^ 2 := sq_pos_of_pos h1pk₁
  let c₁ : ℝ := 2 * k₂ * ((1 + k₁) + K * k₁)
  let c₀ : ℝ := k₂ ^ 2 * (1 + K)
  let K' : ℝ := c₁ ^ 2 / (4 * (1 + k₁) ^ 2) + c₀
  have hK' : 0 ≤ K' := by
    have hc₀ : 0 ≤ c₀ := mul_nonneg (sq_nonneg k₂) (by linarith)
    have hc₁ : 0 ≤ c₁ ^ 2 / (4 * (1 + k₁) ^ 2) := div_nonneg (sq_nonneg c₁) (by positivity)
    linarith
  have hcont_fderiv : ContinuousOn (fun z : ℂ ↦ ‖fderiv ℝ f z‖ ^ 2) Ω :=
    (continuous_norm.comp_continuousOn (hf.continuousOn_fderiv_of_isOpen hΩ le_rfl)).pow 2
  refine ⟨K, K', hK, hK', hf.continuousOn, isACLOn_of_contDiffOn hf,
    hcont_fderiv.locallyIntegrableOn hΩ.measurableSet, ?_, ?_, ?_⟩
  · rw [ae_restrict_iff' hΩ.measurableSet]
    exact Eventually.of_forall fun z hz ↦
      (hf.contDiffAt (hΩ.mem_nhds hz)).differentiableAt one_ne_zero
  · rw [ae_restrict_iff' hΩ.measurableSet]
    exact Eventually.of_forall fun z hz ↦
      isSensePreservingOn_iff_complexJacobian_pos.mp hsense z hz
  · rw [ae_restrict_iff' hΩ.measurableSet]
    refine Eventually.of_forall fun z hz ↦ ?_
    set a : ℝ := ‖planarWirtingerDeriv f z‖
    set b : ℝ := ‖planarWirtingerDerivBar f z‖
    have hb : b ≤ k₁ * a + k₂ := hle z hz
    have hb_nonneg : 0 ≤ b := norm_nonneg _
    have ha_nonneg : 0 ≤ a := norm_nonneg _
    have hK_eq : K * (1 - k₁ ^ 2) = 2 * (1 + k₁) ^ 2 := by
      have hsq : 1 - k₁ ^ 2 = (1 - k₁) * (1 + k₁) := by ring
      dsimp only [K]
      rw [hsq]
      field_simp [h1k₁.ne']
    have hquad_id : (a + b) ^ 2 - K * (a ^ 2 - b ^ 2) ≤
        -((1 + k₁) ^ 2) * a ^ 2 + c₁ * a + c₀ := by
      have h1 : (a + b) ^ 2 ≤ ((1 + k₁) * a + k₂) ^ 2 := by
        have hsum_le : a + b ≤ (1 + k₁) * a + k₂ := by linarith
        exact pow_le_pow_left₀ (by linarith) hsum_le 2
      have h2 : b ^ 2 ≤ (k₁ * a + k₂) ^ 2 := pow_le_pow_left₀ hb_nonneg hb 2
      have hK_nonneg : 0 ≤ K := by linarith
      have h3 : K * (a ^ 2 - (k₁ * a + k₂) ^ 2) ≤ K * (a ^ 2 - b ^ 2) :=
        mul_le_mul_of_nonneg_left (sub_le_sub_left h2 (a ^ 2)) hK_nonneg
      have hexp : ((1 + k₁) * a + k₂) ^ 2 - K * (a ^ 2 - (k₁ * a + k₂) ^ 2) =
          ((1 + k₁) ^ 2 - K * (1 - k₁ ^ 2)) * a ^ 2 + c₁ * a + c₀ := by
        dsimp only [c₁, c₀]
        ring
      rw [hK_eq] at hexp
      linarith
    have hquad_max : -((1 + k₁) ^ 2) * a ^ 2 + c₁ * a + c₀ ≤ K' := by
      have hsq_nonneg : 0 ≤ (1 + k₁) ^ 2 * (a - c₁ / (2 * (1 + k₁) ^ 2)) ^ 2 :=
        mul_nonneg hcoeff_pos.le (sq_nonneg _)
      have hid : -((1 + k₁) ^ 2) * a ^ 2 + c₁ * a + c₀ =
          K' - (1 + k₁) ^ 2 * (a - c₁ / (2 * (1 + k₁) ^ 2)) ^ 2 := by
        dsimp only [K']
        field_simp [hcoeff_pos.ne']
        ring
      linarith
    rw [norm_fderiv_eq_maxDirectionalStretch, maxDirectionalStretch_apply, complexJacobian_apply]
    change (a + b) ^ 2 ≤ K * (a ^ 2 - b ^ 2) + K'
    linarith

/-- **Chen--Ponnusamy (2020) characterization (Lemma H)**: a sense-preserving $C^1$ mapping on an
open planar domain `Ω` is `(K, K')`-elliptic for some `K ≥ 1, K' ≥ 0` if and only if there exist
`k₁ ∈ [0, 1)` and `k₂ ≥ 0` such that `‖∂_{\bar z} f z‖ ≤ k₁ * ‖∂_z f z‖ + k₂` on `Ω`. -/
theorem exists_isEllipticOn_iff_contDiffOn {f : ℂ → ℂ} {Ω : Set ℂ} (hΩ : IsOpen Ω)
    (hf : ContDiffOn ℝ 1 f Ω) (hsense : IsSensePreservingOn f Ω) :
    (∃ K K' : ℝ, IsEllipticOn K K' f Ω) ↔
      ∃ k₁ k₂ : ℝ, k₁ ∈ Set.Ico (0 : ℝ) 1 ∧ 0 ≤ k₂ ∧
        ∀ z ∈ Ω, ‖planarWirtingerDerivBar f z‖ ≤ k₁ * ‖planarWirtingerDeriv f z‖ + k₂ := by
  constructor
  · rintro ⟨K, K', he⟩
    have hK1_pos : 0 < K + 1 := by linarith [he.one_le]
    refine ⟨(K - 1) / (K + 1), Real.sqrt K' / (K + 1), ?_,
      div_nonneg (Real.sqrt_nonneg K') hK1_pos.le,
      he.norm_planarWirtingerDerivBar_le_of_contDiffOn hΩ hf⟩
    exact ⟨div_nonneg (by linarith [he.one_le]) hK1_pos.le,
      (div_lt_one hK1_pos).mpr (by linarith)⟩
  · rintro ⟨k₁, k₂, ⟨hk₁0, hk₁1⟩, -, hle⟩
    exact exists_isEllipticOn_of_norm_planarWirtingerDerivBar_le hΩ hf hsense hk₁0 hk₁1 hle

end ChenPonnusamyLemmaH

/-! ### Positive non-holomorphic and negative witnesses -/

section Witnesses

/-- Positive non-holomorphic witness: for `‖c‖ < 1`, `affineBeltramiMap c` is
`(maximalDilatation ‖c‖, 0)`-elliptic harmonic on any open set `Ω`. -/
theorem isEllipticHarmonicOn_affineBeltramiMap {c : ℂ} (hc : ‖c‖ < 1) {Ω : Set ℂ}
    (hΩ : IsOpen Ω) :
    IsEllipticHarmonicOn (maximalDilatation ‖c‖) 0 (affineBeltramiMap c) Ω := by
  have hk : IsBeltramiCoeff ‖c‖ := ⟨norm_nonneg c, hc⟩
  have hc_fun : affineBeltramiMap c =
      fun z : ℂ ↦ (1 + c)⁻¹ * z + conj ((conj c / (1 + conj c)) * z) := by
    ext z
    rw [affineBeltramiMap_apply, map_mul, map_div₀, map_add, map_one, conj_conj]
    ring
  have hh : AnalyticOnNhd ℂ (fun z : ℂ ↦ (1 + c)⁻¹ * z) Ω := fun z _ ↦
    (analyticAt_const.mul analyticAt_id)
  have hg : AnalyticOnNhd ℂ (fun z : ℂ ↦ (conj c / (1 + conj c)) * z) Ω := fun z _ ↦
    (analyticAt_const.mul analyticAt_id)
  have hharm : HarmonicOnNhd (affineBeltramiMap c) Ω := by
    rw [hc_fun]
    exact harmonicOnNhd_add_conj_of_analyticOnNhd hh hg
  have hsense : IsSensePreservingOn (affineBeltramiMap c) Ω :=
    isSensePreservingOn_iff_complexJacobian_pos.mpr fun z _ ↦
      complexJacobian_affineBeltramiMap_pos hc z
  have h1c_ne : (1 : ℂ) + c ≠ 0 := fun h ↦ by
    have hc1 : c = -1 := eq_neg_of_add_eq_zero_right h
    simp [hc1] at hc
  have h1c : 0 < ‖1 + c‖ := norm_pos_iff.mpr h1c_ne
  refine isEllipticHarmonicOn_of_harmonicOnNhd hΩ (one_le_maximalDilatation hk) le_rfl hsense
    hharm fun z _ ↦ ?_
  rw [maxDirectionalStretch_apply, planarWirtingerDeriv_affineBeltramiMap,
    planarWirtingerDerivBar_affineBeltramiMap, complexJacobian_affineBeltramiMap, norm_inv,
    norm_div, maximalDilatation_def, add_zero]
  have hid : (‖1 + c‖⁻¹ + ‖c‖ / ‖1 + c‖) ^ 2 = (1 + ‖c‖) ^ 2 / ‖1 + c‖ ^ 2 := by
    field_simp [h1c.ne']
  have hmul : (1 + ‖c‖) / (1 - ‖c‖) * ((1 - ‖c‖ ^ 2) / ‖1 + c‖ ^ 2) =
      (1 + ‖c‖) ^ 2 / ‖1 + c‖ ^ 2 := by
    have h1n : 1 - ‖c‖ ≠ 0 := by linarith
    have hsq : 1 - ‖c‖ ^ 2 = (1 - ‖c‖) * (1 + ‖c‖) := by ring
    rw [hsq]
    field_simp [h1n, h1c.ne']
  rw [hid, hmul]

/-- Positive non-holomorphic witness: for `‖c‖ < 1`, `affineBeltramiMap c` is
`maximalDilatation ‖c‖`-quasiregular harmonic on any open set `Ω`. -/
theorem isQuasiregularHarmonicOn_affineBeltramiMap {c : ℂ} (hc : ‖c‖ < 1) {Ω : Set ℂ}
    (hΩ : IsOpen Ω) :
    IsQuasiregularHarmonicOn (maximalDilatation ‖c‖) (affineBeltramiMap c) Ω :=
  (isQuasiregularHarmonicOn_iff_isEllipticHarmonicOn_zero hΩ).mpr
    (isEllipticHarmonicOn_affineBeltramiMap hc hΩ)

/-- Positive non-holomorphic witness: for `‖c‖ < 1`, `affineBeltramiMap c` is a
`maximalDilatation ‖c‖`-quasiconformal harmonic mapping of `ℂ` onto `ℂ`. -/
theorem isQuasiconformalHarmonicOn_affineBeltramiMap {c : ℂ} (hc : ‖c‖ < 1) :
    IsQuasiconformalHarmonicOn (maximalDilatation ‖c‖) (affineBeltramiMap c) Set.univ Set.univ :=
  ⟨isQuasiregularHarmonicOn_affineBeltramiMap hc isOpen_univ,
    ⟨(Homeomorph.Set.univ ℂ).trans
      ((affineBeltramiHomeomorph c hc).trans (Homeomorph.Set.univ ℂ).symm),
      fun z ↦ by simp⟩⟩

/-- Positive witness: the identity map on any set `Ω` is `K`-quasiconformal harmonic from `Ω` onto
`Ω` for every `K ≥ 1`. -/
theorem isQuasiconformalHarmonicOn_id {K : ℝ} (hK : 1 ≤ K) (Ω : Set ℂ) :
    IsQuasiconformalHarmonicOn K (fun z : ℂ ↦ z) Ω Ω := by
  have h1 : IsQuasiregularHarmonicOn K (fun z : ℂ ↦ z) Ω := by
    refine ⟨hK, isSensePreservingOn_id Ω, fun z _ ↦ analyticAt_id.harmonicAt, fun z _ ↦ ?_⟩
    rw [maxDirectionalStretch_apply, minDirectionalStretch_apply]
    change ‖planarWirtingerDeriv id z‖ + ‖planarWirtingerDerivBar id z‖ ≤
      K * |‖planarWirtingerDeriv id z‖ - ‖planarWirtingerDerivBar id z‖|
    simpa [planarWirtingerDeriv_id, planarWirtingerDerivBar_id] using hK
  exact ⟨h1, ⟨Homeomorph.refl Ω, fun _ ↦ rfl⟩⟩

/-- Negative witness: complex conjugation `conj` is not `(K, K')`-elliptic on any nonempty open set
`Ω` for any `K, K' : ℝ`. -/
theorem not_isEllipticOn_conj (K K' : ℝ) {Ω : Set ℂ} (hΩ : IsOpen Ω) (hne : Ω.Nonempty) :
    ¬ IsEllipticOn K K' conj Ω := by
  intro h
  have hJ : ∀ᵐ z : ℂ ∂volume.restrict Ω, (1 : ℝ) ≤ 0 := by
    filter_upwards [h.ae_complexJacobian_pos] with z hz
    rw [complexJacobian_conj] at hz
    linarith
  obtain ⟨z, hz⟩ := hne
  exact absurd (forall_le_of_ae_restrict_open_of_continuousOn hΩ continuousOn_const
    continuousOn_const hJ z hz) (by norm_num)

/-- Negative witness: the constant zero map is not `(K, K')`-elliptic harmonic on any nonempty set
`Ω`. -/
theorem not_isEllipticHarmonicOn_zero (K K' : ℝ) {Ω : Set ℂ} (hne : Ω.Nonempty) :
    ¬ IsEllipticHarmonicOn K K' (fun _ : ℂ ↦ 0) Ω := by
  rintro ⟨hsense, _⟩
  obtain ⟨z, hz⟩ := hne
  have hlt := hsense z hz
  have hz1 : planarWirtingerDeriv (fun _ : ℂ ↦ (0 : ℂ)) z = 0 :=
    (planarWirtingerDeriv_of_differentiableAt (differentiableAt_const (0 : ℂ))).trans
      (by simp)
  rw [hz1, norm_zero] at hlt
  linarith [norm_nonneg (planarWirtingerDerivBar (fun _ : ℂ ↦ (0 : ℂ)) z)]

/-- Negative witness: complex conjugation `conj` is not `K`-quasiregular harmonic on any nonempty
open set `Ω`. -/
theorem not_isQuasiregularHarmonicOn_conj (K : ℝ) {Ω : Set ℂ} (hΩ : IsOpen Ω)
    (hne : Ω.Nonempty) :
    ¬ IsQuasiregularHarmonicOn K conj Ω := fun h ↦
  not_isEllipticOn_conj K 0 hΩ hne (h.isEllipticHarmonicOn hΩ).2.2

end Witnesses

end Complex
