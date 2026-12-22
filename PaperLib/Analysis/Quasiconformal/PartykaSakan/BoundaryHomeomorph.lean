module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Topology.Homeomorph.Defs
public import PaperLib.Analysis.HarmonicMapping.Elliptic
public import PaperLib.Analysis.HarmonicMapping.PoissonCircle

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Topology.Connected.PathConnected
import PaperLib.Analysis.HarmonicMapping.Lewy
import TauCeti.MeasureTheory.Integral.Circle.LIntegral
import TauCeti.Topology.Circle.Metric
import TauCeti.Topology.ClusterSet

/-!
# Boundary Homeomorphism Extension for Planar $K$-Quasiconformal Harmonic Disk Maps

This module proves that every $K$-quasiconformal harmonic self-mapping `f` of the open unit disk
`Metric.ball (0 : ℂ) 1` extends to a homeomorphism of the closed unit disk
`Metric.closedBall (0 : ℂ) 1` restricting to a homeomorphism of the unit circle
`Metric.sphere (0 : ℂ) 1`, and is recovered inside the open unit disk as the complex Poisson
integral of its boundary values.

The proof works in full generality for $C^1$ $K$-quasiconformal diffeomorphisms
(`PaperLib.IsQuasiconformalDiffeoOn`) between open planar domains, via:

1. **Diffeomorphism & inverse invariance**: any $K$-quasiconformal harmonic map between open planar
   domains is a $C^1$ $K$-quasiconformal diffeomorphism
   (`PaperLib.isQuasiconformalDiffeoOn_of_harmonic`), and the inverse of a $C^1$ $K$-quasiconformal
   diffeomorphism is again a $C^1$ $K$-quasiconformal diffeomorphism
   (`PaperLib.IsQuasiconformalDiffeoOn.symm`).
2. **Finite Dirichlet energy**: by the Jacobian change-of-variables formula, every $C^1$
   $K$-quasiconformal diffeomorphism `f : U → V` satisfies
   `∫⁻ z in U, ‖fderiv ℝ f z‖ₑ ^ 2 ≤ ENNReal.ofReal K * volume V`.
3. **Wolff–Carathéodory boundary extension**: combining Wolff's length–area lemma
   (`TauCeti.exists_circleLIntegral_lt_of_lintegral_sq_ne_top`) with the connectedness of
   `ball (0 : ℂ) 1 \ closedBall w₀ δ` for `δ < 1 / 2`, every $C^1$ $K$-quasiconformal
   diffeomorphism `ball 0 1 → ball 0 1` has vanishing oscillation at every boundary point and
   therefore extends continuously to `closedBall 0 1`. Applying the same argument to `f⁻¹` yields
   mutually inverse continuous extensions `F, G` on `closedBall 0 1` and a boundary homeomorphism
   `sphere 0 1 ≃ₜ sphere 0 1`.

## Main declarations

* `PaperLib.IsQuasiconformalDiffeoOn`: $C^1$ $K$-quasiconformal diffeomorphisms between open planar
  domains.
* `PaperLib.isQuasiconformalDiffeoOn_of_harmonic`: upgrade of `Complex.IsQuasiconformalHarmonicOn`
  to `PaperLib.IsQuasiconformalDiffeoOn`.
* `PaperLib.IsQuasiconformalDiffeoOn.symm`: inverse invariance of $C^1$ $K$-quasiconformal
  diffeomorphisms.
* `PaperLib.IsQuasiconformalDiffeoOn.lintegral_enorm_fderiv_sq_le`: Dirichlet-energy bound
  `∫⁻ z in U, ‖fderiv ℝ f z‖ₑ ^ 2 ≤ ENNReal.ofReal K * volume V`.
* `PaperLib.exists_boundaryHomeomorph_of_isQuasiconformalDiffeoOn_unitBall`: continuous extension
  of any $C^1$ $K$-quasiconformal diffeomorphism of the unit disk to a homeomorphism of the closed
  disk and unit circle.
* `PaperLib.exists_boundaryHomeomorph_of_isQuasiconformalHarmonicOn_unitBall`: boundary
  homeomorphism extension and Poisson representation for $K$-quasiconformal harmonic self-maps of
  the unit disk.

## References

* L. V. Ahlfors, *Lectures on Quasiconformal Mappings*, 2nd ed., University Lecture Series,
  Vol. 38, American Mathematical Society, Providence, RI, 2006, Ch. I–III.
* Ch. Pommerenke, *Boundary Behaviour of Conformal Maps*, Grundlehren der mathematischen
  Wissenschaften, Vol. 299, Springer, Berlin, 1992, Ch. 2.
* D. Partyka and K. Sakan, *On bi-Lipschitz type inequalities for quasiconformal harmonic
  mappings*, Ann. Acad. Sci. Fenn. Math. **32** (2007), 579–594.
-/

public section

namespace PaperLib

open Complex Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate ContDiff ENNReal Real

/-! ### $C^1$ $K$-quasiconformal planar diffeomorphisms -/

/-- A planar mapping `f : ℂ → ℂ` is a *$C^1$ $K$-quasiconformal diffeomorphism* from `U` onto `V`
if `1 ≤ K`, `U` and `V` are open, `f` maps `U` bijectively onto `V`, both `f` on `U` and
`Function.invFunOn f U` on `V` are $C^1$ over `ℝ`, and at every `z ∈ U` the real derivative
`fderiv ℝ f z` has positive determinant and satisfies `‖fderiv ℝ f z‖^2 ≤ K * (fderiv ℝ f z).det`.
-/
@[expose] def IsQuasiconformalDiffeoOn (K : ℝ) (f : ℂ → ℂ) (U V : Set ℂ) : Prop :=
  1 ≤ K ∧ IsOpen U ∧ IsOpen V ∧ Set.BijOn f U V ∧
    ContDiffOn ℝ 1 f U ∧ ContDiffOn ℝ 1 (Function.invFunOn f U) V ∧
    ∀ z ∈ U, 0 < (fderiv ℝ f z).det ∧ ‖fderiv ℝ f z‖ ^ 2 ≤ K * (fderiv ℝ f z).det

private lemma fderiv_eq_planarRealLinear (f : ℂ → ℂ) (z : ℂ) :
    fderiv ℝ f z =
      Complex.planarRealLinear (Complex.planarWirtingerDeriv f z)
        (Complex.planarWirtingerDerivBar f z) := by
  ext v
  exact Complex.fderiv_apply_eq_planarWirtingerDeriv_add_planarWirtingerDerivBar f z v

private lemma det_fderiv_eq_complexJacobian (f : ℂ → ℂ) (z : ℂ) :
    (fderiv ℝ f z).det = Complex.complexJacobian f z := by
  change LinearMap.det (fderiv ℝ f z).toLinearMap = Complex.complexJacobian f z
  rw [fderiv_eq_planarRealLinear f z, Complex.det_planarRealLinear, Complex.complexJacobian_apply]

/-- Every $K$-quasiconformal harmonic mapping between open planar domains is a $C^1$
$K$-quasiconformal diffeomorphism. -/
theorem isQuasiconformalDiffeoOn_of_harmonic {K : ℝ} {f : ℂ → ℂ} {U V : Set ℂ}
    (hU : IsOpen U) (hV : IsOpen V) (hf : Complex.IsQuasiconformalHarmonicOn K f U V) :
    IsQuasiconformalDiffeoOn K f U V := by
  obtain ⟨hqr, e, he⟩ := hf
  have hbij : Set.BijOn f U V := by
    refine ⟨fun z hz ↦ ?_, fun z₁ hz₁ z₂ hz₂ hEq ↦ ?_, fun w hw ↦ ?_⟩
    · simpa [he ⟨z, hz⟩] using (e ⟨z, hz⟩).property
    · have hsub : e ⟨z₁, hz₁⟩ = e ⟨z₂, hz₂⟩ := Subtype.ext (by rw [he, he]; exact hEq)
      exact congrArg Subtype.val (e.injective hsub)
    · refine ⟨(e.symm ⟨w, hw⟩).val, (e.symm ⟨w, hw⟩).property, ?_⟩
      rw [← he (e.symm ⟨w, hw⟩)]
      exact congrArg Subtype.val (e.apply_symm_apply ⟨w, hw⟩)
  have hdiffeo := Complex.isHarmonicDiffeomorphOn_of_bijOn hU hV hqr.2.2.1 hbij
  have hsq := (Complex.isQuasiregularHarmonicOn_iff_maxDirectionalStretch_sq_le.mp hqr).2.2.2
  have h1le : (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) := by simp
  refine ⟨hqr.1, hU, hV, hbij, hdiffeo.contDiffOn.of_le h1le,
    hdiffeo.contDiffOn_invFunOn.of_le h1le, fun z hz ↦ ?_⟩
  rw [det_fderiv_eq_complexJacobian, Complex.norm_fderiv_eq_maxDirectionalStretch]
  exact ⟨Complex.isSensePreservingOn_iff_complexJacobian_pos.mp hqr.2.1 z hz, hsq z hz⟩

private lemma bijOn_invFunOn_of_bijOn {f : ℂ → ℂ} {U V : Set ℂ} (hbij : Set.BijOn f U V) :
    Set.BijOn (Function.invFunOn f U) V U :=
  ⟨fun _ hw ↦ Function.invFunOn_mem (hbij.surjOn hw), hbij.invOn_invFunOn.2.injOn,
    hbij.invOn_invFunOn.1.surjOn hbij.mapsTo⟩

private lemma opNorm_planarRealLinear (α β : ℂ) :
    ‖Complex.planarRealLinear α β‖ = ‖α‖ + ‖β‖ := by
  have hfderiv : fderiv ℝ (Complex.planarRealLinear α β) 0 = Complex.planarRealLinear α β :=
    (Complex.planarRealLinear α β).fderiv
  rw [← hfderiv, Complex.norm_fderiv_eq_maxDirectionalStretch,
    Complex.maxDirectionalStretch_apply, Complex.planarWirtingerDeriv_planarRealLinear,
    Complex.planarWirtingerDerivBar_planarRealLinear]

/-- The inverse of a $C^1$ $K$-quasiconformal diffeomorphism is again a $C^1$ $K$-quasiconformal
diffeomorphism. -/
theorem IsQuasiconformalDiffeoOn.symm {K : ℝ} {f : ℂ → ℂ} {U V : Set ℂ}
    (hf : IsQuasiconformalDiffeoOn K f U V) :
    IsQuasiconformalDiffeoOn K (Function.invFunOn f U) V U := by
  obtain ⟨hK, hU, hV, hbij, hcf, hcg, hqc⟩ := hf
  set g := Function.invFunOn f U
  have hinv := hbij.invOn_invFunOn
  have hbij_g : Set.BijOn g V U := bijOn_invFunOn_of_bijOn hbij
  have hcf_inv : ContDiffOn ℝ 1 (Function.invFunOn g V) U := by
    refine hcf.congr fun z hz ↦ ?_
    have hinv_g := hbij_g.invOn_invFunOn
    have hgz : g (f z) = z := hinv.1 hz
    calc Function.invFunOn g V z = Function.invFunOn g V (g (f z)) := by rw [hgz]
      _ = f z := hinv_g.1 (hbij.mapsTo hz)
  refine ⟨hK, hV, hU, hbij_g, hcg, hcf_inv, fun w hw ↦ ?_⟩
  set z := g w
  have hz : z ∈ U := hbij_g.mapsTo hw
  have hfz : f z = w := hinv.2 hw
  have hdiff_f : DifferentiableAt ℝ f z :=
    (hcf.contDiffAt (hU.mem_nhds hz)).differentiableAt one_ne_zero
  have hdiff_g : DifferentiableAt ℝ g w :=
    (hcg.contDiffAt (hV.mem_nhds hw)).differentiableAt one_ne_zero
  have hcomp_id : (g ∘ f) =ᶠ[𝓝 z] id := by
    filter_upwards [hU.mem_nhds hz] with x hx
    exact hinv.1 hx
  have hfg_comp : (fderiv ℝ g w).comp (fderiv ℝ f z) = ContinuousLinearMap.id ℝ ℂ := by
    have hdg : HasFDerivAt g (fderiv ℝ g w) (f z) := hfz.symm ▸ hdiff_g.hasFDerivAt
    have h1 := (hdg.comp z hdiff_f.hasFDerivAt).fderiv
    have h2 : fderiv ℝ (g ∘ f) z = ContinuousLinearMap.id ℝ ℂ := by
      rw [hcomp_id.fderiv_eq, fderiv_id]
    rw [← h1, h2]
  set α := Complex.planarWirtingerDeriv f z
  set β := Complex.planarWirtingerDerivBar f z
  have hdet_pos : 0 < ‖α‖ ^ 2 - ‖β‖ ^ 2 := by
    have h := (hqc z hz).1
    rwa [det_fderiv_eq_complexJacobian, Complex.complexJacobian_apply] at h
  set L := Complex.planarRealLinearEquiv α β hdet_pos.ne'
  have hLf : fderiv ℝ f z = (L : ℂ →L[ℝ] ℂ) := fderiv_eq_planarRealLinear f z
  have hLg : fderiv ℝ g w = (L.symm : ℂ →L[ℝ] ℂ) := by
    ext v
    have hv := congrArg (fun T : ℂ →L[ℝ] ℂ ↦ T (L.symm v)) hfg_comp
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hv
    rw [hLf] at hv
    simpa only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply] using hv
  set J : ℝ := ‖α‖ ^ 2 - ‖β‖ ^ 2
  have hLg_eq : fderiv ℝ g w =
      Complex.planarRealLinear (conj α / (J : ℂ)) (-β / (J : ℂ)) := by
    rw [hLg]
    ext v
    simp only [ContinuousLinearEquiv.coe_coe, L, Complex.planarRealLinearEquiv_symm_apply,
      Complex.planarRealLinear_apply, sub_div, neg_div, mul_div_assoc, neg_mul]
    ring
  have hdet_g : (fderiv ℝ g w).det = J⁻¹ := by
    change LinearMap.det (fderiv ℝ g w).toLinearMap = J⁻¹
    rw [hLg_eq, Complex.det_planarRealLinear]
    simp only [norm_div, norm_conj, norm_neg, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hdet_pos]
    have hJne : J ≠ 0 := hdet_pos.ne'
    field_simp
    simp only [J]
  have hnorm_g : ‖fderiv ℝ g w‖ = (‖α‖ + ‖β‖) / J := by
    rw [hLg_eq, opNorm_planarRealLinear]
    simp only [norm_div, norm_conj, norm_neg, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hdet_pos]
    ring
  have hqc_z : (‖α‖ + ‖β‖) ^ 2 ≤ K * J := by
    have h := (hqc z hz).2
    rwa [det_fderiv_eq_complexJacobian, Complex.complexJacobian_apply,
      Complex.norm_fderiv_eq_maxDirectionalStretch, Complex.maxDirectionalStretch_apply] at h
  refine ⟨by rw [hdet_g]; exact inv_pos.mpr hdet_pos, ?_⟩
  rw [hnorm_g, hdet_g, div_pow, div_le_iff₀ (sq_pos_of_pos hdet_pos)]
  calc (‖α‖ + ‖β‖) ^ 2 ≤ K * J := hqc_z
    _ = K * J⁻¹ * J ^ 2 := by field_simp [hdet_pos.ne']

/-- **Dirichlet energy bound** for a $C^1$ $K$-quasiconformal diffeomorphism:
`∫⁻ z in U, ‖fderiv ℝ f z‖ₑ ^ 2 ≤ ENNReal.ofReal K * volume V`. -/
theorem IsQuasiconformalDiffeoOn.lintegral_enorm_fderiv_sq_le {K : ℝ} {f : ℂ → ℂ} {U V : Set ℂ}
    (hf : IsQuasiconformalDiffeoOn K f U V) :
    ∫⁻ z in U, ‖fderiv ℝ f z‖ₑ ^ 2 ≤ ENNReal.ofReal K * volume V := by
  obtain ⟨hK, hU, _, hbij, hcf, _, hqc⟩ := hf
  have hK0 : 0 ≤ K := by linarith
  have hcov := MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul
    (μ := volume) hU.measurableSet
    (fun z hz ↦ ((hcf.contDiffAt (hU.mem_nhds hz)).differentiableAt one_ne_zero).hasFDerivAt
      |>.hasFDerivWithinAt)
    hbij.injOn (fun _ ↦ (1 : ℝ≥0∞))
  rw [hbij.image_eq] at hcov
  have hvolV : volume V = ∫⁻ z in U, ENNReal.ofReal |(fderiv ℝ f z).det| := by
    simpa using hcov
  rw [hvolV, ← lintegral_const_mul' (ENNReal.ofReal K) _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' hU.measurableSet fun z hz ↦ ?_
  have hpos := (hqc z hz).1
  have hle := (hqc z hz).2
  rw [abs_of_pos hpos, ← ENNReal.ofReal_mul hK0, ← ofReal_norm,
    ← ENNReal.ofReal_pow (norm_nonneg _)]
  exact ENNReal.ofReal_le_ofReal hle

/-! ### Chord length bound on circular arcs for $C^1$ maps -/

/-- Chord length bound along a circular arc for any map that is $C^1$ on an open set `U`:
if `0 < ρ`, `a ≤ b ≤ a + 2 * π`, and `circleMap ζ ρ θ ∈ U` for all `θ ∈ Icc a b`, then
`ENNReal.ofReal (dist (f (circleMap ζ ρ a)) (f (circleMap ζ ρ b))) ≤
circleLIntegral (U.indicator fun z ↦ ‖fderiv ℝ f z‖ₑ) ζ ρ`. -/
private lemma ofReal_dist_le_circleLIntegral_fderiv {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hcf : ContDiffOn ℝ 1 f U) {ζ : ℂ} {ρ a b : ℝ} (hρ : 0 < ρ) (hab : a ≤ b)
    (hba : b ≤ a + 2 * π) (hmem : ∀ θ ∈ Icc a b, circleMap ζ ρ θ ∈ U) :
    ENNReal.ofReal (dist (f (circleMap ζ ρ a)) (f (circleMap ζ ρ b))) ≤
      TauCeti.circleLIntegral (U.indicator fun z ↦ ‖fderiv ℝ f z‖ₑ) ζ ρ := by
  have hcd : ContDiffOn ℝ 1 (fun θ : ℝ ↦ f (circleMap ζ ρ θ)) (Icc a b) := fun θ hθ ↦
    (hcf.contDiffAt (hU.mem_nhds (hmem θ hθ))).comp_contDiffWithinAt θ
      ((contDiff_circleMap ζ ρ).contDiffAt.contDiffWithinAt)
  have hderiv : ∀ θ ∈ Ioo a b,
      ‖deriv (fun t : ℝ ↦ f (circleMap ζ ρ t)) θ‖ₑ ≤
        ENNReal.ofReal ρ * U.indicator (fun z ↦ ‖fderiv ℝ f z‖ₑ) (circleMap ζ ρ θ) := by
    intro θ hθ
    have hz : circleMap ζ ρ θ ∈ U := hmem θ (Ioo_subset_Icc_self hθ)
    have hdiff_f : DifferentiableAt ℝ f (circleMap ζ ρ θ) :=
      (hcf.contDiffAt (hU.mem_nhds hz)).differentiableAt one_ne_zero
    have hd := (hdiff_f.hasFDerivAt.comp_hasDerivAt θ (hasDerivAt_circleMap ζ ρ θ)).deriv
    have hnorm : ‖deriv (fun t : ℝ ↦ f (circleMap ζ ρ t)) θ‖ ≤
        ρ * ‖fderiv ℝ f (circleMap ζ ρ θ)‖ := by
      have h1 : deriv (fun t : ℝ ↦ f (circleMap ζ ρ t)) θ =
          fderiv ℝ f (circleMap ζ ρ θ) (circleMap 0 ρ θ * I) := hd
      rw [h1]
      calc ‖fderiv ℝ f (circleMap ζ ρ θ) (circleMap 0 ρ θ * I)‖
          ≤ ‖fderiv ℝ f (circleMap ζ ρ θ)‖ * ‖circleMap 0 ρ θ * I‖ :=
            (fderiv ℝ f (circleMap ζ ρ θ)).le_opNorm _
        _ = ρ * ‖fderiv ℝ f (circleMap ζ ρ θ)‖ := by
            rw [norm_mul, norm_I, mul_one, norm_circleMap_zero, abs_of_pos hρ, mul_comm]
    rw [Set.indicator_of_mem hz, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul hρ.le]
    exact ENNReal.ofReal_le_ofReal hnorm
  rw [TauCeti.circleLIntegral_eq_lintegral_Ioc _ ζ ρ a,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  calc ENNReal.ofReal (dist (f (circleMap ζ ρ a)) (f (circleMap ζ ρ b)))
      = ‖f (circleMap ζ ρ b) - f (circleMap ζ ρ a)‖ₑ := by
        rw [← edist_dist, edist_comm, eDist_eq_eNorm_sub]
    _ ≤ ∫⁻ θ in Icc a b, ‖deriv (fun t : ℝ ↦ f (circleMap ζ ρ t)) θ‖ₑ :=
        eNorm_sub_le_lintegral_deriv_of_contDiffOn_Icc hcd hab
    _ = ∫⁻ θ in Ioo a b, ‖deriv (fun t : ℝ ↦ f (circleMap ζ ρ t)) θ‖ₑ := by
        rw [restrict_Ioo_eq_restrict_Icc]
    _ ≤ ∫⁻ θ in Ioo a b,
          ENNReal.ofReal ρ * U.indicator (fun z ↦ ‖fderiv ℝ f z‖ₑ) (circleMap ζ ρ θ) :=
        setLIntegral_mono' measurableSet_Ioo hderiv
    _ ≤ ∫⁻ θ in Ioc a (a + 2 * π),
          ENNReal.ofReal ρ * U.indicator (fun z ↦ ‖fderiv ℝ f z‖ₑ) (circleMap ζ ρ θ) :=
        lintegral_mono_set (fun θ hθ ↦ ⟨hθ.1, hθ.2.le.trans hba⟩)

/-- Every point on `sphere ζ ρ` (`ρ > 0`) is `circleMap ζ ρ θ` for some
`θ ∈ Ioc (θ₀ - π) (θ₀ + π)`. -/
private lemma exists_mem_Ioc_circleMap_eq {ζ z : ℂ} {ρ : ℝ}
    (hz : z ∈ sphere ζ ρ) (θ₀ : ℝ) :
    ∃ θ ∈ Ioc (θ₀ - π) (θ₀ + π), circleMap ζ ρ θ = z := by
  have hdist : ‖z - ζ‖ = ρ := by simpa [mem_sphere, dist_eq_norm] using hz
  set α : ℝ := ((z - ζ) * Complex.exp (-(θ₀ : ℂ) * I)).arg
  have hα : α ∈ Ioc (-π) π := ⟨Complex.neg_pi_lt_arg _, Complex.arg_le_pi _⟩
  refine ⟨θ₀ + α, ⟨by linarith [hα.1], by linarith [hα.2]⟩, ?_⟩
  have hnorm : ‖(z - ζ) * Complex.exp (-(θ₀ : ℂ) * I)‖ = ρ := by
    rw [norm_mul, hdist, show -(θ₀ : ℂ) * I = ((-θ₀ : ℝ) : ℂ) * I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hpolar : ((ρ : ℂ)) * Complex.exp ((α : ℂ) * I) =
      (z - ζ) * Complex.exp (-(θ₀ : ℂ) * I) := by
    rw [← hnorm]
    exact Complex.norm_mul_exp_arg_mul_I _
  simp only [circleMap, ofReal_add, add_mul, Complex.exp_add]
  calc ζ + (ρ : ℂ) * (Complex.exp ((θ₀ : ℂ) * I) * Complex.exp ((α : ℂ) * I))
      = Complex.exp ((θ₀ : ℂ) * I) * ((ρ : ℂ) * Complex.exp ((α : ℂ) * I)) + ζ := by ring
    _ = Complex.exp ((θ₀ : ℂ) * I) * ((z - ζ) * Complex.exp (-(θ₀ : ℂ) * I)) + ζ := by
        rw [hpolar]
    _ = (z - ζ) * (Complex.exp ((θ₀ : ℂ) * I) * Complex.exp (-(θ₀ : ℂ) * I)) + ζ := by ring
    _ = (z - ζ) * 1 + ζ := by
        rw [← Complex.exp_add, show (θ₀ : ℂ) * I + -(θ₀ : ℂ) * I = 0 by ring, Complex.exp_zero]
    _ = z := by ring

/-- Diameter bound on the image of `ball 0 1 ∩ sphere ζ ρ` for any $C^1$ map on `ball 0 1`. -/
private lemma dist_le_of_mem_ball_inter_sphere {f : ℂ → ℂ}
    (hcf : ContDiffOn ℝ 1 f (ball (0 : ℂ) 1)) {ζ : ℂ} {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ)
    (hlen : TauCeti.circleLIntegral
      ((ball (0 : ℂ) 1).indicator fun z ↦ ‖fderiv ℝ f z‖ₑ) ζ ρ < ENNReal.ofReal δ)
    {z₁ z₂ : ℂ} (hz₁ : z₁ ∈ ball (0 : ℂ) 1 ∩ sphere ζ ρ)
    (hz₂ : z₂ ∈ ball (0 : ℂ) 1 ∩ sphere ζ ρ) :
    dist (f z₁) (f z₂) ≤ δ := by
  set θ₀ : ℝ := (0 - ζ).arg
  obtain ⟨θ₁, hθ₁, rfl⟩ := exists_mem_Ioc_circleMap_eq hz₁.2 θ₀
  obtain ⟨θ₂, hθ₂, rfl⟩ := exists_mem_Ioc_circleMap_eq hz₂.2 θ₀
  have hle_case : ∀ a b : ℝ, a ∈ Ioc (θ₀ - π) (θ₀ + π) → b ∈ Ioc (θ₀ - π) (θ₀ + π) → a ≤ b →
      circleMap ζ ρ a ∈ ball (0 : ℂ) 1 → circleMap ζ ρ b ∈ ball (0 : ℂ) 1 →
      dist (f (circleMap ζ ρ a)) (f (circleMap ζ ρ b)) ≤ δ := by
    intro a b ha hb hab hain hbin
    have hmem : ∀ θ ∈ Icc a b, circleMap ζ ρ θ ∈ ball (0 : ℂ) 1 := fun θ hθ ↦
      TauCeti.circleMap_mem_ball_of_mem_Icc hρ.le (by linarith [ha.1]) (by linarith [hb.2])
        hθ hain hbin
    have hof := (ofReal_dist_le_circleLIntegral_fderiv isOpen_ball hcf hρ hab
      (by linarith [ha.1, hb.2]) hmem).trans hlen.le
    exact (ENNReal.ofReal_le_ofReal_iff hδ.le).mp hof
  rcases le_total θ₁ θ₂ with h | h
  · exact hle_case θ₁ θ₂ hθ₁ hθ₂ h hz₁.1 hz₂.1
  · rw [dist_comm]
    exact hle_case θ₂ θ₁ hθ₂ hθ₁ h hz₂.1 hz₁.1

/-! ### Connectedness of the punctured unit disk `ball 0 1 \ closedBall w₀ δ` -/

/-- Removing any closed disk of radius `δ < 1 / 2` from the open unit disk leaves a connected
(in fact path-connected) open set. -/
theorem isPreconnected_ball_diff_closedBall (w₀ : ℂ) {δ : ℝ} (hδ : δ < 1 / 2) :
    IsPreconnected (ball (0 : ℂ) 1 \ closedBall w₀ δ) := by
  set U : Set ℂ := ball (0 : ℂ) 1 \ closedBall w₀ δ
  set u : ℂ := if w₀ = 0 then 1 else w₀ / (‖w₀‖ : ℂ)
  have hu_norm : ‖u‖ = 1 := by
    by_cases hw : w₀ = 0
    · simp [u, hw]
    · simp only [u, hw, ↓reduceIte, norm_div, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (norm_nonneg w₀)]
      exact div_self (norm_ne_zero_iff.mpr hw)
  have hw₀_eq : w₀ = (‖w₀‖ : ℂ) * u := by
    by_cases hw : w₀ = 0
    · simp [u, hw]
    · simp only [u, hw, ↓reduceIte]
      have hne : (‖w₀‖ : ℂ) ≠ 0 := ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hw)
      field_simp
  have hdist_neg_mul : ∀ t : ℝ, 0 ≤ t → dist (-((t : ℂ) * u)) w₀ = t + ‖w₀‖ := by
    intro t ht
    conv_lhs => rw [dist_eq_norm, hw₀_eq]
    have hsub : -((t : ℂ) * u) - (‖w₀‖ : ℂ) * u = -(((t + ‖w₀‖ : ℝ) : ℂ) * u) := by
      push_cast; ring
    rw [hsub, norm_neg, norm_mul, hu_norm, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by linarith [norm_nonneg w₀])]
  set p : ℂ := -(((1 / 2 : ℝ) : ℂ) * u)
  have hpU : p ∈ U := by
    refine ⟨?_, ?_⟩
    · simp only [mem_ball, dist_zero_right, p, norm_neg, norm_mul, hu_norm, mul_one,
        Complex.norm_real, Real.norm_eq_abs]
      norm_num
    · rw [mem_closedBall, not_le, hdist_neg_mul (1 / 2) (by norm_num)]
      linarith [norm_nonneg w₀]
  have hpath : IsPathConnected U := by
    refine ⟨p, hpU, fun z hz ↦ ?_⟩
    have hz1 : ‖z‖ < 1 := by simpa [mem_ball] using hz.1
    have hzd : δ < dist z w₀ := by simpa [mem_closedBall, not_le] using hz.2
    have hjoin_neg : ∀ r : ℝ, 0 ≤ r → r < 1 → δ < r + ‖w₀‖ →
        JoinedIn U (-((r : ℂ) * u)) p := by
      intro r hr0 hr1 hrd
      let γ : Path (-((r : ℂ) * u)) p :=
        { toFun := fun t ↦ -((((1 - (t : ℝ)) * r + (t : ℝ) * (1 / 2) : ℝ) : ℂ) * u)
          continuous_toFun := by fun_prop
          source' := by simp
          target' := by simp [p] }
      refine ⟨γ, fun t ↦ ?_⟩
      have ht0 : 0 ≤ (t : ℝ) := t.property.1
      have ht1 : (t : ℝ) ≤ 1 := t.property.2
      set s : ℝ := (1 - (t : ℝ)) * r + (t : ℝ) * (1 / 2)
      have hs0 : 0 ≤ s := by positivity
      have hs1 : s < 1 := by
        simp only [s]
        by_cases ht : (t : ℝ) = 0
        · simp [ht, hr1]
        · have ht_pos : 0 < (t : ℝ) := lt_of_le_of_ne ht0 (Ne.symm ht)
          nlinarith [mul_nonneg (sub_nonneg.mpr ht1) (sub_nonneg.mpr hr1.le)]
      refine ⟨?_, ?_⟩
      · simp only [γ, Path.coe_mk_mk, mem_ball, dist_zero_right, norm_neg, norm_mul, hu_norm,
          mul_one, Complex.norm_real, Real.norm_eq_abs]
        change |s| < 1
        rwa [abs_of_nonneg hs0]
      · rw [mem_closedBall, not_le]
        change δ < dist (-((s : ℂ) * u)) w₀
        rw [hdist_neg_mul s hs0]
        have hcomb : s + ‖w₀‖ = (1 - (t : ℝ)) * (r + ‖w₀‖) + (t : ℝ) * (1 / 2 + ‖w₀‖) := by
          simp only [s]; ring
        rw [hcomb]
        have h12 : δ < 1 / 2 + ‖w₀‖ := by linarith [norm_nonneg w₀]
        by_cases ht : (t : ℝ) = 0
        · simp [ht, hrd]
        · have ht_pos : 0 < (t : ℝ) := lt_of_le_of_ne ht0 (Ne.symm ht)
          nlinarith [mul_nonneg (sub_nonneg.mpr ht1) (sub_nonneg.mpr hrd.le)]
    by_cases hz0 : z = 0
    · subst hz0
      have h0d : δ < 0 + ‖w₀‖ := by simpa [dist_zero_left] using hzd
      simpa using (hjoin_neg 0 le_rfl zero_lt_one h0d).symm
    · set r : ℝ := ‖z‖
      have hr0 : 0 < r := norm_pos_iff.mpr hz0
      set w : ℂ := z / ((r : ℂ) * u)
      have hw_norm : ‖w‖ = 1 := by
        simp only [w, norm_div, norm_mul, hu_norm, mul_one, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hr0]
        exact div_self hr0.ne'
      set α : ℝ := w.arg
      have hz_polar : z = (r : ℂ) * u * Complex.exp ((α : ℂ) * I) := by
        have hru : (r : ℂ) * u ≠ 0 := by
          refine mul_ne_zero (ofReal_ne_zero.mpr hr0.ne') ?_
          intro hu0; rw [hu0, norm_zero] at hu_norm; norm_num at hu_norm
        have h1 : Complex.exp ((α : ℂ) * I) = w := by
          have := Complex.norm_mul_exp_arg_mul_I w
          rwa [hw_norm, ofReal_one, one_mul] at this
        rw [h1]
        simp only [w]
        exact (mul_div_cancel₀ z hru).symm
      set β : ℝ := if 0 ≤ α then π else -π
      have hexpβ : Complex.exp ((β : ℂ) * I) = -1 := by
        by_cases hα : 0 ≤ α
        · simp [β, hα, Complex.exp_pi_mul_I]
        · simp [β, hα, Complex.exp_neg_pi_mul_I]
      have hdist_sq : ∀ θ : ℝ,
          dist ((r : ℂ) * u * Complex.exp ((θ : ℂ) * I)) w₀ ^ 2 =
            r ^ 2 + ‖w₀‖ ^ 2 - 2 * r * ‖w₀‖ * Real.cos θ := by
        intro θ
        conv_lhs => rw [dist_eq_norm, hw₀_eq]
        have hfac : (r : ℂ) * u * Complex.exp ((θ : ℂ) * I) - (‖w₀‖ : ℂ) * u =
            u * ((r : ℂ) * Complex.exp ((θ : ℂ) * I) - (‖w₀‖ : ℂ)) := by ring
        rw [hfac, norm_mul, hu_norm, one_mul, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        simp only [sub_re, sub_im, mul_re, mul_im, ofReal_re, ofReal_im,
          Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, sub_zero,
          zero_mul, add_zero]
        have hcs := Real.sin_sq_add_cos_sq θ
        nlinarith
      let γ₁ : Path z (-((r : ℂ) * u)) :=
        { toFun := fun t ↦
            (r : ℂ) * u * Complex.exp ((((1 - (t : ℝ)) * α + (t : ℝ) * β : ℝ) : ℂ) * I)
          continuous_toFun := by fun_prop
          source' := by simpa using hz_polar.symm
          target' := by simp [hexpβ] }
      have hjoin₁ : JoinedIn U z (-((r : ℂ) * u)) := by
        refine ⟨γ₁, fun t ↦ ?_⟩
        set θ : ℝ := (1 - (t : ℝ)) * α + (t : ℝ) * β
        have hcos : Real.cos θ ≤ Real.cos α := by
          have ht0 : 0 ≤ (t : ℝ) := t.property.1
          have ht1 : (t : ℝ) ≤ 1 := t.property.2
          by_cases hα : 0 ≤ α
          · have hθ_eq : θ = (1 - (t : ℝ)) * α + (t : ℝ) * π := by simp [θ, β, hα]
            have hαπ : α ≤ π := Complex.arg_le_pi w
            have hθle : θ ≤ π := by
              rw [hθ_eq]
              nlinarith [mul_nonneg (sub_nonneg.mpr ht1) (sub_nonneg.mpr hαπ)]
            have hαle : α ≤ θ := by
              rw [hθ_eq]
              nlinarith [mul_nonneg ht0 (sub_nonneg.mpr hαπ)]
            exact Real.cos_le_cos_of_nonneg_of_le_pi hα hθle hαle
          · push Not at hα
            have hθ_eq : θ = (1 - (t : ℝ)) * α + (t : ℝ) * (-π) := by
              simp [θ, β, not_le.mpr hα]
            have hαπ : -π < α := Complex.neg_pi_lt_arg w
            have hθle : -θ ≤ π := by
              rw [hθ_eq]
              nlinarith [mul_nonneg (sub_nonneg.mpr ht1) (sub_nonneg.mpr hαπ.le)]
            have hαle : -α ≤ -θ := by
              rw [hθ_eq]
              nlinarith [mul_nonneg ht0 (sub_nonneg.mpr hαπ.le)]
            rw [← Real.cos_neg θ, ← Real.cos_neg α]
            exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) hθle hαle
        refine ⟨?_, ?_⟩
        · simp only [γ₁, Path.coe_mk_mk, mem_ball, dist_zero_right, norm_mul, hu_norm, mul_one,
            Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0, Complex.norm_exp_ofReal_mul_I]
          exact hz1
        · rw [mem_closedBall, not_le]
          change δ < dist ((r : ℂ) * u * Complex.exp ((θ : ℂ) * I)) w₀
          have hge : dist z w₀ ^ 2 ≤ dist ((r : ℂ) * u * Complex.exp ((θ : ℂ) * I)) w₀ ^ 2 := by
            rw [hdist_sq θ]
            conv_lhs => rw [hz_polar, hdist_sq α]
            have hnn : 0 ≤ 2 * r * ‖w₀‖ := by positivity
            nlinarith
          have hle : dist z w₀ ≤ dist ((r : ℂ) * u * Complex.exp ((θ : ℂ) * I)) w₀ := by
            nlinarith [dist_nonneg (x := z) (y := w₀),
              dist_nonneg (x := (r : ℂ) * u * Complex.exp ((θ : ℂ) * I)) (y := w₀)]
          exact lt_of_lt_of_le hzd hle
      have hrd : δ < r + ‖w₀‖ := by
        calc δ < dist z w₀ := hzd
          _ = ‖z - w₀‖ := dist_eq_norm z w₀
          _ ≤ ‖z‖ + ‖w₀‖ := norm_sub_le z w₀
      exact ((hjoin₁.trans (hjoin_neg r hr0.le hz1 hrd))).symm
  exact hpath.isConnected.isPreconnected

/-! ### Continuous boundary extension and boundary homeomorphism -/

/-- Every $C^1$ $K$-quasiconformal diffeomorphism `f : ball 0 1 → ball 0 1` extends continuously to
`closedBall 0 1`. -/
private lemma exists_continuousOn_closedBall_of_isQuasiconformalDiffeoOn {K : ℝ} {f : ℂ → ℂ}
    (hf : IsQuasiconformalDiffeoOn K f (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)) :
    ∃ F : ℂ → ℂ, ContinuousOn F (closedBall (0 : ℂ) 1) ∧ Set.EqOn F f (ball (0 : ℂ) 1) := by
  have hlen_bound := hf.lintegral_enorm_fderiv_sq_le
  have hfg := hf.symm
  obtain ⟨hK, _, _, hbij, hcf, hcg, _⟩ := hf
  set g := Function.invFunOn f (ball (0 : ℂ) 1)
  have hinv := hbij.invOn_invFunOn
  have hcont_f : ContinuousOn f (ball (0 : ℂ) 1) := hcf.continuousOn
  have hcont_g : ContinuousOn g (ball (0 : ℂ) 1) := hcg.continuousOn
  have hfin : (∫⁻ z, ((ball (0 : ℂ) 1).indicator fun z ↦ ‖fderiv ℝ f z‖ₑ) z ^ 2) ≠ ⊤ := by
    have hpow : (fun z : ℂ ↦ ((ball (0 : ℂ) 1).indicator fun z ↦ ‖fderiv ℝ f z‖ₑ) z ^ 2) =
        (ball (0 : ℂ) 1).indicator (fun z ↦ ‖fderiv ℝ f z‖ₑ ^ 2) := by
      ext z
      by_cases hz : z ∈ ball (0 : ℂ) 1 <;> simp [hz]
    rw [hpow, lintegral_indicator measurableSet_ball]
    refine ne_of_lt (lt_of_le_of_lt hlen_bound ?_)
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_ball_lt_top
  have hmeas : Measurable ((ball (0 : ℂ) 1).indicator fun z ↦ ‖fderiv ℝ f z‖ₑ) :=
    ((measurable_fderiv ℝ f).eNorm).indicator measurableSet_ball
  -- For every boundary point `ζ ∈ sphere 0 1`, the oscillation of `f` on `ball 0 1 ∩ ball ζ ρ`
  -- can be made arbitrarily small.
  have hsub : ∀ ζ ∈ frontier (ball (0 : ℂ) 1),
      (TauCeti.clusterSetOn f (ball (0 : ℂ) 1) ζ).Subsingleton := by
    intro ζ hζ
    rw [frontier_ball (0 : ℂ) one_ne_zero] at hζ
    have hζ_norm : ‖ζ‖ = 1 := by simpa [mem_sphere] using hζ
    refine TauCeti.subsingleton_clusterSetOn_of_forall_exists fun ε hε ↦ ?_
    set δ : ℝ := min (ε / 2) (1 / 4)
    have hδ0 : 0 < δ := lt_min (by linarith) (by norm_num)
    have hδ14 : δ ≤ 1 / 4 := min_le_right _ _
    have hδ2 : 2 * δ ≤ ε := by linarith [min_le_left (ε / 2) (1 / 4)]
    -- `g '' closedBall 0 (1 / 2)` is a compact subset of `ball 0 1`, hence bounded away from `ζ`.
    have hcomp : IsCompact (g '' closedBall (0 : ℂ) (1 / 2)) :=
      (isCompact_closedBall (0 : ℂ) (1 / 2)).image_of_continuousOn
        (hcont_g.mono (closedBall_subset_ball (by norm_num)))
    have hbij_g : Set.BijOn g (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) :=
      bijOn_invFunOn_of_bijOn hbij
    have hnotmem : ζ ∉ g '' closedBall (0 : ℂ) (1 / 2) := by
      rintro ⟨w, hw, hgw⟩
      have hmem : g w ∈ ball (0 : ℂ) 1 := hbij_g.mapsTo (closedBall_subset_ball (by norm_num) hw)
      rw [hgw, mem_ball, dist_zero_right, hζ_norm] at hmem
      exact lt_irrefl 1 hmem
    obtain ⟨R₁, hR₁, hdisj₁⟩ := Metric.mem_nhds_iff.mp
      (hcomp.isClosed.isOpen_compl.mem_nhds hnotmem)
    set R : ℝ := min (R₁ / 2) (1 / 2)
    have hR0 : 0 < R := lt_min (by linarith) (by norm_num)
    have hR1 : R < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    have hdisj : Disjoint (closedBall ζ R) (g '' closedBall (0 : ℂ) (1 / 2)) := by
      rw [Set.disjoint_left]
      intro z hz hzg
      have hzb : z ∈ ball ζ R₁ := mem_ball.mpr (lt_of_le_of_lt (mem_closedBall.mp hz)
        (lt_of_le_of_lt (min_le_left _ _) (by linarith)))
      exact hdisj₁ hzb hzg
    -- Apply Wolff's lemma to find a short circular crosscut of radius `ρ ∈ (0, R)`.
    obtain ⟨ρ, hρ, hlen⟩ := TauCeti.exists_circleLIntegral_lt_of_lintegral_sq_ne_top hmeas hfin ζ
      (ENNReal.ofReal_pos.mpr hδ0).ne' hR0
    have hρ0 : 0 < ρ := hρ.1
    have hρ1 : ρ < 1 := hρ.2.trans hR1
    set z₀ : ℂ := ((1 - ρ : ℝ) : ℂ) * ζ
    have hz₀_ball : z₀ ∈ ball (0 : ℂ) 1 := by
      simp only [mem_ball, dist_zero_right, z₀, norm_mul, hζ_norm, mul_one, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hρ1)]
      linarith
    have hz₀_sph : z₀ ∈ sphere ζ ρ := by
      rw [mem_sphere, dist_eq_norm]
      have hsubz : z₀ - ζ = -((ρ : ℂ) * ζ) := by simp only [z₀]; push_cast; ring
      rw [hsubz, norm_neg, norm_mul, hζ_norm, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hρ0]
    set w₀ : ℂ := f z₀
    have hcross : ∀ z ∈ ball (0 : ℂ) 1 ∩ sphere ζ ρ, f z ∈ closedBall w₀ δ := fun z hz ↦
      mem_closedBall.mpr (dist_le_of_mem_ball_inter_sphere hcf hρ0 hδ0 hlen hz ⟨hz₀_ball, hz₀_sph⟩)
    -- Open disjoint image regions `A` and `B` separated by the crosscut.
    set A : Set ℂ := f '' (ball (0 : ℂ) 1 ∩ ball ζ ρ)
    set B : Set ℂ := f '' (ball (0 : ℂ) 1 \ closedBall ζ ρ)
    have hA_eq : A = ball (0 : ℂ) 1 ∩ g ⁻¹' (ball (0 : ℂ) 1 ∩ ball ζ ρ) := by
      ext w
      constructor
      · rintro ⟨z, hz, rfl⟩
        refine ⟨hbij.mapsTo hz.1, ?_⟩
        rw [mem_preimage]
        dsimp only [g]
        rw [hinv.1 hz.1]
        exact hz
      · rintro ⟨hw, hgw⟩
        exact ⟨g w, hgw, hinv.2 hw⟩
    have hB_eq : B = ball (0 : ℂ) 1 ∩ g ⁻¹' (ball (0 : ℂ) 1 \ closedBall ζ ρ) := by
      ext w
      constructor
      · rintro ⟨z, hz, rfl⟩
        refine ⟨hbij.mapsTo hz.1, ?_⟩
        rw [mem_preimage]
        dsimp only [g]
        rw [hinv.1 hz.1]
        exact hz
      · rintro ⟨hw, hgw⟩
        exact ⟨g w, hgw, hinv.2 hw⟩
    have hA_open : IsOpen A := by
      rw [hA_eq]
      exact hcont_g.isOpen_inter_preimage isOpen_ball (isOpen_ball.inter isOpen_ball)
    have hB_open : IsOpen B := by
      rw [hB_eq]
      exact hcont_g.isOpen_inter_preimage isOpen_ball (isOpen_ball.sdiff isClosed_closedBall)
    have hAB_disj : Disjoint A B := by
      rw [Set.disjoint_left]
      rintro w ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, hEq⟩
      have heqz : z₁ = z₂ := hbij.injOn hz₁.1 hz₂.1 hEq.symm
      rw [← heqz] at hz₂
      exact hz₂.2 (ball_subset_closedBall hz₁.2)
    set U : Set ℂ := ball (0 : ℂ) 1 \ closedBall w₀ δ
    have hU_sub : U ⊆ A ∪ B := by
      intro w hw
      have hz : g w ∈ ball (0 : ℂ) 1 := hbij_g.mapsTo hw.1
      have hfgw : f (g w) = w := hinv.2 hw.1
      rcases lt_trichotomy (dist (g w) ζ) ρ with hlt | heq | hgt
      · exact Or.inl ⟨g w, ⟨hz, mem_ball.mpr hlt⟩, hfgw⟩
      · exfalso
        have hmem : w ∈ closedBall w₀ δ := hfgw ▸ hcross (g w) ⟨hz, mem_sphere.mpr heq⟩
        exact hw.2 hmem
      · exact Or.inr ⟨g w, ⟨hz, by rw [mem_closedBall, not_le]; exact hgt⟩, hfgw⟩
    have hhalf_B : closedBall (0 : ℂ) (1 / 2) ⊆ B := by
      intro w hw
      have hwb : w ∈ ball (0 : ℂ) 1 := closedBall_subset_ball (by norm_num) hw
      have hgz : g w ∈ ball (0 : ℂ) 1 := hbij_g.mapsTo hwb
      have hnot_cl : g w ∉ closedBall ζ ρ := fun hmem ↦
        Set.disjoint_left.mp hdisj
          (closedBall_subset_closedBall hρ.2.le hmem) ⟨w, hw, rfl⟩
      exact ⟨g w, ⟨hgz, hnot_cl⟩, hinv.2 hwb⟩
    have hUB_nonempty : (U ∩ B).Nonempty := by
      by_cases h1 : ((1 / 2 : ℝ) : ℂ) ∈ closedBall w₀ δ
      · refine ⟨-((1 / 2 : ℝ) : ℂ), ⟨?_, ?_⟩, hhalf_B ?_⟩
        · simp [mem_ball]; norm_num
        · rw [mem_closedBall, not_le]
          have htri : (1 : ℝ) ≤ dist (-((1 / 2 : ℝ) : ℂ)) w₀ + dist ((1 / 2 : ℝ) : ℂ) w₀ := by
            have h12 : dist (-((1 / 2 : ℝ) : ℂ)) ((1 / 2 : ℝ) : ℂ) = 1 := by
              rw [dist_eq_norm, show -((1 / 2 : ℝ) : ℂ) - ((1 / 2 : ℝ) : ℂ) = -1 by
                push_cast; ring]
              simp
            calc (1 : ℝ) = dist (-((1 / 2 : ℝ) : ℂ)) ((1 / 2 : ℝ) : ℂ) := h12.symm
              _ ≤ dist (-((1 / 2 : ℝ) : ℂ)) w₀ + dist w₀ ((1 / 2 : ℝ) : ℂ) := dist_triangle _ _ _
              _ = dist (-((1 / 2 : ℝ) : ℂ)) w₀ + dist ((1 / 2 : ℝ) : ℂ) w₀ := by rw [dist_comm w₀]
          have h1d : dist ((1 / 2 : ℝ) : ℂ) w₀ ≤ δ := mem_closedBall.mp h1
          linarith
        · simp [mem_closedBall]
      · refine ⟨((1 / 2 : ℝ) : ℂ), ⟨?_, h1⟩, hhalf_B ?_⟩
        · simp [mem_ball]; norm_num
        · simp [mem_closedBall]
    have hU_conn : IsPreconnected U := isPreconnected_ball_diff_closedBall w₀ (by linarith)
    have hUA_empty : U ∩ A = ∅ := by
      by_contra hne
      have hUA_ne : (U ∩ A).Nonempty := Set.ne_empty_iff_nonempty.mp hne
      obtain ⟨w, _, hwA, hwB⟩ := hU_conn A B hA_open hB_open hU_sub hUA_ne hUB_nonempty
      exact Set.disjoint_left.mp hAB_disj hwA hwB
    have hA_sub : A ⊆ closedBall w₀ δ := by
      intro w hwA
      by_contra hw_not
      have hw_ball : w ∈ ball (0 : ℂ) 1 := by
        rcases hwA with ⟨z, hz, rfl⟩; exact hbij.mapsTo hz.1
      have : w ∈ U ∩ A := ⟨⟨hw_ball, hw_not⟩, hwA⟩
      rw [hUA_empty] at this
      exact this
    refine ⟨ρ, hρ0, fun x hx y hy ↦ ?_⟩
    have hfx : dist (f x) w₀ ≤ δ := mem_closedBall.mp (hA_sub ⟨x, hx, rfl⟩)
    have hfy : dist (f y) w₀ ≤ δ := mem_closedBall.mp (hA_sub ⟨y, hy, rfl⟩)
    calc dist (f x) (f y) ≤ dist (f x) w₀ + dist w₀ (f y) := dist_triangle _ _ _
      _ = dist (f x) w₀ + dist (f y) w₀ := by rw [dist_comm w₀]
      _ ≤ δ + δ := add_le_add hfx hfy
      _ ≤ ε := by linarith
  have hcl : closure (ball (0 : ℂ) 1) = closedBall (0 : ℂ) 1 :=
    closure_ball (0 : ℂ) one_ne_zero
  simpa only [hcl] using TauCeti.exists_continuousOn_closure_eqOn hcont_f
    (isCompact_closedBall (0 : ℂ) 1)
    (fun z hz ↦ ball_subset_closedBall (hbij.mapsTo hz)) hsub

/-- **Boundary homeomorphism theorem for $C^1$ $K$-quasiconformal diffeomorphisms of the unit
disk**: every $C^1$ $K$-quasiconformal diffeomorphism `f : ball 0 1 → ball 0 1` extends to
mutually inverse continuous maps `F, G : closedBall 0 1 → closedBall 0 1` restricting to a
homeomorphism `sphere 0 1 ≃ₜ sphere 0 1`. -/
theorem exists_boundaryHomeomorph_of_isQuasiconformalDiffeoOn_unitBall {K : ℝ} {f : ℂ → ℂ}
    (hf : IsQuasiconformalDiffeoOn K f (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)) :
    ∃ (F G : ℂ → ℂ) (e : sphere (0 : ℂ) 1 ≃ₜ sphere (0 : ℂ) 1),
      ContinuousOn F (closedBall (0 : ℂ) 1) ∧
      ContinuousOn G (closedBall (0 : ℂ) 1) ∧
      Set.EqOn F f (ball (0 : ℂ) 1) ∧
      Set.EqOn G (Function.invFunOn f (ball (0 : ℂ) 1)) (ball (0 : ℂ) 1) ∧
      Set.MapsTo F (closedBall (0 : ℂ) 1) (closedBall (0 : ℂ) 1) ∧
      Set.MapsTo G (closedBall (0 : ℂ) 1) (closedBall (0 : ℂ) 1) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, G (F z) = z) ∧
      (∀ w ∈ closedBall (0 : ℂ) 1, F (G w) = w) ∧
      (∀ ζ : sphere (0 : ℂ) 1, (e ζ : ℂ) = F ζ.val) := by
  obtain ⟨F, hFc, hFeq⟩ := exists_continuousOn_closedBall_of_isQuasiconformalDiffeoOn hf
  obtain ⟨G, hGc, hGeq⟩ := exists_continuousOn_closedBall_of_isQuasiconformalDiffeoOn hf.symm
  have hbij := hf.2.2.2.1
  have hbij_g := bijOn_invFunOn_of_bijOn hbij
  have hinv := hbij.invOn_invFunOn
  have hcl : closure (ball (0 : ℂ) 1) = closedBall (0 : ℂ) 1 :=
    closure_ball (0 : ℂ) one_ne_zero
  have hFmaps : Set.MapsTo F (closedBall (0 : ℂ) 1) (closedBall (0 : ℂ) 1) := by
    intro z hz
    have hnb : (𝓝[ball (0 : ℂ) 1] z).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.mp (hcl.symm ▸ hz)
    have ht : Tendsto F (𝓝[ball (0 : ℂ) 1] z) (𝓝 (F z)) :=
      (hFc z hz).mono_left (nhdsWithin_mono z ball_subset_closedBall)
    refine isClosed_closedBall.mem_of_tendsto ht ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [hFeq hx]
    exact ball_subset_closedBall (hbij.mapsTo hx)
  have hGmaps : Set.MapsTo G (closedBall (0 : ℂ) 1) (closedBall (0 : ℂ) 1) := by
    intro w hw
    have hnb : (𝓝[ball (0 : ℂ) 1] w).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.mp (hcl.symm ▸ hw)
    have ht : Tendsto G (𝓝[ball (0 : ℂ) 1] w) (𝓝 (G w)) :=
      (hGc w hw).mono_left (nhdsWithin_mono w ball_subset_closedBall)
    refine isClosed_closedBall.mem_of_tendsto ht ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [hGeq hx]
    exact ball_subset_closedBall (hbij_g.mapsTo hx)
  have hGF : ∀ z ∈ closedBall (0 : ℂ) 1, G (F z) = z := by
    intro z hz
    have hnb : (𝓝[ball (0 : ℂ) 1] z).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.mp (hcl.symm ▸ hz)
    have ht1 : Tendsto (G ∘ F) (𝓝[ball (0 : ℂ) 1] z) (𝓝 (G (F z))) :=
      ((hGc.comp hFc hFmaps) z hz).mono_left (nhdsWithin_mono z ball_subset_closedBall)
    have ht2 : Tendsto id (𝓝[ball (0 : ℂ) 1] z) (𝓝 z) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have heq : (G ∘ F) =ᶠ[𝓝[ball (0 : ℂ) 1] z] id := by
      filter_upwards [self_mem_nhdsWithin] with x hx
      simp only [Function.comp_apply, id_eq, hFeq hx, hGeq (hbij.mapsTo hx)]
      exact hinv.1 hx
    exact tendsto_nhds_unique ht1 (ht2.congr' heq.symm)
  have hFG : ∀ w ∈ closedBall (0 : ℂ) 1, F (G w) = w := by
    intro w hw
    have hnb : (𝓝[ball (0 : ℂ) 1] w).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.mp (hcl.symm ▸ hw)
    have ht1 : Tendsto (F ∘ G) (𝓝[ball (0 : ℂ) 1] w) (𝓝 (F (G w))) :=
      ((hFc.comp hGc hGmaps) w hw).mono_left (nhdsWithin_mono w ball_subset_closedBall)
    have ht2 : Tendsto id (𝓝[ball (0 : ℂ) 1] w) (𝓝 w) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have heq : (F ∘ G) =ᶠ[𝓝[ball (0 : ℂ) 1] w] id := by
      filter_upwards [self_mem_nhdsWithin] with x hx
      simp only [Function.comp_apply, id_eq, hGeq hx, hFeq (hbij_g.mapsTo hx)]
      exact hinv.2 hx
    exact tendsto_nhds_unique ht1 (ht2.congr' heq.symm)
  have hFsph : Set.MapsTo F (sphere (0 : ℂ) 1) (sphere (0 : ℂ) 1) := by
    intro ζ hζ
    have hcl_mem : F ζ ∈ closedBall (0 : ℂ) 1 := hFmaps (sphere_subset_closedBall hζ)
    by_cases hball : F ζ ∈ ball (0 : ℂ) 1
    · exfalso
      have h1 : G (F ζ) = ζ := hGF ζ (sphere_subset_closedBall hζ)
      have h2 : G (F ζ) ∈ ball (0 : ℂ) 1 := by
        rw [hGeq hball]
        exact hbij_g.mapsTo hball
      rw [h1] at h2
      exact Set.disjoint_left.mp sphere_disjoint_ball hζ h2
    · rw [mem_sphere]
      exact le_antisymm (mem_closedBall.mp hcl_mem) (not_lt.mp (by simpa [mem_ball] using hball))
  have hGsph : Set.MapsTo G (sphere (0 : ℂ) 1) (sphere (0 : ℂ) 1) := by
    intro η hη
    have hcl_mem : G η ∈ closedBall (0 : ℂ) 1 := hGmaps (sphere_subset_closedBall hη)
    by_cases hball : G η ∈ ball (0 : ℂ) 1
    · exfalso
      have h1 : F (G η) = η := hFG η (sphere_subset_closedBall hη)
      have h2 : F (G η) ∈ ball (0 : ℂ) 1 := by
        rw [hFeq hball]
        exact hbij.mapsTo hball
      rw [h1] at h2
      exact Set.disjoint_left.mp sphere_disjoint_ball hη h2
    · rw [mem_sphere]
      exact le_antisymm (mem_closedBall.mp hcl_mem) (not_lt.mp (by simpa [mem_ball] using hball))
  let e : sphere (0 : ℂ) 1 ≃ₜ sphere (0 : ℂ) 1 :=
    { toFun := fun ζ ↦ ⟨F ζ.val, hFsph ζ.property⟩
      invFun := fun η ↦ ⟨G η.val, hGsph η.property⟩
      left_inv := fun ζ ↦ Subtype.ext (hGF ζ.val (sphere_subset_closedBall ζ.property))
      right_inv := fun η ↦ Subtype.ext (hFG η.val (sphere_subset_closedBall η.property))
      continuous_toFun :=
        ((hFc.mono sphere_subset_closedBall).comp_continuous continuous_subtypeVal
          fun ζ ↦ ζ.property).subtype_mk _
      continuous_invFun :=
        ((hGc.mono sphere_subset_closedBall).comp_continuous continuous_subtypeVal
          fun η ↦ η.property).subtype_mk _ }
  exact ⟨F, G, e, hFc, hGc, hFeq, hGeq, hFmaps, hGmaps, hGF, hFG, fun _ ↦ rfl⟩

/-- **Boundary homeomorphism extension and Poisson representation for $K$-quasiconformal harmonic
self-mappings of the unit disk**: if `f` is a $K$-quasiconformal harmonic homeomorphism from
`ball 0 1` onto `ball 0 1`, then `f` extends to mutually inverse continuous maps `F, G` on
`closedBall 0 1` restricting to a boundary homeomorphism `e : sphere 0 1 ≃ₜ sphere 0 1`, and `F`
equals its complex Poisson integral on `closedBall 0 1`. -/
theorem exists_boundaryHomeomorph_of_isQuasiconformalHarmonicOn_unitBall {K : ℝ} {f : ℂ → ℂ}
    (hf : Complex.IsQuasiconformalHarmonicOn K f (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)) :
    ∃ (F G : ℂ → ℂ) (e : sphere (0 : ℂ) 1 ≃ₜ sphere (0 : ℂ) 1),
      ContinuousOn F (closedBall (0 : ℂ) 1) ∧
      ContinuousOn G (closedBall (0 : ℂ) 1) ∧
      Set.EqOn F f (ball (0 : ℂ) 1) ∧
      Set.EqOn G (Function.invFunOn f (ball (0 : ℂ) 1)) (ball (0 : ℂ) 1) ∧
      Set.MapsTo F (closedBall (0 : ℂ) 1) (closedBall (0 : ℂ) 1) ∧
      Set.MapsTo G (closedBall (0 : ℂ) 1) (closedBall (0 : ℂ) 1) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, G (F z) = z) ∧
      (∀ w ∈ closedBall (0 : ℂ) 1, F (G w) = w) ∧
      (∀ ζ : sphere (0 : ℂ) 1, (e ζ : ℂ) = F ζ.val) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, F z = Complex.complexPoissonIntegral F z) := by
  have hdiffeo := isQuasiconformalDiffeoOn_of_harmonic isOpen_ball isOpen_ball hf
  obtain ⟨F, G, e, hFc, hGc, hFeq, hGeq, hFmaps, hGmaps, hGF, hFG, he⟩ :=
    exists_boundaryHomeomorph_of_isQuasiconformalDiffeoOn_unitBall hdiffeo
  have hFharm : InnerProductSpace.HarmonicOnNhd F (ball (0 : ℂ) 1) := by
    intro z hz
    refine (InnerProductSpace.harmonicAt_congr_nhds ?_).mpr (hf.1.2.2.1 z hz)
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw
    exact hFeq hw
  have hPcont : ContinuousOn (Complex.complexPoissonIntegral F) (closedBall (0 : ℂ) 1) :=
    Complex.continuousOn_complexPoissonIntegral (hFc.mono sphere_subset_closedBall)
  have hPharm : InnerProductSpace.HarmonicOnNhd (Complex.complexPoissonIntegral F)
      (ball (0 : ℂ) 1) :=
    Complex.harmonicOnNhd_complexPoissonIntegral (hFc.mono sphere_subset_closedBall)
  have hPeq : Set.EqOn F (Complex.complexPoissonIntegral F) (closedBall (0 : ℂ) 1) :=
    Complex.eqOn_closedBall_of_harmonicOnNhd_of_continuousOn hFharm hFc hPharm hPcont fun ζ hζ ↦
      (Complex.complexPoissonIntegral_eq_self_of_mem_sphere hζ).symm
  exact ⟨F, G, e, hFc, hGc, hFeq, hGeq, hFmaps, hGmaps, hGF, hFG, he, fun z hz ↦ hPeq hz⟩

end PaperLib
