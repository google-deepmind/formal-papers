module

public import PaperLib.Geometry.RealAnalytic.AnalyticZeroMeasure
public import PaperLib.Topology.SurfaceMappingClass.ComplementaryRegions
public import PaperLib.Topology.SurfaceMappingClass.TeichmullerInvariants
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Algebra.Group.ProperPower

import Mathlib.Topology.Baire.CompleteMetrizable
import PaperLib.Analysis.Complex.Fuchsian.LengthSpectrum
import PaperLib.Analysis.Complex.Fuchsian.NonElementary
import PaperLib.LowDimTopology.MappingClassGroup.SimpleCurveIntersection
import PaperLib.Meta.Megatheorem
import PaperLib.Topology.SurfaceMappingClass.BlockSpanInjective
import PaperLib.Topology.SurfaceMappingClass.HyperbolicPants
import TauCeti.Analysis.Complex.UpperHalfPlane.Geodesic.Endpoint
import TauCeti.Analysis.Complex.UpperHalfPlane.Rotation
import TauCeti.Analysis.SpecialFunctions.Trigonometric.MatrixFinTwo.Basic

/-!
# Fenchel–Nielsen Coordinates, Real-Analyticity, and Simple Geodesic Characterization

This module develops Fenchel–Nielsen global coordinates on `Fuchsian.TeichmullerSpace` for closed
orientable hyperbolic surfaces of genus `g ≥ 2`, separating results proved unconditionally under
standard Lean axioms (including the existence of transversely intersecting simple closed geodesics
via `SimpleCurveIntersection.exists_simpleElt_axesIntersect_of_ne_one`, simple multicurve
foundations, primitive power factorization, and length homogeneity) from the single unified
real-analytic Fenchel–Nielsen coordinate theorem for arbitrary simple multicurves
(`wolpert_abikoff_fenchelNielsen_multicurve`) and its `@[megatheorem_corollary]` consequences.

## Main definitions

* `PaperLib.Fuchsian.TeichmullerSpace.fnDomain`: the Fenchel–Nielsen parameter domain
  `(0, ∞)^{3g - 3} × ℝ^{3g - 3}` inside `EuclideanSpace ℝ (Fin (6 * g - 6))`.
* `PaperLib.Fuchsian.TeichmullerSpace.IsSimpleMulticurve`: a family of `m` primitive simple closed
  geodesic elements with pairwise disjoint lift-axis sets at `basepoint hg`.
* `PaperLib.Fuchsian.TeichmullerSpace.instMeasurableSpace`,
  `PaperLib.Fuchsian.TeichmullerSpace.instBorelSpace`: canonical Borel measurable space on
  `TeichmullerSpace hg`.
* `PaperLib.Fuchsian.TeichmullerSpace.fnChart`: global Fenchel–Nielsen homeomorphism chart
  `TeichmullerSpace hg ≃ₜ fnDomain g`.
* `PaperLib.Fuchsian.TeichmullerSpace.teichmullerMeasure`: canonical Fenchel–Nielsen Lebesgue
  measure on `TeichmullerSpace hg`.

## Main results

1. **Foundations (under standard Lean axioms)**:
   - Openness, convexity, nonemptiness, preconnectedness, and connectedness of `fnDomain g`.
   - Universal self-intersection collar lower bound for non-simple elements
     (`two_mul_arsinh_one_le_lengthFn_of_not_isSimpleElt`), `bddBelow_range_lengthFn`, and
     boundary sharpness witnesses for the identity (`not_isSimpleElt_one`, `range_lengthFn_one`).
   - Orientation preservation and continuity of the oriented intersection angle
     (`angleFn_lt_pi_iff_basepoint`, `angleFn_eq_ite_unorientedAngleFn`, `continuous_angleFn`).
   - Simple multicurve predicates, base cases, and sharpness counterexamples
     (`isSimpleMulticurve_empty`, `isSimpleMulticurve_singleton`, `isSimpleMulticurve_standardCuff`,
     `not_isSimpleMulticurve_singleton_one`, `not_isSimpleMulticurve_duplicate_standardCuff`,
     `not_exists_fnHomeomorph_length_one`, `not_exists_fnHomeomorph_length_of_not_isSimpleElt`,
     `not_exists_fnHomeomorph_length_duplicate_standardCuff`), power homogeneity (`lengthFn_pow`),
     primitive factorization (`exists_primitive_pow_eq`), and unconditional transverse simple-curve
     intersection (`buser_exists_simpleElt_axesIntersect_of_ne_one`).
2. **Peer-reviewed published pillar (`megatheorem`)**:
   - `wolpert_abikoff_fenchelNielsen_multicurve`: Wolpert–Abikoff–Buser real-analytic
     Fenchel–Nielsen homeomorphism `TeichmullerSpace hg ≃ₜ fnDomain g` adapted to any simple
     multicurve `c : Fin m → Orientable g 0` (`m ≤ 3 * g - 3`), recording the lengths of `c i`
     in the first `m` coordinates and making every squared trace `traceSq` real-analytic on
     `fnDomain g`.
3. **Corollaries (`@[megatheorem_corollary]`)**:
   - Standard-cuff Fenchel–Nielsen coordinates (`wolpert_fenchelNielsenHomeomorph`) and
     simple-curve length realization (`abikoff_exists_teichmuller_lengthFn_eq_of_isSimpleElt`).
   - Real-analyticity of `traceSq`, `absTrace`, `lengthFn`, `commutatorTraceFn`,
     `unorientedAngleFn`, and `angleFn` in `fnChart` coordinates.
   - Strict positivity on nonempty open sets (`instIsOpenPosMeasureTeichmullerMeasure`), nullity of
     proper real-analytic zero loci (`ae_ne_zero_of_analyticOnNhd_fnChart`,
     `ae_forall_ne_zero_of_analyticOnNhd_fnChart`), and Baire density
     (`dense_sdiff_iUnion_eq_zero_of_analyticOnNhd_fnChart`).
   - Full characterization of simple elements via length ranges and infima
     (`range_lengthFn_eq_Ioi_of_isSimpleElt`, `tendsto_lengthFn_pinch_of_ne_one`,
     `exists_ne_lengthFn_of_ne_one`, `sInf_lengthFn_eq_zero_iff_isSimpleElt`,
     `range_lengthFn_eq_Ioi_iff_isSimpleElt`).

## References

* W. Abikoff (1980), *The Real Analytic Theory of Teichmüller Space*, Lecture Notes in Mathematics
  820, Springer-Verlag, Berlin–Heidelberg, Ch. II.3. DOI: `10.1007/BFb0093614`.
* P. Buser (1992; 2010 reprint), *Geometry and Spectra of Compact Riemann Surfaces*, Progress in
  Mathematics 106, Birkhäuser Boston, Ch. 1, Ch. 3 (Sec. 3.1–3.3, 3.6), Ch. 4, and Ch. 6
  (Sec. 6.1–6.2). DOI: `10.1007/978-0-8176-4992-0`.
* B. Farb and D. Margalit (2012), *A Primer on Mapping Class Groups*, Princeton Mathematical
  Series 49, Princeton Univ. Press, Ch. 1 (Sec. 1.2) and Ch. 10 (Sec. 10.6, Thm. 10.6).
  DOI: `10.1515/9781400839049`.
* Y. Imayoshi and M. Taniguchi (1992), *An Introduction to Teichmüller Spaces*, Springer-Verlag,
  Tokyo, Ch. 3. DOI: `10.1007/978-4-431-68174-8`.
* S. A. Wolpert (1982), *The Fenchel–Nielsen deformation*, Ann. of Math. (2) 115(3), 501–528.
  DOI: `10.2307/2007011`.
* Greg McShane, *Geodesic intersections and isoxial Fuchsian groups*, arXiv:1709.08958 (2017)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Fuchsian Fuchsian.TeichmullerSpace MeasureTheory Metric MulAction OnePoint
  Real Set Subgroup TauCeti TauCeti.SurfaceGroup TauCeti.UpperHalfPlane Topology UpperHalfPlane
open scoped MatrixGroups Pointwise Real

namespace PaperLib.Fuchsian.TeichmullerSpace

/-! ### 1. Foundations (under standard Lean axioms) & Geometry -/

section StandardFoundations

/-- The Fenchel–Nielsen parameter domain `(0, ∞)^{3g - 3} × ℝ^{3g - 3}` embedded in
`EuclideanSpace ℝ (Fin (6 * g - 6))`. -/
def fnDomain (g : ℕ) : Set (EuclideanSpace ℝ (Fin (6 * g - 6))) :=
  {x | ∀ i : Fin (3 * g - 3), 0 < x ⟨i.val, by omega⟩}

/-- Definitional unfolding of `fnDomain`. -/
theorem fnDomain_def (g : ℕ) :
    fnDomain g = {x | ∀ i : Fin (3 * g - 3), 0 < x ⟨i.val, by omega⟩} := by rfl

/-- Membership characterization for `fnDomain`. -/
@[grind =]
theorem mem_fnDomain_iff {g : ℕ} {x : EuclideanSpace ℝ (Fin (6 * g - 6))} :
    x ∈ fnDomain g ↔ ∀ i : Fin (3 * g - 3), 0 < x ⟨i.val, by omega⟩ := by exact Iff.rfl

/-- `fnDomain g` is open in `EuclideanSpace ℝ (Fin (6 * g - 6))`. -/
theorem isOpen_fnDomain (g : ℕ) : IsOpen (fnDomain g) := by
  have heq : fnDomain g = ⋂ i : Fin (3 * g - 3),
      (fun x : EuclideanSpace ℝ (Fin (6 * g - 6)) ↦ x ⟨i.val, by omega⟩) ⁻¹' Ioi 0 := by
    ext x; simp [mem_fnDomain_iff]
  rw [heq]
  exact isOpen_iInter_of_finite fun i ↦
    isOpen_Ioi.preimage (PiLp.continuous_apply 2 (fun _ ↦ ℝ) (⟨i.val, by omega⟩ : Fin (6 * g - 6)))

/-- `fnDomain g` is convex in `EuclideanSpace ℝ (Fin (6 * g - 6))`. -/
theorem convex_fnDomain (g : ℕ) : Convex ℝ (fnDomain g) := by
  refine convex_iff_forall_pos.mpr fun x hx y hy a b ha hb _ i ↦ ?_
  change 0 < a * x ⟨i.val, by omega⟩ + b * y ⟨i.val, by omega⟩
  have hxi := hx i; have hyi := hy i; positivity

/-- `fnDomain g` is nonempty for every `g : ℕ`. -/
theorem nonempty_fnDomain (g : ℕ) : (fnDomain g).Nonempty :=
  ⟨(WithLp.equiv 2 (Fin (6 * g - 6) → ℝ)).symm (fun _ ↦ 1), fun _ ↦ zero_lt_one⟩

/-- `fnDomain g` is preconnected. -/
theorem isPreconnected_fnDomain (g : ℕ) : IsPreconnected (fnDomain g) :=
  (convex_fnDomain g).isPreconnected

/-- `fnDomain g` is connected. -/
theorem isConnected_fnDomain (g : ℕ) : IsConnected (fnDomain g) :=
  ⟨nonempty_fnDomain g, isPreconnected_fnDomain g⟩

/-- Canonical Borel measurable space on `TeichmullerSpace hg`. -/
instance instMeasurableSpace {g : ℕ} (hg : 2 ≤ g) :
    MeasurableSpace (TeichmullerSpace hg) :=
  borel (TeichmullerSpace hg)

/-- `TeichmullerSpace hg` is a Borel space with respect to its quotient topology. -/
instance instBorelSpace {g : ℕ} (hg : 2 ≤ g) :
    BorelSpace (TeichmullerSpace hg) :=
  ⟨rfl⟩

/-- **Non-simple universal length lower bound**: every nontrivial non-simple closed geodesic on any
surface in `TeichmullerSpace hg` has hyperbolic length at least `2 * arsinh 1`. -/
theorem two_mul_arsinh_one_le_lengthFn_of_not_isSimpleElt {g : ℕ} {hg : 2 ≤ g}
    {a : Orientable g 0} (ha : a ≠ 1) (hnots : ¬ IsSimpleElt hg a) (X : TeichmullerSpace hg) :
    2 * Real.arsinh 1 ≤ lengthFn X a := by
  induction X using ind with | _ r =>
  have hnot_ax : ¬ UpperHalfPlane.IsSimpleAxis r.val.range (r.property.isHyperbolic_of_ne_one ha) :=
    fun hs ↦ hnots ((isSimpleElt_iff_simpleAxis_rep r a).mpr ⟨ha, hs⟩)
  rw [UpperHalfPlane.isSimpleAxis_iff] at hnot_ax; push Not at hnot_ax
  obtain ⟨δ, ⟨c, rfl⟩, hne_ax, hnot_disj⟩ := hnot_ax
  obtain ⟨z, hzδ, hza⟩ := Set.not_disjoint_iff.mp hnot_disj
  have h1 : IsHyperbolic (r.val a) := r.property.isHyperbolic_of_ne_one ha
  have hcac : c * a * c⁻¹ ≠ 1 :=
    fun h ↦ ha (by simpa [mul_assoc] using congrArg (fun x ↦ c⁻¹ * x * c) h)
  have h2 : IsHyperbolic (r.val (c * a * c⁻¹)) := r.property.isHyperbolic_of_ne_one hcac
  have hconj : Set.range (geodesicLine (hyperbolicAxis h2)) =
      r.val c • Set.range (geodesicLine (hyperbolicAxis h1)) := by
    rw [← range_geodesicLine_hyperbolicAxis_conj (r.val c) h1]; congr 3; simp [map_mul, map_inv]
  rw [← hconj] at hzδ hne_ax
  obtain ⟨t₁, ht₁⟩ := hza; obtain ⟨t₂, ht₂⟩ := hzδ
  have : DiscreteTopology r.val.range := ((isFuchsianSurfaceRep_def hg r.val).mp r.property).1
  have htf : ∀ u ∈ r.val.range, ∀ n : ℕ, 0 < n → u ^ n = 1 → u = 1 := by
    rintro u ⟨x, rfl⟩ n hn hpow
    by_cases hx : x = 1
    · subst hx; simp
    · exact absurd (isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, hpow⟩)
        (TauCeti.UpperHalfPlane.not_isOfFinOrder_of_isHyperbolic
            (r.property.isHyperbolic_of_ne_one hx))
  have hcollar := UpperHalfPlane.one_le_sinh_half_mul_sinh_half_mul_sin_of_axes_inter
    r.val.range htf ⟨a, rfl⟩ ⟨c * a * c⁻¹, rfl⟩ h1 h2 (ht₁.trans ht₂.symm) hne_ax.symm
  rw [← lengthFn_mk_eq_pslTranslationLength r a,
    ← lengthFn_mk_eq_pslTranslationLength r (c * a * c⁻¹), lengthFn_conj] at hcollar
  have hpos : 0 < Real.sinh (lengthFn (mk r) a / 2) :=
    Real.sinh_pos_iff.mpr (half_pos (lengthFn_pos (mk r) ha))
  have hsin_le := Real.sin_le_one (geodesicAngle
    (hyperbolicAxis h1 * ↑(Matrix.SpecialLinearGroup.dilation t₁))
    (hyperbolicAxis h2 * ↑(Matrix.SpecialLinearGroup.dilation t₂)))
  have hsq : 1 ≤ Real.sinh (lengthFn (mk r) a / 2) ^ 2 := by
    nlinarith [sq_nonneg (Real.sinh (lengthFn (mk r) a / 2))]
  have h1le : 1 ≤ Real.sinh (lengthFn (mk r) a / 2) := by nlinarith
  have harsinh : Real.arsinh 1 ≤ lengthFn (mk r) a / 2 := by
    rw [← Real.sinh_le_sinh, Real.sinh_arsinh]; exact h1le
  linarith

/-- The range of `lengthFn · a` over `TeichmullerSpace hg` is bounded below by `0`. -/
theorem bddBelow_range_lengthFn {g : ℕ} (hg : 2 ≤ g) (a : Orientable g 0) :
    BddBelow (Set.range (fun X : TeichmullerSpace hg ↦ lengthFn X a)) :=
  ⟨0, Set.forall_mem_range.mpr fun X ↦ lengthFn_nonneg X a⟩

/-- Boundary sharpness: the identity element `1 : Orientable g 0` is not simple. -/
theorem not_isSimpleElt_one {g : ℕ} (hg : 2 ≤ g) : ¬ IsSimpleElt hg 1 :=
  fun h ↦ h.ne_one rfl

/-- Boundary sharpness: the length range of the identity element `1 : Orientable g 0` is `{0}`. -/
theorem range_lengthFn_one {g : ℕ} (hg : 2 ≤ g) :
    Set.range (fun X : TeichmullerSpace hg ↦ lengthFn X 1) = {0} := by ext ℓ; simp [lengthFn_one]

private lemma range_geodesicLine_rotation_ne_one {φ : ℝ} (hsin : Real.sin (2 * φ) = 0) :
    Set.range (geodesicLine (↑(Matrix.SpecialLinearGroup.rotation φ) : PSL(2, ℝ))) =
      Set.range (geodesicLine (1 : PSL(2, ℝ))) := by
  rw [Real.sin_two_mul] at hsin
  rcases (mul_eq_zero.mp hsin) with h2s | hc
  · have hs : Real.sin φ = 0 := (mul_eq_zero.mp h2s).resolve_left two_ne_zero
    have hcos : Real.cos φ = 1 ∨ Real.cos φ = -1 := by
      have hsq := Real.sin_sq_add_cos_sq φ
      rw [hs, zero_pow two_ne_zero, zero_add] at hsq
      exact sq_eq_one_iff.mp hsq
    rcases hcos with hc1 | hc1
    · rw [show Matrix.SpecialLinearGroup.rotation φ = 1 by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [Matrix.SpecialLinearGroup.coe_rotation, hs, hc1], QuotientGroup.mk_one]
    · rw [show Matrix.SpecialLinearGroup.rotation φ = -1 by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [Matrix.SpecialLinearGroup.coe_rotation, hs, hc1],
        Matrix.ProjectiveSpecialLinearGroup.mk_neg, QuotientGroup.mk_one]
  · have hsin1 : Real.sin φ = 1 ∨ Real.sin φ = -1 := by
      have hsq := Real.sin_sq_add_cos_sq φ
      rw [hc, zero_pow two_ne_zero, add_zero] at hsq
      exact sq_eq_one_iff.mp hsq
    have hmk : (↑(Matrix.SpecialLinearGroup.rotation φ) : PSL(2, ℝ)) = TauCeti.pslS := by
      rcases hsin1 with hs1 | hs1
      · rw [show Matrix.SpecialLinearGroup.rotation φ =
            Matrix.SpecialLinearGroup.rotation (π / 2) by
          ext i j; fin_cases i <;> fin_cases j <;>
            simp [Matrix.SpecialLinearGroup.coe_rotation, hc, hs1],
          Matrix.SpecialLinearGroup.pslMk_rotation_pi_div_two]
      · rw [show Matrix.SpecialLinearGroup.rotation φ =
            -Matrix.SpecialLinearGroup.rotation (π / 2) by
          ext i j; fin_cases i <;> fin_cases j <;>
            simp [Matrix.SpecialLinearGroup.coe_rotation, hc, hs1],
          Matrix.ProjectiveSpecialLinearGroup.mk_neg,
          Matrix.SpecialLinearGroup.pslMk_rotation_pi_div_two]
    rw [hmk]
    simpa [one_mul] using range_geodesicLine_mul_pslS (1 : PSL(2, ℝ))

private lemma exists_conj_dilation_rotation_fixedPoints {g₁ g₂ : PSL(2, ℝ)}
    (hg₁ : TauCeti.UpperHalfPlane.IsHyperbolic g₁)
    (hg₂ : TauCeti.UpperHalfPlane.IsHyperbolic g₂) (h : AxesIntersect g₁ g₂) :
    ∃ (σ : PSL(2, ℝ)) (φ : ℝ),
      σ • ((0 : ℝ) : OnePoint ℝ) = repellingFixedPoint hg₁ ∧
      σ • (∞ : OnePoint ℝ) = attractingFixedPoint hg₁ ∧
      (σ * (↑(Matrix.SpecialLinearGroup.rotation φ) : PSL(2, ℝ))) • ((0 : ℝ) : OnePoint ℝ) =
        repellingFixedPoint hg₂ ∧
      (σ * (↑(Matrix.SpecialLinearGroup.rotation φ) : PSL(2, ℝ))) • (∞ : OnePoint ℝ) =
        attractingFixedPoint hg₂ ∧
      geodesicAxisAngle g₁ g₂ = ((2 * φ : ℝ) : Real.Angle) ∧ Real.sin (2 * φ) ≠ 0 := by
  obtain ⟨hne, z, hz₁, hz₂⟩ := (Fuchsian.axesIntersect_iff hg₁ hg₂).mp h
  obtain ⟨t₁, ht₁⟩ := hz₁
  obtain ⟨t₂, ht₂⟩ := hz₂
  let σ : PSL(2, ℝ) :=
    hyperbolicAxis hg₁ * ((Matrix.SpecialLinearGroup.dilation t₁ : SL(2, ℝ)) : PSL(2, ℝ))
  have hσI : σ • UpperHalfPlane.I = z := by
    rw [← geodesicLine_zero σ, show σ = hyperbolicAxis hg₁ *
        ↑(Matrix.SpecialLinearGroup.dilation t₁) from rfl,
      geodesicLine_mul_dilation, add_zero, ht₁]
  have hσ1 : σ⁻¹ * g₁ * σ =
      ((Matrix.SpecialLinearGroup.dilation
        (TauCeti.UpperHalfPlane.translationLength hg₁) : SL(2, ℝ)) : PSL(2, ℝ)) := by
    have hconj1 : (hyperbolicAxis hg₁)⁻¹ * g₁ * hyperbolicAxis hg₁ =
        ((Matrix.SpecialLinearGroup.dilation
          (TauCeti.UpperHalfPlane.translationLength hg₁) : SL(2, ℝ)) : PSL(2, ℝ)) := by
      have h1 := congrArg (fun x ↦ (hyperbolicAxis hg₁)⁻¹ * x * hyperbolicAxis hg₁)
        (eq_conj_dilation_translationLength hg₁)
      simpa [mul_assoc] using h1
    have hcomm : ((Matrix.SpecialLinearGroup.dilation t₁ : SL(2, ℝ)) : PSL(2, ℝ))⁻¹ *
        ((Matrix.SpecialLinearGroup.dilation
          (TauCeti.UpperHalfPlane.translationLength hg₁) : SL(2, ℝ)) : PSL(2, ℝ)) *
        ((Matrix.SpecialLinearGroup.dilation t₁ : SL(2, ℝ)) : PSL(2, ℝ)) =
        ((Matrix.SpecialLinearGroup.dilation
          (TauCeti.UpperHalfPlane.translationLength hg₁) : SL(2, ℝ)) : PSL(2, ℝ)) := by
      rw [← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul,
        Matrix.SpecialLinearGroup.dilation_inv, ← Matrix.SpecialLinearGroup.dilation_add,
        ← Matrix.SpecialLinearGroup.dilation_add]
      congr 2; ring
    calc σ⁻¹ * g₁ * σ =
          ((Matrix.SpecialLinearGroup.dilation t₁ : SL(2, ℝ)) : PSL(2, ℝ))⁻¹ *
            ((hyperbolicAxis hg₁)⁻¹ * g₁ * hyperbolicAxis hg₁) *
            ((Matrix.SpecialLinearGroup.dilation t₁ : SL(2, ℝ)) : PSL(2, ℝ)) := by
          dsimp [σ]; group
      _ = ((Matrix.SpecialLinearGroup.dilation
            (TauCeti.UpperHalfPlane.translationLength hg₁) : SL(2, ℝ)) : PSL(2, ℝ)) := by
          rw [hconj1]; exact hcomm
  let k₂ : PSL(2, ℝ) :=
    σ⁻¹ * hyperbolicAxis hg₂ * ((Matrix.SpecialLinearGroup.dilation t₂ : SL(2, ℝ)) : PSL(2, ℝ))
  have hk₂I : k₂ • UpperHalfPlane.I = UpperHalfPlane.I := by
    dsimp [k₂]
    rw [← geodesicLine_zero (σ⁻¹ * hyperbolicAxis hg₂ *
        ↑(Matrix.SpecialLinearGroup.dilation t₂)),
      geodesicLine_mul_dilation, add_zero, ← smul_geodesicLine, ht₂, ← hσI, inv_smul_smul]
  obtain ⟨φ, hφ⟩ := Matrix.ProjectiveSpecialLinearGroup.exists_rotation_eq_of_smul_I_eq_I hk₂I
  have hσ2 : σ⁻¹ * g₂ * σ = (↑(Matrix.SpecialLinearGroup.rotation φ) : PSL(2, ℝ)) *
      ((Matrix.SpecialLinearGroup.dilation
        (TauCeti.UpperHalfPlane.translationLength hg₂) : SL(2, ℝ)) : PSL(2, ℝ)) *
      (↑(Matrix.SpecialLinearGroup.rotation φ) : PSL(2, ℝ))⁻¹ := by
    have hconj2 : (hyperbolicAxis hg₂)⁻¹ * g₂ * hyperbolicAxis hg₂ =
        ((Matrix.SpecialLinearGroup.dilation
          (TauCeti.UpperHalfPlane.translationLength hg₂) : SL(2, ℝ)) : PSL(2, ℝ)) := by
      have h2 := congrArg (fun x ↦ (hyperbolicAxis hg₂)⁻¹ * x * hyperbolicAxis hg₂)
        (eq_conj_dilation_translationLength hg₂)
      simpa [mul_assoc] using h2
    have hinv : (((Matrix.SpecialLinearGroup.dilation t₂ : SL(2, ℝ)) : PSL(2, ℝ)))⁻¹ =
        ((Matrix.SpecialLinearGroup.dilation (-t₂) : SL(2, ℝ)) : PSL(2, ℝ)) := by
      rw [← QuotientGroup.mk_inv, Matrix.SpecialLinearGroup.dilation_inv]
    have hk₂' : σ⁻¹ * hyperbolicAxis hg₂ =
        k₂ * ((Matrix.SpecialLinearGroup.dilation (-t₂) : SL(2, ℝ)) : PSL(2, ℝ)) := by
      dsimp [k₂]; rw [← hinv]; group
    have hcomm : ((Matrix.SpecialLinearGroup.dilation (-t₂) : SL(2, ℝ)) : PSL(2, ℝ)) *
        ((Matrix.SpecialLinearGroup.dilation
          (TauCeti.UpperHalfPlane.translationLength hg₂) : SL(2, ℝ)) : PSL(2, ℝ)) *
        ((Matrix.SpecialLinearGroup.dilation (-t₂) : SL(2, ℝ)) : PSL(2, ℝ))⁻¹ =
        ((Matrix.SpecialLinearGroup.dilation
          (TauCeti.UpperHalfPlane.translationLength hg₂) : SL(2, ℝ)) : PSL(2, ℝ)) := by
      rw [← QuotientGroup.mk_inv, Matrix.SpecialLinearGroup.dilation_inv, neg_neg,
        ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul,
        ← Matrix.SpecialLinearGroup.dilation_add, ← Matrix.SpecialLinearGroup.dilation_add]
      congr 2; ring
    calc σ⁻¹ * g₂ * σ = (σ⁻¹ * hyperbolicAxis hg₂) *
          ((hyperbolicAxis hg₂)⁻¹ * g₂ * hyperbolicAxis hg₂) *
          (σ⁻¹ * hyperbolicAxis hg₂)⁻¹ := by group
      _ = k₂ * (((Matrix.SpecialLinearGroup.dilation (-t₂) : SL(2, ℝ)) : PSL(2, ℝ)) *
          ((Matrix.SpecialLinearGroup.dilation
            (TauCeti.UpperHalfPlane.translationLength hg₂) : SL(2, ℝ)) : PSL(2, ℝ)) *
          ((Matrix.SpecialLinearGroup.dilation (-t₂) : SL(2, ℝ)) : PSL(2, ℝ))⁻¹) * k₂⁻¹ := by
          rw [hconj2, hk₂']; group
      _ = _ := by rw [hcomm, hφ]
  have hang : geodesicAxisAngle g₁ g₂ = ((2 * φ : ℝ) : Real.Angle) := by
    rw [geodesicAxisAngle_eq_orientedAngle hg₁ hg₂ hne ⟨t₁, ht₁⟩ ⟨t₂, ht₂⟩]
    have hsmul1 : g₁ • z ≠ z := fun heq ↦ by
      have hle := TauCeti.UpperHalfPlane.translationLength_le_dist_smul hg₁ z
      rw [heq, dist_self] at hle
      exact (TauCeti.UpperHalfPlane.translationLength_pos hg₁).not_ge hle
    have hsmul2 : g₂ • z ≠ z := fun heq ↦ by
      have hle := TauCeti.UpperHalfPlane.translationLength_le_dist_smul hg₂ z
      rw [heq, dist_self] at hle
      exact (TauCeti.UpperHalfPlane.translationLength_pos hg₂).not_ge hle
    have h1 : σ⁻¹ • (g₁ • z) =
        geodesicLine 1 (TauCeti.UpperHalfPlane.translationLength hg₁) := by
      rw [← hσI, ← mul_smul, ← mul_smul, hσ1,
        geodesicLine_one_eq_dilation_smul_I, UpperHalfPlane.pslMk_smul]
    have h2 : σ⁻¹ • (g₂ • z) =
        geodesicLine (↑(Matrix.SpecialLinearGroup.rotation φ))
          (TauCeti.UpperHalfPlane.translationLength hg₂) := by
      rw [← hσI, ← mul_smul, ← mul_smul, hσ2, mul_smul, mul_smul,
        show ((↑(Matrix.SpecialLinearGroup.rotation φ) : PSL(2, ℝ))⁻¹) • UpperHalfPlane.I =
            UpperHalfPlane.I by
          rw [← QuotientGroup.mk_inv, Matrix.SpecialLinearGroup.rotation_inv,
            UpperHalfPlane.pslMk_smul, rotation_smul_I],
        UpperHalfPlane.pslMk_smul (Matrix.SpecialLinearGroup.dilation _),
        ← geodesicLine_one_eq_dilation_smul_I, smul_geodesicLine, mul_one]
    rw [← TauCeti.UpperHalfPlane.orientedAngle_smul σ⁻¹ hsmul1.symm hsmul2.symm,
      show σ⁻¹ • z = UpperHalfPlane.I by rw [← hσI, inv_smul_smul], h1, h2]
    exact TauCeti.UpperHalfPlane.orientedAngle_I_geodesicLine_one_rotation
      (TauCeti.UpperHalfPlane.translationLength_pos hg₁)
      (TauCeti.UpperHalfPlane.translationLength_pos hg₂) φ
  have hsin : Real.sin (2 * φ) ≠ 0 := fun h0 ↦ by
    have hr1 : Set.range (geodesicLine (hyperbolicAxis hg₁)) = Set.range (geodesicLine σ) := by
      dsimp [σ]; rw [range_geodesicLine_mul_dilation]
    have hr2 : Set.range (geodesicLine (hyperbolicAxis hg₂)) =
        Set.range (geodesicLine (σ * ↑(Matrix.SpecialLinearGroup.rotation φ))) := by
      have ha : hyperbolicAxis hg₂ =
          σ * ↑(Matrix.SpecialLinearGroup.rotation φ) *
            ((Matrix.SpecialLinearGroup.dilation (-t₂) : SL(2, ℝ)) : PSL(2, ℝ)) := by
        rw [← hφ]; dsimp [k₂]
        have hd : ((Matrix.SpecialLinearGroup.dilation t₂ : SL(2, ℝ)) : PSL(2, ℝ)) *
            ((Matrix.SpecialLinearGroup.dilation (-t₂) : SL(2, ℝ)) : PSL(2, ℝ)) = 1 := by
          rw [← QuotientGroup.mk_mul, ← Matrix.SpecialLinearGroup.dilation_add, add_neg_cancel,
            Matrix.SpecialLinearGroup.dilation_zero, QuotientGroup.mk_one]
        calc hyperbolicAxis hg₂ = σ * (σ⁻¹ * hyperbolicAxis hg₂) * 1 := by group
          _ = σ * (σ⁻¹ * hyperbolicAxis hg₂) *
              (((Matrix.SpecialLinearGroup.dilation t₂ : SL(2, ℝ)) : PSL(2, ℝ)) *
                ((Matrix.SpecialLinearGroup.dilation (-t₂) : SL(2, ℝ)) : PSL(2, ℝ))) := by
              rw [hd]
          _ = _ := by group
      rw [ha, range_geodesicLine_mul_dilation]
    have hreq : Set.range (geodesicLine (σ * ↑(Matrix.SpecialLinearGroup.rotation φ))) =
        Set.range (geodesicLine σ) := by
      nth_rw 2 [← mul_one σ]
      rw [← smul_range_geodesicLine, ← smul_range_geodesicLine,
        range_geodesicLine_rotation_ne_one h0]
    exact hne (hr1.trans (hreq.symm.trans hr2.symm))
  have hσ_rot : σ * (↑(Matrix.SpecialLinearGroup.rotation φ) : PSL(2, ℝ)) =
      hyperbolicAxis hg₂ *
        ((Matrix.SpecialLinearGroup.dilation t₂ : SL(2, ℝ)) : PSL(2, ℝ)) := by
    rw [← hφ]; dsimp [k₂]; group
  refine ⟨σ, φ, ?_, ?_, ?_, ?_, hang, hsin⟩
  · dsimp [σ]
    rw [mul_smul, dilation_smul_zero, hyperbolicAxis_smul_zero]
  · dsimp [σ]
    rw [mul_smul, dilation_smul_infty, hyperbolicAxis_smul_infty]
  · rw [hσ_rot, mul_smul, dilation_smul_zero, hyperbolicAxis_smul_zero]
  · rw [hσ_rot, mul_smul, dilation_smul_infty, hyperbolicAxis_smul_infty]

private def fnCayleyAngle (x : ℝ) : ℝ := π + 2 * Real.arctan x

private lemma fnCayleyAngle_mem_Ioo (x : ℝ) : fnCayleyAngle x ∈ Set.Ioo (0 : ℝ) (2 * π) := by
  dsimp only [fnCayleyAngle]
  exact ⟨by linarith [Real.neg_pi_div_two_lt_arctan x], by linarith [Real.arctan_lt_pi_div_two x]⟩

private lemma fnCayleyAngle_strictMono : StrictMono fnCayleyAngle := fun _ _ h ↦ by
  dsimp only [fnCayleyAngle]; linarith [Real.arctan_strictMono h]

private lemma exists_int_of_circle_exp_eq_one {t : ℝ} (h : Circle.exp t = 1) :
    ∃ k : ℤ, t = k * (2 * π) := by
  have hc : Complex.exp ((t : ℂ) * Complex.I) = 1 := by
    simpa [Circle.coe_exp, Circle.coe_one] using congrArg Subtype.val h
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.1 hc
  refine ⟨k, ?_⟩
  have h1 : ((t : ℂ) - (k : ℂ) * (2 * (π : ℂ))) * Complex.I = 0 := by linear_combination hk
  have h2 := (mul_eq_zero.1 h1).resolve_right Complex.I_ne_zero
  exact_mod_cast sub_eq_zero.1 h2

private lemma circle_exp_fnCayleyAngle (x : ℝ) :
    Circle.exp (fnCayleyAngle x) = cayleyBoundary (x : OnePoint ℝ) := by
  apply Circle.coe_injective
  rw [Circle.coe_exp, cayleyBoundary_coe, TauCeti.coe_boundaryCayley]
  dsimp only [fnCayleyAngle]
  rw [show ((π + 2 * Real.arctan x : ℝ) : ℂ) * Complex.I =
      (π : ℂ) * Complex.I + 2 * ((Real.arctan x : ℂ) * Complex.I) by push_cast; ring,
    Complex.exp_add, Complex.exp_pi_mul_I, show 2 * ((Real.arctan x : ℂ) * Complex.I) =
      (2 : ℕ) * ((Real.arctan x : ℂ) * Complex.I) by push_cast; ring,
    Complex.exp_natCast_mul, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_arctan, Real.sin_arctan]
  have h1xR : (0 : ℝ) < 1 + x ^ 2 := by positivity
  have hrt : (√(1 + x ^ 2) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr h1xR).ne'
  have hden : (x : ℂ) + Complex.I ≠ 0 := by
    intro h; have := congrArg Complex.im h; simp at this
  have hsqC : (√(1 + x ^ 2) : ℂ) ^ 2 = 1 + (x : ℂ) ^ 2 := by
    exact_mod_cast Real.sq_sqrt h1xR.le
  push_cast
  field_simp [hrt, hden]
  rw [hsqC]; ring_nf
  rw [show Complex.I ^ 3 = -Complex.I by linear_combination Complex.I * Complex.I_sq, Complex.I_sq]
  ring

private lemma onePoint_homeomorph_pos_of_fix_zero_infty {H : OnePoint ℝ ≃ₜ OnePoint ℝ}
    (hH_orient : IsOrientationPreservingBoundary H)
    (hH0 : H ((0 : ℝ) : OnePoint ℝ) = ((0 : ℝ) : OnePoint ℝ)) (hHinf : H ∞ = ∞)
    {x y : ℝ} (hxy : H (x : OnePoint ℝ) = (y : OnePoint ℝ)) (hx : 0 < x) : 0 < y := by
  obtain ⟨L₀, hL₀⟩ := (boundaryToCircle H).toContinuousMap.exists_isCircleLift
  have hL₀_exp0 : Circle.exp (L₀ 0) = 1 := by
    rw [hL₀.exp_eq, Circle.exp_zero, Homeomorph.coe_toContinuousMap, boundaryToCircle_def,
      Homeomorph.trans_apply, Homeomorph.trans_apply, ← cayleyBoundary_infty,
      Homeomorph.symm_apply_apply, hHinf, cayleyBoundary_infty]
  obtain ⟨k, hk⟩ := exists_int_of_circle_exp_eq_one hL₀_exp0
  let L : ℝ → ℝ := fun t ↦ L₀ t + (-k : ℤ) * (2 * π)
  have hL : (boundaryToCircle H).toContinuousMap.IsCircleLift L := hL₀.add_int_mul_const (-k)
  have hL_mono : StrictMono L :=
    ((boundaryToCircle H).circleOrientationHom_eq_one_iff_strictMono hL).1
      ((isOrientationPreservingBoundary_def H).mp hH_orient)
  have hL_zero : L 0 = 0 := by dsimp only [L]; push_cast; linarith
  have hL_two_pi : L (2 * π) = 2 * π := by
    have hper := hL.add_two_pi 0
    have hdeg : ((boundaryToCircle H).toContinuousMap.circleDegree : ℝ) = 1 := by
      have hval : (Homeomorph.circleOrientationHom (boundaryToCircle H) : ℤ) =
          (boundaryToCircle H).toContinuousMap.circleDegree :=
        Homeomorph.val_circleOrientationHom _
      rw [(isOrientationPreservingBoundary_def H).mp hH_orient, Units.val_one] at hval
      exact_mod_cast hval.symm
    rw [zero_add, hL_zero, hdeg, one_mul, zero_add] at hper
    exact hper
  have hL_pi : L π = π := by
    have hexp_pi : Circle.exp (L π) = Circle.exp π := by
      rw [hL.exp_eq]
      have hc0 : Circle.exp π = cayleyBoundary ((0 : ℝ) : OnePoint ℝ) := by
        simpa [fnCayleyAngle] using circle_exp_fnCayleyAngle 0
      rw [hc0, Homeomorph.coe_toContinuousMap, boundaryToCircle_def, Homeomorph.trans_apply,
        Homeomorph.trans_apply, Homeomorph.symm_apply_apply, hH0]
    have h1 : Circle.exp (L π - π) = 1 := by rw [Circle.exp_sub, hexp_pi, div_self']
    obtain ⟨m, hm⟩ := exists_int_of_circle_exp_eq_one h1
    have hlt0 : 0 < L π := hL_zero ▸ hL_mono Real.pi_pos
    have hlt2 : L π < 2 * π := hL_two_pi ▸ hL_mono (by linarith [Real.pi_pos])
    have hm0 : m = 0 := by
      have h1 : m < 1 := by exact_mod_cast (by nlinarith [Real.pi_pos] : (m : ℝ) < 1)
      have h2 : -1 < m := by exact_mod_cast (by nlinarith [Real.pi_pos] : (-1 : ℝ) < (m : ℝ))
      omega
    subst hm0; simp at hm; linarith
  have hgt : π < fnCayleyAngle x := by
    simpa [fnCayleyAngle] using fnCayleyAngle_strictMono hx
  have hlt : fnCayleyAngle x < 2 * π := (fnCayleyAngle_mem_Ioo x).2
  have hLgt : π < L (fnCayleyAngle x) := hL_pi ▸ hL_mono hgt
  have hLlt : L (fnCayleyAngle x) < 2 * π := hL_two_pi ▸ hL_mono hlt
  set θ := (L (fnCayleyAngle x) - π) / 2
  have hθ_pos : 0 < θ := by dsimp only [θ]; linarith
  have hθ_lt : θ < π / 2 := by dsimp only [θ]; linarith
  have hy_eq : H (x : OnePoint ℝ) = (Real.tan θ : OnePoint ℝ) := by
    symm
    apply cayleyBoundary.injective
    rw [← circle_exp_fnCayleyAngle (Real.tan θ)]
    have hang : fnCayleyAngle (Real.tan θ) = L (fnCayleyAngle x) := by
      change π + 2 * Real.arctan (Real.tan θ) = L (fnCayleyAngle x)
      rw [Real.arctan_tan (by linarith) hθ_lt]; dsimp only [θ]; ring
    rw [hang, hL.exp_eq, circle_exp_fnCayleyAngle, Homeomorph.coe_toContinuousMap,
      boundaryToCircle_def, Homeomorph.trans_apply, Homeomorph.trans_apply,
      cayleyBoundary.symm_apply_apply]
  have hcoe : ((Real.tan θ : ℝ) : OnePoint ℝ) = (y : OnePoint ℝ) := hy_eq.symm.trans hxy
  rw [OnePoint.coe_eq_coe] at hcoe
  rw [← hcoe]
  exact Real.tan_pos_of_pos_of_lt_pi_div_two hθ_pos hθ_lt

private lemma onePoint_homeomorph_pos_iff_of_fix_zero_infty {H : OnePoint ℝ ≃ₜ OnePoint ℝ}
    (hH_orient : IsOrientationPreservingBoundary H)
    (hH0 : H ((0 : ℝ) : OnePoint ℝ) = ((0 : ℝ) : OnePoint ℝ)) (hHinf : H ∞ = ∞)
    {x y : ℝ} (hxy : H (x : OnePoint ℝ) = (y : OnePoint ℝ)) : 0 < x ↔ 0 < y := by
  refine ⟨onePoint_homeomorph_pos_of_fix_zero_infty hH_orient hH0 hHinf hxy, ?_⟩
  refine onePoint_homeomorph_pos_of_fix_zero_infty
    (isOrientationPreservingBoundary_symm hH_orient)
    (H.symm_apply_eq.mpr hH0.symm) (H.symm_apply_eq.mpr hHinf.symm)
    (H.symm_apply_eq.mpr hxy.symm)

private lemma rotation_smul_zero_eq_tan {φ : ℝ} (hsin : Real.sin (2 * φ) ≠ 0) :
    (↑(Matrix.SpecialLinearGroup.rotation φ) : PSL(2, ℝ)) • ((0 : ℝ) : OnePoint ℝ) =
      ((Real.tan φ : ℝ) : OnePoint ℝ) := by
  have hcos : Real.cos φ ≠ 0 := by
    intro h0; apply hsin; rw [Real.sin_two_mul, h0, mul_zero]
  rw [Matrix.ProjectiveSpecialLinearGroup.mk_smul_zero_eq_coe_iff]
  simp only [Matrix.SpecialLinearGroup.coe_rotation, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Real.tan_eq_sin_div_cos]
  exact ⟨hcos, (div_mul_cancel₀ _ hcos).symm⟩

private lemma geodesicAxisIntersectionAngle_lt_pi_iff_tan_pos {g₁ g₂ : PSL(2, ℝ)}
    (h : AxesIntersect g₁ g₂) {φ : ℝ}
    (hang : geodesicAxisAngle g₁ g₂ = ((2 * φ : ℝ) : Real.Angle))
    (hsin : Real.sin (2 * φ) ≠ 0) :
    geodesicAxisIntersectionAngle g₁ g₂ < π ↔ 0 < Real.tan φ := by
  have hcos : Real.cos φ ≠ 0 := by
    intro h0; apply hsin; rw [Real.sin_two_mul, h0, mul_zero]
  have hmem := geodesicAxisIntersectionAngle_mem_Ioo h
  have hne_pi : geodesicAxisIntersectionAngle g₁ g₂ ≠ π := by
    intro hpi
    have hcoe := congrArg (fun x : ℝ ↦ (x : Real.Angle)) hpi
    rw [coe_geodesicAxisIntersectionAngle] at hcoe
    exact geodesicAxisAngle_ne_pi_of_axesIntersect h hcoe
  have hsin_eq : Real.sin (geodesicAxisIntersectionAngle g₁ g₂) = Real.sin (2 * φ) := by
    rw [← Real.Angle.sin_coe, coe_geodesicAxisIntersectionAngle, hang, Real.Angle.sin_coe]
  have hlt_iff_sin : geodesicAxisIntersectionAngle g₁ g₂ < π ↔ 0 < Real.sin (2 * φ) := by
    rw [← hsin_eq]
    refine ⟨fun hlt ↦ Real.sin_pos_of_pos_of_lt_pi hmem.1 hlt, fun hs ↦ ?_⟩
    by_contra hge
    have hgt : π < geodesicAxisIntersectionAngle g₁ g₂ :=
      lt_of_le_of_ne (not_lt.mp hge) hne_pi.symm
    have hsub : Real.sin (geodesicAxisIntersectionAngle g₁ g₂ - π) =
        -Real.sin (geodesicAxisIntersectionAngle g₁ g₂) := Real.sin_sub_pi _
    have hs' : 0 < Real.sin (geodesicAxisIntersectionAngle g₁ g₂ - π) :=
      Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr hgt) (by linarith [hmem.2])
    linarith
  have htan_eq : Real.sin (2 * φ) = 2 * Real.tan φ * Real.cos φ ^ 2 := by
    rw [Real.sin_two_mul, Real.tan_eq_sin_div_cos]
    field_simp [hcos]
  have hcos_pos : 0 < 2 * Real.cos φ ^ 2 := by positivity
  rw [hlt_iff_sin, htan_eq]
  exact ⟨fun hp ↦ by nlinarith, fun hp ↦ by nlinarith⟩

private lemma angleFn_lt_pi_iff_basepointRep {g : ℕ} {hg : 2 ≤ g} (X : TeichmullerSpace hg)
    {a₁ a₂ : Orientable g 0} (h : axesIntersect X a₁ a₂) :
    angleFn X a₁ a₂ < π ↔
      geodesicAxisIntersectionAngle (basepointRep hg a₁) (basepointRep hg a₂) < π := by
  induction X using ind with | _ r =>
  have ha₁ : a₁ ≠ 1 := axesIntersect_ne_one_left h
  have ha₂ : a₂ ≠ 1 := axesIntersect_ne_one_right h
  have hρ₁ := r.property.isHyperbolic_of_ne_one ha₁
  have hρ₂ := r.property.isHyperbolic_of_ne_one ha₂
  have hγ₁ := (isFuchsianSurfaceRep_basepoint hg).isHyperbolic_of_ne_one ha₁
  have hγ₂ := (isFuchsianSurfaceRep_basepoint hg).isHyperbolic_of_ne_one ha₂
  have hIρ : AxesIntersect (r.val a₁) (r.val a₂) := (axesIntersect_mk r a₁ a₂).mp h
  have hIγ : AxesIntersect (basepointRep hg a₁) (basepointRep hg a₂) :=
    (axesIntersect_iff_basepoint (mk r) a₁ a₂).mp h
  obtain ⟨σ₀, φ₀, hσ00, hσ0i, hσ0r0, _, hang₀, hsin₀⟩ :=
    exists_conj_dilation_rotation_fixedPoints hγ₁ hγ₂ hIγ
  obtain ⟨σ₁, φ₁, hσ10, hσ1i, hσ1r0, _, hang₁, hsin₁⟩ :=
    exists_conj_dilation_rotation_fixedPoints hρ₁ hρ₂ hIρ
  obtain ⟨F, hForient, hFeq⟩ := ((isFuchsianSurfaceRep_def hg r.val).mp r.property).2.2.2.2
  have hrep : ∀ {x : Orientable g 0} (hxγ : IsHyperbolic (basepointRep hg x))
      (hxρ : IsHyperbolic (r.val x)), F (repellingFixedPoint hxγ) = repellingFixedPoint hxρ ∧
        F (attractingFixedPoint hxγ) = attractingFixedPoint hxρ := fun {x} hxγ hxρ ↦ by
    have hxγ' : IsHyperbolic ((hyperbolicSurfaceGroupMulEquiv hg).symm x : PSL(2, ℝ)) := by
      simpa [basepointRep_apply] using hxγ
    exact ⟨by simpa [basepointRep_apply] using
        IsFuchsianSurfaceRep.boundaryMap_repellingFixedPoint hFeq hxγ' hxρ,
      by simpa [basepointRep_apply] using
        IsFuchsianSurfaceRep.boundaryMap_attractingFixedPoint hFeq hxγ' hxρ⟩
  obtain ⟨hrep₁, hatt₁⟩ := hrep hγ₁ hρ₁
  obtain ⟨hrep₂, _⟩ := hrep hγ₂ hρ₂
  let H : OnePoint ℝ ≃ₜ OnePoint ℝ :=
    (pslOnePointHomeomorph σ₀).trans (F.trans (pslOnePointHomeomorph σ₁).symm)
  have hH_orient : IsOrientationPreservingBoundary H :=
    isOrientationPreservingBoundary_trans (isOrientationPreservingBoundary_psl σ₀)
      (isOrientationPreservingBoundary_trans hForient
        (isOrientationPreservingBoundary_symm (isOrientationPreservingBoundary_psl σ₁)))
  have hH0 : H ((0 : ℝ) : OnePoint ℝ) = ((0 : ℝ) : OnePoint ℝ) := by
    simp only [H, Homeomorph.trans_apply, pslOnePointHomeomorph_apply, hσ00, hrep₁, ← hσ10]
    rw [← pslOnePointHomeomorph_apply σ₁]
    exact (pslOnePointHomeomorph σ₁).symm_apply_apply ((0 : ℝ) : OnePoint ℝ)
  have hHinf : H ∞ = ∞ := by
    simp only [H, Homeomorph.trans_apply, pslOnePointHomeomorph_apply, hσ0i, hatt₁, ← hσ1i]
    rw [← pslOnePointHomeomorph_apply σ₁]
    exact (pslOnePointHomeomorph σ₁).symm_apply_apply (∞ : OnePoint ℝ)
  have hHtan : H ((Real.tan φ₀ : ℝ) : OnePoint ℝ) = ((Real.tan φ₁ : ℝ) : OnePoint ℝ) := by
    have h0' : σ₀ • ((Real.tan φ₀ : ℝ) : OnePoint ℝ) = repellingFixedPoint hγ₂ := by
      rw [← rotation_smul_zero_eq_tan hsin₀, ← mul_smul]; exact hσ0r0
    have h1' : σ₁ • ((Real.tan φ₁ : ℝ) : OnePoint ℝ) = repellingFixedPoint hρ₂ := by
      rw [← rotation_smul_zero_eq_tan hsin₁, ← mul_smul]; exact hσ1r0
    simp only [H, Homeomorph.trans_apply, pslOnePointHomeomorph_apply, h0', hrep₂, ← h1']
    rw [← pslOnePointHomeomorph_apply σ₁]
    exact (pslOnePointHomeomorph σ₁).symm_apply_apply ((Real.tan φ₁ : ℝ) : OnePoint ℝ)
  have htan_iff := onePoint_homeomorph_pos_iff_of_fix_zero_infty hH_orient hH0 hHinf hHtan
  have h1 := geodesicAxisIntersectionAngle_lt_pi_iff_tan_pos hIρ hang₁ hsin₁
  have h0 := geodesicAxisIntersectionAngle_lt_pi_iff_tan_pos hIγ hang₀ hsin₀
  rw [angleFn_mk, h1, h0, htan_iff]

/-- **Orientation preservation of oriented intersection angle**: for any intersecting elements
`a₁, a₂`, whether the oriented intersection angle `angleFn X a₁ a₂` is `< π` (versus `> π`) is
constant across `TeichmullerSpace hg` and agrees with `basepoint hg`. -/
theorem angleFn_lt_pi_iff_basepoint {g : ℕ} {hg : 2 ≤ g} (X : TeichmullerSpace hg)
    {a₁ a₂ : Orientable g 0} (h : axesIntersect X a₁ a₂) :
    angleFn X a₁ a₂ < π ↔ angleFn (basepoint hg) a₁ a₂ < π :=
  (angleFn_lt_pi_iff_basepointRep X h).trans
    (angleFn_lt_pi_iff_basepointRep (basepoint hg)
      ((axesIntersect_iff_const X (basepoint hg) a₁ a₂).mp h)).symm

/-- Exact formula expressing the oriented intersection angle `angleFn` in terms of the unoriented
angle `unorientedAngleFn` and the basepoint orientation dichotomy. -/
theorem angleFn_eq_ite_unorientedAngleFn {g : ℕ} {hg : 2 ≤ g} (X : TeichmullerSpace hg)
    {a₁ a₂ : Orientable g 0} (h : axesIntersect X a₁ a₂) :
    angleFn X a₁ a₂ =
      if angleFn (basepoint hg) a₁ a₂ < π then unorientedAngleFn X a₁ a₂
      else 2 * π - unorientedAngleFn X a₁ a₂ := by
  have hiff := angleFn_lt_pi_iff_basepoint X h
  have hlt := angleFn_lt_pi_iff h
  rcases unorientedAngleFn_eq_angleFn_or_two_pi_sub h with heq | heq
  · have hpi : angleFn X a₁ a₂ < π := hlt.mpr heq
    rw [ite_eq_left (hiff.mp hpi), heq]
  · have hu := unorientedAngleFn_mem_Ioo h
    have hnpi : ¬ angleFn X a₁ a₂ < π := by linarith [hu.2]
    rw [ite_eq_right (mt hiff.mpr hnpi)]
    linarith

/-- Continuity of the oriented intersection angle `angleFn · a₁ a₂` on `TeichmullerSpace hg`. -/
theorem continuous_angleFn {g : ℕ} (hg : 2 ≤ g) (a₁ a₂ : Orientable g 0) :
    Continuous (fun X : TeichmullerSpace hg ↦ angleFn X a₁ a₂) := by
  by_cases hbase : axesIntersect (basepoint hg) a₁ a₂
  · by_cases hlt : angleFn (basepoint hg) a₁ a₂ < π
    · have hrew : (fun X : TeichmullerSpace hg ↦ angleFn X a₁ a₂) =
          fun X ↦ unorientedAngleFn X a₁ a₂ := funext fun X ↦ by
        have hX := (axesIntersect_iff_const X (basepoint hg) a₁ a₂).mpr hbase
        rw [angleFn_eq_ite_unorientedAngleFn X hX, ite_eq_left hlt]
      rw [hrew]
      exact continuous_unorientedAngleFn hg a₁ a₂
    · have hrew : (fun X : TeichmullerSpace hg ↦ angleFn X a₁ a₂) =
          fun X ↦ 2 * π - unorientedAngleFn X a₁ a₂ := funext fun X ↦ by
        have hX := (axesIntersect_iff_const X (basepoint hg) a₁ a₂).mpr hbase
        rw [angleFn_eq_ite_unorientedAngleFn X hX, ite_eq_right hlt]
      rw [hrew]
      exact continuous_const.sub (continuous_unorientedAngleFn hg a₁ a₂)
  · have hrew : (fun X : TeichmullerSpace hg ↦ angleFn X a₁ a₂) = fun _ ↦ 0 := funext fun X ↦
      angleFn_eq_zero_of_not ((axesIntersect_iff_const X (basepoint hg) a₁ a₂).not.mpr hbase)
    rw [hrew]
    exact continuous_const

/-- A **simple multicurve** of cardinality `m` on a closed orientable surface of genus `g ≥ 2` is
a family `c : Fin m → Orientable g 0` of primitive simple closed geodesic elements whose
lift-axis sets at `basepoint hg` are pairwise disjoint (equivalently, pairwise disjoint and
pairwise non-isotopic unoriented primitive simple closed geodesics). -/
def IsSimpleMulticurve {g : ℕ} (hg : 2 ≤ g) {m : ℕ} (c : Fin m → Orientable g 0) : Prop :=
  (∀ i, IsSimpleElt hg (c i) ∧ ¬ TauCeti.IsProperPower (c i)) ∧
    Pairwise fun i j ↦
      Disjoint (liftAxesSet ⟨basepointRep hg, isFuchsianSurfaceRep_basepoint hg⟩ (c i))
        (liftAxesSet ⟨basepointRep hg, isFuchsianSurfaceRep_basepoint hg⟩ (c j))

/-- Definitional unfolding of `IsSimpleMulticurve`. -/
theorem isSimpleMulticurve_def {g : ℕ} (hg : 2 ≤ g) {m : ℕ} (c : Fin m → Orientable g 0) :
    IsSimpleMulticurve hg c ↔
      (∀ i, IsSimpleElt hg (c i) ∧ ¬ TauCeti.IsProperPower (c i)) ∧
        Pairwise fun i j ↦
          Disjoint (liftAxesSet ⟨basepointRep hg, isFuchsianSurfaceRep_basepoint hg⟩ (c i))
            (liftAxesSet ⟨basepointRep hg, isFuchsianSurfaceRep_basepoint hg⟩ (c j)) := Iff.rfl

/-- Base case (`m = 0`): the empty family `Fin 0 → Orientable g 0` is a simple multicurve. -/
theorem isSimpleMulticurve_empty {g : ℕ} (hg : 2 ≤ g) (c : Fin 0 → Orientable g 0) :
    IsSimpleMulticurve hg c :=
  ⟨fun i ↦ i.elim0, fun i ↦ i.elim0⟩

/-- Base case (`m = 1`): any single primitive simple closed geodesic element forms a simple
multicurve of cardinality `1`. -/
theorem isSimpleMulticurve_singleton {g : ℕ} (hg : 2 ≤ g) {u : Orientable g 0}
    (hu : IsSimpleElt hg u) (hp : ¬ TauCeti.IsProperPower u) :
    IsSimpleMulticurve hg (fun _ : Fin 1 ↦ u) :=
  ⟨fun _ ↦ ⟨hu, hp⟩, fun i j hij ↦ (hij (Subsingleton.elim i j)).elim⟩

private lemma pow_smul_eq_of_smul_eq {G M : Type*} [Group G] [MulAction G M]
    {g : G} {x : M} (h : g • x = x) (k : ℕ) : (g ^ k) • x = x := by
  induction k with
  | zero => simp
  | succ m ih => rw [pow_succ', mul_smul, ih, h]

private lemma range_geodesicLine_hyperbolicAxis_pow {g g' : PSL(2, ℝ)} (hg : IsHyperbolic g)
    {k : ℕ} (heq : g ^ k = g') (hg' : IsHyperbolic g') :
    Set.range (geodesicLine (hyperbolicAxis hg')) =
      Set.range (geodesicLine (hyperbolicAxis hg)) := by
  subst heq
  exact (range_geodesicLine_eq_hyperbolicAxis_of_smul_range_eq hg'
    (pow_smul_eq_of_smul_eq (smul_range_geodesicLine_hyperbolicAxis hg) k)).symm

/-- Maximal case (`m = 3g - 3`): the standard pants-decomposition cuffs `standardCuff hg` form a
simple multicurve of cardinality `3 * g - 3`. -/
theorem isSimpleMulticurve_standardCuff {g : ℕ} (hg : 2 ≤ g) :
    IsSimpleMulticurve hg (fun i : Fin (3 * g - 3) ↦
      hyperbolicSurfaceGroupMulEquiv hg (standardCuff hg i)) := by
  refine ⟨fun i ↦ ⟨isSimpleElt_standardCuff hg i, fun hp ↦ ?_⟩, fun i j hij ↦ ?_⟩
  · obtain ⟨w, k, hk, hwk⟩ := TauCeti.isProperPower_iff.mp hp
    let γ : hyperbolicSurfaceGroup hg := (hyperbolicSurfaceGroupMulEquiv hg).symm w
    have hγk : standardCuff hg i = γ ^ k :=
      (hyperbolicSurfaceGroupMulEquiv hg).injective (by simpa [γ, map_pow] using hwk)
    have hγne : γ ≠ 1 := fun h1 ↦ (isSimpleElt_standardCuff hg i).ne_one (by
      rw [hγk, h1, one_pow, map_one])
    have hγhyp := isHyperbolic_hyperbolicSurfaceGroup hg hγne
    have hcuff_hyp := standardCuff_isHyperbolic hg i
    have hpow_coe : ((γ : PSL(2, ℝ)) ^ k) = (standardCuff hg i : PSL(2, ℝ)) := by
      rw [hγk, Subgroup.coe_pow]
    have hax_eq := range_geodesicLine_hyperbolicAxis_pow hγhyp hpow_coe hcuff_hyp
    have hinter : (Set.range (geodesicLine (((1 : hyperbolicSurfaceGroup hg) : PSL(2, ℝ)) *
          hyperbolicAxis hcuff_hyp)) ∩
        Set.range (geodesicLine ((γ : PSL(2, ℝ)) * hyperbolicAxis hcuff_hyp))).Nonempty := by
      refine ⟨geodesicLine (hyperbolicAxis hcuff_hyp) 0, ⟨0, by simp⟩, ?_⟩
      have hmem : geodesicLine (hyperbolicAxis hcuff_hyp) 0 ∈
          (γ : PSL(2, ℝ)) • Set.range (geodesicLine (hyperbolicAxis hcuff_hyp)) := by
        rw [hax_eq, smul_range_geodesicLine_hyperbolicAxis hγhyp, ← hax_eq]; exact ⟨0, rfl⟩
      rcases hmem with ⟨_, ⟨t, rfl⟩, ht⟩; exact ⟨t, by rw [← smul_geodesicLine]; exact ht⟩
    obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp
      (by simpa using ((standardCuff_axis_inter_iff hg i i 1 γ).mp hinter).2)
    have hzp_eq : (standardCuff hg i : PSL(2, ℝ)) ^ (m * (k : ℤ) - 1) = 1 := by
      have h1 : standardCuff hg i ^ (m * (k : ℤ)) = standardCuff hg i ^ (1 : ℤ) := by
        rw [zpow_mul, hm, zpow_natCast, ← hγk, zpow_one]
      have h2 : standardCuff hg i ^ (m * (k : ℤ) - 1) = 1 := by
        rw [sub_eq_add_neg, zpow_add, h1, zpow_one, zpow_neg_one, mul_inv_cancel]
      simpa [Subgroup.coe_zpow] using congrArg Subtype.val h2
    have hmk1 : m * (k : ℤ) = 1 :=
      sub_eq_zero.mp ((zpow_eq_one_iff_of_isHyperbolic hcuff_hyp _).mp hzp_eq)
    have hdvd : (k : ℤ) ∣ 1 := ⟨m, by rw [mul_comm]; exact hmk1.symm⟩
    have hk1 : k = 1 := by simpa using Nat.eq_one_of_dvd_one (Int.natAbs_dvd_natAbs.mpr hdvd)
    omega
  · dsimp only; rw [Set.disjoint_left]; intro z hzi hzj
    have hconv : ∀ (idx : Fin (3 * g - 3)),
        z ∈ liftAxesSet ⟨basepointRep hg, isFuchsianSurfaceRep_basepoint hg⟩
          (hyperbolicSurfaceGroupMulEquiv hg (standardCuff hg idx)) →
        ∃ γ : hyperbolicSurfaceGroup hg,
          z ∈ Set.range (geodesicLine ((γ : PSL(2, ℝ)) *
            hyperbolicAxis (standardCuff_isHyperbolic hg idx))) := by
      intro idx hz; rcases mem_liftAxesSet_iff.mp hz with ⟨_, c, _, ⟨t, rfl⟩, rfl⟩
      refine ⟨(hyperbolicSurfaceGroupMulEquiv hg).symm c, t, ?_⟩
      rw [← smul_geodesicLine]
      have hsi : basepointRep hg (hyperbolicSurfaceGroupMulEquiv hg (standardCuff hg idx)) =
          (standardCuff hg idx : PSL(2, ℝ)) := by simp [basepointRep_apply]
      change _ • geodesicLine (hyperbolicAxis (standardCuff_isHyperbolic hg idx)) t =
        basepointRep hg c • geodesicLine (hyperbolicAxis _) t
      rw [basepointRep_apply hg c]; congr 3; exact hsi.symm
    obtain ⟨γi, hci'⟩ := hconv i hzi; obtain ⟨γj, hcj'⟩ := hconv j hzj
    exact hij ((standardCuff_axis_inter_iff hg i j γi γj).mp ⟨z, hci', hcj'⟩).1

/-- Power homogeneity of the geodesic length function: `lengthFn X (u ^ k) = k * lengthFn X u`. -/
theorem lengthFn_pow {g : ℕ} {hg : 2 ≤ g} (X : TeichmullerSpace hg)
    (u : Orientable g 0) (k : ℕ) :
    lengthFn X (u ^ k) = (k : ℝ) * lengthFn X u := by
  induction X using ind with | _ r =>
    rw [lengthFn_mk_eq_pslTranslationLength, lengthFn_mk_eq_pslTranslationLength, map_pow,
      Matrix.ProjectiveSpecialLinearGroup.translationLength_pow]

/-- **Primitive power factorization in closed surface groups**: every nontrivial element
`a : Orientable g 0` (`g ≥ 2`) factors as `a = u ^ k` with `1 ≤ k` and `u` primitive
(`¬ TauCeti.IsProperPower u`); moreover, if `a` is simple then `u` is simple. -/
theorem exists_primitive_pow_eq {g : ℕ} (hg : 2 ≤ g) {a : Orientable g 0} (ha : a ≠ 1) :
    ∃ (u : Orientable g 0) (k : ℕ), 1 ≤ k ∧ ¬ TauCeti.IsProperPower u ∧ a = u ^ k ∧
      (IsSimpleElt hg a → IsSimpleElt hg u) := by
  let r : { ρ : Orientable g 0 →* PSL(2, ℝ) // IsFuchsianSurfaceRep hg ρ } :=
    ⟨basepointRep hg, isFuchsianSurfaceRep_basepoint hg⟩
  have hha := r.property.isHyperbolic_of_ne_one ha; let ξ₀ : OnePoint ℝ := attractingFixedPoint hha
  let H : Subgroup PSL(2, ℝ) :=
    { carrier := {x ∈ r.val.range | x • ξ₀ = ξ₀}
      mul_mem' := fun ⟨hm1, hs1⟩ ⟨hm2, hs2⟩ ↦
        ⟨r.val.range.mul_mem hm1 hm2, by rw [mul_smul, hs2, hs1]⟩
      one_mem' := ⟨r.val.range.one_mem, one_smul _ _⟩
      inv_mem' := fun ⟨hm, hs⟩ ↦ ⟨r.val.range.inv_mem hm, by rw [inv_smul_eq_iff, hs]⟩ }
  have hH_disc : DiscreteTopology H := by
    have : DiscreteTopology r.val.range := ((isFuchsianSurfaceRep_def hg r.val).mp r.property).1
    exact DiscreteTopology.of_subset (inferInstance : DiscreteTopology r.val.range)
      (show (H : Set PSL(2, ℝ)) ⊆ (r.val.range : Set PSL(2, ℝ)) from fun _ h ↦ h.1)
  have hcyc : IsCyclic H := isCyclic_of_discrete_smul_onePoint_eq_self H fun x hx ↦ hx.2
  obtain ⟨gen, hgen⟩ := hcyc.exists_generator; obtain ⟨⟨u_pre, hu_pre⟩, -⟩ := gen.property
  have hinj : Function.Injective r.val := ((isFuchsianSurfaceRep_def hg r.val).mp r.property).2.1
  obtain ⟨ma, hma⟩ := hgen ⟨r.val a, ⟨a, rfl⟩, smul_attractingFixedPoint hha⟩
  have hpa : u_pre ^ ma = a :=
    hinj (by simpa [hu_pre, Subgroup.coe_zpow] using congrArg Subtype.val hma)
  have hma_ne : ma ≠ 0 := fun h0 ↦ ha (by rw [← hpa, h0, zpow_zero])
  let u : Orientable g 0 := if 0 ≤ ma then u_pre else u_pre⁻¹; let k : ℕ := ma.natAbs
  have hk_pos : 1 ≤ k := Nat.succ_le_of_lt (Int.natAbs_pos.mpr hma_ne)
  have hau : a = u ^ k := by
    rw [← hpa]; by_cases hpos : 0 ≤ ma
    · simp only [u, k, hpos, ↓reduceIte]; rw [← zpow_natCast, Int.natAbs_of_nonneg hpos]
    · simp only [u, k, hpos, ↓reduceIte]
      rw [inv_pow, ← zpow_natCast, ← zpow_neg,
        Int.ofNat_natAbs_of_nonpos (Int.lt_of_not_ge hpos).le, neg_neg]
  have hu_ne : u ≠ 1 := fun h1 ↦ ha (by rw [hau, h1, one_pow])
  have hupre_ne : u_pre ≠ 1 := fun h1 ↦ ha (by rw [← hpa, h1, one_zpow])
  have hhu := r.property.isHyperbolic_of_ne_one hu_ne
  have hupre_hyp := r.property.isHyperbolic_of_ne_one hupre_ne
  have hax_au := range_geodesicLine_hyperbolicAxis_pow hhu
    (show (r.val u) ^ k = r.val a by rw [← map_pow, ← hau]) hha
  have hu_prim : ¬ TauCeti.IsProperPower u := fun hp ↦ by
    obtain ⟨w, d, hd, hwd⟩ := TauCeti.isProperPower_iff.mp hp
    have hw_ne : w ≠ 1 := fun h1 ↦ hu_ne (by rw [hwd, h1, one_pow])
    have hhw := r.property.isHyperbolic_of_ne_one hw_ne
    have hwd_fix : r.val w • ξ₀ = ξ₀ := by
      have ha_eq : r.val a = (r.val w) ^ (d * k) := by rw [hau, hwd, ← pow_mul, map_pow]
      have ha_r := ha_eq.symm ▸ pow_smul_eq_of_smul_eq (smul_repellingFixedPoint hhw) (d * k)
      have ha_a := ha_eq.symm ▸ pow_smul_eq_of_smul_eq (smul_attractingFixedPoint hhw) (d * k)
      rcases (smul_eq_self_iff_of_isHyperbolic hha _).mp ha_r with h1 | h1 <;>
        rcases (smul_eq_self_iff_of_isHyperbolic hha _).mp ha_a with h2 | h2
      · exact (attractingFixedPoint_ne_repellingFixedPoint hhw (h2.trans h1.symm)).elim
      · change r.val w • attractingFixedPoint hha = attractingFixedPoint hha
        rw [← h2]; exact smul_attractingFixedPoint hhw
      · change r.val w • attractingFixedPoint hha = attractingFixedPoint hha
        rw [← h1]; exact smul_repellingFixedPoint hhw
      · exact (attractingFixedPoint_ne_repellingFixedPoint hhw (h2.trans h1.symm)).elim
    obtain ⟨q, hq⟩ := hgen ⟨r.val w, ⟨w, rfl⟩, hwd_fix⟩
    have hpw : u_pre ^ q = w :=
      hinj (by simpa [hu_pre, Subgroup.coe_zpow] using congrArg Subtype.val hq)
    let s : ℤ := if 0 ≤ ma then 1 else -1
    have h1 : u_pre ^ (q * (d : ℤ)) = u_pre ^ s := by
      rw [zpow_mul, hpw, zpow_natCast, ← hwd]; by_cases hpos : 0 ≤ ma <;> simp [u, s, hpos]
    have hdiff : (r.val u_pre) ^ (q * (d : ℤ) - s) = 1 := by
      have h2 : u_pre ^ (q * (d : ℤ) - s) = 1 := by
        rw [sub_eq_add_neg, zpow_add, h1, zpow_neg, mul_inv_cancel]
      simpa [map_zpow] using congrArg r.val h2
    have hqd_abs : (q * (d : ℤ)).natAbs = 1 := by
      rw [sub_eq_zero.mp ((zpow_eq_one_iff_of_isHyperbolic hupre_hyp _).mp hdiff)]
      by_cases hpos : 0 ≤ ma <;> simp [s, hpos]
    rw [Int.natAbs_mul, Int.natAbs_natCast] at hqd_abs
    have hd1 : d = 1 := Nat.eq_one_of_dvd_one ⟨q.natAbs, by rw [mul_comm]; exact hqd_abs.symm⟩
    omega
  refine ⟨u, k, hk_pos, hu_prim, hau, fun hsimp ↦ ?_⟩
  rcases (isSimpleElt_def hg a).mp hsimp with ⟨_, hax_s⟩
  refine (isSimpleElt_def hg u).mpr ⟨hu_ne, ?_⟩; rw [UpperHalfPlane.isSimpleAxis_iff] at hax_s ⊢
  have hcast : ∀ {x : Orientable g 0} (hx : x ≠ 1),
      Set.range (geodesicLine (hyperbolicAxis (isHyperbolic_hyperbolicSurfaceGroup hg
        ((map_ne_one_iff _ (hyperbolicSurfaceGroupMulEquiv hg).symm.injective).mpr hx)))) =
      Set.range (geodesicLine (hyperbolicAxis (r.property.isHyperbolic_of_ne_one hx))) :=
          fun {x} hx ↦ by
    congr 3; exact (basepointRep_apply hg x).symm
  rw [hcast hu_ne, ← hax_au, ← hcast ha]; exact hax_s

/-- Hypothesis sharpness: the trivial element `1` does not form a simple multicurve. -/
theorem not_isSimpleMulticurve_singleton_one {g : ℕ} (hg : 2 ≤ g) :
    ¬ IsSimpleMulticurve hg (fun _ : Fin 1 ↦ (1 : Orientable g 0)) :=
  fun h ↦ not_isSimpleElt_one hg (h.1 ⟨0, by omega⟩).1

/-- Hypothesis sharpness: duplicating a standard cuff violates pairwise disjointness of
lift-axis sets, so it is not a simple multicurve. -/
theorem not_isSimpleMulticurve_duplicate_standardCuff {g : ℕ} (hg : 2 ≤ g) :
    ¬ IsSimpleMulticurve hg
      (fun _ : Fin 2 ↦ hyperbolicSurfaceGroupMulEquiv hg (standardCuff hg ⟨0, by omega⟩)) := by
  intro h; have hdisj := h.2 (show (0 : Fin 2) ≠ 1 by decide)
  have hne := (isSimpleElt_standardCuff hg ⟨0, by omega⟩).ne_one
  let r₀ : { ρ : Orientable g 0 →* PSL(2, ℝ) // IsFuchsianSurfaceRep hg ρ } :=
    ⟨basepointRep hg, isFuchsianSurfaceRep_basepoint hg⟩
  have hmem : geodesicLine (hyperbolicAxis (r₀.property.isHyperbolic_of_ne_one hne)) 0 ∈
      liftAxesSet r₀ (hyperbolicSurfaceGroupMulEquiv hg (standardCuff hg ⟨0, by omega⟩)) := by
    refine mem_liftAxesSet_iff.mpr ⟨hne, 1, ?_⟩; rw [map_one, one_smul]; exact ⟨0, rfl⟩
  exact Set.disjoint_left.mp hdisj hmem hmem

/-- Hypothesis sharpness for `wolpert_abikoff_fenchelNielsen_multicurve`: no homeomorphism
`Phi : TeichmullerSpace hg ≃ₜ fnDomain g` can record the length of the trivial element `1` in its
first coordinate. -/
theorem not_exists_fnHomeomorph_length_one {g : ℕ} (hg : 2 ≤ g) :
    ¬ ∃ Phi : TeichmullerSpace hg ≃ₜ fnDomain g, ∀ X : TeichmullerSpace hg,
      ((Phi X : EuclideanSpace ℝ (Fin (6 * g - 6))) ⟨0, by omega⟩) = lengthFn X 1 := by
  rintro ⟨Phi, hlen⟩
  have hpos : 0 < (Phi (basepoint hg) : EuclideanSpace ℝ (Fin (6 * g - 6))) ⟨0, by omega⟩ :=
    (Phi (basepoint hg)).property ⟨0, by omega⟩
  rw [hlen (basepoint hg), lengthFn_one] at hpos; exact lt_irrefl 0 hpos

/-- Hypothesis sharpness for `wolpert_abikoff_fenchelNielsen_multicurve`: for any nontrivial
non-simple element `a`, no homeomorphism `Phi : TeichmullerSpace hg ≃ₜ fnDomain g` can record
`lengthFn · a` in its first coordinate (by the universal collar lower bound `2 * arsinh 1`). -/
theorem not_exists_fnHomeomorph_length_of_not_isSimpleElt {g : ℕ} (hg : 2 ≤ g)
    {a : Orientable g 0} (ha : a ≠ 1) (hnots : ¬ IsSimpleElt hg a) :
    ¬ ∃ Phi : TeichmullerSpace hg ≃ₜ fnDomain g, ∀ X : TeichmullerSpace hg,
      ((Phi X : EuclideanSpace ℝ (Fin (6 * g - 6))) ⟨0, by omega⟩) = lengthFn X a := by
  rintro ⟨Phi, hlen⟩
  have harsinh_pos : 0 < Real.arsinh (1 : ℝ) := Real.arsinh_pos_iff.mpr zero_lt_one
  let x : EuclideanSpace ℝ (Fin (6 * g - 6)) :=
    (WithLp.equiv 2 (Fin (6 * g - 6) → ℝ)).symm (fun _ ↦ Real.arsinh 1)
  have hx : x ∈ fnDomain g := fun _ ↦ harsinh_pos
  have h0 := hlen (Phi.symm ⟨x, hx⟩); rw [Phi.apply_symm_apply] at h0
  have hbound := two_mul_arsinh_one_le_lengthFn_of_not_isSimpleElt ha hnots (Phi.symm ⟨x, hx⟩)
  have hx0 : ((x : EuclideanSpace ℝ (Fin (6 * g - 6))) ⟨0, by omega⟩) = Real.arsinh 1 := rfl
  linarith

/-- Hypothesis sharpness for `wolpert_abikoff_fenchelNielsen_multicurve`: no homeomorphism
`Phi : TeichmullerSpace hg ≃ₜ fnDomain g` can record the same cuff in two distinct coordinates. -/
theorem not_exists_fnHomeomorph_length_duplicate_standardCuff {g : ℕ} (hg : 2 ≤ g) :
    ¬ ∃ Phi : TeichmullerSpace hg ≃ₜ fnDomain g, ∀ (X : TeichmullerSpace hg) (i : Fin 2),
      ((Phi X : EuclideanSpace ℝ (Fin (6 * g - 6))) ⟨i.val, by omega⟩) =
        lengthFn X (hyperbolicSurfaceGroupMulEquiv hg (standardCuff hg ⟨0, by omega⟩)) := by
  rintro ⟨Phi, hlen⟩
  let x : EuclideanSpace ℝ (Fin (6 * g - 6)) :=
    (WithLp.equiv 2 (Fin (6 * g - 6) → ℝ)).symm (fun j ↦ if j.val = 0 then (1 : ℝ) else 2)
  have hx : x ∈ fnDomain g := fun i ↦ by
    change 0 < (if i.val = 0 then (1 : ℝ) else 2); split_ifs <;> norm_num
  have h0 := hlen (Phi.symm ⟨x, hx⟩) ⟨0, by omega⟩
  have h1 := hlen (Phi.symm ⟨x, hx⟩) ⟨1, by omega⟩
  rw [Phi.apply_symm_apply] at h0 h1
  have hx0 : ((x : EuclideanSpace ℝ (Fin (6 * g - 6))) ⟨0, by omega⟩) = 1 := by simp [x]
  have hx1 : ((x : EuclideanSpace ℝ (Fin (6 * g - 6))) ⟨1, by omega⟩) = 2 := by simp [x]
  linarith

/-- **Existence of intersecting simple curves** (P. Buser (1992; 2010 reprint), *Geometry and
Spectra of Compact Riemann Surfaces*, Progress in Mathematics 106, Birkhäuser Boston, Ch. 1
and Ch. 4, DOI `10.1007/978-0-8176-4992-0`; B. Farb and D. Margalit (2012), *A Primer on
Mapping Class Groups*, Princeton Mathematical Series 49, Princeton Univ. Press, Ch. 1
(Sec. 1.2), DOI `10.1515/9781400839049`): for every nontrivial element `a : Orientable g 0`
on a closed orientable surface of genus `g ≥ 2`, there exists a simple element `b` whose
hyperbolic axis at `basepoint hg` intersects the axis of `a` transversely.

Proved unconditionally under standard Lean axioms via
`SimpleCurveIntersection.exists_simpleElt_axesIntersect_of_ne_one`. -/
theorem buser_exists_simpleElt_axesIntersect_of_ne_one
    {g : ℕ} (hg : 2 ≤ g) {a : Orientable g 0} (ha : a ≠ 1) :
    ∃ b : Orientable g 0, IsSimpleElt hg b ∧ axesIntersect (basepoint hg) b a :=
  exists_simpleElt_axesIntersect_of_ne_one (basepoint hg) ha

end StandardFoundations

/-! ### 2. Peer-Reviewed Published Megatheorem -/

section Megatheorems

/-- **Wolpert–Abikoff–Buser real-analytic Fenchel–Nielsen coordinates adapted to any simple
multicurve** (S. A. Wolpert (1982), *The Fenchel–Nielsen deformation*, Ann. of Math. (2) 115(3),
501–528, DOI `10.2307/2007011`; W. Abikoff (1980), *The Real Analytic Theory of Teichmüller
Space*, Lecture Notes in Mathematics 820, Springer-Verlag, Berlin–Heidelberg, Ch. II.3,
DOI `10.1007/BFb0093614`; P. Buser (1992; 2010 reprint), *Geometry and Spectra of Compact Riemann
Surfaces*, Progress in Mathematics 106, Birkhäuser Boston, Ch. 3 (Sec. 3.1–3.3, 3.6) and Ch. 6
(Sec. 6.1–6.2), DOI `10.1007/978-0-8176-4992-0`; Y. Imayoshi and M. Taniguchi (1992), *An
Introduction to Teichmüller Spaces*, Springer-Verlag, Tokyo, Ch. 3,
DOI `10.1007/978-4-431-68174-8`; B. Farb and D. Margalit (2012), *A Primer on Mapping Class
Groups*, Princeton Mathematical Series 49, Princeton Univ. Press, Ch. 10 (Sec. 10.6, Thm. 10.6),
DOI `10.1515/9781400839049`): for every closed orientable surface of genus `g ≥ 2` and every
simple multicurve `c : Fin m → Orientable g 0` with `m ≤ 3 * g - 3`, extending `c` to a pants
decomposition yields a global homeomorphism `Phi : TeichmullerSpace hg ≃ₜ fnDomain g` whose first
`m` coordinates record the hyperbolic geodesic lengths `lengthFn X (c i)` and in which every
squared trace function `traceSq · a` is real-analytic on `fnDomain g`. -/
megatheorem wolpert_abikoff_fenchelNielsen_multicurve {g : ℕ} (hg : 2 ≤ g)
    {m : ℕ} (hm : m ≤ 3 * g - 3) {c : Fin m → Orientable g 0} :
    IsSimpleMulticurve hg c →
    ∃ Phi : TeichmullerSpace hg ≃ₜ fnDomain g,
      (∀ (X : TeichmullerSpace hg) (i : Fin m),
        ((Phi X : EuclideanSpace ℝ (Fin (6 * g - 6))) ⟨i.val, by omega⟩) =
          lengthFn X (c i)) ∧
      (∀ a : Orientable g 0,
        AnalyticOnNhd ℝ
          (fun x : EuclideanSpace ℝ (Fin (6 * g - 6)) ↦
            (by classical exact if hx : x ∈ fnDomain g then traceSq (Phi.symm ⟨x, hx⟩) a else 0 :
              ℝ))
          (fnDomain g))

end Megatheorems

/-! ### 3. Fenchel–Nielsen Chart, Measure, Analyticity & Length Characterization -/

section Corollaries

/-- **Wolpert–Abikoff–Buser real-analytic Fenchel–Nielsen coordinates** (S. A. Wolpert (1982),
*The Fenchel–Nielsen deformation*, Ann. of Math. (2) 115(3), 501–528, DOI `10.2307/2007011`;
W. Abikoff (1980), *The Real Analytic Theory of Teichmüller Space*, Lecture Notes in Mathematics
820, Springer, Ch. II.3, DOI `10.1007/BFb0093614`; P. Buser (1992; 2010 reprint), *Geometry and
Spectra of Compact Riemann Surfaces*, Progress in Mathematics 106, Birkhäuser Boston, Ch. 6
(Sec. 6.1–6.2), DOI `10.1007/978-0-8176-4992-0`; B. Farb and D. Margalit (2012), *A Primer on
Mapping Class Groups*, Princeton Mathematical Series 49, Princeton Univ. Press, Ch. 10
(Sec. 10.6, Thm. 10.6), DOI `10.1515/9781400839049`): for every genus `g ≥ 2`, there is a
homeomorphism `Phi : TeichmullerSpace hg ≃ₜ fnDomain g` whose first `3 * g - 3` coordinates
record the hyperbolic lengths of the standard cuffs `standardCuff hg i` and in which every
squared trace function `traceSq · a` is real-analytic on `fnDomain g`. -/
@[megatheorem_corollary]
theorem wolpert_fenchelNielsenHomeomorph {g : ℕ} (hg : 2 ≤ g) :
    ∃ Phi : TeichmullerSpace hg ≃ₜ fnDomain g,
      (∀ (X : TeichmullerSpace hg) (i : Fin (3 * g - 3)),
        ((Phi X : EuclideanSpace ℝ (Fin (6 * g - 6))) ⟨i.val, by omega⟩) =
          lengthFn X (hyperbolicSurfaceGroupMulEquiv hg (standardCuff hg i))) ∧
      (∀ a : Orientable g 0,
        AnalyticOnNhd ℝ
          (fun x : EuclideanSpace ℝ (Fin (6 * g - 6)) ↦
            (by classical exact if hx : x ∈ fnDomain g then traceSq (Phi.symm ⟨x, hx⟩) a else 0 :
              ℝ))
          (fnDomain g)) :=
  wolpert_abikoff_fenchelNielsen_multicurve hg le_rfl (isSimpleMulticurve_standardCuff hg)

/-- **Simple-curve length realization** (W. Abikoff (1980), *The Real Analytic Theory of
Teichmüller Space*, Lecture Notes in Mathematics 820, Springer, Ch. II.3,
DOI `10.1007/BFb0093614`; P. Buser (1992; 2010 reprint), *Geometry and Spectra of Compact
Riemann Surfaces*, Progress in Mathematics 106, Birkhäuser Boston, Ch. 3 (Sec. 3.1–3.3, 3.6)
and Ch. 6 (Sec. 6.2), DOI `10.1007/978-0-8176-4992-0`; Y. Imayoshi and M. Taniguchi (1992),
*An Introduction to Teichmüller Spaces*, Springer, Ch. 3, DOI `10.1007/978-4-431-68174-8`;
B. Farb and D. Margalit (2012), *A Primer on Mapping Class Groups*, Princeton Mathematical
Series 49, Princeton Univ. Press, Ch. 10 (Sec. 10.6, Thm. 10.6), DOI `10.1515/9781400839049`):
for every simple closed geodesic element `a : Orientable g 0` (`IsSimpleElt hg a`) on a closed
orientable surface of genus `g ≥ 2` and every `len > 0`, there exists a marked hyperbolic
surface `X : TeichmullerSpace hg` with `lengthFn X a = len`. -/
@[megatheorem_corollary]
theorem abikoff_exists_teichmuller_lengthFn_eq_of_isSimpleElt
    {g : ℕ} (hg : 2 ≤ g) {a : Orientable g 0} (ha : IsSimpleElt hg a)
    {len : ℝ} (hlen : 0 < len) :
    ∃ X : TeichmullerSpace hg, lengthFn X a = len := by
  obtain ⟨u, k, hk, hu_prim, rfl, hsimp⟩ := exists_primitive_pow_eq hg ha.ne_one
  have hu_simple : IsSimpleElt hg u := hsimp ha
  obtain ⟨Phi, hlen_coord, -⟩ := wolpert_abikoff_fenchelNielsen_multicurve hg
    (by omega : 1 ≤ 3 * g - 3) (isSimpleMulticurve_singleton hg hu_simple hu_prim)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  let x : EuclideanSpace ℝ (Fin (6 * g - 6)) :=
    (WithLp.equiv 2 (Fin (6 * g - 6) → ℝ)).symm
      (fun j ↦ if j.val = 0 then len / (k : ℝ) else 1)
  have hx : x ∈ fnDomain g := fun i ↦ by
    change (if i.val = 0 then len / (k : ℝ) else 1) > 0
    by_cases h0 : i.val = 0 <;> simp [h0, div_pos hlen hk_pos]
  refine ⟨Phi.symm ⟨x, hx⟩, ?_⟩
  have h0 := hlen_coord (Phi.symm ⟨x, hx⟩) ⟨0, by omega⟩
  rw [Phi.apply_symm_apply] at h0; rw [lengthFn_pow, ← h0]
  have hx0 : ((x : EuclideanSpace ℝ (Fin (6 * g - 6))) ⟨0, by omega⟩) = len / (k : ℝ) := by simp [x]
  rw [hx0, mul_div_cancel₀ len hk_pos.ne']

/-- Global Fenchel–Nielsen homeomorphism chart `TeichmullerSpace hg ≃ₜ fnDomain g`. -/
@[megatheorem_corollary]
def fnChart {g : ℕ} (hg : 2 ≤ g) : TeichmullerSpace hg ≃ₜ fnDomain g :=
  Classical.choose (wolpert_fenchelNielsenHomeomorph hg)

/-- Definitional unfolding of `fnChart`. -/
@[megatheorem_corollary]
theorem fnChart_def {g : ℕ} (hg : 2 ≤ g) :
    fnChart hg = Classical.choose (wolpert_fenchelNielsenHomeomorph hg) := by rfl

/-- The first `3g - 3` Fenchel–Nielsen coordinates of `X` record the standard cuff lengths. -/
@[megatheorem_corollary]
theorem fnChart_length_cuff {g : ℕ} (hg : 2 ≤ g) (X : TeichmullerSpace hg)
    (i : Fin (3 * g - 3)) :
    ((fnChart hg X : EuclideanSpace ℝ (Fin (6 * g - 6))) ⟨i.val, by omega⟩) =
      lengthFn X (hyperbolicSurfaceGroupMulEquiv hg (standardCuff hg i)) := by
  exact (Classical.choose_spec (wolpert_fenchelNielsenHomeomorph hg)).1 X i

/-- Squared trace `traceSq · a` is real-analytic in Fenchel–Nielsen coordinates on `fnDomain g`. -/
@[megatheorem_corollary]
theorem analyticOnNhd_traceSq_fnChart {g : ℕ} (hg : 2 ≤ g) (a : Orientable g 0) :
    AnalyticOnNhd ℝ
      (fun x : EuclideanSpace ℝ (Fin (6 * g - 6)) ↦
        (by classical exact
          if hx : x ∈ fnDomain g then traceSq ((fnChart hg).symm ⟨x, hx⟩) a else 0 : ℝ))
      (fnDomain g) := by
  exact (Classical.choose_spec (wolpert_fenchelNielsenHomeomorph hg)).2 a

/-- Absolute trace `absTrace · a` is real-analytic in Fenchel–Nielsen coordinates on
`fnDomain g`. -/
@[megatheorem_corollary]
theorem analyticOnNhd_absTrace_fnChart {g : ℕ} (hg : 2 ≤ g) (a : Orientable g 0) :
    AnalyticOnNhd ℝ
      (fun x : EuclideanSpace ℝ (Fin (6 * g - 6)) ↦
        (by classical exact
          if hx : x ∈ fnDomain g then absTrace ((fnChart hg).symm ⟨x, hx⟩) a else 0 : ℝ))
      (fnDomain g) := by
  intro x hx
  let f : EuclideanSpace ℝ (Fin (6 * g - 6)) → ℝ := fun y ↦ by
    classical exact if hy : y ∈ fnDomain g then traceSq ((fnChart hg).symm ⟨y, hy⟩) a else 0
  have hf : AnalyticAt ℝ f x := analyticOnNhd_traceSq_fnChart hg a x hx
  have hpos : 0 < f x := by
    dsimp [f]; rw [dite_eq_left hx]
    linarith [four_le_traceSq ((fnChart hg).symm ⟨x, hx⟩) a]
  have hcomp : AnalyticAt ℝ (fun y ↦ Real.sqrt (f y)) x :=
    (Real.analyticAt_sqrt hpos).comp hf
  refine hcomp.congr ?_
  filter_upwards [(isOpen_fnDomain g).mem_nhds hx] with y hy
  dsimp [f]
  rw [dite_eq_left hy, dite_eq_left hy, absTrace_def]

/-- Hyperbolic translation length `lengthFn · a` for nontrivial `a ≠ 1` is real-analytic in
Fenchel–Nielsen coordinates on `fnDomain g`. -/
@[megatheorem_corollary]
theorem analyticOnNhd_lengthFn_fnChart {g : ℕ} (hg : 2 ≤ g) {a : Orientable g 0}
    (ha : a ≠ 1) :
    AnalyticOnNhd ℝ
      (fun x : EuclideanSpace ℝ (Fin (6 * g - 6)) ↦
        (by classical exact
          if hx : x ∈ fnDomain g then lengthFn ((fnChart hg).symm ⟨x, hx⟩) a else 0 : ℝ))
      (fnDomain g) := by
  intro x hx
  let f : EuclideanSpace ℝ (Fin (6 * g - 6)) → ℝ := fun y ↦ by
    classical exact if hy : y ∈ fnDomain g then absTrace ((fnChart hg).symm ⟨y, hy⟩) a else 0
  have hf : AnalyticAt ℝ f x := analyticOnNhd_absTrace_fnChart hg a x hx
  have hgt : 1 < f x / 2 := by
    dsimp [f]; rw [dite_eq_left hx]
    linarith [two_lt_absTrace ((fnChart hg).symm ⟨x, hx⟩) ha]
  let half_f : EuclideanSpace ℝ (Fin (6 * g - 6)) → ℝ := fun y ↦ f y / 2
  have harc : AnalyticAt ℝ Real.arcosh (half_f x) :=
    Real.analyticOnNhd_arcosh_Ioi _ hgt
  have hcomp : AnalyticAt ℝ (fun y ↦ 2 * Real.arcosh (half_f y)) x :=
    analyticAt_const.mul (harc.comp (hf.div_const (c := (2 : ℝ))))
  refine hcomp.congr ?_
  filter_upwards [(isOpen_fnDomain g).mem_nhds hx] with y hy
  dsimp [half_f, f]
  rw [dite_eq_left hy, dite_eq_left hy, lengthFn_def]

/-- Commutator trace `commutatorTraceFn · a₁ a₂` is real-analytic in Fenchel–Nielsen coordinates
on `fnDomain g`. -/
@[megatheorem_corollary]
theorem analyticOnNhd_commutatorTraceFn_fnChart {g : ℕ} (hg : 2 ≤ g)
    (a₁ a₂ : Orientable g 0) :
    AnalyticOnNhd ℝ
      (fun x : EuclideanSpace ℝ (Fin (6 * g - 6)) ↦
        (by classical exact
          if hx : x ∈ fnDomain g then
            commutatorTraceFn ((fnChart hg).symm ⟨x, hx⟩) a₁ a₂
          else 0 : ℝ))
      (fnDomain g) := by
  intro x hx
  let f1 := analyticOnNhd_traceSq_fnChart hg a₁ x hx
  let f2 := analyticOnNhd_traceSq_fnChart hg a₂ x hx
  let f12 := analyticOnNhd_traceSq_fnChart hg (a₁ * a₂) x hx
  let f12i := analyticOnNhd_traceSq_fnChart hg (a₁ * a₂⁻¹) x hx
  have hcomb :=
    (((((analyticAt_const (v := (2 : ℝ))).mul f1).add
        ((analyticAt_const (v := (2 : ℝ))).mul f2)).add f12).add f12i).sub
      (f1.mul f2) |>.sub (analyticAt_const (v := (4 : ℝ))) |>.div_const (c := (2 : ℝ))
  refine hcomb.congr ?_
  filter_upwards [(isOpen_fnDomain g).mem_nhds hx] with y hy
  simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, dite_eq_left hy]
  linarith [two_mul_commutatorTraceFn_eq ((fnChart hg).symm ⟨y, hy⟩) a₁ a₂]

/-- Unoriented intersection angle `unorientedAngleFn · a₁ a₂` for intersecting elements is
real-analytic in Fenchel–Nielsen coordinates on `fnDomain g`. -/
@[megatheorem_corollary]
theorem analyticOnNhd_unorientedAngleFn_fnChart {g : ℕ} (hg : 2 ≤ g)
    {a₁ a₂ : Orientable g 0} (hinter : axesIntersect (basepoint hg) a₁ a₂) :
    AnalyticOnNhd ℝ
      (fun x : EuclideanSpace ℝ (Fin (6 * g - 6)) ↦
        (by classical exact
          if hx : x ∈ fnDomain g then
            unorientedAngleFn ((fnChart hg).symm ⟨x, hx⟩) a₁ a₂
          else 0 : ℝ))
      (fnDomain g) := by
  intro x hx
  let X := (fnChart hg).symm ⟨x, hx⟩
  have hX : axesIntersect X a₁ a₂ := (axesIntersect_iff_const X (basepoint hg) a₁ a₂).mpr hinter
  have ha₁ : a₁ ≠ 1 := axesIntersect_ne_one_left hX
  have ha₂ : a₂ ≠ 1 := axesIntersect_ne_one_right hX
  let t₁ : EuclideanSpace ℝ (Fin (6 * g - 6)) → ℝ := fun y ↦ by
    classical exact if hy : y ∈ fnDomain g then traceSq ((fnChart hg).symm ⟨y, hy⟩) a₁ else 0
  let t₂ : EuclideanSpace ℝ (Fin (6 * g - 6)) → ℝ := fun y ↦ by
    classical exact if hy : y ∈ fnDomain g then traceSq ((fnChart hg).symm ⟨y, hy⟩) a₂ else 0
  let t₁₂ : EuclideanSpace ℝ (Fin (6 * g - 6)) → ℝ := fun y ↦ by
    classical exact
      if hy : y ∈ fnDomain g then traceSq ((fnChart hg).symm ⟨y, hy⟩) (a₁ * a₂) else 0
  let t₁₂i : EuclideanSpace ℝ (Fin (6 * g - 6)) → ℝ := fun y ↦ by
    classical exact
      if hy : y ∈ fnDomain g then traceSq ((fnChart hg).symm ⟨y, hy⟩) (a₁ * a₂⁻¹) else 0
  have ht₁ := analyticOnNhd_traceSq_fnChart hg a₁ x hx
  have ht₂ := analyticOnNhd_traceSq_fnChart hg a₂ x hx
  have ht₁₂ := analyticOnNhd_traceSq_fnChart hg (a₁ * a₂) x hx
  have ht₁₂i := analyticOnNhd_traceSq_fnChart hg (a₁ * a₂⁻¹) x hx
  have h4₁ : 4 < t₁ x := by dsimp [t₁]; rw [dite_eq_left hx]; exact four_lt_traceSq X ha₁
  have h4₂ : 4 < t₂ x := by dsimp [t₂]; rw [dite_eq_left hx]; exact four_lt_traceSq X ha₂
  let rad : EuclideanSpace ℝ (Fin (6 * g - 6)) → ℝ :=
    fun y ↦ t₁ y * t₂ y * (t₁ y - 4) * (t₂ y - 4)
  have hrad_pos : 0 < rad x := by dsimp [rad]; positivity
  have hden_an : AnalyticAt ℝ (fun y ↦ Real.sqrt (rad y)) x :=
    (Real.analyticAt_sqrt hrad_pos).comp
      (((ht₁.mul ht₂).mul (ht₁.sub (analyticAt_const (v := (4 : ℝ))))).mul
        (ht₂.sub (analyticAt_const (v := (4 : ℝ)))))
  have hden_ne : Real.sqrt (t₁ x * t₂ x * (t₁ x - 4) * (t₂ x - 4)) ≠ 0 :=
    (Real.sqrt_pos.mpr hrad_pos).ne'
  let q := fun y ↦ (t₁₂ y - t₁₂i y) / Real.sqrt (t₁ y * t₂ y * (t₁ y - 4) * (t₂ y - 4))
  have hq_an : AnalyticAt ℝ q x := (ht₁₂.sub ht₁₂i).div hden_an hden_ne
  have hq_eq : q x = Real.cos (unorientedAngleFn X a₁ a₂) := by
    dsimp [q, t₁, t₂, t₁₂, t₁₂i]
    rw [dite_eq_left hx, dite_eq_left hx, dite_eq_left hx, dite_eq_left hx]
    exact (cos_unorientedAngleFn_eq_traceSq_diff hX).symm
  have hmem := unorientedAngleFn_mem_Ioo hX
  have hcos_lt : Real.cos (unorientedAngleFn X a₁ a₂) < 1 := by
    simpa [Real.cos_zero] using Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
      ⟨hmem.1.le, hmem.2.le⟩ hmem.1
  have hcos_gt : -1 < Real.cos (unorientedAngleFn X a₁ a₂) := by
    simpa [Real.cos_pi] using Real.strictAntiOn_cos ⟨hmem.1.le, hmem.2.le⟩
      ⟨Real.pi_pos.le, le_rfl⟩ hmem.2
  have harc : AnalyticAt ℝ Real.arccos (q x) :=
    Real.analyticAt_arccos (by linarith [hq_eq, hcos_gt]) (by linarith [hq_eq, hcos_lt])
  refine (harc.comp hq_an).congr ?_
  filter_upwards [(isOpen_fnDomain g).mem_nhds hx] with y hy
  let Y := (fnChart hg).symm ⟨y, hy⟩
  have hY : axesIntersect Y a₁ a₂ := (axesIntersect_iff_const Y (basepoint hg) a₁ a₂).mpr hinter
  have hmemY := unorientedAngleFn_mem_Ioo hY
  have hqY : q y = Real.cos (unorientedAngleFn Y a₁ a₂) := by
    dsimp [q, t₁, t₂, t₁₂, t₁₂i]
    rw [dite_eq_left hy, dite_eq_left hy, dite_eq_left hy, dite_eq_left hy]
    exact (cos_unorientedAngleFn_eq_traceSq_diff hY).symm
  rw [Function.comp_apply, hqY, Real.arccos_cos hmemY.1.le hmemY.2.le, dite_eq_left hy]

/-- Oriented intersection angle `angleFn · a₁ a₂` for intersecting elements is real-analytic in
Fenchel–Nielsen coordinates on `fnDomain g`. -/
@[megatheorem_corollary]
theorem analyticOnNhd_angleFn_fnChart {g : ℕ} (hg : 2 ≤ g)
    {a₁ a₂ : Orientable g 0} (hinter : axesIntersect (basepoint hg) a₁ a₂) :
    AnalyticOnNhd ℝ
      (fun x : EuclideanSpace ℝ (Fin (6 * g - 6)) ↦
        (by classical exact
          (if hx : x ∈ fnDomain g then
            angleFn ((fnChart hg).symm ⟨x, hx⟩) a₁ a₂
          else 0) : ℝ))
      (fnDomain g) := by
  have hunor := analyticOnNhd_unorientedAngleFn_fnChart hg hinter
  by_cases hlt : angleFn (basepoint hg) a₁ a₂ < π
  · refine hunor.congr (isOpen_fnDomain g) fun x hx ↦ ?_
    have hX := (axesIntersect_iff_const ((fnChart hg).symm ⟨x, hx⟩) (basepoint hg) a₁ a₂).mpr
      hinter
    rw [dite_eq_left hx, dite_eq_left hx, angleFn_eq_ite_unorientedAngleFn _ hX, ite_eq_left hlt]
  · refine ((analyticOnNhd_const (v := (2 * π : ℝ))).sub hunor).congr (isOpen_fnDomain g)
      fun x hx ↦ ?_
    have hX := (axesIntersect_iff_const ((fnChart hg).symm ⟨x, hx⟩) (basepoint hg) a₁ a₂).mpr
      hinter
    rw [dite_eq_left hx, Pi.sub_apply, dite_eq_left hx,
      angleFn_eq_ite_unorientedAngleFn _ hX, ite_eq_right hlt]

/-- Canonical Fenchel–Nielsen Lebesgue measure on `TeichmullerSpace hg`, defined by pushing
forward Lebesgue measure on `fnDomain g` along `(fnChart hg).symm`. -/
@[megatheorem_corollary]
def teichmullerMeasure {g : ℕ} (hg : 2 ≤ g) : Measure (TeichmullerSpace hg) :=
  Measure.map (fnChart hg).symm
    ((volume : Measure (EuclideanSpace ℝ (Fin (6 * g - 6)))).comap Subtype.val)

/-- Definitional unfolding of `teichmullerMeasure`. -/
@[megatheorem_corollary]
theorem teichmullerMeasure_def {g : ℕ} (hg : 2 ≤ g) :
    teichmullerMeasure hg =
      Measure.map (fnChart hg).symm
        ((volume : Measure (EuclideanSpace ℝ (Fin (6 * g - 6)))).comap Subtype.val) := by rfl

/-- Evaluation of `teichmullerMeasure hg` on any subset `s : Set (TeichmullerSpace hg)`. -/
@[megatheorem_corollary]
theorem teichmullerMeasure_apply {g : ℕ} (hg : 2 ≤ g) (s : Set (TeichmullerSpace hg)) :
    teichmullerMeasure hg s =
      (volume : Measure (EuclideanSpace ℝ (Fin (6 * g - 6))))
        (Subtype.val '' ((fnChart hg).symm ⁻¹' s)) := by
  rw [teichmullerMeasure_def]
  have h1 : Measure.map (fnChart hg).symm
        ((volume : Measure (EuclideanSpace ℝ (Fin (6 * g - 6)))).comap Subtype.val) s =
      ((volume : Measure (EuclideanSpace ℝ (Fin (6 * g - 6)))).comap Subtype.val)
        ((fnChart hg).symm ⁻¹' s) :=
    (fnChart hg).symm.toMeasurableEquiv.map_apply s
  rw [h1]
  exact (MeasurableEmbedding.subtypeVal (isOpen_fnDomain g).measurableSet).comap_apply volume _

/-- Pushing forward `teichmullerMeasure hg` via `Subtype.val ∘ fnChart hg` yields Lebesgue measure
restricted to `fnDomain g`. -/
@[megatheorem_corollary]
theorem teichmullerMeasure_map_fnChart {g : ℕ} (hg : 2 ≤ g) :
    Measure.map (Subtype.val ∘ fnChart hg) (teichmullerMeasure hg) =
      (volume : Measure (EuclideanSpace ℝ (Fin (6 * g - 6)))).restrict (fnDomain g) := by
  rw [teichmullerMeasure_def]
  have hm1 : Measurable (Subtype.val : fnDomain g → EuclideanSpace ℝ (Fin (6 * g - 6))) :=
    continuous_subtypeVal.measurable
  have hm2 : Measurable (fnChart hg : TeichmullerSpace hg → fnDomain g) :=
    (fnChart hg).continuous.measurable
  have hm3 : Measurable ((fnChart hg).symm : fnDomain g → TeichmullerSpace hg) :=
    (fnChart hg).symm.continuous.measurable
  rw [← Measure.map_map hm1 hm2, Measure.map_map hm2 hm3,
    show (fnChart hg ∘ (fnChart hg).symm) = id from funext (fnChart hg).apply_symm_apply,
    Measure.map_id]
  simpa only [Subtype.range_coe_subtype, Set.ofPred_mem_eq] using
    (MeasurableEmbedding.subtypeVal (isOpen_fnDomain g).measurableSet).map_comap volume

/-- Every nonempty open subset of `TeichmullerSpace hg` has strictly positive
`teichmullerMeasure hg`. -/
@[megatheorem_corollary]
instance instIsOpenPosMeasureTeichmullerMeasure {g : ℕ} (hg : 2 ≤ g) :
    (teichmullerMeasure hg).IsOpenPosMeasure where
  open_pos U hUo hUne := by
    rw [teichmullerMeasure_apply]
    have hU' : IsOpen ((fnChart hg).symm ⁻¹' U) := hUo.preimage (fnChart hg).symm.continuous
    have hV : IsOpen (Subtype.val '' ((fnChart hg).symm ⁻¹' U)) :=
      (isOpen_fnDomain g).isOpenEmbedding_subtypeVal.isOpenMap _ hU'
    obtain ⟨X, hXU⟩ := hUne
    have hVne : (Subtype.val '' ((fnChart hg).symm ⁻¹' U)).Nonempty :=
      ⟨(fnChart hg X : EuclideanSpace ℝ (Fin (6 * g - 6))),
        ⟨fnChart hg X, by simpa using hXU, rfl⟩⟩
    exact (hV.measure_pos volume hVne).ne'

/-- `teichmullerMeasure hg` is nonzero. -/
@[megatheorem_corollary]
theorem teichmullerMeasure_ne_zero {g : ℕ} (hg : 2 ≤ g) : teichmullerMeasure hg ≠ 0 := by
  intro h0
  have hpos := isOpen_univ.measure_pos (teichmullerMeasure hg) Set.univ_nonempty
  simp [h0] at hpos

/-- The zero locus on `TeichmullerSpace hg` of a function real-analytic and not identically zero in
`fnChart` coordinates has `teichmullerMeasure hg` zero. -/
@[megatheorem_corollary]
theorem teichmullerMeasure_setOf_eq_zero_of_analyticOnNhd_fnChart {g : ℕ} (hg : 2 ≤ g)
    {f : TeichmullerSpace hg → ℝ}
    (hf : AnalyticOnNhd ℝ
      (fun x : EuclideanSpace ℝ (Fin (6 * g - 6)) ↦
        (by classical exact if hx : x ∈ fnDomain g then f ((fnChart hg).symm ⟨x, hx⟩) else 0 :
          ℝ))
      (fnDomain g))
    (hne : ∃ X₀ : TeichmullerSpace hg, f X₀ ≠ 0) :
    teichmullerMeasure hg {X | f X = 0} = 0 := by
  rw [teichmullerMeasure_apply]
  have himg : Subtype.val '' ((fnChart hg).symm ⁻¹' {X | f X = 0}) =
      {x ∈ fnDomain g |
        (fun y : EuclideanSpace ℝ (Fin (6 * g - 6)) ↦
          (by classical exact if hy : y ∈ fnDomain g then f ((fnChart hg).symm ⟨y, hy⟩) else 0 :
            ℝ)) x = 0} := by
    ext x; constructor
    · rintro ⟨⟨x', hx'⟩, hxS, rfl⟩
      refine ⟨hx', ?_⟩; dsimp only; rw [dite_eq_left hx']; exact hxS
    · rintro ⟨hx, hfx⟩
      refine ⟨⟨x, hx⟩, ?_, rfl⟩; dsimp only at hfx; rw [dite_eq_left hx] at hfx; exact hfx
  rw [himg]; obtain ⟨X₀, hX₀⟩ := hne
  refine hf.volume_setOf_eq_zero_euclidean (isPreconnected_fnDomain g)
    ⟨(fnChart hg X₀ : _), (fnChart hg X₀).property, ?_⟩
  rw [dite_eq_left (fnChart hg X₀).property]; simpa using hX₀

/-- A function real-analytic and not identically zero in `fnChart` coordinates is nonzero
`teichmullerMeasure hg`-almost everywhere. -/
@[megatheorem_corollary]
theorem ae_ne_zero_of_analyticOnNhd_fnChart {g : ℕ} (hg : 2 ≤ g)
    {f : TeichmullerSpace hg → ℝ}
    (hf : AnalyticOnNhd ℝ
      (fun x : EuclideanSpace ℝ (Fin (6 * g - 6)) ↦
        (by classical exact if hx : x ∈ fnDomain g then f ((fnChart hg).symm ⟨x, hx⟩) else 0 :
          ℝ))
      (fnDomain g))
    (hne : ∃ X₀ : TeichmullerSpace hg, f X₀ ≠ 0) :
    ∀ᵐ X ∂teichmullerMeasure hg, f X ≠ 0 := by
  rw [ae_iff]
  simpa only [not_ne_iff] using
    teichmullerMeasure_setOf_eq_zero_of_analyticOnNhd_fnChart hg hf hne

/-- The countable union of zero loci of functions real-analytic and not identically zero in
`fnChart` coordinates has `teichmullerMeasure hg` zero. -/
@[megatheorem_corollary]
theorem teichmullerMeasure_iUnion_setOf_eq_zero_of_analyticOnNhd_fnChart {g : ℕ} (hg : 2 ≤ g)
    {f : ℕ → TeichmullerSpace hg → ℝ}
    (hf : ∀ k, AnalyticOnNhd ℝ
      (fun x : EuclideanSpace ℝ (Fin (6 * g - 6)) ↦
        (by classical exact if hx : x ∈ fnDomain g then f k ((fnChart hg).symm ⟨x, hx⟩) else 0 :
          ℝ))
      (fnDomain g))
    (hne : ∀ k, ∃ X₀ : TeichmullerSpace hg, f k X₀ ≠ 0) :
    teichmullerMeasure hg (⋃ k, {X | f k X = 0}) = 0 :=
  measure_iUnion_null fun k ↦
    teichmullerMeasure_setOf_eq_zero_of_analyticOnNhd_fnChart hg (hf k) (hne k)

/-- Countably many functions real-analytic and not identically zero in `fnChart` coordinates are
simultaneously nonzero `teichmullerMeasure hg`-almost everywhere. -/
@[megatheorem_corollary]
theorem ae_forall_ne_zero_of_analyticOnNhd_fnChart {g : ℕ} (hg : 2 ≤ g)
    {f : ℕ → TeichmullerSpace hg → ℝ}
    (hf : ∀ k, AnalyticOnNhd ℝ
      (fun x : EuclideanSpace ℝ (Fin (6 * g - 6)) ↦
        (by classical exact if hx : x ∈ fnDomain g then f k ((fnChart hg).symm ⟨x, hx⟩) else 0 :
          ℝ))
      (fnDomain g))
    (hne : ∀ k, ∃ X₀ : TeichmullerSpace hg, f k X₀ ≠ 0) :
    ∀ᵐ X ∂teichmullerMeasure hg, ∀ k, f k X ≠ 0 :=
  ae_all_iff.2 fun k ↦ ae_ne_zero_of_analyticOnNhd_fnChart hg (hf k) (hne k)

/-- Baire-category density: removing the zero loci of countably many functions real-analytic and
not identically zero in `fnChart` coordinates leaves a dense subset of `TeichmullerSpace hg`. -/
@[megatheorem_corollary]
theorem dense_sdiff_iUnion_eq_zero_of_analyticOnNhd_fnChart {g : ℕ} (hg : 2 ≤ g)
    {f : ℕ → TeichmullerSpace hg → ℝ}
    (hf : ∀ k, AnalyticOnNhd ℝ
      (fun x : EuclideanSpace ℝ (Fin (6 * g - 6)) ↦
        (by classical exact if hx : x ∈ fnDomain g then f k ((fnChart hg).symm ⟨x, hx⟩) else 0 :
          ℝ))
      (fnDomain g))
    (hne : ∀ k, ∃ X₀ : TeichmullerSpace hg, f k X₀ ≠ 0) :
    Dense (Set.univ \ ⋃ k, {X : TeichmullerSpace hg | f k X = 0}) := by
  let g_fn : ℕ → EuclideanSpace ℝ (Fin (6 * g - 6)) → ℝ := fun k x ↦ by
    classical exact if hx : x ∈ fnDomain g then f k ((fnChart hg).symm ⟨x, hx⟩) else 0
  have hg_ne : ∀ k, ∃ x₀ ∈ fnDomain g, g_fn k x₀ ≠ 0 := fun k ↦
    let ⟨X₀, hX₀⟩ := hne k
    ⟨(fnChart hg X₀ : _), (fnChart hg X₀).property, by
      dsimp only [g_fn]; rw [dite_eq_left (fnChart hg X₀).property]; simpa using hX₀⟩
  have hsub := AnalyticOnNhd.subset_closure_sdiff_iUnion_setOf_eq_zero
    (isOpen_fnDomain g) (isPreconnected_fnDomain g) hf hg_ne
  rw [dense_iff_closure_eq]; ext X
  refine ⟨fun _ ↦ mem_univ X, fun _ ↦ mem_closure_iff.mpr fun U hUo hXU ↦ ?_⟩
  have hV_open : IsOpen (Subtype.val '' ((fnChart hg).symm ⁻¹' U)) :=
    (isOpen_fnDomain g).isOpenEmbedding_subtypeVal.isOpenMap _
      (hUo.preimage (fnChart hg).symm.continuous)
  have hxV : (fnChart hg X : EuclideanSpace ℝ (Fin (6 * g - 6))) ∈
      Subtype.val '' ((fnChart hg).symm ⁻¹' U) := ⟨fnChart hg X, by simpa using hXU, rfl⟩
  obtain ⟨y, hyV, hy_dom, hy_nzero⟩ :=
      mem_closure_iff.mp (hsub (fnChart hg X).property) _ hV_open hxV
  obtain ⟨⟨y', hy'⟩, hy'U, rfl⟩ := hyV
  refine ⟨(fnChart hg).symm ⟨y', hy'⟩, by simpa using hy'U, mem_univ _, fun hy_mem ↦ hy_nzero ?_⟩
  obtain ⟨k, hk⟩ := mem_iUnion.mp hy_mem
  refine mem_iUnion.mpr ⟨k, hy_dom, ?_⟩
  change g_fn k y' = 0; dsimp only [g_fn]; rw [dite_eq_left hy_dom]; exact hk

/-- For every simple element `a`, the range of `lengthFn · a` over `TeichmullerSpace hg` is
precisely `(0, ∞)`. -/
@[megatheorem_corollary]
theorem range_lengthFn_eq_Ioi_of_isSimpleElt {g : ℕ} (hg : 2 ≤ g)
    {a : Orientable g 0} (ha : IsSimpleElt hg a) :
    Set.range (fun X : TeichmullerSpace hg ↦ lengthFn X a) = Set.Ioi 0 := by
  ext ℓ; constructor
  · rintro ⟨X, rfl⟩; exact lengthFn_pos X ha.ne_one
  · exact abikoff_exists_teichmuller_lengthFn_eq_of_isSimpleElt hg ha

/-- **Collar pinching blow-up**: for every nontrivial element `a : Orientable g 0` and every
threshold `M : ℝ`, pinching a transverse simple geodesic produces `X : TeichmullerSpace hg` with
`M < lengthFn X a`. -/
@[megatheorem_corollary]
theorem tendsto_lengthFn_pinch_of_ne_one {g : ℕ} (hg : 2 ≤ g)
    {a : Orientable g 0} (ha : a ≠ 1) (M : ℝ) :
    ∃ X : TeichmullerSpace hg, M < lengthFn X a := by
  obtain ⟨b, hb_simple, hb_inter⟩ := buser_exists_simpleElt_axesIntersect_of_ne_one hg ha
  let K : ℝ := max M 0 + 1; have hK_pos : 0 < K := by positivity
  have hM_lt_K : M < K := lt_of_le_of_lt (le_max_left M 0) (lt_add_one _)
  let s : ℝ := 1 / Real.sinh (K / 2)
  have hs_pos : 0 < s := div_pos zero_lt_one (Real.sinh_pos_iff.mpr (half_pos hK_pos))
  let ℓ : ℝ := 2 * Real.arsinh s
  have hℓ_pos : 0 < ℓ := mul_pos two_pos (Real.arsinh_pos_iff.mpr hs_pos)
  obtain ⟨X, hX⟩ := abikoff_exists_teichmuller_lengthFn_eq_of_isSimpleElt hg hb_simple hℓ_pos
  have hcollar := two_mul_arsinh_le_lengthFn_of_axesIntersect hb_simple
    ((axesIntersect_iff_const X (basepoint hg) b a).mpr hb_inter)
  have hsinh_eq : Real.sinh (lengthFn X b / 2) = s := by
    rw [hX]; dsimp [ℓ]; rw [mul_div_cancel_left₀ _ two_ne_zero, Real.sinh_arsinh]
  have hinv_eq : 1 / Real.sinh (lengthFn X b / 2) = Real.sinh (K / 2) := by
    rw [hsinh_eq]; dsimp [s]; rw [one_div_one_div]
  rw [hinv_eq, Real.arsinh_sinh] at hcollar
  exact ⟨X, lt_of_lt_of_le hM_lt_K (by linarith)⟩

/-- For every nontrivial element `a : Orientable g 0`, the length function `lengthFn · a` is
nonconstant on `TeichmullerSpace hg`. -/
@[megatheorem_corollary]
theorem exists_ne_lengthFn_of_ne_one {g : ℕ} (hg : 2 ≤ g)
    {a : Orientable g 0} (ha : a ≠ 1) :
    ∃ X₁ X₂ : TeichmullerSpace hg, lengthFn X₁ a ≠ lengthFn X₂ a := by
  obtain ⟨X₂, hX₂⟩ := tendsto_lengthFn_pinch_of_ne_one hg ha (lengthFn (basepoint hg) a)
  exact ⟨basepoint hg, X₂, hX₂.ne⟩

/-- **Characterization of simple closed geodesics by length infimum**: a nontrivial element
`a : Orientable g 0` is simple if and only if `sInf (Set.range (lengthFn · a)) = 0`. -/
@[megatheorem_corollary]
theorem sInf_lengthFn_eq_zero_iff_isSimpleElt {g : ℕ} (hg : 2 ≤ g)
    {a : Orientable g 0} (ha : a ≠ 1) :
    sInf (Set.range (fun X : TeichmullerSpace hg ↦ lengthFn X a)) = 0 ↔ IsSimpleElt hg a := by
  refine ⟨fun hsInf ↦ by_contra fun hnots ↦ ?_, fun h ↦ by
    rw [range_lengthFn_eq_Ioi_of_isSimpleElt hg h, csInf_Ioi]⟩
  have hle : 2 * Real.arsinh 1 ≤
      sInf (Set.range (fun X : TeichmullerSpace hg ↦ lengthFn X a)) :=
    le_csInf ⟨lengthFn (basepoint hg) a, mem_range_self _⟩ <| by
      rintro _ ⟨X, rfl⟩; exact two_mul_arsinh_one_le_lengthFn_of_not_isSimpleElt ha hnots X
  rw [hsInf] at hle
  have hpos : 0 < 2 * Real.arsinh (1 : ℝ) := mul_pos two_pos (Real.arsinh_pos_iff.mpr zero_lt_one)
  linarith

/-- **Characterization of simple closed geodesics by length range**: a nontrivial element
`a : Orientable g 0` is simple if and only if `Set.range (lengthFn · a) = Set.Ioi 0`. -/
@[megatheorem_corollary]
theorem range_lengthFn_eq_Ioi_iff_isSimpleElt {g : ℕ} (hg : 2 ≤ g)
    {a : Orientable g 0} (ha : a ≠ 1) :
    Set.range (fun X : TeichmullerSpace hg ↦ lengthFn X a) = Set.Ioi 0 ↔ IsSimpleElt hg a :=
  ⟨fun hrange ↦ (sInf_lengthFn_eq_zero_iff_isSimpleElt hg ha).mp (by rw [hrange, csInf_Ioi]),
    range_lengthFn_eq_Ioi_of_isSimpleElt hg⟩

end Corollaries

end PaperLib.Fuchsian.TeichmullerSpace
