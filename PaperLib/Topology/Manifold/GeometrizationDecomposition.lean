/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Meta.Megatheorem
public import TauCeti.Geometry.Manifold.Riemannian.GeometricStructure.Basic
public import TauCeti.LowDimTopology.Geometrization
public import TauCeti.LowDimTopology.JSJDecomposition
public import TauCeti.LowDimTopology.PrimeDecomposition

import TauCeti.AlgebraicTopology.UniversalCover.Circle.FundamentalGroup
import TauCeti.AlgebraicTopology.UniversalCover.Compact
import TauCeti.Geometry.Manifold.ConnectedSum.Prime
import TauCeti.Geometry.Manifold.Riemannian.GeometricStructure.UniversalCover
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Distance
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Pullback
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Isometry

/-!
# Thurston–Perelman Geometrization Decomposition for Closed Orientable 3-Manifolds

Canonical published `megatheorem` pillar for the unified Thurston–Perelman geometrization
decomposition theorem for closed, connected, orientable smooth `3`-manifolds: every such manifold
`M` admits a finite prime connected-sum decomposition `M ≃ P 0 # ⋯ # P (k - 1)` (with `k = 0`
representing `S³`) into closed, connected, orientable, prime smooth `3`-manifolds `P i`, each
admitting a canonical minimal JSJ torus decomposition `T` (unique up to ambient isotopy) that is
simultaneously a geometric torus decomposition whose complementary components are Seifert-fibered
or finite-volume hyperbolic and each carry a complete geometric structure modelled on one of
Thurston's eight model geometries (`TauCeti.ModelGeometry`).

This single canonical published theorem strictly generalizes and unifies:
- Kneser's prime decomposition and the Jaco–Shalen–Johannson (JSJ) torus decomposition
  (`PaperLib.Topology.Manifold.ThreeManifoldDecompositions`);
- Perelman's geometrization theorem for closed orientable irreducible smooth 3-manifolds
  (`PaperLib.Topology.Manifold.PerelmanGeometrization`);
- Perelman's ellipticization (spherical space form) theorem for closed connected smooth 3-manifolds
  with finite fundamental group (`PaperLib.Topology.Manifold.Ellipticization`).

## Main declarations

All public declarations live in `namespace PaperLib.Topology.Manifold`:

- **Canonical geometric JSJ predicate & transport (under standard Lean axioms)**:
  `HasCanonicalGeometricJSJDecomposition`, `hasCanonicalGeometricJSJDecomposition_iff`,
  `isSeifertFibered_sphere_three`, `isFiniteVolumeHyperbolic_of_diffeomorph`,
  `IsGeometricTorusDecomposition.diffeomorph_comp`,
  `HasCanonicalGeometricJSJDecomposition.of_diffeomorph`,
  `hasCanonicalGeometricJSJDecomposition_of_geometric`,
  `compactSpace_modelGeometry_eq_spherical`,
  `hasGeometricStructure_spherical_of_hasCanonicalGeometricJSJDecomposition_of_finite_pi1`.
- **Shared 3-manifold connected-sum sphere unit law (under standard Lean axioms)**:
  `GeometrizationDecomposition.nonempty_diffeomorph_of_isConnectedSumOf_sphere`.
- **Base-case witnesses & hypothesis-sharpness checks (under standard Lean axioms)**:
  `hasCanonicalGeometricJSJDecomposition_sphere_three`,
  `not_compactSpace_modelGeometry_of_ne_spherical`,
  `not_compactSpace_euclideanSpace_three_geometrization`,
  `not_connectedSpace_bool_prod_sphere_three_geometrization`.
- **Canonical `megatheorem` pillar**:
  `PaperLib.Topology.Manifold.perelman_prime_jsj_geometrization`.

## References

- H. Kneser, *Geschlossene Flächen in dreidimensionalen Mannigfaltigkeiten*, Jahresber. Deutsch.
  Math.-Verein. **38** (1929), 248–260 (zbMATH: `2570474`).
- J. Milnor, *A unique decomposition theorem for 3-manifolds*, Amer. J. Math. **84** (1962), 1–7,
  Theorems 1–2 (`doi:10.2307/2372800`).
- W. H. Jaco and P. B. Shalen, *Seifert fibered spaces in 3-manifolds*, Mem. Amer. Math. Soc. **21**
  (1979), no. 220 (`doi:10.1090/memo/0220`).
- K. Johannson, *Homotopy Equivalences of 3-Manifolds with Boundaries*, Lecture Notes in Math.
  **761**, Springer-Verlag, Berlin, 1979 (`doi:10.1007/BFb0085406`).
- W. P. Thurston, *Three dimensional manifolds, Kleinian groups and hyperbolic geometry*, Bull.
  Amer. Math. Soc. (N.S.) **6** (1982), 357–381 (`doi:10.1090/S0273-0979-1982-15003-0`).
- P. Scott, *The geometries of 3-manifolds*, Bull. London Math. Soc. **15** (1983), 401–487,
  Theorem 5.3 (`doi:10.1112/blms/15.5.401`).
- H.-D. Cao and X.-P. Zhu, *A complete proof of the Poincaré and geometrization conjectures —
  application of the Hamilton–Perelman theory of the Ricci flow*, Asian J. Math. **10** (2006),
  no. 2, 165–492 (`doi:10.4310/AJM.2006.v10.n2.a2`).
- B. Kleiner and J. Lott, *Notes on Perelman's papers*, Geom. Topol. **12** (2008), 2587–2855
  (`doi:10.2140/gt.2008.12.2587`).
- L. Bessières, G. Besson, M. Boileau, S. Maillot, and J. Porti, *Geometrisation of 3-Manifolds*,
  EMS Tracts in Mathematics **13**, European Mathematical Society, 2010 (`doi:10.4171/082`).
- J. Morgan and G. Tian, *The Geometrization Conjecture*, Clay Mathematics Monographs **5**,
  Amer. Math. Soc., Providence, RI, 2014, Chapters 0–1 (ISBN `978-0-8218-5201-9`).
-/

public section

open Bundle Function Manifold MeasureTheory Metric Set TauCeti Topology TopologicalSpace
open scoped ContDiff Manifold

universe u v

namespace PaperLib.Topology.Manifold

/-! ### 1. Canonical Geometric JSJ Decomposition and Standard-Axioms Transport -/

section CanonicalGeometricJSJ

/-- A smooth `3`-manifold `P` admits a **canonical geometric JSJ decomposition** if:
1. there exists a minimal finite family `T` of disjoint locally flat incompressible tori that is
   simultaneously a JSJ decomposition (`TauCeti.IsJSJDecomposition T`) and a geometric torus
   decomposition (`TauCeti.IsGeometricTorusDecomposition T`) whose complementary components each
   carry a complete geometric structure modelled on one of Thurston's eight geometries
   (`TauCeti.HasGeometricStructure U G`); and
2. any two minimal JSJ decompositions of `P` are ambiently isotopic. -/
def HasCanonicalGeometricJSJDecomposition (P : Type u)
    [TopologicalSpace P] [T3Space P] [SecondCountableTopology P]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) P] [IsManifold (𝓡 3) ∞ P] : Prop :=
  (∃ (n : ℕ) (T : Fin n → C(Circle × Circle, P)),
    IsJSJDecomposition T ∧ IsGeometricTorusDecomposition T ∧
      ∀ (x : P) (_ : x ∉ ⋃ i, range (T i)) (U : Opens P),
        (U : Set P) = connectedComponentIn (⋃ i, range (T i))ᶜ x →
          ∃ G : ModelGeometry, HasGeometricStructure U G) ∧
  (∀ (n n' : ℕ) (T : Fin n → C(Circle × Circle, P)) (T' : Fin n' → C(Circle × Circle, P)),
    IsJSJDecomposition T → IsJSJDecomposition T' →
      ∃ Φ : AmbientIsotopy P, Φ.final '' ⋃ i, range (T i) = ⋃ j, range (T' j))

/-- Unfolding characterization of `HasCanonicalGeometricJSJDecomposition`. -/
theorem hasCanonicalGeometricJSJDecomposition_iff (P : Type u)
    [TopologicalSpace P] [T3Space P] [SecondCountableTopology P]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) P] [IsManifold (𝓡 3) ∞ P] :
    HasCanonicalGeometricJSJDecomposition P ↔
      (∃ (n : ℕ) (T : Fin n → C(Circle × Circle, P)),
        IsJSJDecomposition T ∧ IsGeometricTorusDecomposition T ∧
          ∀ (x : P) (_ : x ∉ ⋃ i, range (T i)) (U : Opens P),
            (U : Set P) = connectedComponentIn (⋃ i, range (T i))ᶜ x →
              ∃ G : ModelGeometry, HasGeometricStructure U G) ∧
      (∀ (n n' : ℕ) (T : Fin n → C(Circle × Circle, P)) (T' : Fin n' → C(Circle × Circle, P)),
        IsJSJDecomposition T → IsJSJDecomposition T' →
          ∃ Φ : AmbientIsotopy P, Φ.final '' ⋃ i, range (T i) = ⋃ j, range (T' j)) :=
  Iff.rfl

/-- Under standard Lean axioms (Hopf fibration), the round `3`-sphere `S³ ⊆ ℝ⁴` is Seifert-fibered:
identifying `S³ ⊆ ℝ⁴` with the unit sphere in `ℂ²`, the diagonal circle orbits `t • (z₀, z₁)` are
locally trivialized on `{‖z₁‖ < 2 ‖z₀‖}` and `{‖z₀‖ < 2 ‖z₁‖}` into `V(0, 1) = D² × S¹`. -/
theorem isSeifertFibered_sphere_three :
    IsSeifertFibered (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
  let S := sphere (0 : EuclideanSpace ℂ (Fin 2)) 1
  have hfin : Module.finrank ℝ (EuclideanSpace ℂ (Fin 2)) =
      Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) := by
    simp [finrank_real_of_complex]
  refine (sphereHomeomorphOfFinrankEq hfin).isSeifertFibered_iff.mp ?_
  have hnorm_sq (x : S) : ‖x.val 0‖ ^ 2 + ‖x.val 1‖ ^ 2 = 1 := by
    have h := EuclideanSpace.norm_sq_eq x.val
    rw [mem_sphere_zero_iff_norm.mp x.property, one_pow, Fin.sum_univ_two] at h
    exact h.symm
  let r : Setoid S :=
    { r := fun x y ↦ ∃ t : Circle, (t : ℂ) • x.val = y.val
      iseqv :=
        { refl := fun x ↦ ⟨1, by simp⟩
          symm := by
            rintro x y ⟨t, ht⟩
            refine ⟨t⁻¹, ?_⟩
            rw [← ht, smul_smul, ← Circle.coe_mul, inv_mul_cancel, Circle.coe_one, one_smul]
          trans := by
            rintro x y z ⟨t, ht⟩ ⟨s, hs⟩
            refine ⟨s * t, ?_⟩
            rw [← hs, ← ht, smul_smul, Circle.coe_mul] } }
  have hU0_nz {x : S} (hx : ‖x.val 1‖ < 2 * ‖x.val 0‖) : x.val 0 ≠ 0 := fun h0 ↦ by
    have h1 := hnorm_sq x
    rw [h0, norm_zero, zero_pow two_ne_zero, zero_add] at h1
    have : ‖x.val 1‖ = 1 := by nlinarith [norm_nonneg (x.val 1)]
    rw [h0, norm_zero, mul_zero, this] at hx
    linarith
  have hcl_mem (z : ℂ) : (if ‖z‖ ≤ 1 then z else 0) ∈ closedBall (0 : ℂ) 1 := by
    rw [mem_closedBall_zero_iff]
    split_ifs with h
    · exact h
    · simp
  have hmkS (a : SolidTorus) :
      let denom := Real.sqrt (1 + 4 * ‖(a.1 : ℂ)‖ ^ 2)
      let v : EuclideanSpace ℂ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℂ).symm
        ![((denom⁻¹ : ℝ) : ℂ) * (a.2 : ℂ),
          ((2 * denom⁻¹ : ℝ) : ℂ) * (a.1 : ℂ) * (a.2 : ℂ)]
      v ∈ sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 := by
    intro denom v
    have hpos : 0 < 1 + 4 * ‖(a.1 : ℂ)‖ ^ 2 := by positivity
    have hd_pos : 0 < denom := Real.sqrt_pos.mpr hpos
    have hd_sq : denom ^ 2 = 1 + 4 * ‖(a.1 : ℂ)‖ ^ 2 := Real.sq_sqrt hpos.le
    rw [mem_sphere_zero_iff_norm]
    have hsq : ‖v‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      change ‖((denom⁻¹ : ℝ) : ℂ) * (a.2 : ℂ)‖ ^ 2 +
        ‖((2 * denom⁻¹ : ℝ) : ℂ) * (a.1 : ℂ) * (a.2 : ℂ)‖ ^ 2 = 1
      simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hd_pos.le),
        Real.norm_of_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (inv_nonneg.mpr hd_pos.le)),
        Circle.norm_coe, mul_one]
      have hd_ne : denom ≠ 0 := hd_pos.ne'
      field_simp
      linarith [hd_sq]
    nlinarith [norm_nonneg v]
  let mkInv : SolidTorus → S := fun a ↦
    let denom := Real.sqrt (1 + 4 * ‖(a.1 : ℂ)‖ ^ 2)
    ⟨(EuclideanSpace.equiv (Fin 2) ℂ).symm
      ![((denom⁻¹ : ℝ) : ℂ) * (a.2 : ℂ),
        ((2 * denom⁻¹ : ℝ) : ℂ) * (a.1 : ℂ) * (a.2 : ℂ)],
      hmkS a⟩
  have hmkInv_cont : Continuous mkInv := by
    refine Continuous.subtype_mk ((EuclideanSpace.equiv (Fin 2) ℂ).symm.continuous.comp
      (continuous_pi fun i ↦ ?_)) _
    fin_cases i
    · have hdenom : Continuous fun a : SolidTorus ↦
          Real.sqrt (1 + 4 * ‖(a.1 : ℂ)‖ ^ 2) :=
        Real.continuous_sqrt.comp (continuous_const.add
          (continuous_const.mul ((continuous_norm.comp
            (continuous_subtypeVal.comp continuous_fst)).pow 2)))
      exact (Complex.continuous_ofReal.comp (hdenom.inv₀ fun a ↦
        (Real.sqrt_pos.mpr (by positivity)).ne')).mul
        (continuous_subtypeVal.comp continuous_snd)
    · have hdenom : Continuous fun a : SolidTorus ↦
          Real.sqrt (1 + 4 * ‖(a.1 : ℂ)‖ ^ 2) :=
        Real.continuous_sqrt.comp (continuous_const.add
          (continuous_const.mul ((continuous_norm.comp
            (continuous_subtypeVal.comp continuous_fst)).pow 2)))
      exact ((Complex.continuous_ofReal.comp (continuous_const.mul (hdenom.inv₀ fun a ↦
        (Real.sqrt_pos.mpr (by positivity)).ne'))).mul
        (continuous_subtypeVal.comp continuous_fst)).mul
        (continuous_subtypeVal.comp continuous_snd)
  let mkCircle (z : ℂ) (hz : z ≠ 0) : Circle :=
    ⟨z / (‖z‖ : ℂ), mem_sphere_zero_iff_norm.mpr <| by
      rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.mpr hz)]⟩
  classical
  let toFun0 : S → SolidTorus := fun x ↦
    let z : ℂ := x.val 1 / (2 * x.val 0)
    let w : Circle := if h : x.val 0 ≠ 0 then mkCircle (x.val 0) h else 1
    (⟨if ‖z‖ ≤ 1 then z else 0, hcl_mem z⟩, w)
  have hw_val (x : S) (h : x.val 0 ≠ 0) : ((toFun0 x).2 : ℂ) = x.val 0 / (‖x.val 0‖ : ℂ) := by
    have heq : (toFun0 x).2 = mkCircle (x.val 0) h := by
      dsimp only [toFun0]
      split_ifs
      · rfl
      · contradiction
    rw [heq]
  have hU0_open : IsOpen {x : S | ‖x.val 1‖ < 2 * ‖x.val 0‖} :=
    isOpen_lt (continuous_norm.comp ((EuclideanSpace.proj (1 : Fin 2)).continuous.comp
      continuous_subtypeVal))
      (continuous_const.mul (continuous_norm.comp
        ((EuclideanSpace.proj (0 : Fin 2)).continuous.comp continuous_subtypeVal)))
  have hV_open : IsOpen {a : SolidTorus | ‖(a.1 : ℂ)‖ < 1} :=
    isOpen_lt (continuous_norm.comp (continuous_subtypeVal.comp continuous_fst)) continuous_const
  have htoFun0_cont : ContinuousOn toFun0 {x : S | ‖x.val 1‖ < 2 * ‖x.val 0‖} := by
    have hz_cont : ContinuousOn (fun x : S ↦ x.val 1 / (2 * x.val 0))
        {x : S | ‖x.val 1‖ < 2 * ‖x.val 0‖} :=
      ((EuclideanSpace.proj (1 : Fin 2)).continuous.comp continuous_subtypeVal).continuousOn.div
        (continuousOn_const.mul ((EuclideanSpace.proj (0 : Fin 2)).continuous.comp
          continuous_subtypeVal).continuousOn)
        fun x hx ↦ mul_ne_zero two_ne_zero (hU0_nz hx)
    have hz_le : ∀ x ∈ {x : S | ‖x.val 1‖ < 2 * ‖x.val 0‖}, ‖x.val 1 / (2 * x.val 0)‖ ≤ 1 :=
      fun x hx ↦ by
      rw [norm_div, norm_mul, Complex.norm_ofNat]
      exact (div_le_one (mul_pos zero_lt_two (norm_pos_iff.mpr (hU0_nz hx)))).mpr hx.le
    have hw_cont : ContinuousOn (fun x : S ↦ x.val 0 / (‖x.val 0‖ : ℂ))
        {x : S | ‖x.val 1‖ < 2 * ‖x.val 0‖} :=
      ((EuclideanSpace.proj (0 : Fin 2)).continuous.comp continuous_subtypeVal).continuousOn.div
        (Complex.continuous_ofReal.comp (continuous_norm.comp
          ((EuclideanSpace.proj (0 : Fin 2)).continuous.comp continuous_subtypeVal))).continuousOn
        fun x hx ↦ Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hU0_nz hx))
    refine ContinuousOn.prodMk ?_ ?_
    · have h1 : ContinuousOn (fun x : S ↦ ((toFun0 x).1 : ℂ)) {x : S | ‖x.val 1‖ < 2 * ‖x.val 0‖} :=
        hz_cont.congr fun x hx ↦ by
          dsimp only [toFun0]
          simp only [hz_le x hx, ↓reduceIte]
      rw [continuousOn_iff_continuous_domRestrict]
      exact continuous_induced_rng.mpr (continuousOn_iff_continuous_domRestrict.mp h1)
    · have h2 : ContinuousOn (fun x : S ↦ ((toFun0 x).2 : ℂ)) {x : S | ‖x.val 1‖ < 2 * ‖x.val 0‖} :=
        hw_cont.congr fun x hx ↦ hw_val x (hU0_nz hx)
      rw [continuousOn_iff_continuous_domRestrict]
      exact continuous_induced_rng.mpr (continuousOn_iff_continuous_domRestrict.mp h2)
  let e0 : OpenPartialHomeomorph S SolidTorus :=
    { toFun := toFun0
      invFun := mkInv
      source := {x : S | ‖x.val 1‖ < 2 * ‖x.val 0‖}
      target := {a : SolidTorus | ‖(a.1 : ℂ)‖ < 1}
      map_source' := fun x hx ↦ by
        have hnz : x.val 0 ≠ 0 := hU0_nz hx
        have hlt : ‖x.val 1 / (2 * x.val 0)‖ < 1 := by
          rw [norm_div, norm_mul, Complex.norm_ofNat]
          exact (div_lt_one (mul_pos zero_lt_two (norm_pos_iff.mpr hnz))).mpr hx
        change ‖(if ‖x.val 1 / (2 * x.val 0)‖ ≤ 1 then x.val 1 / (2 * x.val 0) else 0)‖ < 1
        simpa only [hlt.le, ↓reduceIte] using hlt
      map_target' := fun a ha ↦ by
        have hpos : 0 < Real.sqrt (1 + 4 * ‖(a.1 : ℂ)‖ ^ 2) := Real.sqrt_pos.mpr (by positivity)
        change ‖((2 * (Real.sqrt (1 + 4 * ‖(a.1 : ℂ)‖ ^ 2))⁻¹ : ℝ) : ℂ) * (a.1 : ℂ) * (a.2 : ℂ)‖ <
          2 * ‖(((Real.sqrt (1 + 4 * ‖(a.1 : ℂ)‖ ^ 2))⁻¹ : ℝ) : ℂ) * (a.2 : ℂ)‖
        simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
          Real.norm_of_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (inv_nonneg.mpr hpos.le)),
          Circle.norm_coe, mul_one]
        have hi : 0 < (Real.sqrt (1 + 4 * ‖(a.1 : ℂ)‖ ^ 2))⁻¹ := inv_pos.mpr hpos
        nlinarith [show ‖(a.1 : ℂ)‖ < 1 from ha]
      left_inv' := fun x hx ↦ by
        have hnz : x.val 0 ≠ 0 := hU0_nz hx
        have hpos : 0 < ‖x.val 0‖ := norm_pos_iff.mpr hnz
        have hlt : ‖x.val 1 / (2 * x.val 0)‖ ≤ 1 := by
          rw [norm_div, norm_mul, Complex.norm_ofNat]
          exact (div_le_one (mul_pos zero_lt_two hpos)).mpr hx.le
        have hdenom : Real.sqrt (1 + 4 * ‖x.val 1 / (2 * x.val 0)‖ ^ 2) = ‖x.val 0‖⁻¹ := by
          rw [norm_div, norm_mul, Complex.norm_ofNat, div_pow, mul_pow]
          have h1 : 1 + 4 * (‖x.val 1‖ ^ 2 / (2 ^ 2 * ‖x.val 0‖ ^ 2)) = (‖x.val 0‖⁻¹) ^ 2 := by
            have hne : ‖x.val 0‖ ≠ 0 := hpos.ne'
            have hsq := hnorm_sq x
            field_simp
            linarith
          rw [h1, Real.sqrt_sq (inv_nonneg.mpr hpos.le)]
        have hw_eq : ((toFun0 x).2 : ℂ) = x.val 0 / (‖x.val 0‖ : ℂ) := hw_val x hnz
        have hz_eq : ((toFun0 x).1 : ℂ) = x.val 1 / (2 * x.val 0) := by
          dsimp only [toFun0]
          simp only [hlt, ↓reduceIte]
        apply Subtype.ext; ext i
        fin_cases i
        · change (((Real.sqrt (1 + 4 * ‖((toFun0 x).1 : ℂ)‖ ^ 2))⁻¹ : ℝ) : ℂ) *
              ((toFun0 x).2 : ℂ) = x.val 0
          rw [hz_eq, hw_eq, hdenom, inv_inv]
          exact mul_div_cancel₀ (x.val 0) (Complex.ofReal_ne_zero.mpr hpos.ne')
        · change (((2 * (Real.sqrt (1 + 4 * ‖((toFun0 x).1 : ℂ)‖ ^ 2))⁻¹ : ℝ) : ℂ) *
              ((toFun0 x).1 : ℂ)) * ((toFun0 x).2 : ℂ) = x.val 1
          rw [hz_eq, hw_eq, hdenom, inv_inv]
          have hc0 : (‖x.val 0‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
          push_cast
          field_simp [hnz, hc0]
      right_inv' := fun a ha ↦ by
        have hpos : 0 < Real.sqrt (1 + 4 * ‖(a.1 : ℂ)‖ ^ 2) := Real.sqrt_pos.mpr (by positivity)
        have hi : 0 < (Real.sqrt (1 + 4 * ‖(a.1 : ℂ)‖ ^ 2))⁻¹ := inv_pos.mpr hpos
        have hw_nz : (a.2 : ℂ) ≠ 0 := fun h0 ↦ by
          have := Circle.norm_coe a.2; rw [h0, norm_zero] at this; norm_num at this
        have hx0_nz : (((Real.sqrt (1 + 4 * ‖(a.1 : ℂ)‖ ^ 2))⁻¹ : ℝ) : ℂ) * (a.2 : ℂ) ≠ 0 :=
          mul_ne_zero (Complex.ofReal_ne_zero.mpr hi.ne') hw_nz
        have hratio : (((2 * (Real.sqrt (1 + 4 * ‖(a.1 : ℂ)‖ ^ 2))⁻¹ : ℝ) : ℂ) *
            (a.1 : ℂ) * (a.2 : ℂ)) /
            (2 * ((((Real.sqrt (1 + 4 * ‖(a.1 : ℂ)‖ ^ 2))⁻¹ : ℝ) : ℂ) * (a.2 : ℂ))) =
              (a.1 : ℂ) := by
          have hci : (((Real.sqrt (1 + 4 * ‖(a.1 : ℂ)‖ ^ 2))⁻¹ : ℝ) : ℂ) ≠ 0 :=
            Complex.ofReal_ne_zero.mpr hi.ne'
          have hcs : ((Real.sqrt (1 + 4 * ‖(a.1 : ℂ)‖ ^ 2) : ℝ) : ℂ) ≠ 0 :=
            Complex.ofReal_ne_zero.mpr hpos.ne'
          push_cast
          field_simp [hci, hcs, hw_nz]
        have hle : ‖(a.1 : ℂ)‖ ≤ 1 := (show ‖(a.1 : ℂ)‖ < 1 from ha).le
        apply Prod.ext
        · apply Subtype.ext
          change (if ‖(((2 * (Real.sqrt (1 + 4 * ‖(a.1 : ℂ)‖ ^ 2))⁻¹ : ℝ) : ℂ) *
              (a.1 : ℂ) * (a.2 : ℂ)) /
              (2 * ((((Real.sqrt (1 + 4 * ‖(a.1 : ℂ)‖ ^ 2))⁻¹ : ℝ) : ℂ) * (a.2 : ℂ)))‖ ≤ 1
            then (((2 * (Real.sqrt (1 + 4 * ‖(a.1 : ℂ)‖ ^ 2))⁻¹ : ℝ) : ℂ) *
              (a.1 : ℂ) * (a.2 : ℂ)) /
              (2 * ((((Real.sqrt (1 + 4 * ‖(a.1 : ℂ)‖ ^ 2))⁻¹ : ℝ) : ℂ) * (a.2 : ℂ)))
            else 0) = (a.1 : ℂ)
          simp only [hratio, hle, ↓reduceIte]
        · apply Subtype.ext
          rw [hw_val (mkInv a) hx0_nz]
          change ((((Real.sqrt (1 + 4 * ‖(a.1 : ℂ)‖ ^ 2))⁻¹ : ℝ) : ℂ) * (a.2 : ℂ)) /
            (‖(((Real.sqrt (1 + 4 * ‖(a.1 : ℂ)‖ ^ 2))⁻¹ : ℝ) : ℂ) * (a.2 : ℂ)‖ : ℂ) = (a.2 : ℂ)
          simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg hi.le,
            Circle.norm_coe, mul_one]
          exact mul_div_cancel_left₀ (a.2 : ℂ) (Complex.ofReal_ne_zero.mpr hi.ne')
      open_source := hU0_open
      open_target := hV_open
      continuousOn_toFun := htoFun0_cont
      continuousOn_invFun := hmkInv_cont.continuousOn }
  have he0_chart : IsSeifertChart r 0 1 e0 :=
    { source_saturated := fun x hx y ⟨t, ht⟩ ↦ by
        change ‖y.val 1‖ < 2 * ‖y.val 0‖
        have h0 : y.val 0 = (t : ℂ) * x.val 0 :=
          congrFun (congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦
          (v : Fin 2 → ℂ)) ht.symm) 0
        have h1 : y.val 1 = (t : ℂ) * x.val 1 :=
          congrFun (congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦
          (v : Fin 2 → ℂ)) ht.symm) 1
        rw [h0, h1, norm_mul, norm_mul, Circle.norm_coe, one_mul, one_mul]
        exact hx
      target_saturated := fun a ha b hab ↦ by
        rw [SolidTorus.fiberSetoid_zero_one] at hab
        change ‖(b.1 : ℂ)‖ < 1
        rw [← hab]
        exact ha
      rel_iff := fun x hx y hy ↦ by
        rw [SolidTorus.fiberSetoid_zero_one]
        have hxnz : x.val 0 ≠ 0 := hU0_nz hx
        have hynz : y.val 0 ≠ 0 := hU0_nz hy
        have hxle : ‖x.val 1 / (2 * x.val 0)‖ ≤ 1 := by
          rw [norm_div, norm_mul, Complex.norm_ofNat]
          exact (div_le_one (mul_pos zero_lt_two (norm_pos_iff.mpr hxnz))).mpr hx.le
        have hyle : ‖y.val 1 / (2 * y.val 0)‖ ≤ 1 := by
          rw [norm_div, norm_mul, Complex.norm_ofNat]
          exact (div_le_one (mul_pos zero_lt_two (norm_pos_iff.mpr hynz))).mpr hy.le
        have hval : (e0 x).1 = (e0 y).1 ↔ x.val 1 / (2 * x.val 0) = y.val 1 / (2 * y.val 0) := by
          rw [Subtype.ext_iff]
          change (if ‖x.val 1 / (2 * x.val 0)‖ ≤ 1 then x.val 1 / (2 * x.val 0) else 0) =
            (if ‖y.val 1 / (2 * y.val 0)‖ ≤ 1 then y.val 1 / (2 * y.val 0) else 0) ↔ _
          simp only [hxle, hyle, ↓reduceIte]
        rw [hval]
        constructor
        · rintro ⟨t, ht⟩
          have h0 : y.val 0 = (t : ℂ) * x.val 0 :=
            congrFun (congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ (v : Fin 2 → ℂ)) ht.symm) 0
          have h1 : y.val 1 = (t : ℂ) * x.val 1 :=
            congrFun (congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ (v : Fin 2 → ℂ)) ht.symm) 1
          have ht_nz : (t : ℂ) ≠ 0 := fun h ↦ by
            have := Circle.norm_coe t; rw [h, norm_zero] at this; norm_num at this
          rw [h0, h1]
          field_simp [hxnz, ht_nz]
        · intro heq
          have hrat : x.val 1 / x.val 0 = y.val 1 / y.val 0 := by
            have h2 : (2 : ℂ) ≠ 0 := two_ne_zero
            calc x.val 1 / x.val 0 = 2 * (x.val 1 / (2 * x.val 0)) := by field_simp
              _ = 2 * (y.val 1 / (2 * y.val 0)) := by rw [heq]
              _ = y.val 1 / y.val 0 := by field_simp
          have hnorm_eq : ‖x.val 0‖ = ‖y.val 0‖ := by
            have h1 := hnorm_sq x
            have h2 := hnorm_sq y
            have hnrat : ‖x.val 1‖ / ‖x.val 0‖ = ‖y.val 1‖ / ‖y.val 0‖ := by
              rw [← norm_div, ← norm_div, hrat]
            have hx0p : 0 < ‖x.val 0‖ := norm_pos_iff.mpr hxnz
            have hy0p : 0 < ‖y.val 0‖ := norm_pos_iff.mpr hynz
            have hx1 : ‖x.val 1‖ = (‖y.val 1‖ / ‖y.val 0‖) * ‖x.val 0‖ := by
              rw [← hnrat, div_mul_cancel₀ _ hx0p.ne']
            rw [hx1, mul_pow, div_pow] at h1
            have hsq_eq : ‖x.val 0‖ ^ 2 = ‖y.val 0‖ ^ 2 := by
              have hne : ‖y.val 0‖ ≠ 0 := hy0p.ne'
              have hmul : ‖x.val 0‖ ^ 2 * (‖y.val 0‖ ^ 2 + ‖y.val 1‖ ^ 2) = ‖y.val 0‖ ^ 2 := by
                field_simp at h1; linarith
              rw [h2, mul_one] at hmul
              exact hmul
            nlinarith
          let t : Circle := ⟨y.val 0 / x.val 0, mem_sphere_zero_iff_norm.mpr <| by
            rw [norm_div, hnorm_eq, div_self (norm_ne_zero_iff.mpr hynz)]⟩
          refine ⟨t, ?_⟩
          ext i
          fin_cases i
          · change (y.val 0 / x.val 0) * x.val 0 = y.val 0
            exact div_mul_cancel₀ (y.val 0) hxnz
          · change (y.val 0 / x.val 0) * x.val 1 = y.val 1
            have hcross : y.val 0 * x.val 1 = y.val 1 * x.val 0 := by
              have hmul := congrArg (fun c : ℂ ↦ c * (x.val 0 * y.val 0)) hrat
              field_simp [hxnz, hynz] at hmul
              rw [mul_comm (y.val 0), mul_comm (y.val 1)]
              exact hmul
            calc (y.val 0 / x.val 0) * x.val 1 = (y.val 0 * x.val 1) / x.val 0 :=
              div_mul_eq_mul_div _ _ _
              _ = (y.val 1 * x.val 0) / x.val 0 := by rw [hcross]
              _ = y.val 1 := mul_div_cancel_right₀ (y.val 1) hxnz }
  have hswap_mem (x : S) : (EuclideanSpace.equiv (Fin 2) ℂ).symm ![x.val 1, x.val 0] ∈ S := by
    rw [mem_sphere_zero_iff_norm]
    have hsq : ‖(EuclideanSpace.equiv (Fin 2) ℂ).symm ![x.val 1, x.val 0]‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      change ‖x.val 1‖ ^ 2 + ‖x.val 0‖ ^ 2 = 1
      linarith [hnorm_sq x]
    nlinarith [norm_nonneg ((EuclideanSpace.equiv (Fin 2) ℂ).symm ![x.val 1, x.val 0])]
  let swapS : S ≃ₜ S :=
    { toFun := fun x ↦ ⟨(EuclideanSpace.equiv (Fin 2) ℂ).symm ![x.val 1, x.val 0], hswap_mem x⟩
      invFun := fun x ↦ ⟨(EuclideanSpace.equiv (Fin 2) ℂ).symm ![x.val 1, x.val 0], hswap_mem x⟩
      left_inv := fun x ↦ by
        apply Subtype.ext; ext i; fin_cases i <;> rfl
      right_inv := fun x ↦ by
        apply Subtype.ext; ext i; fin_cases i <;> rfl
      continuous_toFun := Continuous.subtype_mk
        ((EuclideanSpace.equiv (Fin 2) ℂ).symm.continuous.comp
          (continuous_pi fun i ↦ by
            fin_cases i
            · exact (EuclideanSpace.proj (1 : Fin 2)).continuous.comp continuous_subtypeVal
            · exact (EuclideanSpace.proj (0 : Fin 2)).continuous.comp continuous_subtypeVal))
        hswap_mem
      continuous_invFun := Continuous.subtype_mk
        ((EuclideanSpace.equiv (Fin 2) ℂ).symm.continuous.comp
          (continuous_pi fun i ↦ by
            fin_cases i
            · exact (EuclideanSpace.proj (1 : Fin 2)).continuous.comp continuous_subtypeVal
            · exact (EuclideanSpace.proj (0 : Fin 2)).continuous.comp continuous_subtypeVal))
        hswap_mem }
  have hswap_rel (x y : S) : r x y ↔ r (swapS x) (swapS y) := by
    constructor <;> rintro ⟨t, ht⟩ <;> refine ⟨t, ?_⟩ <;> ext i <;> fin_cases i
    · exact congrFun (congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ (v : Fin 2 → ℂ)) ht) 1
    · exact congrFun (congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ (v : Fin 2 → ℂ)) ht) 0
    · exact congrFun (congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ (v : Fin 2 → ℂ)) ht) 1
    · exact congrFun (congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ (v : Fin 2 → ℂ)) ht) 0
  let e1 : OpenPartialHomeomorph S SolidTorus := swapS.toOpenPartialHomeomorph.trans e0
  have he1_chart : IsSeifertChart r 0 1 e1 :=
    { source_saturated := fun x hx y hxy ↦
        ⟨trivial, he0_chart.source_saturated (swapS x) hx.2 (swapS y) ((hswap_rel x y).mp hxy)⟩
      target_saturated := fun a ha b hab ↦
        ⟨he0_chart.target_saturated a ha.1 b hab, trivial⟩
      rel_iff := fun x hx y hy ↦
        (hswap_rel x y).trans (he0_chart.rel_iff (swapS x) hx.2 (swapS y) hy.2) }
  rw [isSeifertFibered_iff]
  refine ⟨r, isSeifertFibration_iff.mpr fun x ↦ ?_⟩
  by_cases h0 : ‖x.val 1‖ < 2 * ‖x.val 0‖
  · exact ⟨0, 1, zero_lt_one, isCoprime_one_right, e0, h0, he0_chart⟩
  · have h1 : ‖x.val 0‖ < 2 * ‖x.val 1‖ := by
      by_contra hle
      push Not at h0 hle
      have hsq := hnorm_sq x
      have hx0 : ‖x.val 0‖ = 0 := by linarith [norm_nonneg (x.val 0), norm_nonneg (x.val 1)]
      have hx1 : ‖x.val 1‖ = 0 := by linarith [norm_nonneg (x.val 0), norm_nonneg (x.val 1)]
      rw [hx0, hx1] at hsq
      norm_num at hsq
    exact ⟨0, 1, zero_lt_one, isCoprime_one_right, e1, ⟨trivial, h1⟩, he1_chart⟩

/-- Under standard Lean axioms, a smooth diffeomorphism `Φ : M ≃ₘ^∞⟮I, J⟯ N` pulls back a complete
finite-volume hyperbolic metric on `N` to a complete finite-volume hyperbolic metric on `M`. -/
theorem isFiniteVolumeHyperbolic_of_diffeomorph
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E H'}
    {M : Type*} [TopologicalSpace M] [T3Space M] [PreconnectedSpace M] [LindelofSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M]
    {N : Type*} [TopologicalSpace N] [T3Space N] [PreconnectedSpace N] [LindelofSpace N]
    [ChartedSpace H' N] [IsManifold J ∞ N]
    (Φ : M ≃ₘ^∞⟮I, J⟯ N) (hN : IsFiniteVolumeHyperbolic J N) :
    IsFiniteVolumeHyperbolic I M := by
  let _ : MeasurableSpace M := borel M
  have _ : BorelSpace M := ⟨rfl⟩
  let _ : MeasurableSpace N := borel N
  have _ : BorelSpace N := ⟨rfl⟩
  rw [isFiniteVolumeHyperbolic_iff] at hN ⊢
  obtain ⟨g, hg_vol⟩ := hN
  have hΦ_smooth : ContMDiff I J (∞ + 1) Φ := by simpa using Φ.contMDiff
  have hΦ_inv : ∀ x, (mfderiv I J Φ x).IsInvertible := fun _ ↦ Φ.isInvertible_mfderiv (by simp)
  let g' : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x) :=
    g.metric.pullback Φ hΦ_smooth fun x ↦ (hΦ_inv x).injective
  let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) := ⟨g'.toRiemannianMetric⟩
  let _ : RiemannianBundle (fun y : N ↦ TangentSpace J y) := ⟨g.metric.toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle E (fun z : M ↦ TangentSpace I z) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
      (IB := I) (n := ∞) (F := E) (V := fun z : M ↦ TangentSpace I z)
  let _ : IsContinuousRiemannianBundle E (fun y : N ↦ TangentSpace J y) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
      (IB := J) (n := ∞) (F := E) (V := fun y : N ↦ TangentSpace J y)
  have hiso : IsLocalRiemannianIsometry I J Φ :=
    g.metric.isLocalRiemannianIsometry_pullback_of_isInvertible hΦ_smooth hΦ_inv
  have hg'_curv : g'.IsConstantCurvatureTensor (-1) := by
    rw [ContMDiffRiemannianMetric.isConstantCurvatureTensor_iff]
    intro x w u v
    apply (hΦ_inv x).injective
    rw [hiso.mfderiv_curvatureTensor x w u v, g.curvatureTensor_eq (Φ x)]
    simp only [map_smul, map_sub, hiso.inner_mfderiv]
  let Ψ : RiemannianIsometry I J M N :=
    { toDiffeomorph := Φ
      inner_mfderiv' := fun x v w ↦ hiso.inner_mfderiv x v w }
  have hg'_comp :
      @CompleteSpace M
        (MetricSpace.ofRiemannianMetric I M).toPseudoMetricSpace.toUniformSpace := by
    let mM : MetricSpace M := MetricSpace.ofRiemannianMetric I M
    let mN : MetricSpace N := MetricSpace.ofRiemannianMetric J N
    have _ : @CompleteSpace N mN.toPseudoMetricSpace.toUniformSpace := g.complete
    let iso : @IsometryEquiv M N mM.toPseudoMetricSpace.toPseudoEMetricSpace
        mN.toPseudoMetricSpace.toPseudoEMetricSpace :=
      @IsometryEquiv.mk M N mM.toPseudoMetricSpace.toPseudoEMetricSpace
        mN.toPseudoMetricSpace.toPseudoEMetricSpace Ψ.toDiffeomorph.toEquiv fun x y ↦ by
          change Manifold.riemannianEDist J (Ψ x) (Ψ y) = Manifold.riemannianEDist I x y
          exact Ψ.riemannianEDist_eq x y
    exact iso.symm.completeSpace_iff.mp ‹_›
  refine ⟨⟨g', hg'_comp, hg'_curv⟩, ?_⟩
  rw [HyperbolicMetric.hasFiniteVolume_iff] at hg_vol ⊢
  have hmp : MeasurePreserving Ψ (riemannianVolume I M) (riemannianVolume J N) :=
    Ψ.measurePreserving_riemannianVolume
  have _ : IsFiniteMeasure (riemannianVolume J N) := hg_vol
  refine ⟨?_⟩
  have hpre : Ψ ⁻¹' (univ : Set N) = univ := rfl
  rw [← hpre, hmp.measure_preimage MeasurableSet.univ.nullMeasurableSet]
  exact measure_lt_top (riemannianVolume J N) univ

/-- Under standard Lean axioms, a smooth diffeomorphism carries a geometric torus decomposition to
a geometric torus decomposition. -/
theorem IsGeometricTorusDecomposition.diffeomorph_comp
    {M N : Type*} [TopologicalSpace M] [T3Space M] [SecondCountableTopology M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    [TopologicalSpace N] [T3Space N] [SecondCountableTopology N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
    {ι : Type*} {T : ι → C(Circle × Circle, M)}
    (hT : IsGeometricTorusDecomposition T) (Φ : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ N) :
    IsGeometricTorusDecomposition (fun i ↦ Φ.toHomeomorph.toContinuousMap.comp (T i)) where
  finite := hT.finite
  isLocallyFlat i := (hT.isLocallyFlat i).homeomorph_comp Φ.toHomeomorph
  isIncompressible i :=
    (isIncompressible_of_leftInverse (f := Φ.toHomeomorph.toContinuousMap)
      (r := Φ.toHomeomorph.symm.toContinuousMap) (by ext; simp)).comp (hT.isIncompressible i)
  pairwise_disjoint i j hij := by
    change Disjoint (range (Φ.toHomeomorph.toContinuousMap.comp (T i)))
      (range (Φ.toHomeomorph.toContinuousMap.comp (T j)))
    rw [ContinuousMap.coe_comp, ContinuousMap.coe_comp, range_comp, range_comp]
    exact Set.disjoint_image_of_injective Φ.toHomeomorph.injective (hT.pairwise_disjoint hij)
  isSeifertFibered_or_isFiniteVolumeHyperbolic y hy V hV := by
    have hunion : (⋃ i, range (Φ.toHomeomorph.toContinuousMap.comp (T i))) =
        Φ.toHomeomorph '' (⋃ i, range (T i)) := by
      ext z; simp [image_iUnion, range_comp]
    have hx : Φ.symm y ∉ ⋃ i, range (T i) := fun h ↦ hy (hunion ▸ ⟨Φ.symm y, h, by simp⟩)
    have hV_pre : (Φ.toHomeomorph ⁻¹' (V : Set N)) =
        connectedComponentIn (⋃ i, range (T i))ᶜ (Φ.symm y) := by
      have himg : Φ.toHomeomorph '' connectedComponentIn (⋃ i, range (T i))ᶜ (Φ.symm y) =
          connectedComponentIn (Φ.toHomeomorph '' (⋃ i, range (T i))ᶜ) y := by
        simpa using Φ.toHomeomorph.image_connectedComponentIn (s := (⋃ i, range (T i))ᶜ) hx
      rw [hV, hunion, ← Homeomorph.image_compl, ← himg, Φ.toHomeomorph.preimage_image]
    let U : Opens M := ⟨Φ.toHomeomorph ⁻¹' (V : Set N), V.isOpen.preimage Φ.toHomeomorph.continuous⟩
    have hU : (U : Set M) = connectedComponentIn (⋃ i, range (T i))ᶜ (Φ.symm y) := hV_pre
    have _ : PreconnectedSpace U :=
      Subtype.preconnectedSpace (hU ▸ isPreconnected_connectedComponentIn)
    have _ : PreconnectedSpace V :=
      Subtype.preconnectedSpace (hV ▸ isPreconnected_connectedComponentIn)
    let eUV : V ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ U :=
      { toFun := fun v ↦ ⟨Φ.symm v.val, by change Φ.toHomeomorph (Φ.symm v.val) ∈ (V : Set N); simp⟩
        invFun := fun u ↦ ⟨Φ u.val, u.property⟩
        left_inv := fun v ↦ Subtype.ext (by simp)
        right_inv := fun u ↦ Subtype.ext (by simp)
        contMDiff_toFun :=
          (TauCeti.ContMDiff.subtypeVal_comp_iff U _).mp
            (Φ.symm.contMDiff.comp (contMDiff_subtypeVal (U := V)))
        contMDiff_invFun :=
          (TauCeti.ContMDiff.subtypeVal_comp_iff V _).mp
            (Φ.contMDiff.comp (contMDiff_subtypeVal (U := U))) }
    rcases hT.isSeifertFibered_or_isFiniteVolumeHyperbolic (Φ.symm y) hx U hU with hS | hH
    · exact Or.inl (eUV.toHomeomorph.isSeifertFibered_iff.mpr hS)
    · exact Or.inr (isFiniteVolumeHyperbolic_of_diffeomorph eUV hH)

/-- Under standard Lean axioms, a homeomorphism preserves `IsTorusDecomposition`. -/
private theorem isTorusDecomposition_homeomorph_comp
    {M N : Type*} [TopologicalSpace M] [TopologicalSpace N] {ι : Type*}
    {T : ι → C(Circle × Circle, M)} (hT : IsTorusDecomposition T) (e : M ≃ₜ N) :
    IsTorusDecomposition (fun i ↦ e.toContinuousMap.comp (T i)) where
  finite := hT.finite
  isLocallyFlat i := (hT.isLocallyFlat i).homeomorph_comp e
  isIncompressible i :=
    (isIncompressible_of_leftInverse (f := e.toContinuousMap)
      (r := e.symm.toContinuousMap) (by ext; simp)).comp (hT.isIncompressible i)
  pairwise_disjoint i j hij := by
    change Disjoint (range (e.toContinuousMap.comp (T i))) (range (e.toContinuousMap.comp (T j)))
    rw [ContinuousMap.coe_comp, ContinuousMap.coe_comp, range_comp, range_comp]
    exact Set.disjoint_image_of_injective e.injective (hT.pairwise_disjoint hij)
  isSeifertFibered_or_isAtoroidal y hy V hV := by
    have hunion : (⋃ i, range (e.toContinuousMap.comp (T i))) = e '' (⋃ i, range (T i)) := by
      ext z; simp [image_iUnion, range_comp]
    have hx : e.symm y ∉ ⋃ i, range (T i) := fun h ↦
      hy (hunion ▸ ⟨e.symm y, h, e.apply_symm_apply y⟩)
    let U : Opens M := ⟨e ⁻¹' (V : Set N), V.isOpen.preimage e.continuous⟩
    have hU : (U : Set M) = connectedComponentIn (⋃ i, range (T i))ᶜ (e.symm y) := by
      have himg : e '' connectedComponentIn (⋃ i, range (T i))ᶜ (e.symm y) =
          connectedComponentIn (e '' (⋃ i, range (T i))ᶜ) y := by
        simpa using e.image_connectedComponentIn (s := (⋃ i, range (T i))ᶜ) hx
      change e ⁻¹' (V : Set N) = _
      rw [hV, hunion, ← Homeomorph.image_compl, ← himg, e.preimage_image]
    let eUV : U ≃ₜ V :=
      { toFun := fun u ↦ ⟨e u.val, u.property⟩
        invFun := fun v ↦ ⟨e.symm v.val, by change e (e.symm v.val) ∈ (V : Set N); simp⟩
        left_inv := fun u ↦ Subtype.ext (e.symm_apply_apply u.val)
        right_inv := fun v ↦ Subtype.ext (e.apply_symm_apply v.val)
        continuous_toFun :=
          (e.continuous.comp continuous_subtypeVal).subtype_mk fun u ↦ u.property
        continuous_invFun := (e.symm.continuous.comp continuous_subtypeVal).subtype_mk
          fun v ↦ by change e (e.symm v.val) ∈ (V : Set N); simp }
    exact (hT.isSeifertFibered_or_isAtoroidal (e.symm y) hx U hU).imp
      eUV.isSeifertFibered_iff.mp eUV.isAtoroidal_iff.mp

/-- Under standard Lean axioms, a homeomorphism preserves `IsJSJDecomposition`. -/
private theorem isJSJDecomposition_homeomorph_comp
    {M N : Type*} [TopologicalSpace M] [TopologicalSpace N] {ι : Type*}
    {T : ι → C(Circle × Circle, M)} (hT : IsJSJDecomposition T) (e : M ≃ₜ N) :
    IsJSJDecomposition (fun i ↦ e.toContinuousMap.comp (T i)) where
  isTorusDecomposition := isTorusDecomposition_homeomorph_comp hT.isTorusDecomposition e
  eq_univ_of_isTorusDecomposition s hs := by
    apply hT.eq_univ_of_isTorusDecomposition s
    have hback := isTorusDecomposition_homeomorph_comp hs e.symm
    have hfun : (fun i : s ↦ e.symm.toContinuousMap.comp (e.toContinuousMap.comp (T i))) =
        fun i : s ↦ T i := by
      funext i; ext x; simp
    rwa [hfun] at hback

/-- Under standard Lean axioms, `HasCanonicalGeometricJSJDecomposition` is invariant under smooth
diffeomorphism. -/
theorem HasCanonicalGeometricJSJDecomposition.of_diffeomorph
    {P Q : Type u} [TopologicalSpace P] [T3Space P] [SecondCountableTopology P]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) P] [IsManifold (𝓡 3) ∞ P]
    [TopologicalSpace Q] [T3Space Q] [SecondCountableTopology Q]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Q] [IsManifold (𝓡 3) ∞ Q]
    (hP : HasCanonicalGeometricJSJDecomposition P) (Φ : P ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ Q) :
    HasCanonicalGeometricJSJDecomposition Q := by
  obtain ⟨⟨n, T, hJSJ, hGeom, hStruct⟩, hUniq⟩ := hP
  refine ⟨⟨n, fun i ↦ Φ.toHomeomorph.toContinuousMap.comp (T i),
    isJSJDecomposition_homeomorph_comp hJSJ Φ.toHomeomorph,
    IsGeometricTorusDecomposition.diffeomorph_comp hGeom Φ, fun y hy V hV ↦ ?_⟩,
    fun n₁ n₂ T₁ T₂ hT₁ hT₂ ↦ ?_⟩
  · have hunion : (⋃ i, range (Φ.toHomeomorph.toContinuousMap.comp (T i))) =
        Φ.toHomeomorph '' (⋃ i, range (T i)) := by
      ext z; simp [image_iUnion, range_comp]
    have hx : Φ.symm y ∉ ⋃ i, range (T i) := fun h ↦ hy (hunion ▸ ⟨Φ.symm y, h, by simp⟩)
    let U : Opens P := ⟨Φ.toHomeomorph ⁻¹' (V : Set Q), V.isOpen.preimage Φ.toHomeomorph.continuous⟩
    have hU : (U : Set P) = connectedComponentIn (⋃ i, range (T i))ᶜ (Φ.symm y) := by
      have himg : Φ.toHomeomorph '' connectedComponentIn (⋃ i, range (T i))ᶜ (Φ.symm y) =
          connectedComponentIn (Φ.toHomeomorph '' (⋃ i, range (T i))ᶜ) y := by
        simpa using Φ.toHomeomorph.image_connectedComponentIn (s := (⋃ i, range (T i))ᶜ) hx
      change Φ.toHomeomorph ⁻¹' (V : Set Q) = _
      rw [hV, hunion, ← Homeomorph.image_compl, ← himg, Φ.toHomeomorph.preimage_image]
    let eUV : U ≃ₜ V :=
      { toFun := fun u ↦ ⟨Φ u.val, u.property⟩
        invFun := fun v ↦
          ⟨Φ.symm v.val, by change Φ.toHomeomorph (Φ.symm v.val) ∈ (V : Set Q); simp⟩
        left_inv := fun u ↦ Subtype.ext (by simp)
        right_inv := fun v ↦ Subtype.ext (by simp)
        continuous_toFun :=
          (Φ.toHomeomorph.continuous.comp continuous_subtypeVal).subtype_mk fun u ↦ u.property
        continuous_invFun := (Φ.toHomeomorph.symm.continuous.comp continuous_subtypeVal).subtype_mk
          fun v ↦ by change Φ.toHomeomorph (Φ.symm v.val) ∈ (V : Set Q); simp }
    obtain ⟨G, hG⟩ := hStruct (Φ.symm y) hx U hU
    exact ⟨G, eUV.hasGeometricStructure_iff.mp hG⟩
  · obtain ⟨Ψ, hΨ⟩ := hUniq n₁ n₂
      (fun i ↦ Φ.toHomeomorph.symm.toContinuousMap.comp (T₁ i))
      (fun j ↦ Φ.toHomeomorph.symm.toContinuousMap.comp (T₂ j))
      (isJSJDecomposition_homeomorph_comp hT₁ Φ.toHomeomorph.symm)
      (isJSJDecomposition_homeomorph_comp hT₂ Φ.toHomeomorph.symm)
    let e := Φ.toHomeomorph
    let H : AmbientIsotopy Q :=
      { toFun := fun p ↦ e (Ψ.toContinuousMap (p.1, e.symm p.2))
        continuous_toFun := e.continuous.comp
          (Ψ.toContinuousMap.continuous.comp
            (continuous_fst.prodMk (e.symm.continuous.comp continuous_snd)))
        isHomeomorph_total' := by
          have hcomp : (fun p : unitInterval × Q ↦ (p.1, e (Ψ.toContinuousMap (p.1, e.symm p.2)))) =
              ((Homeomorph.refl unitInterval).prodCongr e) ∘ Ψ.totalMap ∘
                ((Homeomorph.refl unitInterval).prodCongr e.symm) := by
            funext ⟨t, q⟩
            simp [AmbientIsotopy.totalMap_apply]
          rw [hcomp]
          exact ((Homeomorph.refl unitInterval).prodCongr e).isHomeomorph.comp
            (Ψ.isHomeomorph_total.comp
              ((Homeomorph.refl unitInterval).prodCongr e.symm).isHomeomorph)
        map_zero_left' := fun q ↦ by simp }
    refine ⟨H, ?_⟩
    have hU1 : (⋃ i, range (e.symm.toContinuousMap.comp (T₁ i))) =
        e.symm '' (⋃ i, range (T₁ i)) := by
      ext x; simp [image_iUnion, range_comp]
    have hU2 : (⋃ j, range (e.symm.toContinuousMap.comp (T₂ j))) =
        e.symm '' (⋃ j, range (T₂ j)) := by
      ext x; simp [image_iUnion, range_comp]
    rw [hU1, hU2] at hΨ
    have hfinal : ∀ q, H.final q = e (Ψ.final (e.symm q)) := fun q ↦ by
      simp [AmbientIsotopy.final_apply, H]
    ext z
    constructor
    · rintro ⟨q, hq, rfl⟩
      rw [hfinal]
      have hmem : Ψ.final (e.symm q) ∈ e.symm '' (⋃ j, range (T₂ j)) :=
        hΨ ▸ ⟨e.symm q, ⟨q, hq, rfl⟩, rfl⟩
      obtain ⟨w, hw, hwEq⟩ := hmem
      rwa [← hwEq, e.apply_symm_apply]
    · intro hz
      have hmem : e.symm z ∈ Ψ.final '' (e.symm '' (⋃ i, range (T₁ i))) :=
        hΨ.symm ▸ ⟨z, hz, rfl⟩
      obtain ⟨p, ⟨q, hq, rfl⟩, hpEq⟩ := hmem
      refine ⟨q, hq, ?_⟩
      rw [hfinal, hpEq, e.apply_symm_apply]

/-- Under standard Lean axioms, a connected smooth `3`-manifold that is Seifert-fibered and carries
a Thurston geometric structure admits the empty (`n = 0`) canonical geometric JSJ decomposition. -/
theorem hasCanonicalGeometricJSJDecomposition_of_isSeifertFibered_of_hasGeometricStructure
    {P : Type u} [TopologicalSpace P] [T3Space P] [SecondCountableTopology P]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) P] [IsManifold (𝓡 3) ∞ P] [ConnectedSpace P]
    (hSeif : IsSeifertFibered P) {G : ModelGeometry} (hG : HasGeometricStructure P G) :
    HasCanonicalGeometricJSJDecomposition P := by
  refine ⟨⟨0, Fin.elim0, isJSJDecomposition_of_isEmpty (Or.inl hSeif) Fin.elim0,
    isGeometricTorusDecomposition_of_isEmpty_of_isSeifertFibered hSeif, fun _ _ U hU ↦ ?_⟩,
    fun n n' T T' hT hT' ↦ ?_⟩
  · have hU' : (U : Set P) = univ := by
      rw [hU, iUnion_of_empty, compl_empty, connectedComponentIn_univ,
        PreconnectedSpace.connectedComponent_eq_univ]
    exact ⟨G,
      ((Homeomorph.setCongr hU').trans (Homeomorph.Set.univ P)).hasGeometricStructure_iff.mpr hG⟩
  · have hn : IsEmpty (Fin n) := by
      have hsub : (∅ : Set (Fin n)) = univ :=
        hT.eq_univ_of_isTorusDecomposition ∅
          (isTorusDecomposition_of_isEmpty (Or.inl hSeif) fun i : (∅ : Set (Fin n)) ↦ T i)
      exact ⟨fun i ↦ by
        have : i ∈ (∅ : Set (Fin n)) := hsub.symm ▸ mem_univ i
        exact this⟩
    have hn' : IsEmpty (Fin n') := by
      have hsub : (∅ : Set (Fin n')) = univ :=
        hT'.eq_univ_of_isTorusDecomposition ∅
          (isTorusDecomposition_of_isEmpty (Or.inl hSeif) fun i : (∅ : Set (Fin n')) ↦ T' i)
      exact ⟨fun i ↦ by
        have : i ∈ (∅ : Set (Fin n')) := hsub.symm ▸ mem_univ i
        exact this⟩
    exact ⟨AmbientIsotopy.refl P, by simp [iUnion_of_empty]⟩

/-- Under standard Lean axioms, among Thurston's eight model geometries (`TauCeti.ModelGeometry`),
only the spherical geometry `.spherical` has a compact model space. -/
theorem compactSpace_modelGeometry_eq_spherical {G : ModelGeometry}
    (h : CompactSpace G.Space) : G = .spherical := by
  cases G with
  | spherical => rfl
  | euclidean =>
    exact (not_compactSpace_iff.mpr (inferInstance : NoncompactSpace (EuclideanSpace ℝ (Fin 3)))
      h).elim
  | hyperbolic =>
    have hcont : Continuous (UpperHalfSpace.height (E := EuclideanSpace ℝ (Fin 2))) := by
      convert (WithLp.continuous_snd 2 (EuclideanSpace ℝ (Fin 2)) ℝ).comp
        UpperHalfSpace.contMDiff_coe.continuous using 1
      funext x
      exact (UpperHalfSpace.snd_coe x).symm
    obtain ⟨b, hb⟩ := (isCompact_range hcont).bddAbove
    have hpos : 0 < max b 0 + 1 := by linarith [le_max_right b 0]
    let p : UpperHalfSpace (EuclideanSpace ℝ (Fin 2)) :=
      UpperHalfSpace.mk (WithLp.toLp 2 (0, max b 0 + 1)) hpos
    have hle : max b 0 + 1 ≤ b :=
      hb ⟨p, UpperHalfSpace.height_mk (WithLp.toLp 2 (0, max b 0 + 1)) hpos⟩
    linarith [le_max_left b 0]
  | sphereProd =>
    have hR : CompactSpace ℝ :=
      (Prod.snd_surjective (α := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (β := ℝ)).compactSpace
        continuous_snd
    exact (not_compactSpace_iff.mpr (inferInstance : NoncompactSpace ℝ) hR).elim
  | hyperbolicProd =>
    have hR : CompactSpace ℝ :=
      (Prod.snd_surjective (α := UpperHalfSpace ℝ) (β := ℝ)).compactSpace continuous_snd
    exact (not_compactSpace_iff.mpr (inferInstance : NoncompactSpace ℝ) hR).elim
  | sl2Tilde =>
    have hR : CompactSpace (ℝ × ℝ × ℝ) :=
      SL2Tilde.toProdDiffeomorph.toHomeomorph.surjective.compactSpace
        SL2Tilde.toProdDiffeomorph.toHomeomorph.continuous
    exact (not_compactSpace_iff.mpr (inferInstance : NoncompactSpace (ℝ × ℝ × ℝ)) hR).elim
  | nil =>
    have hR : CompactSpace (ℝ × ℝ × ℝ) :=
      Nil.toProdDiffeomorph.toHomeomorph.surjective.compactSpace
        Nil.toProdDiffeomorph.toHomeomorph.continuous
    exact (not_compactSpace_iff.mpr (inferInstance : NoncompactSpace (ℝ × ℝ × ℝ)) hR).elim
  | sol =>
    have hR : CompactSpace (ℝ × ℝ × ℝ) :=
      Sol.toProdDiffeomorph.toHomeomorph.surjective.compactSpace
        Sol.toProdDiffeomorph.toHomeomorph.continuous
    exact (not_compactSpace_iff.mpr (inferInstance : NoncompactSpace (ℝ × ℝ × ℝ)) hR).elim

/-- Under standard Lean axioms, a compact connected smooth `3`-manifold with finite fundamental
group that admits a canonical geometric JSJ decomposition must carry a spherical geometric
structure (`G = .spherical`). -/
theorem hasGeometricStructure_spherical_of_hasCanonicalGeometricJSJDecomposition_of_finite_pi1
    {P : Type u} [TopologicalSpace P] [T2Space P] [CompactSpace P] [ConnectedSpace P]
    [SecondCountableTopology P] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) P] [IsManifold (𝓡 3) ∞ P]
    (hDecomp : HasCanonicalGeometricJSJDecomposition P)
    (hfin : ∀ x : P, Finite (FundamentalGroup P x)) :
    HasGeometricStructure P .spherical := by
  have hAtor : IsAtoroidal P := by
    rw [isAtoroidal_iff]
    intro S _ hS
    let i : C(Circle, Circle × Circle) :=
      ContinuousMap.prodMk (ContinuousMap.id Circle) (ContinuousMap.const Circle (1 : Circle))
    have _ : Finite (FundamentalGroup P (S (i 1))) := hfin (S (i 1))
    have _ : Finite (FundamentalGroup (Circle × Circle) (i 1)) :=
      Finite.of_injective _ (hS.fundamentalGroup_injective (i 1))
    have hi_inc : IsIncompressible i :=
      isIncompressible_of_leftInverse (f := i) (r := ContinuousMap.fst) rfl
    have _ : Finite (FundamentalGroup Circle 1) :=
      Finite.of_injective _ (hi_inc.fundamentalGroup_injective 1)
    have _ : Finite (Multiplicative ℤ) :=
      Finite.of_equiv _ (Circle.fundamentalGroupMulEquiv (1 : Circle)).toEquiv
    exact (not_finite (Multiplicative ℤ)).elim
  obtain ⟨⟨n, T, hJSJ, _, hStruct⟩, _⟩ := hDecomp
  have hn : IsEmpty (Fin n) := by
    have hsub : (∅ : Set (Fin n)) = univ :=
      hJSJ.eq_univ_of_isTorusDecomposition ∅
        (isTorusDecomposition_of_isEmpty (Or.inr hAtor) fun i : (∅ : Set (Fin n)) ↦ T i)
    exact ⟨fun i ↦ by
      have : i ∈ (∅ : Set (Fin n)) := hsub.symm ▸ mem_univ i
      exact this⟩
  let x₀ : P := Classical.arbitrary P
  have hx₀ : x₀ ∉ ⋃ i, range (T i) := by simp [iUnion_of_empty]
  have htop : ((⊤ : Opens P) : Set P) = connectedComponentIn (⋃ i, range (T i))ᶜ x₀ := by
    simp [iUnion_of_empty, connectedComponentIn_univ,
      PreconnectedSpace.connectedComponent_eq_univ]
  obtain ⟨G, hG_top⟩ := hStruct x₀ hx₀ ⊤ htop
  have hG : HasGeometricStructure P G :=
    (Homeomorph.Set.univ P).hasGeometricStructure_iff.mp hG_top
  have _ : LocallyPathConnectedSpace P := hG.locallyPathConnectedSpace
  have _ : SemilocallySimplyConnectedSpace P := hG.semilocallySimplyConnectedSpace
  have _ : Finite (FundamentalGroup P x₀) := hfin x₀
  have _ : CompactSpace (UniversalCover x₀) :=
    UniversalCover.compactSpace_of_finite_fundamentalGroup x₀
  obtain ⟨_, _, _, _, _, _, e, -, -⟩ := hG.exists_homeomorph_universalCover x₀
  have hcomp : CompactSpace G.Space := e.symm.surjective.compactSpace e.symm.continuous
  rwa [compactSpace_modelGeometry_eq_spherical hcomp] at hG

end CanonicalGeometricJSJ

/-! ### 2. Shared 3-Manifold Connected-Sum Sphere Unit Law and Irreducible Splitting -/

namespace GeometrizationDecomposition

/-- Under standard Lean axioms, **sphere connected-sum unit law**: if `M` is a smooth `3`-manifold
presented as a connected sum `M ≃ P # S³` where `P` is a Hausdorff, connected, orientable smooth
`3`-manifold, then `M` is smoothly diffeomorphic to `P`. -/
theorem nonempty_diffeomorph_of_isConnectedSumOf_sphere
    {M P : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [TopologicalSpace P] [T2Space P] [ConnectedSpace P]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) P] [IsManifold (𝓡 3) ∞ P] [Orientable (𝓡 3) P]
    (h : IsConnectedSumOf (𝓡 3) ⊤ M P (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    Nonempty (M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ P) := by
  have _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨by simp⟩
  exact h.nonempty_diffeomorph_left_of_sphere (F := EuclideanSpace ℝ (Fin 4)) (by omega)
    (Diffeomorph.refl (𝓡 3) _ ∞)

end GeometrizationDecomposition

/-! ### 3. Base-Case Witnesses and Hypothesis-Sharpness Checks (under standard Lean axioms) -/

section BaseCasesAndSharpness

/-- Under standard Lean axioms, base-case witness: the round `3`-sphere `S³ ⊆ ℝ⁴` admits the empty
canonical geometric JSJ decomposition (Hopf Seifert fibration + spherical model geometry). -/
theorem hasCanonicalGeometricJSJDecomposition_sphere_three :
    HasCanonicalGeometricJSJDecomposition (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
  have _ : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    isConnected_iff_connectedSpace.mp
      (isConnected_sphere (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num)
        0 zero_le_one)
  exact hasCanonicalGeometricJSJDecomposition_of_isSeifertFibered_of_hasGeometricStructure
    isSeifertFibered_sphere_three (hasGeometricStructure_space .spherical)

/-- Under standard Lean axioms, base-case witness for `perelman_prime_jsj_geometrization` on `S³`
(the empty prime sum `k = 0`). -/
private theorem sphere_three_prime_jsj_geometrization_witness :
    ∃ (k : ℕ) (P : Fin k → Type) (_ : ∀ i, TopologicalSpace (P i)) (_ : ∀ i, T2Space (P i))
      (_ : ∀ i, CompactSpace (P i)) (_ : ∀ i, ConnectedSpace (P i))
      (_ : ∀ i, SecondCountableTopology (P i))
      (_ : ∀ i, ChartedSpace (EuclideanSpace ℝ (Fin 3)) (P i))
      (_ : ∀ i, IsManifold (𝓡 3) ∞ (P i)) (_ : ∀ i, Orientable (𝓡 3) (P i)),
      (∀ i, IsPrimeManifold 3 (P i)) ∧
        IsIteratedConnectedSum 3 P (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∧
        (∀ i, HasCanonicalGeometricJSJDecomposition (P i)) :=
  ⟨0, Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0,
    fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0,
    fun i ↦ i.elim0,
    (@isIteratedConnectedSum_zero_iff 3 (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) _ _ Fin.elim0
      (fun i ↦ i.elim0) (fun i ↦ i.elim0) (fun i ↦ i.elim0)).mpr ⟨Diffeomorph.refl (𝓡 3) _ ∞⟩,
    fun i ↦ i.elim0⟩

/-- Under standard Lean axioms, **model-geometry compactness sharpness**: every non-spherical
Thurston model geometry `G ≠ .spherical` has a non-compact model space `G.Space`. -/
theorem not_compactSpace_modelGeometry_of_ne_spherical {G : ModelGeometry}
    (hG : G ≠ .spherical) : ¬ CompactSpace G.Space := fun h ↦
  hG (compactSpace_modelGeometry_eq_spherical h)

/-- Under standard Lean axioms, **compactness sharpness**: `ℝ³` is connected, orientable, and
smooth, yet is non-compact and therefore fails the closedness hypothesis of
`perelman_prime_jsj_geometrization`. -/
theorem not_compactSpace_euclideanSpace_three_geometrization :
    ¬ CompactSpace (EuclideanSpace ℝ (Fin 3)) :=
  not_compactSpace_iff.mpr inferInstance

/-- Under standard Lean axioms, **connectedness sharpness**: `Bool × S³` is a compact smooth
`3`-manifold, yet is disconnected and therefore fails the connectedness hypothesis of
`perelman_prime_jsj_geometrization`. -/
theorem not_connectedSpace_bool_prod_sphere_three_geometrization :
    ¬ ConnectedSpace (Bool × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
  intro h
  have _ : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    NormedSpace.sphere_nonempty_rclike ℝ zero_le_one
  have _ : ConnectedSpace Bool :=
    (Prod.fst_surjective (β := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)).connectedSpace
      continuous_fst
  have hne : (true : Bool) = false := by
    have htop := (isClopen_discrete ({true} : Set Bool)).eq_univ (Set.singleton_nonempty true)
    exact (htop ▸ Set.mem_univ false : false ∈ ({true} : Set Bool)).symm
  cases hne

end BaseCasesAndSharpness

/-! ### 4. Canonical Thurston–Perelman Geometrization Megatheorem -/

section Megatheorem

/-- **Thurston–Perelman Geometrization Theorem (Prime–JSJ–Thurston-8-Geometries Decomposition)**:
every closed, connected, orientable smooth `3`-manifold `M` admits a finite prime connected-sum
decomposition `M ≃ P 0 # ⋯ # P (k - 1)` (with `k = 0` representing `S³`) into closed, connected,
orientable, prime smooth `3`-manifolds `P i`, each admitting a canonical minimal JSJ torus
decomposition `T` (unique up to ambient isotopy) that is simultaneously a geometric torus
decomposition whose complementary components are Seifert-fibered or finite-volume hyperbolic and
each carry a complete geometric structure modelled on one of Thurston's eight geometries
(`TauCeti.ModelGeometry`).

Justification: Proving the combined Kneser–Milnor prime decomposition, Jaco–Shalen–Johannson
canonical torus decomposition, and Perelman's Ricci-flow-with-surgery resolution of Thurston's
geometrization conjecture requires >10,000 LOC of absent 3-manifold normal-surface theory, Ricci
flow with surgery, `κ`-noncollapsing, and Alexandrov collapsing infrastructure.

References:
- H. Kneser, *Geschlossene Flächen in dreidimensionalen Mannigfaltigkeiten*, Jahresber. Deutsch.
  Math.-Verein. **38** (1929), 248–260 (zbMATH: `2570474`).
- J. Milnor, *A unique decomposition theorem for 3-manifolds*, Amer. J. Math. **84** (1962), 1–7,
  Theorems 1–2 (`doi:10.2307/2372800`).
- W. H. Jaco and P. B. Shalen, *Seifert fibered spaces in 3-manifolds*, Mem. Amer. Math. Soc. **21**
  (1979), no. 220 (`doi:10.1090/memo/0220`).
- K. Johannson, *Homotopy Equivalences of 3-Manifolds with Boundaries*, Lecture Notes in Math.
  **761**, Springer-Verlag, Berlin, 1979 (`doi:10.1007/BFb0085406`).
- W. P. Thurston, *Three dimensional manifolds, Kleinian groups and hyperbolic geometry*, Bull.
  Amer. Math. Soc. (N.S.) **6** (1982), 357–381 (`doi:10.1090/S0273-0979-1982-15003-0`).
- P. Scott, *The geometries of 3-manifolds*, Bull. London Math. Soc. **15** (1983), 401–487,
  Theorem 5.3 (`doi:10.1112/blms/15.5.401`).
- H.-D. Cao and X.-P. Zhu, *A complete proof of the Poincaré and geometrization conjectures —
  application of the Hamilton–Perelman theory of the Ricci flow*, Asian J. Math. **10** (2006),
  no. 2, 165–492 (`doi:10.4310/AJM.2006.v10.n2.a2`).
- B. Kleiner and J. Lott, *Notes on Perelman's papers*, Geom. Topol. **12** (2008), 2587–2855
  (`doi:10.2140/gt.2008.12.2587`).
- L. Bessières, G. Besson, M. Boileau, S. Maillot, and J. Porti, *Geometrisation of 3-Manifolds*,
  EMS Tracts in Mathematics **13**, European Mathematical Society, 2010 (`doi:10.4171/082`).
- J. Morgan and G. Tian, *The Geometrization Conjecture*, Clay Mathematics Monographs **5**,
  Amer. Math. Soc., Providence, RI, 2014, Chapters 0–1 (ISBN `978-0-8218-5201-9`). -/
megatheorem perelman_prime_jsj_geometrization
    (M : Type u) [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [Orientable (𝓡 3) M] :
    ∃ (k : ℕ) (P : Fin k → Type u) (_ : ∀ i, TopologicalSpace (P i)) (_ : ∀ i, T2Space (P i))
      (_ : ∀ i, CompactSpace (P i)) (_ : ∀ i, ConnectedSpace (P i))
      (_ : ∀ i, SecondCountableTopology (P i))
      (_ : ∀ i, ChartedSpace (EuclideanSpace ℝ (Fin 3)) (P i))
      (_ : ∀ i, IsManifold (𝓡 3) ∞ (P i)) (_ : ∀ i, Orientable (𝓡 3) (P i)),
      (∀ i, IsPrimeManifold 3 (P i)) ∧
        IsIteratedConnectedSum 3 P M ∧
        (∀ i, HasCanonicalGeometricJSJDecomposition (P i))

end Megatheorem

end PaperLib.Topology.Manifold
