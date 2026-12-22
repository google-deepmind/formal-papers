/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

public import PaperLib.AlgebraicGeometry.Toric.PolygonCurveBertini.ToricCurveProper
public import TauCeti.AlgebraicGeometry.Curves.Category
public import TauCeti.AlgebraicGeometry.Curves.TwoChartModel.AntiEquivalence
public import TauCeti.AlgebraicGeometry.Morphisms.QuasiCompact
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Regular
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension
public import TauCeti.RingTheory.Smooth.Hypersurface
public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.Noetherian

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.Nullstellensatz

/-!
# Smoothness, Integrality, Properness, and Projective Curve Model of Toric Curves

Given a planar lattice polygon with `PlanarLatticePolygon S L` and a nondegenerate, irreducible
Laurent polynomial `f = ∑_{m ∈ L} c_m χ^m`, this module proves that the closed subscheme
`X := (toricCurveIdealSheaf Φ hne f).subscheme` of the normal-fan toric surface is:

1. Smooth of relative dimension `1` over `ℂ`, hence regular with discrete valuation rings at all
   codimension-one points and topological Krull dimension `1`;
2. Integral, with function field `ℂ`-isomorphic to
   `FractionRing (AddMonoidAlgebra ℂ (Fin 2 → ℤ) ⧸ Ideal.span {f})`;
3. Proper over `ℂ`, via `valuativeCriterion_toricCurve`;
4. Therefore isomorphic over `ℂ` to a regular projective curve `C : RegularProjectiveCurveCat ℂ`.

## References

* A. G. Khovanskii, *Newton polyhedra and toroidal varieties*, Functional Analysis and Its
  Applications **11** (1977), 289–296.
* D. A. Cox, J. B. Little, and H. K. Schenck, *Toric Varieties*, Graduate Studies in Mathematics
  **124**, AMS, 2011, Section 10.5.
* Stacks Project, Tags `00T7` and `0BX5`.
-/

public section

open AlgebraicGeometry CategoryTheory Multiplicative MvPolynomial TauCeti
open TauCeti.AlgebraicGeometry TauCeti.Toric
open scoped Pointwise

namespace PaperLib.AlgebraicGeometry

/-! ### 1. Ray-Chart Smoothness and Regularity -/

/-- Commutativity of localization away from `X 1` with quotient by a principal ideal `(P)`. -/
private noncomputable def locAwayQuotEquiv (P : MvPolynomial (Fin 2) ℂ) :
    let A := MvPolynomial (Fin 2) ℂ
    let T := Localization.Away (X (1 : Fin 2) : A)
    (T ⧸ Ideal.span {(algebraMap A T P)}) ≃ₐ[ℂ]
      Localization.Away (Ideal.Quotient.mk (Ideal.span {P}) (X (1 : Fin 2) : A)) := by
  let A := MvPolynomial (Fin 2) ℂ
  let T := Localization.Away (X (1 : Fin 2) : A)
  let Q := A ⧸ Ideal.span {P}
  let q : A →+* Q := Ideal.Quotient.mk (Ideal.span {P})
  let S := Localization.Away (q (X 1))
  let toS : A →ₐ[ℂ] S := (IsScalarTower.toAlgHom ℂ Q S).comp (Ideal.Quotient.mkₐ ℂ (Ideal.span {P}))
  have hunitX1 : ∀ y : Submonoid.powers (X (1 : Fin 2) : A), IsUnit (toS y.val) := by
    rintro ⟨_, k, rfl⟩
    rw [map_pow]
    exact (IsLocalization.Away.algebraMap_isUnit (S := S) (q (X 1))).pow k
  let liftT : T →ₐ[ℂ] S := IsLocalization.liftAlgHom (M := Submonoid.powers (X 1 : A)) hunitX1
  have hP0 : liftT (algebraMap A T P) = 0 := by
    rw [IsLocalization.liftAlgHom_apply, IsLocalization.lift_eq]
    change algebraMap Q S (q P) = 0
    have hqP : q P = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
    rw [hqP, map_zero]
  let fwd : (T ⧸ Ideal.span {(algebraMap A T P)}) →ₐ[ℂ] S :=
    Ideal.Quotient.liftₐ (Ideal.span {(algebraMap A T P)}) liftT fun x hx ↦ by
      rw [Ideal.mem_span_singleton] at hx
      obtain ⟨r, rfl⟩ := hx
      rw [map_mul, hP0, zero_mul]
  let qT : T →ₐ[ℂ] (T ⧸ Ideal.span {(algebraMap A T P)}) :=
    Ideal.Quotient.mkₐ ℂ (Ideal.span {(algebraMap A T P)})
  let toQT : A →ₐ[ℂ] (T ⧸ Ideal.span {(algebraMap A T P)}) :=
    qT.comp (IsScalarTower.toAlgHom ℂ A T)
  let liftQ : Q →ₐ[ℂ] (T ⧸ Ideal.span {(algebraMap A T P)}) :=
    Ideal.Quotient.liftₐ (Ideal.span {P}) toQT fun x hx ↦ by
      rw [Ideal.mem_span_singleton] at hx
      obtain ⟨r, rfl⟩ := hx
      change qT (algebraMap A T (P * r)) = 0
      rw [map_mul, map_mul]
      have h0 : qT (algebraMap A T P) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
      rw [h0, zero_mul]
  have hunitQ : ∀ y : Submonoid.powers (q (X 1)), IsUnit (liftQ y.val) := by
    rintro ⟨_, k, rfl⟩
    rw [map_pow]
    have h1 : liftQ (q (X 1)) = qT (algebraMap A T (X 1)) := rfl
    rw [h1]
    exact ((IsLocalization.Away.algebraMap_isUnit (S := T) (X 1)).map qT).pow k
  let bwd : S →ₐ[ℂ] (T ⧸ Ideal.span {(algebraMap A T P)}) :=
    IsLocalization.liftAlgHom (M := Submonoid.powers (q (X 1))) hunitQ
  have hfwd (x : Fin 2) : fwd (qT (algebraMap A T (X x))) = algebraMap Q S (q (X x)) :=
    IsLocalization.lift_eq hunitX1 (X x)
  have hbwd (x : Fin 2) : bwd (algebraMap Q S (q (X x))) = qT (algebraMap A T (X x)) :=
    IsLocalization.lift_eq hunitQ (q (X x))
  refine AlgEquiv.ofAlgHom fwd bwd ?_ ?_
  · apply IsLocalization.algHom_ext (Submonoid.powers (q (X 1)))
    apply Ideal.Quotient.algHom_ext ℂ
    ext x
    change fwd (bwd (algebraMap Q S (q (X x)))) = algebraMap Q S (q (X x))
    rw [hbwd, hfwd]
  · apply Ideal.Quotient.algHom_ext ℂ
    apply IsLocalization.algHom_ext (Submonoid.powers (X 1 : A))
    ext x
    change bwd (fwd (qT (algebraMap A T (X x)))) = qT (algebraMap A T (X x))
    rw [hfwd, hbwd]

/-- If a planar polynomial `P ∈ ℂ[X₀, X₁]` has no singular zeros with `X₁ ≠ 0`, then
`Localization.Away (X 1) ⧸ (P)` is locally standard smooth of relative dimension `1` over `ℂ`. -/
private theorem locally_isStandardSmooth_of_raySmooth (P : MvPolynomial (Fin 2) ℂ)
    (hsm : ∀ a : Fin 2 → ℂ, a 1 ≠ 0 → aeval a P = 0 →
      aeval a (pderiv 0 P) ≠ 0 ∨ aeval a (pderiv 1 P) ≠ 0) :
    let A := MvPolynomial (Fin 2) ℂ
    let T := Localization.Away (X (1 : Fin 2) : A)
    RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension 1)
      (algebraMap ℂ (T ⧸ Ideal.span {(algebraMap A T P)})) := by
  let A := MvPolynomial (Fin 2) ℂ
  let T := Localization.Away (X (1 : Fin 2) : A)
  let Q := A ⧸ Ideal.span {P}
  let q : A →+* Q := Ideal.Quotient.mk (Ideal.span {P})
  let S := Localization.Away (q (X 1))
  let I : Ideal A := Ideal.span ({P, pderiv 0 P, pderiv 1 P} : Set A)
  have hX1_rad : (X (1 : Fin 2) : A) ∈ I.radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := ℂ)]
    intro a ha
    have hP0 : aeval a P = 0 := ha P (Ideal.subset_span (by simp))
    have hd0 : aeval a (pderiv 0 P) = 0 := ha (pderiv 0 P) (Ideal.subset_span (by simp))
    have hd1 : aeval a (pderiv 1 P) = 0 := ha (pderiv 1 P) (Ideal.subset_span (by simp))
    by_contra ha1
    rw [aeval_X] at ha1
    rcases hsm a ha1 hP0 with h | h
    · exact h hd0
    · exact h hd1
  obtain ⟨N, hN⟩ := hX1_rad
  let d : Fin 2 → S := fun j ↦ algebraMap Q S (q (pderiv j P))
  have hspan : Ideal.span (Set.range d) = ⊤ := by
    let φ : A →+* S := (algebraMap Q S).comp q
    have hmap_le : I.map φ ≤ Ideal.span (Set.range d) := by
      rw [Ideal.map_le_iff_le_comap, Ideal.span_le]
      rintro g (hg | hg | hg)
      · rw [Set.mem_singleton_iff.mp hg]
        change φ P ∈ Ideal.span (Set.range d)
        have h0 : φ P = 0 := by
          simp only [φ, RingHom.comp_apply, q]
          have hqP : Ideal.Quotient.mk (Ideal.span {P}) P = 0 :=
            Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
          rw [hqP, map_zero]
        rw [h0]; exact Ideal.zero_mem _
      · rw [Set.mem_singleton_iff.mp hg]; exact Ideal.subset_span ⟨0, rfl⟩
      · rw [Set.mem_singleton_iff.mp hg]; exact Ideal.subset_span ⟨1, rfl⟩
    have hmem : φ ((X (1 : Fin 2) : A) ^ N) ∈ Ideal.span (Set.range d) :=
      hmap_le (Ideal.mem_map_of_mem φ hN)
    have hunit : IsUnit (φ ((X (1 : Fin 2) : A) ^ N)) := by
      rw [map_pow]
      exact (IsLocalization.Away.algebraMap_isUnit (S := S) (q (X 1))).pow N
    exact Ideal.eq_top_of_isUnit_mem _ hmem hunit
  have hlocS : RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension 1)
      (algebraMap ℂ S) := by
    refine RingHom.locally_of_exists RingHom.isStandardSmoothOfRelativeDimension_respectsIso _ _
      hspan (fun j ↦ Localization.Away (d j)) fun j ↦ ?_
    let Qj := Localization.Away (q (pderiv j P))
    let Tj := Localization.Away (algebraMap Q Qj (q (X 1)))
    have hsm_Qj : Algebra.IsStandardSmoothOfRelativeDimension 1 ℂ Qj := by
      simpa using MvPolynomial.isStandardSmoothOfRelativeDimension_localizationAway_pderiv P j
    have hsm_Qj' : RingHom.IsStandardSmoothOfRelativeDimension 1 (algebraMap ℂ Qj) :=
      (RingHom.isStandardSmoothOfRelativeDimension_algebraMap 1).mpr hsm_Qj
    have hsm_Tj : RingHom.IsStandardSmoothOfRelativeDimension 1
        ((algebraMap Qj Tj).comp (algebraMap ℂ Qj)) := by
      have h0 : RingHom.IsStandardSmoothOfRelativeDimension 0 (algebraMap Qj Tj) :=
        RingHom.IsStandardSmoothOfRelativeDimension.algebraMap_isLocalizationAway
          (algebraMap Q Qj (q (X 1)))
      simpa using h0.comp hsm_Qj'
    have hloc1 : IsLocalization.Away (q (X 1) * q (pderiv j P)) (Localization.Away (d j)) :=
      IsLocalization.Away.mul' S (Localization.Away (d j)) (q (X 1)) (q (pderiv j P))
    have hloc2 : IsLocalization.Away (q (X 1) * q (pderiv j P)) Tj :=
      IsLocalization.Away.mul Qj Tj (q (pderiv j P)) (q (X 1))
    let eQ : Tj ≃ₐ[Q] Localization.Away (d j) :=
      @IsLocalization.algEquiv Q _ (Submonoid.powers (q (X 1) * q (pderiv j P)))
        Tj _ _ hloc2 (Localization.Away (d j)) _ _ hloc1
    have he_comp : eQ.toRingEquiv.toRingHom.comp ((algebraMap Qj Tj).comp (algebraMap ℂ Qj)) =
        (algebraMap S (Localization.Away (d j))).comp (algebraMap ℂ S) := by
      ext z
      have h1 : ((algebraMap Qj Tj).comp (algebraMap ℂ Qj)) z =
          algebraMap Q Tj (algebraMap ℂ Q z) := by
        simp [← IsScalarTower.algebraMap_apply]
      have h2 : ((algebraMap S (Localization.Away (d j))).comp (algebraMap ℂ S)) z =
          algebraMap Q (Localization.Away (d j)) (algebraMap ℂ Q z) := by
        simp [← IsScalarTower.algebraMap_apply]
      rw [RingHom.comp_apply, h1, h2]
      exact eQ.commutes (algebraMap ℂ Q z)
    rw [← he_comp]
    exact RingHom.isStandardSmoothOfRelativeDimension_respectsIso.left _ eQ.toRingEquiv hsm_Tj
  let e := locAwayQuotEquiv P
  have he : e.symm.toRingEquiv.toRingHom.comp (algebraMap ℂ S) =
      algebraMap ℂ (T ⧸ Ideal.span {(algebraMap A T P)}) :=
    e.symm.toAlgHom.comp_algebraMap
  dsimp only
  rw [← he]
  exact (RingHom.locally_respectsIso
    RingHom.isStandardSmoothOfRelativeDimension_respectsIso).left _ e.symm.toRingEquiv hlocS

/-- The finite affine open cover of the toric curve by the `D.r` ray charts. -/
noncomputable def rayChartOpenCover {S L : Finset (Fin 2 → ℤ)} (D : PlanarLatticePolygon S L)
    (eDual : (Fin 2 → ℝ) → StrongDual ℝ (Fin 2 → ℝ))
    (heDual : ∀ p v : Fin 2 → ℝ, eDual p v = p 0 * v 0 + p 1 * v 1)
    {ι : Type*} [Finite ι] (u : ι → Fin 2 → ℤ) (b : ι → ℝ)
    (hbdd : Bornology.IsBounded (facetPolyhedron ((Int.castAddHom ℝ).compLeft (Fin 2)) u b))
    (h_int : ∃ x₀ ∈ facetPolyhedron ((Int.castAddHom ℝ).compLeft (Fin 2)) u b,
      activeSet (facetPairing ((Int.castAddHom ℝ).compLeft (Fin 2)) u) b x₀ = ∅)
    (hPoly : eDual '' newtonPolygonHull S =
      facetPolyhedron ((Int.castAddHom ℝ).compLeft (Fin 2)) u b)
    (hne : Nonempty (normalFan (isIntegralLattice_intCast 2) hbdd h_int).cones)
    {c : L → ℂ} (hc_vert : ∀ i : Fin D.r, c ⟨D.z i, D.hz_mem i⟩ ≠ 0) :
    let Φ := normalFan (isIntegralLattice_intCast 2) hbdd h_int
    let f : AddMonoidAlgebra ℂ (Fin 2 → ℤ) := ∑ m : L, AddMonoidAlgebra.single m.val (c m)
    (toricCurveIdealSheaf Φ hne f).subscheme.OpenCover :=
  let Φ := normalFan (isIntegralLattice_intCast 2) hbdd h_int
  let f : AddMonoidAlgebra ℂ (Fin 2 → ℤ) := ∑ m : L, AddMonoidAlgebra.single m.val (c m)
  have hray_mem : ∀ i : Fin D.r, D.rayCone i ∈ Φ.cones :=
    (D.classify_normalFan_cones eDual heDual u b hbdd h_int hPoly).2.1
  let _ (i : Fin D.r) : IsOpenImmersion (chartOpenImm Φ hne f ⟨D.rayCone i, hray_mem i⟩) :=
    isOpenImmersion_chartOpenImm Φ hne f ⟨D.rayCone i, hray_mem i⟩
  Scheme.Cover.mkOfCovers (Fin D.r)
    (fun i ↦ Spec (.of (chartQuotRing Φ f ⟨D.rayCone i, hray_mem i⟩)))
    (fun i ↦ chartOpenImm Φ hne f ⟨D.rayCone i, hray_mem i⟩)
    (fun x ↦ by
      obtain ⟨i, hi, y, hy⟩ :=
        range_chartOpenImm_rayCone_eq_univ D eDual heDual u b hbdd h_int hPoly hne hc_vert x
      exact ⟨i, y, hy⟩)

/-- Under vertex nonvanishing and ray-chart Jacobian nonsingularity, the toric curve is smooth of
relative dimension `1` over `ℂ`. -/
theorem smoothOfRelativeDimension_toricCurve {S L : Finset (Fin 2 → ℤ)}
    (D : PlanarLatticePolygon S L)
    (eDual : (Fin 2 → ℝ) → StrongDual ℝ (Fin 2 → ℝ))
    (heDual : ∀ p v : Fin 2 → ℝ, eDual p v = p 0 * v 0 + p 1 * v 1)
    {ι : Type*} [Finite ι] (u : ι → Fin 2 → ℤ) (b : ι → ℝ)
    (hbdd : Bornology.IsBounded (facetPolyhedron ((Int.castAddHom ℝ).compLeft (Fin 2)) u b))
    (h_int : ∃ x₀ ∈ facetPolyhedron ((Int.castAddHom ℝ).compLeft (Fin 2)) u b,
      activeSet (facetPairing ((Int.castAddHom ℝ).compLeft (Fin 2)) u) b x₀ = ∅)
    (hPoly : eDual '' newtonPolygonHull S =
      facetPolyhedron ((Int.castAddHom ℝ).compLeft (Fin 2)) u b)
    (hne : Nonempty (normalFan (isIntegralLattice_intCast 2) hbdd h_int).cones)
    {c : L → ℂ} (hc_vert : ∀ i : Fin D.r, c ⟨D.z i, D.hz_mem i⟩ ≠ 0)
    (hsm : ∀ (i : Fin D.r) (a : Fin 2 → ℂ), a 1 ≠ 0 → aeval a (rayChartPoly D c i) = 0 →
      aeval a (pderiv 0 (rayChartPoly D c i)) ≠ 0 ∨
        aeval a (pderiv 1 (rayChartPoly D c i)) ≠ 0) :
    let Φ := normalFan (isIntegralLattice_intCast 2) hbdd h_int
    let _ := Φ.algebraicRealization_over
    let f : AddMonoidAlgebra ℂ (Fin 2 → ℤ) := ∑ m : L, AddMonoidAlgebra.single m.val (c m)
    SmoothOfRelativeDimension 1 ((toricCurveIdealSheaf Φ hne f).subscheme ↘ Spec (.of ℂ)) := by
  intro Φ _ f
  let 𝒰 := rayChartOpenCover D eDual heDual u b hbdd h_int hPoly hne hc_vert
  have hray_mem : ∀ i : Fin D.r, D.rayCone i ∈ Φ.cones :=
    (D.classify_normalFan_cones eDual heDual u b hbdd h_int hPoly).2.1
  have (i : 𝒰.I₀) : IsAffine (𝒰.X i) := inferInstanceAs (IsAffine (Spec _))
  refine HasRingHomProperty.of_source_openCover (P := @SmoothOfRelativeDimension 1) 𝒰 fun i ↦ ?_
  refine (HasRingHomProperty.iff_of_isAffine (P := @SmoothOfRelativeDimension 1)).mp ?_
  change SmoothOfRelativeDimension 1
    (chartOpenImm Φ hne f ⟨D.rayCone i, hray_mem i⟩ ≫
      ((toricCurveIdealSheaf Φ hne f).subscheme ↘ Spec (.of ℂ)))
  rw [chartOpenImm_comp_over, HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension 1)]
  let e := rayChartQuotEquiv D i (hc_vert i) Φ (hray_mem i)
  have hloc := locally_isStandardSmooth_of_raySmooth (rayChartPoly D c i) (hsm i)
  have he : e.symm.toRingEquiv.toRingHom.comp (algebraMap ℂ _) =
      algebraMap ℂ (chartQuotRing Φ f ⟨D.rayCone i, hray_mem i⟩) :=
    e.symm.toAlgHom.comp_algebraMap
  rw [← he]
  exact (RingHom.locally_respectsIso
    RingHom.isStandardSmoothOfRelativeDimension_respectsIso).left _ e.symm.toRingEquiv hloc

/-! ### 2. Integrality and Function Field -/

/-- The chart quotient ring on any cone `σ : Φ.cones` is an integral domain when `f` is
irreducible. -/
private theorem isDomain_chartQuotRing
    (Φ : Toric.Fan ((Int.castAddHom ℝ).compLeft (Fin 2)))
    {f : AddMonoidAlgebra ℂ (Fin 2 → ℤ)} (hf_irr : Irreducible f) (σ : Φ.cones) :
    IsDomain (chartQuotRing Φ f σ) := by
  have hprime : (Ideal.span {f}).IsPrime := isPrime_span_laurent_of_irreducible hf_irr
  have _ : ((Ideal.span {f}).comap
      (faceToLaurentAlgHom Φ.lattice
          (Φ.isToricCone σ.property).salient.bot_isFaceOf).toRingHom).IsPrime :=
    hprime.comap _
  exact Ideal.Quotient.isDomain _

/-- The dense torus inclusion `Φ.denseTorusι hne` is quasi-compact. -/
private theorem quasiCompact_denseTorusι
    (Φ : Toric.Fan ((Int.castAddHom ℝ).compLeft (Fin 2))) (hne : Nonempty Φ.cones) :
    QuasiCompact (Φ.denseTorusι hne) := by
  let σ : Φ.cones := Classical.choice hne
  rw [Φ.denseTorusι_eq hne ⟨σ⟩, Φ.denseTorusι_face σ]
  let _ : QuasiCompact (Φ.affineToricChartι σ) := quasiCompact_affineToricChartι Φ σ
  exact MorphismProperty.comp_mem _ _ _ inferInstance (quasiCompact_affineToricChartι Φ σ)

/-- The dense-torus open chart `chartOpenImm Φ hne f ⟨⊥, hbot_mem⟩` has dense image in `X`. -/
private theorem denseRange_chartOpenImm_bot
    (Φ : Toric.Fan ((Int.castAddHom ℝ).compLeft (Fin 2))) (hne : Nonempty Φ.cones)
    (hbot_mem : (⊥ : PointedCone ℝ (Fin 2 → ℝ)) ∈ Φ.cones)
    (f : AddMonoidAlgebra ℂ (Fin 2 → ℤ)) :
    DenseRange (chartOpenImm Φ hne f ⟨⊥, hbot_mem⟩) := by
  let σbot : Φ.cones := ⟨⊥, hbot_mem⟩
  let uBot := chartOpenImm Φ hne f σbot
  rw [denseRange_iff_closure_range, Set.eq_univ_iff_forall]
  intro x
  rw [mem_closure_iff]
  intro W hW hxW
  have hEmb : Topology.IsClosedEmbedding (toricCurveIdealSheaf Φ hne f).subschemeι :=
    (toricCurveIdealSheaf Φ hne f).subschemeι.isClosedEmbedding
  obtain ⟨V, hV, rfl⟩ := hEmb.isInducing.isOpen_iff.mp hW
  have hx_supp : (toricCurveIdealSheaf Φ hne f).subschemeι x ∈
      ((toricCurveIdealSheaf Φ hne f).support : Set Φ.algebraicRealization) := by
    rw [← Scheme.IdealSheafData.range_subschemeι]
    exact ⟨x, rfl⟩
  let _ : QuasiCompact (Φ.denseTorusι hne) := quasiCompact_denseTorusι Φ hne
  have hsupp_eq : ((toricCurveIdealSheaf Φ hne f).support : Set Φ.algebraicRealization) =
      closure (Φ.denseTorusι hne '' ((Scheme.IdealSheafData.ofIdealTop
        (Ideal.span {laurentToDenseTorusSectionPlanar Φ f})).support : Set _)) := by
    rw [toricCurveIdealSheaf_def, Scheme.IdealSheafData.support_map,
      TopologicalSpace.Closeds.coe_closure]
  rw [hsupp_eq] at hx_supp
  obtain ⟨y, hyV, ⟨t, ht_supp, rfl⟩⟩ := mem_closure_iff.mp hx_supp V hV hxW
  have ht_in_supp : Φ.denseTorusι hne t ∈
      ((toricCurveIdealSheaf Φ hne f).support : Set Φ.algebraicRealization) := by
    rw [hsupp_eq]
    exact subset_closure ⟨t, ht_supp, rfl⟩
  rw [← Scheme.IdealSheafData.range_subschemeι] at ht_in_supp
  obtain ⟨x', hx'⟩ := ht_in_supp
  have hx'_range : x' ∈ Set.range uBot := by
    rw [range_chartOpenImm, Set.mem_preimage, hx']
    rw [Φ.denseTorusι_eq hne ⟨σbot⟩, Φ.denseTorusι_face σbot]
    exact ⟨faceAffineToricSchemeMap Φ.lattice
      (Φ.isToricCone σbot.property).salient.bot_isFaceOf t, rfl⟩
  exact ⟨x', by rwa [Set.mem_preimage, hx'], hx'_range⟩

/-- The toric curve `X` is integral whenever `f` is irreducible and `hc_vert` holds. -/
theorem isIntegral_toricCurve {S L : Finset (Fin 2 → ℤ)}
    (D : PlanarLatticePolygon S L)
    (eDual : (Fin 2 → ℝ) → StrongDual ℝ (Fin 2 → ℝ))
    (heDual : ∀ p v : Fin 2 → ℝ, eDual p v = p 0 * v 0 + p 1 * v 1)
    {ι : Type*} [Finite ι] (u : ι → Fin 2 → ℤ) (b : ι → ℝ)
    (hbdd : Bornology.IsBounded (facetPolyhedron ((Int.castAddHom ℝ).compLeft (Fin 2)) u b))
    (h_int : ∃ x₀ ∈ facetPolyhedron ((Int.castAddHom ℝ).compLeft (Fin 2)) u b,
      activeSet (facetPairing ((Int.castAddHom ℝ).compLeft (Fin 2)) u) b x₀ = ∅)
    (hPoly : eDual '' newtonPolygonHull S =
      facetPolyhedron ((Int.castAddHom ℝ).compLeft (Fin 2)) u b)
    (hne : Nonempty (normalFan (isIntegralLattice_intCast 2) hbdd h_int).cones)
    {c : L → ℂ} (hc_vert : ∀ i : Fin D.r, c ⟨D.z i, D.hz_mem i⟩ ≠ 0)
    (hf_irr : Irreducible (∑ m : L, AddMonoidAlgebra.single m.val (c m))) :
    let Φ := normalFan (isIntegralLattice_intCast 2) hbdd h_int
    let f : AddMonoidAlgebra ℂ (Fin 2 → ℤ) := ∑ m : L, AddMonoidAlgebra.single m.val (c m)
    IsIntegral (toricCurveIdealSheaf Φ hne f).subscheme := by
  intro Φ f
  let X := (toricCurveIdealSheaf Φ hne f).subscheme
  let 𝒰 := rayChartOpenCover D eDual heDual u b hbdd h_int hPoly hne hc_vert
  have hclass := D.classify_normalFan_cones eDual heDual u b hbdd h_int hPoly
  have hbot_mem : (⊥ : PointedCone ℝ (Fin 2 → ℝ)) ∈ Φ.cones := hclass.1
  have hray_mem : ∀ i : Fin D.r, D.rayCone i ∈ Φ.cones := hclass.2.1
  have hred : IsReduced X := by
    have _ : ∀ i : 𝒰.I₀, IsReduced (𝒰.X i) := fun i ↦ by
      have _ : IsDomain (chartQuotRing Φ f ⟨D.rayCone i, hray_mem i⟩) :=
        isDomain_chartQuotRing Φ hf_irr ⟨D.rayCone i, hray_mem i⟩
      exact isReduced_of_isIntegral (Spec (.of (chartQuotRing Φ f ⟨D.rayCone i, hray_mem i⟩)))
    exact IsReduced.of_openCover X 𝒰
  let σbot : Φ.cones := ⟨⊥, hbot_mem⟩
  let uBot := chartOpenImm Φ hne f σbot
  have _ : IsDomain (chartQuotRing Φ f σbot) := isDomain_chartQuotRing Φ hf_irr σbot
  have _ : IrreducibleSpace (Spec (.of (chartQuotRing Φ f σbot))) := inferInstance
  have hirr_U : IsIrreducible (Set.range uBot) := by
    rw [← Set.image_univ]
    exact (IrreducibleSpace.isIrreducible_univ (Spec (.of (chartQuotRing Φ f σbot)))).image uBot
      uBot.continuous.continuousOn
  have hdense : DenseRange uBot := denseRange_chartOpenImm_bot Φ hne hbot_mem f
  have hirr_univ : IsIrreducible (Set.univ : Set X) := by
    rw [← hdense.closure_eq]
    exact hirr_U.closure
  have hirr_X : IrreducibleSpace X :=
    { isPreirreducible_univ := hirr_univ.isPreirreducible
      toNonempty := ⟨hirr_univ.nonempty.some⟩ }
  exact @isIntegral_of_irreducibleSpace_of_isReduced X hred hirr_X

/-- The function field of the toric curve is `ℂ`-isomorphic to
`FractionRing (AddMonoidAlgebra ℂ (Fin 2 → ℤ) ⧸ Ideal.span {f})`. -/
noncomputable def toricCurveFunctionFieldEquiv {S L : Finset (Fin 2 → ℤ)}
    (D : PlanarLatticePolygon S L)
    (eDual : (Fin 2 → ℝ) → StrongDual ℝ (Fin 2 → ℝ))
    (heDual : ∀ p v : Fin 2 → ℝ, eDual p v = p 0 * v 0 + p 1 * v 1)
    {ι : Type*} [Finite ι] (u : ι → Fin 2 → ℤ) (b : ι → ℝ)
    (hbdd : Bornology.IsBounded (facetPolyhedron ((Int.castAddHom ℝ).compLeft (Fin 2)) u b))
    (h_int : ∃ x₀ ∈ facetPolyhedron ((Int.castAddHom ℝ).compLeft (Fin 2)) u b,
      activeSet (facetPairing ((Int.castAddHom ℝ).compLeft (Fin 2)) u) b x₀ = ∅)
    (hPoly : eDual '' newtonPolygonHull S =
      facetPolyhedron ((Int.castAddHom ℝ).compLeft (Fin 2)) u b)
    (hne : Nonempty (normalFan (isIntegralLattice_intCast 2) hbdd h_int).cones)
    {c : L → ℂ} (hc_vert : ∀ i : Fin D.r, c ⟨D.z i, D.hz_mem i⟩ ≠ 0)
    (hf_irr : Irreducible (∑ m : L, AddMonoidAlgebra.single m.val (c m))) :
    let Φ := normalFan (isIntegralLattice_intCast 2) hbdd h_int
    let _ := Φ.algebraicRealization_over
    let f : AddMonoidAlgebra ℂ (Fin 2 → ℤ) := ∑ m : L, AddMonoidAlgebra.single m.val (c m)
    let _ : IsIntegral (toricCurveIdealSheaf Φ hne f).subscheme :=
      isIntegral_toricCurve D eDual heDual u b hbdd h_int hPoly hne hc_vert hf_irr
    let _ : (Ideal.span {f}).IsPrime := isPrime_span_laurent_of_irreducible hf_irr
    (toricCurveIdealSheaf Φ hne f).subscheme.functionField ≃ₐ[ℂ]
      FractionRing (AddMonoidAlgebra ℂ (Fin 2 → ℤ) ⧸ Ideal.span {f}) := by
  intro Φ _ f _ _
  let X := (toricCurveIdealSheaf Φ hne f).subscheme
  have hbot_mem : (⊥ : PointedCone ℝ (Fin 2 → ℝ)) ∈ Φ.cones :=
    (D.classify_normalFan_cones eDual heDual u b hbdd h_int hPoly).1
  let σbot : Φ.cones := ⟨⊥, hbot_mem⟩
  let Rbot := chartQuotRing Φ f σbot
  let uBot := chartOpenImm Φ hne f σbot
  let _ : IsOpenImmersion uBot := isOpenImmersion_chartOpenImm Φ hne f σbot
  let _ : IsDomain Rbot := isDomain_chartQuotRing Φ hf_irr σbot
  let e12 : X.functionField ≃ₐ[ℂ] FractionRing Rbot :=
    Scheme.Hom.functionFieldAlgEquivOfIsOpenImmersion uBot
      (chartOpenImm_comp_over Φ hne f σbot) (FractionRing Rbot)
  let eBot := botChartQuotEquiv Φ hbot_mem f
  have hmap_nzd : Submonoid.map eBot.toRingEquiv.toMonoidHom (nonZeroDivisors Rbot) =
      nonZeroDivisors (AddMonoidAlgebra ℂ (Fin 2 → ℤ) ⧸ Ideal.span {f}) := by
    ext r
    simp only [Submonoid.mem_map, mem_nonZeroDivisors_iff_ne_zero]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact fun h0 ↦ hx (eBot.injective (h0.trans (map_zero eBot).symm))
    · intro hr
      refine ⟨eBot.symm r, fun h0 ↦ hr ?_, eBot.apply_symm_apply r⟩
      have := congrArg eBot h0
      rwa [eBot.apply_symm_apply, map_zero] at this
  let e3 : FractionRing Rbot ≃ₐ[ℂ]
      FractionRing (AddMonoidAlgebra ℂ (Fin 2 → ℤ) ⧸ Ideal.span {f}) :=
    AlgEquiv.ofCommutes (e := IsLocalization.ringEquivOfRingEquiv
      (FractionRing Rbot) (FractionRing (AddMonoidAlgebra ℂ (Fin 2 → ℤ) ⧸ Ideal.span {f}))
      eBot.toRingEquiv hmap_nzd) fun z ↦ by
      rw [IsScalarTower.algebraMap_apply ℂ Rbot (FractionRing Rbot),
        IsLocalization.ringEquivOfRingEquiv_eq]
      change algebraMap _ _ (eBot (algebraMap ℂ Rbot z)) = _
      rw [eBot.commutes z, ← IsScalarTower.algebraMap_apply]
  exact e12.trans e3

/-! ### 3. Properness -/

/-- The toric curve `X` is proper over `Spec ℂ`. -/
theorem isProper_toricCurve {S L : Finset (Fin 2 → ℤ)}
    (D : PlanarLatticePolygon S L)
    (eDual : (Fin 2 → ℝ) → StrongDual ℝ (Fin 2 → ℝ))
    (heDual : ∀ p v : Fin 2 → ℝ, eDual p v = p 0 * v 0 + p 1 * v 1)
    {ι : Type*} [Finite ι] (u : ι → Fin 2 → ℤ) (b : ι → ℝ)
    (hbdd : Bornology.IsBounded (facetPolyhedron ((Int.castAddHom ℝ).compLeft (Fin 2)) u b))
    (h_int : ∃ x₀ ∈ facetPolyhedron ((Int.castAddHom ℝ).compLeft (Fin 2)) u b,
      activeSet (facetPairing ((Int.castAddHom ℝ).compLeft (Fin 2)) u) b x₀ = ∅)
    (hPoly : eDual '' newtonPolygonHull S =
      facetPolyhedron ((Int.castAddHom ℝ).compLeft (Fin 2)) u b)
    (hne : Nonempty (normalFan (isIntegralLattice_intCast 2) hbdd h_int).cones)
    {c : L → ℂ} (hc_vert : ∀ i : Fin D.r, c ⟨D.z i, D.hz_mem i⟩ ≠ 0)
    (hsm : ∀ (i : Fin D.r) (a : Fin 2 → ℂ), a 1 ≠ 0 → aeval a (rayChartPoly D c i) = 0 →
      aeval a (pderiv 0 (rayChartPoly D c i)) ≠ 0 ∨
        aeval a (pderiv 1 (rayChartPoly D c i)) ≠ 0) :
    let Φ := normalFan (isIntegralLattice_intCast 2) hbdd h_int
    let _ := Φ.algebraicRealization_over
    let f : AddMonoidAlgebra ℂ (Fin 2 → ℤ) := ∑ m : L, AddMonoidAlgebra.single m.val (c m)
    IsProper ((toricCurveIdealSheaf Φ hne f).subscheme ↘ Spec (.of ℂ)) := by
  intro Φ _ f
  let X := (toricCurveIdealSheaf Φ hne f).subscheme
  have _ : SmoothOfRelativeDimension 1 (X ↘ Spec (.of ℂ)) :=
    smoothOfRelativeDimension_toricCurve D eDual heDual u b hbdd h_int hPoly hne hc_vert hsm
  have _ : Smooth (X ↘ Spec (.of ℂ)) := SmoothOfRelativeDimension.smooth 1 (X ↘ Spec (.of ℂ))
  have _ : LocallyOfFiniteType (X ↘ Spec (.of ℂ)) := inferInstance
  let 𝒰 := rayChartOpenCover D eDual heDual u b hbdd h_int hPoly hne hc_vert
  have _ : Finite 𝒰.I₀ := inferInstanceAs (Finite (Fin D.r))
  have hqc_i : ∀ i : 𝒰.I₀, QuasiCompact (𝒰.f i ≫ (X ↘ Spec (.of ℂ))) := fun i ↦ by
    have hray_mem : ∀ j : Fin D.r, D.rayCone j ∈ Φ.cones :=
      (D.classify_normalFan_cones eDual heDual u b hbdd h_int hPoly).2.1
    change QuasiCompact (chartOpenImm Φ hne f ⟨D.rayCone i, hray_mem i⟩ ≫ (X ↘ Spec (.of ℂ)))
    rw [chartOpenImm_comp_over]
    infer_instance
  have _ : QuasiCompact (X ↘ Spec (.of ℂ)) := QuasiCompact.of_openCover (X ↘ Spec (.of ℂ)) 𝒰 hqc_i
  have _ : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace (X ↘ Spec (.of ℂ))
  have _ : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of ℂ))
  have _ : IsNoetherian X := {}
  have _ : TopologicalSpace.NoetherianSpace X := inferInstance
  have _ : QuasiSeparated (X ↘ Spec (.of ℂ)) := QuasiSeparated.of_quasiSeparatedSpace _
  exact IsProper.of_valuativeCriterion (X ↘ Spec (.of ℂ))
    (valuativeCriterion_toricCurve Φ
      (isComplete_normalFan (isIntegralLattice_intCast 2) hbdd h_int) hne f)

/-! ### 4. Regular Projective Curve Model -/

/-- The smooth, irreducible toric curve is isomorphic over `ℂ` to a regular projective curve
`C : RegularProjectiveCurveCat ℂ` with `C.toScheme = X` and function field `Frac(ℂ[ℤ²] ⧸ (f))`. -/
theorem exists_regularProjectiveCurve_of_toricHypersurface {S L : Finset (Fin 2 → ℤ)}
    (D : PlanarLatticePolygon S L)
    (eDual : (Fin 2 → ℝ) → StrongDual ℝ (Fin 2 → ℝ))
    (heDual : ∀ p v : Fin 2 → ℝ, eDual p v = p 0 * v 0 + p 1 * v 1)
    {ι : Type*} [Finite ι] (u : ι → Fin 2 → ℤ) (b : ι → ℝ)
    (hbdd : Bornology.IsBounded (facetPolyhedron ((Int.castAddHom ℝ).compLeft (Fin 2)) u b))
    (h_int : ∃ x₀ ∈ facetPolyhedron ((Int.castAddHom ℝ).compLeft (Fin 2)) u b,
      activeSet (facetPairing ((Int.castAddHom ℝ).compLeft (Fin 2)) u) b x₀ = ∅)
    (hPoly : eDual '' newtonPolygonHull S =
      facetPolyhedron ((Int.castAddHom ℝ).compLeft (Fin 2)) u b)
    (hne : Nonempty (normalFan (isIntegralLattice_intCast 2) hbdd h_int).cones)
    {c : L → ℂ} (hc_vert : ∀ i : Fin D.r, c ⟨D.z i, D.hz_mem i⟩ ≠ 0)
    (hf_irr : Irreducible (∑ m : L, AddMonoidAlgebra.single m.val (c m)))
    (hsm : ∀ (i : Fin D.r) (a : Fin 2 → ℂ), a 1 ≠ 0 → aeval a (rayChartPoly D c i) = 0 →
      aeval a (pderiv 0 (rayChartPoly D c i)) ≠ 0 ∨
        aeval a (pderiv 1 (rayChartPoly D c i)) ≠ 0) :
    let Φ := normalFan (isIntegralLattice_intCast 2) hbdd h_int
    let _ := Φ.algebraicRealization_over
    let f : AddMonoidAlgebra ℂ (Fin 2 → ℤ) := ∑ m : L, AddMonoidAlgebra.single m.val (c m)
    let _ : (Ideal.span {f}).IsPrime := isPrime_span_laurent_of_irreducible hf_irr
    ∃ (C : RegularProjectiveCurveCat ℂ)
      (e : C.toScheme ≅ (toricCurveIdealSheaf Φ hne f).subscheme),
      e.hom.IsOver (Spec (.of ℂ)) ∧
      Nonempty (C.toScheme.functionField ≃ₐ[ℂ]
        FractionRing (AddMonoidAlgebra ℂ (Fin 2 → ℤ) ⧸ Ideal.span {f})) := by
  intro Φ _ f _
  let X := (toricCurveIdealSheaf Φ hne f).subscheme
  let _ : IsIntegral X :=
    isIntegral_toricCurve D eDual heDual u b hbdd h_int hPoly hne hc_vert hf_irr
  have _ : SmoothOfRelativeDimension 1 (X ↘ Spec (.of ℂ)) :=
    smoothOfRelativeDimension_toricCurve D eDual heDual u b hbdd h_int hPoly hne hc_vert hsm
  have _ : Smooth (X ↘ Spec (.of ℂ)) := SmoothOfRelativeDimension.smooth 1 (X ↘ Spec (.of ℂ))
  have _ : IsProper (X ↘ Spec (.of ℂ)) :=
    isProper_toricCurve D eDual heDual u b hbdd h_int hPoly hne hc_vert hsm
  have hreg : ∀ x : X, IsRegularLocalRing (X.presheaf.stalk x) :=
    fun x ↦ isRegularLocalRing_stalk_of_smooth (X ↘ Spec (.of ℂ)) x
  have hdim : topologicalKrullDim X = 1 :=
    topologicalKrullDim_eq_of_smoothOfRelativeDimension (X ↘ Spec (.of ℂ))
  have _ : X.IsCurveOver ℂ := ⟨hdim⟩
  have _ : ∀ y : CodimensionOnePoint X, IsDiscreteValuationRing (X.presheaf.stalk y.val) :=
    fun _ ↦ inferInstance
  let C : RegularProjectiveCurveCat ℂ :=
    RegularProjectiveCurveCat.ofRegularProperCurveCat (RegularProperCurveCat.of X)
  refine ⟨C, Iso.refl X, ⟨Category.id_comp _⟩,
    ⟨toricCurveFunctionFieldEquiv D eDual heDual u b hbdd h_int hPoly hne hc_vert hf_irr⟩⟩

end PaperLib.AlgebraicGeometry
