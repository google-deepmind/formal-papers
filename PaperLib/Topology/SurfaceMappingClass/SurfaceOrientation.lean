module

public import PaperLib.Topology.SurfaceMappingClass.CellularSurface
public import PaperLib.Topology.SurfaceMappingClass.StdTriangleBary
public import PaperLib.Topology.SurfaceMappingClass.TriangulationToDisk
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Homological

import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Geometry.Manifold.HasGroupoid
import Mathlib.LinearAlgebra.Complex.Determinant
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.OpenEmbedding
import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Smooth

/-!
# Orienting Unoriented Surface Triangulations via Homological Orientations

Given a connected Hausdorff 2-manifold `S` equipped with a homological orientation
`o : TauCeti.HomologicalOrientation S E 2` (`finrank ℝ E = 2`) and a finite unoriented
triangulation `f : T × stdTriangle → S` whose opposite darts always lie in distinct triangles,
this module produces an `OrientedTriangulation T` whose quotient `TriangulationQuotient K` is
homeomorphic to `S`.

## Main results

* `TopologicalSpace.exists_orientedTriangulation_of_unoriented`: flips negatively oriented
  triangles via complex conjugation, proves every side gluing becomes orientation-reversing via
  open-diamond local homology comparison, and establishes dual face-adjacency connectivity by
  punctured 2-manifold connectedness.
-/

public section

noncomputable section

open CategoryTheory Complex Module Real Set Topology unitInterval

namespace TopologicalSpace

private lemma regularPolyParam_def' (n : ℕ) [NeZero n] (i : Fin n) (t : I) :
    regularPolyParam n i t =
      (1 - (t : ℝ)) • regularPolyVertex n i + (t : ℝ) • regularPolyVertex n (i + 1) := rfl

private lemma triangulationRel_def' {F : Type} (K : OrientedTriangulation F)
    (x y : F × stdTriangle) :
    triangulationRel K x y ↔
      ∃ (t : F) (i : Fin 3) (s : I), x.1 = t ∧ x.2.val = regularPolyParam 3 i s ∧
        y.1 = (K.opp (t, i)).1 ∧
        y.2.val = regularPolyParam 3 (K.opp (t, i)).2 (unitInterval.symm s) := Iff.rfl

/-! ### Section 1: Homological Orientations on `ℂ` and Determinant Signs -/

section HomologicalComplex

/-- Transfer a `ChartedSpace E M` structure along a continuous linear equivalence
`E ≃L[ℝ] F`. -/
@[instance_reducible]
private def chartedSpaceOfCLE {E F M : Type} [TopologicalSpace M]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [ChartedSpace E M] (L : E ≃L[ℝ] F) : ChartedSpace F M where
  atlas :=
    (fun φ : OpenPartialHomeomorph M E ↦ φ.trans L.toHomeomorph.toOpenPartialHomeomorph) ''
      atlas E M
  chartAt x := (chartAt E x).trans L.toHomeomorph.toOpenPartialHomeomorph
  mem_chart_source x := ⟨mem_chart_source E x, Set.mem_univ _⟩
  chart_mem_atlas x := ⟨chartAt E x, chart_mem_atlas E x, rfl⟩

/-- Changing model space by a continuous linear equivalence preserves `localHomologyTransport`. -/
private lemma localHomologyTransport_of_cle {S E F : Type} [TopologicalSpace S] [T2Space S]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E S]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (L : E ≃L[ℝ] F) (k : ℕ) {x y : FundamentalGroupoid S} (f : x ⟶ y) :
    let _ : ChartedSpace F S := chartedSpaceOfCLE L
    TauCeti.localHomologyTransport (ModuleCat.of ℤ (ULift.{0} ℤ)) S F k f =
      TauCeti.localHomologyTransport (ModuleCat.of ℤ (ULift.{0} ℤ)) S E k f := by
  let _ : ChartedSpace F S := chartedSpaceOfCLE L
  refine TauCeti.eq_localHomologyTransport (ModuleCat.of ℤ (ULift.{0} ℤ)) k
    (fun {a b} g ↦ TauCeti.localHomologyTransport (ModuleCat.of ℤ (ULift.{0} ℤ)) S F k g)
    (fun g₁ g₂ ↦
      TauCeti.localHomologyTransport_comp (ModuleCat.of ℤ (ULift.{0} ℤ)) S F k g₁ g₂)
    ?_ f
  intro φ K hK hKc hKφ a b γ hγ
  let ψ : OpenPartialHomeomorph S F := φ.trans L.toHomeomorph.toOpenPartialHomeomorph
  let K' : Set F := L '' K
  have hK' : Convex ℝ K' := hK.linear_image L.toLinearMap
  have hKc' : IsCompact K' := hKc.image L.continuous
  have hK'ψ : K' ⊆ ψ.target := by
    rintro _ ⟨z, hz, rfl⟩; exact ⟨Set.mem_univ _, by simpa using hKφ hz⟩
  have himg : ψ.symm '' K' = φ.symm '' K := by
    ext p; constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; exact ⟨z, hz, by simp [ψ]⟩
    · rintro ⟨z, hz, rfl⟩; exact ⟨L z, ⟨z, hz, rfl⟩, by simp [ψ]⟩
  have hres := TauCeti.localHomologyRestriction_comp_localHomologyTransport
    (ModuleCat.of ℤ (ULift.{0} ℤ)) ψ hK' hKc' hK'ψ γ (fun s ↦ himg ▸ hγ s) k
  have hgen : ∀ (U : Set S) (hγU : ∀ s, γ s ∈ U), U = φ.symm '' K →
      (TauCeti.localHomologyRestriction (ModuleCat.of ℤ (ULift.{0} ℤ))
          (Set.singleton_subset_iff.2 (γ.source ▸ hγU 0)) k ≫
        TauCeti.localHomologyTransport (ModuleCat.of ℤ (ULift.{0} ℤ)) S F k
          (Path.Homotopic.Quotient.mk γ) =
        TauCeti.localHomologyRestriction (ModuleCat.of ℤ (ULift.{0} ℤ))
          (Set.singleton_subset_iff.2 (γ.target ▸ hγU 1)) k) →
      (TauCeti.localHomologyRestriction (ModuleCat.of ℤ (ULift.{0} ℤ))
          (Set.singleton_subset_iff.2 (γ.source ▸ hγ 0)) k ≫
        TauCeti.localHomologyTransport (ModuleCat.of ℤ (ULift.{0} ℤ)) S F k
          (Path.Homotopic.Quotient.mk γ) =
        TauCeti.localHomologyRestriction (ModuleCat.of ℤ (ULift.{0} ℤ))
          (Set.singleton_subset_iff.2 (γ.target ▸ hγ 1)) k) := by rintro _ _ rfl h; exact h
  exact hgen (ψ.symm '' K') (fun s ↦ himg ▸ hγ s) himg hres

/-- Transfer a homological orientation on `(S, E)` to `(S, ℂ)` along `E ≃L[ℝ] ℂ`. -/
private def homologicalOrientationToComplex {S E : Type} [TopologicalSpace S] [T2Space S]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E S]
    (L : E ≃L[ℝ] ℂ) (o : TauCeti.HomologicalOrientation S E 2) :
    let _ : ChartedSpace ℂ S := chartedSpaceOfCLE L
    TauCeti.HomologicalOrientation S ℂ 2 :=
  let _ : ChartedSpace ℂ S := chartedSpaceOfCLE L
  { toFun := o.toFun
    localOrientationTransport_toFun' := fun f ↦ Subtype.ext <| by
      rw [TauCeti.coe_localOrientationTransport, localHomologyTransport_of_cle L 2 f,
        ← TauCeti.coe_localOrientationTransport]
      exact congrArg Subtype.val (o.localOrientationTransport_apply f) }

/-- Canonical homological orientation of `ℂ` induced by the standard basis `{1, I}`. -/
private def stdComplexOrient : TauCeti.HomologicalOrientation ℂ ℂ 2 where
  toFun x := (OpenPartialHomeomorph.refl ℂ).localOrientationOfOrientedChart (Set.mem_univ x)
    Complex.basisOneI.orientation Complex.finrank_real_complex
  localOrientationTransport_toFun' {x y} f := by
    induction f using Path.Homotopic.Quotient.ind with | mk γ =>
    obtain ⟨R, hR⟩ := (isCompact_range γ.continuous).isBounded.subset_closedBall (0 : ℂ)
    exact (OpenPartialHomeomorph.refl ℂ).localOrientationTransport_localOrientationOfOrientedChart
      Complex.basisOneI.orientation Complex.finrank_real_complex
      (convex_closedBall (0 : ℂ) R) (isCompact_closedBall (0 : ℂ) R) (Set.subset_univ _)
      γ (fun t ↦ ⟨γ t, hR ⟨t, rfl⟩, rfl⟩) (Set.mem_univ x.as) (Set.mem_univ y.as)

/-- Canonical orientation on an open subset `U : Opens ℂ`. -/
private def stdOpenOrient (U : Opens ℂ) : TauCeti.HomologicalOrientation U ℂ 2 :=
  stdComplexOrient.comap U.isOpen.isOpenEmbedding_subtypeVal

private lemma stdComplexOrient_comap_homeomorph_eq_of_det
    (e : ℂ ≃ₜ ℂ) {f' : ℂ →L[ℝ] ℂ} {x : ℂ} (hf : HasFDerivAt e f' x)
    (hdet : f'.det ≠ 0) :
    (0 < f'.det → stdComplexOrient.comap e.isOpenEmbedding = stdComplexOrient) ∧
    (f'.det < 0 → stdComplexOrient.comap e.isOpenEmbedding = -stdComplexOrient) := by
  let ec : C(ℂ, ℂ) := ⟨e, e.continuous⟩
  have hsmooth :=
    (OpenPartialHomeomorph.refl ℂ).localHomologyMap_restrict_localOrientationOfOrientedChart
      Complex.basisOneI.orientation Complex.finrank_real_complex (OpenPartialHomeomorph.refl ℂ) ec
      (Set.mem_univ x) (Set.mem_univ (e x)) isOpen_univ (Set.mem_univ x)
      (fun z _ hz ↦ e.injective hz) hf hdet
  have hpre1 : (⟨Subtype.val, isOpen_univ.isOpenEmbedding_subtypeVal.continuous⟩ :
      C(↥(Set.univ : Set ℂ), ℂ)) ⁻¹' {x} ⊆ {⟨x, Set.mem_univ x⟩} :=
    fun _ hz ↦ Subtype.ext hz
  have hpre2 : ec ⁻¹' {e x} ⊆ {x} := fun _ hz ↦ e.injective hz
  have hpre12 : (ec.restrict Set.univ) ⁻¹' {e x} ⊆ {⟨x, Set.mem_univ x⟩} :=
    fun _ hz ↦ Set.mem_singleton_iff.mpr (Subtype.ext (e.injective (by simpa [ec] using hz)))
  have hlhs : TauCeti.localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) (ec.restrict Set.univ)
        (S := {⟨x, Set.mem_univ x⟩}) (T := {e x}) hpre12 2
        ((isOpen_univ.isOpenEmbedding_subtypeVal.localOrientationEquiv
          ⟨x, Set.mem_univ x⟩ 2).symm (stdComplexOrient x)).val =
      (e.isOpenEmbedding.localOrientationEquiv x 2 (stdComplexOrient x)).val := by
    have hcomp : ec.restrict Set.univ =
        ec.comp ⟨Subtype.val, isOpen_univ.isOpenEmbedding_subtypeVal.continuous⟩ :=
      ContinuousMap.ext fun _ ↦ rfl
    rw [TauCeti.localHomologyMap_congr (ModuleCat.of ℤ (ULift.{0} ℤ)) hcomp
        (S := {⟨x, Set.mem_univ x⟩}) (T := {e x}) (fun _ hz ↦ hpre1 (hpre2 hz)) 2,
      ← TauCeti.localHomologyMap_comp (ModuleCat.of ℤ (ULift.{0} ℤ)) _ _ hpre1 hpre2 2,
      ConcreteCategory.comp_apply,
      isOpen_univ.isOpenEmbedding_subtypeVal.localHomologyMap_localOrientationEquiv_symm
        ⟨x, Set.mem_univ x⟩ (stdComplexOrient x) hpre1,
      IsOpenEmbedding.coe_localOrientationEquiv, TauCeti.localHomologyIsoOfIsOpenEmbedding_hom]
  have heq : (e.isOpenEmbedding.localOrientationEquiv x 2 (stdComplexOrient x)).val =
      (SignType.sign f'.det : ℤ) • (stdComplexOrient (e x)).val := hlhs.symm.trans hsmooth
  refine ⟨fun hpos ↦ ?_, fun hneg ↦ ?_⟩
  · rw [sign_pos hpos, SignType.coe_one, one_zsmul] at heq
    refine TauCeti.HomologicalOrientation.eq_of_apply_eq (x := x)
      ((e.isOpenEmbedding.localOrientationEquiv x 2).injective ?_)
    rw [TauCeti.HomologicalOrientation.localOrientationEquiv_comap_apply]
    exact (Subtype.ext heq).symm
  · rw [sign_neg hneg, SignType.coe_neg_one, neg_one_zsmul] at heq
    refine TauCeti.HomologicalOrientation.eq_of_apply_eq (x := x)
      ((e.isOpenEmbedding.localOrientationEquiv x 2).injective ?_)
    rw [TauCeti.HomologicalOrientation.localOrientationEquiv_comap_apply,
      TauCeti.HomologicalOrientation.neg_apply, IsOpenEmbedding.localOrientationEquiv_neg]
    exact (neg_eq_iff_eq_neg.mpr (Subtype.ext heq)).symm

private lemma stdOpenOrient_comap_of_homeomorph {U V : Opens ℂ}
    (e : ℂ ≃ₜ ℂ) {f' : ℂ →L[ℝ] ℂ} {x : ℂ} (hf : HasFDerivAt e f' x)
    (hdet : f'.det ≠ 0) {φ : V → U} (hφ : IsOpenEmbedding φ)
    (hcomm : ∀ z : V, (φ z : ℂ) = e z.val) :
    (0 < f'.det → (stdOpenOrient U).comap hφ = stdOpenOrient V) ∧
    (f'.det < 0 → (stdOpenOrient U).comap hφ = -(stdOpenOrient V)) := by
  let hV : IsOpenEmbedding (Subtype.val : V → ℂ) := V.isOpen.isOpenEmbedding_subtypeVal
  have hbase :
      (stdOpenOrient U).comap hφ = (stdComplexOrient.comap e.isOpenEmbedding).comap hV := by
    dsimp only [stdOpenOrient]
    rw [TauCeti.HomologicalOrientation.comap_comap,
      stdComplexOrient.comap_congr (U.isOpen.isOpenEmbedding_subtypeVal.comp hφ)
        (e.isOpenEmbedding.comp hV) (funext hcomm),
      ← TauCeti.HomologicalOrientation.comap_comap (hj := hV) (hj' := e.isOpenEmbedding)]
  have h := stdComplexOrient_comap_homeomorph_eq_of_det e hf hdet
  exact ⟨fun hp ↦ by rw [hbase, h.1 hp]; rfl,
    fun hn ↦ by rw [hbase, h.2 hn, TauCeti.HomologicalOrientation.comap_neg]; rfl⟩

private lemma det_complex_clm (L : ℂ →L[ℝ] ℂ) :
    L.det = (L 1).re * (L Complex.I).im - (L Complex.I).re * (L 1).im := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp only [LinearMap.toMatrix_apply, ContinuousLinearMap.coe_coe,
    Complex.coe_basisOneI_repr, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [show Complex.basisOneI 0 = 1 from by rw [Complex.coe_basisOneI]; rfl,
    show Complex.basisOneI 1 = Complex.I from by rw [Complex.coe_basisOneI]; rfl]

private lemma det_conjCLE_neg : (Complex.conjCLE : ℂ →L[ℝ] ℂ).det < 0 := by
  rw [det_complex_clm]; simp

private lemma isOpenEmbedding_homeo_opens (e : ℂ ≃ₜ ℂ) {U V : Opens ℂ}
    (hmap : ∀ z : V, e z.val ∈ U) :
    IsOpenEmbedding (fun z : V ↦ (⟨e z.val, hmap z⟩ : U)) := by
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap
    ((e.continuous.comp continuous_subtypeVal).subtype_mk _)
    (fun _ _ hab ↦ Subtype.ext (e.injective (congrArg Subtype.val hab))) fun W hW ↦ ?_
  have himg : (Subtype.val : U → ℂ) ⁻¹' (e '' ((Subtype.val : V → ℂ) '' W)) =
      (fun z : V ↦ (⟨e z.val, hmap z⟩ : U)) '' W := by
    ext ⟨w, hw⟩; constructor
    · rintro ⟨_, ⟨z, hzW, rfl⟩, hzw⟩; exact ⟨z, hzW, Subtype.ext hzw⟩
    · rintro ⟨z, hzW, hzw⟩; exact ⟨z.val, ⟨z, hzW, rfl⟩, congrArg Subtype.val hzw⟩
  rw [← himg]
  exact (e.isOpenMap _ (V.isOpen.isOpenEmbedding_subtypeVal.isOpenMap W hW)).preimage
    continuous_subtypeVal

end HomologicalComplex

/-! ### Section 2: Open Diamond Affine Maps and Automatic Orientation-Reversing Gluing -/

section DiamondAndFlip

private def intStdTri : Opens ℂ := ⟨interior stdTriangle, isOpen_interior⟩

private lemma connectedSpace_intStdTri : ConnectedSpace intStdTri :=
  isConnected_iff_connectedSpace.mp
    ⟨⟨0, zero_mem_interior_stdTriangle⟩, convex_interior_stdTriangle.isPreconnected⟩

private def openDiamond : Opens ℂ :=
  ⟨{z : ℂ | |z.re| + |z.im| < 1},
    isOpen_lt ((continuous_abs.comp Complex.continuous_re).add
      (continuous_abs.comp Complex.continuous_im)) continuous_const⟩

private lemma connectedSpace_openDiamond : ConnectedSpace openDiamond := by
  apply isConnected_iff_connectedSpace.mp
  refine ⟨⟨0, by simp [openDiamond]⟩, ?_⟩
  have hconv : Convex ℝ (openDiamond : Set ℂ) := by
    intro x hx y hy a b ha hb hab
    simp only [openDiamond, Opens.coe_mk, Set.mem_ofPred_eq] at hx hy ⊢
    rw [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.real_smul,
      Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.im_ofReal_mul]
    have h1 : |a * x.re + b * y.re| ≤ a * |x.re| + b * |y.re| :=
      (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])
    have h2 : |a * x.im + b * y.im| ≤ a * |x.im| + b * |y.im| :=
      (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])
    have hsum : a * |x.re| + b * |y.re| + (a * |x.im| + b * |y.im|) =
        a * (|x.re| + |x.im|) + b * (|y.re| + |y.im|) := by ring
    by_cases ha0 : a = 0
    · nlinarith
    · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      nlinarith
  exact hconv.isPreconnected

private def openDiamondPos : Opens ℂ :=
  ⟨(openDiamond : Set ℂ) ∩ {z : ℂ | 0 < z.im},
    openDiamond.isOpen.inter (isOpen_lt continuous_const Complex.continuous_im)⟩

private def openDiamondNeg : Opens ℂ :=
  ⟨(openDiamond : Set ℂ) ∩ {z : ℂ | z.im < 0},
    openDiamond.isOpen.inter (isOpen_lt Complex.continuous_im continuous_const)⟩

private lemma nonempty_openDiamondPos : Nonempty openDiamondPos :=
  ⟨⟨((1 / 2 : ℝ) : ℂ) * Complex.I, by
    change |(((1 / 2 : ℝ) : ℂ) * Complex.I).re| +
      |(((1 / 2 : ℝ) : ℂ) * Complex.I).im| < 1 ∧
      0 < (((1 / 2 : ℝ) : ℂ) * Complex.I).im
    norm_num⟩⟩

private lemma nonempty_openDiamondNeg : Nonempty openDiamondNeg :=
  ⟨⟨((-(1 / 2) : ℝ) : ℂ) * Complex.I, by
    change |(((-(1 / 2) : ℝ) : ℂ) * Complex.I).re| +
      |(((-(1 / 2) : ℝ) : ℂ) * Complex.I).im| < 1 ∧
      (((-(1 / 2) : ℝ) : ℂ) * Complex.I).im < 0
    norm_num⟩⟩

private def diamondPosMap (k : Fin 3) (z : ℂ) : ℂ :=
  ((1 - z.re - z.im) / 2) • regularPolyVertex 3 k +
    ((1 + z.re - z.im) / 2) • regularPolyVertex 3 (k + 1) +
    z.im • regularPolyVertex 3 (k + 2)

private def diamondPosInv (k : Fin 3) (w : ℂ) : ℂ :=
  ((stdTriBary (k + 1) w - stdTriBary k w : ℝ) : ℂ) +
    ((stdTriBary (k + 2) w : ℝ) : ℂ) * Complex.I

private lemma diamondPosMap_bary (k : Fin 3) (z : ℂ) :
    stdTriBary k (diamondPosMap k z) = (1 - z.re - z.im) / 2 ∧
    stdTriBary (k + 1) (diamondPosMap k z) = (1 + z.re - z.im) / 2 ∧
    stdTriBary (k + 2) (diamondPosMap k z) = z.im :=
  stdTriBary_comb k (a := (1 - z.re - z.im) / 2) (b := (1 + z.re - z.im) / 2) (c := z.im) (by ring)

private def diamondPosHomeo (k : Fin 3) : ℂ ≃ₜ ℂ where
  toFun := diamondPosMap k
  invFun := diamondPosInv k
  left_inv z := by
    have hb := diamondPosMap_bary k z
    apply Complex.ext
    · simp only [diamondPosInv, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
        Complex.I_re, Complex.I_im, Complex.ofReal_im, hb.1, hb.2.1]; ring
    · simp only [diamondPosInv, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
        Complex.I_re, Complex.I_im, Complex.ofReal_re, hb.2.2]; ring
  right_inv w := by
    have hre : (diamondPosInv k w).re = stdTriBary (k + 1) w - stdTriBary k w := by
      simp [diamondPosInv]
    have him : (diamondPosInv k w).im = stdTriBary (k + 2) w := by simp [diamondPosInv]
    have hsum : stdTriBary k w + stdTriBary (k + 1) w + stdTriBary (k + 2) w = 1 := by
      rcases k with ⟨k, hk⟩; interval_cases k
      · exact stdTriBary_sum w
      · change stdTriBary 1 w + stdTriBary 2 w + stdTriBary 0 w = 1; linarith [stdTriBary_sum w]
      · change stdTriBary 2 w + stdTriBary 0 w + stdTriBary 1 w = 1; linarith [stdTriBary_sum w]
    change ((1 - (diamondPosInv k w).re - (diamondPosInv k w).im) / 2) • regularPolyVertex 3 k +
      ((1 + (diamondPosInv k w).re - (diamondPosInv k w).im) / 2) • regularPolyVertex 3 (k + 1) +
      (diamondPosInv k w).im • regularPolyVertex 3 (k + 2) = w
    rw [hre, him,
      show (1 - (stdTriBary (k + 1) w - stdTriBary k w) - stdTriBary (k + 2) w) / 2 =
        stdTriBary k w by linarith,
      show (1 + (stdTriBary (k + 1) w - stdTriBary k w) - stdTriBary (k + 2) w) / 2 =
        stdTriBary (k + 1) w by linarith]
    rcases k with ⟨k, hk⟩; interval_cases k
    · exact stdTriBary_reconstruct w
    · change stdTriBary 1 w • regularPolyVertex 3 1 + stdTriBary 2 w • regularPolyVertex 3 2 +
        stdTriBary 0 w • regularPolyVertex 3 0 = w
      simpa only [add_assoc, add_comm, add_left_comm] using stdTriBary_reconstruct w
    · change stdTriBary 2 w • regularPolyVertex 3 2 + stdTriBary 0 w • regularPolyVertex 3 0 +
        stdTriBary 1 w • regularPolyVertex 3 1 = w
      simpa only [add_assoc, add_comm, add_left_comm] using stdTriBary_reconstruct w
  continuous_toFun := by
    change Continuous fun z : ℂ ↦ ((1 - z.re - z.im) / 2) • regularPolyVertex 3 k +
      ((1 + z.re - z.im) / 2) • regularPolyVertex 3 (k + 1) + z.im • regularPolyVertex 3 (k + 2)
    fun_prop
  continuous_invFun := by
    have := continuous_stdTriBary k; have := continuous_stdTriBary (k + 1)
    have := continuous_stdTriBary (k + 2)
    change Continuous fun w : ℂ ↦ ((stdTriBary (k + 1) w - stdTriBary k w : ℝ) : ℂ) +
      ((stdTriBary (k + 2) w : ℝ) : ℂ) * Complex.I
    fun_prop

private def diamondPosLinear (k : Fin 3) : ℂ →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun z := ((-z.re - z.im) / 2) • regularPolyVertex 3 k +
        ((z.re - z.im) / 2) • regularPolyVertex 3 (k + 1) + z.im • regularPolyVertex 3 (k + 2)
      map_add' x y := by
        simp only [Complex.add_re, Complex.add_im]
        rw [show (-(x.re + y.re) - (x.im + y.im)) / 2 =
              (-x.re - x.im) / 2 + (-y.re - y.im) / 2 by ring,
          show (x.re + y.re - (x.im + y.im)) / 2 =
              (x.re - x.im) / 2 + (y.re - y.im) / 2 by ring,
          add_smul, add_smul, add_smul]
        simp only [Complex.real_smul]; push_cast; ring
      map_smul' r x := by
        simp only [Complex.real_smul, Complex.re_ofReal_mul, Complex.im_ofReal_mul,
          RingHom.id_apply]
        rw [show (-(r * x.re) - r * x.im) / 2 = r * ((-x.re - x.im) / 2) by ring,
          show (r * x.re - r * x.im) / 2 = r * ((x.re - x.im) / 2) by ring]
        push_cast; ring }

private lemma hasFDerivAt_diamondPosHomeo (k : Fin 3) (x : ℂ) :
    HasFDerivAt (diamondPosHomeo k) (diamondPosLinear k) x := by
  have haff : (diamondPosHomeo k : ℂ → ℂ) =
      fun z ↦ diamondPosMap k 0 + diamondPosLinear k z := by
    ext z; change diamondPosMap k z = diamondPosMap k 0 + diamondPosLinear k z
    simp only [diamondPosMap, diamondPosLinear, LinearMap.coe_toContinuousLinearMap',
      LinearMap.coe_mk, AddHom.coe_mk, Complex.zero_re, Complex.zero_im, zero_smul, add_zero]
    rw [show (1 - z.re - z.im) / 2 = (1 - 0 - 0) / 2 + (-z.re - z.im) / 2 by ring,
      show (1 + z.re - z.im) / 2 = (1 + 0 - 0) / 2 + (z.re - z.im) / 2 by ring,
      add_smul, add_smul]
    simp only [Complex.real_smul]; push_cast; ring
  rw [haff]; exact (diamondPosLinear k).hasFDerivAt.const_add _

private lemma det_diamondPosLinear_pos (k : Fin 3) : 0 < (diamondPosLinear k).det := by
  rw [det_complex_clm]; obtain ⟨r0, i0, r1, i1, r2, i2⟩ := regularPolyVertex_three_re_im
  have hsqrt : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  rcases k with ⟨k, hk⟩; interval_cases k
  · change 0 < ((diamondPosLinear 0) 1).re * ((diamondPosLinear 0) Complex.I).im -
      ((diamondPosLinear 0) Complex.I).re * ((diamondPosLinear 0) 1).im
    simp only [diamondPosLinear, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
      AddHom.coe_mk, Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im,
      show (0 : Fin 3) + 1 = 1 from rfl, show (0 : Fin 3) + 2 = 2 from rfl, Complex.add_re,
      Complex.add_im, Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, r0, i0, r1, i1, r2, i2]
    nlinarith
  · change 0 < ((diamondPosLinear 1) 1).re * ((diamondPosLinear 1) Complex.I).im -
      ((diamondPosLinear 1) Complex.I).re * ((diamondPosLinear 1) 1).im
    simp only [diamondPosLinear, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
      AddHom.coe_mk, Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im,
      show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl, Complex.add_re,
      Complex.add_im, Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, r0, i0, r1, i1, r2, i2]
    nlinarith
  · change 0 < ((diamondPosLinear 2) 1).re * ((diamondPosLinear 2) Complex.I).im -
      ((diamondPosLinear 2) Complex.I).re * ((diamondPosLinear 2) 1).im
    simp only [diamondPosLinear, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
      AddHom.coe_mk, Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im,
      show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl, Complex.add_re,
      Complex.add_im, Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, r0, i0, r1, i1, r2, i2]
    nlinarith

private def diamondNegHomeo (k : Fin 3) : ℂ ≃ₜ ℂ :=
  Complex.conjCLE.toHomeomorph.trans (diamondPosHomeo k)

private lemma hasFDerivAt_diamondNegHomeo (k : Fin 3) (x : ℂ) :
    HasFDerivAt (diamondNegHomeo k)
      ((diamondPosLinear k).comp (Complex.conjCLE : ℂ →L[ℝ] ℂ)) x :=
  (hasFDerivAt_diamondPosHomeo k (starRingEnd ℂ x)).comp x Complex.conjCLE.hasFDerivAt

private lemma det_diamondNegLinear_neg (k : Fin 3) :
    ((diamondPosLinear k).comp (Complex.conjCLE : ℂ →L[ℝ] ℂ)).det < 0 := by
  rw [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp]
  have h1 : 0 < (diamondPosLinear k).det := det_diamondPosLinear_pos k
  have h2 : (Complex.conjCLE : ℂ →L[ℝ] ℂ).det < 0 := det_conjCLE_neg
  rw [ContinuousLinearMap.det] at h1 h2; nlinarith

private lemma diamondPosHomeo_mem_stdTriangle (k : Fin 3) {z : ℂ}
    (hz : z ∈ openDiamond) (him : 0 ≤ z.im) : diamondPosHomeo k z ∈ stdTriangle := by
  have hz' : |z.re| + z.im < 1 := by simpa [openDiamond, abs_of_nonneg him] using hz
  have hb := diamondPosMap_bary k z; rw [mem_stdTriangle_iff]; intro j
  have hjk : j = k ∨ j = k + 1 ∨ j = k + 2 := by fin_cases j <;> fin_cases k <;> decide
  rcases hjk with h | h | h <;> rw [h]
  · change 0 ≤ stdTriBary k (diamondPosMap k z); rw [hb.1]; linarith [le_abs_self z.re]
  · change 0 ≤ stdTriBary (k + 1) (diamondPosMap k z); rw [hb.2.1]; linarith [neg_le_abs z.re]
  · change 0 ≤ stdTriBary (k + 2) (diamondPosMap k z); rw [hb.2.2]; exact him

private lemma diamondPosHomeo_mem_interior (k : Fin 3) {z : ℂ} (hz : z ∈ openDiamondPos) :
    diamondPosHomeo k z ∈ interior stdTriangle := by
  have him : 0 < z.im := hz.2
  have hz' : |z.re| + z.im < 1 := by simpa [openDiamond, abs_of_pos him] using hz.1
  have hb := diamondPosMap_bary k z; rw [mem_interior_stdTriangle_iff]; intro j
  have hjk : j = k ∨ j = k + 1 ∨ j = k + 2 := by fin_cases j <;> fin_cases k <;> decide
  rcases hjk with h | h | h <;> rw [h]
  · change 0 < stdTriBary k (diamondPosMap k z); rw [hb.1]; linarith [le_abs_self z.re]
  · change 0 < stdTriBary (k + 1) (diamondPosMap k z); rw [hb.2.1]; linarith [neg_le_abs z.re]
  · change 0 < stdTriBary (k + 2) (diamondPosMap k z); rw [hb.2.2]; exact him

private lemma diamondNegHomeo_mem_stdTriangle (k : Fin 3) {z : ℂ}
    (hz : z ∈ openDiamond) (him : z.im ≤ 0) : diamondNegHomeo k z ∈ stdTriangle :=
  diamondPosHomeo_mem_stdTriangle k (by simpa [openDiamond] using hz)
    (by change 0 ≤ ((starRingEnd ℂ) z).im; simp only [Complex.conj_im]; linarith)

private lemma diamondNegHomeo_mem_interior (k : Fin 3) {z : ℂ} (hz : z ∈ openDiamondNeg) :
    diamondNegHomeo k z ∈ interior stdTriangle := by
  have him : z.im < 0 := hz.2
  exact diamondPosHomeo_mem_interior k ⟨by simpa [openDiamond] using hz.1,
    by change 0 < ((starRingEnd ℂ) z).im; simp only [Complex.conj_im]; linarith⟩

private lemma diamondPosHomeo_of_im_zero (k : Fin 3) {z : ℂ}
    (hz : z ∈ openDiamond) (him : z.im = 0) :
    let s : I := ⟨(1 + z.re) / 2, by
      have h1 := abs_lt.mp (by simpa [openDiamond, him] using hz : |z.re| < 1)
      exact ⟨by linarith, by linarith⟩⟩
    0 < (s : ℝ) ∧ (s : ℝ) < 1 ∧ diamondPosHomeo k z = regularPolyParam 3 k s := by
  have h1 := abs_lt.mp (by simpa [openDiamond, him] using hz : |z.re| < 1)
  refine ⟨by linarith, by linarith, ?_⟩
  change diamondPosMap k z = regularPolyParam 3 k _
  simp only [diamondPosMap, him, sub_zero, zero_smul, add_zero, regularPolyParam_def']
  congr 2; ring

private lemma diamondNegHomeo_of_im_zero (k : Fin 3) {z : ℂ} (him : z.im = 0) :
    diamondNegHomeo k z = diamondPosHomeo k z :=
  congrArg (diamondPosHomeo k) (Complex.ext (by simp) (by simp [him]))

private lemma isQuotientMap_of_triMap {S T : Type} [TopologicalSpace S] [T2Space S] [Finite T]
    (f : T × stdTriangle → S) (hf_cont : ∀ t, Continuous (fun z : stdTriangle ↦ f (t, z)))
    (hf_surj : Function.Surjective f) :
    let _ : TopologicalSpace T := ⊥
    Continuous f ∧ Topology.IsQuotientMap f := by
  let _ : TopologicalSpace T := ⊥; have _ : DiscreteTopology T := ⟨rfl⟩
  have _ : CompactSpace T := Finite.compactSpace
  have hfC : Continuous f := continuous_iff_continuousAt.mpr fun ⟨t₀, z₀⟩ ↦ by
    have hopen : IsOpen ({t₀} ×ˢ (Set.univ : Set stdTriangle)) :=
      (isOpen_discrete {t₀}).prod isOpen_univ
    have heq : f =ᶠ[𝓝 (t₀, z₀)] fun p : T × stdTriangle ↦ f (t₀, p.2) :=
      Filter.eventually_of_mem (hopen.mem_nhds ⟨rfl, trivial⟩) fun ⟨t, z⟩ hp ↦ by
        have ht : t = t₀ := hp.1; rw [ht]
    exact ((hf_cont t₀).comp continuous_snd).continuousAt.congr heq.symm
  exact ⟨hfC, hfC.isClosedMap.isQuotientMap hfC hf_surj⟩

private lemma eqvGen_unorientedTriRel_interior {T : Type} {opp : Equiv.Perm (T × Fin 3)}
    {sign : (T × Fin 3) → Bool} (hopp : Function.Involutive opp)
    (hsign : ∀ e, sign (opp e) = sign e) {p q : T × stdTriangle}
    (h : Relation.EqvGen (unorientedTriRel opp sign) p q)
    (hp : p.2.val ∈ interior stdTriangle ∨ q.2.val ∈ interior stdTriangle) : p = q := by
  have hstep : ∀ a b, unorientedTriRel opp sign a b → a.2.val ∉ interior stdTriangle := by
    intro a b hab
    rcases (unorientedTriRel_iff opp sign a b).mp hab with ⟨t, i, s, _, ha2, _, _⟩
    rw [ha2]; exact regularPolyParam_three_notMem_interior i s
  induction h with
  | refl _ => rfl
  | rel a b hab =>
    rcases hp with ha | hb
    · exact absurd ha (hstep a b hab)
    · exact absurd hb (hstep b a (unorientedTriRel_symm hopp hsign hab))
  | symm _ _ _ ih => exact (ih hp.symm).symm
  | trans a b c _ _ ih1 ih2 =>
    rcases hp with ha | hc
    · have hab := ih1 (Or.inl ha); exact hab.trans (ih2 (Or.inl (hab ▸ ha)))
    · have hbc := ih2 (Or.inr hc); exact (ih1 (Or.inr (hbc.symm ▸ hc))).trans hbc

private lemma eqvGen_unorientedTriRel_openEdge {T : Type} {opp : Equiv.Perm (T × Fin 3)}
    {sign : (T × Fin 3) → Bool} (hopp : Function.Involutive opp)
    (hsign : ∀ e, sign (opp e) = sign e) (t₁ : T) (i₁ : Fin 3)
    (hsign1 : sign (t₁, i₁) = true) {s : I} (hs0 : 0 < (s : ℝ)) (hs1 : (s : ℝ) < 1) :
    let e₂ := opp (t₁, i₁)
    let p₁ : T × stdTriangle :=
      (t₁, ⟨regularPolyParam 3 i₁ s, regularPolyParam_mem_regularPolygon 3 i₁ s⟩)
    let p₂ : T × stdTriangle :=
      (e₂.1, ⟨regularPolyParam 3 e₂.2 s, regularPolyParam_mem_regularPolygon 3 e₂.2 s⟩)
    ∀ q : T × stdTriangle,
      Relation.EqvGen (unorientedTriRel opp sign) p₁ q → q = p₁ ∨ q = p₂ := by
  intro e₂ p₁ p₂ q hq; let S : Set (T × stdTriangle) := {p₁, p₂}
  have hstep : ∀ a b, unorientedTriRel opp sign a b → a ∈ S → b ∈ S := by
    intro a b hab haS
    rcases (unorientedTriRel_iff opp sign a b).mp hab with ⟨t, i, u, ha1, ha2, hb1, hb2⟩
    rcases haS with rfl | rfl
    · dsimp only [p₁] at ha1 ha2; subst ha1
      obtain ⟨rfl, rfl⟩ := regularPolyParam_three_eq_of_open hs0 hs1 ha2
      exact Or.inr (Prod.ext hb1 (Subtype.ext (by rw [hb2, hsign1, orientParam_true])))
    · dsimp only [p₂] at ha1 ha2; subst ha1
      obtain ⟨rfl, rfl⟩ := regularPolyParam_three_eq_of_open hs0 hs1 ha2
      have hopp2 : opp (e₂.1, e₂.2) = (t₁, i₁) := by
        simpa only [Prod.mk.eta] using hopp (t₁, i₁)
      have hsign2 : sign (e₂.1, e₂.2) = true := by
        rw [Prod.mk.eta]; exact (hsign (t₁, i₁)).trans hsign1
      exact Or.inl (Prod.ext (by rw [hb1, hopp2])
        (Subtype.ext (by rw [hb2, hopp2, hsign2, orientParam_true])))
  have hinv :
      ∀ a b, Relation.EqvGen (unorientedTriRel opp sign) a b → (a ∈ S ↔ b ∈ S) := by
    intro a b hab
    induction hab with
    | refl _ => exact Iff.rfl
    | rel u v huv => exact ⟨hstep u v huv, hstep v u (unorientedTriRel_symm hopp hsign huv)⟩
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  exact (hinv p₁ q hq).mp (Or.inl rfl)

private def triInteriorMap {S T : Type} (f : T × stdTriangle → S) (t : T) (z : intStdTri) : S :=
  f (t, ⟨z.val, interior_subset z.property⟩)

private lemma triInteriorMap_isOpenEmbedding {S T : Type} [TopologicalSpace S] [T2Space S]
    [Finite T] {opp : Equiv.Perm (T × Fin 3)} {sign : (T × Fin 3) → Bool}
    (hopp : Function.Involutive opp) (hsign : ∀ e, sign (opp e) = sign e)
    (f : T × stdTriangle → S) (hf_cont : ∀ t, Continuous (fun z : stdTriangle ↦ f (t, z)))
    (hf_surj : Function.Surjective f)
    (hf_ker : ∀ p q, f p = f q ↔ Relation.EqvGen (unorientedTriRel opp sign) p q)
    (t : T) : IsOpenEmbedding (triInteriorMap f t) := by
  let _ : TopologicalSpace T := ⊥; have _ : DiscreteTopology T := ⟨rfl⟩
  have hf_quot := (isQuotientMap_of_triMap f hf_cont hf_surj).2
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap
    ((hf_cont t).comp (continuous_subtypeVal.subtype_mk _))
    (fun z₁ z₂ heq ↦ Subtype.ext (congrArg (fun p : T × stdTriangle ↦ p.2.val)
      (eqvGen_unorientedTriRel_interior hopp hsign ((hf_ker _ _).mp heq) (Or.inl z₁.property))))
    fun V hV ↦ ?_
  rw [← hf_quot.isOpen_preimage]
  have hpre : f ⁻¹' (triInteriorMap f t '' V) =
      {p : T × stdTriangle | p.1 = t ∧ p.2.val ∈ (Subtype.val : intStdTri → ℂ) '' V} := by
    ext ⟨t', z'⟩; constructor
    · rintro ⟨z, hzV, hfz⟩
      have hpeq :=
        eqvGen_unorientedTriRel_interior hopp hsign ((hf_ker _ _).mp hfz) (Or.inl z.property)
      exact ⟨(congrArg Prod.fst hpeq).symm, z, hzV,
        congrArg (fun p : T × stdTriangle ↦ p.2.val) hpeq⟩
    · rintro ⟨rfl, z, hzV, hz'⟩
      exact ⟨z, hzV, by dsimp only [triInteriorMap]; congr 2; exact Subtype.ext hz'⟩
  rw [hpre]
  exact ((isOpen_discrete {t}).preimage continuous_fst).inter
    ((intStdTri.isOpen.isOpenEmbedding_subtypeVal.isOpenMap V hV).preimage
      (continuous_subtypeVal.comp continuous_snd))

/-- If every triangle interior pulls back `oℂ` to `+stdOpenOrient intStdTri`, then every side
gluing flag must be `false` (orientation-reversing). -/
private lemma sign_eq_false_of_all_pos {S T : Type} [TopologicalSpace S] [T2Space S]
    [Finite T] (csℂ : ChartedSpace ℂ S)
    (oℂ : @TauCeti.HomologicalOrientation S ℂ _ _ _ _ _ csℂ 2)
    {opp : Equiv.Perm (T × Fin 3)} {sign : (T × Fin 3) → Bool}
    (hopp : Function.Involutive opp) (hopp_fst : ∀ e, (opp e).1 ≠ e.1)
    (hsign : ∀ e, sign (opp e) = sign e)
    (f : T × stdTriangle → S)
    (hf_cont : ∀ t, Continuous (fun z : stdTriangle ↦ f (t, z)))
    (hf_surj : Function.Surjective f)
    (hf_ker : ∀ p q, f p = f q ↔ Relation.EqvGen (unorientedTriRel opp sign) p q)
    (hpos : ∀ t : T,
      @TauCeti.HomologicalOrientation.comap intStdTri S ℂ _ _ _ _ _ _ _ _ csℂ 2
        (triInteriorMap f t) oℂ
        (triInteriorMap_isOpenEmbedding hopp hsign f hf_cont hf_surj hf_ker t) =
      stdOpenOrient intStdTri)
    (e : T × Fin 3) : sign e = false := by
  let _ : ChartedSpace ℂ S := csℂ
  let _ : TopologicalSpace T := ⊥
  have _ : DiscreteTopology T := ⟨rfl⟩
  by_contra htrue
  have hsign_true : sign e = true := by cases h : sign e <;> simp_all
  rcases e with ⟨t₁, i₁⟩
  set e₂ := opp (t₁, i₁); set t₂ := e₂.1; set i₂ := e₂.2
  have ht_ne : t₂ ≠ t₁ := hopp_fst (t₁, i₁)
  have hf_quot := (isQuotientMap_of_triMap f hf_cont hf_surj).2
  let j : openDiamond → S := fun z ↦
    if h : 0 ≤ z.val.im then
      f (t₁, ⟨diamondPosHomeo i₁ z.val, diamondPosHomeo_mem_stdTriangle i₁ z.property h⟩)
    else
      f (t₂, ⟨diamondNegHomeo i₂ z.val,
        diamondNegHomeo_mem_stdTriangle i₂ z.property (le_of_not_ge h)⟩)
  have hj_zero : ∀ z : openDiamond, ∀ him : z.val.im = 0,
      f (t₁, ⟨diamondPosHomeo i₁ z.val, diamondPosHomeo_mem_stdTriangle i₁ z.property him.ge⟩) =
        f (t₂, ⟨diamondNegHomeo i₂ z.val,
          diamondNegHomeo_mem_stdTriangle i₂ z.property him.le⟩) := by
    intro z him
    have h1 := diamondPosHomeo_of_im_zero i₁ z.property him
    have h2 := diamondPosHomeo_of_im_zero i₂ z.property him
    apply (hf_ker _ _).mpr
    refine Relation.EqvGen.rel _ _ ((unorientedTriRel_iff opp sign _ _).mpr
      ⟨t₁, i₁, ⟨(1 + z.val.re) / 2, _⟩, rfl, h1.2.2, rfl, ?_⟩)
    dsimp only
    rw [hsign_true, orientParam_true, diamondNegHomeo_of_im_zero i₂ him]
    exact h2.2.2
  have hj_cont : Continuous j := by
    let A : Set openDiamond := {z | 0 ≤ z.val.im}
    let B : Set openDiamond := {z | z.val.im ≤ 0}
    have hcontA : ContinuousOn j A := by
      rw [continuousOn_iff_continuous_domRestrict]
      have hgA : Continuous (fun z : A ↦
          f (t₁, ⟨diamondPosHomeo i₁ z.val.val,
            diamondPosHomeo_mem_stdTriangle i₁ z.val.property z.property⟩)) :=
        (hf_cont t₁).comp (((diamondPosHomeo i₁).continuous.comp
          (continuous_subtypeVal.comp continuous_subtypeVal)).subtype_mk _)
      refine hgA.congr fun z ↦ by
        have hz2 : 0 ≤ z.val.val.im :=
            z.property; change _ = j z.val; dsimp only [j]; split_ifs; rfl
    have hcontB : ContinuousOn j B := by
      rw [continuousOn_iff_continuous_domRestrict]
      have hgB : Continuous (fun z : B ↦
          f (t₂, ⟨diamondNegHomeo i₂ z.val.val,
            diamondNegHomeo_mem_stdTriangle i₂ z.val.property z.property⟩)) :=
        (hf_cont t₂).comp (((diamondNegHomeo i₂).continuous.comp
          (continuous_subtypeVal.comp continuous_subtypeVal)).subtype_mk _)
      refine hgB.congr fun z ↦ by
        change _ = j z.val; dsimp only [j]
        split_ifs with h
        · exact (hj_zero z.val (le_antisymm z.property h)).symm
        · rfl
    rw [← continuousOn_univ, ← show A ∪ B = Set.univ from by
      ext z
      simp only [A, B, Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact le_total 0 z.val.im]
    exact hcontA.union_of_isClosed hcontB
      (isClosed_le continuous_const (Complex.continuous_im.comp continuous_subtypeVal))
      (isClosed_le (Complex.continuous_im.comp continuous_subtypeVal) continuous_const)
  have hj_inj : Function.Injective j := by
    intro z w heq; dsimp only [j] at heq
    by_cases hz : 0 < z.val.im
    · have hint := diamondPosHomeo_mem_interior i₁ ⟨z.property, hz⟩
      by_cases hw : 0 ≤ w.val.im
      · simp only [hz.le, hw, dite_true] at heq
        exact Subtype.ext ((diamondPosHomeo i₁).injective
          (congrArg (fun p : T × stdTriangle ↦ p.2.val)
            (eqvGen_unorientedTriRel_interior hopp hsign ((hf_ker _ _).mp heq) (Or.inl hint))))
      · simp only [hz.le, hw, dite_true, dite_false] at heq
        exact absurd (congrArg Prod.fst
          (eqvGen_unorientedTriRel_interior hopp hsign
            ((hf_ker _ _).mp heq) (Or.inl hint))).symm ht_ne
    · by_cases hz' : z.val.im < 0
      · have hint := diamondNegHomeo_mem_interior i₂ ⟨z.property, hz'⟩
        by_cases hw : 0 ≤ w.val.im
        · simp only [not_le.mpr hz', hw, dite_true, dite_false] at heq
          exact absurd (congrArg Prod.fst
            (eqvGen_unorientedTriRel_interior hopp hsign
              ((hf_ker _ _).mp heq) (Or.inl hint))) ht_ne
        · simp only [not_le.mpr hz', hw, dite_false] at heq
          exact Subtype.ext ((diamondNegHomeo i₂).injective
            (congrArg (fun p : T × stdTriangle ↦ p.2.val)
              (eqvGen_unorientedTriRel_interior hopp hsign
                ((hf_ker _ _).mp heq) (Or.inl hint))))
      · have hzim : z.val.im = 0 := le_antisymm (not_lt.mp hz) (not_lt.mp hz')
        have h1 := diamondPosHomeo_of_im_zero i₁ z.property hzim
        set s : I := ⟨(1 + z.val.re) / 2, _⟩; simp only [hzim.ge, dite_true] at heq
        have heq' :
            f (t₁, ⟨regularPolyParam 3 i₁ s,
              regularPolyParam_mem_regularPolygon 3 i₁ s⟩) =
            if h : 0 ≤ w.val.im then
              f (t₁, ⟨diamondPosHomeo i₁ w.val, diamondPosHomeo_mem_stdTriangle i₁ w.property h⟩)
            else f (t₂, ⟨diamondNegHomeo i₂ w.val,
              diamondNegHomeo_mem_stdTriangle i₂ w.property (le_of_not_ge h)⟩) := by
          rw [← heq]; congr 2; exact Subtype.ext h1.2.2.symm
        by_cases hw : 0 ≤ w.val.im
        · simp only [hw, dite_true] at heq'
          rcases eqvGen_unorientedTriRel_openEdge hopp hsign t₁ i₁ hsign_true h1.1 h1.2.1
              _ ((hf_ker _ _).mp heq') with hEq | hEq
          · exact Subtype.ext ((diamondPosHomeo i₁).injective
              ((congrArg (fun p : T × stdTriangle ↦ p.2.val) hEq).trans h1.2.2.symm)).symm
          · exact absurd (congrArg Prod.fst hEq).symm ht_ne
        · simp only [hw, dite_false] at heq'
          rcases eqvGen_unorientedTriRel_openEdge hopp hsign t₁ i₁ hsign_true h1.1 h1.2.1
              _ ((hf_ker _ _).mp heq') with hEq | hEq
          · exact absurd (congrArg Prod.fst hEq) ht_ne
          · have hval : diamondNegHomeo i₂ w.val = regularPolyParam 3 i₂ s :=
              congrArg (fun p : T × stdTriangle ↦ p.2.val) hEq
            have hb := (diamondPosMap_bary i₂ (starRingEnd ℂ w.val)).2.2
            change stdTriBary (i₂ + 2) (diamondNegHomeo i₂ w.val) = -w.val.im at hb
            rw [hval, (stdTriBary_regularPolyParam_three i₂ s).2.2] at hb
            exact absurd (show 0 ≤ w.val.im by linarith) hw
  have hj_open : IsOpenMap j := by
    intro V hV; rw [← hf_quot.isOpen_preimage]
    let VC : Set ℂ := (Subtype.val : openDiamond → ℂ) '' V
    have hVC : IsOpen VC := openDiamond.isOpen.isOpenEmbedding_subtypeVal.isOpenMap V hV
    let W (t : T) (i : Fin 3) (h : ℂ ≃ₜ ℂ) : Set (T × stdTriangle) :=
      (Prod.fst ⁻¹' {t}) ∩
        ((fun p : T × stdTriangle ↦ stdTriBary i p.2.val) ⁻¹' Set.Ioi 0) ∩
        ((fun p : T × stdTriangle ↦ stdTriBary (i + 1) p.2.val) ⁻¹' Set.Ioi 0) ∩
        ((fun p : T × stdTriangle ↦ h.symm p.2.val) ⁻¹' VC)
    have hW_open : ∀ t i h, IsOpen (W t i h) := fun t i h ↦
      ((((isOpen_discrete {t}).preimage continuous_fst).inter
        (isOpen_Ioi.preimage
          ((continuous_stdTriBary i).comp (continuous_subtypeVal.comp continuous_snd)))).inter
        (isOpen_Ioi.preimage
          ((continuous_stdTriBary (i + 1)).comp
            (continuous_subtypeVal.comp continuous_snd)))).inter
        (hVC.preimage (h.symm.continuous.comp (continuous_subtypeVal.comp continuous_snd)))
    have hpre : f ⁻¹' (j '' V) =
        W t₁ i₁ (diamondPosHomeo i₁) ∪ W t₂ i₂ (diamondNegHomeo i₂) := by
      ext ⟨t, w⟩; constructor
      · rintro ⟨z, hzV, hfz⟩
        by_cases hzp : 0 < z.val.im
        · have hint := diamondPosHomeo_mem_interior i₁ ⟨z.property, hzp⟩
          simp only [j, hzp.le, dite_true] at hfz
          have hpeq :=
            eqvGen_unorientedTriRel_interior hopp hsign ((hf_ker _ _).mp hfz) (Or.inl hint)
          have hw : w.val = diamondPosHomeo i₁ z.val :=
            (congrArg (fun p : T × stdTriangle ↦ p.2.val) hpeq).symm
          refine Or.inl ⟨⟨⟨(congrArg Prod.fst hpeq).symm, ?_⟩, ?_⟩, ?_⟩
          · change 0 < stdTriBary i₁ w.val
            rw [hw]; exact (mem_interior_stdTriangle_iff _).mp hint i₁
          · change 0 < stdTriBary (i₁ + 1) w.val
            rw [hw]; exact (mem_interior_stdTriangle_iff _).mp hint (i₁ + 1)
          · change (diamondPosHomeo i₁).symm w.val ∈ VC
            rw [hw, Homeomorph.symm_apply_apply]; exact ⟨z, hzV, rfl⟩
        · by_cases hzn : z.val.im < 0
          · have hint := diamondNegHomeo_mem_interior i₂ ⟨z.property, hzn⟩
            simp only [j, not_le.mpr hzn, dite_false] at hfz
            have hpeq :=
              eqvGen_unorientedTriRel_interior hopp hsign ((hf_ker _ _).mp hfz) (Or.inl hint)
            have hw : w.val = diamondNegHomeo i₂ z.val :=
              (congrArg (fun p : T × stdTriangle ↦ p.2.val) hpeq).symm
            refine Or.inr ⟨⟨⟨(congrArg Prod.fst hpeq).symm, ?_⟩, ?_⟩, ?_⟩
            · change 0 < stdTriBary i₂ w.val
              rw [hw]; exact (mem_interior_stdTriangle_iff _).mp hint i₂
            · change 0 < stdTriBary (i₂ + 1) w.val
              rw [hw]; exact (mem_interior_stdTriangle_iff _).mp hint (i₂ + 1)
            · change (diamondNegHomeo i₂).symm w.val ∈ VC
              rw [hw, Homeomorph.symm_apply_apply]; exact ⟨z, hzV, rfl⟩
          · have hzim : z.val.im = 0 := le_antisymm (not_lt.mp hzp) (not_lt.mp hzn)
            have h1 := diamondPosHomeo_of_im_zero i₁ z.property hzim
            have h2 := diamondPosHomeo_of_im_zero i₂ z.property hzim
            set s : I := ⟨(1 + z.val.re) / 2, _⟩
            have h1eq : diamondPosHomeo i₁ z.val = regularPolyParam 3 i₁ s := h1.2.2
            have hfz' :
                f (t₁, ⟨regularPolyParam 3 i₁ s,
                  regularPolyParam_mem_regularPolygon 3 i₁ s⟩) = f (t, w) := by
              rw [← hfz]; simp only [j, hzim.ge, dite_true]; congr 2; exact Subtype.ext h1eq.symm
            have hs0 : 0 < (s : ℝ) := h1.1; have hs1 : (s : ℝ) < 1 := h1.2.1
            rcases eqvGen_unorientedTriRel_openEdge hopp hsign t₁ i₁ hsign_true hs0 hs1
                (t, w) ((hf_ker _ _).mp hfz') with hEq | hEq
            · have hw : w.val = regularPolyParam 3 i₁ s :=
                congrArg (fun p : T × stdTriangle ↦ p.2.val) hEq
              have hb := stdTriBary_regularPolyParam_three i₁ s
              refine Or.inl ⟨⟨⟨congrArg Prod.fst hEq, ?_⟩, ?_⟩, ?_⟩
              · change 0 < stdTriBary i₁ w.val; rw [hw, hb.1]; linarith
              · change 0 < stdTriBary (i₁ + 1) w.val; rw [hw, hb.2.1]; exact hs0
              · change (diamondPosHomeo i₁).symm w.val ∈ VC
                rw [hw, ← h1eq, Homeomorph.symm_apply_apply]; exact ⟨z, hzV, rfl⟩
            · have hw : w.val = regularPolyParam 3 i₂ s :=
                congrArg (fun p : T × stdTriangle ↦ p.2.val) hEq
              have hb := stdTriBary_regularPolyParam_three i₂ s
              have hs2 : diamondNegHomeo i₂ z.val = regularPolyParam 3 i₂ s := by
                rw [diamondNegHomeo_of_im_zero i₂ hzim]; exact h2.2.2
              refine Or.inr ⟨⟨⟨congrArg Prod.fst hEq, ?_⟩, ?_⟩, ?_⟩
              · change 0 < stdTriBary i₂ w.val; rw [hw, hb.1]; linarith
              · change 0 < stdTriBary (i₂ + 1) w.val; rw [hw, hb.2.1]; exact hs0
              · change (diamondNegHomeo i₂).symm w.val ∈ VC
                rw [hw, ← hs2, Homeomorph.symm_apply_apply]; exact ⟨z, hzV, rfl⟩
      · rintro (⟨⟨⟨rfl, _⟩, _⟩, ⟨z, hzV, hz_eq⟩⟩ |
          ⟨⟨⟨rfl, _⟩, _⟩, ⟨z, hzV, hz_eq⟩⟩)
        · have hw_eq : diamondPosHomeo i₁ z.val = w.val := by
            rw [hz_eq, Homeomorph.apply_symm_apply]
          have hzim : 0 ≤ z.val.im := by
            have h2 := (diamondPosMap_bary i₁ z.val).2.2
            change stdTriBary (i₁ + 2) (diamondPosHomeo i₁ z.val) = z.val.im at h2
            rw [← h2, hw_eq]; exact (mem_stdTriangle_iff w.val).mp w.property (i₁ + 2)
          exact ⟨z, hzV, by simp only [j, hzim, dite_true]; congr 2; exact Subtype.ext hw_eq⟩
        · have hw_eq : diamondNegHomeo i₂ z.val = w.val := by
            rw [hz_eq, Homeomorph.apply_symm_apply]
          have hzim : z.val.im ≤ 0 := by
            have h2 := (diamondPosMap_bary i₂ (starRingEnd ℂ z.val)).2.2
            change stdTriBary (i₂ + 2) (diamondNegHomeo i₂ z.val) = -z.val.im at h2
            have hnn := (mem_stdTriangle_iff w.val).mp w.property (i₂ +
                2); rw [← hw_eq] at hnn; linarith
          refine ⟨z, hzV, ?_⟩; dsimp only [j]
          split_ifs with hge
          · rw [hj_zero z (le_antisymm hzim hge)]; congr 2; exact Subtype.ext hw_eq
          · congr 2; exact Subtype.ext hw_eq
    rw [hpre]; exact (hW_open t₁ i₁ _).union (hW_open t₂ i₂ _)
  have hj_emb := IsOpenEmbedding.of_continuous_injective_isOpenMap hj_cont hj_inj hj_open
  have _ : ConnectedSpace openDiamond := connectedSpace_openDiamond
  have _ : Nonempty openDiamondPos := nonempty_openDiamondPos
  have _ : Nonempty openDiamondNeg := nonempty_openDiamondNeg
  let oD : TauCeti.HomologicalOrientation openDiamond ℂ 2 := oℂ.comap hj_emb
  let inclPos : openDiamondPos → openDiamond := fun z ↦ ⟨z.val, z.property.1⟩
  have hinclPos : IsOpenEmbedding inclPos :=
    isOpenEmbedding_homeo_opens (Homeomorph.refl ℂ) (fun z : openDiamondPos ↦ z.property.1)
  let inclNeg : openDiamondNeg → openDiamond := fun z ↦ ⟨z.val, z.property.1⟩
  have hinclNeg : IsOpenEmbedding inclNeg :=
    isOpenEmbedding_homeo_opens (Homeomorph.refl ℂ) (fun z : openDiamondNeg ↦ z.property.1)
  let φPos : openDiamondPos → intStdTri :=
    fun z ↦ ⟨diamondPosHomeo i₁ z.val, diamondPosHomeo_mem_interior i₁ z.property⟩
  have hφPos : IsOpenEmbedding φPos :=
    isOpenEmbedding_homeo_opens (diamondPosHomeo i₁)
      (fun z ↦ diamondPosHomeo_mem_interior i₁ z.property)
  let φNeg : openDiamondNeg → intStdTri :=
    fun z ↦ ⟨diamondNegHomeo i₂ z.val, diamondNegHomeo_mem_interior i₂ z.property⟩
  have hφNeg : IsOpenEmbedding φNeg :=
    isOpenEmbedding_homeo_opens (diamondNegHomeo i₂)
      (fun z ↦ diamondNegHomeo_mem_interior i₂ z.property)
  have hpos_eq : oD.comap hinclPos = stdOpenOrient openDiamondPos := by
    dsimp only [oD]
    rw [TauCeti.HomologicalOrientation.comap_comap,
      oℂ.comap_congr (hj_emb.comp hinclPos)
        ((triInteriorMap_isOpenEmbedding hopp hsign f hf_cont hf_surj hf_ker t₁).comp hφPos)
        (funext fun z ↦ by
          have hz2 : 0 ≤ z.val.im := z.property.2.le
          simp only [Function.comp_apply, j, inclPos, triInteriorMap, φPos, hz2, dite_true]),
      ← TauCeti.HomologicalOrientation.comap_comap (hj := hφPos)
        (hj' := triInteriorMap_isOpenEmbedding hopp hsign f hf_cont hf_surj hf_ker t₁), hpos t₁]
    exact (stdOpenOrient_comap_of_homeomorph (diamondPosHomeo i₁)
      (hasFDerivAt_diamondPosHomeo i₁ 0) (det_diamondPosLinear_pos i₁).ne' hφPos
      (fun _ ↦ rfl)).1 (det_diamondPosLinear_pos i₁)
  have hneg_eq : oD.comap hinclNeg = -(stdOpenOrient openDiamondNeg) := by
    dsimp only [oD]
    rw [TauCeti.HomologicalOrientation.comap_comap,
      oℂ.comap_congr (hj_emb.comp hinclNeg)
        ((triInteriorMap_isOpenEmbedding hopp hsign f hf_cont hf_surj hf_ker t₂).comp hφNeg)
        (funext fun z ↦ by
          have hz2 : ¬ (0 ≤ z.val.im) := not_le.mpr z.property.2
          simp only [Function.comp_apply, j, inclNeg, triInteriorMap, φNeg, hz2, dite_false]),
      ← TauCeti.HomologicalOrientation.comap_comap (hj := hφNeg)
        (hj' := triInteriorMap_isOpenEmbedding hopp hsign f hf_cont hf_surj hf_ker t₂), hpos t₂]
    exact (stdOpenOrient_comap_of_homeomorph (diamondNegHomeo i₂)
      (hasFDerivAt_diamondNegHomeo i₂ 0) (det_diamondNegLinear_neg i₂).ne hφNeg
      (fun _ ↦ rfl)).2 (det_diamondNegLinear_neg i₂)
  rcases (stdOpenOrient openDiamond).eq_or_eq_neg Complex.finrank_real_complex oD with hD | hD
  · have hstd : (stdOpenOrient openDiamond).comap hinclNeg = stdOpenOrient openDiamondNeg := by
      dsimp only [stdOpenOrient]; rw [TauCeti.HomologicalOrientation.comap_comap]
    rw [hD, hstd] at hneg_eq
    exact (stdOpenOrient openDiamondNeg).neg_ne Complex.finrank_real_complex hneg_eq.symm
  · have hstd : (stdOpenOrient openDiamond).comap hinclPos = stdOpenOrient openDiamondPos := by
      dsimp only [stdOpenOrient]; rw [TauCeti.HomologicalOrientation.comap_comap]
    rw [hD, TauCeti.HomologicalOrientation.comap_neg, hstd] at hpos_eq
    exact (stdOpenOrient openDiamondPos).neg_ne Complex.finrank_real_complex hpos_eq

end DiamondAndFlip

/-! ### Section 3: Punctured 2-Manifold Connectedness and Dual Graph Connectivity -/

section DualConnectivity

private lemma isConnected_ball_diff_singleton (c : ℂ) {r : ℝ} (hr : 0 < r) :
    _root_.IsConnected (Metric.ball c r \ {c}) := by
  let g : ℂ × ℝ → ℂ := fun p ↦ c + p.2 • p.1
  have himg :
      g '' (Metric.sphere (0 : ℂ) 1 ×ˢ Set.Ioo (0 : ℝ) r) = Metric.ball c r \ {c} := by
    ext w; constructor
    · rintro ⟨⟨u, t⟩, ⟨hu, ht0, htr⟩, rfl⟩
      rw [Metric.mem_sphere, dist_zero_right] at hu
      refine ⟨by rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg ht0.le, hu, mul_one]; exact htr, fun h ↦ ?_⟩
      have hn := congrArg norm (show t • u = 0 by
        simpa only [g, add_sub_cancel_left, sub_self] using congrArg (· - c) h)
      simp only [norm_smul, Real.norm_of_nonneg ht0.le, hu, mul_one, norm_zero] at hn; linarith
    · rintro ⟨hball, hne⟩; rw [Metric.mem_ball, dist_eq_norm] at hball
      have hpos : 0 < ‖w - c‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
      refine ⟨(‖w - c‖⁻¹ • (w - c), ‖w - c‖), ⟨?_, hpos, hball⟩, ?_⟩
      · rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm,
          inv_mul_cancel₀ hpos.ne']
      · simp only [g, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul, add_sub_cancel]
  rw [← himg]
  exact ((isConnected_sphere (by rw [Complex.rank_real_complex]; norm_num) 0 zero_le_one).prod
    (isConnected_Ioo hr)).image g
    (continuous_const.add (continuous_snd.smul continuous_fst)).continuousOn

private lemma isPreconnected_compl_finite_of_chartedSpace_complex
    {S : Type} [TopologicalSpace S] [T2Space S] [ConnectedSpace S]
    (csℂ : ChartedSpace ℂ S) {F : Set S} (hF : F.Finite) : IsPreconnected (Fᶜ : Set S) := by
  let _ : ChartedSpace ℂ S := csℂ; intro U V hU hV hsub hneU hneV
  have hball : ∀ p ∈ F, ∃ B : Set S,
      IsOpen B ∧ p ∈ B ∧ B \ {p} ⊆ Fᶜ ∧ _root_.IsConnected (B \ {p}) := by
    intro p hp; let φ := chartAt ℂ p; have hp_src : p ∈ φ.source := mem_chart_source ℂ p
    have hopenImg := φ.isOpen_inter_preimage_symm
      (φ.open_source.inter (hF.subset (Set.sdiff_subset (t := {p}))).isClosed.isOpen_compl)
    obtain ⟨r, hr, hball_sub⟩ := Metric.isOpen_iff.mp hopenImg (φ p)
      ⟨φ.map_source hp_src, by
        rw [Set.mem_preimage, φ.left_inv hp_src]; exact ⟨hp_src, fun h ↦ h.2 rfl⟩⟩
    let B : Set S := φ.symm '' Metric.ball (φ p) r
    have hball_tgt : Metric.ball (φ p) r ⊆ φ.target := hball_sub.trans Set.inter_subset_left
    have hB_open : IsOpen B := by
      have hBeq : B = φ.source ∩ φ ⁻¹' Metric.ball (φ p) r := Set.ext fun x ↦
        ⟨fun ⟨y, hy, hyx⟩ ↦ by
          subst hyx
          exact ⟨φ.map_target (hball_tgt hy), by simpa [φ.right_inv (hball_tgt hy)] using hy⟩,
         fun ⟨hxsrc, hx⟩ ↦ ⟨φ x, hx, φ.left_inv hxsrc⟩⟩
      rw [hBeq]
      exact φ.continuousOn_toFun.isOpen_inter_preimage φ.open_source Metric.isOpen_ball
    have hdiff_eq : B \ {p} = φ.symm '' (Metric.ball (φ p) r \ {φ p}) := by
      ext x; constructor
      · rintro ⟨⟨y, hy, hyx⟩, hne⟩
        refine ⟨y, ⟨hy, fun h ↦ hne ?_⟩, hyx⟩
        subst hyx; rw [Set.mem_singleton_iff] at h ⊢; rw [h, φ.left_inv hp_src]
      · rintro ⟨y, ⟨hy, hne⟩, hyx⟩
        refine ⟨⟨y, hy, hyx⟩, fun h ↦ hne ?_⟩
        subst hyx; rw [Set.mem_singleton_iff] at h ⊢; rw [← φ.right_inv (hball_tgt hy), h]
    refine ⟨B, hB_open, ⟨φ p, Metric.mem_ball_self hr, φ.left_inv hp_src⟩, ?_, ?_⟩
    · rintro _ ⟨⟨y, hy, hyx⟩, hne⟩ hFm
      subst hyx; exact (hball_sub hy).2.2 ⟨hFm, hne⟩
    · rw [hdiff_eq]
      exact (isConnected_ball_diff_singleton (φ p) hr).image φ.symm
        (φ.continuousOn_symm.mono (Set.sdiff_subset.trans hball_tgt))
  by_contra hdisj
  have hUV_empty : Fᶜ ∩ (U ∩ V) = ∅ := Set.not_nonempty_iff_eq_empty.mp hdisj
  let FU : Set S := {p | ∃ hp : p ∈ F, (hball p hp).choose \ {p} ⊆ U}
  let FV : Set S := {p | ∃ hp : p ∈ F, (hball p hp).choose \ {p} ⊆ V}
  have hF_split : ∀ p (hp : p ∈ F), p ∈ FU ∨ p ∈ FV := fun p hp ↦ by
    have hspec := (hball p hp).choose_spec; let D := (hball p hp).choose \ {p}
    have hDsub : D ⊆ U ∪ V := hspec.2.2.1.trans hsub
    have hDdisj : ¬ (D ∩ (U ∩ V)).Nonempty := fun ⟨x, hxD, hxUV⟩ ↦
      Set.notMem_empty x (hUV_empty ▸ ⟨hspec.2.2.1 hxD, hxUV⟩)
    by_cases hDU : (D ∩ U).Nonempty
    · exact Or.inl ⟨hp, fun x hxD ↦ (hDsub hxD).resolve_right fun hxV ↦
        hDdisj (hspec.2.2.2.2 U V hU hV hDsub hDU ⟨x, hxD, hxV⟩)⟩
    · exact Or.inr ⟨hp, fun x hxD ↦
        (hDsub hxD).resolve_left fun hxU ↦ hDU ⟨x, hxD, hxU⟩⟩
  have hFU_FV_disj : FU ∩ FV = ∅ := by
    ext p; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
    rintro ⟨⟨hp, h1⟩, ⟨_, h2⟩⟩; obtain ⟨x, hx⟩ := (hball p hp).choose_spec.2.2.2.1
    exact Set.notMem_empty x (hUV_empty ▸ ⟨(hball p hp).choose_spec.2.2.1 hx, h1 hx, h2 hx⟩)
  let U' : Set S := (Fᶜ ∩ U) ∪ FU
  let V' : Set S := (Fᶜ ∩ V) ∪ FV
  have hOpen_aug : ∀ (W FW : Set S), IsOpen W →
      (∀ x ∈ FW, ∃ hp : x ∈ F, (hball x hp).choose \ {x} ⊆ W) →
      IsOpen ((Fᶜ ∩ W) ∪ FW) := by
    intro W FW hW hFW; rw [isOpen_iff_mem_nhds]; rintro x (hx | hxFW)
    · exact Filter.mem_of_superset ((hF.isClosed.isOpen_compl.inter hW).mem_nhds hx)
        Set.subset_union_left
    · obtain ⟨hp, hsubW⟩ := hFW x hxFW; have hspec := (hball x hp).choose_spec
      refine Filter.mem_of_superset (hspec.1.mem_nhds hspec.2.1) fun y hy ↦ ?_
      by_cases hyx : y = x
      · exact Or.inr (hyx ▸ hxFW)
      · exact Or.inl ⟨hspec.2.2.1 ⟨hy, hyx⟩, hsubW ⟨hy, hyx⟩⟩
  have hcov : (Set.univ : Set S) ⊆ U' ∪ V' := fun x _ ↦ by
    by_cases hx : x ∈ F
    · rcases hF_split x hx with h1 | h2; exacts [Or.inl (Or.inr h1), Or.inr (Or.inr h2)]
    · rcases hsub hx with hxU | hxV
      exacts [Or.inl (Or.inl ⟨hx, hxU⟩), Or.inr (Or.inl ⟨hx, hxV⟩)]
  obtain ⟨x, _, hxU', hxV'⟩ := isPreconnected_univ U' V' (hOpen_aug U FU hU fun _ h ↦ h)
    (hOpen_aug V FV hV fun _ h ↦ h) hcov
    (let ⟨x, hxF, hxU⟩ := hneU; ⟨x, trivial, Or.inl ⟨hxF, hxU⟩⟩)
    (let ⟨x, hxF, hxV⟩ := hneV; ⟨x, trivial, Or.inl ⟨hxF, hxV⟩⟩)
  rcases hxU' with ⟨hxF, hxU⟩ | hxFU
  · rcases hxV' with ⟨_, hxV⟩ | ⟨hp, _⟩
    · exact Set.notMem_empty x (hUV_empty ▸ ⟨hxF, hxU, hxV⟩)
    · exact hxF hp
  · rcases hxV' with ⟨hxF, _⟩ | hxFV
    · exact hxF hxFU.1
    · exact Set.notMem_empty x (hFU_FV_disj ▸ ⟨hxFU, hxFV⟩)

private lemma dual_adj_connected {S T : Type} [TopologicalSpace S] [T2Space S] [ConnectedSpace S]
    [Finite T] [Nonempty T] (csℂ : ChartedSpace ℂ S) {opp : Equiv.Perm (T × Fin 3)}
    (hopp : Function.Involutive opp) (f : T × stdTriangle → S)
    (hf_cont : ∀ t, Continuous (fun z : stdTriangle ↦ f (t, z)))
    (hf_surj : Function.Surjective f)
    (hf_ker : ∀ p q, f p = f q ↔ Relation.EqvGen (unorientedTriRel opp (fun _ ↦ false)) p q) :
    ∀ t₁ t₂ : T,
      Relation.ReflTransGen (fun a b ↦ ∃ i : Fin 3, (opp (a, i)).1 = b) t₁ t₂ := by
  let _ : TopologicalSpace T := ⊥; have _ : DiscreteTopology T := ⟨rfl⟩
  have hf_quot := (isQuotientMap_of_triMap f hf_cont hf_surj).2
  let adj : T → T → Prop := fun a b ↦ ∃ i : Fin 3, (opp (a, i)).1 = b
  have hadj_symm : ∀ a b, adj a b → adj b a := by
    rintro a b ⟨i, rfl⟩
    exact ⟨(opp (a, i)).2, by simpa only [Prod.mk.eta] using congrArg Prod.fst (hopp (a, i))⟩
  obtain ⟨t₀⟩ := ‹Nonempty T›
  suffices h0 : ∀ t : T, Relation.ReflTransGen adj t₀ t by
    intro t₁ t₂
    have hrev : Relation.ReflTransGen adj t₁ t₀ := by
      have h := h0 t₁
      induction h with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hstep ih => exact (Relation.ReflTransGen.single (hadj_symm _ _ hstep)).trans ih
    exact hrev.trans (h0 t₂)
  let comp : Set T := {t | Relation.ReflTransGen adj t₀ t}
  let vertsℂ : Set ℂ := Set.range (regularPolyVertex 3)
  let vertsS : Set S := Set.range (fun p : T × Fin 3 ↦
    f (p.1, ⟨regularPolyVertex 3 p.2, regularPolyVertex_mem_regularPolygon 3 p.2⟩))
  have hpre_comp : ∀ C : Set T, (∀ a ∈ C, ∀ i : Fin 3, (opp (a, i)).1 ∈ C) →
      ∀ (p q : T × stdTriangle), Relation.EqvGen (unorientedTriRel opp (fun _ ↦ false)) p q →
        ((p.1 ∈ C ∧ p.2.val ∉ vertsℂ) ↔ (q.1 ∈ C ∧ q.2.val ∉ vertsℂ)) := by
    intro C hC p q hrel
    have hstep : ∀ a b, unorientedTriRel opp (fun _ ↦ false) a b →
        (a.1 ∈ C ∧ a.2.val ∉ vertsℂ) → (b.1 ∈ C ∧ b.2.val ∉ vertsℂ) := by
      rintro ⟨ta, za⟩ b hab ⟨haC, hanv⟩
      rcases (unorientedTriRel_iff opp (fun _ ↦ false) _ _).mp hab with
        ⟨t, i, s, ha1, ha2, hb1, hb2⟩
      dsimp only at ha1 ha2 haC hanv; subst ha1
      refine ⟨hb1 ▸ hC ta haC i, ?_⟩; rw [hb2, orientParam_false]; rintro ⟨k, hk⟩
      have hs0 : (s : ℝ) ≠ 0 := fun h0 ↦
        hanv ⟨i, by rw [ha2, show s = 0 from Subtype.ext h0, regularPolyParam_zero]⟩
      have hs1 : (s : ℝ) ≠ 1 := fun h1 ↦
        hanv ⟨i + 1, by rw [ha2, show s = 1 from Subtype.ext h1, regularPolyParam_one]⟩
      have hsym0 : 0 < (unitInterval.symm s : ℝ) := by
        rw [unitInterval.coe_symm_eq]; exact sub_pos.mpr (lt_of_le_of_ne s.property.2 hs1)
      have hsym1 : (unitInterval.symm s : ℝ) < 1 := by
        rw [unitInterval.coe_symm_eq]; linarith [lt_of_le_of_ne s.property.1 hs0.symm]
      have hbk := stdTriBary_comb k (a := 1) (b := 0) (c := 0) (by ring)
      simp only [one_smul, zero_smul, add_zero] at hbk
      have hbp := stdTriBary_regularPolyParam_three (opp (ta, i)).2 (unitInterval.symm s)
      rw [← hk] at hbp
      have hcases :
          (opp (ta, i)).2 = k ∨ (opp (ta, i)).2 + 1 = k ∨ (opp (ta, i)).2 + 2 = k := by
        generalize (opp (ta, i)).2 = j; fin_cases j <;> fin_cases k <;> decide
      rcases hcases with h1 | h1 | h1 <;>
        rw [h1] at hbp <;> linarith [hbp.1, hbp.2.1, hbp.2.2, hbk.1]
    induction hrel with
    | refl _ => exact Iff.rfl
    | rel a b hab =>
      exact ⟨hstep a b hab, hstep b a (unorientedTriRel_symm hopp (fun _ ↦ rfl) hab)⟩
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  have hcomp_cl : ∀ a ∈ comp, ∀ i : Fin 3, (opp (a, i)).1 ∈ comp :=
    fun _ ha i ↦ ha.tail ⟨i, rfl⟩
  have hcomp_c_cl : ∀ a ∈ compᶜ, ∀ i : Fin 3, (opp (a, i)).1 ∈ compᶜ :=
    fun a ha i hm ↦ ha (hm.tail (hadj_symm a (opp (a, i)).1 ⟨i, rfl⟩))
  let U : Set S := f '' {p | p.1 ∈ comp ∧ p.2.val ∉ vertsℂ}
  let V : Set S := f '' {p | p.1 ∈ compᶜ ∧ p.2.val ∉ vertsℂ}
  have hImg_open : ∀ C : Set T, (∀ a ∈ C, ∀ i : Fin 3, (opp (a, i)).1 ∈ C) →
      IsOpen (f '' {p : T × stdTriangle | p.1 ∈ C ∧ p.2.val ∉ vertsℂ}) := fun C hC ↦ by
    have hpreEq : f ⁻¹' (f '' {p : T × stdTriangle | p.1 ∈ C ∧ p.2.val ∉ vertsℂ}) =
        {p | p.1 ∈ C ∧ p.2.val ∉ vertsℂ} := Set.ext fun p ↦
      ⟨fun ⟨q, hq, hfq⟩ ↦ (hpre_comp C hC q p ((hf_ker _ _).mp hfq)).mp hq,
        fun hp ↦ ⟨p, hp, rfl⟩⟩
    rw [← hf_quot.isOpen_preimage, hpreEq]
    exact ((isOpen_discrete C).preimage continuous_fst).inter
      ((Set.finite_range _).isClosed.isOpen_compl.preimage
        (continuous_subtypeVal.comp continuous_snd))
  have hcov : vertsSᶜ ⊆ U ∪ V := fun x hx ↦ by
    obtain ⟨⟨t, z⟩, rfl⟩ := hf_surj x
    have hznv : z.val ∉ vertsℂ := fun ⟨k, hk⟩ ↦
      hx ⟨(t, k), congrArg f (Prod.ext rfl (Subtype.ext hk))⟩
    by_cases ht : t ∈ comp
    · exact Or.inl ⟨(t, z), ⟨ht, hznv⟩, rfl⟩
    · exact Or.inr ⟨(t, z), ⟨ht, hznv⟩, rfl⟩
  have hUV_disj : ¬ (vertsSᶜ ∩ (U ∩ V)).Nonempty := by
    rintro ⟨_, _, ⟨p, hpA, rfl⟩, ⟨q, hqB, hfq⟩⟩
    exact ((hpre_comp compᶜ hcomp_c_cl q p ((hf_ker _ _).mp hfq)).mp hqB).1 hpA.1
  have hzero_nv : (0 : ℂ) ∉ vertsℂ := fun ⟨k, hk⟩ ↦ by
    have hn := congrArg norm hk; rw [norm_regularPolyVertex, norm_zero] at hn; exact one_ne_zero hn
  let z0 : stdTriangle := ⟨0, interior_subset zero_mem_interior_stdTriangle⟩
  have hzero_not_vertsS : ∀ t : T, f (t, z0) ∉ vertsS :=
    fun t ⟨⟨t', k⟩, hfk⟩ ↦ hzero_nv ⟨k, congrArg (fun p : T × stdTriangle ↦ p.2.val)
      (eqvGen_unorientedTriRel_interior hopp (fun _ ↦ rfl) ((hf_ker _ _).mp hfk)
        (Or.inr zero_mem_interior_stdTriangle))⟩
  intro t; by_contra ht
  exact hUV_disj (isPreconnected_compl_finite_of_chartedSpace_complex csℂ (Set.finite_range _) U V
    (hImg_open comp hcomp_cl) (hImg_open compᶜ hcomp_c_cl) hcov
    ⟨_, hzero_not_vertsS t₀,
      ⟨(t₀, z0), ⟨Relation.ReflTransGen.refl, hzero_nv⟩, rfl⟩⟩
    ⟨_, hzero_not_vertsS t, ⟨(t, z0), ⟨ht, hzero_nv⟩, rfl⟩⟩)

end DualConnectivity

/-! ### Section 4: Main Orientation & Triangulation Assembly Theorem -/

private lemma orientParam_comp_bool (b₁ b₂ : Bool) (s : I) :
    orientParam b₁ (orientParam b₂ s) = orientParam (b₁ == b₂) s := by
  cases b₁ <;> cases b₂ <;> simp [orientParam_true, orientParam_false]

/-- Given a connected Hausdorff 2-manifold `S` with a homological orientation and a finite
unoriented triangulation whose opposite darts lie in distinct triangles, produces an
`OrientedTriangulation T` whose quotient is homeomorphic to `S`. -/
theorem exists_orientedTriangulation_of_unoriented
    {S E T : Type} [TopologicalSpace S] [T2Space S] [ConnectedSpace S]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E S]
    [Finite T] [Nonempty T]
    (hE : Module.finrank ℝ E = 2)
    (hO : Nonempty (TauCeti.HomologicalOrientation S E 2))
    (opp : Equiv.Perm (T × Fin 3))
    (hopp : Function.Involutive opp)
    (hopp_fst : ∀ e, (opp e).1 ≠ e.1)
    (sign : (T × Fin 3) → Bool)
    (hsign : ∀ e, sign (opp e) = sign e)
    (f : T × stdTriangle → S)
    (hf_cont : ∀ t, Continuous (fun z : stdTriangle ↦ f (t, z)))
    (hf_surj : Function.Surjective f)
    (hf_ker : ∀ p q, f p = f q ↔ Relation.EqvGen (unorientedTriRel opp sign) p q) :
    ∃ K : OrientedTriangulation T, Nonempty (TriangulationQuotient K ≃ₜ S) := by
  classical
  obtain ⟨o⟩ := hO
  let L : E ≃L[ℝ] ℂ :=
    ContinuousLinearEquiv.ofFinrankEq (hE.trans Complex.finrank_real_complex.symm)
  let csℂ : ChartedSpace ℂ S := chartedSpaceOfCLE L
  let oℂ : @TauCeti.HomologicalOrientation S ℂ _ _ _ _ _ csℂ 2 :=
    homologicalOrientationToComplex L o
  have _ : ConnectedSpace intStdTri := connectedSpace_intStdTri
  let flip : T → Bool := fun t ↦
    decide (@TauCeti.HomologicalOrientation.comap intStdTri S ℂ _ _ _ _ _ _ _ _ csℂ 2
      (triInteriorMap f t) oℂ
      (triInteriorMap_isOpenEmbedding hopp hsign f hf_cont hf_surj hf_ker t) ≠
      stdOpenOrient intStdTri)
  let flipPt : Bool → stdTriangle → stdTriangle := fun b z ↦
    if b then ⟨starRingEnd ℂ z.val, conj_mem_stdTriangle z.property⟩ else z
  have hflipPt_invol : ∀ b z, flipPt b (flipPt b z) = z := fun b z ↦ by
    cases b
    · rfl
    · exact Subtype.ext (starRingEnd_self_apply z.val)
  have hflipPt_cont : ∀ b, Continuous (flipPt b) := fun b ↦ by
    cases b
    · exact continuous_id
    · exact (Complex.conjCLE.continuous.comp continuous_subtypeVal).subtype_mk _
  let eDart : Equiv.Perm (T × Fin 3) :=
    { toFun e := (e.1, if flip e.1 then stdTriFlipSide e.2 else e.2)
      invFun e := (e.1, if flip e.1 then stdTriFlipSide e.2 else e.2)
      left_inv := fun ⟨t, j⟩ ↦ by
        dsimp only; cases h : flip t
        · simp only [Bool.false_eq_true, ↓reduceIte]
        · simp only [↓reduceIte, stdTriFlipSide_invol j]
      right_inv := fun ⟨t, j⟩ ↦ by
        dsimp only; cases h : flip t
        · simp only [Bool.false_eq_true, ↓reduceIte]
        · simp only [↓reduceIte, stdTriFlipSide_invol j] }
  have heDart_invol : Function.Involutive eDart := fun e ↦ eDart.left_inv e
  let opp' : Equiv.Perm (T × Fin 3) := eDart.trans (opp.trans eDart)
  have hopp' : Function.Involutive opp' := fun e ↦ by
    change eDart (opp (eDart (eDart (opp (eDart e))))) = e; rw [heDart_invol, hopp, heDart_invol]
  have hopp'_fst : ∀ e, (opp' e).1 ≠ e.1 := fun e ↦ by
    simpa only [opp', Equiv.trans_apply, eDart, Equiv.coe_fn_mk] using hopp_fst (eDart e)
  let sign' : (T × Fin 3) → Bool := fun e ↦ (flip e.1 == flip (opp' e).1) == sign (eDart e)
  have hsign' : ∀ e, sign' (opp' e) = sign' e := fun e ↦ by
    have h1 : eDart (opp' e) = opp (eDart e) := by
      change eDart (eDart (opp (eDart e))) = opp (eDart e); rw [heDart_invol]
    dsimp only [sign']; rw [h1, hopp' e, hsign (eDart e)]
    cases flip e.1 <;> cases flip (opp' e).1 <;> rfl
  let f' : T × stdTriangle → S := fun p ↦ f (p.1, flipPt (flip p.1) p.2)
  have hf'_cont : ∀ t, Continuous (fun z : stdTriangle ↦ f' (t, z)) :=
    fun t ↦ (hf_cont t).comp (hflipPt_cont (flip t))
  have hf'_surj : Function.Surjective f' := fun x ↦ by
    obtain ⟨⟨t, z⟩, rfl⟩ := hf_surj x
    exact ⟨(t, flipPt (flip t) z), by dsimp only [f']; rw [hflipPt_invol]⟩
  have hflip_param : ∀ (t : T) (j : Fin 3) (s : I),
      (flipPt (flip t) ⟨regularPolyParam 3 j s, regularPolyParam_mem_regularPolygon 3 j s⟩).val =
      regularPolyParam 3 (eDart (t, j)).2 (orientParam (!flip t) s) := fun t j s ↦ by
    cases h : flip t
    · dsimp only [flipPt, eDart, Equiv.coe_fn_mk]
      rw [h]; simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, orientParam_true]
    · simp only [flipPt, eDart, Equiv.coe_fn_mk, h, ite_true, Bool.not_true, orientParam_false]
      exact conj_regularPolyParam_three j s
  have hrel_iff : ∀ p q : T × stdTriangle, unorientedTriRel opp' sign' p q ↔
      unorientedTriRel opp sign (p.1, flipPt (flip p.1) p.2) (q.1, flipPt (flip q.1) q.2) := by
    intro ⟨tp, zp⟩ ⟨tq, zq⟩; constructor
    · intro hrel
      rcases (unorientedTriRel_iff opp' sign' _ _).mp hrel with ⟨t, i, s, hp1, hp2, hq1, hq2⟩
      dsimp only at hp1 hp2 hq1 hq2; subst hp1; subst hq1
      let d := eDart (tp, i)
      refine (unorientedTriRel_iff opp sign _ _).mpr
        ⟨d.1, d.2, orientParam (!flip tp) s, rfl, ?_, rfl, ?_⟩
      · have hzp : zp = ⟨regularPolyParam 3 i s, regularPolyParam_mem_regularPolygon 3 i s⟩ :=
          Subtype.ext hp2
        rw [hzp]; exact hflip_param tp i s
      · have hzq : zq = ⟨regularPolyParam 3 (opp' (tp, i)).2 (orientParam (sign' (tp, i)) s),
            regularPolyParam_mem_regularPolygon 3 _ _⟩ := Subtype.ext hq2
        rw [hzq, hflip_param _ _ _]
        have hd : eDart (opp' (tp, i)) = opp d := by
          change eDart (eDart (opp d)) = opp d; rw [heDart_invol]
        rw [show (eDart ((opp' (tp, i)).1, (opp' (tp, i)).2)).2 = (opp d).2 from by
          simpa only [Prod.mk.eta] using congrArg Prod.snd hd,
          orientParam_comp_bool, orientParam_comp_bool]
        congr 2; dsimp only [sign', d]
        cases flip tp <;> cases flip (opp' (tp, i)).1 <;> cases sign (eDart (tp, i)) <;> rfl
    · intro hrel
      rcases (unorientedTriRel_iff opp sign _ _).mp hrel with ⟨t, i, s, hp1, hp2, hq1, hq2⟩
      dsimp only at hp1 hp2 hq1 hq2; subst hp1
      let d := eDart (tp, i)
      have hqt : tq = (opp' d).1 := by
        change tq = (eDart (opp (eDart d))).1
        rw [show eDart d = (tp, i) from heDart_invol (tp, i)]; exact hq1
      subst hqt
      refine (unorientedTriRel_iff opp' sign' _ _).mpr
        ⟨tp, d.2, orientParam (!flip tp) s, rfl, ?_, rfl, ?_⟩
      · have hzp : zp = flipPt (flip tp)
            ⟨regularPolyParam 3 i s, regularPolyParam_mem_regularPolygon 3 i s⟩ := by
          simpa only [hflipPt_invol] using congrArg (flipPt (flip tp))
            (Subtype.ext hp2 : flipPt (flip tp) zp =
              ⟨regularPolyParam 3 i s, regularPolyParam_mem_regularPolygon 3 i s⟩)
        rw [hzp]; exact hflip_param tp i s
      · have hzq : zq = flipPt (flip (opp' d).1)
            ⟨regularPolyParam 3 (opp (tp, i)).2 (orientParam (sign (tp, i)) s),
              regularPolyParam_mem_regularPolygon 3 _ _⟩ := by
          simpa only [hflipPt_invol] using congrArg (flipPt (flip (opp' d).1))
            (Subtype.ext hq2 : flipPt (flip (opp' d).1) zq =
              ⟨regularPolyParam 3 (opp (tp, i)).2 (orientParam (sign (tp, i)) s),
                regularPolyParam_mem_regularPolygon 3 _ _⟩)
        rw [hzq, hflip_param _ _ _]
        have hside : (eDart ((opp' d).1, (opp (tp, i)).2)).2 = (opp' (tp, d.2)).2 := by
          change (eDart ((opp' d).1, (opp (tp, i)).2)).2 = (eDart (opp (eDart (tp, d.2)))).2
          rw [show eDart (tp, d.2) = (tp, i) from heDart_invol (tp, i), hq1, Prod.mk.eta]
        rw [hside, orientParam_comp_bool, orientParam_comp_bool]
        congr 2; dsimp only [sign']
        rw [show eDart (tp, d.2) = (tp, i) from heDart_invol (tp, i),
          show (opp' (tp, d.2)).1 = (opp' d).1 from rfl]
        cases flip tp <;> cases flip (opp' d).1 <;> cases sign (tp, i) <;> rfl
  have hf'_ker :
      ∀ p q, f' p = f' q ↔ Relation.EqvGen (unorientedTriRel opp' sign') p q := fun p q ↦ by
    rw [show (f' p = f' q) ↔ Relation.EqvGen (unorientedTriRel opp sign)
        (p.1, flipPt (flip p.1) p.2) (q.1, flipPt (flip q.1) q.2) from hf_ker _ _]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have hgen : ∀ a b, Relation.EqvGen (unorientedTriRel opp sign) a b →
          Relation.EqvGen (unorientedTriRel opp' sign')
            (a.1, flipPt (flip a.1) a.2) (b.1, flipPt (flip b.1) b.2) := fun a b hab ↦ by
        induction hab with
        | refl _ => exact Relation.EqvGen.refl _
        | symm _ _ _ ih => exact ih.symm
        | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans _ _ _ ih2
        | rel u v huv =>
          exact Relation.EqvGen.rel _ _
            ((hrel_iff _ _).mpr (by simpa only [hflipPt_invol] using huv))
      simpa only [hflipPt_invol] using hgen _ _ h
    · induction h with
      | refl _ => exact Relation.EqvGen.refl _
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans _ _ _ ih2
      | rel u v huv => exact Relation.EqvGen.rel _ _ ((hrel_iff u v).mp huv)
  have hf'_pos : ∀ t : T,
      @TauCeti.HomologicalOrientation.comap intStdTri S ℂ _ _ _ _ _ _ _ _ csℂ 2
        (triInteriorMap f' t) oℂ
        (triInteriorMap_isOpenEmbedding hopp' hsign' f' hf'_cont hf'_surj hf'_ker t) =
      stdOpenOrient intStdTri := by
    intro t; let _ : ChartedSpace ℂ S := csℂ
    let emb := triInteriorMap_isOpenEmbedding hopp hsign f hf_cont hf_surj hf_ker t
    let emb' := triInteriorMap_isOpenEmbedding hopp' hsign' f' hf'_cont hf'_surj hf'_ker t
    by_cases hfl : flip t = false
    · rw [oℂ.comap_congr emb' emb (funext fun z ↦ by simp [triInteriorMap, f', flipPt, hfl]),
        not_not.mp (of_decide_eq_false hfl)]
    · have hflt : flip t = true := Bool.eq_true_of_not_eq_false hfl
      let conjInt : intStdTri → intStdTri :=
        fun z ↦ ⟨starRingEnd ℂ z.val, conj_mem_interior_stdTriangle z.property⟩
      have hconjInt : IsOpenEmbedding conjInt :=
        isOpenEmbedding_homeo_opens Complex.conjCLE.toHomeomorph
          (fun z : intStdTri ↦ conj_mem_interior_stdTriangle z.property)
      rw [oℂ.comap_congr emb' (emb.comp hconjInt)
          (funext fun z ↦ by simp [triInteriorMap, f', flipPt, hflt, conjInt]),
        ← TauCeti.HomologicalOrientation.comap_comap (hj := hconjInt) (hj' := emb),
        ((stdOpenOrient intStdTri).eq_or_eq_neg Complex.finrank_real_complex
          (oℂ.comap emb)).resolve_left (of_decide_eq_true hflt),
        TauCeti.HomologicalOrientation.comap_neg,
        (stdOpenOrient_comap_of_homeomorph Complex.conjCLE.toHomeomorph (x := (0 : ℂ))
          Complex.conjCLE.hasFDerivAt det_conjCLE_neg.ne hconjInt
          (fun _ ↦ rfl)).2 det_conjCLE_neg,
        neg_neg]
  have hsign'_false :=
    sign_eq_false_of_all_pos csℂ oℂ hopp' hopp'_fst hsign' f' hf'_cont hf'_surj hf'_ker hf'_pos
  have hf'_ker_false : ∀ p q,
      f' p = f' q ↔ Relation.EqvGen (unorientedTriRel opp' (fun _ ↦ false)) p q := by
    intro p q
    have hreq : unorientedTriRel opp' sign' = unorientedTriRel opp' (fun _ ↦ false) := by
      funext a b; apply propext
      rw [unorientedTriRel_iff, unorientedTriRel_iff]
      simp only [hsign'_false]
    rw [hf'_ker, hreq]
  let K : OrientedTriangulation T :=
    { opp := opp', opp_invol := hopp', opp_ne := fun e h ↦ hopp'_fst e (congrArg Prod.fst h),
      connected := dual_adj_connected csℂ hopp' f' hf'_cont hf'_surj hf'_ker_false }
  let _ : Fintype T := Fintype.ofFinite T
  exact ⟨K, ⟨triangulationQuotientHomeomorph K f' hf'_cont hf'_surj fun p q ↦ by
    have hreq : unorientedTriRel opp' (fun _ ↦ false) = triangulationRel K := by
      funext a b; apply propext
      rw [unorientedTriRel_iff, triangulationRel_def']; simp only [orientParam_false, K]
    rw [triangulationSetoid_r, hf'_ker_false, hreq]⟩⟩

end TopologicalSpace
