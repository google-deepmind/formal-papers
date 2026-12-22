/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Matrix.PosDef
public import TauCeti.Analysis.InnerProductSpace.AlternatingForm
public import TauCeti.Analysis.InnerProductSpace.HodgeStar.AlternatingForm
public import TauCeti.Analysis.InnerProductSpace.HodgeStar.Contraction
public import TauCeti.Analysis.Normed.Module.Alternating.Wedge
public import TauCeti.Geometry.Manifold.DifferentialForm.Interior
public import TauCeti.Geometry.Manifold.DifferentialForm.Regularity
public import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Leibniz
public import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Smooth.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Codifferential.AlmostKahler
public import TauCeti.Geometry.Manifold.Riemannian.Codifferential.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Codifferential.Complex
public import TauCeti.Geometry.Manifold.Riemannian.Codifferential.Euclidean
public import TauCeti.Geometry.Manifold.Riemannian.Codifferential.Green
public import TauCeti.Geometry.Manifold.Riemannian.Codifferential.LeviCivita
public import TauCeti.Geometry.Manifold.Riemannian.Codifferential.Naturality
public import TauCeti.Geometry.Manifold.Riemannian.Codifferential.Symbol
public import TauCeti.Geometry.Manifold.Riemannian.Codifferential.Weitzenbock
public import TauCeti.Geometry.Manifold.Riemannian.FormMetric
public import TauCeti.Geometry.Manifold.Riemannian.Gradient.Basic
public import TauCeti.Geometry.Manifold.Riemannian.VolumeForm
public import PaperLib.Geometry.IndexTheory.ModelReduction

/-!
# Local Euclidean Calculus of the Hodge Laplacian

This module develops the coordinate calculus of the codifferential `d*` and the Hodge Laplacian
`Δ = d*d + dd*` for an arbitrary smooth Riemannian metric `g` on Euclidean space
`E = EuclideanSpace ℝ (Fin m)`:

* `TauCeti.HodgeLocal.formCoord_hodgeLaplacian_eq`: exact divergence-form coordinate expansion
  `(Δ_g α)_I = -∑_{p,q} ∂_p(g^{pq} ∂_q α_I) + ∑_{J,q} B_{IJq} ∂_q α_J`
  `+ ∑_J C_{IJ} α_J` with smooth coefficients `B` and `C`.
-/

public section

noncomputable section

open Bundle Filter MeasureTheory Metric Module Set
open scoped ContDiff Gradient InnerProductSpace Manifold Matrix RealInnerProductSpace Topology

namespace TauCeti

/-! ### Section 1: Degree Transport for Alternating Forms -/

section CastAltForm

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Transport the degree of a continuous alternating form along an equality of degrees. -/
def castAltForm {a b : ℕ} (h : a = b) (η : V [⋀^Fin a]→L[ℝ] ℝ) :
    V [⋀^Fin b]→L[ℝ] ℝ :=
  LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ V [⋀^Fin q]→L[ℝ] ℝ) h η

omit [FiniteDimensional ℝ V] in
theorem castAltForm_apply {a b : ℕ} (h : a = b) (η : V [⋀^Fin a]→L[ℝ] ℝ)
    (v : Fin b → V) :
    castAltForm h η v = η (v ∘ Fin.cast h) := by
  cases h
  rfl

end CastAltForm

/-! ### Section 2: Standard Coordinate Basis Forms on `EuclideanSpace ℝ (Fin m)` -/

namespace HodgeLocal

/-- Shorthand for `EuclideanSpace ℝ (Fin m)`. -/
abbrev Euc (m : ℕ) := EuclideanSpace ℝ (Fin m)

/-- Canonical identification `Euc m ≃L[ℝ] TangentSpace (𝓡 m) x`. -/
abbrev toTang {m : ℕ} (x : Euc m) : Euc m ≃L[ℝ] TangentSpace (𝓡 m) x :=
  (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm

/-- Shorthand for the standard orthonormal basis of `Euc m`. -/
def stdBasis (m : ℕ) : OrthonormalBasis (Fin m) ℝ (Euc m) :=
  EuclideanSpace.basisFun (Fin m) ℝ

/-- Index type for increasing `k`-tuples in `Fin m`. -/
abbrev MultiIdx (m k : ℕ) := Set.powersetCard (Fin m) k

/-- The standard basis `k`-form `dx^{i₁} ∧ ⋯ ∧ dx^{iₖ}` on `Euc m`. -/
def stdBasisForm (m k : ℕ) (I : MultiIdx m k) : Euc m [⋀^Fin k]→L[ℝ] ℝ :=
  alternatingFormEquiv (Euc m) k
    (exteriorPower.ιMulti ℝ k (stdBasis m ∘ Set.powersetCard.ofFinEmbEquiv.symm I))

/-- The standard coordinate `1`-form `dx^p = ⟪e_p, ·⟫` on `Euc m`. -/
def stdOneForm (m : ℕ) (p : Fin m) : Euc m [⋀^Fin 1]→L[ℝ] ℝ :=
  alternatingFormEquiv (Euc m) 1 (exteriorPower.ιMulti ℝ 1 ![stdBasis m p])

/-- The `I`-th coordinate of a `k`-form on `Euc m` evaluated on `(e_{i₁}, …, e_{iₖ})`. -/
def formCoord {m k : ℕ} (η : Euc m [⋀^Fin k]→L[ℝ] ℝ) (I : MultiIdx m k) : ℝ :=
  η (stdBasis m ∘ Set.powersetCard.ofFinEmbEquiv.symm I)

/-- The `I`-th coordinate of a `k`-form on `TangentSpace (𝓡 m) x`. -/
def tangentFormCoord {m k : ℕ} {x : Euc m}
    (η : TangentSpace (𝓡 m) x [⋀^Fin k]→L[ℝ] ℝ) (I : MultiIdx m k) : ℝ :=
  η (fun i ↦ toTang x (stdBasis m (Set.powersetCard.ofFinEmbEquiv.symm I i)))

/-- The constant smooth `k`-form `dx^I` on `Euc m`. -/
def stdBasisSmoothForm (m k : ℕ) (I : MultiIdx m k) : SmoothForm (𝓡 m) (Euc m) ℝ k :=
  SmoothForm.const (stdBasisForm m k I)

/-- The constant smooth `1`-form `dx^p` on `Euc m`. -/
def stdOneSmoothForm (m : ℕ) (p : Fin m) : SmoothForm (𝓡 m) (Euc m) ℝ 1 :=
  SmoothForm.const (stdOneForm m p)

theorem stdBasisForm_apply_stdBasis {m k : ℕ} (I J : MultiIdx m k) :
    formCoord (stdBasisForm m k I) J = if I = J then 1 else 0 := by
  have hI : (stdBasis m).exteriorPower k I =
      exteriorPower.ιMulti ℝ k (stdBasis m ∘ Set.powersetCard.ofFinEmbEquiv.symm I) := by
    rw [← OrthonormalBasis.coe_toBasis, OrthonormalBasis.toBasis_exteriorPower,
      exteriorPower.basis_apply, exteriorPower.ιMulti_family, OrthonormalBasis.coe_toBasis]
  have hJ : (stdBasis m).exteriorPower k J =
      exteriorPower.ιMulti ℝ k (stdBasis m ∘ Set.powersetCard.ofFinEmbEquiv.symm J) := by
    rw [← OrthonormalBasis.coe_toBasis, OrthonormalBasis.toBasis_exteriorPower,
      exteriorPower.basis_apply, exteriorPower.ιMulti_family, OrthonormalBasis.coe_toBasis]
  rw [formCoord, stdBasisForm, alternatingFormEquiv_apply, ← hI, ← hJ]
  exact orthonormal_iff_ite.mp ((stdBasis m).exteriorPower k).orthonormal I J

theorem eq_sum_formCoord_smul_stdBasisForm {m k : ℕ} (η : Euc m [⋀^Fin k]→L[ℝ] ℝ) :
    η = ∑ I : MultiIdx m k, formCoord η I • stdBasisForm m k I := by
  set b := (stdBasis m).exteriorPower k
  have hrepr : (alternatingFormEquiv (Euc m) k).symm η =
      ∑ I : MultiIdx m k, ⟪b I, (alternatingFormEquiv (Euc m) k).symm η⟫_ℝ • b I :=
    (b.sum_repr' ((alternatingFormEquiv (Euc m) k).symm η)).symm
  have hmap := congrArg (alternatingFormEquiv (Euc m) k) hrepr
  rw [LinearEquiv.apply_symm_apply, map_sum] at hmap
  conv_lhs => rw [hmap]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  rw [map_smul]
  have hbI : b I = exteriorPower.ιMulti ℝ k
      (stdBasis m ∘ Set.powersetCard.ofFinEmbEquiv.symm I) := by
    rw [← OrthonormalBasis.coe_toBasis, OrthonormalBasis.toBasis_exteriorPower,
      exteriorPower.basis_apply, exteriorPower.ιMulti_family, OrthonormalBasis.coe_toBasis]
  rw [hbI, real_inner_comm, inner_alternatingFormEquiv_symm_ιMulti]
  rfl

@[simp]
theorem tangentFormCoord_zero {m k : ℕ} {x : Euc m} (I : MultiIdx m k) :
    tangentFormCoord (0 : TangentSpace (𝓡 m) x [⋀^Fin k]→L[ℝ] ℝ) I = 0 := by
  rfl

@[simp]
theorem tangentFormCoord_add {m k : ℕ} {x : Euc m}
    (η₁ η₂ : TangentSpace (𝓡 m) x [⋀^Fin k]→L[ℝ] ℝ) (I : MultiIdx m k) :
    tangentFormCoord (η₁ + η₂) I = tangentFormCoord η₁ I + tangentFormCoord η₂ I := by
  rfl

@[simp]
theorem tangentFormCoord_smul {m k : ℕ} {x : Euc m} (c : ℝ)
    (η : TangentSpace (𝓡 m) x [⋀^Fin k]→L[ℝ] ℝ) (I : MultiIdx m k) :
    tangentFormCoord (c • η) I = c * tangentFormCoord η I := by
  rfl

@[simp]
theorem tangentFormCoord_sum {m k : ℕ} {ι : Type*} (s : Finset ι) {x : Euc m}
    (f : ι → TangentSpace (𝓡 m) x [⋀^Fin k]→L[ℝ] ℝ) (I : MultiIdx m k) :
    tangentFormCoord (∑ i ∈ s, f i) I = ∑ i ∈ s, tangentFormCoord (f i) I := by
  simp [tangentFormCoord]

@[simp]
theorem tangentFormCoord_const {m k : ℕ} (η : Euc m [⋀^Fin k]→L[ℝ] ℝ) (x : Euc m)
    (I : MultiIdx m k) :
    tangentFormCoord ((SmoothForm.const η).val x) I = formCoord η I := by
  simp [tangentFormCoord, formCoord, SmoothForm.const_apply]
  rfl

theorem tangentFormCoord_stdBasisSmoothForm {m k : ℕ} (I J : MultiIdx m k) (x : Euc m) :
    tangentFormCoord ((stdBasisSmoothForm m k I).val x) J = if I = J then 1 else 0 := by
  rw [stdBasisSmoothForm, tangentFormCoord_const, stdBasisForm_apply_stdBasis]

theorem tangentForm_eq_sum_stdBasisSmoothForm {m k : ℕ} {x : Euc m}
    (η : TangentSpace (𝓡 m) x [⋀^Fin k]→L[ℝ] ℝ) :
    η = ∑ I : MultiIdx m k, tangentFormCoord η I • (stdBasisSmoothForm m k I).val x := by
  let η₀ : Euc m [⋀^Fin k]→L[ℝ] ℝ :=
    η.compContinuousLinearMap (toTang x).toContinuousLinearMap
  have h0 := eq_sum_formCoord_smul_stdBasisForm η₀
  ext v
  have hv : η v = η₀ (fun i ↦ (toTang x).symm (v i)) := by
    change η v = η (fun i ↦ toTang x ((toTang x).symm (v i)))
    simp
  rw [hv, h0]
  simp only [sum_apply, smul_apply,
    smul_eq_mul, stdBasisSmoothForm, SmoothForm.const_apply]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  rfl

theorem contDiff_tangentFormCoord {m k : ℕ} (α : SmoothForm (𝓡 m) (Euc m) ℝ k)
    (I : MultiIdx m k) :
    ContDiff ℝ ∞ (fun x : Euc m ↦ tangentFormCoord (α.val x) I) := by
  have h1 : ContDiff ℝ ∞ (fun x : Euc m ↦ RoughForm.inChartAt (I := 𝓡 m) α.val 0 x) := by
    have hsmooth := α.isSmoothForm.contDiffOn_inChartAt_interior_target 0
    have htarget : interior ((extChartAt (𝓡 m) (0 : Euc m)).target) = univ := by
      simp
    rw [htarget, contDiffOn_univ] at hsmooth
    exact hsmooth
  have hev : (fun x : Euc m ↦ tangentFormCoord (α.val x) I) =
      fun x ↦ RoughForm.inChartAt (I := 𝓡 m) α.val 0 x
        (stdBasis m ∘ Set.powersetCard.ofFinEmbEquiv.symm I) := by
    funext x
    rw [RoughForm.inChartAt_modelSpace]
    rfl
  rw [hev]
  exact (ContinuousAlternatingMap.apply ℝ (Euc m) ℝ
    (stdBasis m ∘ Set.powersetCard.ofFinEmbEquiv.symm I)).contDiff.comp h1

private theorem coe_funSMulₗ_apply {m k : ℕ} (f : C^∞⟮𝓡 m, Euc m; ℝ⟯)
    (α : SmoothForm (𝓡 m) (Euc m) ℝ k) (x : Euc m) :
    (SmoothForm.funSMulₗ f α).val x = f x • α.val x :=
  congrFun (SmoothForm.coe_funSMulₗ f α) x

/-- Smooth coordinate function `x ↦ α_I(x)` bundled as a `ContMDiffMap`. -/
def smoothCoordFun {m k : ℕ} (α : SmoothForm (𝓡 m) (Euc m) ℝ k) (I : MultiIdx m k) :
    C^∞⟮𝓡 m, Euc m; ℝ⟯ :=
  ⟨fun x ↦ tangentFormCoord (α.val x) I, (contDiff_tangentFormCoord α I).contMDiff⟩

theorem smoothCoordFun_apply {m k : ℕ} (α : SmoothForm (𝓡 m) (Euc m) ℝ k)
    (I : MultiIdx m k) (x : Euc m) :
    smoothCoordFun α I x = tangentFormCoord (α.val x) I := by
  rfl

theorem smoothForm_eq_sum_funSMulₗ {m k : ℕ} (α : SmoothForm (𝓡 m) (Euc m) ℝ k) :
    α = ∑ I : MultiIdx m k,
      SmoothForm.funSMulₗ (smoothCoordFun α I) (stdBasisSmoothForm m k I) := by
  ext x v
  rw [tangentForm_eq_sum_stdBasisSmoothForm (α.val x)]
  simp only [Submodule.coe_sum, Finset.sum_apply, coe_funSMulₗ_apply, smoothCoordFun_apply,
    sum_apply, smul_apply, smul_eq_mul]

theorem stdOneForm_apply {m : ℕ} (p : Fin m) (v : Fin 1 → Euc m) :
    stdOneForm m p v = ⟪stdBasis m p, v 0⟫_ℝ := by
  rw [stdOneForm, alternatingFormEquiv_ιMulti_apply, Matrix.det_unique]
  simp

theorem stdOneForm_curryLeft {m : ℕ} (p : Fin m) (u : Euc m) :
    (stdOneForm m p).curryLeft u =
      ContinuousAlternatingMap.constOfIsEmpty ℝ (Euc m) (Fin 0) ⟪stdBasis m p, u⟫_ℝ := by
  ext v
  simp [ContinuousAlternatingMap.curryLeft_apply_apply, stdOneForm_apply]

/-- Standard orientation on `Euc m` determined by `stdBasis m`. -/
def stdOrientation (m : ℕ) : Manifold.Orientation (𝓡 m) (Euc m) (Fin m) :=
  Manifold.Orientation.model (stdBasis m).toBasis.orientation (by simp)

theorem stdOrientation_eq (m : ℕ) :
    stdOrientation m = Manifold.Orientation.model (stdBasis m).toBasis.orientation (by simp) := by
  rfl

/-! ### Section 3: Metric Matrices, Inverse Metric, and Form Gram Matrix on `Euc m` -/

section MetricMatrices

variable {m : ℕ} [RiemannianBundle (fun x : Euc m ↦ TangentSpace (𝓡 m) x)]

/-- The metric matrix `g_{pq}(x) = ⟪e_p, e_q⟫_{g(x)}` in standard coordinates. -/
def gMat (x : Euc m) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun p q ↦ ⟪toTang x (stdBasis m p), toTang x (stdBasis m q)⟫_ℝ

theorem gMat_apply (x : Euc m) (p q : Fin m) :
    gMat x p q = ⟪toTang x (stdBasis m p), toTang x (stdBasis m q)⟫_ℝ := by
  rfl

/-- The inverse metric matrix `g^{pq}(x) = (gMat x)⁻¹`. -/
def gInv (x : Euc m) : Matrix (Fin m) (Fin m) ℝ := (gMat x)⁻¹

/-- The Riemannian volume density `ρ(x) = √(det gMat x)` relative to Lebesgue measure. -/
def gVolDensity (x : Euc m) : ℝ := Real.sqrt (gMat x).det

/-- The Gram matrix of the standard basis `k`-forms in the metric `g(x)`. -/
def formGram (k : ℕ) (x : Euc m) : Matrix (MultiIdx m k) (MultiIdx m k) ℝ :=
  Matrix.of fun I J ↦
    alternatingFormInner (TangentSpace (𝓡 m) x) k
      ((stdBasisSmoothForm m k I).val x) ((stdBasisSmoothForm m k J).val x)

/-- The weighted Gram matrix `H_{IJ}(x) = ρ(x) · ⟨dx^I, dx^J⟩_{g(x)}`. -/
def formWeight (k : ℕ) (x : Euc m) : Matrix (MultiIdx m k) (MultiIdx m k) ℝ :=
  gVolDensity x • formGram k x

theorem formWeight_apply (k : ℕ) (x : Euc m) (I J : MultiIdx m k) :
    formWeight k x I J = gVolDensity x * formGram k x I J := by
  rfl

/-- The inverse weighted Gram matrix `H(x)⁻¹`. -/
def formWeightInv (k : ℕ) (x : Euc m) : Matrix (MultiIdx m k) (MultiIdx m k) ℝ :=
  (formWeight k x)⁻¹

theorem gMat_eq_gram (x : Euc m) :
    gMat x = Matrix.gram ℝ ((stdBasis m).toBasis.map (toTang x).toLinearEquiv) := by
  ext p q
  simp [gMat, Matrix.gram_apply]

theorem gMat_posDef (x : Euc m) : (gMat x).PosDef := by
  rw [gMat_eq_gram]
  exact Matrix.posDef_gram_of_linearIndependent
    (((stdBasis m).toBasis.map (toTang x).toLinearEquiv).linearIndependent)

theorem gMat_isSymm (x : Euc m) : (gMat x).IsSymm :=
  (gMat_posDef x).isHermitian

theorem gMat_det_pos (x : Euc m) : 0 < (gMat x).det :=
  (gMat_posDef x).det_pos

theorem gVolDensity_pos (x : Euc m) : 0 < gVolDensity x :=
  Real.sqrt_pos.mpr (gMat_det_pos x)

theorem gInv_posDef (x : Euc m) : (gInv x).PosDef :=
  (gMat_posDef x).inv

theorem gInv_isSymm (x : Euc m) : (gInv x).IsSymm :=
  (gInv_posDef x).isHermitian

theorem gMat_mul_gInv (x : Euc m) : gMat x * gInv x = 1 :=
  Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (gMat_det_pos x).ne')

theorem gInv_mul_gMat (x : Euc m) : gInv x * gMat x = 1 :=
  Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (gMat_det_pos x).ne')

theorem formGram_posDef (k : ℕ) (x : Euc m) : (formGram k x).PosDef := by
  let b : Module.Basis (MultiIdx m k) ℝ (⋀[ℝ]^k (TangentSpace (𝓡 m) x)) :=
    { repr :=
        { toFun a :=
            Finsupp.equivFunOnFinite.symm fun I ↦
              tangentFormCoord (alternatingFormEquiv (TangentSpace (𝓡 m) x) k a) I
          map_add' a c := by ext I; simp [tangentFormCoord]
          map_smul' r a := by ext I; simp [tangentFormCoord]
          invFun c := (alternatingFormEquiv (TangentSpace (𝓡 m) x) k).symm
            (∑ I, c I • (stdBasisSmoothForm m k I).val x)
          left_inv a := by
            apply (alternatingFormEquiv (TangentSpace (𝓡 m) x) k).injective
            rw [LinearEquiv.apply_symm_apply]
            exact (tangentForm_eq_sum_stdBasisSmoothForm _).symm
          right_inv c := by
            ext I
            simp [LinearEquiv.apply_symm_apply, tangentFormCoord_stdBasisSmoothForm] } }
  have hb (I : MultiIdx m k) :
      b I = (alternatingFormEquiv (TangentSpace (𝓡 m) x) k).symm
        ((stdBasisSmoothForm m k I).val x) := by
    simp only [b, Module.Basis.coe_ofRepr, LinearEquiv.coe_symm_mk]
    congr 1
    rw [Finset.sum_eq_single I]
    · simp
    · intro J _ hJI
      rw [Finsupp.single_eq_of_ne hJI, zero_smul]
    · intro h; exact absurd (Finset.mem_univ I) h
  have hgram : formGram k x = Matrix.gram ℝ b := by
    ext I J
    rw [formGram, Matrix.of_apply, Matrix.gram_apply, hb I, hb J, alternatingFormInner_apply]
  rw [hgram]
  exact Matrix.posDef_gram_of_linearIndependent b.linearIndependent

theorem formWeight_posDef (k : ℕ) (x : Euc m) : (formWeight k x).PosDef := by
  have hG := formGram_posDef k x
  have hρ := gVolDensity_pos x
  refine ⟨?_, fun v hv ↦ ?_⟩
  · ext I J
    simp only [formWeight, Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul,
      star_trivial]
    congr 1
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hG.1 I) J
  · have hsum :
        (v.sum fun i vi ↦ v.sum fun j vj ↦ star vi * (formWeight k x) i j * vj) =
          gVolDensity x *
            (v.sum fun i vi ↦ v.sum fun j vj ↦ star vi * (formGram k x) i j * vj) := by
      simp only [formWeight, Matrix.smul_apply, smul_eq_mul, Finsupp.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hsum]
    exact mul_pos hρ (hG.2 hv)

theorem formWeight_isSymm (k : ℕ) (x : Euc m) : (formWeight k x).IsSymm :=
  (formWeight_posDef k x).isHermitian

theorem formWeightInv_isSymm (k : ℕ) (x : Euc m) : (formWeightInv k x).IsSymm :=
  (formWeight_posDef k x).inv.isHermitian

theorem formWeight_mul_inv (k : ℕ) (x : Euc m) : formWeight k x * formWeightInv k x = 1 :=
  Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (formWeight_posDef k x).det_pos.ne')

theorem alternatingFormInner_eq_sum_formGram {k : ℕ} (x : Euc m)
    (α β : TangentSpace (𝓡 m) x [⋀^Fin k]→L[ℝ] ℝ) :
    alternatingFormInner (TangentSpace (𝓡 m) x) k α β =
      ∑ I : MultiIdx m k, ∑ J : MultiIdx m k,
        formGram k x I J * tangentFormCoord α I * tangentFormCoord β J := by
  conv_lhs =>
    rw [tangentForm_eq_sum_stdBasisSmoothForm α, tangentForm_eq_sum_stdBasisSmoothForm β]
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun I _ ↦ Finset.sum_congr rfl fun J _ ↦ ?_
  rw [formGram, Matrix.of_apply]
  ring

theorem riemannianVolumeForm_stdBasis (x : Euc m) :
    riemannianVolumeForm (stdOrientation m) x (fun i ↦ toTang x (stdBasis m i)) =
      gVolDensity x := by
  let _ : Fact (Module.finrank ℝ (TangentSpace (𝓡 m) x) = m) :=
    (stdOrientation m).fact_finrank_tangentSpace x
  let B : Module.Basis (Fin m) ℝ (TangentSpace (𝓡 m) x) :=
    (stdBasis m).toBasis.map (toTang x).toLinearEquiv
  have hB : ⇑B = fun i ↦ toTang x (stdBasis m i) := by
    funext i; rfl
  have hB_or : B.orientation = (stdOrientation m).orientationAt x := by
    rw [stdOrientation, Manifold.Orientation.orientationAt_model]
    rfl
  rw [← hB, riemannianVolumeForm_apply,
    ((stdOrientation m).orientationAt x).volumeForm_apply_eq_sqrt_det_gram B hB_or,
    gVolDensity, gMat_eq_gram]

omit [RiemannianBundle (fun x : Euc m ↦ TangentSpace (𝓡 m) x)] in
private lemma contDiff_matrix_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Euc m → Matrix ι ι ℝ} (hA : ∀ i j, ContDiff ℝ ∞ (fun x ↦ A x i j)) :
    ContDiff ℝ ∞ (fun x ↦ (A x).det) := by
  have hexp : (fun x ↦ (A x).det) =
      fun x ↦ ∑ σ : Equiv.Perm ι,
        ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, A x (σ i) i := by
    funext x
    rw [Matrix.det_apply]
    simp [Units.smul_def]
  rw [hexp]
  refine ContDiff.sum fun σ _ ↦ ContDiff.mul contDiff_const ?_
  exact contDiff_prod fun i _ ↦ hA (σ i) i

omit [RiemannianBundle (fun x : Euc m ↦ TangentSpace (𝓡 m) x)] in
private lemma contDiff_matrix_inv {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Euc m → Matrix ι ι ℝ} (hA : ∀ i j, ContDiff ℝ ∞ (fun x ↦ A x i j))
    (hdet : ∀ x, (A x).det ≠ 0) (i j : ι) :
    ContDiff ℝ ∞ (fun x ↦ (A x)⁻¹ i j) := by
  have hexp : (fun x ↦ (A x)⁻¹ i j) =
      fun x ↦ ((A x).det)⁻¹ * ((A x).updateRow j (Pi.single i (1 : ℝ))).det := by
    funext x
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv',
      Matrix.adjugate_apply]
  rw [hexp]
  refine (contDiff_matrix_det hA).inv hdet |>.mul (contDiff_matrix_det fun r s ↦ ?_)
  by_cases hr : r = j
  · subst hr
    simp only [Matrix.updateRow_self]
    exact contDiff_const
  · simp only [Matrix.updateRow_ne hr]
    exact hA r s

omit [RiemannianBundle (fun x : Euc m ↦ TangentSpace (𝓡 m) x)] in
private lemma contMDiff_constTangent (v : Euc m) :
    ContMDiff (𝓡 m) (𝓡 m).tangent ∞
      (fun x : Euc m ↦ (⟨x, toTang x v⟩ : TangentBundle (𝓡 m) (Euc m))) := by
  intro x
  rw [contMDiffAt_section_iff]
  convert contMDiffAt_const (c := v) using 1
  funext y
  change ((trivializationAt (Euc m) (TangentSpace (𝓡 m)) x) ⟨y, toTang y v⟩).2 = v
  rw [TangentBundle.trivializationAt_apply]
  simp
  rfl

section SmoothMetric

variable
  [IsContMDiffRiemannianBundle (𝓡 m) ∞ (Euc m) (fun x : Euc m ↦ TangentSpace (𝓡 m) x)]

theorem contDiff_gMat (p q : Fin m) : ContDiff ℝ ∞ (fun x : Euc m ↦ gMat x p q) := by
  have h : ContMDiff (𝓡 m) 𝓘(ℝ) ∞ (fun x : Euc m ↦ gMat x p q) := by
    simpa only [gMat, Matrix.of_apply] using
      ContMDiff.inner_bundle (IB := 𝓡 m) (n := ∞) (F := Euc m)
        (E := fun x : Euc m ↦ TangentSpace (𝓡 m) x)
        (contMDiff_constTangent (stdBasis m p)) (contMDiff_constTangent (stdBasis m q))
  exact contMDiff_iff_contDiff.mp h

theorem contDiff_gMat_det : ContDiff ℝ ∞ (fun x : Euc m ↦ (gMat x).det) :=
  contDiff_matrix_det contDiff_gMat

theorem contDiff_gVolDensity : ContDiff ℝ ∞ (fun x : Euc m ↦ gVolDensity x) :=
  contDiff_gMat_det.sqrt fun x ↦ (gMat_det_pos x).ne'

theorem contDiff_gInv (p q : Fin m) : ContDiff ℝ ∞ (fun x : Euc m ↦ gInv x p q) :=
  contDiff_matrix_inv contDiff_gMat (fun x ↦ (gMat_det_pos x).ne') p q

theorem contDiff_formGram (k : ℕ) (I J : MultiIdx m k) :
    ContDiff ℝ ∞ (fun x : Euc m ↦ formGram k x I J) := by
  have h : ContMDiff (𝓡 m) 𝓘(ℝ) ∞ (fun x : Euc m ↦ formGram k x I J) := by
    simpa only [formGram, Matrix.of_apply] using
      (stdBasisSmoothForm m k I).isSmoothForm.contMDiff_alternatingFormInner
        (stdBasisSmoothForm m k J).isSmoothForm
  exact contMDiff_iff_contDiff.mp h

theorem contDiff_formWeight (k : ℕ) (I J : MultiIdx m k) :
    ContDiff ℝ ∞ (fun x : Euc m ↦ formWeight k x I J) := by
  simpa only [formWeight, Matrix.smul_apply, smul_eq_mul] using
    contDiff_gVolDensity.mul (contDiff_formGram k I J)

theorem contDiff_formWeightInv (k : ℕ) (I J : MultiIdx m k) :
    ContDiff ℝ ∞ (fun x : Euc m ↦ formWeightInv k x I J) :=
  contDiff_matrix_inv (contDiff_formWeight k)
    (fun x ↦ (formWeight_posDef k x).det_pos.ne') I J

end SmoothMetric

theorem mgradient_eq_sum_gInv {f : Euc m → ℝ} {x : Euc m} (_hf : DifferentiableAt ℝ f x) :
    Manifold.mgradient (𝓡 m) f x =
      ∑ r : Fin m, (∑ p : Fin m, gInv x r p * fderiv ℝ f x (stdBasis m p)) •
        toTang x (stdBasis m r) := by
  let B : Module.Basis (Fin m) ℝ (TangentSpace (𝓡 m) x) :=
    (stdBasis m).toBasis.map (toTang x).toLinearEquiv
  symm
  rw [Manifold.eq_mgradient_iff]
  intro v
  have hv : v = ∑ q : Fin m, B.repr v q • B q := (B.sum_repr v).symm
  rw [hv, inner_sum, map_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [real_inner_smul_right, map_smul, smul_eq_mul]
  congr 1
  rw [sum_inner]
  have hB (r : Fin m) : B r = toTang x (stdBasis m r) := rfl
  simp_rw [real_inner_smul_left, hB]
  have hmul : ∑ r : Fin m, (∑ p : Fin m, gInv x r p * fderiv ℝ f x (stdBasis m p)) *
      ⟪toTang x (stdBasis m r), toTang x (stdBasis m q)⟫_ℝ =
      ∑ p : Fin m, (∑ r : Fin m, gMat x q r * gInv x r p) * fderiv ℝ f x (stdBasis m p) := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hsymm : ⟪toTang x (stdBasis m r), toTang x (stdBasis m q)⟫_ℝ = gMat x q r := by
      rw [gMat, Matrix.of_apply, real_inner_comm]
    rw [hsymm]
    ring
  rw [hmul]
  have hrow : ∀ p : Fin m, ∑ r : Fin m, gMat x q r * gInv x r p = if q = p then 1 else 0 := by
    intro p
    have h := congrFun (congrFun (gMat_mul_gInv x) q) p
    simpa [Matrix.mul_apply, Matrix.one_apply] using h
  simp only [hrow, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [mvfderiv_eq_fderiv_apply]
  rfl

end MetricMatrices

/-! ### Section 4: Divergence-Form Coordinate Formula for the Hodge Laplacian -/

section HodgeLaplacianCoords

variable {m : ℕ}

/-- Smooth partial derivative `∂_p f` of a smooth function on `Euc m`. -/
def partialFun (p : Fin m) (f : C^∞⟮𝓡 m, Euc m; ℝ⟯) : C^∞⟮𝓡 m, Euc m; ℝ⟯ :=
  ⟨fun x ↦ fderiv ℝ f x (stdBasis m p),
    ((((contMDiff_iff_contDiff.mp f.contMDiff).fderiv_right (m := ∞) (by simp)).clm_apply
      contDiff_const).contMDiff)⟩

@[simp]
theorem partialFun_apply (p : Fin m) (f : C^∞⟮𝓡 m, Euc m; ℝ⟯) (x : Euc m) :
    partialFun p f x = fderiv ℝ f x (stdBasis m p) := by
  rfl

theorem partialFun_comm (p q : Fin m) (f : C^∞⟮𝓡 m, Euc m; ℝ⟯) (x : Euc m) :
    partialFun p (partialFun q f) x = partialFun q (partialFun p f) x := by
  have hf2 : ContDiffAt ℝ 2 (fun y : Euc m ↦ f y) x :=
    ((contMDiff_iff_contDiff.mp f.contMDiff).of_le (by simp : (2 : ℕ∞ω) ≤ ∞)).contDiffAt
  have hfd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (((contMDiff_iff_contDiff.mp f.contMDiff).fderiv_right (m := 1)
      (by simp)).differentiable one_ne_zero) x
  have heq (a b : Fin m) :
      partialFun a (partialFun b f) x =
        fderiv ℝ (fderiv ℝ f) x (stdBasis m a) (stdBasis m b) := by
    change fderiv ℝ (fun y ↦ fderiv ℝ f y (stdBasis m b)) x (stdBasis m a) = _
    rw [fderiv_clm_apply hfd (differentiableAt_const _)]
    simp
  rw [heq p q, heq q p]
  exact hf2.isSymmSndFDerivAt (by norm_num) (stdBasis m p) (stdBasis m q)

/-- Wedge product `dx^p ∧ η` on `Euc m`, cast from degree `1 + k` to `k + 1`. -/
def wedgeOne {k : ℕ} (p : Fin m) (η : Euc m [⋀^Fin k]→L[ℝ] ℝ) :
    Euc m [⋀^Fin (k + 1)]→L[ℝ] ℝ :=
  castAltForm (show 1 + k = k + 1 by omega) ((stdOneForm m p).wedge η)

/-- Wedge product `dx^p ∧ α` for a smooth `k`-form on `Euc m`, cast to degree `k + 1`. -/
def wedgeOneSmooth {k : ℕ} (p : Fin m) (α : SmoothForm (𝓡 m) (Euc m) ℝ k) :
    SmoothForm (𝓡 m) (Euc m) ℝ (k + 1) :=
  LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ SmoothForm (𝓡 m) (Euc m) ℝ q)
    (show 1 + k = k + 1 by omega) (SmoothForm.wedge (stdOneSmoothForm m p) α)

theorem wedgeOneSmooth_const {k : ℕ} (p : Fin m) (η : Euc m [⋀^Fin k]→L[ℝ] ℝ) :
    wedgeOneSmooth p (SmoothForm.const η) = SmoothForm.const (wedgeOne p η) := by
  ext x v
  rw [wedgeOneSmooth, SmoothForm.cast_apply, SmoothForm.coe_wedge, RoughForm.wedge_def,
    RoughForm.wedgeWith_apply', ← ContinuousAlternatingMap.wedge_def]
  have h1 : (stdOneSmoothForm m p).val x =
      (stdOneForm m p).compContinuousLinearMap
        (NormedSpace.fromTangentSpace x).toContinuousLinearMap := by
    ext w; exact SmoothForm.const_apply (stdOneForm m p) x w
  have h2 : (SmoothForm.const η).val x =
      η.compContinuousLinearMap
        (NormedSpace.fromTangentSpace x).toContinuousLinearMap := by
    ext w; exact SmoothForm.const_apply η x w
  rw [h1, h2, ContinuousAlternatingMap.wedge_compContinuousLinearMap]
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply, SmoothForm.const_apply,
    wedgeOne, castAltForm_apply]
  rfl

theorem wedgeOne_curryLeft_zero (q r : Fin m) (η : Euc m [⋀^Fin 0]→L[ℝ] ℝ) :
    (wedgeOne q η).curryLeft (stdBasis m r) = (if q = r then (1 : ℝ) else 0) • η := by
  ext v
  change ((wedgeOne q η).curryLeft (stdBasis m r)) v = ((if q = r then (1 : ℝ) else 0) • η) v
  rw [ContinuousAlternatingMap.curryLeft_apply_apply, wedgeOne, castAltForm_apply,
    ContinuousAlternatingMap.wedge_def, smul_apply, smul_eq_mul]
  have h1 : ∀ u : Fin 0 → Euc m, η u = η v := fun u ↦ congrArg η (Subsingleton.elim u v)
  have heval :
      (ContinuousAlternatingMap.pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
        (ContinuousLinearMap.mul ℝ ℝ).continuous₂ (stdOneForm m q) η)
        (Matrix.vecCons (stdBasis m r) v ∘ Fin.cast (show 1 + 0 = 0 + 1 by omega)) =
      stdOneForm m q ![stdBasis m r] * η v := by
    rw [ContinuousAlternatingMap.pairedWedge_apply]
    rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin (1 + 0)))]
    · rw [ContinuousLinearMap.mul_apply', map_one, one_smul, h1]
      simp only [Nat.factorial_one, Nat.factorial_zero, Nat.cast_one, mul_one, inv_one, one_smul]
      congr 1
      congr 1
      funext i
      fin_cases i
      rfl
    · intro σ _ hσ
      exact absurd (Equiv.ext fun i ↦ Fin.ext (by omega)) hσ
    · intro h
      exact absurd (Finset.mem_univ (1 : Equiv.Perm (Fin (1 + 0)))) h
  rw [heval, stdOneForm_apply, Matrix.cons_val_zero,
    orthonormal_iff_ite.mp (stdBasis m).orthonormal q r]

theorem wedgeOne_curryLeft_succ {k : ℕ} (q r : Fin m)
    (η : Euc m [⋀^Fin (k + 1)]→L[ℝ] ℝ) :
    (wedgeOne q η).curryLeft (stdBasis m r) =
      (if q = r then (1 : ℝ) else 0) • η - wedgeOne q (η.curryLeft (stdBasis m r)) := by
  ext v
  change ((wedgeOne q η).curryLeft (stdBasis m r)) v =
    ((if q = r then (1 : ℝ) else 0) • η - wedgeOne q (η.curryLeft (stdBasis m r))) v
  have hcast :
      (Matrix.vecCons (stdBasis m r) v ∘ Fin.cast (show 1 + (k + 1) = k + 1 + 1 by omega) :
        Fin (1 + (k + 1)) → Euc m) =
      Matrix.vecCons (stdBasis m r) (v ∘ Fin.cast (show 1 + k = k + 1 by omega)) := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ j => rfl
  rw [ContinuousAlternatingMap.curryLeft_apply_apply, wedgeOne, castAltForm_apply, hcast,
    ← ContinuousAlternatingMap.curryLeft_apply_apply, ContinuousAlternatingMap.wedge_def,
    ContinuousAlternatingMap.curryLeft_pairedWedge, sub_apply,
    smul_apply, smul_eq_mul]
  simp only [zero_add, pow_one, neg_one_mul, smul_eq_mul, wedgeOne, castAltForm_apply,
    ContinuousAlternatingMap.wedge_def, sub_eq_add_neg]
  congr 1
  rw [stdOneForm_curryLeft]
  have h0 :
      ContinuousAlternatingMap.pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
        (ContinuousLinearMap.mul ℝ ℝ).continuous₂
        (ContinuousAlternatingMap.constOfIsEmpty ℝ (Euc m) (Fin 0)
          ⟪stdBasis m q, stdBasis m r⟫_ℝ) η
        ((v ∘ Fin.cast (show 1 + k = k + 1 by omega)) ∘
          Fin.cast (show 0 + (k + 1) = 1 + k by omega)) =
      ⟪stdBasis m q, stdBasis m r⟫_ℝ * η v := by
    rw [ContinuousAlternatingMap.pairedWedge_apply]
    have hterm (σ : Equiv.Perm (Fin (0 + (k + 1)))) :
        Equiv.Perm.sign σ •
          (ContinuousLinearMap.mul ℝ ℝ)
            ((ContinuousAlternatingMap.constOfIsEmpty ℝ (Euc m) (Fin 0)
              ⟪stdBasis m q, stdBasis m r⟫_ℝ) fun i ↦
                ((v ∘ Fin.cast (show 1 + k = k + 1 by omega)) ∘
                  Fin.cast (show 0 + (k + 1) = 1 + k by omega)) (σ (Fin.castAdd (k + 1) i)))
            (η fun j ↦
              ((v ∘ Fin.cast (show 1 + k = k + 1 by omega)) ∘
                Fin.cast (show 0 + (k + 1) = 1 + k by omega)) (σ (Fin.natAdd 0 j))) =
        ⟪stdBasis m q, stdBasis m r⟫_ℝ * η v := by
      rw [ContinuousAlternatingMap.constOfIsEmpty_apply, ContinuousLinearMap.mul_apply']
      let e : Fin (0 + (k + 1)) ≃ Fin (k + 1) := finCongr (zero_add (k + 1))
      let τ : Equiv.Perm (Fin (k + 1)) := e.permCongr σ
      have harg : (fun j : Fin (k + 1) ↦
          ((v ∘ Fin.cast (show 1 + k = k + 1 by omega)) ∘
            Fin.cast (show 0 + (k + 1) = 1 + k by omega)) (σ (Fin.natAdd 0 j))) =
          v ∘ τ := by
        funext j
        simp only [Function.comp_apply, τ, e, Equiv.permCongr_apply, finCongr_apply]
        congr 1
        apply Fin.ext
        simp only [Fin.val_cast]
        exact congrArg (fun a ↦ (σ a).val) (Fin.ext (by simp [Fin.natAdd]))
      rw [harg]
      change Equiv.Perm.sign σ •
        (⟪stdBasis m q, stdBasis m r⟫_ℝ * η.toAlternatingMap (v ∘ τ)) = _
      rw [η.toAlternatingMap.map_perm v τ, Equiv.Perm.sign_permCongr]
      simp only [Units.smul_def, zsmul_eq_mul]
      have hsq : ((Equiv.Perm.sign σ : ℤ) : ℝ) * ((Equiv.Perm.sign σ : ℤ) : ℝ) = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
      change ((Equiv.Perm.sign σ : ℤ) : ℝ) *
        (⟪stdBasis m q, stdBasis m r⟫_ℝ * (((Equiv.Perm.sign σ : ℤ) : ℝ) * η v)) = _
      calc ((Equiv.Perm.sign σ : ℤ) : ℝ) *
            (⟪stdBasis m q, stdBasis m r⟫_ℝ * (((Equiv.Perm.sign σ : ℤ) : ℝ) * η v))
          = ⟪stdBasis m q, stdBasis m r⟫_ℝ *
            ((((Equiv.Perm.sign σ : ℤ) : ℝ) * ((Equiv.Perm.sign σ : ℤ) : ℝ)) * η v) := by
              ring
        _ = ⟪stdBasis m q, stdBasis m r⟫_ℝ * η v := by rw [hsq, one_mul]
    rw [Finset.sum_congr rfl fun σ _ ↦ hterm σ]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, zero_add,
      nsmul_eq_mul, smul_eq_mul, Nat.factorial_zero, Nat.cast_one, one_mul]
    have hfac : ((k + 1).factorial : ℝ) ≠ 0 := by positivity
    field_simp [hfac]
  rw [h0, orthonormal_iff_ite.mp (stdBasis m).orthonormal q r]

theorem wedgeOne_curryLeft_top {k : ℕ} (hk : k + 1 = m) (q r : Fin m)
    (η : Euc m [⋀^Fin (k + 1)]→L[ℝ] ℝ) :
    wedgeOne q (η.curryLeft (stdBasis m r)) = (if q = r then (1 : ℝ) else 0) • η := by
  have hzero : wedgeOne q η = 0 := by
    ext v
    refine (wedgeOne q η).toAlternatingMap.map_linearDependent v fun hli ↦ ?_
    have hle := hli.fintype_card_le_finrank
    simp only [Fintype.card_fin, finrank_euclideanSpace_fin] at hle
    omega
  have h := wedgeOne_curryLeft_succ q r η
  rw [hzero] at h
  have hcur : (0 : Euc m [⋀^Fin (k + 1 + 1)]→L[ℝ] ℝ).curryLeft (stdBasis m r) = 0 := by
    ext v
    simp
  rw [hcur] at h
  exact (sub_eq_zero.mp h.symm).symm

theorem mextDerivₗ_funSMulₗ_apply {k : ℕ} (f : C^∞⟮𝓡 m, Euc m; ℝ⟯)
    (α : SmoothForm (𝓡 m) (Euc m) ℝ k) (x : Euc m) :
    (mextDerivₗ (𝓡 m) k (SmoothForm.funSMulₗ f α)).val x =
      ∑ q : Fin m, partialFun q f x • (wedgeOneSmooth q α).val x +
        f x • (mextDerivₗ (𝓡 m) k α).val x := by
  have hf_diff : MDifferentiableAt (𝓡 m) 𝓘(ℝ, ℝ) f x :=
    (f.contMDiff.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).mdifferentiable one_ne_zero x
  have hα_diff :
      MDifferentiableAt (𝓡 m) ((𝓡 m).prod 𝓘(ℝ, Euc m [⋀^Fin k]→L[ℝ] ℝ))
        (fun y ↦ TotalSpace.mk' (Euc m [⋀^Fin k]→L[ℝ] ℝ) y (α.val y)) x :=
    (α.isSmoothForm.contMDiff.of_le
      (by simp : (1 : ℕ∞ω) ≤ ∞)).mdifferentiable one_ne_zero x
  have hdf : mextDeriv (RoughForm.ofFunction (𝓡 m) f) x =
      ∑ q : Fin m, partialFun q f x • (stdOneSmoothForm m q).val x := by
    ext v
    rw [mextDeriv_ofFunction, ContinuousAlternatingMap.ofSubsingleton_apply_apply,
      sum_apply, mvfderiv_eq_fderiv_apply]
    let u : Euc m := (toTang x).symm (v 0)
    have hu : u = ∑ q : Fin m, ⟪stdBasis m q, u⟫_ℝ • stdBasis m q :=
      ((stdBasis m).sum_repr' u).symm
    change fderiv ℝ f x u = _
    conv_lhs => rw [hu]
    rw [map_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [map_smul, smul_eq_mul, smul_apply, smul_eq_mul,
      partialFun_apply, stdOneSmoothForm, SmoothForm.const_apply]
    change ⟪stdBasis m q, u⟫_ℝ * fderiv ℝ f x (stdBasis m q) =
      fderiv ℝ f x (stdBasis m q) * stdOneForm m q (fun i ↦ (toTang x).symm (v i))
    rw [stdOneForm_apply, mul_comm]
  ext v
  rw [mextDerivₗ_apply, SmoothForm.coe_funSMulₗ, mextDeriv_fun_smul hf_diff hα_diff,
    add_apply, sum_apply,
    smul_apply, smul_eq_mul, mextDerivₗ_apply]
  congr 1
  rw [RoughForm.wedge_def, RoughForm.wedgeWith_apply', ← ContinuousAlternatingMap.wedge_def, hdf,
    ContinuousAlternatingMap.wedge_sum_left]
  simp only [ContinuousAlternatingMap.wedge_smul_left, sum_apply,
    smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [wedgeOneSmooth, SmoothForm.cast_apply, SmoothForm.coe_wedge, RoughForm.wedge_def,
    RoughForm.wedgeWith_apply', ← ContinuousAlternatingMap.wedge_def]

theorem mextDerivₗ_funSMulₗ_const {k : ℕ} (f : C^∞⟮𝓡 m, Euc m; ℝ⟯)
    (η : Euc m [⋀^Fin k]→L[ℝ] ℝ) :
    mextDerivₗ (𝓡 m) k (SmoothForm.funSMulₗ f (SmoothForm.const η)) =
      ∑ q : Fin m, SmoothForm.funSMulₗ (partialFun q f) (SmoothForm.const (wedgeOne q η)) := by
  ext x v
  rw [mextDerivₗ_funSMulₗ_apply]
  have hconst_eq :
      (SmoothForm.const η).val = (fun _ : Euc m ↦ η : RoughForm (𝓡 m) (Euc m) ℝ k) := by
    funext y
    ext w
    exact SmoothForm.const_apply η y w
  have hconst : (mextDerivₗ (𝓡 m) k (SmoothForm.const η)).val x = 0 := by
    rw [mextDerivₗ_apply, hconst_eq, mextDeriv_const]
    rfl
  rw [hconst, smul_zero, add_zero]
  simp only [Submodule.coe_sum, Finset.sum_apply, coe_funSMulₗ_apply,
    sum_apply, smul_apply, smul_eq_mul,
    wedgeOneSmooth_const]

section VariableMetricLaplacian

variable [RiemannianBundle (fun x : Euc m ↦ TangentSpace (𝓡 m) x)]
  [IsContMDiffRiemannianBundle (𝓡 m) ∞ (Euc m) (fun x : Euc m ↦ TangentSpace (𝓡 m) x)]

/-- Smooth function `x ↦ g^{pq}(x)` bundled as a `ContMDiffMap`. -/
def gInvFun (p q : Fin m) : C^∞⟮𝓡 m, Euc m; ℝ⟯ :=
  ⟨fun x ↦ gInv x p q, (contDiff_gInv p q).contMDiff⟩

/-- Smooth divergence function `x ↦ ∑_p ∂_p g^{pq}(x)`. -/
def divGInvFun (q : Fin m) : C^∞⟮𝓡 m, Euc m; ℝ⟯ :=
  ⟨fun x ↦ ∑ p : Fin m, partialFun p (gInvFun p q) x,
    (ContDiff.sum fun p _ ↦
      contMDiff_iff_contDiff.mp (partialFun p (gInvFun p q)).contMDiff).contMDiff⟩

private def gInvMulPartialFun (r p : Fin m) (f : C^∞⟮𝓡 m, Euc m; ℝ⟯) :
    C^∞⟮𝓡 m, Euc m; ℝ⟯ :=
  ⟨fun x ↦ gInv x r p * partialFun p f x,
    ((contDiff_gInv r p).mul
      (contMDiff_iff_contDiff.mp (partialFun p f).contMDiff)).contMDiff⟩

private theorem gInvMulPartialFun_apply (r p : Fin m) (f : C^∞⟮𝓡 m, Euc m; ℝ⟯)
    (x : Euc m) :
    gInvMulPartialFun r p f x = gInv x r p * partialFun p f x := by
  rfl

private theorem coe_gInvMulPartialFun (r p : Fin m) (f : C^∞⟮𝓡 m, Euc m; ℝ⟯) :
    (gInvMulPartialFun r p f : Euc m → ℝ) = fun x ↦ gInv x r p * partialFun p f x := by
  rfl

private theorem codifferential_funSMulₗ_const {k l : ℕ} (hkl : k + 1 + l = m)
    (f : C^∞⟮𝓡 m, Euc m; ℝ⟯) (η : Euc m [⋀^Fin (k + 1)]→L[ℝ] ℝ) :
    SmoothForm.codifferential (stdOrientation m) hkl
        (SmoothForm.funSMulₗ f (SmoothForm.const η)) =
      SmoothForm.funSMulₗ f
        (SmoothForm.codifferential (stdOrientation m) hkl (SmoothForm.const η)) -
        ∑ r : Fin m, ∑ p : Fin m,
          SmoothForm.funSMulₗ (gInvMulPartialFun r p f)
            (SmoothForm.const (η.curryLeft (stdBasis m r))) := by
  rw [SmoothForm.codifferential_funSMulₗ (stdOrientation m) hkl f (SmoothForm.const η)]
  congr 1
  ext x v
  rw [SmoothForm.coe_gradInteriorₗ]
  have hdiff : DifferentiableAt ℝ f x :=
    ((contMDiff_iff_contDiff.mp f.contMDiff).of_le
      (by simp : (1 : ℕ∞ω) ≤ ∞)).differentiable one_ne_zero x
  rw [RoughForm.interior_apply, mgradient_eq_sum_gInv hdiff]
  let gvec : TangentSpace (𝓡 m) x :=
    ∑ r : Fin m, (∑ p : Fin m, gInv x r p * fderiv ℝ f x (stdBasis m p)) •
      toTang x (stdBasis m r)
  have hcons :
      (fun i : Fin (k + 1) ↦ (toTang x).symm
        (Fin.cons (α := fun _ ↦ TangentSpace (𝓡 m) x) gvec v i)) =
      Matrix.vecCons (∑ r : Fin m, (∑ p : Fin m, gInv x r p * fderiv ℝ f x (stdBasis m p)) •
          stdBasis m r)
        (fun i ↦ (toTang x).symm (v i)) := by
    funext i
    cases i using Fin.cases with
    | zero =>
      simp only [Fin.cons_zero, Matrix.cons_val_zero, gvec, map_sum, map_smul,
        ContinuousLinearEquiv.symm_apply_apply]
    | succ j => rfl
  change (SmoothForm.const η).val x (Fin.cons (α := fun _ ↦ TangentSpace (𝓡 m) x) gvec v) = _
  rw [SmoothForm.const_apply]
  change η (fun i ↦ (toTang x).symm
    (Fin.cons (α := fun _ ↦ TangentSpace (𝓡 m) x) gvec v i)) = _
  rw [hcons, ← ContinuousAlternatingMap.curryLeft_apply_apply, map_sum,
    sum_apply]
  change _ = ((∑ r : Fin m, ∑ p : Fin m,
    SmoothForm.funSMulₗ (gInvMulPartialFun r p f)
      (SmoothForm.const (η.curryLeft (stdBasis m r)))).val x) v
  simp only [Submodule.coe_sum, Finset.sum_apply, coe_funSMulₗ_apply,
    sum_apply, smul_apply, smul_eq_mul,
    gInvMulPartialFun_apply]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [map_smul, smul_apply, smul_eq_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [partialFun_apply, SmoothForm.const_apply]
  rfl

/-- Smooth `k`-form encoding the first-order coefficient `B_{·, J, q}` of the Hodge Laplacian
in divergence form. -/
def hodgeCoeffBForm : ∀ {k l : ℕ}, k + l = m → MultiIdx m k → Fin m →
    SmoothForm (𝓡 m) (Euc m) ℝ k
  | 0, 0, _, _, _ => 0
  | 0, l + 1, hkl, J, q =>
    SmoothForm.codifferential (stdOrientation m) (show 0 + 1 + l = m by omega)
      (SmoothForm.const (wedgeOne q (stdBasisForm m 0 J))) +
    SmoothForm.funSMulₗ (divGInvFun q) (stdBasisSmoothForm m 0 J)
  | k + 1, 0, hkl, J, q =>
    wedgeOneSmooth q (SmoothForm.codifferential (stdOrientation m) hkl
      (stdBasisSmoothForm m (k + 1) J))
  | k + 1, l + 1, hkl, J, q =>
    SmoothForm.codifferential (stdOrientation m) (show k + 1 + 1 + l = m by omega)
      (SmoothForm.const (wedgeOne q (stdBasisForm m (k + 1) J))) +
    wedgeOneSmooth q (SmoothForm.codifferential (stdOrientation m) hkl
      (stdBasisSmoothForm m (k + 1) J)) +
    SmoothForm.funSMulₗ (divGInvFun q) (stdBasisSmoothForm m (k + 1) J) -
    ∑ r : Fin m, ∑ s : Fin m,
      SmoothForm.funSMulₗ (partialFun s (gInvFun r q))
        (SmoothForm.const (wedgeOne s ((stdBasisForm m (k + 1) J).curryLeft (stdBasis m r))))

/-- Smooth `k`-form encoding the zeroth-order coefficient `C_{·, J}` of the Hodge Laplacian. -/
def hodgeCoeffCForm : ∀ {k l : ℕ}, k + l = m → MultiIdx m k →
    SmoothForm (𝓡 m) (Euc m) ℝ k
  | 0, 0, _, _ => 0
  | 0, _ + 1, _, _ => 0
  | k + 1, 0, hkl, J =>
    mextDerivₗ (𝓡 m) k
      (SmoothForm.codifferential (stdOrientation m) hkl (stdBasisSmoothForm m (k + 1) J))
  | k + 1, _ + 1, hkl, J =>
    mextDerivₗ (𝓡 m) k
      (SmoothForm.codifferential (stdOrientation m) hkl (stdBasisSmoothForm m (k + 1) J))

/-- First-order divergence-form coefficient `B_{I J q}(x)` of the Hodge Laplacian. -/
def hodgeCoeffB {k l : ℕ} (hkl : k + l = m) (x : Euc m) (I J : MultiIdx m k) (q : Fin m) : ℝ :=
  tangentFormCoord ((hodgeCoeffBForm hkl J q).val x) I

/-- Zeroth-order coefficient `C_{I J}(x)` of the Hodge Laplacian. -/
def hodgeCoeffC {k l : ℕ} (hkl : k + l = m) (x : Euc m) (I J : MultiIdx m k) : ℝ :=
  tangentFormCoord ((hodgeCoeffCForm hkl J).val x) I

theorem contDiff_hodgeCoeffB {k l : ℕ} (hkl : k + l = m) (I J : MultiIdx m k) (q : Fin m) :
    ContDiff ℝ ∞ (fun x : Euc m ↦ hodgeCoeffB hkl x I J q) :=
  contDiff_tangentFormCoord (hodgeCoeffBForm hkl J q) I

theorem contDiff_hodgeCoeffC {k l : ℕ} (hkl : k + l = m) (I J : MultiIdx m k) :
    ContDiff ℝ ∞ (fun x : Euc m ↦ hodgeCoeffC hkl x I J) :=
  contDiff_tangentFormCoord (hodgeCoeffCForm hkl J) I

private lemma div_gInv_partial_eq (f : C^∞⟮𝓡 m, Euc m; ℝ⟯) (x : Euc m) :
    ∑ p : Fin m, ∑ q : Fin m,
      fderiv ℝ (fun y ↦ gInv y p q * partialFun q f y) x (stdBasis m p) =
    ∑ p : Fin m, ∑ q : Fin m,
      gInv x p q * partialFun p (partialFun q f) x +
    ∑ q : Fin m, divGInvFun q x * partialFun q f x := by
  have hterm (p q : Fin m) :
      fderiv ℝ (fun y ↦ gInv y p q * partialFun q f y) x (stdBasis m p) =
      gInv x p q * partialFun p (partialFun q f) x +
        partialFun p (gInvFun p q) x * partialFun q f x := by
    have hg : DifferentiableAt ℝ (fun y ↦ gInv y p q) x :=
      ((contDiff_gInv p q).of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).differentiable one_ne_zero x
    have hf : DifferentiableAt ℝ (fun y ↦ partialFun q f y) x :=
      ((contMDiff_iff_contDiff.mp (partialFun q f).contMDiff).of_le
        (by simp : (1 : ℕ∞ω) ≤ ∞)).differentiable one_ne_zero x
    rw [fderiv_fun_mul hg hf, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
    change gInv x p q * partialFun p (partialFun q f) x +
      partialFun q f x * partialFun p (gInvFun p q) x = _
    ring
  simp_rw [hterm, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [divGInvFun, ContMDiffMap.coeFn_mk, Finset.sum_mul]

private theorem hodgeLaplacian_funSMulₗ_stdBasis_zero_succ {l : ℕ} (hkl : 0 + (l + 1) = m)
    (f : C^∞⟮𝓡 m, Euc m; ℝ⟯) (J : MultiIdx m 0) (x : Euc m) :
    (SmoothForm.hodgeLaplacian (stdOrientation m) hkl
      (SmoothForm.funSMulₗ f (stdBasisSmoothForm m 0 J))).val x =
      -(∑ p : Fin m, ∑ q : Fin m,
          fderiv ℝ (fun y ↦ gInv y p q * partialFun q f y) x (stdBasis m p)) •
        (stdBasisSmoothForm m 0 J).val x +
      ∑ q : Fin m, partialFun q f x • (hodgeCoeffBForm hkl J q).val x +
      f x • (hodgeCoeffCForm hkl J).val x := by
  have hkl' : 0 + 1 + l = m := by omega
  rw [SmoothForm.hodgeLaplacian_zero_add_one (stdOrientation m) hkl hkl',
    stdBasisSmoothForm, mextDerivₗ_funSMulₗ_const, map_sum]
  simp only [Submodule.coe_sum, Finset.sum_apply, codifferential_funSMulₗ_const hkl',
    Submodule.coe_sub, Pi.sub_apply, coe_funSMulₗ_apply, gInvMulPartialFun_apply,
    wedgeOne_curryLeft_zero]
  have hsub :
      ∑ q : Fin m,
        (partialFun q f x •
          (SmoothForm.codifferential (stdOrientation m) hkl'
            (SmoothForm.const (wedgeOne q (stdBasisForm m 0 J)))).val x -
        ∑ r : Fin m, ∑ p : Fin m,
          (gInv x r p * partialFun p (partialFun q f) x) •
            (SmoothForm.const
              ((if q = r then (1 : ℝ) else 0) • stdBasisForm m 0 J)).val x) =
      ∑ q : Fin m, partialFun q f x •
        (SmoothForm.codifferential (stdOrientation m) hkl'
          (SmoothForm.const (wedgeOne q (stdBasisForm m 0 J)))).val x -
      (∑ p : Fin m, ∑ q : Fin m, gInv x p q * partialFun p (partialFun q f) x) •
        (stdBasisSmoothForm m 0 J).val x := by
    rw [Finset.sum_sub_distrib]
    congr 1
    have hconst_smul (c : ℝ) :
        (SmoothForm.const (c • stdBasisForm m 0 J)).val x =
          c • (stdBasisSmoothForm m 0 J).val x := by
      ext v; simp [stdBasisSmoothForm, SmoothForm.const_apply]
    simp_rw [hconst_smul, smul_smul, ← Finset.sum_smul]
    congr 1
    have hinner (q : Fin m) :
        ∑ r : Fin m, ∑ p : Fin m,
          gInv x r p * partialFun p (partialFun q f) x * (if q = r then (1 : ℝ) else 0) =
        ∑ p : Fin m, gInv x p q * partialFun p (partialFun q f) x := by
      rw [Finset.sum_eq_single q]
      · refine Finset.sum_congr rfl fun p _ ↦ ?_
        simp [(gInv_isSymm x).apply q p]
      · intro r _ hrq
        simp [Ne.symm hrq]
      · intro h; exact absurd (Finset.mem_univ q) h
    simp_rw [hinner]
    exact Finset.sum_comm
  rw [hsub, div_gInv_partial_eq, neg_add, add_smul, hodgeCoeffCForm, Submodule.coe_zero,
    Pi.zero_apply, smul_zero, add_zero]
  simp only [hodgeCoeffBForm, Submodule.coe_add, Pi.add_apply, coe_funSMulₗ_apply,
    smul_add, Finset.sum_add_distrib, smul_smul, ← Finset.sum_smul, neg_smul,
    stdBasisSmoothForm]
  have hcomm : ∑ q : Fin m, partialFun q f x * divGInvFun q x =
      ∑ q : Fin m, divGInvFun q x * partialFun q f x :=
    Finset.sum_congr rfl fun q _ ↦ mul_comm _ _
  rw [hcomm]
  abel

private theorem hodgeLaplacian_funSMulₗ_stdBasis_succ_zero {k : ℕ} (hkl : k + 1 + 0 = m)
    (f : C^∞⟮𝓡 m, Euc m; ℝ⟯) (J : MultiIdx m (k + 1)) (x : Euc m) :
    (SmoothForm.hodgeLaplacian (stdOrientation m) hkl
      (SmoothForm.funSMulₗ f (stdBasisSmoothForm m (k + 1) J))).val x =
      -(∑ p : Fin m, ∑ q : Fin m,
          fderiv ℝ (fun y ↦ gInv y p q * partialFun q f y) x (stdBasis m p)) •
        (stdBasisSmoothForm m (k + 1) J).val x +
      ∑ q : Fin m, partialFun q f x • (hodgeCoeffBForm hkl J q).val x +
      f x • (hodgeCoeffCForm hkl J).val x := by
  rw [SmoothForm.hodgeLaplacian_add_one_zero (stdOrientation m) hkl,
    stdBasisSmoothForm, codifferential_funSMulₗ_const hkl, map_sub, map_sum]
  simp only [Submodule.coe_sub, Pi.sub_apply, Submodule.coe_sum, Finset.sum_apply, map_sum,
    mextDerivₗ_funSMulₗ_apply, mextDerivₗ_funSMulₗ_const]
  simp only [coe_funSMulₗ_apply, wedgeOne_curryLeft_top (show k + 1 = m by omega)]
  have hconst_smul (c : ℝ) :
      (SmoothForm.const (c • stdBasisForm m (k + 1) J)).val x =
        c • (stdBasisSmoothForm m (k + 1) J).val x := by
    ext v; simp [stdBasisSmoothForm, SmoothForm.const_apply]
  simp_rw [hconst_smul, smul_smul, ← Finset.sum_smul, partialFun_apply, coe_gInvMulPartialFun]
  have hcollapse :
      ∑ r : Fin m, ∑ p : Fin m, ∑ q : Fin m,
        fderiv ℝ (fun y ↦ gInv y r p * partialFun p f y) x (stdBasis m q) *
          (if q = r then (1 : ℝ) else 0) =
      ∑ p : Fin m, ∑ q : Fin m,
        fderiv ℝ (fun y ↦ gInv y p q * partialFun q f y) x (stdBasis m p) := by
    have hq (r p : Fin m) :
        ∑ q : Fin m, fderiv ℝ (fun y ↦ gInv y r p * partialFun p f y) x (stdBasis m q) *
          (if q = r then (1 : ℝ) else 0) =
        fderiv ℝ (fun y ↦ gInv y r p * partialFun p f y) x (stdBasis m r) := by
      rw [Finset.sum_eq_single r]
      · simp
      · intro q _ hqr; simp [hqr]
      · intro h; exact absurd (Finset.mem_univ r) h
    simp_rw [hq]
  rw [hcollapse]
  simp only [hodgeCoeffBForm, hodgeCoeffCForm, neg_smul, stdBasisSmoothForm]
  abel

private lemma abel_seven {G : Type*} [AddCommGroup G] (T1 T2 T3 T4 T5 T6 T7 : G) :
    T1 - (T2 - T3) + (T4 + T5 - (T6 + T3)) = -T2 + -T7 + (T1 + T4 + T7 - T6) + T5 := by
  abel

private theorem hodgeLaplacian_succ_succ_lhs {k l : ℕ}
    (hkl : k + 1 + (l + 1) = m) (hkl' : k + 1 + 1 + l = m)
    (f : C^∞⟮𝓡 m, Euc m; ℝ⟯) (J : MultiIdx m (k + 1)) (x : Euc m) :
    (SmoothForm.hodgeLaplacian (stdOrientation m) hkl
      (SmoothForm.funSMulₗ f (stdBasisSmoothForm m (k + 1) J))).val x =
    (∑ q : Fin m, partialFun q f x •
      (SmoothForm.codifferential (stdOrientation m) hkl'
        (SmoothForm.const (wedgeOne q (stdBasisForm m (k + 1) J)))).val x -
      ((∑ p : Fin m, ∑ q : Fin m, gInv x p q * partialFun p (partialFun q f) x) •
        (SmoothForm.const (stdBasisForm m (k + 1) J)).val x -
       ∑ r : Fin m, ∑ p : Fin m, ∑ q : Fin m,
        (gInv x r p * partialFun q (partialFun p f) x) •
          (SmoothForm.const
            (wedgeOne q ((stdBasisForm m (k + 1) J).curryLeft (stdBasis m r)))).val x)) +
    (∑ q : Fin m, partialFun q f x •
      (wedgeOneSmooth q (SmoothForm.codifferential (stdOrientation m) hkl
        (SmoothForm.const (stdBasisForm m (k + 1) J)))).val x +
     f x • (mextDerivₗ (𝓡 m) k
      (SmoothForm.codifferential (stdOrientation m) hkl
        (SmoothForm.const (stdBasisForm m (k + 1) J)))).val x -
     (∑ r : Fin m, ∑ p : Fin m, ∑ q : Fin m,
        (partialFun q (gInvFun r p) x * partialFun p f x) •
          (SmoothForm.const
            (wedgeOne q ((stdBasisForm m (k + 1) J).curryLeft (stdBasis m r)))).val x +
      ∑ r : Fin m, ∑ p : Fin m, ∑ q : Fin m,
        (gInv x r p * partialFun q (partialFun p f) x) •
          (SmoothForm.const
            (wedgeOne q ((stdBasisForm m (k + 1) J).curryLeft (stdBasis m r)))).val x)) := by
  rw [SmoothForm.hodgeLaplacian_add_one_add_one (stdOrientation m) hkl hkl',
    Submodule.coe_add, Pi.add_apply, stdBasisSmoothForm, mextDerivₗ_funSMulₗ_const, map_sum,
    codifferential_funSMulₗ_const hkl, map_sub, map_sum]
  simp only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_sub, Pi.sub_apply, map_sum,
    codifferential_funSMulₗ_const hkl', mextDerivₗ_funSMulₗ_apply,
    mextDerivₗ_funSMulₗ_const, coe_funSMulₗ_apply, gInvMulPartialFun_apply,
    wedgeOne_curryLeft_succ]
  have hconst_sub (a b : Euc m [⋀^Fin (k + 1)]→L[ℝ] ℝ) :
      (SmoothForm.const (a - b)).val x =
          (SmoothForm.const a).val x - (SmoothForm.const b).val x := by
    ext v; simp [SmoothForm.const_apply]
  have hconst_smul (c : ℝ) :
      (SmoothForm.const (c • stdBasisForm m (k + 1) J)).val x =
        c • (SmoothForm.const (stdBasisForm m (k + 1) J)).val x := by
    ext v; simp [SmoothForm.const_apply]
  have hprod (r p q : Fin m) :
      partialFun q (gInvMulPartialFun r p f) x =
        partialFun q (gInvFun r p) x * partialFun p f x +
          gInv x r p * partialFun q (partialFun p f) x := by
    rw [partialFun_apply, coe_gInvMulPartialFun]
    have hg : DifferentiableAt ℝ (fun y ↦ gInv y r p) x :=
      ((contDiff_gInv r p).of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).differentiable one_ne_zero x
    have hf : DifferentiableAt ℝ (fun y ↦ partialFun p f y) x :=
      ((contMDiff_iff_contDiff.mp (partialFun p f).contMDiff).of_le
        (by simp : (1 : ℕ∞ω) ≤ ∞)).differentiable one_ne_zero x
    rw [fderiv_fun_mul hg hf, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
    change gInv x r p * partialFun q (partialFun p f) x +
      partialFun p f x * partialFun q (gInvFun r p) x = _
    ring
  simp_rw [hconst_sub, smul_sub, hconst_smul, smul_smul, Finset.sum_sub_distrib,
    hprod, add_smul, Finset.sum_add_distrib]
  have hcancel :
      ∑ q : Fin m, ∑ r : Fin m, ∑ p : Fin m,
        (gInv x r p * partialFun p (partialFun q f) x) •
          (SmoothForm.const
            (wedgeOne q ((stdBasisForm m (k + 1) J).curryLeft (stdBasis m r)))).val x =
      ∑ r : Fin m, ∑ p : Fin m, ∑ q : Fin m,
        (gInv x r p * partialFun q (partialFun p f) x) •
          (SmoothForm.const
            (wedgeOne q ((stdBasisForm m (k + 1) J).curryLeft (stdBasis m r)))).val x := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
    rw [partialFun_comm p q f x]
  have hlead :
      ∑ q : Fin m, ∑ r : Fin m, ∑ p : Fin m,
        (gInv x r p * partialFun p (partialFun q f) x * (if q = r then (1 : ℝ) else 0)) •
          (SmoothForm.const (stdBasisForm m (k + 1) J)).val x =
      (∑ p : Fin m, ∑ q : Fin m, gInv x p q * partialFun p (partialFun q f) x) •
        (SmoothForm.const (stdBasisForm m (k + 1) J)).val x := by
    simp_rw [← Finset.sum_smul]
    congr 1
    have hinner (q : Fin m) :
        ∑ r : Fin m, ∑ p : Fin m,
          gInv x r p * partialFun p (partialFun q f) x * (if q = r then (1 : ℝ) else 0) =
        ∑ p : Fin m, gInv x p q * partialFun p (partialFun q f) x := by
      rw [Finset.sum_eq_single q]
      · refine Finset.sum_congr rfl fun p _ ↦ ?_
        simp [(gInv_isSymm x).apply q p]
      · intro r _ hrq; simp [Ne.symm hrq]
      · intro h; exact absurd (Finset.mem_univ q) h
    simp_rw [hinner]
    exact Finset.sum_comm
  rw [hlead, hcancel]

private theorem hodgeLaplacian_succ_succ_Bsum {k l : ℕ}
    (hkl : k + 1 + (l + 1) = m) (hkl' : k + 1 + 1 + l = m)
    (f : C^∞⟮𝓡 m, Euc m; ℝ⟯) (J : MultiIdx m (k + 1)) (x : Euc m) :
    ∑ q : Fin m, partialFun q f x • (hodgeCoeffBForm hkl J q).val x =
      ∑ q : Fin m, partialFun q f x •
        (SmoothForm.codifferential (stdOrientation m) hkl'
          (SmoothForm.const (wedgeOne q (stdBasisForm m (k + 1) J)))).val x +
      ∑ q : Fin m, partialFun q f x •
        (wedgeOneSmooth q (SmoothForm.codifferential (stdOrientation m) hkl
          (SmoothForm.const (stdBasisForm m (k + 1) J)))).val x +
      (∑ q : Fin m, divGInvFun q x * partialFun q f x) •
        (SmoothForm.const (stdBasisForm m (k + 1) J)).val x -
      ∑ r : Fin m, ∑ p : Fin m, ∑ q : Fin m,
        (partialFun q (gInvFun r p) x * partialFun p f x) •
          (SmoothForm.const
            (wedgeOne q ((stdBasisForm m (k + 1) J).curryLeft (stdBasis m r)))).val x := by
  have hBcross :
      ∑ q : Fin m, partialFun q f x •
        ∑ r : Fin m, ∑ s : Fin m,
          partialFun s (gInvFun r q) x •
            (SmoothForm.const
              (wedgeOne s ((stdBasisForm m (k + 1) J).curryLeft (stdBasis m r)))).val x =
      ∑ r : Fin m, ∑ p : Fin m, ∑ q : Fin m,
        (partialFun q (gInvFun r p) x * partialFun p f x) •
          (SmoothForm.const
            (wedgeOne q ((stdBasisForm m (k + 1) J).curryLeft (stdBasis m r)))).val x := by
    simp_rw [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun p _ ↦
      Finset.sum_congr rfl fun s _ ↦ ?_
    rw [mul_comm]
  have hBpt (q : Fin m) :
      partialFun q f x • (hodgeCoeffBForm hkl J q).val x =
        partialFun q f x • (SmoothForm.codifferential (stdOrientation m) hkl'
          (SmoothForm.const (wedgeOne q (stdBasisForm m (k + 1) J)))).val x +
        partialFun q f x • (wedgeOneSmooth q (SmoothForm.codifferential (stdOrientation m) hkl
          (SmoothForm.const (stdBasisForm m (k + 1) J)))).val x +
        (divGInvFun q x * partialFun q f x) •
          (SmoothForm.const (stdBasisForm m (k + 1) J)).val x -
        partialFun q f x • ∑ r : Fin m, ∑ s : Fin m,
          partialFun s (gInvFun r q) x •
            (SmoothForm.const
              (wedgeOne s ((stdBasisForm m (k + 1) J).curryLeft (stdBasis m r)))).val x := by
    rw [hodgeCoeffBForm]
    simp only [Submodule.coe_add, Submodule.coe_sub, Submodule.coe_sum, Pi.add_apply,
      Pi.sub_apply, Finset.sum_apply, coe_funSMulₗ_apply, smul_add, smul_sub, smul_smul,
      stdBasisSmoothForm]
    rw [mul_comm (partialFun q f x) (divGInvFun q x)]
  simp_rw [hBpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_smul]
  rw [hBcross]

private theorem hodgeLaplacian_funSMulₗ_stdBasis_succ_succ {k l : ℕ}
    (hkl : k + 1 + (l + 1) = m)
    (f : C^∞⟮𝓡 m, Euc m; ℝ⟯) (J : MultiIdx m (k + 1)) (x : Euc m) :
    (SmoothForm.hodgeLaplacian (stdOrientation m) hkl
      (SmoothForm.funSMulₗ f (stdBasisSmoothForm m (k + 1) J))).val x =
      -(∑ p : Fin m, ∑ q : Fin m,
          fderiv ℝ (fun y ↦ gInv y p q * partialFun q f y) x (stdBasis m p)) •
        (stdBasisSmoothForm m (k + 1) J).val x +
      ∑ q : Fin m, partialFun q f x • (hodgeCoeffBForm hkl J q).val x +
      f x • (hodgeCoeffCForm hkl J).val x := by
  have hkl' : k + 1 + 1 + l = m := by omega
  rw [hodgeLaplacian_succ_succ_lhs hkl hkl' f J x,
    hodgeLaplacian_succ_succ_Bsum hkl hkl' f J x,
    div_gInv_partial_eq, neg_add, add_smul, neg_smul, neg_smul,
    hodgeCoeffCForm, stdBasisSmoothForm]
  exact abel_seven _ _ _ _ _ _ _

private theorem hodgeLaplacian_funSMulₗ_stdBasis (hm : 0 < m) {k l : ℕ} (hkl : k + l = m)
    (f : C^∞⟮𝓡 m, Euc m; ℝ⟯) (J : MultiIdx m k) (x : Euc m) :
    (SmoothForm.hodgeLaplacian (stdOrientation m) hkl
      (SmoothForm.funSMulₗ f (stdBasisSmoothForm m k J))).val x =
      -(∑ p : Fin m, ∑ q : Fin m,
          fderiv ℝ (fun y ↦ gInv y p q * partialFun q f y) x (stdBasis m p)) •
        (stdBasisSmoothForm m k J).val x +
      ∑ q : Fin m, partialFun q f x • (hodgeCoeffBForm hkl J q).val x +
      f x • (hodgeCoeffCForm hkl J).val x := by
  rcases k with _ | k <;> rcases l with _ | l
  · omega
  · exact hodgeLaplacian_funSMulₗ_stdBasis_zero_succ hkl f J x
  · exact hodgeLaplacian_funSMulₗ_stdBasis_succ_zero hkl f J x
  · exact hodgeLaplacian_funSMulₗ_stdBasis_succ_succ hkl f J x

/-- **Exact divergence-form coordinate expansion of the Hodge Laplacian** on `(Euc m, g)` for
`m ≥ 1` and any complementary degrees `k + l = m`:
`(Δ_g α)_I = -∑_{p,q} ∂_p(g^{pq} ∂_q α_I) + ∑_{J,q} B_{IJq} ∂_q α_J`
`+ ∑_J C_{IJ} α_J`. -/
theorem formCoord_hodgeLaplacian_eq (hm : 0 < m) {k l : ℕ} (hkl : k + l = m)
    (α : SmoothForm (𝓡 m) (Euc m) ℝ k) (I : MultiIdx m k) (x : Euc m) :
    tangentFormCoord ((SmoothForm.hodgeLaplacian (stdOrientation m) hkl α).val x) I =
      -(∑ p : Fin m, ∑ q : Fin m,
          fderiv ℝ (fun y ↦ gInv y p q *
            fderiv ℝ (fun z ↦ tangentFormCoord (α.val z) I) y (stdBasis m q)) x (stdBasis m p)) +
      ∑ J : MultiIdx m k, ∑ q : Fin m,
        hodgeCoeffB hkl x I J q *
          fderiv ℝ (fun z ↦ tangentFormCoord (α.val z) J) x (stdBasis m q) +
      ∑ J : MultiIdx m k,
        hodgeCoeffC hkl x I J * tangentFormCoord (α.val x) J := by
  conv_lhs => rw [smoothForm_eq_sum_funSMulₗ α]
  rw [map_sum]
  simp only [Submodule.coe_sum, Finset.sum_apply, tangentFormCoord_sum,
    hodgeLaplacian_funSMulₗ_stdBasis hm hkl, tangentFormCoord_add, tangentFormCoord_smul,
    tangentFormCoord_stdBasisSmoothForm, Finset.sum_add_distrib]
  congr 1
  · congr 1
    · rw [Finset.sum_eq_single I]
      · simp only [↓reduceIte, mul_one, neg_inj]
        refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
        rfl
      · intro J _ hJI; simp [hJI]
      · intro h; exact absurd (Finset.mem_univ I) h
    · refine Finset.sum_congr rfl fun J _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
      have hcoe : (smoothCoordFun α J : Euc m → ℝ) =
          fun z ↦ tangentFormCoord (α.val z) J := rfl
      rw [hodgeCoeffB, partialFun_apply, hcoe, mul_comm]
  · refine Finset.sum_congr rfl fun J _ ↦ ?_
    rw [hodgeCoeffC, smoothCoordFun_apply, mul_comm]

end VariableMetricLaplacian

end HodgeLaplacianCoords

end HodgeLocal

end TauCeti
