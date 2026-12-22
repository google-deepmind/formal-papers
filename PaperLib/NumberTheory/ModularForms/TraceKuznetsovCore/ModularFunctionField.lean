module

public import TauCeti.AlgebraicTopology.Singular.SurfaceGenus
public import TauCeti.Analysis.Complex.Fuchsian.Arithmetic.Basic
public import TauCeti.Analysis.Complex.Fuchsian.Arithmetic.Meromorphic
public import TauCeti.Analysis.Complex.Fuchsian.Arithmetic.ModularInvariant
public import TauCeti.Analysis.Complex.Fuchsian.Arithmetic.NielsenCore
public import TauCeti.Analysis.Complex.Fuchsian.Compactification.FiniteHolomorphicMap
public import TauCeti.Analysis.Complex.Fuchsian.LevelOne.Sphere
public import TauCeti.Analysis.Complex.RiemannSurface.Branch.Values
public import TauCeti.Analysis.Complex.RiemannSurface.Differential.Pullback
public import TauCeti.Analysis.Complex.RiemannSurface.Differential.Sphere
public import TauCeti.Analysis.Complex.RiemannSurface.FunctionField.Comap
public import TauCeti.Analysis.Complex.RiemannSurface.FunctionField.Order
public import TauCeti.Analysis.Complex.RiemannSurface.RationalFunction
public import TauCeti.FieldTheory.FunctionField.Different.Divisor
public import TauCeti.FieldTheory.FunctionField.Differential.Comparison
public import TauCeti.FieldTheory.FunctionField.Divisor.Principal
public import TauCeti.FieldTheory.FunctionField.RiemannRoch.Genus
public import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Basic
public import TauCeti.Topology.Algebra.Matrix.ProjectiveSpecialLinearGroup

import Mathlib.Analysis.Complex.UpperHalfPlane.FixedPoints
import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.Surface.Basic
import TauCeti.Analysis.Complex.Fuchsian.Compactification.Conj
import TauCeti.Analysis.Complex.Fuchsian.Compactification.Degree
import TauCeti.Analysis.Complex.Fuchsian.Compactification.Divisor
import TauCeti.Analysis.Complex.Fuchsian.Compactification.RamificationDegree
import TauCeti.Analysis.Complex.Fuchsian.Compactification.RiemannHurwitz
import TauCeti.Analysis.Complex.Fuchsian.Elliptic.Cofinite
import TauCeti.Analysis.Complex.Fuchsian.LevelOne.Signature
import TauCeti.Analysis.Complex.ModularForms.CongruenceSubgroups.Degree
import TauCeti.Analysis.Complex.RiemannSurface.FiberMultiset
import TauCeti.Analysis.Complex.RiemannSurface.FunctionField.Divisor
import TauCeti.Analysis.Complex.RiemannSurface.FunctionField.Generator
import TauCeti.Analysis.Complex.RiemannSurface.FunctionField.Separation
import TauCeti.FieldTheory.FunctionField.Different.Hurwitz
import TauCeti.FieldTheory.FunctionField.Different.Tame
import TauCeti.FieldTheory.FunctionField.Divisor.Conorm
import TauCeti.FieldTheory.FunctionField.Divisor.RatFunc
import TauCeti.FieldTheory.FunctionField.Place.Approximation
import TauCeti.FieldTheory.FunctionField.Place.ConstantField
import TauCeti.FieldTheory.FunctionField.Place.Extension.Degree
import TauCeti.FieldTheory.FunctionField.Place.Extension.Fundamental
import TauCeti.FieldTheory.FunctionField.Place.OfValuationSubring
import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Basic
import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Order
import TauCeti.Geometry.Manifold.Complex.AlmostComplexStructure
import TauCeti.Geometry.Manifold.Complex.FiniteCWType
import TauCeti.Geometry.Manifold.Complex.FundamentalClass
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Cusp.Count
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Elliptic.Gamma.Zero
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Fuchsian
import TauCeti.NumberTheory.ModularForms.Fricke.Conjugation
import TauCeti.NumberTheory.ModularForms.Fricke.Matrix
import TauCeti.RingTheory.Polynomial.Monic.OfCoeff.Basic
import TauCeti.RingTheory.Polynomial.Monic.OfCoeff.Discriminant
import TauCeti.RingTheory.Polynomial.Monic.OfCoeff.Residues
import TauCeti.RingTheory.Polynomial.Monic.OfCoeff.ZMod
import TauCeti.Topology.Compactification.OnePoint.Nhds

/-!
# Algebraic Function Field, Places, Genus, and Canonical Divisor of $X_0(N)$

Bridges the complex-analytic compactified modular curve
$X_0(N) := ((\Gamma_0(N)).\mathrm{map}\;\mathrm{sl2zToPSL2R}).\mathrm{CompactifiedQuotient}$
($N \ge 1$) with its algebraic function field $\mathcal{M}(X_0(N))$ over $\mathbb{C}(j)$, under
standard Lean axioms.

## Main definitions

* `PaperLib.ModularCurve.X0`, `PaperLib.ModularCurve.jGamma0`: the modular curve $X_0(N)$ and
  the finite holomorphic $j$-projection $j : X_0(N) \to \widehat{\mathbb{C}}$.
* `PaperLib.ModularCurve.ratFuncHomX0`, `PaperLib.ModularCurve.jFuncX0`,
  `PaperLib.ModularCurve.jFrickeX0`: the embedding $\mathbb{C}(j) \hookrightarrow
  \mathcal{M}(X_0(N))$, the modular invariant $j$, and the Fricke-twisted function $j \circ W_N$.
* `PaperLib.ModularCurve.spherePlace`, `PaperLib.ModularCurve.spherePlaceEquiv`,
  `PaperLib.ModularCurve.placeOfPointX0`, `PaperLib.ModularCurve.placeEquivX0`: canonical
  bijections between points of $\widehat{\mathbb{C}}$ or $X_0(N)$ and algebraic places.

## Main results

* `PaperLib.ModularCurve.degree_jGamma0`,
  `PaperLib.ModularCurve.finrank_ratFunc_meromorphicFunction_X0`,
  `PaperLib.ModularCurve.isFunctionField_X0`, `PaperLib.ModularCurve.isIntegrallyClosedIn_X0`:
  Fricke-involution separation proving
  $[\mathcal{M}(X_0(N)) : \mathbb{C}(j)] = [\mathrm{SL}_2(\mathbb{Z}) : \Gamma_0(N)]$.
* `PaperLib.ModularCurve.order_eq_ord_placeEquivX0`,
  `PaperLib.ModularCurve.ramificationIdx_placeEquivX0_eq_localMultiplicity`,
  `PaperLib.ModularCurve.principalDivisor_eq_div_placeEquivX0`,
  `PaperLib.ModularCurve.different_X0_eq_pushforward_ramificationDivisor`: identification of
  analytic orders, multiplicities, principal divisors, and ramification with algebraic places.
* `PaperLib.ModularCurve.genus_meromorphicFunction_X0_eq_surfaceGenus`,
  `PaperLib.ModularCurve.twelve_mul_genus_meromorphicFunction_X0_sub_one`,
  `PaperLib.ModularCurve.weilDifferentialDivisor_cotrace_eq_pullback_sphereCoordinateDifferential`:
  algebraic vs.\ topological genus, closed $12(g_0(N) - 1)$ formula, and canonical Weil differential
  divisor of $\mathrm{Cotr}(dj)$.

## References

* G. Shimura, *Introduction to the Arithmetic Theory of Automorphic Functions*, Princeton
  University Press, 1971.
* F. Diamond and J. Shurman, *A First Course in Modular Forms*, Springer, 2005.
-/

public noncomputable section

open CongruenceSubgroup Function MulAction OnePoint Set Subgroup Subgroup.CompactifiedQuotient
  TauCeti TauCeti.AlgebraicGeometry TauCeti.Fuchsian TauCeti.ModularGroup TauCeti.RiemannSurface
  UpperHalfPlane
open scoped ContDiff Manifold MatrixGroups Pointwise TauCeti.ComplexManifold Topology

namespace PaperLib.ModularCurve

/-! ### 1. The $j$-projection on $X_0(N)$ -/

/-- The compactified modular curve $X_0(N)$ for level $N \in \mathbb{N}$. -/
abbrev X0 (N : ℕ) : Type :=
  ((Gamma0 N).map sl2zToPSL2R).CompactifiedQuotient

/-- The finite holomorphic covering map $j_{\Gamma_0(N)} : X_0(N) \to \widehat{\mathbb{C}}$
factoring through $X(1) \xrightarrow{\sim} \widehat{\mathbb{C}}$. -/
def jGamma0 (N : ℕ) [NeZero N] : FiniteHolomorphicMap (X0 N) (OnePoint ℂ) :=
  jFiniteHolomorphicMap.comp
    (compactifiedQuotientFiniteHolomorphicMap (Gamma0 N).map_sl2zToPSL2R_le_range_psl2zToPSL2R)

theorem coe_jGamma0 (N : ℕ) [NeZero N] :
    ⇑(jGamma0 N) =
      jSphere ∘ compactifiedQuotientMap (Gamma0 N).map_sl2zToPSL2R_le_range_psl2zToPSL2R := by
  simp [jGamma0, FiniteHolomorphicMap.coe_comp, coe_jFiniteHolomorphicMap]

@[simp]
theorem jGamma0_ofQuotient_mk (N : ℕ) [NeZero N] (z : ℍ) :
    jGamma0 N (.ofQuotient (Quotient.mk'' z)) = (ModularForm.j z : OnePoint ℂ) := by
  rw [coe_jGamma0, Function.comp_apply, compactifiedQuotientMap_ofQuotient,
    Quotient.mk''_eq_mk, TauCeti.Setoid.map_of_le_mk, jSphere_ofQuotient, ModularGroup.jQuotient_mk]

@[simp]
theorem jGamma0_ofCusp (N : ℕ) [NeZero N] (C : ((Gamma0 N).map sl2zToPSL2R).CuspOrbit) :
    jGamma0 N (.ofCusp C) = (∞ : OnePoint ℂ) := by
  rw [coe_jGamma0, Function.comp_apply, compactifiedQuotientMap_ofCusp, jSphere_ofCusp]

theorem jGamma0_eq_infty_iff (N : ℕ) [NeZero N] (x : X0 N) :
    jGamma0 N x = (∞ : OnePoint ℂ) ↔
      ∃ C : ((Gamma0 N).map sl2zToPSL2R).CuspOrbit, x = .ofCusp C := by
  cases x with
  | ofQuotient p =>
    induction p using Quotient.inductionOn with
    | h z => simp
  | ofCusp C => simp

@[simp]
theorem localMultiplicity_jGamma0 (N : ℕ) [NeZero N] (x : X0 N) :
    localMultiplicity (jGamma0 N) x =
      localMultiplicity
        (compactifiedQuotientMap (Gamma0 N).map_sl2zToPSL2R_le_range_psl2zToPSL2R) x := by
  let π := compactifiedQuotientFiniteHolomorphicMap
    (Gamma0 N).map_sl2zToPSL2R_le_range_psl2zToPSL2R
  have h1 : localMultiplicity jFiniteHolomorphicMap (π x) = 1 := by
    have hpos : 0 < localMultiplicity jFiniteHolomorphicMap (π x) :=
      localMultiplicity_pos _ _
    have hle : localMultiplicity jFiniteHolomorphicMap (π x) ≤
        RiemannSurface.degree jFiniteHolomorphicMap :=
      localMultiplicity_le_degree _ _
    have hdeg : RiemannSurface.degree jFiniteHolomorphicMap = 1 := by
      rw [show RiemannSurface.degree jFiniteHolomorphicMap = RiemannSurface.degree jSphere from
        congrArg RiemannSurface.degree coe_jFiniteHolomorphicMap, degree_jSphere]
    omega
  rw [jGamma0, localMultiplicity_comp]
  change localMultiplicity jFiniteHolomorphicMap (π x) * localMultiplicity π x = _
  rw [h1, one_mul, show (π : X0 N → psl2zToPSL2R.range.CompactifiedQuotient) =
    compactifiedQuotientMap (Gamma0 N).map_sl2zToPSL2R_le_range_psl2zToPSL2R from
      coe_compactifiedQuotientFiniteHolomorphicMap _]

theorem branchValues_jGamma0_subset (N : ℕ) [NeZero N] :
    ((jGamma0 N).branchValues : Set (OnePoint ℂ)) ⊆
      {((0 : ℂ) : OnePoint ℂ), ((1728 : ℂ) : OnePoint ℂ), (∞ : OnePoint ℂ)} := by
  intro y hy
  rw [jGamma0, FiniteHolomorphicMap.branchValues_comp] at hy
  have hjbr : jFiniteHolomorphicMap.branchValues = ∅ := by
    ext w
    simp only [Set.mem_empty_iff_false, iff_false, FiniteHolomorphicMap.mem_branchValues_iff]
    rintro ⟨u, -, hlt⟩
    have hle := localMultiplicity_le_degree jFiniteHolomorphicMap u
    have hdeg : RiemannSurface.degree jFiniteHolomorphicMap = 1 := by
      rw [show RiemannSurface.degree jFiniteHolomorphicMap = RiemannSurface.degree jSphere from
        congrArg RiemannSurface.degree coe_jFiniteHolomorphicMap, degree_jSphere]
    omega
  rw [hjbr, Set.union_empty] at hy
  rcases hy with ⟨u, hu, rfl⟩
  have hsub := TauCeti.Fuchsian.branchValues_subset_ellipticOrbits_union_cusps
    (Gamma0 N).map_sl2zToPSL2R_le_range_psl2zToPSL2R hu
  rw [coe_jFiniteHolomorphicMap]
  rcases hsub with ⟨q, hq, rfl⟩ | ⟨C, rfl⟩
  · rw [ellipticOrbits_psl2zToPSL2RRange] at hq
    rcases hq with rfl | rfl
    · left
      have h := jBiholomorph_ρ
      rw [coe_jBiholomorph] at h
      exact h
    · right; left
      have h := jBiholomorph_I
      rw [coe_jBiholomorph] at h
      exact h
  · right; right
    exact jSphere_ofCusp C

theorem degree_jGamma0 (N : ℕ) [NeZero N] :
    RiemannSurface.degree (jGamma0 N) = (Gamma0 N).index := by
  have hdeg : RiemannSurface.degree jFiniteHolomorphicMap = 1 := by
    rw [show RiemannSurface.degree jFiniteHolomorphicMap = RiemannSurface.degree jSphere from
      congrArg RiemannSurface.degree coe_jFiniteHolomorphicMap, degree_jSphere]
  rw [jGamma0, RiemannSurface.degree_comp, hdeg, one_mul,
    show RiemannSurface.degree (compactifiedQuotientFiniteHolomorphicMap
      (Gamma0 N).map_sl2zToPSL2R_le_range_psl2zToPSL2R) =
      RiemannSurface.degree (compactifiedQuotientMap
        (Gamma0 N).map_sl2zToPSL2R_le_range_psl2zToPSL2R) from
        congrArg RiemannSurface.degree (coe_compactifiedQuotientFiniteHolomorphicMap _),
    CongruenceSubgroup.degree_compactifiedQuotientMap_Gamma0]

/-! ### 2. Function field embedding, Fricke separation, and degree over $\mathbb{C}(j)$ -/

/-- The $\mathbb{C}$-algebra embedding $\mathbb{C}(j) \hookrightarrow \mathcal{M}(X_0(N))$
induced by pulling back rational functions on $\widehat{\mathbb{C}}$ along `jGamma0 N`. -/
def ratFuncHomX0 (N : ℕ) [NeZero N] : RatFunc ℂ →ₐ[ℂ] MeromorphicFunction (X0 N) :=
  (MeromorphicFunction.comap (jGamma0 N) (jGamma0 N).holomorphic
    (jGamma0 N).nonconstant).comp MeromorphicFunction.ratFuncEquiv.toAlgHom

theorem ratFuncHomX0_injective (N : ℕ) [NeZero N] : Function.Injective (ratFuncHomX0 N) :=
  (MeromorphicFunction.comap_injective _ _ _).comp
    MeromorphicFunction.ratFuncEquiv.injective

/-- Scoped $\mathbb{C}(j)$-algebra structure on $\mathcal{M}(X_0(N))$ induced by `jGamma0 N`. -/
scoped instance instAlgebraRatFuncMeromorphicFunctionX0 (N : ℕ) [NeZero N] :
    Algebra (RatFunc ℂ) (MeromorphicFunction (X0 N)) :=
  (ratFuncHomX0 N).toRingHom.toAlgebra

/-- Scoped scalar tower $\mathbb{C} \to \mathbb{C}(j) \to \mathcal{M}(X_0(N))$. -/
scoped instance instIsScalarTowerComplexRatFuncMeromorphicFunctionX0 (N : ℕ) [NeZero N] :
    IsScalarTower ℂ (RatFunc ℂ) (MeromorphicFunction (X0 N)) :=
  IsScalarTower.of_algebraMap_eq' (ratFuncHomX0 N).comp_algebraMap.symm

theorem algebraMap_ratFuncX0 (N : ℕ) [NeZero N] :
    algebraMap (RatFunc ℂ) (MeromorphicFunction (X0 N)) = (ratFuncHomX0 N).toRingHom := rfl

/-- The modular invariant $j$ viewed in $\mathcal{M}(X_0(N))$. -/
def jFuncX0 (N : ℕ) [NeZero N] : MeromorphicFunction (X0 N) :=
  MeromorphicFunction.comap (jGamma0 N) (jGamma0 N).holomorphic (jGamma0 N).nonconstant
    MeromorphicFunction.coordinate

@[simp]
theorem jFuncX0_apply (N : ℕ) [NeZero N] (x : X0 N) : jFuncX0 N x = jGamma0 N x := by
  simp [jFuncX0, MeromorphicFunction.comap_apply, MeromorphicFunction.coordinate_apply]

theorem jFuncX0_eq_algebraMap_X (N : ℕ) [NeZero N] :
    jFuncX0 N = algebraMap (RatFunc ℂ) (MeromorphicFunction (X0 N)) RatFunc.X := by
  simp [jFuncX0, algebraMap_ratFuncX0, ratFuncHomX0]

private lemma mapGL_mem_glPos (γ : SL(2, ℤ)) :
    Matrix.SpecialLinearGroup.mapGL ℝ γ ∈ Matrix.GLPos (Fin 2) ℝ := by
  rw [Matrix.mem_glpos, Matrix.GeneralLinearGroup.val_det_apply,
    Matrix.SpecialLinearGroup.mapGL_coe_matrix,
    ((Matrix.SpecialLinearGroup.map (algebraMap ℤ ℝ)) γ).prop]
  exact zero_lt_one

private lemma fricke_glPosToPSL2R_mapGL (γ : SL(2, ℤ)) :
    Matrix.GLPos.toPSL ⟨Matrix.SpecialLinearGroup.mapGL ℝ γ, mapGL_mem_glPos γ⟩ =
      sl2zToPSL2R γ :=
  eq_of_smul_eq_smul (α := ℍ) fun τ ↦ by rw [Matrix.GLPos.toPSL_smul, sl2zToPSL2R_smul]; rfl

private def frickePSL2R (N : ℕ) [NeZero N] : PSL(2, ℝ) :=
  Matrix.GLPos.toPSL ⟨frickeGL ℝ N, (Matrix.mem_glpos _).mpr val_det_frickeGL_pos⟩

private lemma frickePSL2R_smul (N : ℕ) [NeZero N] (τ : ℍ) :
    frickePSL2R N • τ = frickeGL ℝ N • τ :=
  Matrix.GLPos.toPSL_smul _ τ

private lemma frickePSL2R_sq (N : ℕ) [NeZero N] : frickePSL2R N ^ 2 = 1 := by
  refine eq_of_smul_eq_smul (α := ℍ) fun τ ↦ ?_
  rw [sq, mul_smul, frickePSL2R_smul, frickePSL2R_smul, ← mul_smul, ← sq, frickeGL_sq, one_smul]
  have h1 : (Matrix.GeneralLinearGroup.scalar (Fin 2)
      (Units.mk0 (-(N : ℝ)) (neg_ne_zero.mpr (NeZero.ne _))) : GL (Fin 2) ℝ) • τ =
      (1 : GL (Fin 2) ℝ) • τ := by
    refine smul_eq_smul_of_coe_eq_smul (c := -(N : ℝ)) ?_ τ
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.scalar_apply]
  rw [h1, one_smul]

private lemma frickePSL2R_inv (N : ℕ) [NeZero N] : (frickePSL2R N)⁻¹ = frickePSL2R N :=
  inv_eq_of_mul_eq_one_right (by simpa [sq] using frickePSL2R_sq N)

private lemma conjAct_frickePSL2R_smul_map_Gamma0 (N : ℕ) [NeZero N] :
    ConjAct.toConjAct (frickePSL2R N) • (Gamma0 N).map sl2zToPSL2R =
      (Gamma0 N).map sl2zToPSL2R := by
  have hmul (σ : ↥(Gamma0 N)) : frickePSL2R N * sl2zToPSL2R (σ : SL(2, ℤ)) =
      sl2zToPSL2R (frickeConjSL σ) * frickePSL2R N := by
    let w : GL(2, ℝ)⁺ := ⟨frickeGL ℝ N, (Matrix.mem_glpos _).mpr val_det_frickeGL_pos⟩
    have hpsl := congrArg (Matrix.GLPos.toPSL (n := Fin 2))
      (Subtype.ext (frickeGL_mul_mapGL ℝ σ) :
      w * ⟨Matrix.SpecialLinearGroup.mapGL ℝ (σ : SL(2, ℤ)), mapGL_mem_glPos _⟩ =
        ⟨Matrix.SpecialLinearGroup.mapGL ℝ (frickeConjSL σ), mapGL_mem_glPos _⟩ * w)
    rwa [map_mul, map_mul, fricke_glPosToPSL2R_mapGL, fricke_glPosToPSL2R_mapGL] at hpsl
  ext y
  simp only [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ConjAct.smul_def,
    ConjAct.ofConjAct_toConjAct, map_inv, inv_inv, Subgroup.mem_map]
  refine ⟨fun ⟨σ, hσ, hσy⟩ ↦ ⟨frickeConjSL ⟨σ, hσ⟩, frickeConjSL_mem_Gamma0 ⟨σ, hσ⟩, ?_⟩,
    fun ⟨σ, hσ, hy⟩ ↦ ⟨frickeConjSL ⟨σ, hσ⟩, frickeConjSL_mem_Gamma0 ⟨σ, hσ⟩, ?_⟩⟩
  · have h1 := hmul ⟨σ, hσ⟩; dsimp only at h1
    calc sl2zToPSL2R (frickeConjSL ⟨σ, hσ⟩)
        = (sl2zToPSL2R (frickeConjSL ⟨σ, hσ⟩) * frickePSL2R N) * (frickePSL2R N)⁻¹ := by group
      _ = frickePSL2R N * ((frickePSL2R N)⁻¹ * y * frickePSL2R N) * (frickePSL2R N)⁻¹ := by
          rw [← h1, hσy, mul_assoc]
      _ = (frickePSL2R N ^ 2) * y * (frickePSL2R N ^ 2) := by
          rw [frickePSL2R_inv]; simp [sq, mul_assoc]
      _ = y := by rw [frickePSL2R_sq, one_mul, mul_one]
  · subst hy
    have h1 := hmul ⟨σ, hσ⟩; dsimp only at h1
    rw [frickePSL2R_inv, h1, mul_assoc, ← sq, frickePSL2R_sq, mul_one]

private def frickeX0Biholomorph (N : ℕ) [NeZero N] : X0 N ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ X0 N :=
  conjBiholomorph (conjAct_frickePSL2R_smul_map_Gamma0 N)

/-- The Fricke-twisted modular function $j_N := j \circ W_N \in \mathcal{M}(X_0(N))$. -/
def jFrickeX0 (N : ℕ) [NeZero N] : MeromorphicFunction (X0 N) :=
  MeromorphicFunction.comapAlgEquiv (frickeX0Biholomorph N) (jFuncX0 N)

private lemma jFrickeX0_ofQuotient_mk (N : ℕ) [NeZero N] (z : ℍ) :
    jFrickeX0 N (.ofQuotient (Quotient.mk'' z)) =
      (ModularForm.j (frickePSL2R N • z) : OnePoint ℂ) := by
  rw [jFrickeX0, MeromorphicFunction.comapAlgEquiv_apply, jFuncX0_apply]
  change jGamma0 N (conjBiholomorph (conjAct_frickePSL2R_smul_map_Gamma0 N)
    (.ofQuotient (Quotient.mk'' z))) = _
  rw [coe_conjBiholomorph, compactifiedQuotientConj_ofQuotient, Quotient.mk''_eq_mk,
    quotientConjHomeomorph_mk, ← Quotient.mk''_eq_mk, jGamma0_ofQuotient_mk]

private lemma det_mapGL_real (γ : SL(2, ℤ)) :
    ((Matrix.SpecialLinearGroup.mapGL ℝ γ).det : ℝ) = 1 := by
  rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.SpecialLinearGroup.mapGL_coe_matrix,
    ((Matrix.SpecialLinearGroup.map (algebraMap ℤ ℝ)) γ).prop]

private lemma gl_mul_fricke_triple_det_pos (N : ℕ) [NeZero N] (γ₁ γ₂ σ : SL(2, ℤ)) :
    0 < ((Matrix.SpecialLinearGroup.mapGL ℝ γ₂)⁻¹ * (frickeGL ℝ N)⁻¹ *
      Matrix.SpecialLinearGroup.mapGL ℝ σ * frickeGL ℝ N *
      Matrix.SpecialLinearGroup.mapGL ℝ γ₁).val.det := by
  rw [← Matrix.GeneralLinearGroup.val_det_apply]
  simp only [map_mul, map_inv, Units.val_mul, Units.val_inv_eq_inv_val]
  rw [det_mapGL_real γ₂, det_mapGL_real σ, det_mapGL_real γ₁, val_det_frickeGL]
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  positivity

private lemma eq_one_or_neg_one_of_mem_center_det_one {g : GL (Fin 2) ℝ}
    (hg : g ∈ Subgroup.center (GL (Fin 2) ℝ)) (hdet : g.val.det = 1) :
    (g : Matrix (Fin 2) (Fin 2) ℝ) = 1 ∨ (g : Matrix (Fin 2) (Fin 2) ℝ) = -1 := by
  obtain ⟨c, hc⟩ := Matrix.GeneralLinearGroup.mem_center_iff_val_mem_range_scalar.mp hg
  have hcmat : (g : Matrix (Fin 2) (Fin 2) ℝ) = Matrix.scalar (Fin 2) c := hc.symm
  have hdet' : (c : ℝ) * (c : ℝ) = 1 := by
    rw [hcmat, Matrix.det_fin_two] at hdet
    simpa [Matrix.scalar_apply] using hdet
  rcases mul_self_eq_one_iff.mp hdet' with hc1 | hcn1
  · left; ext i j; fin_cases i <;> fin_cases j <;> simp [hcmat, Matrix.scalar_apply, hc1]
  · right; ext i j; fin_cases i <;> fin_cases j <;> simp [hcmat, Matrix.scalar_apply, hcn1]

private lemma sl2z_action_chain (N : ℕ) [NeZero N] (γ₁ γ₂ σ : SL(2, ℤ)) (z : ℍ)
    (h : σ • (frickePSL2R N • (γ₁ • z)) = frickePSL2R N • (γ₂ • z)) :
    ((Matrix.SpecialLinearGroup.mapGL ℝ γ₂)⁻¹ * (frickeGL ℝ N)⁻¹ *
      Matrix.SpecialLinearGroup.mapGL ℝ σ * frickeGL ℝ N *
      Matrix.SpecialLinearGroup.mapGL ℝ γ₁) • z = z := by
  have h1 (γ : SL(2, ℤ)) (w : ℍ) : Matrix.SpecialLinearGroup.mapGL ℝ γ • w = γ • w := rfl
  have hw (w : ℍ) : frickePSL2R N • w = frickeGL ℝ N • w := frickePSL2R_smul N w
  simp only [mul_smul, hw, h1] at h ⊢
  calc (Matrix.SpecialLinearGroup.mapGL ℝ γ₂)⁻¹ • (frickeGL ℝ N)⁻¹ •
        (σ • (frickeGL ℝ N • (γ₁ • z)))
      = (Matrix.SpecialLinearGroup.mapGL ℝ γ₂)⁻¹ • (frickeGL ℝ N)⁻¹ •
          (frickeGL ℝ N • (γ₂ • z)) := by rw [h]
    _ = (Matrix.SpecialLinearGroup.mapGL ℝ γ₂)⁻¹ • (γ₂ • z) := by rw [inv_smul_smul]
    _ = z := by rw [← h1 γ₂ z, inv_smul_smul]

theorem exists_unbranched_fiber_separated_X0 (N : ℕ) [NeZero N] :
    ∃ y₀ : OnePoint ℂ, y₀ ∉ (jGamma0 N).branchValues ∧
      ((jGamma0 N) ⁻¹' {y₀}).Pairwise fun x x' ↦
        ∃ g : MeromorphicFunction (X0 N), g x ≠ g x' := by
  classical
  let gTriple (γ₁ γ₂ σ : SL(2, ℤ)) : GL (Fin 2) ℝ :=
    (Matrix.SpecialLinearGroup.mapGL ℝ γ₂)⁻¹ * (frickeGL ℝ N)⁻¹ *
      Matrix.SpecialLinearGroup.mapGL ℝ σ * frickeGL ℝ N *
      Matrix.SpecialLinearGroup.mapGL ℝ γ₁
  let badTriple (γ₁ γ₂ σ : SL(2, ℤ)) : Set ℍ :=
    if gTriple γ₁ γ₂ σ ∈ Subgroup.center (GL (Fin 2) ℝ) then ∅
    else {z : ℍ | gTriple γ₁ γ₂ σ • z = z}
  have hbad_count (γ₁ γ₂ σ : SL(2, ℤ)) : (badTriple γ₁ γ₂ σ).Countable := by
    dsimp only [badTriple]
    split_ifs with hc
    · exact Set.countable_empty
    · refine Set.Subsingleton.countable fun z₁ hz₁ z₂ hz₂ ↦ ?_
      have hpos := gl_mul_fricke_triple_det_pos N γ₁ γ₂ σ
      have hell : (gTriple γ₁ γ₂ σ).IsElliptic :=
        UpperHalfPlane.isElliptic_of_exists_smul_eq_self hpos hc ⟨z₁, hz₁⟩
      rw [(UpperHalfPlane.gl_smul_eq_self_iff_eq_fixedPt hpos hell).mp hz₁,
        (UpperHalfPlane.gl_smul_eq_self_iff_eq_fixedPt hpos hell).mp hz₂]
  have hSL_count : Countable SL(2, ℤ) :=
    Function.Injective.countable
      (f := fun A : SL(2, ℤ) ↦ fun i j ↦ (A : Matrix (Fin 2) (Fin 2) ℤ) i j)
      fun A B h ↦ Subtype.ext (Matrix.ext fun i j ↦ congrFun (congrFun h i) j)
  let B : Set ℍ :=
    (⋃ γ : SL(2, ℤ), {γ • UpperHalfPlane.I}) ∪
      (⋃ γ : SL(2, ℤ), {γ • UpperHalfPlane.ρ}) ∪
      (⋃ p : SL(2, ℤ) × SL(2, ℤ) × SL(2, ℤ), badTriple p.1 p.2.1 p.2.2)
  have hB_count : B.Countable :=
    ((Set.countable_iUnion fun _ ↦ Set.countable_singleton _).union
      (Set.countable_iUnion fun _ ↦ Set.countable_singleton _)).union
      (Set.countable_iUnion fun p ↦ hbad_count p.1 p.2.1 p.2.2)
  have hre_count : ((fun z : ℍ ↦ (z : ℂ).re) '' B).Countable := hB_count.image _
  obtain ⟨t, ht⟩ : ((Set.univ : Set ℝ) \ ((fun z : ℍ ↦ (z : ℂ).re) '' B)).Nonempty :=
    Set.ne_empty_iff_nonempty.1 fun h ↦ by
      have hu : (Set.univ : Set ℝ) ⊆ (fun z : ℍ ↦ (z : ℂ).re) '' B := Set.sdiff_eq_empty.1 h
      exact Set.not_countable_univ (hre_count.mono hu)
  let z₀ : ℍ := ⟨t + Complex.I, by simp⟩
  have hz₀ : z₀ ∉ B := fun hz ↦ ht.2 ⟨z₀, hz, by simp [z₀]⟩
  refine ⟨(ModularForm.j z₀ : OnePoint ℂ), ?_, ?_⟩
  · intro hy
    rcases branchValues_jGamma0_subset N hy with hj0 | hj1728 | hjinf
    · have hjρ : ModularForm.j z₀ = ModularForm.j UpperHalfPlane.ρ :=
        OnePoint.coe_injective (by simpa using hj0)
      obtain ⟨γ, hγ⟩ := j_eq_j_iff.mp hjρ.symm
      exact hz₀ (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨γ, hγ.symm⟩)))
    · have hjI : ModularForm.j z₀ = ModularForm.j UpperHalfPlane.I :=
        OnePoint.coe_injective (by simpa using hj1728)
      obtain ⟨γ, hγ⟩ := j_eq_j_iff.mp hjI.symm
      exact hz₀ (Or.inl (Or.inl (Set.mem_iUnion.mpr ⟨γ, hγ.symm⟩)))
    · exact OnePoint.coe_ne_infty _ hjinf
  · intro x₁ hx₁ x₂ hx₂ hne
    refine ⟨jFrickeX0 N, fun heq ↦ hne ?_⟩
    cases x₁ with
    | ofCusp C =>
      exfalso
      rw [Set.mem_preimage, Set.mem_singleton_iff, jGamma0_ofCusp] at hx₁
      exact OnePoint.coe_ne_infty _ hx₁.symm
    | ofQuotient p₁ =>
      cases x₂ with
      | ofCusp C =>
        exfalso
        rw [Set.mem_preimage, Set.mem_singleton_iff, jGamma0_ofCusp] at hx₂
        exact OnePoint.coe_ne_infty _ hx₂.symm
      | ofQuotient p₂ =>
        induction p₁ using Quotient.inductionOn with
        | h z₁ =>
          induction p₂ using Quotient.inductionOn with
          | h z₂ =>
            rw [Set.mem_preimage, Set.mem_singleton_iff, jGamma0_ofQuotient_mk,
              OnePoint.coe_eq_coe] at hx₁ hx₂
            obtain ⟨γ₁, rfl⟩ := j_eq_j_iff.mp hx₁.symm
            obtain ⟨γ₂, rfl⟩ := j_eq_j_iff.mp hx₂.symm
            rw [jFrickeX0_ofQuotient_mk, jFrickeX0_ofQuotient_mk, OnePoint.coe_eq_coe] at heq
            obtain ⟨σ, hσ⟩ := j_eq_j_iff.mp heq
            have hfix : gTriple γ₁ γ₂ σ • z₀ = z₀ := sl2z_action_chain N γ₁ γ₂ σ z₀ hσ
            have hcenter : gTriple γ₁ γ₂ σ ∈ Subgroup.center (GL (Fin 2) ℝ) := by
              by_contra hnc
              have hmem : z₀ ∈ badTriple γ₁ γ₂ σ := by
                dsimp only [badTriple]
                rw [ite_eq_right_iff.mpr fun hc ↦ (hnc hc).elim]
                exact hfix
              exact hz₀ (Or.inr (Set.mem_iUnion.mpr ⟨(γ₁, γ₂, σ), hmem⟩))
            have hdet1 : (gTriple γ₁ γ₂ σ).val.det = 1 := by
              rw [← Matrix.GeneralLinearGroup.val_det_apply]
              simp only [gTriple, map_mul, map_inv, Units.val_mul, Units.val_inv_eq_inv_val]
              rw [det_mapGL_real γ₂, det_mapGL_real σ, det_mapGL_real γ₁, val_det_frickeGL]
              have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
              field_simp
            have hgl : frickeGL ℝ N * Matrix.SpecialLinearGroup.mapGL ℝ γ₂ *
                gTriple γ₁ γ₂ σ * (Matrix.SpecialLinearGroup.mapGL ℝ γ₁)⁻¹ =
                Matrix.SpecialLinearGroup.mapGL ℝ σ * frickeGL ℝ N := by
              dsimp only [gTriple]; group
            have hval := congrArg Units.val hgl
            simp only [Matrix.GeneralLinearGroup.coe_mul] at hval
            have hdvd : (N : ℤ) ∣ (γ₂ * γ₁⁻¹) 1 0 := by
              obtain ⟨s, hs, hm_sgn⟩ : ∃ s : ℤ, (s = 1 ∨ s = -1) ∧
                  ((gTriple γ₁ γ₂ σ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
                    (s : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
                rcases eq_one_or_neg_one_of_mem_center_det_one hcenter hdet1 with hpos | hneg
                · exact ⟨1, Or.inl rfl, by simpa using hpos⟩
                · exact ⟨-1, Or.inr rfl, by simpa using hneg⟩
              have hm : (Matrix.SpecialLinearGroup.mapGL ℝ σ : Matrix (Fin 2) (Fin 2) ℝ) *
                  (frickeGL ℝ N : Matrix (Fin 2) (Fin 2) ℝ) =
                  (s : ℝ) • ((frickeGL ℝ N : Matrix (Fin 2) (Fin 2) ℝ) *
                    (Matrix.SpecialLinearGroup.mapGL ℝ (γ₂ * γ₁⁻¹) :
                      Matrix (Fin 2) (Fin 2) ℝ)) := by
                rw [hm_sgn, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
                  Matrix.mul_assoc] at hval
                rw [← hval, map_mul, Matrix.GeneralLinearGroup.coe_mul, map_inv]
              have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) hm
              simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul,
                coe_frickeGL, Matrix.SpecialLinearGroup.mapGL_coe_matrix,
                Matrix.SpecialLinearGroup.map_apply_coe, Matrix.map_apply, eq_intCast,
                Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h00
              have hz : ((σ 0 1 * (N : ℤ) : ℤ) : ℝ) = ((-(s * (γ₂ * γ₁⁻¹) 1 0) : ℤ) : ℝ) := by
                push_cast; linarith
              have hz' := Int.cast_injective hz
              rcases hs with rfl | rfl
              · exact ⟨-(σ 0 1), by linarith⟩
              · exact ⟨σ 0 1, by linarith⟩
            have hmem : γ₂ * γ₁⁻¹ ∈ Gamma0 N := (mem_Gamma0_iff_dvd).mpr hdvd
            have hmem' : γ₁ * γ₂⁻¹ ∈ Gamma0 N := by
              have hi := (Gamma0 N).inv_mem hmem
              simpa [mul_inv_rev] using hi
            apply congrArg CompactifiedQuotient.ofQuotient
            apply Quotient.sound
            change orbitRel ((Gamma0 N).map sl2zToPSL2R) ℍ (γ₁ • z₀) (γ₂ • z₀)
            rw [orbitRel_apply]
            refine ⟨⟨sl2zToPSL2R (γ₁ * γ₂⁻¹), Subgroup.mem_map.mpr ⟨_, hmem', rfl⟩⟩, ?_⟩
            change sl2zToPSL2R (γ₁ * γ₂⁻¹) • (γ₂ • z₀) = γ₁ • z₀
            rw [sl2zToPSL2R_smul, ← mul_smul, inv_mul_cancel_right]

/-- Degree of the function field extension $\mathcal{M}(X_0(N)) / \mathbb{C}(j)$. -/
theorem finrank_ratFunc_meromorphicFunction_X0 (N : ℕ) [NeZero N] :
    Module.finrank (RatFunc ℂ) (MeromorphicFunction (X0 N)) = (Gamma0 N).index := by
  obtain ⟨y₀, hy₀, hsep⟩ := exists_unbranched_fiber_separated_X0 N
  rw [MeromorphicFunction.finrank_ratFunc_eq_degree_of_pairwise_separated_fiber
    (jGamma0 N) (algebraMap_ratFuncX0 N) hy₀ hsep, degree_jGamma0]

/-- Scoped finite-dimensionality of $\mathcal{M}(X_0(N))$ over $\mathbb{C}(j)$. -/
scoped instance instFiniteDimensionalRatFuncMeromorphicFunctionX0 (N : ℕ) [NeZero N] :
    FiniteDimensional (RatFunc ℂ) (MeromorphicFunction (X0 N)) := by
  refine Module.finite_of_finrank_pos ?_
  rw [finrank_ratFunc_meromorphicFunction_X0]
  exact Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero

/-- Scoped separability of $\mathcal{M}(X_0(N))$ over $\mathbb{C}(j)$. -/
scoped instance instIsSeparableRatFuncMeromorphicFunctionX0 (N : ℕ) [NeZero N] :
    Algebra.IsSeparable (RatFunc ℂ) (MeromorphicFunction (X0 N)) := by
  have : Algebra.IsAlgebraic (RatFunc ℂ) (MeromorphicFunction (X0 N)) :=
    ⟨fun g ↦ (MeromorphicFunction.isIntegral_ratFunc (jGamma0 N) g
      (algebraMap_ratFuncX0 N)).isAlgebraic⟩
  infer_instance

theorem isFunctionField_X0 (N : ℕ) [NeZero N] :
    IsFunctionField ℂ (MeromorphicFunction (X0 N)) :=
  IsFunctionField.finite_extension (IsFunctionField.ratFunc ℂ)

theorem isIntegrallyClosedIn_X0 (N : ℕ) :
    IsIntegrallyClosedIn ℂ (MeromorphicFunction (X0 N)) :=
  isIntegrallyClosedIn_of_isAlgClosed

/-! ### 3. Places, valuations, ramification, genus, and canonical differential on $X_0(N)$ -/

/-- Canonical map sending a point of $\widehat{\mathbb{C}}$ to a place of $\mathbb{C}(t)$. -/
@[expose]
def spherePlace (y : OnePoint ℂ) : TauCeti.Place ℂ (RatFunc ℂ) :=
  Option.elim y (TauCeti.Place.infty ℂ)
    fun a ↦ TauCeti.Place.adicOfIrreducible (Polynomial.irreducible_X_sub_C a)

@[simp]
theorem spherePlace_infty : spherePlace (∞ : OnePoint ℂ) = TauCeti.Place.infty ℂ := rfl

@[simp]
theorem spherePlace_coe (a : ℂ) :
    spherePlace (a : OnePoint ℂ) =
      TauCeti.Place.adicOfIrreducible (Polynomial.irreducible_X_sub_C a) := rfl

theorem spherePlace_injective : Function.Injective spherePlace := by
  intro y₁ y₂ h
  cases y₁ with
  | infty =>
    cases y₂ with
    | infty => rfl
    | coe b => exact (TauCeti.Place.adicOfIrreducible_ne_infty _ h.symm).elim
  | coe a =>
    cases y₂ with
    | infty => exact (TauCeti.Place.adicOfIrreducible_ne_infty _ h).elim
    | coe b =>
      congr 1
      exact TauCeti.Place.adicOfIrreducible_X_sub_C_injective h

theorem spherePlace_surjective : Function.Surjective spherePlace := by
  intro P
  rcases TauCeti.Place.eq_infty_or_exists_eq_adicOfIrreducible P with rfl | ⟨q, hq, rfl⟩
  · exact ⟨∞, rfl⟩
  · obtain ⟨a, ha⟩ := IsAlgClosed.exists_root q (by
      have := hq.natDegree_pos
      rw [Polynomial.degree_eq_natDegree hq.ne_zero]
      exact_mod_cast this.ne')
    refine ⟨(a : OnePoint ℂ), ?_⟩
    rw [spherePlace_coe, TauCeti.Place.adicOfIrreducible_eq_adicOfIrreducible_iff]
    exact (Polynomial.irreducible_X_sub_C a).associated_of_dvd hq
      (Polynomial.dvd_iff_isRoot.mpr ha)

/-- Canonical equivalence
$\widehat{\mathbb{C}} \simeq \mathrm{Place}(\mathbb{C}(t) / \mathbb{C})$. -/
def spherePlaceEquiv : OnePoint ℂ ≃ TauCeti.Place ℂ (RatFunc ℂ) :=
  Equiv.ofBijective spherePlace ⟨spherePlace_injective, spherePlace_surjective⟩

@[simp]
theorem spherePlaceEquiv_apply (y : OnePoint ℂ) : spherePlaceEquiv y = spherePlace y := by
  rfl

private lemma order_ratFunc_X_sub_C (a : ℂ) :
    MeromorphicFunction.order (a : OnePoint ℂ)
        (MeromorphicFunction.ratFuncEquiv (RatFunc.X - RatFunc.C a)) = (1 : WithTop ℤ) := by
  rw [map_sub, MeromorphicFunction.ratFuncEquiv_X,
    show RatFunc.C a = algebraMap ℂ (RatFunc ℂ) a from rfl, AlgEquiv.commutes,
    MeromorphicFunction.order_apply, TauCeti.RiemannSurface.meromorphicOrderAt_def,
    OnePoint.chartAt_coe]
  have hev : (MeromorphicFunction.coordinate -
      algebraMap ℂ (MeromorphicFunction (OnePoint ℂ)) a).finitePart ∘
        (affineChart.symm : ℂ → OnePoint ℂ) =ᶠ[𝓝[≠] a] fun w : ℂ ↦ w - a := by
    have hev0 := MeromorphicFunction.finitePart_add_eventuallyEq MeromorphicFunction.coordinate
      (-algebraMap ℂ (MeromorphicFunction (OnePoint ℂ)) a) (a : OnePoint ℂ)
    have hevneg := MeromorphicFunction.finitePart_neg_eventuallyEq
      (algebraMap ℂ (MeromorphicFunction (OnePoint ℂ)) a) (a : OnePoint ℂ)
    have hpt : (MeromorphicFunction.coordinate -
        algebraMap ℂ (MeromorphicFunction (OnePoint ℂ)) a).finitePart =ᶠ[𝓝[≠] (a : OnePoint ℂ)]
        fun z ↦ OnePoint.affineChart z - a := by
      filter_upwards [hev0, hevneg] with z hz1 hz2
      rw [sub_eq_add_neg, hz1, Pi.add_apply, hz2, Pi.neg_apply,
        MeromorphicFunction.finitePart_coordinate, MeromorphicFunction.finitePart_algebraMap,
        sub_eq_add_neg]
    have hchart : (affineChart.symm : ℂ → OnePoint ℂ) = ((↑) : ℂ → OnePoint ℂ) :=
      funext OnePoint.affineChart_symm_apply
    rw [hchart]
    filter_upwards [hpt.filter_mono (TauCeti.OnePoint.tendsto_coe_nhdsNE a)] with w hw
    simpa [Function.comp_apply, OnePoint.affineChart_coe] using hw
  rw [OnePoint.affineChart_coe, _root_.meromorphicOrderAt_congr hev,
    _root_.meromorphicOrderAt_id_sub_const]

private lemma order_eq_of_unit_mul_unif {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) 1 X] [ConnectedSpace X] [CompactSpace X] (x : X)
    {t : MeromorphicFunction X} (ht0 : t ≠ 0) {u : MeromorphicFunction X} (hu0 : u ≠ 0)
    (hu_ord : MeromorphicFunction.order x u = 0) (n : ℤ) :
    MeromorphicFunction.order x (t ^ n * u) = ↑n * MeromorphicFunction.order x t := by
  let ut : (MeromorphicFunction X)ˣ := Units.mk0 t ht0
  let uu : (MeromorphicFunction X)ˣ := Units.mk0 u hu0
  have h1 : (MeromorphicFunction.orderSystem X).ord x (Additive.ofMul (ut ^ n * uu)) =
      n * (MeromorphicFunction.orderSystem X).ord x (Additive.ofMul ut) +
        (MeromorphicFunction.orderSystem X).ord x (Additive.ofMul uu) := by
    rw [ofMul_mul, map_add, ofMul_zpow, map_zsmul, smul_eq_mul]
  have hu_sys : (MeromorphicFunction.orderSystem X).ord x (Additive.ofMul uu) = 0 := by
    rw [← WithTop.coe_inj, MeromorphicFunction.coe_ord_orderSystem]
    exact hu_ord
  rw [hu_sys, add_zero] at h1
  have hlhs : ((MeromorphicFunction.orderSystem X).ord x (Additive.ofMul (ut ^ n * uu)) :
      WithTop ℤ) = MeromorphicFunction.order x (t ^ n * u) := by
    rw [MeromorphicFunction.coe_ord_orderSystem]
    simp [ut, uu]
  have hrhs : ((n * (MeromorphicFunction.orderSystem X).ord x (Additive.ofMul ut) : ℤ) :
      WithTop ℤ) = ↑n * MeromorphicFunction.order x t := by
    rw [WithTop.coe_mul, MeromorphicFunction.coe_ord_orderSystem]
    simp [ut]
  rw [← hlhs, h1, hrhs]

private lemma order_unit_eq_zero {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) 1 X] [ConnectedSpace X] (x : X)
    (P : TauCeti.Place ℂ (MeromorphicFunction X))
    (hint : ∀ f : MeromorphicFunction X, f ∈ P.integers ↔ f x ≠ (∞ : OnePoint ℂ))
    (v : P.integersˣ) :
    MeromorphicFunction.order x (v : MeromorphicFunction X) = 0 := by
  have hv_ne : (v : MeromorphicFunction X) ≠ 0 := fun h ↦ Units.ne_zero v (Subtype.ext h)
  have h1 : (0 : WithTop ℤ) ≤ MeromorphicFunction.order x (v : MeromorphicFunction X) := by
    rw [MeromorphicFunction.order_nonneg_iff, ← hint]; exact v.val.property
  have h2 : (0 : WithTop ℤ) ≤
      MeromorphicFunction.order x ((v⁻¹ : P.integersˣ) : MeromorphicFunction X) := by
    rw [MeromorphicFunction.order_nonneg_iff, ← hint]; exact (v⁻¹).val.property
  have hinv : ((v⁻¹ : P.integersˣ) : MeromorphicFunction X) = (v : MeromorphicFunction X)⁻¹ :=
    eq_inv_of_mul_eq_one_right (by exact_mod_cast v.mul_inv)
  rw [hinv, AddValuation.map_inv] at h2
  have hnt := ((MeromorphicFunction.order x).ne_top_iff).mpr hv_ne
  cases ho : MeromorphicFunction.order x (v : MeromorphicFunction X) with
  | top => exact (hnt ho).elim
  | coe z =>
    rw [ho] at h1 h2
    have hz1 : 0 ≤ z := WithTop.coe_nonneg.mp h1
    have hz2 : 0 ≤ -z := by
      rw [← WithTop.LinearOrderedAddCommGroup.coe_neg, WithTop.coe_nonneg] at h2; exact h2
    rw [show z = 0 by omega]; rfl

private def sphereValuationSubring (y : OnePoint ℂ) : ValuationSubring (RatFunc ℂ) where
  toSubring :=
    { carrier := { r : RatFunc ℂ | MeromorphicFunction.ratFuncEquiv r y ≠ (∞ : OnePoint ℂ) }
      zero_mem' := by simp
      one_mem' := by simp
      add_mem' := fun {a b} ha hb ↦ by
        simp only [Set.mem_ofPred_eq, map_add] at ha hb ⊢
        rw [MeromorphicFunction.add_apply ha hb]
        exact OnePoint.coe_ne_infty _
      neg_mem' := fun {a} ha ↦ by
        simp only [Set.mem_ofPred_eq, map_neg] at ha ⊢
        rw [MeromorphicFunction.neg_apply ha]
        exact OnePoint.coe_ne_infty _
      mul_mem' := fun {a b} ha hb ↦ by
        simp only [Set.mem_ofPred_eq, map_mul] at ha hb ⊢
        rw [MeromorphicFunction.mul_apply ha hb]
        exact OnePoint.coe_ne_infty _ }
  mem_or_inv_mem' := fun r ↦ by
    by_cases hr : MeromorphicFunction.ratFuncEquiv r y = (∞ : OnePoint ℂ)
    · right
      change MeromorphicFunction.ratFuncEquiv r⁻¹ y ≠ (∞ : OnePoint ℂ)
      rw [map_inv₀, MeromorphicFunction.inv_apply_of_eq_infty hr]
      exact OnePoint.coe_ne_infty _
    · left
      exact hr

private lemma not_mem_sphereValuationSubring_inv_coe (a : ℂ) :
    (RatFunc.X - RatFunc.C a : RatFunc ℂ)⁻¹ ∉ sphereValuationSubring (a : OnePoint ℂ) := by
  intro hxu
  change MeromorphicFunction.ratFuncEquiv (RatFunc.X - RatFunc.C a)⁻¹ (a : OnePoint ℂ) ≠
    (∞ : OnePoint ℂ) at hxu
  have hinv : MeromorphicFunction.order (a : OnePoint ℂ)
      (MeromorphicFunction.ratFuncEquiv (RatFunc.X - RatFunc.C a)⁻¹) < 0 := by
    rw [map_inv₀, AddValuation.map_inv, order_ratFunc_X_sub_C a, ← WithTop.coe_one,
      ← WithTop.LinearOrderedAddCommGroup.coe_neg, WithTop.coe_lt_zero]
    norm_num
  exact hxu (MeromorphicFunction.order_neg_iff.mp hinv)

private lemma not_mem_sphereValuationSubring_X_infty :
    (RatFunc.X : RatFunc ℂ) ∉ sphereValuationSubring (∞ : OnePoint ℂ) := by
  intro hx
  change MeromorphicFunction.ratFuncEquiv RatFunc.X (∞ : OnePoint ℂ) ≠ (∞ : OnePoint ℂ) at hx
  rw [MeromorphicFunction.ratFuncEquiv_X, MeromorphicFunction.coordinate_apply] at hx
  exact hx rfl

private lemma spherePlace_integers_eq (y : OnePoint ℂ) :
    (spherePlace y).integers = sphereValuationSubring y := by
  have hk : ∀ c : ℂ, algebraMap ℂ (RatFunc ℂ) c ∈ sphereValuationSubring y := fun c ↦ by
    change MeromorphicFunction.ratFuncEquiv (algebraMap ℂ (RatFunc ℂ) c) y ≠ (∞ : OnePoint ℂ)
    rw [AlgEquiv.commutes, MeromorphicFunction.coe_algebraMap]
    exact OnePoint.coe_ne_infty _
  have hA : sphereValuationSubring y ≠ ⊤ := by
    intro htop
    cases y with
    | infty => exact not_mem_sphereValuationSubring_X_infty (htop.symm ▸ trivial)
    | coe a => exact not_mem_sphereValuationSubring_inv_coe a (htop.symm ▸ trivial)
  let Q := TauCeti.Place.ofValuationSubring (IsFunctionField.ratFunc ℂ) hk hA
  have hQA : Q.integers = sphereValuationSubring y :=
    TauCeti.Place.integers_ofValuationSubring _ hk hA
  have hQeq : Q = spherePlace y := by
    cases y with
    | infty =>
      rw [spherePlace_infty, ← TauCeti.Place.X_notMem_integers_iff_eq_infty, hQA]
      exact not_mem_sphereValuationSubring_X_infty
    | coe a =>
      rw [spherePlace_coe, ← TauCeti.Place.ord_X_sub_C_pos_iff]
      have hnotmem : (RatFunc.X - RatFunc.C a : RatFunc ℂ)⁻¹ ∉ Q.integers := by
        rw [hQA]
        exact not_mem_sphereValuationSubring_inv_coe a
      rw [TauCeti.Place.mem_integers_iff_ord_nonneg, TauCeti.Place.ord_inv] at hnotmem
      omega
  rw [← hQeq, hQA]

theorem mem_integers_spherePlace_iff (y : OnePoint ℂ) (r : RatFunc ℂ) :
    r ∈ (spherePlace y).integers ↔ MeromorphicFunction.ratFuncEquiv r y ≠ (∞ : OnePoint ℂ) := by
  rw [spherePlace_integers_eq]
  rfl

theorem ord_spherePlace_eq_order (y : OnePoint ℂ) {r : RatFunc ℂ} (hr : r ≠ 0) :
    ((spherePlace y).ord r : WithTop ℤ) =
      MeromorphicFunction.order y (MeromorphicFunction.ratFuncEquiv r) := by
  have hunif : ∃ t : RatFunc ℂ, (spherePlace y).ord t = 1 ∧
      MeromorphicFunction.order y (MeromorphicFunction.ratFuncEquiv t) = (1 : WithTop ℤ) := by
    cases y with
    | infty =>
      refine ⟨(RatFunc.X : RatFunc ℂ)⁻¹, TauCeti.Place.ord_infty_inv_X, ?_⟩
      rw [map_inv₀, AddValuation.map_inv, MeromorphicFunction.ratFuncEquiv_X,
        MeromorphicFunction.order_coordinate_infty]
      rfl
    | coe a =>
      exact ⟨RatFunc.X - RatFunc.C a, TauCeti.Place.ord_adicOfIrreducible_X_sub_C_self a,
        order_ratFunc_X_sub_C a⟩
  obtain ⟨t, ht1, ht2⟩ := hunif
  have ht0 : t ≠ 0 := by intro hz; rw [hz, TauCeti.Place.ord_zero] at ht1; omega
  obtain ⟨u, hu⟩ := TauCeti.Place.exists_eq_zpow_mul_unit (spherePlace y)
    ((TauCeti.Place.isUniformizer_iff_ord_eq_one _).mpr ht1) hr
  have hu_ne : (u : RatFunc ℂ) ≠ 0 := fun h ↦ Units.ne_zero u (Subtype.ext h)
  have hu0 : MeromorphicFunction.order y (MeromorphicFunction.ratFuncEquiv (u : RatFunc ℂ)) =
      0 := by
    have h1 : (0 : WithTop ℤ) ≤
        MeromorphicFunction.order y (MeromorphicFunction.ratFuncEquiv (u : RatFunc ℂ)) := by
      rw [MeromorphicFunction.order_nonneg_iff,
        ← mem_integers_spherePlace_iff]; exact u.val.property
    have h2 : (0 : WithTop ℤ) ≤
        MeromorphicFunction.order y
          (MeromorphicFunction.ratFuncEquiv ((u⁻¹ : (spherePlace y).integersˣ) : RatFunc ℂ)) := by
      rw [MeromorphicFunction.order_nonneg_iff,
        ← mem_integers_spherePlace_iff]; exact (u⁻¹).val.property
    have hinv : ((u⁻¹ : (spherePlace y).integersˣ) : RatFunc ℂ) = (u : RatFunc ℂ)⁻¹ :=
      eq_inv_of_mul_eq_one_right (by exact_mod_cast u.mul_inv)
    rw [hinv, map_inv₀, AddValuation.map_inv] at h2
    have hnt := ((MeromorphicFunction.order y).ne_top_iff).mpr
      ((map_ne_zero MeromorphicFunction.ratFuncEquiv).mpr hu_ne)
    cases ho : MeromorphicFunction.order y (MeromorphicFunction.ratFuncEquiv (u : RatFunc ℂ)) with
    | top => exact (hnt ho).elim
    | coe z =>
      rw [ho] at h1 h2
      have hz1 : 0 ≤ z := WithTop.coe_nonneg.mp h1
      have hz2 : 0 ≤ -z := by
        rw [← WithTop.LinearOrderedAddCommGroup.coe_neg, WithTop.coe_nonneg] at h2; exact h2
      have hz0 : z = 0 := by omega
      rw [hz0]; rfl
  have hmul := order_eq_of_unit_mul_unif y
    ((map_ne_zero MeromorphicFunction.ratFuncEquiv).mpr ht0)
    ((map_ne_zero MeromorphicFunction.ratFuncEquiv).mpr hu_ne) hu0 ((spherePlace y).ord r)
  conv_rhs => rw [hu, map_mul, map_zpow₀]
  rw [hmul, ht2, mul_one]

private def regularSubringAt (N : ℕ) (x : X0 N) :
    ValuationSubring (MeromorphicFunction (X0 N)) where
  toSubring :=
    { carrier := { f : MeromorphicFunction (X0 N) | f x ≠ (∞ : OnePoint ℂ) }
      zero_mem' := by simp
      one_mem' := by simp
      add_mem' := fun {a b} ha hb ↦ by
        simp only [Set.mem_ofPred_eq] at ha hb ⊢
        rw [MeromorphicFunction.add_apply ha hb]
        exact OnePoint.coe_ne_infty _
      neg_mem' := fun {a} ha ↦ by
        simp only [Set.mem_ofPred_eq] at ha ⊢
        rw [MeromorphicFunction.neg_apply ha]
        exact OnePoint.coe_ne_infty _
      mul_mem' := fun {a b} ha hb ↦ by
        simp only [Set.mem_ofPred_eq] at ha hb ⊢
        rw [MeromorphicFunction.mul_apply ha hb]
        exact OnePoint.coe_ne_infty _ }
  mem_or_inv_mem' := fun f ↦ by
    by_cases hf : f x = (∞ : OnePoint ℂ)
    · right
      change f⁻¹ x ≠ (∞ : OnePoint ℂ)
      rw [MeromorphicFunction.inv_apply_of_eq_infty hf]
      exact OnePoint.coe_ne_infty _
    · left; exact hf

private lemma regularSubringAt_hk (N : ℕ) (x : X0 N) (c : ℂ) :
    algebraMap ℂ (MeromorphicFunction (X0 N)) c ∈ regularSubringAt N x := by
  change (algebraMap ℂ (MeromorphicFunction (X0 N)) c) x ≠ (∞ : OnePoint ℂ)
  rw [MeromorphicFunction.coe_algebraMap]
  exact OnePoint.coe_ne_infty _

private lemma regularSubringAt_ne_top (N : ℕ) [NeZero N] (x : X0 N) :
    regularSubringAt N x ≠ ⊤ := by
  intro htop
  obtain ⟨u, hu, hu0⟩ := MeromorphicFunction.exists_ne_zero_apply_eq_zero (jGamma0 N x)
  let g := MeromorphicFunction.comap (jGamma0 N) (jGamma0 N).holomorphic
    (jGamma0 N).nonconstant u
  have hg0 : g ≠ 0 := fun h ↦ hu (MeromorphicFunction.comap_injective (jGamma0 N)
    (jGamma0 N).holomorphic (jGamma0 N).nonconstant (by simpa [g] using h))
  have hgx : g x = ((0 : ℂ) : OnePoint ℂ) := by rw [MeromorphicFunction.comap_apply, hu0]
  have hord : (0 : WithTop ℤ) < MeromorphicFunction.order x g :=
    MeromorphicFunction.order_pos_iff.mpr hgx
  have hinv : MeromorphicFunction.order x g⁻¹ < 0 := by
    rw [AddValuation.map_inv]
    have hnt := ((MeromorphicFunction.order x).ne_top_iff).mpr hg0
    cases ho : MeromorphicFunction.order x g with
    | top => exact (hnt ho).elim
    | coe k =>
      rw [ho] at hord
      have hkpos : 0 < k := WithTop.coe_pos.mp hord
      rw [← WithTop.LinearOrderedAddCommGroup.coe_neg, WithTop.coe_lt_zero]
      omega
  have hmem : g⁻¹ ∈ regularSubringAt N x := by rw [htop]; trivial
  exact (hmem : g⁻¹ x ≠ (∞ : OnePoint ℂ)) (MeromorphicFunction.order_neg_iff.mp hinv)

/-- The algebraic place of $\mathcal{M}(X_0(N)) / \mathbb{C}$ attached to a point $x \in X_0(N)$. -/
def placeOfPointX0 (N : ℕ) [NeZero N] (x : X0 N) :
    TauCeti.Place ℂ (MeromorphicFunction (X0 N)) :=
  TauCeti.Place.ofValuationSubring (isFunctionField_X0 N)
    (regularSubringAt_hk N x) (regularSubringAt_ne_top N x)

theorem integers_placeOfPointX0 (N : ℕ) [NeZero N] (x : X0 N) (f : MeromorphicFunction (X0 N)) :
    f ∈ (placeOfPointX0 N x).integers ↔ f x ≠ (∞ : OnePoint ℂ) := by
  have h := TauCeti.Place.integers_ofValuationSubring (isFunctionField_X0 N)
    (regularSubringAt_hk N x) (regularSubringAt_ne_top N x)
  change f ∈ (TauCeti.Place.ofValuationSubring (isFunctionField_X0 N)
    (regularSubringAt_hk N x) (regularSubringAt_ne_top N x)).integers ↔ _
  rw [h]
  rfl

theorem placeOfPointX0_restrict_eq (N : ℕ) [NeZero N] (x : X0 N) :
    (placeOfPointX0 N x).restrict ℂ (RatFunc ℂ) = spherePlace (jGamma0 N x) := by
  apply TauCeti.Place.integers_injective
  ext r
  rw [TauCeti.Place.mem_integers_restrict_iff, integers_placeOfPointX0,
    mem_integers_spherePlace_iff, algebraMap_ratFuncX0]
  change (ratFuncHomX0 N r) x ≠ (∞ : OnePoint ℂ) ↔ _
  rw [ratFuncHomX0, AlgHom.comp_apply, AlgEquiv.toAlgHom_apply, MeromorphicFunction.comap_apply]

private lemma order_uniformizer_eq_nat (N : ℕ) [NeZero N] (x : X0 N)
    {P : TauCeti.Place ℂ (MeromorphicFunction (X0 N))}
    (hP : P = placeOfPointX0 N x) {t : MeromorphicFunction (X0 N)}
    (ht : P.valuation.IsUniformizer t) :
    ∃ k : ℕ, 1 ≤ k ∧ MeromorphicFunction.order x t = (k : WithTop ℤ) := by
  have ht1 : P.ord t = 1 := (TauCeti.Place.isUniformizer_iff_ord_eq_one P).mp ht
  have ht0 : t ≠ 0 := by intro hz; rw [hz, TauCeti.Place.ord_zero] at ht1; omega
  have htinv : t⁻¹ ∉ P.integers := by
    rw [TauCeti.Place.mem_integers_iff_ord_nonneg, TauCeti.Place.ord_inv, ht1]; omega
  have htinv_inf : t⁻¹ x = (∞ : OnePoint ℂ) := by
    by_contra hne
    exact htinv ((hP ▸ integers_placeOfPointX0 N x t⁻¹).mpr hne)
  have htpos : (0 : WithTop ℤ) < MeromorphicFunction.order x t := by
    have hlt := MeromorphicFunction.order_neg_iff.mpr htinv_inf
    rw [AddValuation.map_inv] at hlt
    have hnt := ((MeromorphicFunction.order x).ne_top_iff).mpr ht0
    cases ho : MeromorphicFunction.order x t with
    | top => exact (hnt ho).elim
    | coe k =>
      rw [ho, ← WithTop.LinearOrderedAddCommGroup.coe_neg, WithTop.coe_lt_zero] at hlt
      exact WithTop.coe_pos.mpr (by omega)
  have hnt := ((MeromorphicFunction.order x).ne_top_iff).mpr ht0
  cases ho : MeromorphicFunction.order x t with
  | top => exact (hnt ho).elim
  | coe z =>
    rw [ho, WithTop.coe_pos] at htpos
    exact ⟨z.toNat, by omega, congrArg ((↑) : ℤ → WithTop ℤ)
      (Int.toNat_of_nonneg htpos.le).symm⟩

private lemma order_algebraMap_unif_mul (N : ℕ) [NeZero N] (x : X0 N)
    {P : TauCeti.Place ℂ (MeromorphicFunction (X0 N))}
    (hP : P = placeOfPointX0 N x) {t : MeromorphicFunction (X0 N)}
    (ht : P.valuation.IsUniformizer t) {k : ℕ}
    (hk : MeromorphicFunction.order x t = (k : WithTop ℤ)) :
    (P.ord (algebraMap (RatFunc ℂ) (MeromorphicFunction (X0 N))
      (TauCeti.Place.exists_isUniformizer (spherePlace (jGamma0 N x))).choose) : ℤ) * (k : ℤ) =
      (localMultiplicity (jGamma0 N) x : ℤ) := by
  let y := jGamma0 N x
  let u := (TauCeti.Place.exists_isUniformizer (spherePlace y)).choose
  have hu : (spherePlace y).valuation.IsUniformizer u :=
    (TauCeti.Place.exists_isUniformizer (spherePlace y)).choose_spec
  have hu1 : (spherePlace y).ord u = 1 :=
    (TauCeti.Place.isUniformizer_iff_ord_eq_one (spherePlace y)).mp hu
  have hu0 : u ≠ 0 := by intro hz; rw [hz, TauCeti.Place.ord_zero] at hu1; omega
  have ht1 : P.ord t = 1 := (TauCeti.Place.isUniformizer_iff_ord_eq_one P).mp ht
  have ht0 : t ≠ 0 := by intro hz; rw [hz, TauCeti.Place.ord_zero] at ht1; omega
  let g : MeromorphicFunction (X0 N) := algebraMap (RatFunc ℂ) (MeromorphicFunction (X0 N)) u
  have hg0 : g ≠ 0 := by
    rw [show g = ratFuncHomX0 N u from rfl]
    exact fun h ↦ hu0 (ratFuncHomX0_injective N (h.trans (map_zero _).symm))
  obtain ⟨v, hv⟩ := TauCeti.Place.exists_eq_zpow_mul_unit P ht hg0
  have hv_ne : (v : MeromorphicFunction (X0 N)) ≠ 0 := fun h ↦ Units.ne_zero v (Subtype.ext h)
  have hv0 := order_unit_eq_zero x P (fun f ↦ hP ▸ integers_placeOfPointX0 N x f) v
  have hord_alg : MeromorphicFunction.order x g =
      (((P.ord g : ℤ) * (k : ℤ) : ℤ) : WithTop ℤ) := by
    have hmul := order_eq_of_unit_mul_unif x ht0 hv_ne hv0 (P.ord g)
    conv_lhs => rw [hv]
    rw [hmul, hk]
    push_cast
    rfl
  have hord_an : MeromorphicFunction.order x g =
      ((localMultiplicity (jGamma0 N) x : ℤ) : WithTop ℤ) := by
    have hg_comap : g = MeromorphicFunction.comap (jGamma0 N) (jGamma0 N).holomorphic
        (jGamma0 N).nonconstant (MeromorphicFunction.ratFuncEquiv u) := by
      rw [show g = ratFuncHomX0 N u from rfl, ratFuncHomX0, AlgHom.comp_apply,
        AlgEquiv.toAlgHom_apply]
    rw [hg_comap, MeromorphicFunction.order_apply,
      MeromorphicFunction.meromorphicOrderAt_finitePart_comap,
      ← MeromorphicFunction.order_apply, ← ord_spherePlace_eq_order y hu0, hu1, WithTop.coe_one,
      one_mul]
    push_cast
    rfl
  rw [hord_alg] at hord_an
  exact WithTop.coe_inj.mp hord_an

private lemma ramificationIdx_placeOfPointX0_le_localMultiplicity (N : ℕ) [NeZero N] (x : X0 N) :
    TauCeti.Place.ramificationIdx (RatFunc ℂ) (placeOfPointX0 N x) ≤
      localMultiplicity (jGamma0 N) x := by
  let P := placeOfPointX0 N x
  obtain ⟨t, ht⟩ := TauCeti.Place.exists_isUniformizer P
  obtain ⟨k, hk1, hk2⟩ := order_uniformizer_eq_nat N x rfl ht
  have heq := order_algebraMap_unif_mul N x rfl ht hk2
  let u := (TauCeti.Place.exists_isUniformizer (spherePlace (jGamma0 N x))).choose
  have hu1 : (spherePlace (jGamma0 N x)).ord u = 1 :=
    (TauCeti.Place.isUniformizer_iff_ord_eq_one _).mp
      (TauCeti.Place.exists_isUniformizer (spherePlace (jGamma0 N x))).choose_spec
  have hPord : P.ord (algebraMap (RatFunc ℂ) (MeromorphicFunction (X0 N)) u) =
      (TauCeti.Place.ramificationIdx (RatFunc ℂ) P : ℤ) := by
    rw [TauCeti.Place.ord_algebraMap_restrict ℂ (RatFunc ℂ) P u,
      placeOfPointX0_restrict_eq N x, hu1, mul_one]
  rw [hPord] at heq
  have hkn : TauCeti.Place.ramificationIdx (RatFunc ℂ) P * k = localMultiplicity (jGamma0 N) x := by
    exact_mod_cast heq
  calc TauCeti.Place.ramificationIdx (RatFunc ℂ) P
      ≤ TauCeti.Place.ramificationIdx (RatFunc ℂ) P * k := Nat.le_mul_of_pos_right _ hk1
    _ = localMultiplicity (jGamma0 N) x := hkn

private lemma continuousAt_esymm_X0 (N : ℕ) [NeZero N] (f : MeromorphicFunction (X0 N))
    {y : OnePoint ℂ} (hf_fib : ∀ x ∈ (jGamma0 N) ⁻¹' {y}, f x ≠ (∞ : OnePoint ℂ)) (k : ℕ) :
    ContinuousAt (fun y' ↦ ((fiberMultiset (jGamma0 N) y').map f.finitePart).esymm k) y := by
  have han := analyticAt_esymm_map_fiberMultiset (jGamma0 N).holomorphic
    (jGamma0 N).not_eventuallyConst (IsManifold.chart_mem_maximalAtlas y)
    (mem_chart_source ℂ y)
    (fun x hx ↦ by
      filter_upwards [f.continuous.continuousAt.eventually (isOpen_ne.mem_nhds (hf_fib x hx))]
        with x' hx'
      exact MeromorphicFunction.mdifferentiableAt_finitePart hx') k
  refine (han.continuousAt.comp ((chartAt ℂ y).continuousAt (mem_chart_source ℂ y))).congr ?_
  filter_upwards [(chartAt ℂ y).open_source.mem_nhds (mem_chart_source ℂ y)] with y' hy'
  simp only [Function.comp_apply, (chartAt ℂ y).left_inv hy']

private lemma exists_placeOfPointX0_eq_of_restrict_eq (N : ℕ) [NeZero N] (y : OnePoint ℂ)
    {P : TauCeti.Place ℂ (MeromorphicFunction (X0 N))}
    (hP : P.restrict ℂ (RatFunc ℂ) = spherePlace y) :
    ∃ x ∈ (jGamma0 N) ⁻¹' {y}, placeOfPointX0 N x = P := by
  classical
  let fib := ((jGamma0 N).finite_fiber y).toFinset
  let S : Finset (TauCeti.Place ℂ (MeromorphicFunction (X0 N))) := fib.image (placeOfPointX0 N)
  by_contra hnot
  obtain ⟨f, hf⟩ := TauCeti.Place.exists_forall_mem_ord_eq (insert P S)
    (fun Q ↦ if Q = P then -1 else 1)
  have hfP : P.ord f = -1 := by simpa using hf P (Finset.mem_insert_self P S)
  have hf_fib : ∀ x ∈ (jGamma0 N) ⁻¹' {y}, f x ≠ (∞ : OnePoint ℂ) := fun x hx ↦ by
    rw [← integers_placeOfPointX0 N x f, TauCeti.Place.mem_integers_iff_ord_nonneg]
    have hQ := hf (placeOfPointX0 N x) (Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem _ (((jGamma0 N).finite_fiber y).mem_toFinset.mpr hx)))
    have hne : placeOfPointX0 N x ≠ P := fun h ↦ hnot ⟨x, hx, h⟩
    simp [hne] at hQ
    omega
  set n := RiemannSurface.degree (jGamma0 N)
  set Q : OnePoint ℂ → _root_.Polynomial ℂ := fun y' ↦
    (((fiberMultiset (jGamma0 N) y').map f.finitePart).map fun v ↦
      _root_.Polynomial.X - _root_.Polynomial.C v).prod
  have hcard (y' : OnePoint ℂ) : Multiset.card ((fiberMultiset (jGamma0 N) y').map f.finitePart) =
      n := by
    rw [Multiset.card_map, (jGamma0 N).card_fiberMultiset]
  have hQ (i : ℕ) (hi : i ≤ n) : (fun y' ↦ (Q y').coeff i) = fun y' ↦
      (-1) ^ (n - i) * ((fiberMultiset (jGamma0 N) y').map f.finitePart).esymm (n - i) := by
    funext y'
    simp only [Q]
    rw [Multiset.prod_X_sub_C_coeff _ (hcard y' ▸ hi), hcard]
  have hmero (i : Fin n) (y' : OnePoint ℂ) :
      RiemannSurface.MeromorphicAt (fun w ↦ (Q w).coeff i) y' := by
    rw [hQ i i.isLt.le]
    exact (RiemannSurface.meromorphicAt_const _ y').mul
      (MeromorphicFunction.meromorphicAt_esymm_map_finitePart_fiberMultiset (jGamma0 N) f _ y')
  set A : Fin n → MeromorphicFunction (OnePoint ℂ) :=
    fun i ↦ MeromorphicFunction.ofMeromorphic (hmero i)
  have hA_finite (i : Fin n) : A i y ≠ (∞ : OnePoint ℂ) := by
    have hcont : ContinuousAt (fun y' ↦ (Q y').coeff i) y := by
      rw [hQ i i.isLt.le]
      exact continuousAt_const.mul (continuousAt_esymm_X0 N f hf_fib _)
    dsimp only [A]
    rw [MeromorphicFunction.ofMeromorphic_apply_of_continuousAt _ hcont]
    exact OnePoint.coe_ne_infty _
  have hcoeff_mem (i : Fin n) :
      MeromorphicFunction.ratFuncEquiv.symm (A i) ∈ (P.restrict ℂ (RatFunc ℂ)).integers := by
    rw [hP, mem_integers_spherePlace_iff]
    simpa using hA_finite i
  let q : _root_.Polynomial ↥(P.restrict ℂ (RatFunc ℂ)).integers :=
    TauCeti.Polynomial.monicOfCoeff fun i ↦ ⟨MeromorphicFunction.ratFuncEquiv.symm (A i),
      hcoeff_mem i⟩
  have hq_monic : q.Monic := TauCeti.Polynomial.monic_monicOfCoeff _
  have heval_zero : (TauCeti.Polynomial.monicOfCoeff A).eval₂
      (MeromorphicFunction.comap (jGamma0 N) (jGamma0 N).holomorphic
        (jGamma0 N).nonconstant).toRingHom f = 0 := by
    refine MeromorphicFunction.eq_of_forall_apply_eq
      (p := fun x ↦ ∀ x' ∈ (jGamma0 N) ⁻¹' {jGamma0 N x}, f x' ≠ (∞ : OnePoint ℂ))
      (fun x₀ ↦ ?_) fun x hx ↦ ?_
    · have hB : ((jGamma0 N) ⁻¹' ((jGamma0 N) '' {x | f x = (∞ : OnePoint ℂ)})).Finite :=
        (f.finite_setOf_eq_infty.image (jGamma0 N)).preimage'
          fun w _ ↦ (jGamma0 N).finite_fiber w
      filter_upwards [mem_codiscrete_iff_forall_mem_nhdsNE.1 hB.compl_mem_codiscrete x₀]
        with x hx x' hx' hfx'
      exact hx ⟨x', hfx', hx'⟩
    · have hcoeff (i : ℕ) (hi : i ∈ Finset.range (n + 1)) :
          (MeromorphicFunction.comap (jGamma0 N) (jGamma0 N).holomorphic
            (jGamma0 N).nonconstant).toRingHom
              ((TauCeti.Polynomial.monicOfCoeff A).coeff i) x = ↑((Q (jGamma0 N x)).coeff i) := by
        have hi' : i ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
        rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MeromorphicFunction.comap_apply]
        rcases hi'.lt_or_eq with hin | rfl
        · have hA := TauCeti.Polynomial.coeff_monicOfCoeff A ⟨i, hin⟩
          rw [Fin.val_mk] at hA
          rw [hA]
          have hcont_x : ContinuousAt (fun y' ↦ (Q y').coeff i) (jGamma0 N x) := by
            rw [hQ i hi']
            exact continuousAt_const.mul (continuousAt_esymm_X0 N f hx _)
          exact MeromorphicFunction.ofMeromorphic_apply_of_continuousAt _ hcont_x
        · rw [TauCeti.Polynomial.coeff_monicOfCoeff_self, MeromorphicFunction.coe_one,
            congrFun (hQ n le_rfl) (jGamma0 N x), Nat.sub_self, pow_zero, Multiset.esymm_zero,
            one_mul]
      rw [_root_.Polynomial.eval₂_eq_sum_range, TauCeti.Polynomial.natDegree_monicOfCoeff,
        MeromorphicFunction.coe_zero, MeromorphicFunction.sum_apply_of_eq_coe fun i hi ↦
          MeromorphicFunction.mul_apply_of_eq_coe (hcoeff i hi)
            (MeromorphicFunction.pow_apply_of_eq_coe
              (MeromorphicFunction.coe_finitePart (hx x rfl)).symm i)]
      rw [← _root_.Polynomial.eval_eq_sum_range' (by
          simp only [Q]
          rw [_root_.Polynomial.natDegree_multiset_prod_X_sub_C_eq_card, hcard]
          omega),
        _root_.Polynomial.eval_multiset_prod, Multiset.map_map]
      refine congrArg _ (Multiset.prod_eq_zero (Multiset.mem_map.2 ⟨f.finitePart x, ?_, by simp⟩))
      exact Multiset.mem_map_of_mem _
        ((mem_fiberMultiset ((jGamma0 N).finite_fiber (jGamma0 N x))).2
          ⟨rfl, localMultiplicity_pos (jGamma0 N) x⟩)
  have hq_eval : _root_.Polynomial.eval₂ (algebraMap (P.restrict ℂ (RatFunc ℂ)).integers
      (MeromorphicFunction (X0 N))) f q = 0 := by
    have hmap : q.map (algebraMap (P.restrict ℂ (RatFunc ℂ)).integers (RatFunc ℂ)) =
        TauCeti.Polynomial.monicOfCoeff fun i ↦ MeromorphicFunction.ratFuncEquiv.symm (A i) := by
      dsimp only [q]
      rw [TauCeti.Polynomial.map_monicOfCoeff]
      rfl
    have hcomp : algebraMap (P.restrict ℂ (RatFunc ℂ)).integers (MeromorphicFunction (X0 N)) =
        (algebraMap (RatFunc ℂ) (MeromorphicFunction (X0 N))).comp
          (algebraMap (P.restrict ℂ (RatFunc ℂ)).integers (RatFunc ℂ)) :=
      RingHom.ext fun z ↦ (IsScalarTower.algebraMap_apply _ (RatFunc ℂ) _ z).symm
    rw [hcomp, ← _root_.Polynomial.eval₂_map, hmap]
    have hmap2 : (TauCeti.Polynomial.monicOfCoeff
        fun i ↦ MeromorphicFunction.ratFuncEquiv.symm (A i)).map
        MeromorphicFunction.ratFuncEquiv.toRingHom = TauCeti.Polynomial.monicOfCoeff A := by
      rw [TauCeti.Polynomial.map_monicOfCoeff]
      simp
    have hcomp3 : algebraMap (RatFunc ℂ) (MeromorphicFunction (X0 N)) =
        (MeromorphicFunction.comap (jGamma0 N) (jGamma0 N).holomorphic
          (jGamma0 N).nonconstant).toRingHom.comp MeromorphicFunction.ratFuncEquiv.toRingHom := by
      ext r
      simp [algebraMap_ratFuncX0, ratFuncHomX0]
    rw [hcomp3, ← _root_.Polynomial.eval₂_map, hmap2, heval_zero]
  have hf_mem := TauCeti.Place.mem_integers_of_isIntegral P
    (R := ↥(P.restrict ℂ (RatFunc ℂ)).integers)
    (fun r ↦
      (TauCeti.Place.mem_integers_restrict_iff ℂ (RatFunc ℂ) P (r : RatFunc ℂ)).mp r.property)
    ⟨q, hq_monic, hq_eval⟩
  rw [TauCeti.Place.mem_integers_iff_ord_nonneg, hfP] at hf_mem
  omega

private lemma relativeDegree_sphere_eq_one (N : ℕ) [NeZero N]
    (P : TauCeti.Place ℂ (MeromorphicFunction (X0 N))) :
    TauCeti.Place.relativeDegree ℂ (RatFunc ℂ) P = 1 := by
  have h1 : (P.restrict ℂ (RatFunc ℂ)).degree = 1 := by
    rcases spherePlace_surjective (P.restrict ℂ (RatFunc ℂ)) with ⟨y, hy⟩
    rw [← hy]
    cases y with
    | infty => exact TauCeti.Place.degree_infty ℂ
    | coe a => exact TauCeti.Place.degree_adicOfIrreducible_X_sub_C a
  let e : ℂ ≃+* (P.restrict ℂ (RatFunc ℂ)).ResidueField :=
    (TauCeti.Place.residueFieldEquivOfDegreeEqOne (P.restrict ℂ (RatFunc ℂ)) h1).toRingEquiv
  have : IsAlgClosed (P.restrict ℂ (RatFunc ℂ)).ResidueField :=
    IsAlgClosed.of_ringEquiv ℂ _ e
  have : CharZero (P.restrict ℂ (RatFunc ℂ)).ResidueField :=
    RingHom.charZero e.symm.toRingHom
  have : Algebra.IsSeparable (P.restrict ℂ (RatFunc ℂ)).ResidueField P.ResidueField :=
    inferInstance
  exact TauCeti.Place.relativeDegree_eq_one_of_isSepClosed ℂ (RatFunc ℂ) P

private lemma fiber_ramificationIdx_eq_localMultiplicity_and_injOn (N : ℕ) [NeZero N]
    (y : OnePoint ℂ) :
    (((jGamma0 N).finite_fiber y).toFinset : Set (X0 N)).InjOn (placeOfPointX0 N) ∧
      ∀ x ∈ (jGamma0 N) ⁻¹' {y},
        TauCeti.Place.ramificationIdx (RatFunc ℂ) (placeOfPointX0 N x) =
          localMultiplicity (jGamma0 N) x := by
  classical
  let fib := ((jGamma0 N).finite_fiber y).toFinset
  let s := fib.image (placeOfPointX0 N)
  have hs : ∀ P : TauCeti.Place ℂ (MeromorphicFunction (X0 N)),
      P ∈ s ↔ P.restrict ℂ (RatFunc ℂ) = spherePlace y := fun P ↦ by
    constructor
    · intro hP
      rw [Finset.mem_image] at hP
      obtain ⟨x, hx, rfl⟩ := hP
      rw [placeOfPointX0_restrict_eq, ((jGamma0 N).finite_fiber y).mem_toFinset.mp hx]
    · intro hP
      obtain ⟨x, hx, rfl⟩ := exists_placeOfPointX0_eq_of_restrict_eq N y hP
      exact Finset.mem_image_of_mem _ (((jGamma0 N).finite_fiber y).mem_toFinset.mpr hx)
  have hfund : ∑ P ∈ s, TauCeti.Place.ramificationIdx (RatFunc ℂ) P =
      Module.finrank (RatFunc ℂ) (MeromorphicFunction (X0 N)) := by
    have h := TauCeti.Place.sum_ramificationIdx_mul_relativeDegree_eq_finrank_of_isSeparable
      ℂ (RatFunc ℂ) (spherePlace y) hs
    simp_rw [relativeDegree_sphere_eq_one, mul_one] at h
    exact h
  have hdeg_eq : ∑ P ∈ s, TauCeti.Place.ramificationIdx (RatFunc ℂ) P =
      ∑ x ∈ fib, localMultiplicity (jGamma0 N) x := by
    rw [hfund, finrank_ratFunc_meromorphicFunction_X0, ← degree_jGamma0 N,
      RiemannSurface.degree_eq_fiber_sum (jGamma0 N) y]
  have hsum_le1 : ∑ P ∈ s, TauCeti.Place.ramificationIdx (RatFunc ℂ) P ≤
      ∑ x ∈ fib, TauCeti.Place.ramificationIdx (RatFunc ℂ) (placeOfPointX0 N x) :=
    Finset.sum_image_le_of_nonneg fun x _ ↦ Nat.zero_le _
  have hsum_le2 : ∑ x ∈ fib, TauCeti.Place.ramificationIdx (RatFunc ℂ) (placeOfPointX0 N x) ≤
      ∑ x ∈ fib, localMultiplicity (jGamma0 N) x :=
    Finset.sum_le_sum fun x _ ↦ ramificationIdx_placeOfPointX0_le_localMultiplicity N x
  have hsum_eq1 : ∑ P ∈ s, TauCeti.Place.ramificationIdx (RatFunc ℂ) P =
      ∑ x ∈ fib, TauCeti.Place.ramificationIdx (RatFunc ℂ) (placeOfPointX0 N x) := by omega
  have hsum_eq2 : ∑ x ∈ fib, TauCeti.Place.ramificationIdx (RatFunc ℂ) (placeOfPointX0 N x) =
      ∑ x ∈ fib, localMultiplicity (jGamma0 N) x := by omega
  refine ⟨?_, ?_⟩
  · intro x₁ hx₁ x₂ hx₂ hpeq
    by_contra hne
    have hfib1 : x₁ ∈ fib := hx₁
    have hfib2 : x₂ ∈ fib := hx₂
    have himg : s = (fib.erase x₁).image (placeOfPointX0 N) := by
      ext Q
      simp only [s, Finset.mem_image, Finset.mem_erase]
      constructor
      · rintro ⟨x, hx, rfl⟩
        by_cases hx1 : x = x₁
        · exact ⟨x₂, ⟨Ne.symm hne, hfib2⟩, hx1 ▸ hpeq.symm⟩
        · exact ⟨x, ⟨hx1, hx⟩, rfl⟩
      · rintro ⟨x, ⟨-, hx⟩, rfl⟩; exact ⟨x, hx, rfl⟩
    have hle_er : ∑ P ∈ s, TauCeti.Place.ramificationIdx (RatFunc ℂ) P ≤
        ∑ x ∈ fib.erase x₁, TauCeti.Place.ramificationIdx (RatFunc ℂ) (placeOfPointX0 N x) := by
      rw [himg]; exact Finset.sum_image_le_of_nonneg fun x _ ↦ Nat.zero_le _
    have hlt_er : ∑ x ∈ fib.erase x₁,
          TauCeti.Place.ramificationIdx (RatFunc ℂ) (placeOfPointX0 N x) <
        ∑ x ∈ fib, TauCeti.Place.ramificationIdx (RatFunc ℂ) (placeOfPointX0 N x) := by
      rw [← Finset.add_sum_erase fib _ hfib1]
      have hpos1 := TauCeti.Place.ramificationIdx_pos (RatFunc ℂ) (placeOfPointX0 N x₁)
      omega
    omega
  · intro x hx
    exact (Finset.sum_eq_sum_iff_of_le fun x' _ ↦
      ramificationIdx_placeOfPointX0_le_localMultiplicity N x').mp hsum_eq2 x
        (((jGamma0 N).finite_fiber y).mem_toFinset.mpr hx)

theorem placeOfPointX0_injective (N : ℕ) [NeZero N] :
    Function.Injective (placeOfPointX0 N) := by
  intro x₁ x₂ h
  have hy : jGamma0 N x₁ = jGamma0 N x₂ := by
    have hr : (placeOfPointX0 N x₁).restrict ℂ (RatFunc ℂ) =
        (placeOfPointX0 N x₂).restrict ℂ (RatFunc ℂ) :=
      congrArg (fun P : TauCeti.Place ℂ (MeromorphicFunction (X0 N)) ↦
        P.restrict ℂ (RatFunc ℂ)) h
    rw [placeOfPointX0_restrict_eq N x₁, placeOfPointX0_restrict_eq N x₂] at hr
    exact spherePlace_injective hr
  have hinj := (fiber_ramificationIdx_eq_localMultiplicity_and_injOn N (jGamma0 N x₁)).1
  exact hinj (((jGamma0 N).finite_fiber _).mem_toFinset.mpr rfl)
    (((jGamma0 N).finite_fiber _).mem_toFinset.mpr hy.symm) h

theorem placeOfPointX0_surjective (N : ℕ) [NeZero N] :
    Function.Surjective (placeOfPointX0 N) := by
  intro P
  obtain ⟨y, hy⟩ := spherePlace_surjective (P.restrict ℂ (RatFunc ℂ))
  obtain ⟨x, -, hx⟩ := exists_placeOfPointX0_eq_of_restrict_eq N y hy.symm
  exact ⟨x, hx⟩

/-- Canonical bijection $X_0(N) \simeq \mathrm{Place}(\mathcal{M}(X_0(N)) / \mathbb{C})$. -/
def placeEquivX0 (N : ℕ) [NeZero N] :
    X0 N ≃ TauCeti.Place ℂ (MeromorphicFunction (X0 N)) :=
  Equiv.ofBijective (placeOfPointX0 N)
    ⟨placeOfPointX0_injective N, placeOfPointX0_surjective N⟩

@[simp]
theorem placeEquivX0_apply (N : ℕ) [NeZero N] (x : X0 N) :
    placeEquivX0 N x = placeOfPointX0 N x := by rfl

theorem ramificationIdx_placeEquivX0_eq_localMultiplicity (N : ℕ) [NeZero N] (x : X0 N) :
    TauCeti.Place.ramificationIdx (RatFunc ℂ) (placeEquivX0 N x) =
      localMultiplicity (jGamma0 N) x := by
  rw [placeEquivX0_apply]
  exact (fiber_ramificationIdx_eq_localMultiplicity_and_injOn N (jGamma0 N x)).2 x rfl

theorem order_eq_ord_placeEquivX0 (N : ℕ) [NeZero N] (x : X0 N)
    {f : MeromorphicFunction (X0 N)} (hf : f ≠ 0) :
    MeromorphicFunction.order x f = ((placeEquivX0 N x).ord f : WithTop ℤ) := by
  let P := placeEquivX0 N x
  have hPeq : P = placeOfPointX0 N x := placeEquivX0_apply N x
  obtain ⟨t, ht⟩ := TauCeti.Place.exists_isUniformizer P
  have ht1 : P.ord t = 1 := (TauCeti.Place.isUniformizer_iff_ord_eq_one P).mp ht
  have ht0 : t ≠ 0 := by intro hz; rw [hz, TauCeti.Place.ord_zero] at ht1; omega
  obtain ⟨k, hk1, hk2⟩ := order_uniformizer_eq_nat N x hPeq ht
  have hk_eq_one : k = 1 := by
    have heq := order_algebraMap_unif_mul N x hPeq ht hk2
    let u := (TauCeti.Place.exists_isUniformizer (spherePlace (jGamma0 N x))).choose
    have hu1 : (spherePlace (jGamma0 N x)).ord u = 1 :=
      (TauCeti.Place.isUniformizer_iff_ord_eq_one _).mp
        (TauCeti.Place.exists_isUniformizer (spherePlace (jGamma0 N x))).choose_spec
    have hPord : P.ord (algebraMap (RatFunc ℂ) (MeromorphicFunction (X0 N)) u) =
        (localMultiplicity (jGamma0 N) x : ℤ) := by
      rw [TauCeti.Place.ord_algebraMap_restrict ℂ (RatFunc ℂ) P u, hPeq,
        placeOfPointX0_restrict_eq N x, hu1, mul_one, ← hPeq,
        ramificationIdx_placeEquivX0_eq_localMultiplicity N x]
    rw [hPord] at heq
    have hmul_pos : 0 < (localMultiplicity (jGamma0 N) x : ℤ) :=
      Int.natCast_pos.mpr (localMultiplicity_pos (jGamma0 N) x)
    nlinarith
  obtain ⟨v, hv⟩ := TauCeti.Place.exists_eq_zpow_mul_unit P ht hf
  have hv_ne : (v : MeromorphicFunction (X0 N)) ≠ 0 := fun h ↦ Units.ne_zero v (Subtype.ext h)
  have hv0 := order_unit_eq_zero x P (fun f ↦ hPeq ▸ integers_placeOfPointX0 N x f) v
  have hmul := order_eq_of_unit_mul_unif x ht0 hv_ne hv0 (P.ord f)
  conv_lhs => rw [hv]
  rw [hmul, hk2, hk_eq_one, Nat.cast_one, mul_one]

theorem ord_placeEquivX0 (N : ℕ) [NeZero N] (x : X0 N) {f : MeromorphicFunction (X0 N)}
    (hf : f ≠ 0) :
    ((placeEquivX0 N x).ord f : WithTop ℤ) = MeromorphicFunction.order x f :=
  (order_eq_ord_placeEquivX0 N x hf).symm

private lemma coeff_pushforward_equiv {α β : Type*} (e : α ≃ β) (D : WeilDivisor α) (a : α) :
    WeilDivisor.coeff (WeilDivisor.pushforward e D) (e a) = WeilDivisor.coeff D a := by
  classical
  rw [WeilDivisor.coeff_pushforward]
  have hfilt : (D.support.filter fun y ↦ e y = e a) = if a ∈ D.support then {a} else ∅ := by
    ext y
    simp only [Finset.mem_filter, e.injective.eq_iff]
    split_ifs with ha <;> aesop
  rw [hfilt]
  split_ifs with ha
  · simp
  · simp only [Finset.sum_empty]
    exact (Finsupp.notMem_support_iff.mp ha).symm

theorem principalDivisor_eq_div_placeEquivX0 (N : ℕ) [NeZero N]
    (u : (MeromorphicFunction (X0 N))ˣ) :
    TauCeti.Divisor.principal (isFunctionField_X0 N) u =
      WeilDivisor.pushforward (placeEquivX0 N)
        ((MeromorphicFunction.orderSystem (X0 N)).principalDivisor (Additive.ofMul u)) := by
  apply WeilDivisor.ext
  intro P
  obtain ⟨x, rfl⟩ := (placeEquivX0 N).surjective P
  rw [TauCeti.Divisor.coeff_principal, coeff_pushforward_equiv, ← WithTop.coe_inj,
    MeromorphicFunction.coe_coeff_principalDivisor_orderSystem]
  simp only [toMul_ofMul]
  exact (order_eq_ord_placeEquivX0 N x u.ne_zero).symm

theorem different_X0_eq_pushforward_ramificationDivisor (N : ℕ) [NeZero N] :
    TauCeti.Divisor.different ℂ (MeromorphicFunction (X0 N)) (IsFunctionField.ratFunc ℂ) =
      WeilDivisor.pushforward (placeEquivX0 N) (ramificationDivisor (jGamma0 N)) := by
  have htame : ∀ P : TauCeti.Place ℂ (MeromorphicFunction (X0 N)),
      TauCeti.Place.IsTame ℂ (RatFunc ℂ) P := fun P ↦ TauCeti.Place.isTame_of_charZero _ _ P
  rw [← (TauCeti.Divisor.tameDifferent_eq_different_iff ℂ (MeromorphicFunction (X0 N))
    (IsFunctionField.ratFunc ℂ)).mpr htame]
  apply WeilDivisor.ext
  intro P
  obtain ⟨x, rfl⟩ := (placeEquivX0 N).surjective P
  rw [TauCeti.Divisor.coeff_tameDifferent, coeff_pushforward_equiv, coeff_ramificationDivisor,
    ramificationIdx_placeEquivX0_eq_localMultiplicity]

private lemma index_subgroupOf_Gamma0 (N : ℕ) :
    (((Gamma0 N).map sl2zToPSL2R).subgroupOf psl2zToPSL2R.range).index = (Gamma0 N).index := by
  rw [← Subgroup.relIndex, Subgroup.relIndex_map_sl2zToPSL2R,
    le_antisymm (withCenter_le_Gamma0 le_rfl) (Gamma0 N).le_withCenter]

private lemma two_mul_genus_X0_sub_two (N : ℕ) [NeZero N] :
    2 * (TauCeti.genus ℂ (MeromorphicFunction (X0 N)) : ℤ) - 2 =
      -2 * ((Gamma0 N).index : ℤ) +
        (ramificationDegree
          (compactifiedQuotientMap (Gamma0 N).map_sl2zToPSL2R_le_range_psl2zToPSL2R) : ℤ) := by
  have hhurw := TauCeti.hurwitz_genus_formula_ratFunc (isIntegrallyClosedIn_X0 N)
  rw [finrank_ratFunc_meromorphicFunction_X0,
    TauCeti.Divisor.degree_eq_weilDivisorDegree_of_isAlgClosed (isFunctionField_X0 N),
    different_X0_eq_pushforward_ramificationDivisor, WeilDivisor.degree_pushforward,
    degree_ramificationDivisor] at hhurw
  have hram_eq : ramificationDegree (jGamma0 N) =
      ramificationDegree
        (compactifiedQuotientMap (Gamma0 N).map_sl2zToPSL2R_le_range_psl2zToPSL2R) := by
    rw [ramificationDegree_def, ramificationDegree_def]
    exact finsum_congr fun x ↦ by rw [localMultiplicity_jGamma0]
  rwa [hram_eq] at hhurw

/-- Identification of the algebraic genus of $\mathcal{M}(X_0(N))$ with the topological genus
`TauCeti.surfaceGenus (X0 N)`. -/
theorem genus_meromorphicFunction_X0_eq_surfaceGenus (N : ℕ) [NeZero N] :
    TauCeti.genus ℂ (MeromorphicFunction (X0 N)) = TauCeti.surfaceGenus (X0 N) := by
  have hhurw := two_mul_genus_X0_sub_two N
  have hrh := TauCeti.Fuchsian.eulerChar_compactifiedQuotient_eq_index_mul_sub_ramificationDegree
    (Gamma0 N).map_sl2zToPSL2R_le_range_psl2zToPSL2R
  rw [index_subgroupOf_Gamma0 N, TauCeti.ModularGroup.eulerChar_compactifiedQuotient] at hrh
  have heul := (TauCeti.complexHomologicalOrientation
    (X0 N)).eulerChar_eq_two_sub_finrank_singularHomology_one Complex.finrank_real_complex
  have hb1 : 2 * TauCeti.genus ℂ (MeromorphicFunction (X0 N)) =
      Module.finrank ℚ (((AlgebraicTopology.singularHomologyFunctor
        (ModuleCat.{0} ℚ) 1).obj (ModuleCat.of ℚ ℚ)).obj (TopCat.of (X0 N))) := by
    exact_mod_cast (by linarith : (2 * TauCeti.genus ℂ (MeromorphicFunction (X0 N)) : ℤ) =
      Module.finrank ℚ (((AlgebraicTopology.singularHomologyFunctor
        (ModuleCat.{0} ℚ) 1).obj (ModuleCat.of ℚ ℚ)).obj (TopCat.of (X0 N))))
  rw [TauCeti.surfaceGenus_def, ← hb1, Nat.mul_div_right _ (by norm_num)]

/-- Closed genus formula for the algebraic function field $\mathcal{M}(X_0(N))$ ($N \ge 1$):
$12(g(\mathcal{M}(X_0(N))) - 1) = [\mathrm{SL}_2(\mathbb{Z}) : \Gamma_0(N)] -
3\varepsilon_2(\Gamma_0(N)) - 4\varepsilon_3(\Gamma_0(N)) - 6\varepsilon_\infty(\Gamma_0(N))$. -/
theorem twelve_mul_genus_meromorphicFunction_X0_sub_one (N : ℕ) [NeZero N] :
    12 * ((TauCeti.genus ℂ (MeromorphicFunction (X0 N)) : ℤ) - 1) =
      ((Gamma0 N).index : ℤ) -
        3 * (Nat.card {x : ZMod N // x ^ 2 + 1 = 0} : ℤ) -
        4 * (Nat.card {x : ZMod N // x ^ 2 - x + 1 = 0} : ℤ) -
        6 * ∑ g ∈ N.divisors, (Nat.totient (Nat.gcd g (N / g)) : ℤ) := by
  have hhurw := two_mul_genus_X0_sub_two N
  have hram := TauCeti.Fuchsian.ramificationDegree_eq_index_mul_cusps_add_elliptic_sub
    (Gamma0 N).map_sl2zToPSL2R_le_range_psl2zToPSL2R
    TauCeti.ModularGroup.isCofinite_psl2zToPSL2RRange
  have hell_gamma0 :
      ∑ᶠ q ∈ ((Gamma0 N).map sl2zToPSL2R).ellipticOrbits,
          (1 - (cardStabilizerOnOrbit q : ℝ)⁻¹) =
        (Nat.card {x : ZMod N // x ^ 2 + 1 = 0} : ℝ) / 2 +
          2 * (Nat.card {x : ZMod N // x ^ 2 - x + 1 = 0} : ℝ) / 3 := by
    have hfin := (Gamma0 N).isCofinite_map_sl2zToPSL2R.finite_ellipticOrbits
    let S₂ : Set (orbitRel.Quotient ((Gamma0 N).map sl2zToPSL2R) ℍ) :=
      {q | cardStabilizerOnOrbit q = 2}
    let S₃ : Set (orbitRel.Quotient ((Gamma0 N).map sl2zToPSL2R) ℍ) :=
      {q | cardStabilizerOnOrbit q = 3}
    have hunion : ((Gamma0 N).map sl2zToPSL2R).ellipticOrbits = S₂ ∪ S₃ := by
      ext q
      induction q using Quotient.inductionOn with
      | h z =>
        rw [Subgroup.quotientMk_mem_ellipticOrbits_iff, Set.mem_union,
          Set.mem_ofPred_eq, Set.mem_ofPred_eq, mem_freeLocus, ← Subgroup.card_eq_one,
          ← Quotient.mk''_eq_mk, cardStabilizerOnOrbit_mk]
        constructor
        · intro hz
          rcases (Gamma0 N).exists_smul_eq_of_card_stabilizer_ne_one hz with ⟨_, -, h2⟩ | ⟨_, -, h3⟩
          · exact Or.inl h2
          · exact Or.inr h3
        · rintro (h2 | h3) <;> omega
    have hfin₂ : S₂.Finite := hfin.subset (hunion ▸ Set.subset_union_left)
    have hfin₃ : S₃.Finite := hfin.subset (hunion ▸ Set.subset_union_right)
    have hdisj : Disjoint S₂ S₃ := Set.disjoint_left.mpr fun q h2 h3 ↦ by
      change cardStabilizerOnOrbit q = 2 at h2; change cardStabilizerOnOrbit q = 3 at h3; omega
    have hsum_set {S : Set (orbitRel.Quotient ((Gamma0 N).map sl2zToPSL2R) ℍ)}
        (hSfin : S.Finite) (e : ℕ) (he : ∀ q ∈ S, cardStabilizerOnOrbit q = e) :
        ∑ᶠ q ∈ S, (1 - (cardStabilizerOnOrbit q : ℝ)⁻¹) =
          (Nat.card S : ℝ) * (1 - (e : ℝ)⁻¹) := by
      have hcongr : ∑ᶠ q ∈ S, (1 - (cardStabilizerOnOrbit q : ℝ)⁻¹) =
          ∑ᶠ _ ∈ S, (1 - (e : ℝ)⁻¹) :=
        finsum_mem_congr rfl fun q hq ↦ by rw [he q hq]
      rw [hcongr, finsum_mem_eq_finite_toFinset_sum _ hSfin, Finset.sum_const, nsmul_eq_mul,
        ← Set.ncard_eq_toFinset_card S hSfin, ← Nat.card_coe_set_eq S]
    rw [hunion, finsum_mem_union hdisj hfin₂ hfin₃,
      hsum_set hfin₂ 2 fun _ hq ↦ hq, hsum_set hfin₃ 3 fun _ hq ↦ hq,
      show Nat.card ↥S₂ = Nat.card {x : ZMod N // x ^ 2 + 1 = 0} from
        TauCeti.card_orderTwoElliptic_Gamma0 N,
      show Nat.card ↥S₃ = Nat.card {x : ZMod N // x ^ 2 - x + 1 = 0} from
        TauCeti.card_orderThreeElliptic_Gamma0 N]
    norm_num; ring
  rw [index_subgroupOf_Gamma0 N, Nat.card_unique,
    TauCeti.ModularGroup.finsum_mem_ellipticOrbits_psl2zToPSL2RRange,
    TauCeti.card_cuspOrbit_Gamma0 N, hell_gamma0] at hram
  push_cast at hram
  have hhurw_real : 2 * (TauCeti.genus ℂ (MeromorphicFunction (X0 N)) : ℝ) - 2 =
      -2 * ((Gamma0 N).index : ℝ) +
        (ramificationDegree
          (compactifiedQuotientMap (Gamma0 N).map_sl2zToPSL2R_le_range_psl2zToPSL2R) : ℝ) := by
    exact_mod_cast hhurw
  have h12 : (12 * ((TauCeti.genus ℂ (MeromorphicFunction (X0 N)) : ℤ) - 1) : ℝ) =
      (((Gamma0 N).index : ℤ) - 3 * (Nat.card {x : ZMod N // x ^ 2 + 1 = 0} : ℤ) -
        4 * (Nat.card {x : ZMod N // x ^ 2 - x + 1 = 0} : ℤ) -
        6 * ∑ g ∈ N.divisors, (Nat.totient (Nat.gcd g (N / g)) : ℤ) : ℝ) := by
    push_cast
    linarith
  exact_mod_cast h12

/-- Identification of the canonical Weil differential divisor of $\mathrm{Cotr}(dj)$ on
$\mathcal{M}(X_0(N))$ with the divisor of the pullback of $dt$ along $j_{\Gamma_0(N)}$. -/
theorem weilDifferentialDivisor_cotrace_eq_pullback_sphereCoordinateDifferential
    (N : ℕ) [NeZero N] :
    TauCeti.weilDifferentialDivisor (isFunctionField_X0 N) (isIntegrallyClosedIn_X0 N)
        (TauCeti.weilDifferentialCotrace ℂ (MeromorphicFunction (X0 N))
          (IsFunctionField.ratFunc ℂ) (isFunctionField_X0 N)
          ⟨TauCeti.ratFuncWeilDifferential ℂ, TauCeti.ratFuncWeilDifferential_mem ℂ⟩).property
        (TauCeti.weilDifferentialCotrace_ratFuncWeilDifferential_ne_zero (isFunctionField_X0 N)) =
      WeilDivisor.pushforward (placeEquivX0 N)
        (sphereCoordinateDifferential.pullback (jGamma0 N)).divisor := by
  rw [TauCeti.weilDifferentialDivisor_weilDifferentialCotrace_ratFuncWeilDifferential
      (isFunctionField_X0 N) (isIntegrallyClosedIn_X0 N),
    ← TauCeti.Divisor.conorm_poles ℂ (MeromorphicFunction (X0 N))
      (IsFunctionField.ratFunc ℂ) (isFunctionField_X0 N) (Units.mk0 RatFunc.X RatFunc.X_ne_zero),
    TauCeti.Divisor.poles_X,
    OneForm.divisor_pullback sphereCoordinateDifferential (jGamma0 N)
      meromorphicAt_sphereCoordinateDifferential order_sphereCoordinateDifferential_ne_top,
    divisor_sphereCoordinateDifferential, map_add, map_zsmul, map_zsmul,
    different_X0_eq_pushforward_ramificationDivisor N]
  congr 1; congr 1
  apply WeilDivisor.ext
  intro P
  obtain ⟨x, rfl⟩ := (placeEquivX0 N).surjective P
  rw [TauCeti.Divisor.coeff_conorm, coeff_pushforward_equiv, coeff_divisorPullback,
    ramificationIdx_placeEquivX0_eq_localMultiplicity, placeEquivX0_apply,
    placeOfPointX0_restrict_eq, ← spherePlace_infty]
  by_cases hx : jGamma0 N x = (∞ : OnePoint ℂ)
  · simp [hx]
  · rw [WeilDivisor.coeff_ofPoint_of_ne hx,
      WeilDivisor.coeff_ofPoint_of_ne (fun h ↦ hx (spherePlace_injective h))]

end PaperLib.ModularCurve
