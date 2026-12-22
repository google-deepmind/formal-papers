module

public import PaperLib.NumericalAnalysis.FiniteElement.SimplicialLagrange
public import Mathlib.Algebra.Polynomial.Eval.SMul
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

import TauCeti.RingTheory.MvPolynomial.RestrictTotalDegree

/-!
# General Simplicial Principal Lattices and Arbitrary-Dimension Bos Unisolvency

Defines the affine coordinate-invariant polynomial space `Module.polyFunSubmodule E k` on any
finite-dimensional real vector space `E`, establishes its dimension `(finrank ℝ E + k).choose k`,
constructs the edge basis and reference affine chart on any nondegenerate `d`-simplex `S` with
`finrank ℝ E = d`, proves **arbitrary-dimension Bos's theorem**, bridges `d = 1` to
`Polynomial.degreeLE`, characterizes 1D intervals and `d = 1, 2, 3` vertex counts, and gives a
planar collinearity obstruction witness.

## Main declarations

* `MvPolynomial.evalFunLM`, `MvPolynomial.evalFunSubmodule`,
  `MvPolynomial.evalFunSubmodule_eq_of_affineEquiv`: affine evaluation and coordinate invariance.
* `Module.polyFunSubmodule`, `Module.mem_polyFunSubmodule_iff_of_affineEquiv`,
  `Module.finrank_polyFunSubmodule`: intrinsic degree-`≤ k` polynomial function space.
* `Affine.Simplex.principalNode_injective`, `Affine.Simplex.card_image_principalNode`,
  `Affine.Simplex.edgeBasis`, `Affine.Simplex.refAffineEquiv`,
  `Affine.Simplex.refAffineEquiv_refSimplexNode`: node injectivity, edge basis, and affine chart.
* `Affine.Simplex.isUnisolvent_polyFunSubmodule_principalNode`,
  `Affine.Simplex.existsUnique_polyFunSubmodule_eq_on_principalNode`,
  `Polynomial.isUnisolvent_degreeLE_principalNode`: arbitrary-dimension Bos's theorem & 1D link.
* `Affine.Simplex.closedInterior_fin_one`, `Affine.Simplex.intervalSimplex`,
  `Affine.Simplex.card_image_points`,
  `Module.exists_injective_collinear_not_unisolvent_polyFunSubmodule_euclidean_two`: low-dimensional
  simplices and collinearity witness.
-/

@[expose] public section

open Module

/-! ### 1. Coordinate-Invariant Multivariate Polynomial Function Subspaces -/

namespace MvPolynomial

section EvalFun

variable {R E σ : Type*} [CommRing R] [AddCommGroup E] [Module R E]

/-- Evaluation linear map `MvPolynomial σ R →ₗ[R] (E → R)` along `e : E ≃ᵃ[R] (σ → R)`. -/
noncomputable def evalFunLM (e : E ≃ᵃ[R] (σ → R)) : MvPolynomial σ R →ₗ[R] (E → R) where
  toFun p x := eval (e x) p
  map_add' p q := by ext x; simp
  map_smul' c p := by ext x; simp [smul_eq_C_mul]

theorem evalFunLM_def (e : E ≃ᵃ[R] (σ → R)) (p : MvPolynomial σ R) :
    evalFunLM e p = fun x ↦ eval (e x) p := rfl

@[simp, grind =]
theorem evalFunLM_apply (e : E ≃ᵃ[R] (σ → R)) (p : MvPolynomial σ R) (x : E) :
    evalFunLM e p x = eval (e x) p := rfl

/-- Over an infinite integral domain `R`, `MvPolynomial.evalFunLM e` is injective. -/
theorem evalFunLM_injective [IsDomain R] [Infinite R] (e : E ≃ᵃ[R] (σ → R)) :
    Function.Injective (evalFunLM e) := fun _ _ hpq ↦
  MvPolynomial.funext fun y ↦ by simpa using congrFun hpq (e.symm y)

/-- Submodule of functions `E → R` induced by `restrictTotalDegree σ R k` along `e`. -/
noncomputable def evalFunSubmodule (e : E ≃ᵃ[R] (σ → R)) (k : ℕ) : Submodule R (E → R) :=
  (restrictTotalDegree σ R k).map (evalFunLM e)

theorem evalFunSubmodule_def (e : E ≃ᵃ[R] (σ → R)) (k : ℕ) :
    evalFunSubmodule e k = (restrictTotalDegree σ R k).map (evalFunLM e) := rfl

@[simp, grind =]
theorem mem_evalFunSubmodule_iff {e : E ≃ᵃ[R] (σ → R)} {k : ℕ} {f : E → R} :
    f ∈ evalFunSubmodule e k ↔
      ∃ p ∈ restrictTotalDegree σ R k, ∀ x : E, f x = eval (e x) p := by
  rw [evalFunSubmodule_def, Submodule.mem_map]
  exact ⟨fun ⟨p, hp, h⟩ ↦ ⟨p, hp, fun x ↦ h ▸ rfl⟩,
    fun ⟨p, hp, h⟩ ↦ ⟨p, hp, by ext x; exact (h x).symm⟩⟩

/-- Monotonicity of `MvPolynomial.evalFunSubmodule e` in the degree bound `k`. -/
theorem evalFunSubmodule_mono (e : E ≃ᵃ[R] (σ → R)) : Monotone (evalFunSubmodule e) :=
  fun _ _ h ↦ Submodule.map_mono (restrictTotalDegree_mono σ R h)

private lemma evalFunSubmodule_le_of_affineEquiv {τ : Type*} [Finite τ]
    (e₁ : E ≃ᵃ[R] (σ → R)) (e₂ : E ≃ᵃ[R] (τ → R)) (k : ℕ) :
    evalFunSubmodule e₁ k ≤ evalFunSubmodule e₂ k := by
  classical
  cases nonempty_fintype τ
  rintro f hf
  obtain ⟨p, hp, hfp⟩ := mem_evalFunSubmodule_iff.mp hf
  let T : (τ → R) ≃ᵃ[R] (σ → R) := e₂.symm.trans e₁
  let fT : σ → MvPolynomial τ R :=
    fun i ↦ C (T 0 i) + ∑ j : τ, C (T.linear (Pi.single j 1) i) * X j
  have hfT_deg : ∀ i : σ, (fT i).totalDegree ≤ 1 := fun i ↦ by
    have hX : ∀ j : τ, (X j : MvPolynomial τ R).totalDegree ≤ 1 := fun j ↦ by
      rcases subsingleton_or_nontrivial R with hR | hR
      · simp [Subsingleton.elim (X j : MvPolynomial τ R) 0]
      · exact (totalDegree_X j).le
    exact (totalDegree_add _ _).trans (max_le (by rw [totalDegree_C]; exact Nat.zero_le 1)
      (totalDegree_finsetSum_le fun j _ ↦
        (totalDegree_mul _ _).trans (by simpa [totalDegree_C] using hX j)))
  refine mem_evalFunSubmodule_iff.mpr
    ⟨aeval fT p, aeval_mem_restrictTotalDegree p (fun i _ ↦ hfT_deg i) hp, fun x ↦ ?_⟩
  have hcoord : (fun i : σ ↦ eval (e₂ x) (fT i)) = e₁ x := by
    ext i
    have hT : T (e₂ x) = T 0 + T.linear (e₂ x) := by
      simpa [vadd_eq_add, add_comm] using T.map_vadd (0 : τ → R) (e₂ x)
    have hlin : T.linear (e₂ x) = ∑ j : τ, e₂ x j • T.linear (Pi.single j 1) := by
      have hy : e₂ x = ∑ j : τ, e₂ x j • Pi.single j (1 : R) := by
        ext t; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hy, map_sum]
      exact Finset.sum_congr rfl fun j _ ↦ map_smul _ _ _
    rw [show e₁ x = T (e₂ x) by simp [T], hT, Pi.add_apply, hlin, Finset.sum_apply]
    simp only [fT, Pi.smul_apply, smul_eq_mul, map_add, eval_C, map_sum, map_mul, eval_X]
    exact congrArg (T 0 i + ·) (Finset.sum_congr rfl fun j _ ↦ mul_comm _ _)
  rw [hfp x, ← aeval_eq_eval (e₂ x), comp_aeval_apply]; simp_rw [aeval_eq_eval]; rw [hcoord]

/-- **Affine coordinate invariance**: `MvPolynomial.evalFunSubmodule e k` is independent of `e`. -/
theorem evalFunSubmodule_eq_of_affineEquiv {τ : Type*} [Finite σ] [Finite τ]
    (e₁ : E ≃ᵃ[R] (σ → R)) (e₂ : E ≃ᵃ[R] (τ → R)) (k : ℕ) :
    evalFunSubmodule e₁ k = evalFunSubmodule e₂ k :=
  le_antisymm (evalFunSubmodule_le_of_affineEquiv e₁ e₂ k)
    (evalFunSubmodule_le_of_affineEquiv e₂ e₁ k)

end EvalFun

/-- Dimension `(d + k).choose k` of `MvPolynomial.evalFunSubmodule e k`. -/
theorem finrank_evalFunSubmodule {E : Type*} [AddCommGroup E] [Module ℝ E] {d : ℕ}
    (e : E ≃ᵃ[ℝ] (Fin d → ℝ)) (k : ℕ) :
    Module.finrank ℝ (evalFunSubmodule e k) = (d + k).choose k := by
  let eL : restrictTotalDegree (Fin d) ℝ k ≃ₗ[ℝ] evalFunSubmodule e k :=
    (restrictTotalDegree (Fin d) ℝ k).equivMapOfInjective (evalFunLM e) (evalFunLM_injective e)
  rw [← eL.finrank_eq, finrank_restrictTotalDegree]

end MvPolynomial

namespace Module

section PolyFunSubmodule

variable (E : Type*) [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]

/-- Intrinsic coordinate-invariant submodule `Module.polyFunSubmodule E k` of polynomial functions
`E → ℝ` of total degree at most `k` on a finite-dimensional real vector space `E`. -/
noncomputable def polyFunSubmodule (k : ℕ) : Submodule ℝ (E → ℝ) :=
  MvPolynomial.evalFunSubmodule (Module.finBasis ℝ E).equivFun.toAffineEquiv k

variable {E}

theorem polyFunSubmodule_def (k : ℕ) :
    polyFunSubmodule E k =
      MvPolynomial.evalFunSubmodule (Module.finBasis ℝ E).equivFun.toAffineEquiv k := rfl

/-- `Module.polyFunSubmodule E k` equals `MvPolynomial.evalFunSubmodule e k` for any `e`. -/
theorem polyFunSubmodule_eq_evalFunSubmodule {σ : Type*} [Finite σ]
    (e : E ≃ᵃ[ℝ] (σ → ℝ)) (k : ℕ) : polyFunSubmodule E k = MvPolynomial.evalFunSubmodule e k :=
  MvPolynomial.evalFunSubmodule_eq_of_affineEquiv _ e k

/-- Affine coordinate characterization of `Module.polyFunSubmodule E k`. -/
theorem mem_polyFunSubmodule_iff_of_affineEquiv {σ : Type*} [Finite σ]
    (e : E ≃ᵃ[ℝ] (σ → ℝ)) {k : ℕ} {f : E → ℝ} :
    f ∈ polyFunSubmodule E k ↔
      ∃ p ∈ MvPolynomial.restrictTotalDegree σ ℝ k, ∀ x : E, f x = MvPolynomial.eval (e x) p := by
  rw [polyFunSubmodule_eq_evalFunSubmodule e k, MvPolynomial.mem_evalFunSubmodule_iff]

/-- Linear coordinate characterization of `Module.polyFunSubmodule E k`. -/
theorem mem_polyFunSubmodule_iff_of_linearEquiv {σ : Type*} [Finite σ]
    (e : E ≃ₗ[ℝ] (σ → ℝ)) {k : ℕ} {f : E → ℝ} :
    f ∈ polyFunSubmodule E k ↔
      ∃ p ∈ MvPolynomial.restrictTotalDegree σ ℝ k, ∀ x : E, f x = MvPolynomial.eval (e x) p :=
  mem_polyFunSubmodule_iff_of_affineEquiv e.toAffineEquiv

/-- On `EuclideanSpace ℝ (Fin d)`, `polyFunSubmodule` consists of `x ↦ MvPolynomial.eval x.ofLp p`
with `p ∈ MvPolynomial.restrictTotalDegree (Fin d) ℝ k`. -/
theorem mem_polyFunSubmodule_euclidean_iff {d k : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} :
    f ∈ polyFunSubmodule (EuclideanSpace ℝ (Fin d)) k ↔
      ∃ p ∈ MvPolynomial.restrictTotalDegree (Fin d) ℝ k,
        ∀ x : EuclideanSpace ℝ (Fin d), f x = MvPolynomial.eval x.ofLp p :=
  mem_polyFunSubmodule_iff_of_linearEquiv (WithLp.linearEquiv 2 ℝ (Fin d → ℝ))

/-- Monotonicity of `Module.polyFunSubmodule E` in the degree bound `k`. -/
theorem polyFunSubmodule_mono : Monotone (polyFunSubmodule E) :=
  fun _ _ h ↦ MvPolynomial.evalFunSubmodule_mono _ h

/-- Every polynomial function space `Module.polyFunSubmodule E k` is finite-dimensional. -/
instance instModuleFinitePolyFunSubmodule (k : ℕ) : Module.Finite ℝ (polyFunSubmodule E k) := by
  let e := (Module.finBasis ℝ E).equivFun.toAffineEquiv
  exact Module.Finite.equiv <|
    (MvPolynomial.restrictTotalDegree (Fin (Module.finrank ℝ E)) ℝ k).equivMapOfInjective
      (MvPolynomial.evalFunLM e) (MvPolynomial.evalFunLM_injective e)

/-- Exact dimension `Module.finrank ℝ (polyFunSubmodule E k) = (finrank ℝ E + k).choose k`. -/
theorem finrank_polyFunSubmodule (k : ℕ) :
    Module.finrank ℝ (polyFunSubmodule E k) = (Module.finrank ℝ E + k).choose k := by
  rw [polyFunSubmodule_def, MvPolynomial.finrank_evalFunSubmodule]

/-- Pullback criterion for unisolvency on `Module.polyFunSubmodule E k` along `e`. -/
theorem isUnisolvent_polyFunSubmodule_iff_of_affineEquiv {σ ι : Type*} [Finite σ]
    (e : E ≃ᵃ[ℝ] (σ → ℝ)) (x : ι → (σ → ℝ)) (k : ℕ) :
    (polyFunSubmodule E k).IsUnisolvent
        (fun i : ι ↦ (LinearMap.proj (e.symm (x i)) : (E → ℝ) →ₗ[ℝ] ℝ)) ↔
      (MvPolynomial.restrictTotalDegree σ ℝ k).IsUnisolvent
        (fun i : ι ↦ MvPolynomial.leval (x i)) := by
  let P0 := MvPolynomial.evalFunSubmodule (AffineEquiv.refl ℝ (σ → ℝ)) k
  have hsub : polyFunSubmodule E k = P0.pullbackFun e.toEquiv := by
    ext f; rw [Submodule.mem_pullbackFun_iff, polyFunSubmodule_eq_evalFunSubmodule e k,
      MvPolynomial.mem_evalFunSubmodule_iff, MvPolynomial.mem_evalFunSubmodule_iff]
    exact ⟨fun ⟨p, hp, h⟩ ↦ ⟨p, hp, fun y ↦ by simpa using h (e.symm y)⟩,
      fun ⟨p, hp, h⟩ ↦ ⟨p, hp, fun y ↦ by simpa using h (e y)⟩⟩
  have hproj : (fun i : ι ↦ (LinearMap.proj (x i) : ((σ → ℝ) → ℝ) →ₗ[ℝ] ℝ).pullbackFun
      e.toEquiv) = fun i : ι ↦ (LinearMap.proj (e.symm (x i)) : (E → ℝ) →ₗ[ℝ] ℝ) := by
    ext i f; simp [LinearMap.pullbackFun_apply]
  let eL : MvPolynomial.restrictTotalDegree σ ℝ k ≃ₗ[ℝ] P0 :=
    (MvPolynomial.restrictTotalDegree σ ℝ k).equivMapOfInjective
      (MvPolynomial.evalFunLM (AffineEquiv.refl ℝ (σ → ℝ))) (MvPolynomial.evalFunLM_injective _)
  rw [hsub, ← hproj, Submodule.isUnisolvent_pullbackFun_iff, Submodule.isUnisolvent_iff,
    Submodule.isUnisolvent_iff,
    ← show (P0.nodalEvalMap fun i ↦ LinearMap.proj (x i)) ∘ eL =
      (MvPolynomial.restrictTotalDegree σ ℝ k).nodalEvalMap fun i ↦ MvPolynomial.leval (x i)
      from rfl, Function.Bijective.of_comp_iff _ eL.bijective]

end PolyFunSubmodule

end Module

/-! ### 2. Edge Basis, Reference Affine Equivalence, and Node Injectivity -/

namespace MvPolynomial

/-- At degree `k = 0`, `PrincipalLattice d 0` is a singleton. -/
instance instSubsingletonPrincipalLatticeZero (d : ℕ) : Subsingleton (PrincipalLattice d 0) :=
  ⟨fun α β ↦ Subtype.ext (_root_.funext fun j ↦ by
    rw [Nat.eq_zero_of_le_zero (α.apply_le j), Nat.eq_zero_of_le_zero (β.apply_le j)])⟩

end MvPolynomial

namespace Affine.Simplex

section GeneralNodes

variable {V P : Type*} [AddCommGroup V] [Module ℝ V] [AffineSpace V P]

/-- For every `d, k : ℕ` (including `k = 0`), `S.principalNode` is injective on
`MvPolynomial.PrincipalLattice d k`. -/
theorem principalNode_injective {d k : ℕ} (S : Affine.Simplex ℝ P d) :
    Function.Injective (S.principalNode (k := k)) := by
  intro α β hab
  by_cases hk : k = 0
  · subst hk; exact Subsingleton.elim α β
  · have hkpos : 0 < k := Nat.pos_of_ne_zero hk
    rw [principalNode_def, principalNode_def] at hab
    have hw := (affineIndependent_iff_eq_of_fintype_affineCombination_eq ℝ S.points).mp
      S.independent _ _ (sum_principalWeights α) (sum_principalWeights β) hab
    refine Subtype.ext (_root_.funext fun j ↦ ?_)
    have hj := congrFun hw (Fin.castSucc j)
    rw [principalWeights_castSucc_of_pos hkpos α j,
      principalWeights_castSucc_of_pos hkpos β j] at hj
    exact Nat.cast_injective ((div_left_inj₀ (Nat.cast_ne_zero.mpr hk)).mp hj)

/-- On any affine `d`-simplex `S`, `(Finset.univ.image S.principalNode).card = (d + k).choose k`.
-/
theorem card_image_principalNode [DecidableEq P] {d k : ℕ} (S : Affine.Simplex ℝ P d) :
    (Finset.univ.image (S.principalNode (k := k))).card = (d + k).choose k := by
  rw [Finset.card_image_of_injective Finset.univ S.principalNode_injective, Finset.card_univ,
    MvPolynomial.card_principalLattice]

end GeneralNodes

section EdgeChart

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- The edge vectors `S.points (Fin.castSucc j) - S.points (Fin.last d)` are linearly
independent over `ℝ`. -/
theorem linearIndependent_edgeVectors {d : ℕ} (S : Affine.Simplex ℝ E d) :
    LinearIndependent ℝ (fun j : Fin d ↦ S.points (Fin.castSucc j) - S.points (Fin.last d)) := by
  have hind := (affineIndependent_iff_linearIndependent_vsub ℝ S.points (Fin.last d)).mp
    S.independent
  have heq : (fun j : Fin d ↦ S.points (Fin.castSucc j) - S.points (Fin.last d)) =
      (fun i : {x : Fin (d + 1) // x ≠ Fin.last d} ↦ S.points i -ᵥ S.points (Fin.last d)) ∘
        finSuccAboveEquiv (Fin.last d) := by ext j; simp [vsub_eq_sub, finSuccAboveEquiv_apply]
  rw [heq, linearIndependent_equiv]; exact hind

/-- Edge-vector basis of `E` rooted at `Fin.last d` when `Module.finrank ℝ E = d`. -/
noncomputable def edgeBasis {d : ℕ} (S : Affine.Simplex ℝ E d)
    (hdim : Module.finrank ℝ E = d) : Module.Basis (Fin d) ℝ E :=
  basisOfLinearIndependentOfCardEqFinrank'
    (fun j : Fin d ↦ S.points (Fin.castSucc j) - S.points (Fin.last d))
    (linearIndependent_edgeVectors S) (by simp [hdim])

theorem edgeBasis_def {d : ℕ} (S : Affine.Simplex ℝ E d) (hdim : Module.finrank ℝ E = d) :
    S.edgeBasis hdim = basisOfLinearIndependentOfCardEqFinrank'
      (fun j : Fin d ↦ S.points (Fin.castSucc j) - S.points (Fin.last d))
      (linearIndependent_edgeVectors S) (by simp [hdim]) := rfl

@[simp, grind =]
theorem edgeBasis_apply {d : ℕ} (S : Affine.Simplex ℝ E d) (hdim : Module.finrank ℝ E = d)
    (j : Fin d) : S.edgeBasis hdim j = S.points (Fin.castSucc j) - S.points (Fin.last d) :=
  congrFun (coe_basisOfLinearIndependentOfCardEqFinrank'
    (fun i : Fin d ↦ S.points (Fin.castSucc i) - S.points (Fin.last d))
    (linearIndependent_edgeVectors S) (by simp [hdim])) j

/-- Canonical reference-simplex affine equivalence `(Fin d → ℝ) ≃ᵃ[ℝ] E` of `S` sending `0` to
`S.points (Fin.last d)` and `e_j` to `S.points (Fin.castSucc j)`. -/
noncomputable def refAffineEquiv {d : ℕ} (S : Affine.Simplex ℝ E d)
    (hdim : Module.finrank ℝ E = d) : (Fin d → ℝ) ≃ᵃ[ℝ] E :=
  (S.edgeBasis hdim).equivFun.symm.toAffineEquiv.trans
    (AffineEquiv.vaddConst ℝ (S.points (Fin.last d)))

theorem refAffineEquiv_def {d : ℕ} (S : Affine.Simplex ℝ E d) (hdim : Module.finrank ℝ E = d) :
    S.refAffineEquiv hdim = (S.edgeBasis hdim).equivFun.symm.toAffineEquiv.trans
      (AffineEquiv.vaddConst ℝ (S.points (Fin.last d))) := rfl

@[simp, grind =]
theorem refAffineEquiv_apply {d : ℕ} (S : Affine.Simplex ℝ E d) (hdim : Module.finrank ℝ E = d)
    (x : Fin d → ℝ) :
    S.refAffineEquiv hdim x =
      S.points (Fin.last d) +
        ∑ j : Fin d, x j • (S.points (Fin.castSucc j) - S.points (Fin.last d)) := by
  rw [refAffineEquiv_def, AffineEquiv.trans_apply, AffineEquiv.vaddConst_apply,
    LinearEquiv.coe_toAffineEquiv, Module.Basis.equivFun_symm_apply, vadd_eq_add, add_comm]
  congr 1; exact Finset.sum_congr rfl fun j _ ↦ by rw [S.edgeBasis_apply hdim j]

theorem refAffineEquiv_zero {d : ℕ} (S : Affine.Simplex ℝ E d) (hdim : Module.finrank ℝ E = d) :
    S.refAffineEquiv hdim 0 = S.points (Fin.last d) := by simp

theorem refAffineEquiv_single {d : ℕ} (S : Affine.Simplex ℝ E d) (hdim : Module.finrank ℝ E = d)
    (j : Fin d) : S.refAffineEquiv hdim (Pi.single j 1) = S.points (Fin.castSucc j) := by
  rw [refAffineEquiv_apply, Finset.sum_eq_single j] <;> simp +contextual

/-- Barycentric expansion of `S.refAffineEquiv hdim x`. -/
theorem refAffineEquiv_apply_eq_barycentric {d : ℕ} (S : Affine.Simplex ℝ E d)
    (hdim : Module.finrank ℝ E = d) (x : Fin d → ℝ) :
    S.refAffineEquiv hdim x = (1 - ∑ j : Fin d, x j) • S.points (Fin.last d) +
      ∑ j : Fin d, x j • S.points (Fin.castSucc j) := by
  rw [refAffineEquiv_apply, sub_smul, one_smul, Finset.sum_smul]
  simp only [smul_sub, Finset.sum_sub_distrib]; abel

/-- For `0 < k`, `S.refAffineEquiv hdim` sends `MvPolynomial.refSimplexNode α` to
`S.principalNode α`. -/
theorem refAffineEquiv_refSimplexNode {d k : ℕ} (S : Affine.Simplex ℝ E d)
    (hdim : Module.finrank ℝ E = d) (hk : 0 < k) (α : MvPolynomial.PrincipalLattice d k) :
    S.refAffineEquiv hdim (MvPolynomial.refSimplexNode α) = S.principalNode α := by
  have hsum_cast : (∑ j : Fin d, (α.val j : ℝ)) + (MvPolynomial.barycentricSlack α : ℝ) =
      (k : ℝ) := by exact_mod_cast MvPolynomial.sum_add_barycentricSlack α
  have hlast : 1 - ∑ j : Fin d, MvPolynomial.refSimplexNode α j =
      principalWeights d k α (Fin.last d) := by
    simp_rw [MvPolynomial.refSimplexNode_apply_of_pos hk]
    rw [principalWeights_last_of_pos hk, ← Finset.sum_div,
      one_sub_div (Nat.cast_ne_zero.mpr hk.ne'), ← hsum_cast, add_sub_cancel_left]
  rw [S.refAffineEquiv_apply_eq_barycentric hdim, hlast, S.principalNode_eq_sum_smul α,
    Fin.sum_univ_castSucc, add_comm]
  congr 1; exact Finset.sum_congr rfl fun j _ ↦ by
    rw [MvPolynomial.refSimplexNode_apply_of_pos hk, principalWeights_castSucc_of_pos hk]

@[simp]
theorem refAffineEquiv_symm_principalNode {d k : ℕ} (S : Affine.Simplex ℝ E d)
    (hdim : Module.finrank ℝ E = d) (hk : 0 < k) (α : MvPolynomial.PrincipalLattice d k) :
    (S.refAffineEquiv hdim).symm (S.principalNode α) = MvPolynomial.refSimplexNode α := by
  rw [← S.refAffineEquiv_refSimplexNode hdim hk α, AffineEquiv.symm_apply_apply]

end EdgeChart

/-! ### 3. Arbitrary-Dimension Bos's Theorem and 1D Degree-LE Correspondence -/

section BosUnisolvency

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]

/-- **Bos's Unisolvency Theorem (arbitrary dimension and degree)**: for any finite-dimensional
real vector space `E` of dimension `d`, any nondegenerate affine `d`-simplex `S`, and any `k : ℕ`,
point evaluation at `S.principalNode` is unisolvent on `Module.polyFunSubmodule E k`. -/
theorem isUnisolvent_polyFunSubmodule_principalNode {d : ℕ} (S : Affine.Simplex ℝ E d)
    (hdim : Module.finrank ℝ E = d) (k : ℕ) :
    (Module.polyFunSubmodule E k).IsUnisolvent
      (fun α : MvPolynomial.PrincipalLattice d k ↦ LinearMap.proj (S.principalNode α)) := by
  by_cases hk : k = 0
  · subst hk
    have : Unique (MvPolynomial.PrincipalLattice d 0) :=
      ⟨⟨default⟩, fun α ↦ Subsingleton.elim α default⟩
    let x : MvPolynomial.PrincipalLattice d 0 → (Fin d → ℝ) :=
      fun α ↦ (S.refAffineEquiv hdim).symm (S.principalNode α)
    simpa [x] using (Module.isUnisolvent_polyFunSubmodule_iff_of_affineEquiv
      (S.refAffineEquiv hdim).symm x 0).mpr (MvPolynomial.isUnisolvent_restrictTotalDegree_zero x)
  · have hkpos : 0 < k := Nat.pos_of_ne_zero hk
    have hk' : (Module.polyFunSubmodule E k).IsUnisolvent
        (fun α : MvPolynomial.PrincipalLattice d k ↦
          LinearMap.proj (S.refAffineEquiv hdim (MvPolynomial.refSimplexNode α))) :=
      (Module.isUnisolvent_polyFunSubmodule_iff_of_affineEquiv
        (S.refAffineEquiv hdim).symm MvPolynomial.refSimplexNode k).mpr
        (MvPolynomial.isUnisolvent_restrictTotalDegree_refSimplexNode d k)
    simpa [S.refAffineEquiv_refSimplexNode hdim hkpos] using hk'

/-- **Bos's Unisolvency Theorem in `EuclideanSpace ℝ (Fin d)`**. -/
theorem isUnisolvent_polyFunSubmodule_euclidean_principalNode {d : ℕ}
    (S : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) (k : ℕ) :
    (Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) k).IsUnisolvent
      (fun α : MvPolynomial.PrincipalLattice d k ↦ LinearMap.proj (S.principalNode α)) :=
  S.isUnisolvent_polyFunSubmodule_principalNode finrank_euclideanSpace_fin k

/-- Any `f ∈ Module.polyFunSubmodule E k` vanishing on `S.principalNode` is zero. -/
theorem eq_zero_of_forall_apply_principalNode_eq_zero {d : ℕ} (S : Affine.Simplex ℝ E d)
    (hdim : Module.finrank ℝ E = d) {k : ℕ} {f : E → ℝ} (hf : f ∈ Module.polyFunSubmodule E k)
    (hzero : ∀ α : MvPolynomial.PrincipalLattice d k, f (S.principalNode α) = 0) : f = 0 :=
  (S.isUnisolvent_polyFunSubmodule_principalNode hdim k).eq_of_forall_apply_eq
    hf (Submodule.zero_mem _) fun α ↦ by simpa using hzero α

/-- **Unique polynomial interpolation on general simplices**. -/
theorem existsUnique_polyFunSubmodule_eq_on_principalNode {d : ℕ} (S : Affine.Simplex ℝ E d)
    (hdim : Module.finrank ℝ E = d) (k : ℕ) (y : MvPolynomial.PrincipalLattice d k → ℝ) :
    ∃! f : E → ℝ, f ∈ Module.polyFunSubmodule E k ∧
      ∀ α : MvPolynomial.PrincipalLattice d k, f (S.principalNode α) = y α := by
  obtain ⟨⟨f, hf⟩, hval, huniq⟩ := Submodule.isUnisolvent_iff_existsUnique.mp
    (S.isUnisolvent_polyFunSubmodule_principalNode hdim k) y
  exact ⟨f, ⟨hf, hval⟩, fun g ⟨hg, hgv⟩ ↦ congrArg Subtype.val (huniq ⟨g, hg⟩ hgv)⟩

/-- Euclidean specialization of `eq_zero_of_forall_apply_principalNode_eq_zero`. -/
theorem eq_zero_of_forall_apply_euclidean_principalNode_eq_zero {d : ℕ}
    (S : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) {k : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : f ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) k)
    (hzero : ∀ α : MvPolynomial.PrincipalLattice d k, f (S.principalNode α) = 0) : f = 0 :=
  S.eq_zero_of_forall_apply_principalNode_eq_zero finrank_euclideanSpace_fin hf hzero

/-- **Unique polynomial interpolation on Euclidean simplices**. -/
theorem existsUnique_polyFunSubmodule_euclidean_eq_on_principalNode {d : ℕ}
    (S : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) (k : ℕ)
    (y : MvPolynomial.PrincipalLattice d k → ℝ) :
    ∃! f : EuclideanSpace ℝ (Fin d) → ℝ,
      f ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) k ∧
        ∀ α : MvPolynomial.PrincipalLattice d k, f (S.principalNode α) = y α :=
  S.existsUnique_polyFunSubmodule_eq_on_principalNode finrank_euclideanSpace_fin k y

/-- For `0 < k`, the `α`-th Ciarlet dual nodal basis function of `S` is the affine pullback of
`MvPolynomial.simplicialRefLagrange α`. -/
@[simp]
theorem coe_nodalBasis_polyFunSubmodule_principalNode {d k : ℕ} (S : Affine.Simplex ℝ E d)
    (hdim : Module.finrank ℝ E = d) (hk : 0 < k) (α : MvPolynomial.PrincipalLattice d k) :
    ((S.isUnisolvent_polyFunSubmodule_principalNode hdim k).nodalBasis α : E → ℝ) =
      fun x ↦ MvPolynomial.eval ((S.refAffineEquiv hdim).symm x)
        (MvPolynomial.simplicialRefLagrange α) := by
  let q : E → ℝ := fun x ↦
    MvPolynomial.eval ((S.refAffineEquiv hdim).symm x) (MvPolynomial.simplicialRefLagrange α)
  have hqmem : q ∈ Module.polyFunSubmodule E k :=
    (Module.mem_polyFunSubmodule_iff_of_affineEquiv (S.refAffineEquiv hdim).symm).mpr
      ⟨MvPolynomial.simplicialRefLagrange α,
        MvPolynomial.simplicialRefLagrange_mem_restrictTotalDegree α, fun _ ↦ rfl⟩
  have hq := (S.isUnisolvent_polyFunSubmodule_principalNode hdim k).eq_nodalBasis_of_kronecker
    (q := ⟨q, hqmem⟩)
    (by change q (S.principalNode α) = 1; simp [q, S.refAffineEquiv_symm_principalNode hdim hk])
    fun β hne ↦ by
      change q (S.principalNode β) = 0
      simpa [q, S.refAffineEquiv_symm_principalNode hdim hk] using
        MvPolynomial.eval_simplicialRefLagrange_of_ne hne
  exact (congrArg Subtype.val hq).symm

end BosUnisolvency

end Affine.Simplex

namespace Polynomial

/-- Under `MvPolynomial.uniqueAlgEquiv ℝ (Fin 1)`, total degree `≤ k` matches `degreeLE ℝ k`. -/
theorem mem_restrictTotalDegree_fin_one_iff_uniqueAlgEquiv {k : ℕ} {q : MvPolynomial (Fin 1) ℝ} :
    q ∈ MvPolynomial.restrictTotalDegree (Fin 1) ℝ k ↔
      (MvPolynomial.uniqueAlgEquiv ℝ (Fin 1)) q ∈ degreeLE ℝ k := by
  rw [MvPolynomial.mem_restrictTotalDegree, mem_degreeLE, degree_le_iff_coeff_zero]
  simp_rw [Nat.cast_lt]
  refine ⟨fun h n hn ↦ ?_, fun h ↦ Finset.sup_le fun d hd ↦ ?_⟩
  · rw [MvPolynomial.coeff_uniqueAlgEquiv]
    exact MvPolynomial.coeff_eq_zero_of_totalDegree_lt
      (h.trans_lt (by rw [← Finsupp.degree_apply, Finsupp.degree_single]; exact hn))
  · by_contra! hlt
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_one] at hlt
    exact (MvPolynomial.mem_support_iff.mp hd)
      (by rw [Finsupp.unique_single d, ← MvPolynomial.coeff_uniqueAlgEquiv]; exact h (d 0) hlt)

theorem eval_uniqueAlgEquiv_fin_one (q : MvPolynomial (Fin 1) ℝ) (x : ℝ) :
    ((MvPolynomial.uniqueAlgEquiv ℝ (Fin 1)) q).eval x =
      MvPolynomial.eval (fun _ : Fin 1 ↦ x) q := by
  have hcomp : (evalRingHom x).comp (MvPolynomial.uniqueAlgEquiv ℝ (Fin 1)).toRingHom =
      MvPolynomial.eval (fun _ : Fin 1 ↦ x) := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp
    · intro i; simp [Subsingleton.elim i 0]
  exact congrArg (fun f : MvPolynomial (Fin 1) ℝ →+* ℝ ↦ f q) hcomp

/-- Over `ℝ`, `Module.polyFunSubmodule ℝ k` consists of `x ↦ p.eval x` for `p ∈ degreeLE ℝ k`. -/
theorem mem_polyFunSubmodule_real_iff {k : ℕ} {f : ℝ → ℝ} :
    f ∈ Module.polyFunSubmodule ℝ k ↔ ∃ p ∈ degreeLE ℝ k, ∀ x : ℝ, f x = p.eval x := by
  let e : ℝ ≃ₗ[ℝ] (Fin 1 → ℝ) := (LinearEquiv.funUnique (Fin 1) ℝ ℝ).symm
  have he : ∀ x : ℝ, e x = fun _ : Fin 1 ↦ x := fun x ↦ by ext; rfl
  rw [Module.mem_polyFunSubmodule_iff_of_linearEquiv e]
  refine ⟨fun ⟨q, hq, hfq⟩ ↦ ⟨MvPolynomial.uniqueAlgEquiv ℝ (Fin 1) q,
      mem_restrictTotalDegree_fin_one_iff_uniqueAlgEquiv.mp hq,
      fun x ↦ by rw [hfq x, he x, eval_uniqueAlgEquiv_fin_one]⟩,
    fun ⟨p, hp, hfp⟩ ↦ ⟨(MvPolynomial.uniqueAlgEquiv ℝ (Fin 1)).symm p,
      by rwa [mem_restrictTotalDegree_fin_one_iff_uniqueAlgEquiv, AlgEquiv.apply_symm_apply],
      fun x ↦ by rw [hfp x, he x, ← eval_uniqueAlgEquiv_fin_one, AlgEquiv.apply_symm_apply]⟩⟩

/-- **1D Simplicial Bos Unisolvency on `Polynomial.degreeLE`**: for any `S : Affine.Simplex ℝ ℝ 1`
and `k : ℕ`, `Polynomial.leval` at `S.principalNode` is unisolvent on `Polynomial.degreeLE ℝ k`. -/
theorem isUnisolvent_degreeLE_principalNode (S : Affine.Simplex ℝ ℝ 1) (k : ℕ) :
    (degreeLE ℝ k).IsUnisolvent
      (fun α : MvPolynomial.PrincipalLattice 1 k ↦ leval (S.principalNode α)) := by
  let evalFun : ℝ[X] →ₗ[ℝ] (ℝ → ℝ) :=
    { toFun := fun p x ↦ p.eval x, map_add' := fun p q ↦ by ext x; simp,
      map_smul' := fun c p ↦ by ext x; simp }
  have hmap : (degreeLE ℝ k).map evalFun = Module.polyFunSubmodule ℝ k := by
    ext f; rw [Submodule.mem_map, mem_polyFunSubmodule_real_iff]
    exact ⟨fun ⟨p, hp, h⟩ ↦ ⟨p, hp, fun x ↦ h ▸ rfl⟩,
      fun ⟨p, hp, h⟩ ↦ ⟨p, hp, by ext x; exact (h x).symm⟩⟩
  let eL := ((degreeLE ℝ k).equivMapOfInjective evalFun
    fun _ _ h ↦ Polynomial.funext fun x ↦ congrFun h x).trans (LinearEquiv.ofEq _ _ hmap)
  rw [Submodule.isUnisolvent_iff,
    ← show ((Module.polyFunSubmodule ℝ k).nodalEvalMap fun α ↦ LinearMap.proj (S.principalNode α))
      ∘ eL = (degreeLE ℝ k).nodalEvalMap fun α ↦ leval (S.principalNode α) from rfl,
    Function.Bijective.of_comp_iff _ eL.bijective]
  exact S.isUnisolvent_polyFunSubmodule_principalNode (Module.finrank_self ℝ) k

/-- A univariate polynomial in `degreeLE ℝ k` vanishing on `S.principalNode` is zero. -/
theorem eq_zero_of_forall_eval_principalNode_eq_zero (S : Affine.Simplex ℝ ℝ 1) {k : ℕ}
    {p : ℝ[X]} (hp : p ∈ degreeLE ℝ k)
    (hzero : ∀ α : MvPolynomial.PrincipalLattice 1 k, p.eval (S.principalNode α) = 0) : p = 0 :=
  (isUnisolvent_degreeLE_principalNode S k).eq_of_forall_apply_eq
    hp (Submodule.zero_mem _) fun α ↦ by simpa using hzero α

end Polynomial

/-! ### 4. Low-Dimensional Simplices (`d = 1, 2, 3`) and Collinearity Witness -/

namespace Affine.Simplex

section LowDim

/-- The two vertices of any nondegenerate `1`-simplex are distinct. -/
theorem points_zero_ne_points_one {V P : Type*} [AddCommGroup V] [Module ℝ V] [AffineSpace V P]
    (S : Affine.Simplex ℝ P 1) : S.points 0 ≠ S.points 1 :=
  S.independent.injective.ne (by decide : (0 : Fin 2) ≠ 1)

/-- Closed interior characterization of a `1`-simplex in `ℝ`. -/
@[simp]
theorem closedInterior_fin_one (S : Affine.Simplex ℝ ℝ 1) :
    S.closedInterior = Set.Icc (min (S.points 0) (S.points 1)) (max (S.points 0) (S.points 1)) := by
  have hrange : Set.range S.points = {S.points 0, S.points 1} := by
    ext x; simp [Fin.exists_fin_two, eq_comm]
  rw [← S.convexHull_eq_closedInterior, hrange, convexHull_pair, segment_eq_Icc']

/-- Principal lattice node formula on any `1`-simplex `S` in `E` for `0 < k`. -/
theorem principalNode_fin_one_of_pos {E : Type*} [AddCommGroup E] [Module ℝ E]
    (S : Affine.Simplex ℝ E 1) {k : ℕ} (hk : 0 < k) (α : MvPolynomial.PrincipalLattice 1 k) :
    S.principalNode α = S.points 0 +
      ((MvPolynomial.barycentricSlack α : ℝ) / (k : ℝ)) • (S.points 1 - S.points 0) := by
  have hsum : (α.val 0 : ℝ) + (MvPolynomial.barycentricSlack α : ℝ) = (k : ℝ) := by
    exact_mod_cast (by simpa using MvPolynomial.sum_add_barycentricSlack α :
      α.val 0 + MvPolynomial.barycentricSlack α = k)
  rw [S.principalNode_eq_sum_smul α, Fin.sum_univ_two]
  change principalWeights 1 k α (Fin.castSucc 0) • S.points 0 +
      principalWeights 1 k α (Fin.last 1) • S.points 1 = _
  rw [principalWeights_castSucc_of_pos hk α 0, principalWeights_last_of_pos hk α,
    show (α.val 0 : ℝ) / (k : ℝ) = 1 - (MvPolynomial.barycentricSlack α : ℝ) / (k : ℝ) by
      rw [one_sub_div (Nat.cast_ne_zero.mpr hk.ne'), ← hsum, add_sub_cancel_right],
    sub_smul, one_smul, smul_sub]
  abel

/-- Construct a `1`-simplex in `ℝ` from distinct endpoints `a ≠ b`. -/
def intervalSimplex (a b : ℝ) (hab : a ≠ b) : Affine.Simplex ℝ ℝ 1 where
  points := ![a, b]
  independent := by
    rw [affineIndependent_iff_linearIndependent_vsub ℝ ![a, b] 0,
      ← linearIndependent_equiv (finSuccAboveEquiv (0 : Fin 2))]
    refine Fintype.linearIndependent_iff.mpr fun g hg j ↦ ?_
    fin_cases j; simpa [finSuccAboveEquiv_apply, sub_ne_zero.mpr hab.symm] using hg

@[simp]
theorem intervalSimplex_points_zero (a b : ℝ) (hab : a ≠ b) :
    (intervalSimplex a b hab).points 0 = a := rfl

@[simp]
theorem intervalSimplex_points_one (a b : ℝ) (hab : a ≠ b) :
    (intervalSimplex a b hab).points 1 = b := rfl

theorem intervalSimplex_closedInterior (a b : ℝ) (hab : a ≠ b) :
    (intervalSimplex a b hab).closedInterior = Set.Icc (min a b) (max a b) := by simp

/-- Each `j ≤ k` (`0 < k`) realizes `a + (j / k) * (b - a)` as a principal node on `[a, b]`. -/
theorem principalNode_intervalSimplex_of_pos (a b : ℝ) (hab : a ≠ b) {k j : ℕ} (hk : 0 < k)
    (hj : j ≤ k) :
    (intervalSimplex a b hab).principalNode
        (⟨fun _ ↦ k - j, by simp⟩ : MvPolynomial.PrincipalLattice 1 k) =
      a + ((j : ℝ) / (k : ℝ)) * (b - a) := by
  have hslack : MvPolynomial.barycentricSlack
      (⟨fun _ ↦ k - j, by simp⟩ : MvPolynomial.PrincipalLattice 1 k) = j := by
    rw [MvPolynomial.barycentricSlack_def]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]; omega
  rw [principalNode_fin_one_of_pos _ hk, hslack]; simp [smul_eq_mul]

/-- The vertex set `Finset.univ.image S.points` of a `d`-simplex has cardinality `d + 1`. -/
theorem card_image_points {V P : Type*} [AddCommGroup V] [Module ℝ V] [AffineSpace V P]
    [DecidableEq P] {d : ℕ} (S : Affine.Simplex ℝ P d) :
    (Finset.univ.image S.points).card = d + 1 := by
  rw [Finset.card_image_of_injective Finset.univ S.independent.injective, Finset.card_univ,
    Fintype.card_fin]

/-- Nondegenerate `1`-, `2`-, and `3`-simplices have `2`, `3`, and `4` distinct vertices. -/
theorem card_image_points_low_dim {V P : Type*} [AddCommGroup V] [Module ℝ V] [AffineSpace V P]
    [DecidableEq P] (S₁ : Affine.Simplex ℝ P 1) (S₂ : Affine.Simplex ℝ P 2)
    (S₃ : Affine.Simplex ℝ P 3) :
    (Finset.univ.image S₁.points).card = 2 ∧ (Finset.univ.image S₂.points).card = 3 ∧
      (Finset.univ.image S₃.points).card = 4 :=
  ⟨S₁.card_image_points, S₂.card_image_points, S₃.card_image_points⟩

end LowDim

end Affine.Simplex

namespace Module

/-- **Positive planar witness**: `polyFunSubmodule (EuclideanSpace ℝ (Fin 2)) 1` admits a 3-node
unisolvent principal lattice on a triangle in `EuclideanSpace ℝ (Fin 2)`. -/
theorem exists_unisolvent_polyFunSubmodule_euclidean_two :
    ∃ S : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2,
      (polyFunSubmodule (EuclideanSpace ℝ (Fin 2)) 1).IsUnisolvent
        (fun α : MvPolynomial.PrincipalLattice 2 1 ↦ LinearMap.proj (S.principalNode α)) := by
  let v : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
    ![0, EuclideanSpace.single 0 (1 : ℝ), EuclideanSpace.single 1 (1 : ℝ)]
  have hind : AffineIndependent ℝ v := by
    rw [affineIndependent_iff_linearIndependent_vsub ℝ v 0,
      ← linearIndependent_equiv (finSuccAboveEquiv (0 : Fin 3))]
    refine Fintype.linearIndependent_iff.mpr fun g hg j ↦ ?_
    have hj := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u j) hg
    fin_cases j <;> simpa [v, Fin.sum_univ_two, finSuccAboveEquiv_apply] using hj
  exact ⟨⟨v, hind⟩, (⟨v, hind⟩ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2)
    |>.isUnisolvent_polyFunSubmodule_euclidean_principalNode 1⟩

/-- **Negative collinear witness**: three distinct collinear points in
`EuclideanSpace ℝ (Fin 2)` fail unisolvency on `polyFunSubmodule (EuclideanSpace ℝ (Fin 2)) 1`. -/
theorem exists_injective_collinear_not_unisolvent_polyFunSubmodule_euclidean_two :
    ∃ x : Fin 3 → EuclideanSpace ℝ (Fin 2), Function.Injective x ∧ Collinear ℝ (Set.range x) ∧
      ¬ (polyFunSubmodule (EuclideanSpace ℝ (Fin 2)) 1).IsUnisolvent
          (fun i ↦ LinearMap.proj (x i)) := by
  let x : Fin 3 → EuclideanSpace ℝ (Fin 2) := fun i ↦ EuclideanSpace.single 0 (i.val : ℝ)
  refine ⟨x, fun i₁ i₂ h ↦ Fin.ext <| by simpa [x, PiLp.single_apply] using
      (congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 0) h), ?_, fun h ↦ ?_⟩
  · rw [collinear_iff_exists_forall_eq_smul_vadd]
    exact ⟨0, EuclideanSpace.single 0 (1 : ℝ), fun _ ⟨i, hi⟩ ↦
      ⟨(i.val : ℝ), by subst hi; ext j; fin_cases j <;> simp [x]⟩⟩
  · let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun u ↦ u 1
    have hf : f ∈ polyFunSubmodule (EuclideanSpace ℝ (Fin 2)) 1 :=
      (mem_polyFunSubmodule_euclidean_iff).mpr ⟨MvPolynomial.X 1,
        (MvPolynomial.mem_restrictTotalDegree (Fin 2) 1 _).mpr (MvPolynomial.totalDegree_X 1).le,
        fun u ↦ by simp [f]⟩
    have h1 := congrFun (h.eq_of_forall_apply_eq hf (Submodule.zero_mem _) fun i ↦ by simp [f, x])
      (EuclideanSpace.single 1 (1 : ℝ))
    simp [f] at h1

end Module

end
