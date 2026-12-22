module

public import PaperLib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import TauCeti.Analysis.Matrix.Entropy
public import TauCeti.Analysis.Matrix.Kronecker
public import TauCeti.LinearAlgebra.Matrix.Trace.Partial

import PaperLib.InformationTheory.QuantumEntropy.Gibbs
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.ConjSqrt
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Analysis.Normed.Algebra.MatrixExponential
import TauCeti.Topology.Instances.Matrix

/-!
# Multipartite Quantum Matrix Operations, Multi-Factor Kronecker Calculus, and Support Localization

Finite-dimensional multipartite matrix calculus on `∀ j : ι, α j` over rings, star rings, and
`RCLike` fields (`ℝ` or `ℂ`).

## Main declarations
* `Matrix.piSplitRight`, `Matrix.sitePerm`, `Matrix.subsystemLift`, `Matrix.marginal`: site
  isolation, single-site lifts `I_{-i} ⊗ A`, partial trace marginals `Tr_{-i}(Γ)`, and duality.
* `Matrix.piKronecker`, `Matrix.multiKroneckerSum`: multi-factor Kronecker products and sums,
  `Matrix.exp_kroneckerSum`, `Matrix.exp_multiKroneckerSum`, `Matrix.PosDef.cfc_log_piKronecker`,
  and `Matrix.multiKroneckerSum_eq_zero_iff`.
* `Matrix.SupportIdx`, `Matrix.supportIsometry`, `Matrix.supportState`, `Matrix.piIsometry`,
  `Matrix.support_localization_of_marginals`, `Matrix.exists_multipartite_witnesses`: kernel-support
  compression, multipartite support localization, and `Fin 2 → Fin 2` witnesses.

## References

* Michał Białończyk, Fernando Javier Gómez-Ruiz, Adolfo del Campo, *Uhlmann Fidelity and
  Fidelity Susceptibility for Integrable Spin Chains at Finite Temperature: Exact Results*,
  arXiv:2105.05055 (2021) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open NormedSpace
open scoped ComplexOrder Kronecker MatrixOrder

namespace Matrix

/-! ### 1. Site-isolation splitting and permutation isomorphism -/
section SiteSplit
variable {ι : Type*} {α : ι → Type*} [DecidableEq ι]
/-- Canonical equivalence splitting a dependent family `∀ j : ι, α j` into all coordinates
other than `i` on the left and coordinate `i` on the right. -/
def piSplitRight (i : ι) (α : ι → Type*) :
    (∀ j, α j) ≃ (∀ j : {j : ι // j ≠ i}, α j) × α i :=
  (Equiv.piSplitAt i α).trans (Equiv.prodComm _ _)

/-- Definitional expansion of `Matrix.piSplitRight`. -/
theorem piSplitRight_def (i : ι) (α : ι → Type*) :
    piSplitRight i α = (Equiv.piSplitAt i α).trans (Equiv.prodComm _ _) := by rfl

@[simp, grind =] theorem piSplitRight_apply_fst (i : ι) (σ : ∀ j, α j) :
    (piSplitRight i α σ).1 = fun j : {j : ι // j ≠ i} ↦ σ j.val := by rfl

@[simp, grind =] theorem piSplitRight_apply_snd (i : ι) (σ : ∀ j, α j) :
    (piSplitRight i α σ).2 = σ i := by rfl

@[simp, grind =] theorem piSplitRight_symm_apply_self (i : ι)
    (τ : ∀ j : {j : ι // j ≠ i}, α j) (a : α i) :
    (piSplitRight i α).symm (τ, a) i = a := by simp [piSplitRight_def]

@[simp, grind =] theorem piSplitRight_symm_apply_ne {i j : ι} (hj : j ≠ i)
    (τ : ∀ k : {k : ι // k ≠ i}, α k) (a : α i) :
    (piSplitRight i α).symm (τ, a) j = τ ⟨j, hj⟩ := by simp [piSplitRight_def, hj]

/-- Reindex a square matrix on `∀ j, α j` to `(∀ j : {j : ι // j ≠ i}, α j) × α i` by
isolating site `i` on the right. -/
def sitePerm {R : Type*} (i : ι) (X : Matrix (∀ j, α j) (∀ j, α j) R) :
    Matrix ((∀ j : {j : ι // j ≠ i}, α j) × α i)
      ((∀ j : {j : ι // j ≠ i}, α j) × α i) R :=
  X.submatrix (piSplitRight i α).symm (piSplitRight i α).symm

/-- Definitional expansion of `Matrix.sitePerm`. -/
theorem sitePerm_def {R : Type*} (i : ι) (X : Matrix (∀ j, α j) (∀ j, α j) R) :
    sitePerm i X = X.submatrix (piSplitRight i α).symm (piSplitRight i α).symm := by rfl

@[simp, grind =] theorem sitePerm_apply {R : Type*} (i : ι)
    (X : Matrix (∀ j, α j) (∀ j, α j) R) (p q : (∀ j : {j : ι // j ≠ i}, α j) × α i) :
    sitePerm i X p q = X ((piSplitRight i α).symm p) ((piSplitRight i α).symm q) := by rfl

private lemma sitePerm_injective {R : Type*} (i : ι) :
    Function.Injective (sitePerm (R := R) (α := α) i) := fun _ _ h ↦
  submatrix_injective (piSplitRight i α).symm.surjective (piSplitRight i α).symm.surjective h

@[simp] theorem sitePerm_zero {R : Type*} [Zero R] (i : ι) :
    sitePerm i (0 : Matrix (∀ j, α j) (∀ j, α j) R) = 0 := by ext; simp

@[simp] theorem sitePerm_one {R : Type*} [Zero R] [One R] [Fintype ι] [∀ j, DecidableEq (α j)]
    (i : ι) : sitePerm i (1 : Matrix (∀ j, α j) (∀ j, α j) R) = 1 := by
  ext p q; simp [Matrix.one_apply]

@[simp] theorem sitePerm_add {R : Type*} [Add R] (i : ι)
    (X Y : Matrix (∀ j, α j) (∀ j, α j) R) :
    sitePerm i (X + Y) = sitePerm i X + sitePerm i Y := by ext; simp

@[simp] theorem sitePerm_sub {R : Type*} [Sub R] (i : ι)
    (X Y : Matrix (∀ j, α j) (∀ j, α j) R) :
    sitePerm i (X - Y) = sitePerm i X - sitePerm i Y := by ext; simp

@[simp] theorem sitePerm_smul {S R : Type*} [SMul S R] (i : ι) (c : S)
    (X : Matrix (∀ j, α j) (∀ j, α j) R) :
    sitePerm i (c • X) = c • sitePerm i X := by ext; simp

@[simp] theorem sitePerm_conjTranspose {R : Type*} [Star R] (i : ι)
    (X : Matrix (∀ j, α j) (∀ j, α j) R) : sitePerm i Xᴴ = (sitePerm i X)ᴴ := by ext; simp

theorem sitePerm_mul {R : Type*} [NonUnitalNonAssocSemiring R] [Fintype ι] [∀ j, Fintype (α j)]
    (i : ι) (X Y : Matrix (∀ j, α j) (∀ j, α j) R) :
    sitePerm i (X * Y) = sitePerm i X * sitePerm i Y := by
  ext p q; simp only [sitePerm_apply, Matrix.mul_apply]
  exact (Equiv.sum_comp (piSplitRight i α).symm _).symm

@[simp] theorem trace_sitePerm {R : Type*} [AddCommMonoid R] [Fintype ι] [∀ j, Fintype (α j)]
    (i : ι) (X : Matrix (∀ j, α j) (∀ j, α j) R) : (sitePerm i X).trace = X.trace := by
  simp only [trace, diag_apply, sitePerm_apply]
  exact Equiv.sum_comp (piSplitRight i α).symm fun σ ↦ X σ σ

@[simp] theorem isHermitian_sitePerm_iff {R : Type*} [Star R] (i : ι)
    (X : Matrix (∀ j, α j) (∀ j, α j) R) : (sitePerm i X).IsHermitian ↔ X.IsHermitian :=
  ⟨fun h ↦ sitePerm_injective i (by simpa [IsHermitian, sitePerm_conjTranspose] using h),
    fun h ↦ by rw [IsHermitian, ← sitePerm_conjTranspose, h.eq]⟩

@[simp] theorem posSemidef_sitePerm_iff {R : Type*} [Ring R] [PartialOrder R] [StarRing R]
    (i : ι) (X : Matrix (∀ j, α j) (∀ j, α j) R) :
    (sitePerm i X).PosSemidef ↔ X.PosSemidef := by
  simpa only [sitePerm_def] using posSemidef_submatrix_equiv (M := X) (piSplitRight i α).symm

@[simp] theorem posDef_sitePerm_iff {R : Type*} [Ring R] [PartialOrder R] [StarRing R]
    (i : ι) (X : Matrix (∀ j, α j) (∀ j, α j) R) : (sitePerm i X).PosDef ↔ X.PosDef :=
  ⟨fun h ↦ by simpa only [sitePerm_def, submatrix_submatrix, Equiv.symm_comp_self,
    submatrix_id_id] using h.submatrix (piSplitRight i α).injective,
   fun h ↦ h.submatrix (piSplitRight i α).symm.injective⟩
end SiteSplit

section SiteSplitAnalysis
variable {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι]
  {α : ι → Type*} [∀ j, Fintype (α j)] [∀ j, DecidableEq (α j)] [RCLike 𝕜]
private lemma exp_submatrix_equiv {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] (e : n ≃ m) (X : Matrix m m 𝕜) :
    exp (X.submatrix e e) = (exp X).submatrix e e := by
  ext p q
  refine exp_apply_eq_of_forall_pow_apply_eq (X.submatrix e e) X p q (e p) (e q) fun k ↦ ?_
  have hpow : (X.submatrix e e) ^ k = (X ^ k).submatrix e e := by
    induction k with
    | zero => ext a b; simp [submatrix_apply, Matrix.one_apply, e.injective.eq_iff]
    | succ k ih =>
      rw [pow_succ, pow_succ, ih]; ext a b; simp only [submatrix_apply, Matrix.mul_apply]
      exact Equiv.sum_comp e fun j ↦ (X ^ k) (e a) j * X j (e b)
  rw [hpow, submatrix_apply]

private lemma exp_kronecker_one {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] (A : Matrix m m 𝕜) :
    exp (A ⊗ₖ (1 : Matrix n n 𝕜)) = exp A ⊗ₖ (1 : Matrix n n 𝕜) := by
  have hpow (k : ℕ) :
      (A ⊗ₖ (1 : Matrix n n 𝕜)) ^ k = (A ^ k) ⊗ₖ (1 : Matrix n n 𝕜) := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, pow_succ, ih, ← mul_kronecker_mul, Matrix.mul_one]
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  have hsum := exp_series_hasSum_exp_apply
    (A ⊗ₖ (1 : Matrix n n 𝕜)) (i₁, i₂) (j₁, j₂)
  simp_rw [hpow, kronecker_apply, Matrix.one_apply] at hsum ⊢
  by_cases hij : i₂ = j₂ <;>
    simp only [hij, ↓reduceIte, mul_one, mul_zero, smul_zero] at hsum ⊢
  · exact hsum.unique (exp_series_hasSum_exp_apply A i₁ j₁)
  · exact hsum.unique hasSum_zero

private lemma exp_one_kronecker {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] (B : Matrix n n 𝕜) :
    exp ((1 : Matrix m m 𝕜) ⊗ₖ B) = (1 : Matrix m m 𝕜) ⊗ₖ exp B := by
  rw [← submatrix_prodComm_kronecker B (1 : Matrix m m 𝕜), exp_submatrix_equiv,
    exp_kronecker_one, submatrix_prodComm_kronecker]

private def sitePermStarAlgEquiv (i : ι) :
    Matrix (∀ j, α j) (∀ j, α j) 𝕜 ≃⋆ₐ[ℝ]
      Matrix ((∀ j : {j : ι // j ≠ i}, α j) × α i)
        ((∀ j : {j : ι // j ≠ i}, α j) × α i) 𝕜 where
  toFun := sitePerm i; invFun Y := Y.submatrix (piSplitRight i α) (piSplitRight i α)
  left_inv X := by ext σ τ; simp
  right_inv Y := by ext p q; simp
  map_mul' := sitePerm_mul i; map_add' := sitePerm_add i
  map_smul' c X := by simp
  map_star' X := (sitePerm_conjTranspose i X).symm

/-- The matrix exponential commutes with `Matrix.sitePerm`. -/
@[simp] theorem exp_sitePerm (i : ι) (X : Matrix (∀ j, α j) (∀ j, α j) 𝕜) :
    exp (sitePerm i X) = sitePerm i (exp X) := exp_submatrix_equiv (piSplitRight i α).symm X

/-- The continuous functional calculus commutes with `Matrix.sitePerm`. -/
@[simp] theorem cfc_sitePerm (i : ι) (f : ℝ → ℝ)
    (X : Matrix (∀ j, α j) (∀ j, α j) 𝕜) :
    cfc f (sitePerm i X) = sitePerm i (cfc f X) := by
  by_cases hX : IsSelfAdjoint X
  · exact (StarAlgHom.map_cfc (sitePermStarAlgEquiv (α := α) (𝕜 := 𝕜) i).toStarAlgHom f X
      (X.finite_real_spectrum.continuousOn f) (continuous_id.matrix_submatrix _ _)
      hX (hX.map _)).symm
  · have hX' : ¬ IsSelfAdjoint (sitePerm i X) := fun h ↦ hX <| by
      rw [← isHermitian_iff_isSelfAdjoint] at h ⊢; exact (isHermitian_sitePerm_iff i X).mp h
    rw [cfc_apply_of_not_predicate X hX, cfc_apply_of_not_predicate _ hX', sitePerm_zero]

/-- The trace of `cfc f (sitePerm i X)` equals the trace of `cfc f X`. -/
theorem trace_cfc_sitePerm (i : ι) (f : ℝ → ℝ)
    (X : Matrix (∀ j, α j) (∀ j, α j) 𝕜) :
    (cfc f (sitePerm i X)).trace = (cfc f X).trace := by rw [cfc_sitePerm, trace_sitePerm]

/-- The real spectrum of `sitePerm i X` coincides with the real spectrum of `X`. -/
@[simp] theorem spectrum_sitePerm (i : ι) (X : Matrix (∀ j, α j) (∀ j, α j) 𝕜) :
    spectrum ℝ (sitePerm i X) = spectrum ℝ X :=
  AlgEquiv.spectrum_eq (reindexAlgEquiv ℝ 𝕜 (piSplitRight i α)) X

/-- `Matrix.sitePerm` preserves the Euclidean `ℓ²` operator norm of `toEuclideanCLM`. -/
@[simp] theorem l2OpNorm_sitePerm (i : ι) (X : Matrix (∀ j, α j) (∀ j, α j) 𝕜) :
    ‖toEuclideanCLM (n := (∀ j : {j : ι // j ≠ i}, α j) × α i) (𝕜 := 𝕜)
        (sitePerm i X)‖ =
      ‖toEuclideanCLM (n := ∀ j, α j) (𝕜 := 𝕜) X‖ := by
  let U := LinearIsometryEquiv.piLpCongrLeft 2 𝕜 𝕜 (piSplitRight i α).symm
  have hconj : toEuclideanCLM (n := _) (𝕜 := 𝕜) (sitePerm i X) =
      (U.symm.toContinuousLinearEquiv : _ →L[𝕜] _).comp
        ((toEuclideanCLM (n := _) (𝕜 := 𝕜) X).comp
          (U.toContinuousLinearEquiv : _ →L[𝕜] _)) := by
    ext v p; simp only [ContinuousLinearMap.comp_apply, U,
      LinearIsometryEquiv.piLpCongrLeft_symm, ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct,
      sitePerm_apply]
    change ∑ x, X ((piSplitRight i α).symm p) ((piSplitRight i α).symm x) * v.ofLp x =
      ∑ σ, X ((piSplitRight i α).symm p) σ * v.ofLp (piSplitRight i α σ)
    simpa using Equiv.sum_comp (piSplitRight i α).symm
      fun σ ↦ X ((piSplitRight i α).symm p) σ * v.ofLp (piSplitRight i α σ)
  rw [hconj, ContinuousLinearMap.opNorm_linearIsometryEquiv_comp,
    ContinuousLinearMap.opNorm_comp_linearIsometryEquiv]
end SiteSplitAnalysis

/-! ### 2. Single-site lift and partial trace marginal -/
section SubsystemLift
variable {ι R : Type*} [Fintype ι] [DecidableEq ι]
  {α : ι → Type*} [∀ j, DecidableEq (α j)]
/-- Lift a single-site matrix `A` on site `i` to the full multipartite index space by tensoring
with the identity on all other sites: `I_{-i} ⊗ A` transported back from `piSplitRight i α`. -/
def subsystemLift [MulZeroOneClass R] (i : ι) (A : Matrix (α i) (α i) R) :
    Matrix (∀ j, α j) (∀ j, α j) R :=
  ((1 : Matrix (∀ j : {j : ι // j ≠ i}, α j) (∀ j : {j : ι // j ≠ i}, α j) R) ⊗ₖ
    A).submatrix (piSplitRight i α) (piSplitRight i α)

/-- Definitional expansion of `Matrix.subsystemLift`. -/
theorem subsystemLift_def [MulZeroOneClass R] (i : ι) (A : Matrix (α i) (α i) R) :
    subsystemLift i A =
      ((1 : Matrix (∀ j : {j : ι // j ≠ i}, α j) (∀ j : {j : ι // j ≠ i}, α j) R) ⊗ₖ
        A).submatrix (piSplitRight i α) (piSplitRight i α) := by rfl

@[simp, grind =] theorem subsystemLift_apply [MulZeroOneClass R] (i : ι)
    (A : Matrix (α i) (α i) R) (σ τ : ∀ j, α j) :
    subsystemLift i A σ τ = if ∀ j, j ≠ i → σ j = τ j then A (σ i) (τ i) else 0 := by
  have hfun : ((fun j : {j : ι // j ≠ i} ↦ σ j.val) = (fun j : {j : ι // j ≠ i} ↦ τ j.val)) ↔
      ∀ j, j ≠ i → σ j = τ j := by
    simp [funext_iff]
  simp [subsystemLift_def, Matrix.one_apply, hfun]

/-- Isolating site `i` of `subsystemLift i A` produces `1 ⊗ₖ A`. -/
@[simp] theorem sitePerm_subsystemLift_self [MulZeroOneClass R] (i : ι)
    (A : Matrix (α i) (α i) R) :
    sitePerm i (subsystemLift i A) =
      (1 : Matrix (∀ j : {j : ι // j ≠ i}, α j)
        (∀ j : {j : ι // j ≠ i}, α j) R) ⊗ₖ A := by
  ext p q; simp [sitePerm_apply, subsystemLift_def]

@[simp] theorem subsystemLift_zero [MulZeroOneClass R] (i : ι) :
    subsystemLift i (0 : Matrix (α i) (α i) R) = 0 := by ext; simp

@[simp] theorem subsystemLift_one [MulZeroOneClass R] (i : ι) :
    subsystemLift i (1 : Matrix (α i) (α i) R) = 1 := by
  ext σ τ; simp only [subsystemLift_apply, Matrix.one_apply]
  by_cases h : ∀ j, j ≠ i → σ j = τ j
  · by_cases hi : σ i = τ i
    · have hst : σ = τ := funext fun j ↦ if hj : j = i then hj.symm ▸ hi else h j hj
      subst hst; simp
    · simp [hi, show σ ≠ τ from fun heq ↦ hi (congrFun heq i)]
  · simp [h, show σ ≠ τ from fun heq ↦ h fun j _ ↦ congrFun heq j]

@[simp] theorem subsystemLift_add [NonAssocSemiring R] (i : ι) (A B : Matrix (α i) (α i) R) :
    subsystemLift i (A + B) = subsystemLift i A + subsystemLift i B := by
  ext σ τ; by_cases h : ∀ j, j ≠ i → σ j = τ j <;> [simp [eq_true h]; simp [eq_false h]]

@[simp] theorem subsystemLift_sub [Ring R] (i : ι) (A B : Matrix (α i) (α i) R) :
    subsystemLift i (A - B) = subsystemLift i A - subsystemLift i B := by
  ext σ τ; by_cases h : ∀ j, j ≠ i → σ j = τ j <;> [simp [eq_true h]; simp [eq_false h]]

@[simp] theorem subsystemLift_neg [Ring R] (i : ι) (A : Matrix (α i) (α i) R) :
    subsystemLift i (-A) = -subsystemLift i A := by
  ext σ τ; by_cases h : ∀ j, j ≠ i → σ j = τ j <;> [simp [eq_true h]; simp [eq_false h]]

@[simp] theorem subsystemLift_smul {S : Type*} [MulZeroOneClass R] [SMulZeroClass S R]
    (i : ι) (c : S) (A : Matrix (α i) (α i) R) :
    subsystemLift i (c • A) = c • subsystemLift i A := by
  ext σ τ; by_cases h : ∀ j, j ≠ i → σ j = τ j <;> [simp [eq_true h]; simp [eq_false h]]

@[simp] theorem subsystemLift_mul [Semiring R] [∀ j, Fintype (α j)] (i : ι)
    (A B : Matrix (α i) (α i) R) :
    subsystemLift i (A * B) = subsystemLift i A * subsystemLift i B := by
  apply sitePerm_injective i; simp only [sitePerm_mul, sitePerm_subsystemLift_self]
  ext ⟨τ₁, a₁⟩ ⟨τ₂, a₂⟩
  by_cases h : τ₁ = τ₂ <;> simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, h]

@[simp] theorem subsystemLift_conjTranspose [NonAssocSemiring R] [StarRing R] (i : ι)
    (A : Matrix (α i) (α i) R) : subsystemLift i Aᴴ = (subsystemLift i A)ᴴ := by
  ext σ τ; simp only [subsystemLift_apply, conjTranspose_apply, apply_ite star, star_zero]
  congr 1; simp [eq_comm]

private lemma mul_subsystemLift_entry [Semiring R] [∀ j, Fintype (α j)] {i j : ι} (hij : i ≠ j)
    (X : Matrix (α i) (α i) R) (Y : Matrix (α j) (α j) R)
    (σ τ : ∀ k, α k) :
    (subsystemLift i X * subsystemLift j Y) σ τ =
      if ∀ k, k ≠ i → k ≠ j → σ k = τ k then X (σ i) (τ i) * Y (σ j) (τ j)
      else 0 := by
  simp only [Matrix.mul_apply, subsystemLift_apply, ite_mul, zero_mul, mul_ite, mul_zero]
  rw [Finset.sum_eq_single (Function.update σ i (τ i))]
  · have h1 : ∀ k, k ≠ i → σ k = Function.update σ i (τ i) k :=
      fun k hk ↦ (Function.update_of_ne hk (τ i) σ).symm
    have hiff : (∀ k, k ≠ j → Function.update σ i (τ i) k = τ k) ↔
        ∀ k, k ≠ i → k ≠ j → σ k = τ k :=
      ⟨fun h k hki hkj ↦ by simpa [Function.update_of_ne hki] using h k hkj,
       fun h k hkj ↦ if hki : k = i then by subst hki; simp
         else by simpa [Function.update_of_ne hki] using h k hki hkj⟩
    by_cases h : ∀ k, k ≠ i → k ≠ j → σ k = τ k
    · simp [eq_true h1, eq_true (hiff.mpr h), eq_true h, Function.update_of_ne hij.symm]
    · simp [eq_false (mt hiff.mp h), eq_false h]
  · intro ρ _ hne
    by_cases h1 : ∀ k, k ≠ i → σ k = ρ k
    · have h2 : ¬ ∀ k, k ≠ j → ρ k = τ k := fun h2 ↦ hne <| funext fun k ↦
        if hki : k = i then by rw [hki, Function.update_self]; exact h2 i hij
        else by rw [Function.update_of_ne hki]; exact (h1 k hki).symm
      simp [eq_false h2]
    · simp [eq_false h1]
  · simp

/-- Single-site lifts at distinct sites commute over any commutative semiring. -/
theorem commute_subsystemLift_of_ne [CommSemiring R] [∀ j, Fintype (α j)] {i j : ι}
    (hij : i ≠ j) (A : Matrix (α i) (α i) R) (B : Matrix (α j) (α j) R) :
    Commute (subsystemLift i A) (subsystemLift j B) := by
  ext σ τ; rw [mul_subsystemLift_entry hij A B, mul_subsystemLift_entry hij.symm B A]
  have hiff : (∀ k, k ≠ i → k ≠ j → σ k = τ k) ↔
      (∀ k, k ≠ j → k ≠ i → σ k = τ k) := forall_congr' fun _ ↦ forall_comm
  by_cases h : ∀ k, k ≠ i → k ≠ j → σ k = τ k
  · simp [eq_true h, eq_true (hiff.mp h), mul_comm]
  · simp [eq_false h, eq_false (mt hiff.mpr h)]

theorem IsHermitian.subsystemLift [NonAssocSemiring R] [StarRing R] (i : ι)
    {A : Matrix (α i) (α i) R} (hA : A.IsHermitian) :
    (subsystemLift i A).IsHermitian := by rw [IsHermitian, ← subsystemLift_conjTranspose, hA.eq]

theorem PosSemidef.subsystemLift {𝕜 : Type*} [RCLike 𝕜] [∀ j, Finite (α j)] (i : ι)
    {A : Matrix (α i) (α i) 𝕜} (hA : A.PosSemidef) : (subsystemLift i A).PosSemidef := by
  rw [← posSemidef_sitePerm_iff i, sitePerm_subsystemLift_self]; exact PosSemidef.one.kronecker hA

theorem PosDef.subsystemLift {𝕜 : Type*} [RCLike 𝕜] [∀ j, Finite (α j)] (i : ι)
    {A : Matrix (α i) (α i) 𝕜} (hA : A.PosDef) : (subsystemLift i A).PosDef := by
  rw [← posDef_sitePerm_iff i, sitePerm_subsystemLift_self]; exact PosDef.one.kronecker hA

theorem continuous_subsystemLift [MulZeroOneClass R] [TopologicalSpace R] (i : ι) :
    Continuous (subsystemLift (R := R) (α := α) i) := by
  refine continuous_matrix fun σ τ ↦ ?_; simp only [subsystemLift_apply]
  split_ifs <;> [exact continuous_id.matrix_elem _ _; exact continuous_const]

@[simp] theorem exp_subsystemLift {𝕜 : Type*} [RCLike 𝕜] [∀ j, Fintype (α j)] (i : ι)
    (A : Matrix (α i) (α i) 𝕜) : exp (subsystemLift i A) = subsystemLift i (exp A) := by
  apply sitePerm_injective i
  rw [← exp_sitePerm, sitePerm_subsystemLift_self, sitePerm_subsystemLift_self, exp_one_kronecker]

@[simp] theorem cfc_subsystemLift {𝕜 : Type*} [RCLike 𝕜] [∀ j, Fintype (α j)] (i : ι)
    (f : ℝ → ℝ) (A : Matrix (α i) (α i) 𝕜) :
    cfc f (subsystemLift i A) = subsystemLift i (cfc f A) := by
  apply sitePerm_injective i
  rw [← cfc_sitePerm, sitePerm_subsystemLift_self, sitePerm_subsystemLift_self, cfc_one_kronecker]
end SubsystemLift

section Marginal
variable {ι R : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*} [∀ j, Fintype (α j)]
/-- The `i`-th single-site marginal (reduced operator) `Tr_{-i}(Γ)` of a multipartite matrix
`Γ : Matrix (∀ j, α j) (∀ j, α j) R`, defined as `partialTraceLeft (sitePerm i Γ)`. -/
def marginal [AddCommMonoid R] (i : ι) (Γ : Matrix (∀ j, α j) (∀ j, α j) R) :
    Matrix (α i) (α i) R := partialTraceLeft (sitePerm i Γ)

/-- Definitional expansion of `Matrix.marginal`. -/
theorem marginal_def [AddCommMonoid R] (i : ι) (Γ : Matrix (∀ j, α j) (∀ j, α j) R) :
    marginal i Γ = partialTraceLeft (sitePerm i Γ) := by rfl

@[simp, grind =] theorem marginal_apply [AddCommMonoid R] (i : ι)
    (Γ : Matrix (∀ j, α j) (∀ j, α j) R) (a b : α i) :
    marginal i Γ a b = ∑ τ : ∀ j : {j : ι // j ≠ i}, α j,
      Γ ((piSplitRight i α).symm (τ, a)) ((piSplitRight i α).symm (τ, b)) := by
  simp [marginal_def]

@[simp] theorem marginal_zero [AddCommMonoid R] (i : ι) :
    marginal i (0 : Matrix (∀ j, α j) (∀ j, α j) R) = 0 := by simp [marginal_def]

@[simp] theorem marginal_add [AddCommMonoid R] (i : ι)
    (Γ₁ Γ₂ : Matrix (∀ j, α j) (∀ j, α j) R) :
    marginal i (Γ₁ + Γ₂) = marginal i Γ₁ + marginal i Γ₂ := by simp [marginal_def]

@[simp] theorem marginal_sub [AddCommGroup R] (i : ι)
    (Γ₁ Γ₂ : Matrix (∀ j, α j) (∀ j, α j) R) :
    marginal i (Γ₁ - Γ₂) = marginal i Γ₁ - marginal i Γ₂ := by
  ext a b; simp [Finset.sum_sub_distrib]

@[simp] theorem marginal_smul {S : Type*} [AddCommMonoid R] [DistribSMul S R]
    (i : ι) (c : S) (Γ : Matrix (∀ j, α j) (∀ j, α j) R) :
    marginal i (c • Γ) = c • marginal i Γ := by simp [marginal_def]

@[simp] theorem marginal_conjTranspose [AddCommMonoid R] [StarAddMonoid R] (i : ι)
    (Γ : Matrix (∀ j, α j) (∀ j, α j) R) : marginal i Γᴴ = (marginal i Γ)ᴴ := by
  simp [marginal_def]

@[simp] theorem trace_marginal [AddCommMonoid R] (i : ι)
    (Γ : Matrix (∀ j, α j) (∀ j, α j) R) : (marginal i Γ).trace = Γ.trace := by
  rw [marginal_def, trace_partialTraceLeft, trace_sitePerm]

@[simp] theorem marginal_one [NonAssocSemiring R] [∀ j, DecidableEq (α j)] (i : ι) :
    marginal i (1 : Matrix (∀ j, α j) (∀ j, α j) R) =
      (Fintype.card (∀ j : {j : ι // j ≠ i}, α j) : R) • 1 := by
  rw [marginal_def, sitePerm_one, partialTraceLeft_one]

/-- **Exact trace duality** between the `i`-th marginal and single-site lifts (operator on
right): `Tr (marginal i Γ * A) = Tr (Γ * subsystemLift i A)`. -/
theorem trace_marginal_mul [Semiring R] [∀ j, DecidableEq (α j)] (i : ι)
    (Γ : Matrix (∀ j, α j) (∀ j, α j) R) (A : Matrix (α i) (α i) R) :
    (marginal i Γ * A).trace = (Γ * subsystemLift i A).trace := by
  rw [← trace_sitePerm i (Γ * subsystemLift i A), sitePerm_mul, sitePerm_subsystemLift_self,
    ← trace_partialTraceLeft, partialTraceLeft_mul_one_kronecker, marginal_def]

/-- **Exact trace duality** between the `i`-th marginal and single-site lifts (operator on
left): `Tr (A * marginal i Γ) = Tr (subsystemLift i A * Γ)`. -/
theorem trace_mul_marginal [Semiring R] [∀ j, DecidableEq (α j)] (i : ι)
    (A : Matrix (α i) (α i) R) (Γ : Matrix (∀ j, α j) (∀ j, α j) R) :
    (A * marginal i Γ).trace = (subsystemLift i A * Γ).trace := by
  rw [← trace_sitePerm i (subsystemLift i A * Γ), sitePerm_mul, sitePerm_subsystemLift_self,
    ← trace_partialTraceLeft, partialTraceLeft_one_kronecker_mul, marginal_def]

/-- Left bimodule property of `Matrix.marginal` with respect to `Matrix.subsystemLift`. -/
theorem marginal_subsystemLift_mul [Semiring R] [∀ j, DecidableEq (α j)] (i : ι)
    (A : Matrix (α i) (α i) R) (Γ : Matrix (∀ j, α j) (∀ j, α j) R) :
    marginal i (subsystemLift i A * Γ) = A * marginal i Γ := by
  rw [marginal_def, sitePerm_mul, sitePerm_subsystemLift_self,
    partialTraceLeft_one_kronecker_mul, marginal_def]

/-- Right bimodule property of `Matrix.marginal` with respect to `Matrix.subsystemLift`. -/
theorem marginal_mul_subsystemLift [Semiring R] [∀ j, DecidableEq (α j)] (i : ι)
    (Γ : Matrix (∀ j, α j) (∀ j, α j) R) (B : Matrix (α i) (α i) R) :
    marginal i (Γ * subsystemLift i B) = marginal i Γ * B := by
  rw [marginal_def, sitePerm_mul, sitePerm_subsystemLift_self,
    partialTraceLeft_mul_one_kronecker, marginal_def]

theorem IsHermitian.marginal [AddCommMonoid R] [StarAddMonoid R] {i : ι}
    {Γ : Matrix (∀ j, α j) (∀ j, α j) R} (hΓ : Γ.IsHermitian) :
    (marginal i Γ).IsHermitian := by rw [IsHermitian, ← marginal_conjTranspose, hΓ.eq]

theorem PosSemidef.marginal [Ring R] [PartialOrder R] [StarRing R] [AddLeftMono R]
    {i : ι} {Γ : Matrix (∀ j, α j) (∀ j, α j) R} (hΓ : Γ.PosSemidef) :
    (marginal i Γ).PosSemidef := ((posSemidef_sitePerm_iff i Γ).mpr hΓ).partialTraceLeft

theorem PosDef.marginal {𝕜 : Type*} [RCLike 𝕜] [∀ j, Nonempty (α j)] {i : ι}
    {Γ : Matrix (∀ j, α j) (∀ j, α j) 𝕜} (hΓ : Γ.PosDef) : (marginal i Γ).PosDef := by
  have hblock (τ : ∀ j : {j : ι // j ≠ i}, α j) :
      ((sitePerm i Γ).submatrix (τ, ·) (τ, ·)).PosDef :=
    ((posDef_sitePerm_iff i Γ).mpr hΓ).submatrix fun a b hab ↦ (Prod.ext_iff.mp hab).2
  rw [show Matrix.marginal i Γ =
      ∑ τ : ∀ j : {j : ι // j ≠ i}, α j,
        (sitePerm i Γ).submatrix (τ, ·) (τ, ·) from by
    ext a b; simp [Matrix.marginal_apply, Matrix.sum_apply]]
  refine PosDef.of_dotProduct_mulVec_pos (by
      rw [IsHermitian, conjTranspose_sum]
      exact Finset.sum_congr rfl fun τ _ ↦ (hblock τ).isHermitian.eq) fun x hx ↦ ?_
  simp only [sum_mulVec, dotProduct_sum]
  exact Finset.sum_pos (fun τ _ ↦ (hblock τ).dotProduct_mulVec_pos hx) Finset.univ_nonempty

theorem continuous_marginal [AddCommMonoid R] [TopologicalSpace R] [ContinuousAdd R] (i : ι) :
    Continuous (marginal (R := R) (α := α) i) := by
  refine continuous_matrix fun a b ↦ ?_; simp only [marginal_apply]
  exact continuous_finsetSum _ fun τ _ ↦ continuous_id.matrix_elem _ _

/-- The `i`-th marginal map bundled as a continuous `ℝ`-linear map over `[RCLike 𝕜]`. -/
def marginalCLM {𝕜 : Type*} [RCLike 𝕜] (i : ι) :
    Matrix (∀ j, α j) (∀ j, α j) 𝕜 →L[ℝ] Matrix (α i) (α i) 𝕜 where
  toFun := marginal i; map_add' := marginal_add i; map_smul' c Γ := by simp
  cont := continuous_marginal i

@[simp, grind =] theorem marginalCLM_apply {𝕜 : Type*} [RCLike 𝕜] (i : ι)
    (Γ : Matrix (∀ j, α j) (∀ j, α j) 𝕜) : marginalCLM i Γ = marginal i Γ := by rfl
end Marginal

/-! ### 3. Multi-factor Kronecker product and multi-factor Kronecker sum -/
section MultiKronecker
variable {ι R : Type*} {α : ι → Type*}
section PiKronecker
variable [Fintype ι]
/-- The multi-factor Kronecker product `⨂_{i} M i` of site matrices
`M : ∀ i, Matrix (α i) (α i) R`, with entry `(σ, τ) ↦ ∏ i, M i (σ i) (τ i)`. -/
def piKronecker [CommMonoid R] (M : ∀ i, Matrix (α i) (α i) R) :
    Matrix (∀ i, α i) (∀ i, α i) R := of fun σ τ ↦ ∏ i, M i (σ i) (τ i)

/-- Definitional expansion of `Matrix.piKronecker`. -/
theorem piKronecker_def [CommMonoid R] (M : ∀ i, Matrix (α i) (α i) R) :
    piKronecker M = of fun σ τ ↦ ∏ i, M i (σ i) (τ i) := by rfl

@[simp, grind =] theorem piKronecker_apply [CommMonoid R] (M : ∀ i, Matrix (α i) (α i) R)
    (σ τ : ∀ i, α i) : piKronecker M σ τ = ∏ i, M i (σ i) (τ i) := by rfl

@[simp] theorem piKronecker_one [CommMonoidWithZero R] [∀ i, DecidableEq (α i)] :
    piKronecker (fun i ↦ (1 : Matrix (α i) (α i) R)) = 1 := by
  classical
  ext σ τ; by_cases h : σ = τ
  · subst h; simp
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    simpa [piKronecker_apply, Matrix.one_apply, h] using
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

theorem piKronecker_mul [DecidableEq ι] [CommSemiring R] [∀ i, Fintype (α i)]
    (M N : ∀ i, Matrix (α i) (α i) R) :
    piKronecker M * piKronecker N = piKronecker (fun i ↦ M i * N i) := by
  ext σ τ; simp only [Matrix.mul_apply, piKronecker_apply, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum fun i k ↦ M i (σ i) k * N i k (τ i)).symm

@[simp] theorem piKronecker_conjTranspose [CommMonoid R] [StarMul R]
    (M : ∀ i, Matrix (α i) (α i) R) :
    (piKronecker M)ᴴ = piKronecker (fun i ↦ (M i)ᴴ) := by ext σ τ; simp [star_prod]

theorem trace_piKronecker [DecidableEq ι] [CommSemiring R] [∀ i, Fintype (α i)]
    (M : ∀ i, Matrix (α i) (α i) R) : (piKronecker M).trace = ∏ i, (M i).trace := by
  simp only [trace, diag_apply, piKronecker_apply]
  exact (Fintype.prod_sum fun i a ↦ M i a a).symm

theorem sitePerm_piKronecker [DecidableEq ι] [CommMonoid R] (i : ι)
    (M : ∀ j, Matrix (α j) (α j) R) :
    sitePerm i (piKronecker M) =
      piKronecker (fun j : {j : ι // j ≠ i} ↦ M j.val) ⊗ₖ M i := by
  ext ⟨τ₁, a₁⟩ ⟨τ₂, a₂⟩
  simp only [sitePerm_apply, piKronecker_apply, kronecker_apply]
  rw [Fintype.prod_eq_mul_prod_subtype_ne _ i, piSplitRight_symm_apply_self,
    piSplitRight_symm_apply_self, mul_comm]; congr 1
  exact Finset.prod_congr rfl fun j _ ↦ by
    rw [piSplitRight_symm_apply_ne j.property, piSplitRight_symm_apply_ne j.property]

theorem marginal_piKronecker [DecidableEq ι] [CommSemiring R] [∀ j, Fintype (α j)] (i : ι)
    (M : ∀ j, Matrix (α j) (α j) R) :
    marginal i (piKronecker M) = (∏ j : {j : ι // j ≠ i}, (M j.val).trace) • M i := by
  rw [marginal_def, sitePerm_piKronecker, partialTraceLeft_kronecker, trace_piKronecker]

theorem marginal_piKronecker_of_trace_one [DecidableEq ι] [CommSemiring R] [∀ j, Fintype (α j)]
    {i : ι} (M : ∀ j, Matrix (α j) (α j) R) (htr : ∀ j, j ≠ i → (M j).trace = 1) :
    marginal i (piKronecker M) = M i := by
  rw [marginal_piKronecker, Finset.prod_eq_one (fun j _ ↦ htr j.val j.property), one_smul]

theorem IsHermitian.piKronecker [CommMonoid R] [StarMul R] {M : ∀ i, Matrix (α i) (α i) R}
    (hM : ∀ i, (M i).IsHermitian) : (piKronecker M).IsHermitian := by
  rw [IsHermitian, piKronecker_conjTranspose]; congr 1; funext i; exact (hM i).eq

private lemma piKronecker_eq_one_of_isEmpty [CommMonoidWithZero R] [∀ i, DecidableEq (α i)]
    [IsEmpty ι] (M : ∀ i, Matrix (α i) (α i) R) : piKronecker M = 1 := by
  ext σ τ; simp [show σ = τ from funext fun i ↦ (IsEmpty.false i).elim, Matrix.one_apply]

theorem PosSemidef.piKronecker {𝕜 : Type*} [RCLike 𝕜] [∀ j, Finite (α j)]
    {M : ∀ i, Matrix (α i) (α i) 𝕜} (hM : ∀ i, (M i).PosSemidef) :
    (piKronecker M).PosSemidef := by
  classical
  induction hn : Fintype.card ι generalizing ι with
  | zero => have := Fintype.card_eq_zero_iff.mp hn; rw [piKronecker_eq_one_of_isEmpty]; exact .one
  | succ n ih =>
    obtain ⟨i₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card ι)
    rw [← posSemidef_sitePerm_iff i₀, sitePerm_piKronecker]
    exact (ih (fun j ↦ hM j.val) (by rw [Fintype.card_subtype_compl, hn]; simp)).kronecker (hM i₀)

theorem PosDef.piKronecker {𝕜 : Type*} [RCLike 𝕜] [∀ j, Finite (α j)]
    {M : ∀ i, Matrix (α i) (α i) 𝕜} (hM : ∀ i, (M i).PosDef) : (piKronecker M).PosDef := by
  classical
  induction hn : Fintype.card ι generalizing ι with
  | zero => have := Fintype.card_eq_zero_iff.mp hn; rw [piKronecker_eq_one_of_isEmpty]; exact .one
  | succ n ih =>
    obtain ⟨i₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card ι)
    rw [← posDef_sitePerm_iff i₀, sitePerm_piKronecker]
    exact (ih (fun j ↦ hM j.val) (by rw [Fintype.card_subtype_compl, hn]; simp)).kronecker (hM i₀)
end PiKronecker

section MultiKroneckerSum
variable [Fintype ι] [DecidableEq ι] [∀ j, DecidableEq (α j)]
/-- The multi-factor Kronecker sum `∑ i, subsystemLift i (U i)` of site matrices
`U : ∀ i, Matrix (α i) (α i) R`. -/
def multiKroneckerSum [NonAssocSemiring R] (U : ∀ i, Matrix (α i) (α i) R) :
    Matrix (∀ i, α i) (∀ i, α i) R := ∑ i, subsystemLift i (U i)

/-- Definitional expansion of `Matrix.multiKroneckerSum`. -/
theorem multiKroneckerSum_def [NonAssocSemiring R] (U : ∀ i, Matrix (α i) (α i) R) :
    multiKroneckerSum U = ∑ i, subsystemLift i (U i) := by rfl

@[simp] theorem multiKroneckerSum_zero [NonAssocSemiring R] :
    multiKroneckerSum (0 : ∀ i, Matrix (α i) (α i) R) = 0 := by simp [multiKroneckerSum_def]

theorem multiKroneckerSum_add [NonAssocSemiring R] (U V : ∀ i, Matrix (α i) (α i) R) :
    multiKroneckerSum (U + V) = multiKroneckerSum U + multiKroneckerSum V := by
  simp [multiKroneckerSum_def, Finset.sum_add_distrib]

theorem multiKroneckerSum_sub [Ring R] (U V : ∀ i, Matrix (α i) (α i) R) :
    multiKroneckerSum (U - V) = multiKroneckerSum U - multiKroneckerSum V := by
  simp [multiKroneckerSum_def, Finset.sum_sub_distrib]

@[simp] theorem multiKroneckerSum_neg [Ring R] (U : ∀ i, Matrix (α i) (α i) R) :
    multiKroneckerSum (-U) = -multiKroneckerSum U := by
  simp [multiKroneckerSum_def, Finset.sum_neg_distrib]

@[simp] theorem multiKroneckerSum_smul {S : Type*} [NonAssocSemiring R] [DistribSMul S R]
    (c : S) (U : ∀ i, Matrix (α i) (α i) R) :
    multiKroneckerSum (c • U) = c • multiKroneckerSum U := by
  ext σ τ; simp [multiKroneckerSum_def, Matrix.sum_apply, Finset.smul_sum]

@[simp] theorem multiKroneckerSum_conjTranspose [NonAssocSemiring R] [StarRing R]
    (U : ∀ i, Matrix (α i) (α i) R) :
    (multiKroneckerSum U)ᴴ = multiKroneckerSum (fun i ↦ (U i)ᴴ) := by
  simp [multiKroneckerSum_def, conjTranspose_sum]

theorem IsHermitian.multiKroneckerSum [NonAssocSemiring R] [StarRing R]
    {U : ∀ i, Matrix (α i) (α i) R} (hU : ∀ i, (U i).IsHermitian) :
    (multiKroneckerSum U).IsHermitian := by
  rw [IsHermitian, multiKroneckerSum_conjTranspose]; congr 1; funext i; exact (hU i).eq

private lemma sitePerm_subsystemLift_of_ne [MulZeroOneClass R] {i k : ι} (hk : k ≠ i)
    (A : Matrix (α k) (α k) R) :
    sitePerm i (subsystemLift k A) =
      subsystemLift (ι := {j : ι // j ≠ i}) ⟨k, hk⟩ A ⊗ₖ
        (1 : Matrix (α i) (α i) R) := by
  ext ⟨τ₁, a₁⟩ ⟨τ₂, a₂⟩
  simp only [sitePerm_apply, subsystemLift_apply, kronecker_apply, Matrix.one_apply]
  by_cases ha : a₁ = a₂
  · subst ha
    have hiff : (∀ j, j ≠ k → (piSplitRight i α).symm (τ₁, a₁) j =
          (piSplitRight i α).symm (τ₂, a₁) j) ↔
        ∀ j : {j : ι // j ≠ i}, j ≠ ⟨k, hk⟩ → τ₁ j = τ₂ j :=
      ⟨fun h j hjk ↦ by simpa [j.property] using h j.val (fun heq ↦ hjk (Subtype.ext heq)),
       fun h j hjk ↦ if hji : j = i then by subst hji; simp else by
         simpa [hji] using h ⟨j, hji⟩ (fun heq ↦ hjk (congrArg Subtype.val heq))⟩
    by_cases hcond : ∀ j : {j : ι // j ≠ i}, j ≠ ⟨k, hk⟩ → τ₁ j = τ₂ j
    · simp only [eq_true hcond, eq_true (hiff.mpr hcond), ↓reduceIte,
        piSplitRight_symm_apply_ne hk, mul_one]
    · simp only [eq_false hcond, eq_false (mt hiff.mp hcond), ↓reduceIte, zero_mul]
  · simp [ha, eq_false fun h : ∀ j, j ≠ k → (piSplitRight i α).symm (τ₁, a₁) j =
      (piSplitRight i α).symm (τ₂, a₂) j ↦ ha (by simpa using h i hk.symm)]

/-- Isolating site `i` splits `multiKroneckerSum U` as the binary Kronecker sum of
`multiKroneckerSum (fun j : {j : ι // j ≠ i} ↦ U j.1)` and `U i`. -/
theorem sitePerm_multiKroneckerSum [Semiring R] (i : ι) (U : ∀ j, Matrix (α j) (α j) R) :
    sitePerm i (multiKroneckerSum U) =
      kroneckerSum (multiKroneckerSum (fun j : {j : ι // j ≠ i} ↦ U j.val)) (U i) := by
  rw [multiKroneckerSum_def, kroneckerSum_def, multiKroneckerSum_def,
    show sitePerm i (∑ k, subsystemLift k (U k)) =
      ∑ k, sitePerm i (subsystemLift k (U k)) by ext p q; simp [Matrix.sum_apply],
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i), sitePerm_subsystemLift_self, add_comm,
    show (∑ j : {j : ι // j ≠ i}, subsystemLift j (U j.val)) ⊗ₖ
        (1 : Matrix (α i) (α i) R) =
      ∑ j : {j : ι // j ≠ i}, subsystemLift j (U j.val) ⊗ₖ (1 : Matrix (α i) (α i) R) by
      ext p q; simp [Matrix.sum_apply, Finset.sum_mul]]
  congr 1; exact (Finset.sum_bij (fun j _ ↦ j.val)
    (fun j _ ↦ Finset.mem_erase.mpr ⟨j.property, Finset.mem_univ _⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun k hk ↦ ⟨⟨k, Finset.ne_of_mem_erase hk⟩, Finset.mem_univ _, rfl⟩)
    fun j _ ↦ (sitePerm_subsystemLift_of_ne j.property (U j.val)).symm).symm

/-- Site-isolation formula for `multiKroneckerSum` with site `i` updated to `V`. -/
theorem sitePerm_multiKroneckerSum_update [Semiring R] (U : ∀ j, Matrix (α j) (α j) R)
    (i : ι) (V : Matrix (α i) (α i) R) :
    sitePerm i (multiKroneckerSum (Function.update U i V)) =
      kroneckerSum (multiKroneckerSum (fun j : {j : ι // j ≠ i} ↦ U j.val)) V := by
  rw [sitePerm_multiKroneckerSum]; simp only [Function.update_self]
  congr 2; ext j; simp [Function.update_of_ne j.property]

/-- Adding scalar multiples `c i • 1` with `∑ i, c i = 0` leaves `multiKroneckerSum`
unchanged. -/
theorem multiKroneckerSum_add_smul_one_eq [CommSemiring R] (U : ∀ i, Matrix (α i) (α i) R)
    (c : ι → R) (hc : ∑ i, c i = 0) :
    multiKroneckerSum (fun i ↦ U i + c i • 1) = multiKroneckerSum U := by
  simp only [multiKroneckerSum_def, subsystemLift_add, subsystemLift_smul, subsystemLift_one,
    Finset.sum_add_distrib, ← Finset.sum_smul, hc, zero_smul, add_zero]

/-- Trace of `multiKroneckerSum U * Γ` against a coupling `Γ` with prescribed marginals `γ`. -/
theorem trace_multiKroneckerSum_mul [Semiring R] [∀ j, Fintype (α j)]
    (U : ∀ i, Matrix (α i) (α i) R) {Γ : Matrix (∀ i, α i) (∀ i, α i) R}
    {γ : ∀ i, Matrix (α i) (α i) R} (hmarg : ∀ i, marginal i Γ = γ i) :
    (multiKroneckerSum U * Γ).trace = ∑ i, (U i * γ i).trace := by
  simp only [multiKroneckerSum_def, Finset.sum_mul, trace_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [← trace_mul_marginal, hmarg i]

/-- Trace of `Γ * multiKroneckerSum U` against a coupling `Γ` with prescribed marginals `γ`. -/
theorem trace_mul_multiKroneckerSum [Semiring R] [∀ j, Fintype (α j)]
    (U : ∀ i, Matrix (α i) (α i) R) {Γ : Matrix (∀ i, α i) (∀ i, α i) R}
    {γ : ∀ i, Matrix (α i) (α i) R} (hmarg : ∀ i, marginal i Γ = γ i) :
    (Γ * multiKroneckerSum U).trace = ∑ i, (γ i * U i).trace := by
  simp only [multiKroneckerSum_def, Finset.mul_sum, trace_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [← trace_marginal_mul, hmarg i]
end MultiKroneckerSum

section ExpLog
variable {𝕜 : Type*} [RCLike 𝕜]
/-- The matrix exponential of a binary Kronecker sum `kroneckerSum A B` equals
`exp A ⊗ₖ exp B`. -/
theorem exp_kroneckerSum {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] (A : Matrix m m 𝕜) (B : Matrix n n 𝕜) :
    exp (kroneckerSum A B) = exp A ⊗ₖ exp B := by
  rw [kroneckerSum_def, Matrix.exp_add_of_commute _ _ (commute_kronecker_one_one_kronecker A B),
    exp_kronecker_one, exp_one_kronecker, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]

/-- The matrix exponential of `multiKroneckerSum U` equals `piKronecker (fun i ↦ exp (U i))`. -/
theorem exp_multiKroneckerSum [Fintype ι] [DecidableEq ι] [∀ j, Fintype (α j)]
    [∀ j, DecidableEq (α j)] (U : ∀ i, Matrix (α i) (α i) 𝕜) :
    exp (multiKroneckerSum U) = piKronecker (fun i ↦ exp (U i)) := by
  induction hn : Fintype.card ι generalizing ι with
  | zero =>
    have := Fintype.card_eq_zero_iff.mp hn
    rw [show multiKroneckerSum U = 0 by simp [multiKroneckerSum_def],
      NormedSpace.exp_zero, piKronecker_eq_one_of_isEmpty]
  | succ n ih =>
    obtain ⟨i₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card ι)
    apply sitePerm_injective i₀
    rw [← exp_sitePerm, sitePerm_multiKroneckerSum, exp_kroneckerSum,
      ih _ (by rw [Fintype.card_subtype_compl, hn]; simp), sitePerm_piKronecker]

/-- The matrix logarithm of a product of positive definite matrices splits as the multi-factor
Kronecker sum of their logarithms. -/
theorem PosDef.cfc_log_piKronecker [Fintype ι] [DecidableEq ι] [∀ j, Fintype (α j)]
    [∀ j, DecidableEq (α j)] {M : ∀ i, Matrix (α i) (α i) 𝕜} (hM : ∀ i, (M i).PosDef) :
    cfc Real.log (Matrix.piKronecker M) = multiKroneckerSum (fun i ↦ cfc Real.log (M i)) := by
  have hHerm : (multiKroneckerSum (fun i ↦ cfc Real.log (M i))).IsHermitian :=
    IsHermitian.multiKroneckerSum fun i ↦ isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate _ _)
  have hexp : exp (multiKroneckerSum (fun i ↦ cfc Real.log (M i))) = Matrix.piKronecker M := by
    rw [exp_multiKroneckerSum]; congr 1; funext i; exact (hM i).exp_cfc_log
  rw [← hexp, hHerm.cfc_log_exp]
end ExpLog

section KernelCharacterization
variable [Fintype ι] [DecidableEq ι] [∀ j, DecidableEq (α j)]
/-- **Kronecker-sum kernel characterization**: on nonempty systems with nonempty sites,
`multiKroneckerSum W = 0` iff each `W i` is a scalar multiple `c i • 1` with `∑ i, c i = 0`. -/
theorem multiKroneckerSum_eq_zero_iff [CommRing R] [Nonempty ι] [∀ i, Nonempty (α i)]
    (W : ∀ i, Matrix (α i) (α i) R) :
    multiKroneckerSum W = 0 ↔ ∃ c : ι → R, (∑ i, c i = 0) ∧ ∀ i, W i = c i • 1 := by
  refine ⟨fun hW ↦ ?_, fun ⟨c, hc, hW⟩ ↦ ?_⟩
  · let σ₀ : ∀ i, α i := fun i ↦ Classical.arbitrary (α i); obtain ⟨i₀⟩ := ‹Nonempty ι›
    let c : ι → R := fun i ↦ if i = i₀
      then - ∑ j ∈ Finset.univ.erase i₀, W j (σ₀ j) (σ₀ j) else W i (σ₀ i) (σ₀ i)
    refine ⟨c, by rw [← Finset.add_sum_erase Finset.univ c (Finset.mem_univ i₀),
        Finset.sum_congr rfl fun j hj ↦ show c j = W j (σ₀ j) (σ₀ j) by
          simp [c, Finset.ne_of_mem_erase hj]]; simp [c], fun i ↦ ?_⟩
    have hoff {a b : α i} (hab : a ≠ b) : W i a b = 0 := by
      have h0 := congr_fun₂ hW (Function.update σ₀ i a) (Function.update σ₀ i b)
      simp only [multiKroneckerSum_def, Matrix.sum_apply, subsystemLift_apply,
        Matrix.zero_apply] at h0; rw [Finset.sum_eq_single i] at h0
      · simpa [eq_true (fun j (hj : j ≠ i) ↦ by simp [Function.update_of_ne hj] :
          ∀ j, j ≠ i → Function.update σ₀ i a j = Function.update σ₀ i b j)] using h0
      · exact fun j _ hji ↦ ite_eq_right fun hall ↦ hab (by simpa using hall i hji.symm)
      · simp
    have hdiag_sum (σ : ∀ k, α k) : (∑ k, W k (σ k) (σ k)) = 0 := by
      simpa [multiKroneckerSum_def, Matrix.sum_apply, subsystemLift_apply] using congr_fun₂ hW σ σ
    have hdiag (a : α i) : W i a a = c i := by
      have h1 := hdiag_sum (Function.update σ₀ i a)
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), Function.update_self,
        Finset.sum_congr rfl fun j hj ↦ show W j _ _ = W j (σ₀ j) (σ₀ j) by
          simp [Function.update_of_ne (Finset.ne_of_mem_erase hj)]] at h1
      by_cases hi : i = i₀
      · subst hi; simpa [c] using eq_neg_of_add_eq_zero_left h1
      · have h0 := hdiag_sum σ₀; rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)] at h0
        simpa [c, hi] using add_right_cancel (h1.trans h0.symm)
    ext a b; by_cases hab : a = b <;> simp [hab, hdiag, hoff]
  · rw [funext hW, multiKroneckerSum_def]; simp_rw [subsystemLift_smul, subsystemLift_one]
    rw [← Finset.sum_smul, hc, zero_smul]

/-- Hermitian specialization of `Matrix.multiKroneckerSum_eq_zero_iff` over `[RCLike 𝕜]`,
yielding real scalars `c : ι → ℝ`. -/
theorem IsHermitian.multiKroneckerSum_eq_zero_iff {𝕜 : Type*} [RCLike 𝕜] [Nonempty ι]
    [∀ i, Nonempty (α i)] {W : ∀ i, Matrix (α i) (α i) 𝕜}
    (hW : ∀ i, (W i).IsHermitian) :
    Matrix.multiKroneckerSum W = 0 ↔
      ∃ c : ι → ℝ, (∑ i, c i = 0) ∧ ∀ i, W i = c i • 1 := by
  refine ⟨fun hzero ↦ ?_, fun ⟨c, hc, hWc⟩ ↦ (Matrix.multiKroneckerSum_eq_zero_iff W).mpr
    ⟨fun i ↦ (c i : 𝕜), by simp [← RCLike.ofReal_sum, hc], fun i ↦ by
      rw [hWc i]; ext a b; simp [Algebra.smul_def]⟩⟩
  obtain ⟨c', hc', hWc'⟩ := (Matrix.multiKroneckerSum_eq_zero_iff W).mp hzero
  refine ⟨fun i ↦ RCLike.re (c' i), by rw [← map_sum RCLike.re, hc', map_zero], fun i ↦ ?_⟩
  obtain ⟨a₀⟩ := ‹∀ i, Nonempty (α i)› i; have h1 := congr_fun₂ (hW i).eq a₀ a₀
  rw [hWc' i, conjTranspose_smul, conjTranspose_one] at h1
  simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, RCLike.star_def] at h1
  rw [hWc' i, ← RCLike.conj_eq_iff_re.mp h1]; ext a b; simp [Algebra.smul_def]
end KernelCharacterization
end MultiKronecker

/-! ### 4. Kernel-support subspace compression and support localization -/
section SupportCompression
variable {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜]
/-- Index type of strictly positive eigenvalues of a positive semidefinite matrix `γ`. -/
abbrev SupportIdx {γ : Matrix n n 𝕜} (hγ : γ.PosSemidef) : Type _ :=
  { k : n // 0 < hγ.isHermitian.eigenvalues k }

/-- Isometric embedding from the support eigenbasis `SupportIdx hγ` into `n`. -/
def supportIsometry {γ : Matrix n n 𝕜} (hγ : γ.PosSemidef) : Matrix n (SupportIdx hγ) 𝕜 :=
  of fun a k ↦ (hγ.isHermitian.eigenvectorUnitary : Matrix n n 𝕜) a k.val

/-- Definitional expansion of `Matrix.supportIsometry`. -/
theorem supportIsometry_def {γ : Matrix n n 𝕜} (hγ : γ.PosSemidef) :
    supportIsometry hγ =
      of fun a k ↦ (hγ.isHermitian.eigenvectorUnitary : Matrix n n 𝕜) a k.val := by rfl

@[simp, grind =] theorem supportIsometry_apply {γ : Matrix n n 𝕜} (hγ : γ.PosSemidef) (a : n)
    (k : SupportIdx hγ) :
    supportIsometry hγ a k = (hγ.isHermitian.eigenvectorUnitary : Matrix n n 𝕜) a k.val := by rfl

/-- Compression `(supportIsometry hγ)ᴴ * γ * supportIsometry hγ` of a positive semidefinite
matrix `γ` onto its support subspace `SupportIdx hγ`. -/
def supportState {γ : Matrix n n 𝕜} (hγ : γ.PosSemidef) :
    Matrix (SupportIdx hγ) (SupportIdx hγ) 𝕜 :=
  (supportIsometry hγ)ᴴ * γ * supportIsometry hγ

/-- Definitional expansion of `Matrix.supportState`. -/
theorem supportState_def {γ : Matrix n n 𝕜} (hγ : γ.PosSemidef) :
    supportState hγ = (supportIsometry hγ)ᴴ * γ * supportIsometry hγ := by rfl

@[simp] theorem conjTranspose_mul_supportIsometry {γ : Matrix n n 𝕜} (hγ : γ.PosSemidef) :
    (supportIsometry hγ)ᴴ * supportIsometry hγ = 1 := by
  ext k₁ k₂; simpa [Matrix.mul_apply, Matrix.one_apply, Subtype.ext_iff] using
    congr_fun₂ (Unitary.coe_star_mul_self hγ.isHermitian.eigenvectorUnitary) k₁.val k₂.val

theorem supportState_eq_diagonal {γ : Matrix n n 𝕜} (hγ : γ.PosSemidef) :
    supportState hγ = diagonal fun k ↦ (hγ.isHermitian.eigenvalues k.val : 𝕜) := by
  have hdiag := hγ.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
  rw [Unitary.conjStarAlgAut_star_apply] at hdiag; ext k₁ k₂
  have h1 := congr_fun₂ hdiag k₁.val k₂.val
  change ((star (hγ.isHermitian.eigenvectorUnitary : Matrix n n 𝕜) * γ) *
    (hγ.isHermitian.eigenvectorUnitary : Matrix n n 𝕜)) k₁.val k₂.val = _ at h1
  simp_rw [Matrix.mul_apply] at h1; simp_rw [supportState_def, Matrix.mul_apply]
  simpa [conjTranspose_apply, supportIsometry_apply, diagonal_apply, Function.comp_apply,
    Subtype.ext_iff] using h1

theorem posDef_supportState {γ : Matrix n n 𝕜} (hγ : γ.PosSemidef) :
    (supportState hγ).PosDef := by
  rw [supportState_eq_diagonal, posDef_diagonal_iff]; exact fun k ↦ RCLike.ofReal_pos.mpr k.property

@[simp] theorem supportIsometry_conj_supportState {γ : Matrix n n 𝕜} (hγ : γ.PosSemidef) :
    supportIsometry hγ * supportState hγ * (supportIsometry hγ)ᴴ = γ := by
  rw [supportState_eq_diagonal]; ext a b
  rw [hγ.isHermitian.apply_eq_sum_eigenvalues a b, Matrix.mul_apply,
    ← Fintype.sum_subtype_add_sum_subtype (fun k : n ↦ 0 < hγ.isHermitian.eigenvalues k)]
  simp only [mul_diagonal, supportIsometry_apply, conjTranspose_apply]
  rw [Finset.sum_eq_zero fun (k : {k : n // ¬ 0 < hγ.isHermitian.eigenvalues k}) _ ↦ by
    simp [le_antisymm (not_lt.mp k.property) (hγ.eigenvalues_nonneg k.val)], add_zero]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

@[simp] theorem trace_supportState {γ : Matrix n n 𝕜} (hγ : γ.PosSemidef) :
    (supportState hγ).trace = γ.trace := by
  conv_rhs => rw [← supportIsometry_conj_supportState hγ]
  rw [trace_mul_cycle, conjTranspose_mul_supportIsometry, Matrix.one_mul]

theorem nonempty_supportIdx_of_ne_zero {γ : Matrix n n 𝕜} (hγ : γ.PosSemidef)
    (hne : γ ≠ 0) : Nonempty (SupportIdx hγ) := by
  obtain ⟨k, hk⟩ :=
    Function.ne_iff.mp fun h0 ↦ hne (hγ.isHermitian.eigenvalues_eq_zero_iff.mp h0)
  exact ⟨⟨k, lt_of_le_of_ne (hγ.eigenvalues_nonneg k) hk.symm⟩⟩

theorem posSemidef_one_sub_supportIsometry_mul_conjTranspose {γ : Matrix n n 𝕜}
    (hγ : γ.PosSemidef) :
    ((1 : Matrix n n 𝕜) - supportIsometry hγ * (supportIsometry hγ)ᴴ).PosSemidef := by
  let P : Matrix n n 𝕜 := supportIsometry hγ * (supportIsometry hγ)ᴴ
  have hPidem : P * P = P := by
    simp only [P, Matrix.mul_assoc]; rw [← Matrix.mul_assoc (supportIsometry hγ)ᴴ,
      conjTranspose_mul_supportIsometry, Matrix.one_mul]
  rw [show (1 : Matrix n n 𝕜) - P = ((1 : Matrix n n 𝕜) - P)ᴴ * ((1 : Matrix n n 𝕜) - P) by
    rw [conjTranspose_sub, conjTranspose_one, show Pᴴ = P by simp [P, conjTranspose_mul],
      sub_mul, mul_sub, mul_sub]
    simp only [Matrix.one_mul, Matrix.mul_one, hPidem, sub_self, sub_zero]]
  exact posSemidef_conjTranspose_mul_self _

@[simp] theorem one_sub_supportIsometry_mul_conjTranspose_mul {γ : Matrix n n 𝕜}
    (hγ : γ.PosSemidef) :
    ((1 : Matrix n n 𝕜) - supportIsometry hγ * (supportIsometry hγ)ᴴ) * γ = 0 := by
  conv_lhs => rhs; rw [← supportIsometry_conj_supportState hγ]
  rw [sub_mul, Matrix.one_mul, Matrix.mul_assoc, Matrix.mul_assoc,
    ← Matrix.mul_assoc _ (supportIsometry hγ), conjTranspose_mul_supportIsometry,
    Matrix.one_mul, ← Matrix.mul_assoc, sub_self]
end SupportCompression

section MultipartiteLocalization
variable {ι : Type*} {α : ι → Type*} [Fintype ι]
/-- Tensor product `⨂_{i} W i` of rectangular site matrices `W i : Matrix (α i) (β i) R`. -/
def piIsometry {R : Type*} [CommMonoid R] {β : ι → Type*} (W : ∀ i, Matrix (α i) (β i) R) :
    Matrix (∀ i, α i) (∀ i, β i) R := of fun σ τ ↦ ∏ i, W i (σ i) (τ i)

/-- Definitional expansion of `Matrix.piIsometry`. -/
theorem piIsometry_def {R : Type*} [CommMonoid R] {β : ι → Type*}
    (W : ∀ i, Matrix (α i) (β i) R) :
    piIsometry W = of fun σ τ ↦ ∏ i, W i (σ i) (τ i) := by rfl

@[simp, grind =] theorem piIsometry_apply {R : Type*} [CommMonoid R] {β : ι → Type*}
    (W : ∀ i, Matrix (α i) (β i) R) (σ : ∀ i, α i) (τ : ∀ i, β i) :
    piIsometry W σ τ = ∏ i, W i (σ i) (τ i) := by rfl

@[simp] theorem piIsometry_conjTranspose {R : Type*} [CommMonoid R] [StarMul R] {β : ι → Type*}
    (W : ∀ i, Matrix (α i) (β i) R) : (piIsometry W)ᴴ = piIsometry (fun i ↦ (W i)ᴴ) := by
  ext τ σ; simp [star_prod]

theorem piIsometry_mul [DecidableEq ι] {R : Type*} [CommSemiring R] {β γ' : ι → Type*}
    [∀ j, Fintype (β j)]
    (W : ∀ i, Matrix (α i) (β i) R) (V : ∀ i, Matrix (β i) (γ' i) R) :
    piIsometry W * piIsometry V = piIsometry (fun i ↦ W i * V i) := by
  ext σ ρ; simp only [Matrix.mul_apply, piIsometry_apply, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum fun i k ↦ W i (σ i) k * V i k (ρ i)).symm

theorem conjTranspose_mul_piIsometry_of_isometry [DecidableEq ι] [∀ j, Fintype (α j)]
    {R : Type*} [CommSemiring R] [StarRing R] {β : ι → Type*} [∀ j, DecidableEq (β j)]
    (W : ∀ i, Matrix (α i) (β i) R) (hW : ∀ i, (W i)ᴴ * W i = 1) :
    (piIsometry W)ᴴ * piIsometry W = 1 := by
  rw [piIsometry_conjTranspose, piIsometry_mul, show piIsometry (fun i ↦ (W i)ᴴ * W i) =
      piKronecker (fun i ↦ (1 : Matrix (β i) (β i) R)) by ext τ₁ τ₂; simp [hW],
    piKronecker_one]

theorem piIsometry_mul_conjTranspose_eq_piKronecker [DecidableEq ι] {R : Type*} [CommSemiring R]
    [StarRing R] {β : ι → Type*} [∀ j, Fintype (β j)] (W : ∀ i, Matrix (α i) (β i) R) :
    piIsometry W * (piIsometry W)ᴴ = piKronecker (fun i ↦ W i * (W i)ᴴ) := by
  rw [piIsometry_conjTranspose, piIsometry_mul]; rfl

private lemma piIsometry_split [DecidableEq ι] {R : Type*} [CommMonoid R] {β : ι → Type*}
    (i : ι) (W : ∀ j, Matrix (α j) (β j) R) (τ : ∀ j : {j : ι // j ≠ i}, α j) (a : α i)
    (ν : ∀ j : {j : ι // j ≠ i}, β j) (c : β i) :
    piIsometry W ((piSplitRight i α).symm (τ, a)) ((piSplitRight i β).symm (ν, c)) =
      W i a c * piIsometry (fun j : {j : ι // j ≠ i} ↦ W j.val) τ ν := by
  simp only [piIsometry_apply]
  rw [Fintype.prod_eq_mul_prod_subtype_ne _ i, piSplitRight_symm_apply_self,
    piSplitRight_symm_apply_self]; congr 1
  exact Finset.prod_congr rfl fun j _ ↦ by
    rw [piSplitRight_symm_apply_ne j.property, piSplitRight_symm_apply_ne j.property]

/-- Marginal intertwining for tensor isometries: if each `W j` is an isometry
(`(W j)ᴴ * W j = 1`), then
`marginal i (piIsometry W * G * (piIsometry W)ᴴ) = W i * marginal i G * (W i)ᴴ`. -/
theorem marginal_piIsometry_conj [DecidableEq ι] [∀ j, Fintype (α j)] {R : Type*}
    [CommSemiring R] [StarRing R] {β : ι → Type*} [∀ j, Fintype (β j)]
    [∀ j, DecidableEq (β j)] (W : ∀ i, Matrix (α i) (β i) R)
    (hW : ∀ j, (W j)ᴴ * W j = 1) (i : ι) (G : Matrix (∀ j, β j) (∀ j, β j) R) :
    marginal i (piIsometry W * G * (piIsometry W)ᴴ) = W i * marginal i G * (W i)ᴴ := by
  let Wne : ∀ j : {j : ι // j ≠ i}, Matrix (α j.val) (β j.val) R := fun j ↦ W j.val
  have hiso : (piIsometry Wne)ᴴ * piIsometry Wne = 1 :=
    conjTranspose_mul_piIsometry_of_isometry Wne fun j ↦ hW j.val
  ext a b; simp only [marginal_apply, Matrix.mul_apply, piIsometry_conjTranspose,
    conjTranspose_apply, Finset.sum_mul, Finset.mul_sum]
  let f (p₁ p₂ : (∀ j : {j : ι // j ≠ i}, β j) × β i) : R :=
    W i a p₁.2 * G ((piSplitRight i β).symm p₁) ((piSplitRight i β).symm p₂) *
      star (W i b p₂.2)
  have hinner (τ) :
      (∑ μ₂, ∑ μ₁, piIsometry W ((piSplitRight i α).symm (τ, a)) μ₁ * G μ₁ μ₂ *
          piIsometry (fun j ↦ (W j)ᴴ) μ₂ ((piSplitRight i α).symm (τ, b))) =
        ∑ p₁, ∑ p₂, f p₁ p₂ * ((piIsometry Wne)ᴴ p₂.1 τ * piIsometry Wne τ p₁.1) := by
    rw [← Equiv.sum_comp (piSplitRight i β).symm, Finset.sum_comm,
      ← Equiv.sum_comp (piSplitRight i β).symm]
    refine Finset.sum_congr rfl fun p₁ _ ↦ Finset.sum_congr rfl fun p₂ _ ↦ ?_
    rw [← piIsometry_conjTranspose, conjTranspose_apply, piIsometry_split i W τ a p₁.1 p₁.2,
      piIsometry_split i W τ b p₂.1 p₂.2, star_mul]
    change (W i a p₁.2 * piIsometry Wne τ p₁.1) * _ *
      ((piIsometry Wne)ᴴ p₂.1 τ * _) = _; ring
  simp_rw [hinner]; rw [Finset.sum_comm]
  have hswap : (∑ p₁, ∑ τ, ∑ p₂, f p₁ p₂ *
        ((piIsometry Wne)ᴴ p₂.1 τ * piIsometry Wne τ p₁.1)) =
      ∑ p₁, ∑ p₂, f p₁ p₂ * ((piIsometry Wne)ᴴ * piIsometry Wne) p₂.1 p₁.1 :=
    Finset.sum_congr rfl fun p₁ _ ↦ Finset.sum_comm.trans <|
      Finset.sum_congr rfl fun p₂ _ ↦ by simp only [Matrix.mul_apply, Finset.mul_sum]
  rw [hswap]; simp only [hiso, Matrix.one_apply, Fintype.sum_prod_type]; rw [Finset.sum_comm]
  have hite (c₁ : β i) (ν₁ : ∀ j : {j : ι // j ≠ i}, β j) :
      (∑ p₂₁, ∑ p₂₂, f (ν₁, c₁) (p₂₁, p₂₂) * if p₂₁ = ν₁ then 1 else 0) =
        ∑ c₂, f (ν₁, c₁) (ν₁, c₂) := by simp
  simp_rw [hite]; conv_lhs => arg 2; ext c₁; rw [Finset.sum_comm]
  rw [Finset.sum_comm]

private lemma posSemidef_mul_eq_zero_of_trace_mul_eq_zero {m 𝕜 : Type*} [Fintype m] [RCLike 𝕜]
    {A B : Matrix m m 𝕜} (hA : A.PosSemidef) (hB : B.PosSemidef) (htr : (A * B).trace = 0) :
    A * B = 0 := by
  classical
  let S := CFC.sqrt A; let T := CFC.sqrt B
  have hS : S * S = A := CFC.sqrt_mul_sqrt_self A hA.nonneg
  have hT : T * T = B := CFC.sqrt_mul_sqrt_self B hB.nonneg
  have hSh : S.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian
  have hTh : T.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B)).isHermitian
  have hM0 : S * T = 0 := trace_mul_conjTranspose_self_eq_zero_iff.mp <| by
    rw [conjTranspose_mul, hTh.eq, hSh.eq, ← Matrix.mul_assoc, Matrix.mul_assoc S T T,
      trace_mul_cycle, hS, hT, htr]
  rw [← hS, ← hT, Matrix.mul_assoc, ← Matrix.mul_assoc S T T, hM0,
    Matrix.zero_mul, Matrix.mul_zero]

private lemma subsystemLift_eq_piKronecker_update [DecidableEq ι] [∀ j, DecidableEq (α j)]
    {R : Type*} [CommMonoidWithZero R] (i : ι) (A : Matrix (α i) (α i) R) :
    subsystemLift i A =
      piKronecker (Function.update (fun j ↦ (1 : Matrix (α j) (α j) R)) i A) := by
  ext σ τ; rw [subsystemLift_apply, piKronecker_apply, Fintype.prod_eq_mul_prod_subtype_ne _ i,
    Function.update_self]; split_ifs with h
  · rw [Finset.prod_eq_one fun j _ ↦ by simp [Function.update_of_ne j.property, h j.val
      j.property], mul_one]
  · push Not at h; obtain ⟨j, hj, hne⟩ := h
    rw [Finset.prod_eq_zero (Finset.mem_univ (⟨j, hj⟩ : {k : ι // k ≠ i}))
      (by simp [Function.update_of_ne hj, hne]), mul_zero]

/-- **Support Localization Theorem**: for any positive semidefinite coupling `Γ` with marginals
`γ i` (`PosSemidef`), lifting `Γ` to the tensor product of support spaces `SupportIdx (hγ i)`
via `W := fun i ↦ supportIsometry (hγ i)` preserves `Γ` without loss (`W_⊗ G W_⊗ᴴ = Γ`),
preserves positivity and trace, and compresses every marginal to the positive definite
`supportState (hγ i)`. -/
theorem support_localization_of_marginals {𝕜 : Type*} [DecidableEq ι] [∀ j, Fintype (α j)]
    [∀ j, DecidableEq (α j)] [RCLike 𝕜] {γ : ∀ i, Matrix (α i) (α i) 𝕜}
    (hγ : ∀ i, (γ i).PosSemidef) {Γ : Matrix (∀ i, α i) (∀ i, α i) 𝕜}
    (hΓ : Γ.PosSemidef) (hmarg : ∀ i, marginal i Γ = γ i) :
    let W : ∀ i, Matrix (α i) (SupportIdx (hγ i)) 𝕜 := fun i ↦ supportIsometry (hγ i)
    let G : Matrix (∀ i, SupportIdx (hγ i)) (∀ i, SupportIdx (hγ i)) 𝕜 :=
      (piIsometry W)ᴴ * Γ * piIsometry W
    piIsometry W * G * (piIsometry W)ᴴ = Γ ∧ G.PosSemidef ∧ G.trace = Γ.trace ∧
      ∀ i, marginal i G = supportState (hγ i) := by
  intro W G; let Q : ∀ i, Matrix (α i) (α i) 𝕜 := fun i ↦ W i * (W i)ᴴ
  have hQ_fix (i : ι) : subsystemLift i (Q i) * Γ = Γ := by
    have hpsd : (1 - subsystemLift i (Q i)).PosSemidef := by
      rw [← subsystemLift_one i, ← subsystemLift_sub]
      exact (posSemidef_one_sub_supportIsometry_mul_conjTranspose (hγ i)).subsystemLift i
    simpa [sub_mul, sub_eq_zero, eq_comm] using posSemidef_mul_eq_zero_of_trace_mul_eq_zero hpsd hΓ
      (by rw [← subsystemLift_one i, ← subsystemLift_sub, ← trace_mul_marginal, hmarg i,
        one_sub_supportIsometry_mul_conjTranspose_mul (hγ i), trace_zero])
  let piDiag (s : Finset ι) := piKronecker (fun i ↦ if i ∈ s then Q i else 1)
  have hdiag_fix (s : Finset ι) : piDiag s * Γ = Γ := by
    induction s using Finset.induction_on with
    | empty => rw [show piDiag ∅ = 1 by simp [piDiag, piKronecker_one], Matrix.one_mul]
    | @insert i s hi ih =>
      rw [show piDiag (insert i s) = subsystemLift i (Q i) * piDiag s by
        rw [subsystemLift_eq_piKronecker_update]; dsimp only [piDiag]; rw [piKronecker_mul]
        congr 1; funext j; by_cases hji : j = i <;> [subst hji; skip] <;> simp [*],
        Matrix.mul_assoc, ih, hQ_fix i]
  have hproj_left : (piIsometry W * (piIsometry W)ᴴ) * Γ = Γ := by
    rw [piIsometry_mul_conjTranspose_eq_piKronecker]; simpa [piDiag, Q] using hdiag_fix Finset.univ
  have hloc : piIsometry W * G * (piIsometry W)ᴴ = Γ := by
    rw [show piIsometry W * G * (piIsometry W)ᴴ =
      (piIsometry W * (piIsometry W)ᴴ) * Γ * (piIsometry W * (piIsometry W)ᴴ) by
      simp only [G, Matrix.mul_assoc], hproj_left]
    simpa [conjTranspose_mul, hΓ.isHermitian.eq] using congrArg conjTranspose hproj_left
  have hiso : ∀ i, (W i)ᴴ * W i = 1 := fun i ↦ conjTranspose_mul_supportIsometry (hγ i)
  refine ⟨hloc, hΓ.conjTranspose_mul_mul_same _, by
    rw [show G.trace = (piIsometry W * (piIsometry W)ᴴ * Γ).trace from trace_mul_cycle _ _ _,
      hproj_left], fun i ↦ ?_⟩
  have h1 : marginal i Γ = W i * marginal i G * (W i)ᴴ := by
    conv_lhs => rw [← hloc]; exact marginal_piIsometry_conj W hiso i G
  rw [show marginal i G = (W i)ᴴ * (W i * marginal i G * (W i)ᴴ) * W i by
    simp only [← Matrix.mul_assoc]; rw [Matrix.mul_assoc _ (W i)ᴴ (W i), hiso i,
      Matrix.one_mul, Matrix.mul_one], ← h1, hmarg i]; rfl
end MultipartiteLocalization

/-! ### 5. Non-vacuity and sharpness witnesses -/
section Witnesses
private lemma card_supportIdx_eq_one_of_sq_eq_self_trace_one {n 𝕜 : Type*} [Fintype n]
    [DecidableEq n] [RCLike 𝕜] {γ : Matrix n n 𝕜} (hγ : γ.PosSemidef)
    (hsq : γ * γ = γ) (htr : γ.trace = 1) :
    Fintype.card (SupportIdx hγ) = 1 := by
  have heig_sq (k : n) :
      (hγ.isHermitian.eigenvalues k) ^ 2 = hγ.isHermitian.eigenvalues k := by
    let V : Matrix n n 𝕜 := hγ.isHermitian.eigenvectorUnitary
    have hD : Vᴴ * γ * V = diagonal (RCLike.ofReal ∘ hγ.isHermitian.eigenvalues) := by
      have hst := hγ.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
      rwa [Unitary.conjStarAlgAut_star_apply, ← Unitary.coe_star] at hst
    have hV1 : V * Vᴴ = 1 := Unitary.coe_mul_star_self hγ.isHermitian.eigenvectorUnitary
    have hmul : (Vᴴ * γ * V) * (Vᴴ * γ * V) = Vᴴ * γ * V := by
      calc (Vᴴ * γ * V) * (Vᴴ * γ * V)
          = Vᴴ * γ * (V * Vᴴ) * γ * V := by simp only [Matrix.mul_assoc]
        _ = Vᴴ * (γ * γ) * V := by simp only [hV1, Matrix.mul_one, Matrix.mul_assoc]
        _ = Vᴴ * γ * V := by rw [hsq]
    rw [hD, diagonal_mul_diagonal] at hmul
    have hk := congrArg RCLike.re (congr_fun₂ hmul k k)
    simpa [sq] using hk
  have hsum1 : ∑ k : SupportIdx hγ, (1 : ℝ) = ∑ k : n, hγ.isHermitian.eigenvalues k := by
    have hpart := Fintype.sum_subtype_add_sum_subtype
      (fun k : n ↦ 0 < hγ.isHermitian.eigenvalues k) hγ.isHermitian.eigenvalues
    rw [← hpart]
    have hzero : ∑ k : {k : n // ¬ 0 < hγ.isHermitian.eigenvalues k},
        hγ.isHermitian.eigenvalues k.val = 0 :=
      Finset.sum_eq_zero fun k _ ↦
        le_antisymm (not_lt.mp k.property) (hγ.eigenvalues_nonneg k.val)
    rw [hzero, add_zero]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hx := heig_sq k.val
    have hmul0 : hγ.isHermitian.eigenvalues k.val * (hγ.isHermitian.eigenvalues k.val - 1) = 0 := by
      linarith
    rcases mul_eq_zero.mp hmul0 with h0 | h1
    · exact absurd h0 (ne_of_gt k.property)
    · exact (sub_eq_zero.mp h1).symm
  have htr1 : ∑ k : n, hγ.isHermitian.eigenvalues k = 1 := by
    have := congrArg RCLike.re htr
    simpa [hγ.isHermitian.trace_eq_sum_eigenvalues] using this
  simpa using hsum1.trans htr1

/-- Concrete bipartite witness on `Fin 2 → Fin 2` over `ℂ` exhibiting:
1. a singular positive semidefinite marginal `γ₀ = diag(1, 0)` (not positive definite) and
   `γ₁ = 2⁻¹ • 1` with `trace = 1`, nontrivial support projection `Π_O ≠ 1`, support
   dimensions `1` and `2`, and exact entropy preservation `S(G) = S(Γ) = log 2`, and
2. both a nontrivial Hermitian kernel witness `W = (1, -1)` (`multiKroneckerSum W = 0`) and a
   traceless non-scalar Hermitian pair `W' = (diag(1, -1), -diag(1, -1))` outside the kernel
   (`multiKroneckerSum W' ≠ 0`). -/
theorem exists_multipartite_witnesses :
    (∃ (γ : ∀ _ : Fin 2, Matrix (Fin 2) (Fin 2) ℂ) (hγ : ∀ i, (γ i).PosSemidef)
        (Γ : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ),
        (¬ (γ 0).PosDef) ∧ (γ 0).trace = 1 ∧ (γ 1).PosDef ∧ (γ 1).trace = 1 ∧
        Γ.PosSemidef ∧ Γ.trace = 1 ∧ (∀ i, marginal i Γ = γ i) ∧
        Fintype.card (SupportIdx (hγ 0)) = 1 ∧ Fintype.card (SupportIdx (hγ 1)) = 2 ∧
        (∀ i, (supportState (hγ i)).PosDef) ∧
        let W : ∀ i, Matrix (Fin 2) (SupportIdx (hγ i)) ℂ := fun i ↦ supportIsometry (hγ i)
        let G : Matrix (∀ i, SupportIdx (hγ i)) (∀ i, SupportIdx (hγ i)) ℂ :=
          (piIsometry W)ᴴ * Γ * piIsometry W
        piIsometry W * (piIsometry W)ᴴ ≠ 1 ∧
          piIsometry W * G * (piIsometry W)ᴴ = Γ ∧ G.PosSemidef ∧ G.trace = 1 ∧
          (∀ i, marginal i G = supportState (hγ i)) ∧
          G.vonNeumannEntropy = Γ.vonNeumannEntropy ∧ Γ.vonNeumannEntropy = Real.log 2) ∧
    (∃ W : ∀ _ : Fin 2, Matrix (Fin 2) (Fin 2) ℂ,
      (∀ i, (W i).IsHermitian) ∧ W 0 ≠ 0 ∧ W 1 ≠ 0 ∧ multiKroneckerSum W = 0) ∧
    (∃ W' : ∀ _ : Fin 2, Matrix (Fin 2) (Fin 2) ℂ,
      (∀ i, (W' i).IsHermitian ∧ (W' i).trace = 0) ∧ W' 0 ≠ 0 ∧
        multiKroneckerSum W' ≠ 0) := by
  let γ : ∀ _ : Fin 2, Matrix (Fin 2) (Fin 2) ℂ := fun i ↦
    if i = 0 then diagonal fun j ↦ if j = 0 then 1 else 0
    else (2⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)
  have hγ : ∀ i, (γ i).PosSemidef := fun i ↦ by
    fin_cases i
    · exact PosSemidef.diagonal fun j ↦ by fin_cases j <;> norm_num
    · exact (PosDef.one.smul (by norm_num : (0 : ℝ) < 2⁻¹)).posSemidef
  have hγ_tr : ∀ i, (γ i).trace = 1 := fun i ↦ by
    fin_cases i
    · simp [γ, trace_diagonal]
    · simp [γ, trace_smul, trace_one, RCLike.real_smul_eq_coe_mul]
  have hγ1_pd : (γ 1).PosDef := by
    have hγ1 : γ 1 = (2⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by simp [γ]
    rw [hγ1]
    exact PosDef.one.smul (by norm_num : (0 : ℝ) < 2⁻¹)
  have hΓ_tr : (piKronecker γ).trace = 1 := by simp [trace_piKronecker, hγ_tr]
  have hΓ_marg : ∀ i, marginal i (piKronecker γ) = γ i := fun i ↦
    marginal_piKronecker_of_trace_one γ fun j _ ↦ hγ_tr j
  have hloc := support_localization_of_marginals hγ (PosSemidef.piKronecker hγ) hΓ_marg
  let W : ∀ i, Matrix (Fin 2) (SupportIdx (hγ i)) ℂ := fun i ↦ supportIsometry (hγ i)
  let G : Matrix (∀ i, SupportIdx (hγ i)) (∀ i, SupportIdx (hγ i)) ℂ :=
    (piIsometry W)ᴴ * piKronecker γ * piIsometry W
  have hS0 : Fintype.card (SupportIdx (hγ 0)) = 1 :=
    card_supportIdx_eq_one_of_sq_eq_self_trace_one (hγ 0)
      (by ext a b; fin_cases a <;> fin_cases b <;> simp [γ]) (hγ_tr 0)
  have hS1_eq : supportState (hγ 1) = (2⁻¹ : ℝ) • (1 : Matrix _ _ ℂ) := by
    have hγ1 : γ 1 = (2⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by simp [γ]
    rw [supportState_def]
    conv_lhs => lhs; rhs; rw [hγ1]
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, conjTranspose_mul_supportIsometry]
  have hS1 : Fintype.card (SupportIdx (hγ 1)) = 2 := by
    have htr : (supportState (hγ 1)).trace = 1 := (trace_supportState (hγ 1)).trans (hγ_tr 1)
    rw [hS1_eq, trace_smul, trace_one, RCLike.real_smul_eq_coe_mul] at htr
    have hre := congrArg RCLike.re htr
    simp only [RCLike.re_ofReal_mul, RCLike.natCast_re, RCLike.one_re] at hre
    have hcardR : (Fintype.card (SupportIdx (hγ 1)) : ℝ) = 2 := by linarith
    exact_mod_cast hcardR
  have hW_iso : (piIsometry W)ᴴ * piIsometry W = 1 :=
    conjTranspose_mul_piIsometry_of_isometry W fun i ↦ conjTranspose_mul_supportIsometry (hγ i)
  have hPi_ne : piIsometry W * (piIsometry W)ᴴ ≠ 1 := fun heq ↦ by
    have htr := congrArg trace heq
    rw [trace_mul_comm, hW_iso, trace_one, trace_one, Fintype.card_pi, Fin.prod_univ_two, hS0,
      hS1, Fintype.card_pi, Fin.prod_univ_two, Fintype.card_fin] at htr
    norm_num at htr
  have hEnt_eq : G.vonNeumannEntropy = (piKronecker γ).vonNeumannEntropy := by
    conv_rhs => rw [← hloc.1]
    exact (vonNeumannEntropy_conj_of_conjTranspose_mul_self hW_iso G).symm
  have hG_eq : G = (2⁻¹ : ℝ) • (1 : Matrix (∀ i, SupportIdx (hγ i)) _ ℂ) := by
    have hG_kron : G = piKronecker (fun i ↦ supportState (hγ i)) := by
      have hpiγ : piKronecker γ = piIsometry γ := by
        ext σ τ; simp [piKronecker_apply, piIsometry_apply]
      dsimp only [G]
      rw [hpiγ, piIsometry_conjTranspose, piIsometry_mul, piIsometry_mul]
      rfl
    have hS0_eq : supportState (hγ 0) = 1 := by
      have hsub : Subsingleton (SupportIdx (hγ 0)) :=
        Fintype.card_le_one_iff_subsingleton.mp hS0.le
      have htr : (supportState (hγ 0)).trace = 1 := (trace_supportState (hγ 0)).trans (hγ_tr 0)
      ext a b
      rw [Subsingleton.elim a b, Matrix.one_apply_eq]
      rw [Matrix.trace,
        Finset.sum_eq_single b (fun c _ hcb ↦ absurd (hsub.elim c b) hcb) (by simp)] at htr
      exact htr
    rw [hG_kron]
    ext σ τ
    simp only [piKronecker_apply, Fin.prod_univ_two, hS0_eq, hS1_eq, Matrix.smul_apply,
      Matrix.one_apply, RCLike.real_smul_eq_coe_mul]
    by_cases h0 : σ 0 = τ 0 <;> by_cases h1 : σ 1 = τ 1
    · have hσ : σ = τ := funext fun i ↦ by fin_cases i <;> assumption
      simp [hσ]
    · have hσ : σ ≠ τ := fun he ↦ h1 (congrFun he 1)
      simp [h0, h1, hσ]
    · have hσ : σ ≠ τ := fun he ↦ h0 (congrFun he 0)
      simp [h0, h1, hσ]
    · have hσ : σ ≠ τ := fun he ↦ h0 (congrFun he 0)
      simp [h0, h1, hσ]
  have hEnt_log2 : (piKronecker γ).vonNeumannEntropy = Real.log 2 := by
    have hcard : Fintype.card (∀ i, SupportIdx (hγ i)) = 2 := by
      rw [Fintype.card_pi, Fin.prod_univ_two, hS0, hS1]; norm_num
    have : Nonempty (∀ i, SupportIdx (hγ i)) := Fintype.card_pos_iff.mp (by omega)
    rw [← hEnt_eq, hG_eq]
    have hv := vonNeumannEntropy_inv_card_smul_one (𝕜 := ℂ) (m := ∀ i, SupportIdx (hγ i))
    rwa [hcard, Nat.cast_ofNat] at hv
  let W' : ∀ _ : Fin 2, Matrix (Fin 2) (Fin 2) ℂ := fun i ↦
    if i = 0 then diagonal ![1, -1] else -diagonal ![1, -1]
  refine ⟨⟨γ, hγ, piKronecker γ,
    fun h ↦ by have h1 := (posDef_diagonal_iff.mp h) 1; simp at h1, hγ_tr 0,
    hγ1_pd, hγ_tr 1, PosSemidef.piKronecker hγ, hΓ_tr, hΓ_marg,
    hS0, hS1, fun i ↦ posDef_supportState (hγ i), hPi_ne, hloc.1, hloc.2.1,
    hloc.2.2.1.trans hΓ_tr, hloc.2.2.2, hEnt_eq, hEnt_log2⟩,
    ⟨fun i ↦ if i = 0 then 1 else -1, fun i ↦ by fin_cases i <;> simp,
      fun h0 ↦ by have := congr_fun₂ h0 0 0; simp at this,
      fun h1 ↦ by have := congr_fun₂ h1 0 0; simp at this,
      (IsHermitian.multiKroneckerSum_eq_zero_iff fun i ↦ by fin_cases i <;> simp).mpr
        ⟨fun i ↦ if i = 0 then (1 : ℝ) else -1, by simp [Fin.sum_univ_two],
          fun i ↦ by fin_cases i <;> simp⟩⟩,
    ⟨W', fun i ↦ by
      fin_cases i
      · refine ⟨by ext a b; fin_cases a <;> fin_cases b <;> simp [W'], ?_⟩
        simp [W', trace_diagonal, Fin.sum_univ_two]
      · refine ⟨by ext a b; fin_cases a <;> fin_cases b <;> simp [W'], ?_⟩
        simp [W', trace_diagonal, Fin.sum_univ_two],
      fun h0 ↦ by have := congr_fun₂ h0 0 0; simp [W'] at this,
      fun h0 ↦ by
        let x : Fin 2 → Fin 2 := fun i ↦ if i = 0 then 0 else 1
        have hx := congr_fun₂ h0 x x
        simp [multiKroneckerSum_def, Matrix.sum_apply, subsystemLift_apply, Fin.sum_univ_two,
          W', x] at hx⟩⟩
end Witnesses
end Matrix
