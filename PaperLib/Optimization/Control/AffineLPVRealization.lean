module

public import PaperLib.Optimization.Control.AffineLPVCriteria

import Mathlib.Algebra.Field.Rat
import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Affine Linear Parameter-Varying Systems: Minimal Realizations and Kalman Reduction

This module develops the Petreczky–Tóth–Mercère minimal realization theory and Kalman reduction
for discrete-time affine linear parameter-varying (AF-LPV) state-space systems built on
`Dynamics.AffineLPV`:

1. **Minimality, isomorphism, and Kalman reduction**:
   under linear independence of `augBasis`, equivalence of minimality with joint reachability and
   observability (`Dynamics.AffineLPV.isMinimal_iff_isReachable_and_isObservable`), uniqueness of
   minimal realizations up to state-space isomorphism
   (`Dynamics.AffineLPV.isIso_of_isMinimal_of_isIOEquivalent`), and existence of minimal
   I/O-equivalent realizations via Kalman reduction
   (`Dynamics.AffineLPV.exists_minimal_isIOEquivalent`).
2. **Witnesses over `ℚ`**: nontrivial 2D minimal AF-LPV witness, non-minimal reducible 2D witness,
   and sharpness witness without linear independence of `augBasis`.

## Main declarations

- `Dynamics.AffineLPV.IsMinimal`, `Dynamics.AffineLPV.isIOEquivalent_reindex`,
  `Dynamics.AffineLPV.IsMinimal.dim_le`, `Dynamics.AffineLPV.IsIso`,
  `Dynamics.AffineLPV.IsIso.refl`, `Dynamics.AffineLPV.IsIso.symm`,
  `Dynamics.AffineLPV.IsIso.trans`, `Dynamics.AffineLPV.IsIso.markovParam`,
  `Dynamics.AffineLPV.IsIso.isIOEquivalent`, `Dynamics.AffineLPV.IsIso.dim_eq`.
- `Dynamics.AffineLPV.isMinimal_iff_isReachable_and_isObservable`,
  `Dynamics.AffineLPV.isIso_of_isMinimal_of_isIOEquivalent`,
  `Dynamics.AffineLPV.exists_minimal_isIOEquivalent`.
- `Dynamics.AffineLPV.exists_minimal_fin_two_rat_witness`,
  `Dynamics.AffineLPV.exists_nonminimal_reducible_rat_witness`,
  `Dynamics.AffineLPV.exists_sharpness_non_linearIndependent_witness`.

## References

* Mihály Petreczky, Ziad Alkhoury, Guillaume Mercère, *On the equivalence between functionally
  affine LPV state-space representations and LFT models*, arXiv:2505.14993 (2025) (source
  licensed under CC BY 4.0).
-/

public section

open scoped Matrix

namespace Dynamics

/-! ### 5. Minimality, isomorphism, and Kalman reduction -/

section RealizationTheory

variable {P ι X U Y R : Type*}

/-- An AF-LPV realization is minimal over `R` if no I/O-equivalent realization on `Fin m` with
the same scheduling basis has strictly smaller state dimension. -/
def AffineLPV.IsMinimal [Semiring R] [Fintype ι] [Fintype X] [Fintype U]
    (sys : AffineLPV P ι X U Y R) : Prop :=
  ∀ (m : ℕ) (sys' : AffineLPV P ι (Fin m) U Y R),
    sys'.basis = sys.basis → sys'.IsIOEquivalent sys → sys.dim ≤ sys'.dim

/-- Definitional unfolding of `Dynamics.AffineLPV.IsMinimal`. -/
theorem AffineLPV.isMinimal_def [Semiring R] [Fintype ι] [Fintype X] [Fintype U]
    (sys : AffineLPV P ι X U Y R) :
    sys.IsMinimal =
      ∀ (m : ℕ) (sys' : AffineLPV P ι (Fin m) U Y R),
        sys'.basis = sys.basis → sys'.IsIOEquivalent sys → sys.dim ≤ sys'.dim := by
  rfl

private lemma stateTraj_reindex {X' : Type*} [Semiring R] [Fintype ι] [Fintype X] [Fintype X']
    [Fintype U] (sys : AffineLPV P ι X U Y R) (e : X ≃ X') (x₀ : X' → R) (u : ℕ → U → R)
    (p : ℕ → P) (t : ℕ) (x : X) :
    (sys.reindex e).stateTraj x₀ u p t (e x) = sys.stateTraj (x₀ ∘ e) u p t x := by
  induction t generalizing x with
  | zero => simp [AffineLPV.stateTraj_zero]
  | succ t ih =>
    simp only [AffineLPV.stateTraj_succ, Pi.add_apply, Matrix.mulVec, dotProduct]
    have hA : (sys.reindex e).matA (p t) = ((sys.matA (p t)).submatrix e.symm e.symm) := by
      ext a b
      simp [AffineLPV.matA_def, AffineLPV.reindex_def, Matrix.sum_apply, Matrix.smul_apply,
        Matrix.submatrix_apply]
    have hB : (sys.reindex e).matB (p t) = ((sys.matB (p t)).submatrix e.symm id) := by
      ext a u'
      simp [AffineLPV.matB_def, AffineLPV.reindex_def, Matrix.sum_apply, Matrix.smul_apply,
        Matrix.submatrix_apply]
    rw [hA, hB]
    simp only [Matrix.submatrix_apply, Equiv.symm_apply_apply, id_eq]
    congr 1
    rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [Equiv.symm_apply_apply, ih y]

/-- Reindexing along `e : X ≃ X'` preserves the zero-initial input-output map. -/
theorem AffineLPV.isIOEquivalent_reindex {X' : Type*} [Semiring R] [Fintype ι]
    [Fintype X] [Fintype X'] [Fintype U] (sys : AffineLPV P ι X U Y R) (e : X ≃ X') :
    (sys.reindex e).IsIOEquivalent sys := by
  rw [isIOEquivalent_iff_forall]
  intro u p t
  ext y
  simp only [ioMap_apply, outputTraj_apply, Pi.add_apply, Matrix.mulVec, dotProduct]
  have hC : (sys.reindex e).matC (p t) = (sys.matC (p t)).submatrix id e.symm := by
    ext y' a
    simp [AffineLPV.matC_def, AffineLPV.reindex_def, Matrix.sum_apply, Matrix.smul_apply,
      Matrix.submatrix_apply]
  have hD : (sys.reindex e).matD (p t) = sys.matD (p t) := by
    ext y' u'
    simp [AffineLPV.matD_def, AffineLPV.reindex_def]
  rw [hC, hD]
  congr 1
  rw [← e.sum_comp]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp only [Matrix.submatrix_apply, id_eq, Equiv.symm_apply_apply]
  have hst := stateTraj_reindex sys e 0 u p t x
  have h0 : ((0 : X' → R) ∘ e) = (0 : X → R) := rfl
  rw [h0] at hst
  rw [hst]

/-- A minimal AF-LPV realization has dimension `≤ sys'.dim` compared against any I/O-equivalent
realization `sys'` on an arbitrary finite state index type `X' : Type w`. -/
theorem AffineLPV.IsMinimal.dim_le {X' : Type*} [Semiring R] [Fintype ι] [Fintype X]
    [Fintype X'] [Fintype U] {sys : AffineLPV P ι X U Y R} (hmin : sys.IsMinimal)
    (sys' : AffineLPV P ι X' U Y R) (hbasis : sys'.basis = sys.basis)
    (hio : sys'.IsIOEquivalent sys) :
    sys.dim ≤ sys'.dim := by
  let e := Fintype.equivFin X'
  let sysFin := sys'.reindex e
  have hbasisFin : sysFin.basis = sys.basis := by
    simpa [sysFin, AffineLPV.reindex_def] using hbasis
  have hle := hmin (Fintype.card X') sysFin hbasisFin ((sys'.isIOEquivalent_reindex e).trans hio)
  simpa [sysFin, AffineLPV.dim_def] using hle

/-- State-space isomorphism between two AF-LPV realizations with shared `basis`: an invertible
matrix `T : Matrix X₂ X₁ R` (with two-sided inverse `S : Matrix X₁ X₂ R`) intertwining
`A, B, C, D`. -/
def AffineLPV.IsIso {X₁ X₂ : Type*} [Semiring R] [Fintype X₁] [DecidableEq X₁]
    [Fintype X₂] [DecidableEq X₂] (sys₁ : AffineLPV P ι X₁ U Y R)
    (sys₂ : AffineLPV P ι X₂ U Y R) : Prop :=
  sys₁.basis = sys₂.basis ∧
    ∃ (T : Matrix X₂ X₁ R) (S : Matrix X₁ X₂ R),
      T * S = 1 ∧ S * T = 1 ∧
      (∀ i, T * sys₁.A i = sys₂.A i * T) ∧
      (∀ i, T * sys₁.B i = sys₂.B i) ∧
      (∀ i, sys₂.C i * T = sys₁.C i) ∧
      (∀ i, sys₂.D i = sys₁.D i)

/-- Definitional unfolding of `Dynamics.AffineLPV.IsIso`. -/
theorem AffineLPV.isIso_def {X₁ X₂ : Type*} [Semiring R] [Fintype X₁] [DecidableEq X₁]
    [Fintype X₂] [DecidableEq X₂] (sys₁ : AffineLPV P ι X₁ U Y R)
    (sys₂ : AffineLPV P ι X₂ U Y R) :
    sys₁.IsIso sys₂ =
      (sys₁.basis = sys₂.basis ∧
        ∃ (T : Matrix X₂ X₁ R) (S : Matrix X₁ X₂ R),
          T * S = 1 ∧ S * T = 1 ∧
          (∀ i, T * sys₁.A i = sys₂.A i * T) ∧
          (∀ i, T * sys₁.B i = sys₂.B i) ∧
          (∀ i, sys₂.C i * T = sys₁.C i) ∧
          (∀ i, sys₂.D i = sys₁.D i)) := by
  rfl

/-- Reflexivity of `Dynamics.AffineLPV.IsIso`. -/
theorem AffineLPV.IsIso.refl [Semiring R] [Fintype X] [DecidableEq X]
    (sys : AffineLPV P ι X U Y R) :
    sys.IsIso sys :=
  ⟨rfl, 1, 1, Matrix.one_mul 1, Matrix.one_mul 1,
    fun i ↦ by simp, fun i ↦ by simp, fun i ↦ by simp, fun _ ↦ rfl⟩

/-- Symmetry of `Dynamics.AffineLPV.IsIso`. -/
theorem AffineLPV.IsIso.symm {X₁ X₂ : Type*} [Semiring R] [Fintype X₁] [DecidableEq X₁]
    [Fintype X₂] [DecidableEq X₂] {sys₁ : AffineLPV P ι X₁ U Y R}
    {sys₂ : AffineLPV P ι X₂ U Y R} (h : sys₁.IsIso sys₂) :
    sys₂.IsIso sys₁ := by
  rcases h with ⟨hbasis, T, S, hTS, hST, hA, hB, hC, hD⟩
  refine ⟨hbasis.symm, S, T, hST, hTS, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ (hD i).symm⟩
  · calc S * sys₂.A i = S * (sys₂.A i * 1) := by rw [Matrix.mul_one]
      _ = S * (sys₂.A i * (T * S)) := by rw [hTS]
      _ = S * ((sys₂.A i * T) * S) := by rw [Matrix.mul_assoc]
      _ = (S * T) * (sys₁.A i * S) := by rw [← hA i]; simp only [Matrix.mul_assoc]
      _ = sys₁.A i * S := by rw [hST, Matrix.one_mul]
  · rw [← hB i, ← Matrix.mul_assoc, hST, Matrix.one_mul]
  · rw [← hC i, Matrix.mul_assoc, hTS, Matrix.mul_one]

/-- Transitivity of `Dynamics.AffineLPV.IsIso`. -/
theorem AffineLPV.IsIso.trans {X₁ X₂ X₃ : Type*} [Semiring R] [Fintype X₁] [DecidableEq X₁]
    [Fintype X₂] [DecidableEq X₂] [Fintype X₃] [DecidableEq X₃]
    {sys₁ : AffineLPV P ι X₁ U Y R} {sys₂ : AffineLPV P ι X₂ U Y R}
    {sys₃ : AffineLPV P ι X₃ U Y R} (h₁₂ : sys₁.IsIso sys₂) (h₂₃ : sys₂.IsIso sys₃) :
    sys₁.IsIso sys₃ := by
  rcases h₁₂ with ⟨hb₁₂, T₁, S₁, hTS₁, hST₁, hA₁, hB₁, hC₁, hD₁⟩
  rcases h₂₃ with ⟨hb₂₃, T₂, S₂, hTS₂, hST₂, hA₂, hB₂, hC₂, hD₂⟩
  refine ⟨hb₁₂.trans hb₂₃, T₂ * T₁, S₁ * S₂, ?_, ?_, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_,
    fun i ↦ (hD₂ i).trans (hD₁ i)⟩
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc T₁, hTS₁, Matrix.one_mul, hTS₂]
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc S₂, hST₂, Matrix.one_mul, hST₁]
  · rw [Matrix.mul_assoc, hA₁, ← Matrix.mul_assoc, hA₂, Matrix.mul_assoc]
  · rw [Matrix.mul_assoc, hB₁, hB₂]
  · rw [← Matrix.mul_assoc, hC₂, hC₁]

/-- Isomorphic realizations have equal Markov parameters. -/
theorem AffineLPV.IsIso.markovParam {X₁ X₂ : Type*} [Semiring R] [Fintype X₁] [DecidableEq X₁]
    [Fintype X₂] [DecidableEq X₂] {sys₁ : AffineLPV P ι X₁ U Y R}
    {sys₂ : AffineLPV P ι X₂ U Y R} (h : sys₁.IsIso sys₂) (v : List (Option ι))
    (i j : Option ι) :
    sys₁.markovParam v i j = sys₂.markovParam v i j := by
  rcases h with ⟨_, T, S, hTS, hST, hA, hB, hC, _⟩
  have hW : T * wordMat sys₁.A v = wordMat sys₂.A v * T := by
    induction v with
    | nil => simp
    | cons a w ih =>
      simp only [wordMat_cons, ← Matrix.mul_assoc, ih]
      rw [Matrix.mul_assoc, hA a, ← Matrix.mul_assoc]
  rw [AffineLPV.markovParam_def, AffineLPV.markovParam_def, ← hC i, ← hB j]
  calc sys₂.C i * T * wordMat sys₁.A v * sys₁.B j
      = sys₂.C i * (T * wordMat sys₁.A v) * sys₁.B j := by simp only [Matrix.mul_assoc]
    _ = sys₂.C i * (wordMat sys₂.A v * T) * sys₁.B j := by rw [hW]
    _ = sys₂.C i * wordMat sys₂.A v * (T * sys₁.B j) := by simp only [Matrix.mul_assoc]

/-- Isomorphic realizations are input-output equivalent. -/
theorem AffineLPV.IsIso.isIOEquivalent {X₁ X₂ : Type*} [CommSemiring R] [Fintype ι]
    [Fintype X₁] [DecidableEq X₁] [Fintype X₂] [DecidableEq X₂] [Fintype U]
    {sys₁ : AffineLPV P ι X₁ U Y R} {sys₂ : AffineLPV P ι X₂ U Y R}
    (h : sys₁.IsIso sys₂) :
    sys₁.IsIOEquivalent sys₂ := by
  have hD : ∀ i, sys₁.D i = sys₂.D i := by
    rcases h with ⟨_, _, _, _, _, _, _, _, hD⟩
    exact fun i ↦ (hD i).symm
  exact isIOEquivalent_of_markovParam_eq h.1 hD h.markovParam

section FieldRealization
variable {K : Type*} [Field K]

/-- State-space isomorphism preserves state-space dimension over a field. -/
theorem AffineLPV.IsIso.dim_eq {X₁ X₂ : Type*} [Fintype X₁] [DecidableEq X₁]
    [Fintype X₂] [DecidableEq X₂] {sys₁ : AffineLPV P ι X₁ U Y K}
    {sys₂ : AffineLPV P ι X₂ U Y K} (h : sys₁.IsIso sys₂) :
    sys₁.dim = sys₂.dim := by
  rcases h with ⟨_, T, S, hTS, hST, _⟩
  let E : (X₁ → K) ≃ₗ[K] (X₂ → K) :=
    { toLinearMap := T.mulVecLin
      invFun := S.mulVecLin
      left_inv := fun x ↦ by
        change S.mulVecLin (T.mulVecLin x) = x
        rw [← LinearMap.comp_apply, ← Matrix.mulVecLin_mul, hST, Matrix.mulVecLin_one,
          LinearMap.id_apply]
      right_inv := fun y ↦ by
        change T.mulVecLin (S.mulVecLin y) = y
        rw [← LinearMap.comp_apply, ← Matrix.mulVecLin_mul, hTS, Matrix.mulVecLin_one,
          LinearMap.id_apply] }
  have hfr := E.finrank_eq
  simpa [Module.finrank_fintype_fun_eq_card K, dim_def] using hfr

private def reachGen {X : Type*} [Fintype X] [DecidableEq X]
    (sys : AffineLPV P ι X U Y K) : (List (Option ι) × Option ι × U) → (X → K)
  | ⟨v, j, u⟩ => (wordMat sys.A v * sys.B j).col u

private noncomputable def reachLinComb {X : Type*} [Fintype X] [DecidableEq X]
    (sys : AffineLPV P ι X U Y K) :
    (List (Option ι) × Option ι × U →₀ K) →ₗ[K] (X → K) :=
  Finsupp.linearCombination K (reachGen sys)

private lemma mulVec_CW_reachGen {X : Type*} [Fintype X] [DecidableEq X]
    (sys : AffineLPV P ι X U Y K) (w v : List (Option ι)) (i j : Option ι) (u : U) (y : Y) :
    ((sys.C i * wordMat sys.A w) *ᵥ reachGen sys (v, j, u)) y =
      sys.markovParam (v ++ w) i j y u := by
  have hcol : ((sys.C i * wordMat sys.A w) *ᵥ (wordMat sys.A v * sys.B j).col u) y =
      ((sys.C i * wordMat sys.A w) * (wordMat sys.A v * sys.B j)) y u := by
    simp [Matrix.mulVec, dotProduct, Matrix.mul_apply]
  rw [reachGen, hcol, AffineLPV.markovParam_def, wordMat_append]
  simp only [Matrix.mul_assoc]

private lemma mulVec_A_reachGen {X : Type*} [Fintype X] [DecidableEq X]
    (sys : AffineLPV P ι X U Y K) (i : Option ι) (v : List (Option ι))
    (j : Option ι) (u : U) :
    sys.A i *ᵥ reachGen sys (v, j, u) = reachGen sys (v ++ [i], j, u) := by
  ext x
  simp [reachGen, wordMat_concat, Matrix.mul_assoc, Matrix.mulVec, dotProduct, Matrix.mul_apply]

section FieldKalman
variable [Fintype U]

private lemma reachGen_col {X : Type*} [Fintype X] [DecidableEq X] [DecidableEq U]
    (sys : AffineLPV P ι X U Y K) (v : List (Option ι)) (j : Option ι) (u : U) :
    reachGen sys (v, j, u) = (wordMat sys.A v * sys.B j) *ᵥ Pi.single u 1 := by
  ext x
  simp [reachGen, Matrix.mulVec_single]

private noncomputable def reachRestriction {X : Type*} [Fintype X] [DecidableEq X]
    (sys : AffineLPV P ι X U Y K) :
    AffineLPV P ι (Fin (Module.finrank K sys.reachSubmodule)) U Y K :=
  let _ := Classical.decEq U
  let Rsub := sys.reachSubmodule
  let bR := Module.finBasis K Rsub
  let ΦR : (Fin (Module.finrank K Rsub) → K) ≃ₗ[K] Rsub := bR.equivFun.symm
  let inclR : (Fin (Module.finrank K Rsub) → K) →ₗ[K] (X → K) := Rsub.subtype.comp ΦR.toLinearMap
  { basis := sys.basis
    A := fun i ↦ LinearMap.toMatrix'
      (ΦR.symm.toLinearMap.comp
        (((sys.A i).mulVecLin.restrict fun x hx ↦
          sys.map_mulVecLin_reachSubmodule_le i ⟨x, hx, rfl⟩).comp
          ΦR.toLinearMap))
    B := fun j ↦ LinearMap.toMatrix'
      (ΦR.symm.toLinearMap.comp
        (LinearMap.codRestrict Rsub (sys.B j).mulVecLin fun u ↦ by
          dsimp [Rsub]
          rw [AffineLPV.reachSubmodule_def]
          exact Submodule.mem_iSup_of_mem [] <| Submodule.mem_iSup_of_mem j ⟨u, by simp⟩))
    C := fun i ↦ LinearMap.toMatrix' ((sys.C i).mulVecLin.comp inclR)
    D := sys.D }

private lemma reachRestriction_markovParam_and_reach {X : Type*} [Fintype X] [DecidableEq X]
    (sys : AffineLPV P ι X U Y K) :
    (reachRestriction sys).basis = sys.basis ∧
    (∀ i, (reachRestriction sys).D i = sys.D i) ∧
    (∀ v i j, (reachRestriction sys).markovParam v i j = sys.markovParam v i j) ∧
    (reachRestriction sys).IsReachable := by
  classical
  let Rsub := sys.reachSubmodule
  let bR := Module.finBasis K Rsub
  let ΦR : (Fin (Module.finrank K Rsub) → K) ≃ₗ[K] Rsub := bR.equivFun.symm
  let inclR : (Fin (Module.finrank K Rsub) → K) →ₗ[K] (X → K) := Rsub.subtype.comp ΦR.toLinearMap
  have hincl_inj : Function.Injective inclR := Rsub.subtype_injective.comp ΦR.injective
  have hA : ∀ i, inclR.comp ((reachRestriction sys).A i).mulVecLin =
      (sys.A i).mulVecLin.comp inclR := by
    intro i
    apply LinearMap.ext
    intro z
    simp only [reachRestriction, LinearMap.comp_apply, Matrix.mulVecLin_apply,
      LinearMap.toMatrix'_mulVec, LinearEquiv.coe_toLinearMap, ΦR, bR, Rsub,
      LinearEquiv.apply_symm_apply, LinearMap.restrict_apply, Submodule.coe_subtype, inclR]
  have hB : ∀ j, inclR.comp ((reachRestriction sys).B j).mulVecLin = (sys.B j).mulVecLin := by
    intro j
    apply LinearMap.ext
    intro u
    simp only [reachRestriction, LinearMap.comp_apply, Matrix.mulVecLin_apply,
      LinearMap.toMatrix'_mulVec, LinearEquiv.coe_toLinearMap, ΦR, bR, Rsub,
      LinearEquiv.apply_symm_apply, LinearMap.codRestrict_apply, Submodule.coe_subtype, inclR]
  have hC : ∀ i, ((reachRestriction sys).C i).mulVecLin = (sys.C i).mulVecLin.comp inclR := by
    intro i
    apply LinearMap.ext
    intro z
    simp only [reachRestriction, LinearMap.comp_apply, Matrix.mulVecLin_apply,
      LinearMap.toMatrix'_mulVec, LinearEquiv.coe_toLinearMap, ΦR, bR, Rsub,
      Submodule.coe_subtype, inclR]
  have hW : ∀ v, inclR.comp (wordMat (reachRestriction sys).A v).mulVecLin =
      (wordMat sys.A v).mulVecLin.comp inclR := by
    intro v
    induction v with
    | nil => simp [Matrix.mulVecLin_one]
    | cons a w ih =>
      simp only [wordMat_cons, Matrix.mulVecLin_mul]
      rw [← LinearMap.comp_assoc, ih, LinearMap.comp_assoc, hA a, ← LinearMap.comp_assoc]
  have hWB : ∀ v j, inclR.comp (wordMat (reachRestriction sys).A v *
      (reachRestriction sys).B j).mulVecLin = (wordMat sys.A v * sys.B j).mulVecLin := by
    intro v j
    rw [Matrix.mulVecLin_mul, ← LinearMap.comp_assoc, hW v, LinearMap.comp_assoc, hB j,
      Matrix.mulVecLin_mul]
  refine ⟨rfl, fun _ ↦ rfl, fun v i j ↦ ?_, ?_⟩
  · apply Matrix.toLin'.injective
    rw [Matrix.toLin'_apply', Matrix.toLin'_apply']
    simp only [AffineLPV.markovParam_def, Matrix.mul_assoc]
    rw [Matrix.mulVecLin_mul, hC i, LinearMap.comp_assoc, hWB v j, ← Matrix.mulVecLin_mul]
  · rw [AffineLPV.isReachable_iff, Submodule.eq_top_iff']
    intro z
    have hz : inclR z ∈ sys.reachSubmodule := (ΦR z).property
    have hmap :
        Submodule.map inclR (reachRestriction sys).reachSubmodule = sys.reachSubmodule := by
      rw [AffineLPV.reachSubmodule_def, Submodule.map_iSup]
      simp only [Submodule.map_iSup, ← LinearMap.range_comp, hWB]
      rw [← AffineLPV.reachSubmodule_def]
    have hz' : inclR z ∈ Submodule.map inclR (reachRestriction sys).reachSubmodule := by
      rw [hmap]
      exact hz
    rw [Submodule.mem_map] at hz'
    obtain ⟨w, hw, hweq⟩ := hz'
    exact (hincl_inj hweq) ▸ hw

private noncomputable def obsQuotient {X : Type*} [Fintype X] [DecidableEq X]
    (sys : AffineLPV P ι X U Y K) :
    AffineLPV P ι (Fin (Module.finrank K ((X → K) ⧸ sys.unobsSubmodule))) U Y K :=
  let _ := Classical.decEq U
  let Usub := sys.unobsSubmodule
  let Q := (X → K) ⧸ Usub
  let bQ := Module.finBasis K Q
  let ΦQ : Q ≃ₗ[K] (Fin (Module.finrank K Q) → K) := bQ.equivFun
  let projQ : (X → K) →ₗ[K] (Fin (Module.finrank K Q) → K) := ΦQ.toLinearMap.comp Usub.mkQ
  { basis := sys.basis
    A := fun i ↦ LinearMap.toMatrix'
      (ΦQ.toLinearMap.comp
        ((Usub.mapQ Usub (sys.A i).mulVecLin
          (Submodule.map_le_iff_le_comap.mp (sys.map_mulVecLin_unobsSubmodule_le i))).comp
          ΦQ.symm.toLinearMap))
    B := fun j ↦ LinearMap.toMatrix' (projQ.comp (sys.B j).mulVecLin)
    C := fun i ↦ LinearMap.toMatrix'
      ((Usub.liftQ (sys.C i).mulVecLin fun x hx ↦ by
        rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
        have hx' := (sys.mem_unobsSubmodule_iff x).mp hx [] i
        simpa using hx').comp ΦQ.symm.toLinearMap)
    D := sys.D }

private lemma obsQuotient_markovParam_and_obs {X : Type*} [Fintype X] [DecidableEq X]
    (sys : AffineLPV P ι X U Y K) :
    (obsQuotient sys).basis = sys.basis ∧
    (∀ i, (obsQuotient sys).D i = sys.D i) ∧
    (∀ v i j, (obsQuotient sys).markovParam v i j = sys.markovParam v i j) ∧
    (sys.IsReachable → (obsQuotient sys).IsReachable) ∧
    (obsQuotient sys).IsObservable := by
  classical
  let Usub := sys.unobsSubmodule
  let Q := (X → K) ⧸ Usub
  let bQ := Module.finBasis K Q
  let ΦQ : Q ≃ₗ[K] (Fin (Module.finrank K Q) → K) := bQ.equivFun
  let projQ : (X → K) →ₗ[K] (Fin (Module.finrank K Q) → K) := ΦQ.toLinearMap.comp Usub.mkQ
  have hproj_surj : Function.Surjective projQ := ΦQ.surjective.comp (Submodule.mkQ_surjective _)
  have hproj_ker : LinearMap.ker projQ = Usub := by
    rw [LinearMap.ker_comp, LinearEquiv.ker, Submodule.comap_bot, Usub.ker_mkQ]
  have hA : ∀ i, ((obsQuotient sys).A i).mulVecLin.comp projQ =
      projQ.comp (sys.A i).mulVecLin := by
    intro i
    apply LinearMap.ext
    intro x
    simp only [obsQuotient, LinearMap.comp_apply, Matrix.mulVecLin_apply,
      LinearMap.toMatrix'_mulVec, LinearEquiv.coe_toLinearMap, projQ, ΦQ, bQ, Usub, Q,
      LinearEquiv.symm_apply_apply, Submodule.mkQ_apply, Submodule.mapQ_apply]
  have hB : ∀ j, ((obsQuotient sys).B j).mulVecLin = projQ.comp (sys.B j).mulVecLin := by
    intro j
    apply LinearMap.ext
    intro u
    simp only [obsQuotient, LinearMap.comp_apply, Matrix.mulVecLin_apply,
      LinearMap.toMatrix'_mulVec, LinearEquiv.coe_toLinearMap, projQ, ΦQ, bQ, Usub, Q]
  have hC : ∀ i, ((obsQuotient sys).C i).mulVecLin.comp projQ = (sys.C i).mulVecLin := by
    intro i
    apply LinearMap.ext
    intro x
    simp only [obsQuotient, LinearMap.comp_apply, Matrix.mulVecLin_apply,
      LinearMap.toMatrix'_mulVec, LinearEquiv.coe_toLinearMap, projQ, ΦQ, bQ, Usub, Q,
      LinearEquiv.symm_apply_apply, Submodule.mkQ_apply, Submodule.liftQ_apply]
  have hW : ∀ v, (wordMat (obsQuotient sys).A v).mulVecLin.comp projQ =
      projQ.comp (wordMat sys.A v).mulVecLin := by
    intro v
    induction v with
    | nil => simp [Matrix.mulVecLin_one]
    | cons a w ih =>
      simp only [wordMat_cons, Matrix.mulVecLin_mul]
      rw [LinearMap.comp_assoc, hA a, ← LinearMap.comp_assoc, ih, LinearMap.comp_assoc]
  have hWB : ∀ v j, (wordMat (obsQuotient sys).A v * (obsQuotient sys).B j).mulVecLin =
      projQ.comp (wordMat sys.A v * sys.B j).mulVecLin := by
    intro v j
    rw [Matrix.mulVecLin_mul, hB j, ← LinearMap.comp_assoc, hW v, LinearMap.comp_assoc,
      Matrix.mulVecLin_mul]
  have hCW : ∀ v i, ((obsQuotient sys).C i * wordMat (obsQuotient sys).A v).mulVecLin.comp projQ =
      (sys.C i * wordMat sys.A v).mulVecLin := by
    intro v i
    rw [Matrix.mulVecLin_mul, LinearMap.comp_assoc, hW v, ← LinearMap.comp_assoc, hC i,
      Matrix.mulVecLin_mul]
  refine ⟨rfl, fun _ ↦ rfl, fun v i j ↦ ?_, fun hr ↦ ?_, ?_⟩
  · apply Matrix.toLin'.injective
    rw [Matrix.toLin'_apply', Matrix.toLin'_apply']
    simp only [AffineLPV.markovParam_def, Matrix.mul_assoc]
    rw [Matrix.mulVecLin_mul, hWB v j, ← LinearMap.comp_assoc, hC i, ← Matrix.mulVecLin_mul]
  · rw [AffineLPV.isReachable_iff] at hr
    rw [AffineLPV.isReachable_iff, Submodule.eq_top_iff']
    intro y
    obtain ⟨x, rfl⟩ := hproj_surj y
    have hx : x ∈ sys.reachSubmodule := by rw [hr]; trivial
    have hmap : Submodule.map projQ sys.reachSubmodule = (obsQuotient sys).reachSubmodule := by
      rw [AffineLPV.reachSubmodule_def, Submodule.map_iSup]
      simp only [Submodule.map_iSup, ← LinearMap.range_comp, ← hWB]
      rw [← AffineLPV.reachSubmodule_def]
    rw [← hmap]
    exact ⟨x, hx, rfl⟩
  · rw [AffineLPV.isObservable_iff, Submodule.eq_bot_iff]
    intro y hy
    obtain ⟨x, rfl⟩ := hproj_surj y
    have hx : x ∈ Usub := by
      rw [AffineLPV.mem_unobsSubmodule_iff]
      intro v i
      have hy' := (AffineLPV.mem_unobsSubmodule_iff _ _).mp hy v i
      have hcw := congrArg (· x) (hCW v i)
      simpa [Matrix.mulVecLin_apply] using hcw.symm.trans hy'
    rw [← hproj_ker, LinearMap.mem_ker] at hx
    exact hx

private lemma range_reachLinComb {X : Type*} [Fintype X] [DecidableEq X]
    (sys : AffineLPV P ι X U Y K) :
    LinearMap.range (reachLinComb sys) = sys.reachSubmodule := by
  classical
  rw [reachLinComb, Finsupp.range_linearCombination, AffineLPV.reachSubmodule_def]
  refine le_antisymm (Submodule.span_le.mpr ?_) (iSup₂_le fun v j ↦ ?_)
  · rintro y ⟨⟨v, j, u⟩, rfl⟩
    rw [reachGen_col]
    exact Submodule.mem_iSup_of_mem v <| Submodule.mem_iSup_of_mem j ⟨Pi.single u 1, rfl⟩
  · rintro y ⟨uVec, rfl⟩
    have hvec : (wordMat sys.A v * sys.B j) *ᵥ uVec =
        ∑ u : U, uVec u • reachGen sys (v, j, u) := by
      ext x; simp [reachGen, Matrix.mulVec, dotProduct, mul_comm]
    rw [Matrix.mulVecLin_apply, hvec]
    exact Submodule.sum_mem _ fun u _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨(v, j, u), rfl⟩)

private lemma reach_linComb_eq {X₁ X₂ : Type*} [Fintype X₁] [DecidableEq X₁]
    [Fintype X₂] [DecidableEq X₂] (sys₁ : AffineLPV P ι X₁ U Y K)
    (sys₂ : AffineLPV P ι X₂ U Y K)
    (hM : ∀ v i j, sys₁.markovParam v i j = sys₂.markovParam v i j) :
    LinearMap.range (reachLinComb sys₁) = sys₁.reachSubmodule ∧
    LinearMap.range (reachLinComb sys₂) = sys₂.reachSubmodule ∧
    ∀ c w i, (sys₁.C i * wordMat sys₁.A w) *ᵥ reachLinComb sys₁ c =
      (sys₂.C i * wordMat sys₂.A w) *ᵥ reachLinComb sys₂ c := by
  classical
  refine ⟨range_reachLinComb sys₁, range_reachLinComb sys₂, fun c w i ↦ ?_⟩
  induction c using Finsupp.induction with
  | zero => simp
  | single_add p a c hp ha ih =>
    rcases p with ⟨v, j, u⟩
    simp only [reachLinComb, map_add, Finsupp.linearCombination_single, Matrix.mulVec_add,
      Matrix.mulVec_smul] at ih ⊢
    rw [ih]
    congr 2
    ext y
    rw [mulVec_CW_reachGen sys₁, mulVec_CW_reachGen sys₂, hM (v ++ w) i j]

private lemma dim_le_of_reach_obs_markov {X₁ X₂ : Type*} [Fintype X₁] [DecidableEq X₁]
    [Fintype X₂] [DecidableEq X₂] (sys₁ : AffineLPV P ι X₁ U Y K)
    (sys₂ : AffineLPV P ι X₂ U Y K)
    (hr₁ : sys₁.IsReachable) (ho₁ : sys₁.IsObservable)
    (hM : ∀ v i j, sys₁.markovParam v i j = sys₂.markovParam v i j) :
    sys₁.dim ≤ sys₂.dim := by
  let L₁ := reachLinComb sys₁
  let L₂ := reachLinComb sys₂
  obtain ⟨hrange₁, _, heq⟩ := reach_linComb_eq sys₁ sys₂ hM
  have hker : LinearMap.ker L₂ ≤ LinearMap.ker L₁ := by
    intro c hc
    rw [LinearMap.mem_ker] at hc ⊢
    have hmem : L₁ c ∈ sys₁.unobsSubmodule := by
      rw [AffineLPV.mem_unobsSubmodule_iff]
      intro w i
      rw [heq c w i, hc, Matrix.mulVec_zero]
    rw [AffineLPV.isObservable_iff] at ho₁
    rw [ho₁] at hmem
    exact hmem
  have hrange_top : LinearMap.range L₁ = ⊤ :=
    hrange₁.trans ((AffineLPV.isReachable_iff sys₁).mp hr₁)
  let q₁ := LinearMap.quotKerEquivRange L₁
  let e₁ : ((List (Option ι) × Option ι × U →₀ K) ⧸ LinearMap.ker L₁) ≃ₗ[K] (X₁ → K) :=
    q₁.trans (LinearEquiv.ofTop _ hrange_top)
  let proj : ((List (Option ι) × Option ι × U →₀ K) ⧸ LinearMap.ker L₂) →ₗ[K]
      ((List (Option ι) × Option ι × U →₀ K) ⧸ LinearMap.ker L₁) :=
    Submodule.mapQ _ _ LinearMap.id hker
  have hproj_surj : Function.Surjective proj := by
    rintro ⟨c⟩
    exact ⟨Submodule.Quotient.mk c, rfl⟩
  let f : LinearMap.range L₂ →ₗ[K] (X₁ → K) :=
    e₁.toLinearMap.comp (proj.comp (LinearMap.quotKerEquivRange L₂).symm.toLinearMap)
  have hf_surj : Function.Surjective f :=
    e₁.surjective.comp (hproj_surj.comp (LinearMap.quotKerEquivRange L₂).symm.surjective)
  have hle := LinearMap.finrank_le_finrank_of_surjective hf_surj
  have hsub := Submodule.finrank_le (LinearMap.range L₂)
  simpa [Module.finrank_fintype_fun_eq_card K, AffineLPV.dim_def] using hle.trans hsub

private lemma isIso_of_reach_obs_markov {X₁ X₂ : Type*} [Fintype X₁] [DecidableEq X₁]
    [Fintype X₂] [DecidableEq X₂] (sys₁ : AffineLPV P ι X₁ U Y K)
    (sys₂ : AffineLPV P ι X₂ U Y K) (hbasis : sys₁.basis = sys₂.basis)
    (hr₁ : sys₁.IsReachable) (ho₁ : sys₁.IsObservable)
    (hr₂ : sys₂.IsReachable) (ho₂ : sys₂.IsObservable)
    (hD : ∀ i, sys₁.D i = sys₂.D i)
    (hM : ∀ v i j, sys₁.markovParam v i j = sys₂.markovParam v i j) :
    sys₁.IsIso sys₂ := by
  classical
  let L₁ := reachLinComb sys₁
  let L₂ := reachLinComb sys₂
  obtain ⟨hrange₁, hrange₂, heq⟩ := reach_linComb_eq sys₁ sys₂ hM
  have hker : LinearMap.ker L₁ = LinearMap.ker L₂ := by
    ext c
    simp only [LinearMap.mem_ker]
    constructor
    · intro hc
      have hmem : L₂ c ∈ sys₂.unobsSubmodule := by
        rw [AffineLPV.mem_unobsSubmodule_iff]
        intro w i
        rw [← heq c w i, hc, Matrix.mulVec_zero]
      rw [AffineLPV.isObservable_iff] at ho₂
      rw [ho₂] at hmem
      exact hmem
    · intro hc
      have hmem : L₁ c ∈ sys₁.unobsSubmodule := by
        rw [AffineLPV.mem_unobsSubmodule_iff]
        intro w i
        rw [heq c w i, hc, Matrix.mulVec_zero]
      rw [AffineLPV.isObservable_iff] at ho₁
      rw [ho₁] at hmem
      exact hmem
  have htop₁ : LinearMap.range L₁ = ⊤ :=
    hrange₁.trans ((AffineLPV.isReachable_iff sys₁).mp hr₁)
  have htop₂ : LinearMap.range L₂ = ⊤ :=
    hrange₂.trans ((AffineLPV.isReachable_iff sys₂).mp hr₂)
  let e₁ : ((List (Option ι) × Option ι × U →₀ K) ⧸ LinearMap.ker L₁) ≃ₗ[K] (X₁ → K) :=
    (LinearMap.quotKerEquivRange L₁).trans (LinearEquiv.ofTop _ htop₁)
  let e₂ : ((List (Option ι) × Option ι × U →₀ K) ⧸ LinearMap.ker L₂) ≃ₗ[K] (X₂ → K) :=
    (LinearMap.quotKerEquivRange L₂).trans (LinearEquiv.ofTop _ htop₂)
  let E : (X₁ → K) ≃ₗ[K] (X₂ → K) := e₁.symm.trans ((Submodule.quotEquivOfEq _ _ hker).trans e₂)
  have hEL : ∀ c, E (L₁ c) = L₂ c := by
    intro c
    have hq2 : e₂ (Submodule.Quotient.mk c) = L₂ c := rfl
    calc E (L₁ c)
        = e₂ (Submodule.quotEquivOfEq _ _ hker (e₁.symm (e₁ (Submodule.Quotient.mk c)))) := rfl
      _ = e₂ (Submodule.Quotient.mk c) := by simp
      _ = L₂ c := hq2
  have hgen : ∀ v j u, E (reachGen sys₁ (v, j, u)) = reachGen sys₂ (v, j, u) := fun v j u ↦ by
    simpa [L₁, L₂, reachLinComb] using hEL (Finsupp.single (v, j, u) 1)
  let T : Matrix X₂ X₁ K := LinearMap.toMatrix' E.toLinearMap
  let S : Matrix X₁ X₂ K := LinearMap.toMatrix' E.symm.toLinearMap
  refine ⟨hbasis, T, S, ?_, ?_, fun i ↦ ?_, fun j ↦ ?_, fun i ↦ ?_, fun i ↦ (hD i).symm⟩
  · rw [← LinearMap.toMatrix'_comp]; simp
  · rw [← LinearMap.toMatrix'_comp]; simp
  · apply Matrix.toLin'.injective
    rw [Matrix.toLin'_apply', Matrix.toLin'_apply', Matrix.mulVecLin_mul, Matrix.mulVecLin_mul]
    apply LinearMap.ext
    intro x
    have hx : x ∈ LinearMap.range L₁ := by rw [htop₁]; trivial
    obtain ⟨c, rfl⟩ := hx
    simp only [LinearMap.comp_apply, Matrix.mulVecLin_apply, T, LinearMap.toMatrix'_mulVec,
      LinearEquiv.coe_toLinearMap]
    induction c using Finsupp.induction with
    | zero => simp
    | single_add p a c _ _ ih =>
      rcases p with ⟨v, j, u⟩
      simp only [L₁, reachLinComb, map_add, Finsupp.linearCombination_single, Matrix.mulVec_add,
        Matrix.mulVec_smul] at ih ⊢
      rw [ih]
      congr 2
      rw [map_smul, map_smul, Matrix.mulVec_smul, mulVec_A_reachGen sys₁,
        hgen (v ++ [i]) j u, hgen v j u, mulVec_A_reachGen sys₂]
  · apply Matrix.toLin'.injective
    rw [Matrix.toLin'_apply', Matrix.toLin'_apply', Matrix.mulVecLin_mul]
    apply LinearMap.ext
    intro uVec
    have hu_eq : uVec = ∑ u : U, uVec u • Pi.single u 1 := by
      ext u; simp [Finset.sum_apply, Pi.single_apply]
    have hcol : ∀ u : U, T *ᵥ (sys₁.B j *ᵥ Pi.single u 1) = sys₂.B j *ᵥ Pi.single u 1 :=
      fun u ↦ by
      simp only [T, LinearMap.toMatrix'_mulVec, LinearEquiv.coe_toLinearMap]
      have h1 : (sys₁.B j *ᵥ Pi.single u (1 : K)) = reachGen sys₁ ([], j, u) := by
        simpa [wordMat_nil, Matrix.one_mul] using (reachGen_col sys₁ [] j u).symm
      have h2 : (sys₂.B j *ᵥ Pi.single u (1 : K)) = reachGen sys₂ ([], j, u) := by
        simpa [wordMat_nil, Matrix.one_mul] using (reachGen_col sys₂ [] j u).symm
      rw [h1, h2, hgen [] j u]
    simp only [LinearMap.comp_apply, Matrix.mulVecLin_apply]
    conv_lhs => rw [hu_eq]
    conv_rhs => rw [hu_eq]
    simp only [Matrix.mulVec_sum, Matrix.mulVec_smul]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    congr 1
    exact hcol u
  · apply Matrix.toLin'.injective
    rw [Matrix.toLin'_apply', Matrix.toLin'_apply', Matrix.mulVecLin_mul]
    apply LinearMap.ext
    intro x
    have hx : x ∈ LinearMap.range L₁ := by rw [htop₁]; trivial
    obtain ⟨c, rfl⟩ := hx
    simp only [LinearMap.comp_apply, Matrix.mulVecLin_apply, T, LinearMap.toMatrix'_mulVec,
      LinearEquiv.coe_toLinearMap, hEL]
    simpa using (heq c [] i).symm

/-- **Petreczky–Tóth–Mercère characterization of minimality**: under linear independence of
`sys.augBasis`, an AF-LPV realization over a field `K` is minimal if and only if it is both
reachable and observable. -/
theorem AffineLPV.isMinimal_iff_isReachable_and_isObservable [Fintype ι]
    {X : Type*} [Fintype X] [DecidableEq X] (sys : AffineLPV P ι X U Y K)
    (hli : LinearIndependent K sys.augBasis) :
    sys.IsMinimal ↔ sys.IsReachable ∧ sys.IsObservable := by
  constructor
  · intro hmin
    have hr := reachRestriction_markovParam_and_reach sys
    have hioR : (reachRestriction sys).IsIOEquivalent sys :=
      isIOEquivalent_of_markovParam_eq hr.1 hr.2.1 hr.2.2.1
    have hleR := hmin _ (reachRestriction sys) hr.1 hioR
    have hr_top : sys.reachSubmodule = ⊤ := by
      refine Submodule.eq_top_iff_finrank_eq.mpr (le_antisymm (Submodule.finrank_le _) ?_)
      simpa [AffineLPV.dim_def, Module.finrank_fintype_fun_eq_card K] using hleR
    have hq := obsQuotient_markovParam_and_obs sys
    have hioQ : (obsQuotient sys).IsIOEquivalent sys :=
      isIOEquivalent_of_markovParam_eq hq.1 hq.2.1 hq.2.2.1
    have hleQ := hmin _ (obsQuotient sys) hq.1 hioQ
    have hsum := sys.unobsSubmodule.finrank_quotient_add_finrank
    have hq_bot : sys.unobsSubmodule = ⊥ := by
      rw [← Submodule.finrank_eq_zero]
      have hdim_q : sys.dim ≤ Module.finrank K ((X → K) ⧸ sys.unobsSubmodule) := by
        simpa [AffineLPV.dim_def] using hleQ
      rw [Module.finrank_fintype_fun_eq_card K, ← sys.dim_def] at hsum
      omega
    exact ⟨(AffineLPV.isReachable_iff sys).mpr hr_top,
      (AffineLPV.isObservable_iff sys).mpr hq_bot⟩
  · rintro ⟨hr, ho⟩ m sys' hbasis hio
    have hM := (sys'.isIOEquivalent_iff_markov sys hbasis (by
      have haug : sys'.augBasis = sys.augBasis := by
        funext i p; cases i <;> simp [augBasis_none, augBasis_some, hbasis]
      rwa [haug])).mp hio
    exact dim_le_of_reach_obs_markov sys sys' hr ho (fun v i j ↦ (hM.2 v i j).symm)

/-- **Uniqueness of minimal realizations up to isomorphism**: under linear independence of
`sys₁.augBasis`, any two minimal I/O-equivalent AF-LPV realizations with `sys₁.basis = sys₂.basis`
are isomorphic. -/
theorem AffineLPV.isIso_of_isMinimal_of_isIOEquivalent [Fintype ι]
    {X₁ X₂ : Type*} [Fintype X₁] [DecidableEq X₁] [Fintype X₂] [DecidableEq X₂]
    (sys₁ : AffineLPV P ι X₁ U Y K) (sys₂ : AffineLPV P ι X₂ U Y K)
    (hbasis : sys₁.basis = sys₂.basis) (hli : LinearIndependent K sys₁.augBasis)
    (hmin₁ : sys₁.IsMinimal) (hmin₂ : sys₂.IsMinimal) (hio : sys₁.IsIOEquivalent sys₂) :
    sys₁.IsIso sys₂ := by
  have hli₂ : LinearIndependent K sys₂.augBasis := by
    have haug : sys₂.augBasis = sys₁.augBasis := by
      funext i p; cases i <;> simp [augBasis_none, augBasis_some, hbasis]
    rwa [haug]
  obtain ⟨hr₁, ho₁⟩ := (sys₁.isMinimal_iff_isReachable_and_isObservable hli).mp hmin₁
  obtain ⟨hr₂, ho₂⟩ := (sys₂.isMinimal_iff_isReachable_and_isObservable hli₂).mp hmin₂
  obtain ⟨hD, hM⟩ := (sys₁.isIOEquivalent_iff_markov sys₂ hbasis hli).mp hio
  exact isIso_of_reach_obs_markov sys₁ sys₂ hbasis hr₁ ho₁ hr₂ ho₂ hD hM

/-- **Existence of minimal realizations (Kalman reduction)**: under linear independence of
`sys.augBasis`, every AF-LPV realization over a field `K` admits an I/O-equivalent minimal
realization on `Fin n` with `n ≤ sys.dim`. -/
theorem AffineLPV.exists_minimal_isIOEquivalent [Fintype ι]
    {X : Type*} [Fintype X] (sys : AffineLPV P ι X U Y K)
    (hli : LinearIndependent K sys.augBasis) :
    ∃ (n : ℕ) (sys' : AffineLPV P ι (Fin n) U Y K),
      sys'.basis = sys.basis ∧ sys'.IsIOEquivalent sys ∧
      sys'.IsMinimal ∧ sys'.IsReachable ∧ sys'.IsObservable ∧ sys'.dim ≤ sys.dim := by
  classical
  let sysR := reachRestriction sys
  have hr := reachRestriction_markovParam_and_reach sys
  let sysQ := obsQuotient sysR
  have hq := obsQuotient_markovParam_and_obs sysR
  have hbasis : sysQ.basis = sys.basis := hq.1.trans hr.1
  have hliQ : LinearIndependent K sysQ.augBasis := by
    have haug : sysQ.augBasis = sys.augBasis := by
      funext i p; cases i <;> simp [augBasis_none, augBasis_some, hbasis]
    rwa [haug]
  have hrQ : sysQ.IsReachable := hq.2.2.2.1 hr.2.2.2
  have hoQ : sysQ.IsObservable := hq.2.2.2.2
  have hioQ : sysQ.IsIOEquivalent sys :=
    (isIOEquivalent_of_markovParam_eq hq.1 hq.2.1 hq.2.2.1).trans
      (isIOEquivalent_of_markovParam_eq hr.1 hr.2.1 hr.2.2.1)
  have hminQ : sysQ.IsMinimal :=
    (sysQ.isMinimal_iff_isReachable_and_isObservable hliQ).mpr ⟨hrQ, hoQ⟩
  have hdimQ : sysQ.dim ≤ sys.dim := by
    have h1 : sysQ.dim ≤ sysR.dim := by
      simpa [AffineLPV.dim_def, Module.finrank_fintype_fun_eq_card K] using
        Submodule.finrank_quotient_le sysR.unobsSubmodule
    have h2 : sysR.dim ≤ sys.dim := by
      simpa [AffineLPV.dim_def, Module.finrank_fintype_fun_eq_card K] using
        Submodule.finrank_le sys.reachSubmodule
    exact h1.trans h2
  exact ⟨_, sysQ, hbasis, hioQ, hminQ, hrQ, hoQ, hdimQ⟩

end FieldKalman

end FieldRealization

end RealizationTheory

/-! ### 6. Nontriviality and sharpness witnesses over `ℚ` -/

section Witnesses

/-- Nontrivial 2-dimensional minimal AF-LPV realization over `ℚ` with nontrivial scheduling
dependence, full extended reachability rank `2`, and full extended observability rank `2`. -/
theorem AffineLPV.exists_minimal_fin_two_rat_witness :
    ∃ sys : AffineLPV ℚ (Fin 1) (Fin 2) (Fin 1) (Fin 1) ℚ,
      sys.dim = 2 ∧
      sys.A (some 0) ≠ 0 ∧
      LinearIndependent ℚ sys.augBasis ∧
      sys.IsReachable ∧
      sys.IsObservable ∧
      sys.IsMinimal ∧
      sys.extendedReachRank = 2 ∧
      sys.extendedObsRank = 2 := by
  let sys : AffineLPV ℚ (Fin 1) (Fin 2) (Fin 1) (Fin 1) ℚ :=
    { basis := fun _ p ↦ p
      A := fun i ↦ match i with
        | none => Matrix.of fun r c ↦ if r = 0 ∧ c = 1 then 1 else 0
        | some _ => Matrix.of fun r c ↦ if r = 0 ∧ c = 0 then 1 else if r = 1 ∧ c = 1 then 2 else 0
      B := fun j ↦ match j with
        | none => Matrix.of fun r _ ↦ if r = 1 then 1 else 0
        | some _ => 0
      C := fun i ↦ match i with
        | none => Matrix.of fun _ c ↦ if c = 0 then 1 else 0
        | some _ => 0
      D := fun _ ↦ 0 }
  have hA_ne : sys.A (some 0) ≠ 0 := by
    intro h
    have h00 := congrFun (congrFun h 0) 0
    simp [sys] at h00
  have hli : LinearIndependent ℚ sys.augBasis := by
    rw [Fintype.linearIndependent_iff]
    intro a ha
    have h0 := congrFun ha 0
    have h1 := congrFun ha 1
    simp only [Finset.sum_apply, Fintype.sum_option, Fintype.sum_unique, Fin.default_eq_zero,
      Pi.smul_apply, Pi.zero_apply] at h0 h1
    simp only [AffineLPV.augBasis_none, AffineLPV.augBasis_some, smul_eq_mul, mul_one,
      sys, mul_zero, add_zero] at h0 h1
    intro i
    cases i with
    | none => exact h0
    | some k =>
      have hk : k = 0 := Subsingleton.elim k 0
      subst hk
      linarith
  have hreach : sys.IsReachable := by
    rw [AffineLPV.isReachable_iff, AffineLPV.reachSubmodule_def, Submodule.eq_top_iff']
    intro x
    have hx : x = x 0 • ((wordMat sys.A [none] * sys.B none) *ᵥ (fun _ ↦ (1 : ℚ))) +
        x 1 • ((wordMat sys.A [] * sys.B none) *ᵥ (fun _ ↦ (1 : ℚ))) := by
      ext i
      fin_cases i <;> simp [sys, Matrix.mulVec, dotProduct, Matrix.mul_apply]
    rw [hx]
    refine Submodule.add_mem _ (Submodule.smul_mem _ _ ?_) (Submodule.smul_mem _ _ ?_)
    · exact Submodule.mem_iSup_of_mem [none] <| Submodule.mem_iSup_of_mem none ⟨fun _ ↦ 1, rfl⟩
    · exact Submodule.mem_iSup_of_mem [] <| Submodule.mem_iSup_of_mem none ⟨fun _ ↦ 1, rfl⟩
  have hobs : sys.IsObservable := by
    rw [AffineLPV.isObservable_iff, Submodule.eq_bot_iff]
    intro x hx
    rw [AffineLPV.mem_unobsSubmodule_iff] at hx
    have h0 := congrFun (hx [] none) 0
    have h1 := congrFun (hx [none] none) 0
    simp [sys, Matrix.mulVec, dotProduct, Matrix.mul_apply] at h0 h1
    ext i
    fin_cases i <;> assumption
  have hmin : sys.IsMinimal :=
    (sys.isMinimal_iff_isReachable_and_isObservable hli).mpr ⟨hreach, hobs⟩
  refine ⟨sys, by simp [AffineLPV.dim_def], hA_ne, hli, hreach, hobs, hmin, ?_, ?_⟩
  · simpa [AffineLPV.dim_def] using (sys.isReachable_iff_extendedReachRank).mp hreach
  · simpa [AffineLPV.dim_def] using (sys.isObservable_iff_extendedObsRank).mp hobs

/-- Non-minimal reducible 2D AF-LPV witness over `ℚ` admitting a strictly smaller 1D minimal
I/O-equivalent realization. -/
theorem AffineLPV.exists_nonminimal_reducible_rat_witness :
    ∃ (sys : AffineLPV ℚ (Fin 1) (Fin 2) (Fin 1) (Fin 1) ℚ)
      (sys' : AffineLPV ℚ (Fin 1) (Fin 1) (Fin 1) (Fin 1) ℚ),
      sys.dim = 2 ∧
      sys'.dim = 1 ∧
      sys'.basis = sys.basis ∧
      ¬ sys.IsReachable ∧
      ¬ sys.IsObservable ∧
      ¬ sys.IsMinimal ∧
      sys'.IsMinimal ∧
      sys'.IsIOEquivalent sys := by
  let sys : AffineLPV ℚ (Fin 1) (Fin 2) (Fin 1) (Fin 1) ℚ :=
    { basis := fun _ p ↦ p
      A := fun i ↦ match i with
        | none => Matrix.of fun r c ↦ if r = 0 ∧ c = 0 then 1 else if r = 1 ∧ c = 1 then 2 else 0
        | some _ => Matrix.of fun r c ↦ if r = 0 ∧ c = 0 then 1 else 0
      B := fun j ↦ match j with
        | none => Matrix.of fun r _ ↦ if r = 0 then 1 else 0
        | some _ => 0
      C := fun i ↦ match i with
        | none => Matrix.of fun _ c ↦ if c = 0 then 1 else 0
        | some _ => 0
      D := fun _ ↦ 0 }
  let sys' : AffineLPV ℚ (Fin 1) (Fin 1) (Fin 1) (Fin 1) ℚ :=
    { basis := fun _ p ↦ p
      A := fun _ ↦ 1
      B := fun j ↦ match j with | none => 1 | some _ => 0
      C := fun i ↦ match i with | none => 1 | some _ => 0
      D := fun _ ↦ 0 }
  have hli' : LinearIndependent ℚ sys'.augBasis := by
    rw [Fintype.linearIndependent_iff]
    intro a ha
    have h0 := congrFun ha 0
    have h1 := congrFun ha 1
    simp only [Finset.sum_apply, Fintype.sum_option, Fintype.sum_unique, Fin.default_eq_zero,
      Pi.smul_apply, Pi.zero_apply] at h0 h1
    simp only [AffineLPV.augBasis_none, AffineLPV.augBasis_some, smul_eq_mul, mul_one,
      sys', mul_zero, add_zero] at h0 h1
    intro i
    cases i with
    | none => exact h0
    | some k =>
      have hk : k = 0 := Subsingleton.elim k 0
      subst hk
      linarith
  have hreach' : sys'.IsReachable := by
    rw [AffineLPV.isReachable_iff, AffineLPV.reachSubmodule_def, Submodule.eq_top_iff']
    intro x
    have hx : x = x 0 • ((wordMat sys'.A [] * sys'.B none) *ᵥ (fun _ ↦ (1 : ℚ))) := by
      ext i; fin_cases i; simp [sys']
    rw [hx]
    exact Submodule.smul_mem _ _ <|
      Submodule.mem_iSup_of_mem [] <| Submodule.mem_iSup_of_mem none ⟨fun _ ↦ 1, rfl⟩
  have hobs' : sys'.IsObservable := by
    rw [AffineLPV.isObservable_iff, Submodule.eq_bot_iff]
    intro x hx
    have h0 : x 0 = 0 := by
      simpa [sys', Matrix.mulVec, dotProduct] using
        congrFun ((AffineLPV.mem_unobsSubmodule_iff _ _).mp hx [] none) 0
    ext i; fin_cases i; exact h0
  have hmin' : sys'.IsMinimal :=
    (sys'.isMinimal_iff_isReachable_and_isObservable hli').mpr ⟨hreach', hobs'⟩
  have hio : sys'.IsIOEquivalent sys := by
    refine AffineLPV.isIOEquivalent_of_markovParam_eq rfl (fun _ ↦ rfl) (fun v i j ↦ ?_)
    have hAnone : ∀ r c, sys.A none r c =
        if r = 0 ∧ c = 0 then 1 else if r = 1 ∧ c = 1 then 2 else 0 := fun _ _ ↦ rfl
    have hAsome : ∀ r c, sys.A (some 0) r c = if r = 0 ∧ c = 0 then 1 else 0 := fun _ _ ↦ rfl
    have hW : ∀ w : List (Option (Fin 1)),
        wordMat sys.A w 0 0 = 1 ∧ wordMat sys.A w 0 1 = 0 ∧ wordMat sys.A w 1 0 = 0 := by
      intro w
      induction w with
      | nil => simp
      | cons a w ih =>
        rcases ih with ⟨h00, h01, h10⟩
        cases a with
        | none =>
          simp only [wordMat_cons, Matrix.mul_apply, Fin.sum_univ_two, h00, h01, h10, hAnone]
          norm_num
        | some k =>
          have hk : k = 0 := Subsingleton.elim k 0
          subst hk
          simp only [wordMat_cons, Matrix.mul_apply, Fin.sum_univ_two, h00, h01, h10, hAsome]
          norm_num
    have hW' : ∀ w : List (Option (Fin 1)), wordMat sys'.A w = 1 := by
      intro w
      induction w with
      | nil => simp [wordMat_nil]
      | cons a w ih => simp [wordMat_cons, ih, sys']
    ext y u₀
    fin_cases y; fin_cases u₀
    cases i with
    | some ki => simp [AffineLPV.markovParam_def, sys, sys']
    | none =>
      cases j with
      | some kj => simp [AffineLPV.markovParam_def, sys, sys']
      | none =>
        rcases hW v with ⟨h00, h01, h10⟩
        simp [AffineLPV.markovParam_def, hW' v, sys, sys', Matrix.mul_apply, h00]
  have hnot_reach : ¬ sys.IsReachable := by
    intro hr
    have hmem : (Pi.single 1 (1 : ℚ) : Fin 2 → ℚ) ∈ sys.reachSubmodule := by
      rw [AffineLPV.isReachable_iff] at hr
      rw [hr]
      trivial
    have hle : sys.reachSubmodule ≤ Submodule.span ℚ {Pi.single 0 (1 : ℚ)} := by
      rw [AffineLPV.reachSubmodule_def]
      refine iSup₂_le fun v j ↦ ?_
      rintro y ⟨uVec, rfl⟩
      have hy1 : ((wordMat sys.A v * sys.B j) *ᵥ uVec) 1 = 0 := by
        cases j with
        | some k => simp [sys]
        | none =>
          have h10 : (wordMat sys.A v * sys.B none) 1 0 = 0 := by
            have : ∀ w : List (Option (Fin 1)), wordMat sys.A w 1 0 = 0 := by
              intro w
              induction w with
              | nil => simp
              | cons a w ih =>
                cases a <;> simp [wordMat_cons, Matrix.mul_apply, sys, ih]
            simp [Matrix.mul_apply, sys, this v]
          simp [Matrix.mulVec, dotProduct, h10]
      have hy_eq : (wordMat sys.A v * sys.B j) *ᵥ uVec =
          ((wordMat sys.A v * sys.B j) *ᵥ uVec) 0 • Pi.single 0 (1 : ℚ) := by
        ext r; fin_cases r; · simp
        · simpa using hy1
      rw [Matrix.mulVecLin_apply, hy_eq]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
    have hsp := hle hmem
    rw [Submodule.mem_span_singleton] at hsp
    obtain ⟨c, hc⟩ := hsp
    have h1 := congrFun hc 1
    simp at h1
  have hnot_obs : ¬ sys.IsObservable := by
    intro ho
    have hmem : (Pi.single 1 (1 : ℚ) : Fin 2 → ℚ) ∈ sys.unobsSubmodule := by
      rw [AffineLPV.mem_unobsSubmodule_iff]
      intro v i
      cases i with
      | some _ => ext y; simp [sys]
      | none =>
        have : ∀ w : List (Option (Fin 1)), wordMat sys.A w 0 1 = 0 := by
          intro w
          induction w with
          | nil => simp
          | cons a w ih =>
            cases a with
            | none =>
              have h01 : wordMat sys.A w 0 1 = 0 := ih
              simp [wordMat_cons, Matrix.mul_apply, sys, h01]
            | some k =>
              fin_cases k
              simp [wordMat_cons, Matrix.mul_apply, sys]
        ext y
        simp [Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two, sys, this v]
    rw [AffineLPV.isObservable_iff] at ho
    rw [ho] at hmem
    have h1 := congrFun hmem 1
    simp at h1
  have hnot_min : ¬ sys.IsMinimal := fun hmin ↦ by
    have hle := hmin 1 sys' rfl hio
    simp [AffineLPV.dim_def] at hle
  exact ⟨sys, sys', by simp [AffineLPV.dim_def], by simp [AffineLPV.dim_def],
    rfl, hnot_reach, hnot_obs, hnot_min, hmin', hio⟩

/-- Sharpness witness: when `LinearIndependent ℚ sys₁.augBasis` fails, two minimal 1D AF-LPV
realizations over `ℚ` with identical `basis` can be input-output equivalent while having distinct
Markov parameters and failing to be isomorphic. -/
theorem AffineLPV.exists_sharpness_non_linearIndependent_witness :
    ∃ (sys₁ sys₂ : AffineLPV ℚ (Fin 1) (Fin 1) (Fin 1) (Fin 1) ℚ),
      sys₁.basis = sys₂.basis ∧
      ¬ LinearIndependent ℚ sys₁.augBasis ∧
      sys₁.IsMinimal ∧
      sys₂.IsMinimal ∧
      sys₁.IsIOEquivalent sys₂ ∧
      sys₁.markovParam [] none none ≠ sys₂.markovParam [] none none ∧
      ¬ sys₁.IsIso sys₂ := by
  let sys₁ : AffineLPV ℚ (Fin 1) (Fin 1) (Fin 1) (Fin 1) ℚ :=
    { basis := fun _ _ ↦ 2
      A := fun _ ↦ 0
      B := fun j ↦ match j with | none => 2 | some _ => 0
      C := fun i ↦ match i with | none => 1 | some _ => 0
      D := fun _ ↦ 0 }
  let sys₂ : AffineLPV ℚ (Fin 1) (Fin 1) (Fin 1) (Fin 1) ℚ :=
    { basis := fun _ _ ↦ 2
      A := fun _ ↦ 0
      B := fun j ↦ match j with | none => 0 | some _ => 1
      C := fun i ↦ match i with | none => 1 | some _ => 0
      D := fun _ ↦ 0 }
  have hdep : ¬ LinearIndependent ℚ sys₁.augBasis := by
    intro hli
    let a : Option (Fin 1) → ℚ := fun j ↦ match j with | none => -2 | some _ => 1
    have ha : ∑ j : Option (Fin 1), a j • sys₁.augBasis j = 0 := by
      ext p
      simp [Fintype.sum_option, a, sys₁]
    have h0 := Fintype.linearIndependent_iff.mp hli a ha none
    simp [a] at h0
  have hio12 : sys₁.IsIOEquivalent sys₂ := by
    rw [AffineLPV.isIOEquivalent_iff_forall]
    intro u p t
    have hst : ∀ m, sys₁.stateTraj 0 u p m = sys₂.stateTraj 0 u p m := by
      intro m
      cases m with
      | zero => simp [AffineLPV.stateTraj_zero]
      | succ m =>
        have hmB : sys₁.matB (p m) = sys₂.matB (p m) := by
          ext r c
          fin_cases r; fin_cases c
          simp [AffineLPV.matB_def, sys₁, sys₂, Matrix.ofNat_apply]
        have hmA₁ : sys₁.matA (p m) = 0 := by ext r c; simp [AffineLPV.matA_def, sys₁]
        have hmA₂ : sys₂.matA (p m) = 0 := by ext r c; simp [AffineLPV.matA_def, sys₂]
        simp [hmA₁, hmA₂, hmB]
    have hmC : sys₁.matC (p t) = sys₂.matC (p t) := by
      ext r c; simp [AffineLPV.matC_def, sys₁, sys₂]
    have hmD : sys₁.matD (p t) = sys₂.matD (p t) := by
      ext r c; simp [AffineLPV.matD_def, sys₁, sys₂]
    simp [hmC, hmD, hst t]
  have hmin1 : sys₁.IsMinimal := by
    intro m sys' hbasis' hio'
    by_contra hm
    have hm0 : m = 0 := by
      simp only [AffineLPV.dim_def, Fintype.card_fin] at hm
      omega
    subst hm0
    have hio'_fn := (AffineLPV.isIOEquivalent_iff _ _).mp hio'
    have h0 := congrFun (congrFun (congrFun (congrFun hio'_fn (fun _ _ ↦ 1)) (fun _ ↦ 0)) 0) 0
    have h1 := congrFun (congrFun (congrFun (congrFun hio'_fn (fun _ _ ↦ 1)) (fun _ ↦ 0)) 1) 0
    have hD0 : sys'.matD 0 *ᵥ (fun _ ↦ (1 : ℚ)) = 0 := by
      ext y
      fin_cases y
      simpa [AffineLPV.ioMap_apply, AffineLPV.outputTraj_apply, AffineLPV.matC_def,
        AffineLPV.matD_def, sys₁, Matrix.mulVec, dotProduct] using h0
    have hC0 : sys'.matC 0 *ᵥ sys'.stateTraj 0 (fun _ _ ↦ 1) (fun _ ↦ 0) 1 = 0 := by
      ext y; simp [Matrix.mulVec, dotProduct]
    have hLHS : sys'.ioMap (fun _ _ ↦ 1) (fun _ ↦ 0) 1 0 = 0 := by
      rw [AffineLPV.ioMap_apply, AffineLPV.outputTraj_apply, Pi.add_apply, hC0, hD0]
      simp
    have hRHS : sys₁.ioMap (fun _ _ ↦ 1) (fun _ ↦ 0) 1 0 = 2 := by
      simp [AffineLPV.ioMap_apply, AffineLPV.outputTraj_apply, AffineLPV.matA_def,
        AffineLPV.matB_def, AffineLPV.matC_def, AffineLPV.matD_def, sys₁]
    rw [hLHS, hRHS] at h1
    norm_num at h1
  have hmin2 : sys₂.IsMinimal := fun m sys' hbasis' hio' ↦ by
    have hle := hmin1 m sys' hbasis' (hio'.trans hio12.symm)
    simpa [AffineLPV.dim_def] using hle
  have hM_ne : sys₁.markovParam [] none none ≠ sys₂.markovParam [] none none := by
    intro heq
    have h00 := congrFun (congrFun heq 0) 0
    simp [AffineLPV.markovParam_def, sys₁, sys₂, Matrix.mul_apply, Matrix.ofNat_apply] at h00
  have hnot_iso : ¬ sys₁.IsIso sys₂ := by
    rintro ⟨_, T, S, hTS, _, _, hB, _, _⟩
    have hB0 := congrFun (congrFun (hB none) 0) 0
    simp [sys₁, sys₂, Matrix.mul_apply, Matrix.ofNat_apply] at hB0
    have hTS0 := congrFun (congrFun hTS 0) 0
    simp [Matrix.mul_apply, hB0] at hTS0
  exact ⟨sys₁, sys₂, rfl, hdep, hmin1, hmin2, hio12, hM_ne, hnot_iso⟩

end Witnesses

end Dynamics
