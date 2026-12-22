module

public import PaperLib.Algebra.NonAssociative.FourAlgebra.Basic
public import PaperLib.Algebra.NonAssociative.FourAlgebra.IdealQuotient
public import PaperLib.Algebra.TwoDimAlgebra.CanonicalForms
public import Mathlib.Data.ZMod.Basic

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Low-Dimensional $4$-Algebras, Characteristic-$2$ Counterexamples, and Heisenberg Algebras

Classification of $1$-dimensional $4$-algebras in arbitrary characteristic, canonical forms and
classification of $2$-dimensional $4$-algebras whenever $2$ is invertible (including
characteristic $3$), characteristic-$2$ sharpness counterexamples (`twoDimChar2PerfectStructMatrix`
and `twoDimChar2NonNilpStructMatrix`), and the $(2n + 1)$-dimensional commutative Heisenberg
$4$-algebras `heisenbergAlg R n`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- **Nilpotency index `≤ 3` and $1$-dimensional $4$-algebras**: `FourAlgebra.IsNilpThree`,
  `FourAlgebra.isNilpThree_def`, `FourAlgebra.isNilpThree_iff`,
  `FourAlgebra.IsNilpThree.isMetabelianAlg`, `FourAlgebra.isNilpThree_abelianAlg`,
  `FourAlgebra.isNilpThree_congr`, `FourAlgebra.eq_zero_of_finrank_eq_one`,
  `FourAlgebra.nonempty_algEquiv_abelianAlg_of_finrank_eq_one`.
- **Two-dimensional $4$-algebras (`Invertible (2 : k)`)**: `FourAlgebra.twoDimA1StructMatrix`,
  `FourAlgebra.twoDimA2StructMatrix`, `FourAlgebra.isFourAlgebra_twoDimA1`,
  `FourAlgebra.isFourAlgebra_twoDimA2`, `FourAlgebra.isNilpThree_twoDimA1`,
  `FourAlgebra.isMetabelianAlg_twoDimA1`, `FourAlgebra.isMetabelianAlg_twoDimA2`,
  `FourAlgebra.not_isNilpThree_twoDimA2`, `FourAlgebra.pairwise_not_algEquiv_twoDim`,
  `FourAlgebra.nonempty_algEquiv_twoDim_classification`.
- **Characteristic-$2$ sharpness counterexamples**:
  `FourAlgebra.twoDimChar2PerfectStructMatrix`, `FourAlgebra.isFourAlgebra_twoDimChar2Perfect`,
  `FourAlgebra.isPerfect_twoDimChar2Perfect`, `FourAlgebra.not_isMetabelianAlg_twoDimChar2Perfect`,
  `FourAlgebra.not_isNilpThree_twoDimChar2Perfect`,
  `FourAlgebra.not_algEquiv_twoDim_twoDimChar2Perfect`,
  `FourAlgebra.twoDimChar2NonNilpStructMatrix`, `FourAlgebra.isFourAlgebra_twoDimChar2NonNilp`,
  `FourAlgebra.isMetabelianAlg_twoDimChar2NonNilp`,
  `FourAlgebra.exists_mul_self_ne_zero_twoDimChar2NonNilp`,
  `FourAlgebra.not_isNilpThree_twoDimChar2NonNilp`,
  `FourAlgebra.not_algEquiv_twoDim_twoDimChar2NonNilp`.
- **Commutative Heisenberg $4$-algebras**: `FourAlgebra.heisenbergMul`,
  `FourAlgebra.heisenbergMul_apply`, `FourAlgebra.heisenbergAlg`, `FourAlgebra.heisenbergBasisE`,
  `FourAlgebra.heisenbergBasisF`, `FourAlgebra.heisenbergBasisZ`, `FourAlgebra.heisenbergBasis_mul`,
  `FourAlgebra.isNilpThree_heisenbergAlg`, `FourAlgebra.isMetabelianAlg_heisenbergAlg`,
  `FourAlgebra.isFourAlgebra_heisenbergAlg`, `FourAlgebra.finrank_heisenbergAlg`,
  `FourAlgebra.exists_mul_ne_zero_heisenbergAlg_rat`.

## References

* G. Militaru, *Crossed products of 4-algebras. Applications*, arXiv:2204.09474 (2023) (source
  licensed under CC BY 4.0).
-/

public section

open scoped NonUnitalAlgEquiv

namespace FourAlgebra

open NonAssocAlg (IsMetabelianAlg isMetabelianAlg_iff)

/-! ### 1. Nilpotency of index at most 3 and one-dimensional `4`-algebras -/

section NilpThreeAndOneDim

/-- A multiplicative magma with zero satisfies `IsNilpThree A` if every triple product
`(x * y) * z` vanishes. -/
def IsNilpThree (A : Type*) [Mul A] [Zero A] : Prop :=
  ∀ x y z : A, (x * y) * z = 0

/-- Definitional unfolding of `IsNilpThree`. -/
theorem isNilpThree_def (A : Type*) [Mul A] [Zero A] :
    IsNilpThree A = ∀ x y z : A, (x * y) * z = 0 := by rfl

@[simp, grind =] theorem isNilpThree_iff (A : Type*) [Mul A] [Zero A] :
    IsNilpThree A ↔ ∀ x y z : A, (x * y) * z = 0 := Iff.rfl

/-- Every algebra satisfying `IsNilpThree A` is metabelian. -/
theorem IsNilpThree.isMetabelianAlg {A : Type*} [Mul A] [Zero A] (h : IsNilpThree A) :
    IsMetabelianAlg A := by
  rw [isMetabelianAlg_iff]
  exact fun a b c d ↦ h a b (c * d)

/-- Every abelian algebra `AbelianAlg V` satisfies `IsNilpThree`. -/
theorem isNilpThree_abelianAlg (V : Type*) [AddCommMonoid V] : IsNilpThree (AbelianAlg V) :=
  fun _ _ _ ↦ rfl

/-- `IsNilpThree` is invariant under non-unital algebra equivalence. -/
theorem isNilpThree_congr {R A B : Type*} [NonUnitalNonAssocSemiring A]
    [NonUnitalNonAssocSemiring B] [SMul R A] [SMul R B] (e : A ≃ₙₐ[R] B) :
    IsNilpThree A ↔ IsNilpThree B := by
  simp only [isNilpThree_iff]
  refine ⟨fun h x y z ↦ ?_, fun h x y z ↦ e.injective ?_⟩
  · simpa [map_mul, map_zero, e.apply_symm_apply] using
      congrArg e (h (e.symm x) (e.symm y) (e.symm z))
  · simpa [map_mul, map_zero] using h (e x) (e y) (e z)

/-- Every one-dimensional `4`-algebra over a field of arbitrary characteristic has zero
multiplication. -/
theorem eq_zero_of_finrank_eq_one {k A : Type*} [Field k] [NonUnitalNonAssocRing A] [Module k A]
    [IsScalarTower k A A] [SMulCommClass k A A] [IsFourAlgebra A]
    (h1 : Module.finrank k A = 1) : ∀ x y : A, x * y = 0 := by
  obtain ⟨e, he0, hespan⟩ := finrank_eq_one_iff'.mp h1
  obtain ⟨α, hα⟩ := hespan (e * e)
  have hcube : (α * α * α) • e = 0 := by
    calc (α * α * α) • e
        = (α * α) • (α • e) := by rw [smul_smul]
      _ = (α * α) • (e * e) := by rw [hα]
      _ = (α • e) * (α • e) := by rw [smul_mul_assoc, mul_smul_comm, smul_smul]
      _ = (e * e) * (e * e) := by rw [hα]
      _ = 0 := IsFourAlgebra.sq_sq_zero e
  have hα3 : α * α * α = 0 := (smul_eq_zero.mp hcube).resolve_right he0
  have hα0 : α = 0 := by
    rcases mul_eq_zero.mp hα3 with hα2 | rfl
    · exact mul_self_eq_zero.mp hα2
    · rfl
  have hesq : e * e = 0 := by rw [← hα, hα0, zero_smul]
  intro x y
  obtain ⟨c₁, rfl⟩ := hespan x
  obtain ⟨c₂, rfl⟩ := hespan y
  rw [smul_mul_assoc, mul_smul_comm, hesq, smul_zero, smul_zero]

/-- Every one-dimensional `4`-algebra over a field of arbitrary characteristic is isomorphic to
the abelian `4`-algebra `AbelianAlg k`. -/
theorem nonempty_algEquiv_abelianAlg_of_finrank_eq_one {k A : Type*} [Field k]
    [NonUnitalNonAssocRing A] [Module k A] [IsScalarTower k A A] [SMulCommClass k A A]
    [IsFourAlgebra A] (h1 : Module.finrank k A = 1) :
    Nonempty (A ≃ₙₐ[k] AbelianAlg k) := by
  have : Module.Finite k A := Module.finite_of_finrank_pos (by omega)
  let b : Module.Basis (Fin 1) k A := Module.finBasisOfFinrankEq k A h1
  let eLin : A ≃ₗ[k] AbelianAlg k :=
    (b.equivFun.trans (LinearEquiv.funUnique (Fin 1) k k)).trans (toAbelianAlg k k)
  refine ⟨{ eLin with
    map_mul' := fun x y ↦ by
      change eLin (x * y) = eLin x * eLin y
      rw [eq_zero_of_finrank_eq_one h1 x y, map_zero, AbelianAlg.mul_eq_zero] }⟩

end NilpThreeAndOneDim

/-! ### 2. Canonical 2D `4`-algebra forms and classification when `2` is invertible -/

section TwoDimForms

/-- Canonical `2`-dimensional nilpotent `4`-algebra structure matrix `A₁` (`e₁² = e₂`, all other
basis products zero). -/
def twoDimA1StructMatrix (R : Type*) [CommRing R] : TwoDimAlgebra.StructMatrix R :=
  TwoDimAlgebra.StructMatrix.mscA12 R

/-- Definitional unfolding of `twoDimA1StructMatrix`. -/
theorem twoDimA1StructMatrix_def (R : Type*) [CommRing R] :
    twoDimA1StructMatrix R = TwoDimAlgebra.StructMatrix.mscA12 R := by rfl

/-- Canonical `2`-dimensional solvable non-nilpotent `4`-algebra structure matrix `A₂`
(`e₁ e₂ = e₂ e₁ = e₂`, all other basis products zero). -/
def twoDimA2StructMatrix (R : Type*) [CommRing R] : TwoDimAlgebra.StructMatrix R :=
  TwoDimAlgebra.StructMatrix.mscA4 0 1

/-- Definitional unfolding of `twoDimA2StructMatrix`. -/
theorem twoDimA2StructMatrix_def (R : Type*) [CommRing R] :
    twoDimA2StructMatrix R = TwoDimAlgebra.StructMatrix.mscA4 0 1 := by rfl

section TwoDimCoords
variable (R : Type*) [CommRing R]

@[simp, grind =] theorem twoDimA1StructMatrix_α₁ : (twoDimA1StructMatrix R).α₁ = 0 := by rfl

@[simp, grind =] theorem twoDimA1StructMatrix_α₂ : (twoDimA1StructMatrix R).α₂ = 0 := by rfl

@[simp, grind =] theorem twoDimA1StructMatrix_α₃ : (twoDimA1StructMatrix R).α₃ = 0 := by rfl

@[simp, grind =] theorem twoDimA1StructMatrix_α₄ : (twoDimA1StructMatrix R).α₄ = 0 := by rfl

@[simp, grind =] theorem twoDimA1StructMatrix_β₁ : (twoDimA1StructMatrix R).β₁ = 1 := by rfl

@[simp, grind =] theorem twoDimA1StructMatrix_β₂ : (twoDimA1StructMatrix R).β₂ = 0 := by rfl

@[simp, grind =] theorem twoDimA1StructMatrix_β₃ : (twoDimA1StructMatrix R).β₃ = 0 := by rfl

@[simp, grind =] theorem twoDimA1StructMatrix_β₄ : (twoDimA1StructMatrix R).β₄ = 0 := by rfl

@[simp, grind =] theorem twoDimA2StructMatrix_α₁ : (twoDimA2StructMatrix R).α₁ = 0 := by rfl

@[simp, grind =] theorem twoDimA2StructMatrix_α₂ : (twoDimA2StructMatrix R).α₂ = 0 := by rfl

@[simp, grind =] theorem twoDimA2StructMatrix_α₃ : (twoDimA2StructMatrix R).α₃ = 0 := by rfl

@[simp, grind =] theorem twoDimA2StructMatrix_α₄ : (twoDimA2StructMatrix R).α₄ = 0 := by rfl

@[simp, grind =] theorem twoDimA2StructMatrix_β₁ : (twoDimA2StructMatrix R).β₁ = 0 := by rfl

@[simp, grind =] theorem twoDimA2StructMatrix_β₂ : (twoDimA2StructMatrix R).β₂ = 1 := by rfl

@[simp, grind =] theorem twoDimA2StructMatrix_β₃ : (twoDimA2StructMatrix R).β₃ = 1 := by
  rw [twoDimA2StructMatrix_def]; simp

@[simp, grind =] theorem twoDimA2StructMatrix_β₄ : (twoDimA2StructMatrix R).β₄ = 0 := by rfl

end TwoDimCoords

/-- `(twoDimA1StructMatrix R).Alg` is a `4`-algebra over every commutative ring `R`. -/
theorem isFourAlgebra_twoDimA1 (R : Type*) [CommRing R] :
    IsFourAlgebra (twoDimA1StructMatrix R).Alg :=
  ⟨(TwoDimAlgebra.StructMatrix.isCommutative_alg_iff _).mpr (by simp), fun _ ↦ by ext <;> simp⟩

/-- `(twoDimA2StructMatrix R).Alg` is a `4`-algebra over every commutative ring `R`. -/
theorem isFourAlgebra_twoDimA2 (R : Type*) [CommRing R] :
    IsFourAlgebra (twoDimA2StructMatrix R).Alg :=
  ⟨(TwoDimAlgebra.StructMatrix.isCommutative_alg_iff _).mpr (by simp), fun _ ↦ by ext <;> simp⟩

/-- `(twoDimA1StructMatrix R).Alg` satisfies `IsNilpThree`. -/
theorem isNilpThree_twoDimA1 (R : Type*) [CommRing R] :
    IsNilpThree (twoDimA1StructMatrix R).Alg := fun _ _ _ ↦ by ext <;> simp

/-- `(twoDimA1StructMatrix R).Alg` is metabelian. -/
theorem isMetabelianAlg_twoDimA1 (R : Type*) [CommRing R] :
    IsMetabelianAlg (twoDimA1StructMatrix R).Alg :=
  (isNilpThree_twoDimA1 R).isMetabelianAlg

/-- `(twoDimA2StructMatrix R).Alg` is metabelian. -/
theorem isMetabelianAlg_twoDimA2 (R : Type*) [CommRing R] :
    IsMetabelianAlg (twoDimA2StructMatrix R).Alg := by
  rw [isMetabelianAlg_iff]
  intro _ _ _ _; ext <;> simp

/-- `(twoDimA2StructMatrix R).Alg` does not satisfy `IsNilpThree` over any nontrivial ring `R`. -/
theorem not_isNilpThree_twoDimA2 (R : Type*) [CommRing R] [Nontrivial R] :
    ¬ IsNilpThree (twoDimA2StructMatrix R).Alg := fun h ↦ by
  have h0 := congrArg TwoDimAlgebra.StructMatrix.Alg.snd
    (h (twoDimA2StructMatrix R).e₁ (twoDimA2StructMatrix R).e₂ (twoDimA2StructMatrix R).e₁)
  simp at h0

/-- `(twoDimA1StructMatrix R).Alg` has nonzero multiplication over any nontrivial ring `R`. -/
theorem isNonZeroMul_twoDimA1 (R : Type*) [CommRing R] [Nontrivial R] :
    NonAssocAlgebra.IsNonZeroMul (twoDimA1StructMatrix R).Alg := by
  rw [twoDimA1StructMatrix_def]
  exact TwoDimAlgebra.StructMatrix.isNonZeroMul_mscA12 R

/-- `(twoDimA2StructMatrix R).Alg` has nonzero multiplication over any nontrivial ring `R`. -/
theorem isNonZeroMul_twoDimA2 (R : Type*) [CommRing R] [Nontrivial R] :
    NonAssocAlgebra.IsNonZeroMul (twoDimA2StructMatrix R).Alg := by
  rw [twoDimA2StructMatrix_def]
  exact TwoDimAlgebra.StructMatrix.isNonZeroMul_mscA4 0 1

/-- Every abelian algebra `AbelianAlg V` has zero multiplication. -/
theorem not_isNonZeroMul_abelianAlg (V : Type*) [AddCommMonoid V] :
    ¬ NonAssocAlgebra.IsNonZeroMul (AbelianAlg V) := by
  rintro ⟨x, y, hxy⟩; exact hxy (AbelianAlg.mul_eq_zero x y)

private theorem not_isPerfect_of_alpha_zero {R : Type*} [CommRing R] [Nontrivial R]
    {M : TwoDimAlgebra.StructMatrix R} (h1 : M.α₁ = 0) (h2 : M.α₂ = 0)
    (h3 : M.α₃ = 0) (h4 : M.α₄ = 0) : ¬ NonAssocAlgebra.IsPerfect R M.Alg := fun hperf ↦ by
  rw [NonAssocAlgebra.isPerfect_iff] at hperf
  have hle : NonAssocAlgebra.squareSubmodule R M.Alg ≤ M.spanE2 := by
    rw [NonAssocAlgebra.squareSubmodule_def, NonAssocAlgebra.mulSubmodule_le_iff]
    intro x _ y _; rw [TwoDimAlgebra.StructMatrix.mem_spanE2_iff]; simp [h1, h2, h3, h4]
  exact M.spanE2_ne_top (eq_top_iff.mpr (hperf ▸ hle))

/-- `AbelianAlg V` is never perfect when `V` is nontrivial. -/
theorem not_isPerfect_abelianAlg (R V : Type*) [CommSemiring R] [AddCommMonoid V] [Module R V]
    [Nontrivial V] : ¬ NonAssocAlgebra.IsPerfect R (AbelianAlg V) := fun hperf ↦ by
  rw [NonAssocAlgebra.isPerfect_iff] at hperf
  have hle : NonAssocAlgebra.squareSubmodule R (AbelianAlg V) ≤ ⊥ := by
    rw [NonAssocAlgebra.squareSubmodule_def, NonAssocAlgebra.mulSubmodule_le_iff]
    intro x _ y _; rw [Submodule.mem_bot, AbelianAlg.mul_eq_zero]
  exact bot_ne_top (eq_bot_iff.mpr (hperf ▸ hle)).symm

/-- `(twoDimA1StructMatrix R).Alg` is not perfect over any nontrivial ring `R`. -/
theorem not_isPerfect_twoDimA1 (R : Type*) [CommRing R] [Nontrivial R] :
    ¬ NonAssocAlgebra.IsPerfect R (twoDimA1StructMatrix R).Alg :=
  not_isPerfect_of_alpha_zero (twoDimA1StructMatrix_α₁ R) (twoDimA1StructMatrix_α₂ R)
    (twoDimA1StructMatrix_α₃ R) (twoDimA1StructMatrix_α₄ R)

/-- `(twoDimA2StructMatrix R).Alg` is not perfect over any nontrivial ring `R`. -/
theorem not_isPerfect_twoDimA2 (R : Type*) [CommRing R] [Nontrivial R] :
    ¬ NonAssocAlgebra.IsPerfect R (twoDimA2StructMatrix R).Alg :=
  not_isPerfect_of_alpha_zero (twoDimA2StructMatrix_α₁ R) (twoDimA2StructMatrix_α₂ R)
    (twoDimA2StructMatrix_α₃ R) (twoDimA2StructMatrix_α₄ R)

/-- Pairwise non-isomorphism among `AbelianAlg (Fin 2 → R)`, `(twoDimA1StructMatrix R).Alg`, and
`(twoDimA2StructMatrix R).Alg` over any nontrivial commutative ring `R` (in all
characteristics). -/
theorem pairwise_not_algEquiv_twoDim (R : Type*) [CommRing R] [Nontrivial R] :
    ¬ Nonempty (AbelianAlg (Fin 2 → R) ≃ₙₐ[R] (twoDimA1StructMatrix R).Alg) ∧
    ¬ Nonempty (AbelianAlg (Fin 2 → R) ≃ₙₐ[R] (twoDimA2StructMatrix R).Alg) ∧
    ¬ Nonempty ((twoDimA1StructMatrix R).Alg ≃ₙₐ[R] (twoDimA2StructMatrix R).Alg) := by
  refine ⟨fun ⟨e⟩ ↦ ?_, fun ⟨e⟩ ↦ ?_, fun ⟨e⟩ ↦ ?_⟩
  · exact not_isNonZeroMul_abelianAlg (Fin 2 → R)
      ((NonAssocAlgebra.isNonZeroMul_congr e).mpr (isNonZeroMul_twoDimA1 R))
  · exact not_isNonZeroMul_abelianAlg (Fin 2 → R)
      ((NonAssocAlgebra.isNonZeroMul_congr e).mpr (isNonZeroMul_twoDimA2 R))
  · exact not_isNilpThree_twoDimA2 R ((isNilpThree_congr e).mp (isNilpThree_twoDimA1 R))

private theorem cancel_two_smul_field {k E : Type*} [Field k] [Invertible (2 : k)]
    [AddCommGroup E] [Module k E] {x : E} (hx : (2 : k) • x = 0) : x = 0 := by
  rw [← one_smul k x, ← invOf_mul_self (2 : k), mul_smul, hx, smul_zero]

private theorem exists_mul_self_ne_zero_of_isNonZeroMul (k : Type*) {E : Type*} [Field k]
    [Invertible (2 : k)] [NonUnitalNonAssocRing E] [Module k E] [IsFourAlgebra E]
    (h : ∃ x y : E, x * y ≠ 0) : ∃ a : E, a * a ≠ 0 := by
  by_contra hsq; push Not at hsq; rcases h with ⟨x, y, hxy⟩
  have heq := sq_add_sq_eq x y
  rw [hsq (x + y), hsq x, hsq y, zero_add, add_zero, two_nsmul, ← two_smul k] at heq
  exact hxy (cancel_two_smul_field heq.symm)

private theorem linearIndependent_a_sq {k E : Type*} [Field k] [NonUnitalNonAssocRing E]
    [Module k E] [IsScalarTower k E E] [SMulCommClass k E E] [IsFourAlgebra E]
    {a : E} (ha : a * a ≠ 0) : LinearIndependent k ![a, a * a] := by
  rw [Fintype.linearIndependent_iff]; intro g hg
  rw [Fin.sum_univ_two] at hg; simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hg
  have hg0 : g 0 = 0 := by
    by_contra hne
    have haeq : a = (-((g 0)⁻¹ * g 1)) • (a * a) := by
      have hsc : (g 0)⁻¹ • (g 0 • a + g 1 • (a * a)) = 0 := by rw [hg, smul_zero]
      rw [smul_add, smul_smul, smul_smul, inv_mul_cancel₀ hne, one_smul] at hsc
      exact (eq_neg_of_add_eq_zero_left hsc).trans (neg_smul _ _).symm
    have hcontra : a * a = 0 := by
      conv_lhs => rw [haeq]
      rw [smul_mul_assoc, mul_smul_comm, IsFourAlgebra.sq_sq_zero a, smul_zero, smul_zero]
    exact ha hcontra
  have hg1 : g 1 = 0 := by
    rw [hg0, zero_smul, zero_add] at hg; exact (smul_eq_zero.mp hg).resolve_right ha
  intro i; fin_cases i <;> assumption

private noncomputable def equivStructMatrixOfBasis {k E : Type*} [Field k]
    [NonUnitalNonAssocRing E] [Module k E] [IsScalarTower k E E] [SMulCommClass k E E]
    (b : Module.Basis (Fin 2) k E) (M : TwoDimAlgebra.StructMatrix k)
    (h00 : b 0 * b 0 = M.α₁ • b 0 + M.β₁ • b 1)
    (h01 : b 0 * b 1 = M.α₂ • b 0 + M.β₂ • b 1)
    (h10 : b 1 * b 0 = M.α₃ • b 0 + M.β₃ • b 1)
    (h11 : b 1 * b 1 = M.α₄ • b 0 + M.β₄ • b 1) : E ≃ₙₐ[k] M.Alg where
  toFun x := ⟨b.repr x 0, b.repr x 1⟩
  invFun u := u.fst • b 0 + u.snd • b 1
  left_inv x := by have h := b.sum_repr x; rwa [Fin.sum_univ_two] at h
  right_inv u := by ext <;> simp [map_add, map_smul, Module.Basis.repr_self]
  map_mul' x y := by
    have hx := b.sum_repr x; rw [Fin.sum_univ_two] at hx
    have hy := b.sum_repr y; rw [Fin.sum_univ_two] at hy
    conv_lhs => rw [← hx, ← hy]
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, h00, h01, h10, h11, smul_add,
      smul_smul, map_add, map_smul, Module.Basis.repr_self]
    ext <;> (simp; ring)
  map_add' _ _ := by ext <;> simp
  map_smul' _ _ := by ext <;> simp

/-- Complete isomorphism classification of `2`-dimensional `4`-algebras over any field `k` in
which `2` is invertible (including characteristic `3`): every such algebra is isomorphic to
`AbelianAlg (Fin 2 → k)`, `(twoDimA1StructMatrix k).Alg`, or `(twoDimA2StructMatrix k).Alg`. -/
theorem nonempty_algEquiv_twoDim_classification {k E : Type*} [Field k] [Invertible (2 : k)]
    [NonUnitalNonAssocRing E] [Module k E] [IsScalarTower k E E] [SMulCommClass k E E]
    [IsFourAlgebra E] (hdim : Module.finrank k E = 2) :
    Nonempty (E ≃ₙₐ[k] AbelianAlg (Fin 2 → k)) ∨
    Nonempty (E ≃ₙₐ[k] (twoDimA1StructMatrix k).Alg) ∨
    Nonempty (E ≃ₙₐ[k] (twoDimA2StructMatrix k).Alg) := by
  by_cases hzero : ∀ x y : E, x * y = 0
  · left
    have : Module.Finite k E := Module.finite_of_finrank_pos (by omega)
    let b : Module.Basis (Fin 2) k E := Module.finBasisOfFinrankEq k E hdim
    let eLin : E ≃ₗ[k] AbelianAlg (Fin 2 → k) := b.equivFun.trans (toAbelianAlg k (Fin 2 → k))
    exact ⟨{ eLin with
      map_mul' := fun x y ↦ by
        change eLin (x * y) = eLin x * eLin y
        rw [hzero x y, map_zero, AbelianAlg.mul_eq_zero] }⟩
  · push Not at hzero
    obtain ⟨a, ha⟩ := exists_mul_self_ne_zero_of_isNonZeroMul k hzero
    let e₂ : E := a * a
    have haa : a * a = e₂ := rfl
    have he₂sq : e₂ * e₂ = 0 := IsFourAlgebra.sq_sq_zero a
    let b : Module.Basis (Fin 2) k E := basisOfLinearIndependentOfCardEqFinrank
      (linearIndependent_a_sq ha) (by rw [Fintype.card_fin, hdim])
    have hb0 : b 0 = a := by
      dsimp [b]; rw [coe_basisOfLinearIndependentOfCardEqFinrank]; rfl
    have hb1 : b 1 = e₂ := by
      dsimp [b]; rw [coe_basisOfLinearIndependentOfCardEqFinrank]; rfl
    set α : k := b.repr (a * e₂) 0
    set β : k := b.repr (a * e₂) 1
    have hae : a * e₂ = α • a + β • e₂ := by
      have h := (b.sum_repr (a * e₂)).symm; rwa [Fin.sum_univ_two, hb0, hb1] at h
    have he2a : e₂ * a = α • a + β • e₂ := by rw [IsFourAlgebra.mul_comm, hae]
    have hsq := sq_mul_sq_add_two_mul_sq (R := k) a e₂
    rw [haa, he₂sq, mul_zero, zero_add] at hsq
    have haesq : (a * e₂) * (a * e₂) = 0 := cancel_two_smul_field hsq
    have hexp : 0 = (2 * α * α * β) • b 0 + (α * α + 2 * α * β * β) • b 1 := by
      have hexp1 : (a * e₂) * (a * e₂) =
          (α * α) • e₂ + (α * β) • (a * e₂) + (β * α) • (a * e₂) := by
        conv_lhs => rw [hae]
        simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_add, smul_smul, haa,
          he₂sq, smul_zero, add_zero]
        rw [IsFourAlgebra.mul_comm e₂ a]
      rw [← haesq, hexp1, hae, ← hb0, ← hb1]
      apply b.repr.injective; ext i; fin_cases i <;> (simp; ring)
    have hc0 : 2 * α * α * β = 0 := by
      simpa using (congrArg (fun v : E ↦ b.repr v 0) hexp).symm
    have hc1 : α * α + 2 * α * β * β = 0 := by
      simpa using (congrArg (fun v : E ↦ b.repr v 1) hexp).symm
    have hα : α = 0 := by
      have h2ne : (2 : k) ≠ 0 := fun h ↦ by simpa [h] using invOf_mul_self (2 : k)
      rcases mul_eq_zero.mp hc0 with h2αα | hβ0
      · rcases mul_eq_zero.mp h2αα with h2α | hα0
        · exact (mul_eq_zero.mp h2α).resolve_left h2ne
        · exact hα0
      · rw [hβ0, mul_zero, add_zero] at hc1; exact mul_self_eq_zero.mp hc1
    rw [hα, zero_smul, zero_add] at hae he2a
    by_cases hβ : β = 0
    · rw [hβ, zero_smul] at hae he2a
      rw [← hb0] at haa hae he2a
      rw [← hb1] at haa hae he2a he₂sq
      exact Or.inr (Or.inl ⟨equivStructMatrixOfBasis b (twoDimA1StructMatrix k)
        (by simp [haa]) (by simp [hae]) (by simp [he2a]) (by simp [he₂sq])⟩)
    · set c : k := ⅟(2 : k) * β⁻¹ * β⁻¹
      let u₁ : E := β⁻¹ • a - c • e₂
      have hu1sq : u₁ * u₁ = 0 := by
        simp only [u₁, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, haa, hae, he2a, he₂sq,
          smul_zero, sub_zero, smul_smul]
        rw [smul_sub, smul_smul, smul_smul, ← sub_smul, ← sub_smul]
        have hcoef : β⁻¹ * β⁻¹ - β⁻¹ * (c * β) - c * (β⁻¹ * β) = 0 := by
          calc β⁻¹ * β⁻¹ - β⁻¹ * (c * β) - c * (β⁻¹ * β)
              = β⁻¹ * β⁻¹ - 2 * c * (β⁻¹ * β) := by ring
            _ = β⁻¹ * β⁻¹ - 2 * (⅟(2 : k) * β⁻¹ * β⁻¹) * 1 := by rw [inv_mul_cancel₀ hβ]
            _ = β⁻¹ * β⁻¹ - ((2 : k) * ⅟(2 : k)) * (β⁻¹ * β⁻¹) := by ring
            _ = 0 := by rw [mul_invOf_self, one_mul, sub_self]
        rw [hcoef, zero_smul]
      have hu1e2 : u₁ * e₂ = e₂ := by
        simp only [u₁, sub_mul, smul_mul_assoc, hae, he₂sq, smul_zero, sub_zero, smul_smul,
          inv_mul_cancel₀ hβ, one_smul]
      have he2u1 : e₂ * u₁ = e₂ := by rw [IsFourAlgebra.mul_comm, hu1e2]
      have hli' : LinearIndependent k ![u₁, e₂] := by
        rw [Fintype.linearIndependent_iff]; intro g hg
        rw [Fin.sum_univ_two] at hg
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, u₁, smul_sub, smul_smul] at hg
        have hsum : (g 0 * β⁻¹) • b 0 + (g 1 - g 0 * c) • b 1 = 0 := by
          rw [hb0, hb1, sub_smul]; abel_nf at hg ⊢; exact hg
        have hg0inv : g 0 * β⁻¹ = 0 := by
          simpa using congrArg (fun v : E ↦ b.repr v 0) hsum
        have hg0 : g 0 = 0 := (mul_eq_zero.mp hg0inv).resolve_right (inv_ne_zero hβ)
        have hg1 : g 1 = 0 := by
          simp only [hg0, zero_mul, zero_smul, zero_add, sub_zero, hb1] at hsum
          exact (smul_eq_zero.mp hsum).resolve_right ha
        intro i; fin_cases i <;> assumption
      let b' : Module.Basis (Fin 2) k E :=
        basisOfLinearIndependentOfCardEqFinrank hli' (by rw [Fintype.card_fin, hdim])
      have hb'0 : b' 0 = u₁ := by
        dsimp [b']; rw [coe_basisOfLinearIndependentOfCardEqFinrank]; rfl
      have hb'1 : b' 1 = e₂ := by
        dsimp [b']; rw [coe_basisOfLinearIndependentOfCardEqFinrank]; rfl
      rw [← hb'0] at hu1sq hu1e2 he2u1
      rw [← hb'1] at hu1e2 he2u1 he₂sq
      exact Or.inr (Or.inr ⟨equivStructMatrixOfBasis b' (twoDimA2StructMatrix k)
        (by simp [hu1sq]) (by simp [hu1e2]) (by simp [he2u1]) (by simp [he₂sq])⟩)

end TwoDimForms

/-! ### 3. Characteristic-`2` sharpness counterexamples over `ZMod 2` -/

section Char2Counterexamples

/-- Perfect `2`-dimensional `4`-algebra structure matrix over `ZMod 2` (`e₁² = e₂`,
`e₁ e₂ = e₂ e₁ = e₁`, `e₂² = 0`). -/
def twoDimChar2PerfectStructMatrix : TwoDimAlgebra.StructMatrix (ZMod 2) :=
  ⟨0, 1, 1, 0, 1, 0, 0, 0⟩

/-- Definitional unfolding of `twoDimChar2PerfectStructMatrix`. -/
theorem twoDimChar2PerfectStructMatrix_def :
    twoDimChar2PerfectStructMatrix = ⟨0, 1, 1, 0, 1, 0, 0, 0⟩ := by rfl

@[simp, grind =] theorem twoDimChar2PerfectStructMatrix_α₁ :
    twoDimChar2PerfectStructMatrix.α₁ = 0 := by rfl

@[simp, grind =] theorem twoDimChar2PerfectStructMatrix_α₂ :
    twoDimChar2PerfectStructMatrix.α₂ = 1 := by rfl

@[simp, grind =] theorem twoDimChar2PerfectStructMatrix_α₃ :
    twoDimChar2PerfectStructMatrix.α₃ = 1 := by rfl

@[simp, grind =] theorem twoDimChar2PerfectStructMatrix_α₄ :
    twoDimChar2PerfectStructMatrix.α₄ = 0 := by rfl

@[simp, grind =] theorem twoDimChar2PerfectStructMatrix_β₁ :
    twoDimChar2PerfectStructMatrix.β₁ = 1 := by rfl

@[simp, grind =] theorem twoDimChar2PerfectStructMatrix_β₂ :
    twoDimChar2PerfectStructMatrix.β₂ = 0 := by rfl

@[simp, grind =] theorem twoDimChar2PerfectStructMatrix_β₃ :
    twoDimChar2PerfectStructMatrix.β₃ = 0 := by rfl

@[simp, grind =] theorem twoDimChar2PerfectStructMatrix_β₄ :
    twoDimChar2PerfectStructMatrix.β₄ = 0 := by rfl

/-- `twoDimChar2PerfectStructMatrix.Alg` is a `4`-algebra over `ZMod 2`. -/
theorem isFourAlgebra_twoDimChar2Perfect :
    IsFourAlgebra twoDimChar2PerfectStructMatrix.Alg := by
  refine ⟨(TwoDimAlgebra.StructMatrix.isCommutative_alg_iff _).mpr (by simp), fun u ↦ ?_⟩
  have h2 : (2 : ZMod 2) = 0 := rfl
  have hfst : (u * u).fst = 0 := by
    simp only [TwoDimAlgebra.StructMatrix.mul_fst, twoDimChar2PerfectStructMatrix_α₁,
      twoDimChar2PerfectStructMatrix_α₂, twoDimChar2PerfectStructMatrix_α₃,
      twoDimChar2PerfectStructMatrix_α₄, zero_mul, one_mul, zero_add, add_zero]
    rw [mul_comm u.snd u.fst, ← two_mul, h2, zero_mul]
  ext
  · simp [TwoDimAlgebra.StructMatrix.mul_fst, hfst]
  · simp [TwoDimAlgebra.StructMatrix.mul_snd, hfst]

/-- `twoDimChar2PerfectStructMatrix.Alg` is perfect (`A² = A`) over `ZMod 2`. -/
theorem isPerfect_twoDimChar2Perfect :
    NonAssocAlgebra.IsPerfect (ZMod 2) twoDimChar2PerfectStructMatrix.Alg := by
  rw [NonAssocAlgebra.isPerfect_iff, Submodule.eq_top_iff']; intro u
  have he1 : twoDimChar2PerfectStructMatrix.e₁ ∈
      NonAssocAlgebra.squareSubmodule (ZMod 2) twoDimChar2PerfectStructMatrix.Alg := by
    rw [← show twoDimChar2PerfectStructMatrix.e₁ * twoDimChar2PerfectStructMatrix.e₂ =
        twoDimChar2PerfectStructMatrix.e₁ by ext <;> simp]
    exact NonAssocAlgebra.mul_mem_squareSubmodule _ _
  have he2 : twoDimChar2PerfectStructMatrix.e₂ ∈
      NonAssocAlgebra.squareSubmodule (ZMod 2) twoDimChar2PerfectStructMatrix.Alg := by
    rw [← show twoDimChar2PerfectStructMatrix.e₁ * twoDimChar2PerfectStructMatrix.e₁ =
        twoDimChar2PerfectStructMatrix.e₂ by ext <;> simp]
    exact NonAssocAlgebra.mul_mem_squareSubmodule _ _
  have hu : u = u.fst • twoDimChar2PerfectStructMatrix.e₁ +
      u.snd • twoDimChar2PerfectStructMatrix.e₂ := by ext <;> simp
  rw [hu]
  exact Submodule.add_mem _ (Submodule.smul_mem _ u.fst he1) (Submodule.smul_mem _ u.snd he2)

/-- Negative witness for `IsMetabelianAlg` in characteristic `2`:
`twoDimChar2PerfectStructMatrix.Alg` is not metabelian, since `(e₁ * e₁) * (e₁ * e₂) = e₁ ≠ 0`. -/
theorem not_isMetabelianAlg_twoDimChar2Perfect :
    ¬ IsMetabelianAlg twoDimChar2PerfectStructMatrix.Alg := fun h ↦ by
  rw [isMetabelianAlg_iff] at h
  have h0 := congrArg TwoDimAlgebra.StructMatrix.Alg.fst
    (h twoDimChar2PerfectStructMatrix.e₁ twoDimChar2PerfectStructMatrix.e₁
      twoDimChar2PerfectStructMatrix.e₁ twoDimChar2PerfectStructMatrix.e₂)
  simp at h0

/-- Negative witness for `IsNilpThree` in characteristic `2`: `twoDimChar2PerfectStructMatrix.Alg`
does not satisfy `IsNilpThree`, since `(e₁ * e₂) * e₁ = e₂ ≠ 0`. -/
theorem not_isNilpThree_twoDimChar2Perfect :
    ¬ IsNilpThree twoDimChar2PerfectStructMatrix.Alg := fun h ↦ by
  have h0 := congrArg TwoDimAlgebra.StructMatrix.Alg.snd
    (h twoDimChar2PerfectStructMatrix.e₁ twoDimChar2PerfectStructMatrix.e₂
      twoDimChar2PerfectStructMatrix.e₁)
  simp at h0

/-- `twoDimChar2PerfectStructMatrix.Alg` is not isomorphic over `ZMod 2` to `AbelianAlg`,
`A₁`, or `A₂`. -/
theorem not_algEquiv_twoDim_twoDimChar2Perfect :
    ¬ Nonempty (twoDimChar2PerfectStructMatrix.Alg ≃ₙₐ[ZMod 2] AbelianAlg (Fin 2 → ZMod 2)) ∧
    ¬ Nonempty (twoDimChar2PerfectStructMatrix.Alg ≃ₙₐ[ZMod 2]
      (twoDimA1StructMatrix (ZMod 2)).Alg) ∧
    ¬ Nonempty (twoDimChar2PerfectStructMatrix.Alg ≃ₙₐ[ZMod 2]
      (twoDimA2StructMatrix (ZMod 2)).Alg) := by
  refine ⟨fun ⟨e⟩ ↦ ?_, fun ⟨e⟩ ↦ ?_, fun ⟨e⟩ ↦ ?_⟩
  · exact not_isPerfect_abelianAlg (ZMod 2) (Fin 2 → ZMod 2)
      ((NonAssocAlgebra.isPerfect_congr e).mp isPerfect_twoDimChar2Perfect)
  · exact not_isPerfect_twoDimA1 (ZMod 2)
      ((NonAssocAlgebra.isPerfect_congr e).mp isPerfect_twoDimChar2Perfect)
  · exact not_isPerfect_twoDimA2 (ZMod 2)
      ((NonAssocAlgebra.isPerfect_congr e).mp isPerfect_twoDimChar2Perfect)

/-- Non-nilpotent characteristic-`2` `4`-algebra structure matrix `mscA5Char2 0` over `ZMod 2`
(`e₁² = e₂`, `e₁ e₂ = e₂ e₁ = e₂`, `e₂² = 0`). -/
def twoDimChar2NonNilpStructMatrix : TwoDimAlgebra.StructMatrix (ZMod 2) :=
  TwoDimAlgebra.StructMatrix.mscA5Char2 0

/-- Definitional unfolding of `twoDimChar2NonNilpStructMatrix`. -/
theorem twoDimChar2NonNilpStructMatrix_def :
    twoDimChar2NonNilpStructMatrix = TwoDimAlgebra.StructMatrix.mscA5Char2 0 := by rfl

@[simp, grind =] theorem twoDimChar2NonNilpStructMatrix_α₁ :
    twoDimChar2NonNilpStructMatrix.α₁ = 0 := by rfl

@[simp, grind =] theorem twoDimChar2NonNilpStructMatrix_α₂ :
    twoDimChar2NonNilpStructMatrix.α₂ = 0 := by rfl

@[simp, grind =] theorem twoDimChar2NonNilpStructMatrix_α₃ :
    twoDimChar2NonNilpStructMatrix.α₃ = 0 := by rfl

@[simp, grind =] theorem twoDimChar2NonNilpStructMatrix_α₄ :
    twoDimChar2NonNilpStructMatrix.α₄ = 0 := by rfl

@[simp, grind =] theorem twoDimChar2NonNilpStructMatrix_β₁ :
    twoDimChar2NonNilpStructMatrix.β₁ = 1 := by rfl

@[simp, grind =] theorem twoDimChar2NonNilpStructMatrix_β₂ :
    twoDimChar2NonNilpStructMatrix.β₂ = 1 := by rfl

@[simp, grind =] theorem twoDimChar2NonNilpStructMatrix_β₃ :
    twoDimChar2NonNilpStructMatrix.β₃ = 1 := by rw [twoDimChar2NonNilpStructMatrix_def]; simp

@[simp, grind =] theorem twoDimChar2NonNilpStructMatrix_β₄ :
    twoDimChar2NonNilpStructMatrix.β₄ = 0 := by rfl

/-- `twoDimChar2NonNilpStructMatrix.Alg` is a `4`-algebra over `ZMod 2`. -/
theorem isFourAlgebra_twoDimChar2NonNilp :
    IsFourAlgebra twoDimChar2NonNilpStructMatrix.Alg :=
  ⟨(TwoDimAlgebra.StructMatrix.isCommutative_alg_iff _).mpr (by simp), fun _ ↦ by ext <;> simp⟩

/-- `twoDimChar2NonNilpStructMatrix.Alg` is metabelian over `ZMod 2`. -/
theorem isMetabelianAlg_twoDimChar2NonNilp :
    IsMetabelianAlg twoDimChar2NonNilpStructMatrix.Alg := by
  rw [isMetabelianAlg_iff]; intro _ _ _ _; ext <;> simp

/-- `twoDimChar2NonNilpStructMatrix.Alg` has an element with nonzero square (`e₁ * e₁ = e₂ ≠ 0`). -/
theorem exists_mul_self_ne_zero_twoDimChar2NonNilp :
    ∃ x : twoDimChar2NonNilpStructMatrix.Alg, x * x ≠ 0 := by
  refine ⟨twoDimChar2NonNilpStructMatrix.e₁, fun h ↦ ?_⟩
  have h0 := congrArg TwoDimAlgebra.StructMatrix.Alg.snd h; simp at h0

/-- `twoDimChar2NonNilpStructMatrix.Alg` does not satisfy `IsNilpThree` (`(e₁ * e₁) * e₁ = e₂ ≠ 0`).
-/
theorem not_isNilpThree_twoDimChar2NonNilp :
    ¬ IsNilpThree twoDimChar2NonNilpStructMatrix.Alg := fun h ↦ by
  have h0 := congrArg TwoDimAlgebra.StructMatrix.Alg.snd
    (h twoDimChar2NonNilpStructMatrix.e₁ twoDimChar2NonNilpStructMatrix.e₁
      twoDimChar2NonNilpStructMatrix.e₁)
  simp at h0

private theorem twoDimA2_zmod2_mul_self (y : (twoDimA2StructMatrix (ZMod 2)).Alg) : y * y = 0 := by
  have h2 : (2 : ZMod 2) = 0 := rfl
  ext
  · simp
  · simp only [TwoDimAlgebra.StructMatrix.mul_snd, twoDimA2StructMatrix_β₁,
      twoDimA2StructMatrix_β₂, twoDimA2StructMatrix_β₃, twoDimA2StructMatrix_β₄, zero_mul,
      one_mul, zero_add, add_zero, TwoDimAlgebra.StructMatrix.zero_snd]
    rw [mul_comm y.snd y.fst, ← two_mul, ← mul_assoc, h2, zero_mul, zero_mul]

/-- `twoDimChar2NonNilpStructMatrix.Alg` is not isomorphic over `ZMod 2` to `AbelianAlg`, `A₁`, or
`A₂`. -/
theorem not_algEquiv_twoDim_twoDimChar2NonNilp :
    ¬ Nonempty (twoDimChar2NonNilpStructMatrix.Alg ≃ₙₐ[ZMod 2] AbelianAlg (Fin 2 → ZMod 2)) ∧
    ¬ Nonempty (twoDimChar2NonNilpStructMatrix.Alg ≃ₙₐ[ZMod 2]
      (twoDimA1StructMatrix (ZMod 2)).Alg) ∧
    ¬ Nonempty (twoDimChar2NonNilpStructMatrix.Alg ≃ₙₐ[ZMod 2]
      (twoDimA2StructMatrix (ZMod 2)).Alg) := by
  refine ⟨fun ⟨e⟩ ↦ ?_, fun ⟨e⟩ ↦ ?_, fun ⟨e⟩ ↦ ?_⟩
  · obtain ⟨x, hx⟩ := exists_mul_self_ne_zero_twoDimChar2NonNilp
    exact hx (e.injective (by rw [map_mul, map_zero, AbelianAlg.mul_eq_zero]))
  · exact not_isNilpThree_twoDimChar2NonNilp
      ((isNilpThree_congr e).mpr (isNilpThree_twoDimA1 (ZMod 2)))
  · obtain ⟨x, hx⟩ := exists_mul_self_ne_zero_twoDimChar2NonNilp
    exact hx (e.injective (by rw [map_mul, map_zero, twoDimA2_zmod2_mul_self]))

/-- `twoDimChar2PerfectStructMatrix.Alg` and `twoDimChar2NonNilpStructMatrix.Alg` are also
non-isomorphic over `ZMod 2`. -/
theorem not_algEquiv_twoDimChar2Perfect_twoDimChar2NonNilp :
    ¬ Nonempty (twoDimChar2PerfectStructMatrix.Alg ≃ₙₐ[ZMod 2]
      twoDimChar2NonNilpStructMatrix.Alg) := fun ⟨e⟩ ↦
  not_isMetabelianAlg_twoDimChar2Perfect
    ((isMetabelianAlg_congr e).mpr isMetabelianAlg_twoDimChar2NonNilp)

end Char2Counterexamples

/-! ### 4. Commutative Heisenberg `4`-algebras `heisenbergAlg R n` -/

section Heisenberg

/-- Bilinear multiplication for the `(2n + 1)`-dimensional commutative Heisenberg `4`-algebra on
`(Fin n → R) × (Fin n → R) × R`. -/
def heisenbergMul (R : Type*) [CommRing R] (n : ℕ) :
    ((Fin n → R) × (Fin n → R) × R) →ₗ[R]
      ((Fin n → R) × (Fin n → R) × R) →ₗ[R]
        ((Fin n → R) × (Fin n → R) × R) where
  toFun u :=
    { toFun := fun v ↦ (0, 0, ∑ i : Fin n, (u.1 i * v.2.1 i + u.2.1 i * v.1 i))
      map_add' := fun v₁ v₂ ↦ Prod.ext (by simp) (Prod.ext (by simp) <| by
        simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by ring)
      map_smul' := fun r v ↦ Prod.ext (by simp) (Prod.ext (by simp) <| by
        simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
          Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by ring) }
  map_add' u₁ u₂ := LinearMap.ext fun v ↦ Prod.ext (by simp) (Prod.ext (by simp) <| by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, Prod.fst_add, Prod.snd_add,
      Pi.add_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring)
  map_smul' r u := LinearMap.ext fun v ↦ Prod.ext (by simp) (Prod.ext (by simp) <| by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, Prod.smul_fst,
      Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring)

/-- Pointwise evaluation formula for `heisenbergMul`. -/
@[simp, grind =] theorem heisenbergMul_apply {R : Type*} [CommRing R] {n : ℕ}
    (u v : (Fin n → R) × (Fin n → R) × R) :
    heisenbergMul R n u v = (0, 0, ∑ i : Fin n, (u.1 i * v.2.1 i + u.2.1 i * v.1 i)) := by rfl

/-- The `(2n + 1)`-dimensional commutative Heisenberg `4`-algebra over `R`. -/
abbrev heisenbergAlg (R : Type*) [CommRing R] (n : ℕ) : Type _ :=
  LinearMap.BilinAlg (heisenbergMul R n)

/-- Basis element `e_i` of `heisenbergAlg R n` supported in the first `Fin n → R` block. -/
def heisenbergBasisE (R : Type*) [CommRing R] {n : ℕ} (i : Fin n) : heisenbergAlg R n :=
  ⟨(Pi.single i 1, 0, 0)⟩

/-- Basis element `f_i` of `heisenbergAlg R n` supported in the second `Fin n → R` block. -/
def heisenbergBasisF (R : Type*) [CommRing R] {n : ℕ} (i : Fin n) : heisenbergAlg R n :=
  ⟨(0, Pi.single i 1, 0)⟩

/-- Central basis element `z` of `heisenbergAlg R n`. -/
def heisenbergBasisZ (R : Type*) [CommRing R] (n : ℕ) : heisenbergAlg R n :=
  ⟨(0, 0, 1)⟩

@[simp, grind =] theorem heisenbergBasisE_val (R : Type*) [CommRing R] {n : ℕ} (i : Fin n) :
    (heisenbergBasisE R i).val = (Pi.single i 1, 0, 0) := by rfl

@[simp, grind =] theorem heisenbergBasisF_val (R : Type*) [CommRing R] {n : ℕ} (i : Fin n) :
    (heisenbergBasisF R i).val = (0, Pi.single i 1, 0) := by rfl

@[simp, grind =] theorem heisenbergBasisZ_val (R : Type*) [CommRing R] (n : ℕ) :
    (heisenbergBasisZ R n).val = (0, 0, 1) := by rfl

@[simp] theorem heisenbergBasisE_mul_heisenbergBasisE (R : Type*) [CommRing R] {n : ℕ}
    (i j : Fin n) : heisenbergBasisE R i * heisenbergBasisE R j = 0 := by ext <;> simp

@[simp] theorem heisenbergBasisF_mul_heisenbergBasisF (R : Type*) [CommRing R] {n : ℕ}
    (i j : Fin n) : heisenbergBasisF R i * heisenbergBasisF R j = 0 := by ext <;> simp

@[simp] theorem heisenbergBasisE_mul_heisenbergBasisF (R : Type*) [CommRing R] {n : ℕ}
    (i j : Fin n) :
    heisenbergBasisE R i * heisenbergBasisF R j = if i = j then heisenbergBasisZ R n else 0 := by
  by_cases hij : i = j
  · subst hij; ext <;> simp [Pi.single_apply]
  · ext <;> simp [Pi.single_apply, hij, eq_comm]

@[simp] theorem heisenbergBasisF_mul_heisenbergBasisE (R : Type*) [CommRing R] {n : ℕ}
    (i j : Fin n) :
    heisenbergBasisF R i * heisenbergBasisE R j = if i = j then heisenbergBasisZ R n else 0 := by
  by_cases hij : i = j
  · subst hij; ext <;> simp [Pi.single_apply]
  · ext <;> simp [Pi.single_apply, hij, eq_comm]

@[simp] theorem heisenbergBasisE_mul_heisenbergBasisZ (R : Type*) [CommRing R] {n : ℕ}
    (i : Fin n) : heisenbergBasisE R i * heisenbergBasisZ R n = 0 := by ext <;> simp

@[simp] theorem heisenbergBasisZ_mul_heisenbergBasisE (R : Type*) [CommRing R] {n : ℕ}
    (i : Fin n) : heisenbergBasisZ R n * heisenbergBasisE R i = 0 := by ext <;> simp

@[simp] theorem heisenbergBasisF_mul_heisenbergBasisZ (R : Type*) [CommRing R] {n : ℕ}
    (i : Fin n) : heisenbergBasisF R i * heisenbergBasisZ R n = 0 := by ext <;> simp

@[simp] theorem heisenbergBasisZ_mul_heisenbergBasisF (R : Type*) [CommRing R] {n : ℕ}
    (i : Fin n) : heisenbergBasisZ R n * heisenbergBasisF R i = 0 := by ext <;> simp

@[simp] theorem heisenbergBasisZ_mul_heisenbergBasisZ (R : Type*) [CommRing R] (n : ℕ) :
    heisenbergBasisZ R n * heisenbergBasisZ R n = 0 := by ext <;> simp

/-- Complete basis multiplication table of the commutative Heisenberg `4`-algebra
`heisenbergAlg R n`. -/
theorem heisenbergBasis_mul (R : Type*) [CommRing R] (n : ℕ) :
    (∀ i j : Fin n, heisenbergBasisE R i * heisenbergBasisE R j = 0) ∧
    (∀ i j : Fin n, heisenbergBasisF R i * heisenbergBasisF R j = 0) ∧
    (∀ i j : Fin n,
      heisenbergBasisE R i * heisenbergBasisF R j = if i = j then heisenbergBasisZ R n else 0) ∧
    (∀ i j : Fin n,
      heisenbergBasisF R i * heisenbergBasisE R j = if i = j then heisenbergBasisZ R n else 0) ∧
    (∀ i : Fin n, heisenbergBasisE R i * heisenbergBasisZ R n = 0 ∧
      heisenbergBasisZ R n * heisenbergBasisE R i = 0) ∧
    (∀ i : Fin n, heisenbergBasisF R i * heisenbergBasisZ R n = 0 ∧
      heisenbergBasisZ R n * heisenbergBasisF R i = 0) ∧
    heisenbergBasisZ R n * heisenbergBasisZ R n = 0 :=
  ⟨fun i j ↦ heisenbergBasisE_mul_heisenbergBasisE R i j,
   fun i j ↦ heisenbergBasisF_mul_heisenbergBasisF R i j,
   fun i j ↦ heisenbergBasisE_mul_heisenbergBasisF R i j,
   fun i j ↦ heisenbergBasisF_mul_heisenbergBasisE R i j,
   fun i ↦ ⟨heisenbergBasisE_mul_heisenbergBasisZ R i, heisenbergBasisZ_mul_heisenbergBasisE R i⟩,
   fun i ↦ ⟨heisenbergBasisF_mul_heisenbergBasisZ R i, heisenbergBasisZ_mul_heisenbergBasisF R i⟩,
   heisenbergBasisZ_mul_heisenbergBasisZ R n⟩

/-- `heisenbergAlg R n` satisfies `IsNilpThree`. -/
theorem isNilpThree_heisenbergAlg (R : Type*) [CommRing R] (n : ℕ) :
    IsNilpThree (heisenbergAlg R n) := fun _ _ _ ↦ by ext <;> simp

/-- `heisenbergAlg R n` is metabelian over every commutative ring `R`. -/
theorem isMetabelianAlg_heisenbergAlg (R : Type*) [CommRing R] (n : ℕ) :
    IsMetabelianAlg (heisenbergAlg R n) :=
  (isNilpThree_heisenbergAlg R n).isMetabelianAlg

/-- `heisenbergAlg R n` is a `4`-algebra over every commutative ring `R`. -/
theorem isFourAlgebra_heisenbergAlg (R : Type*) [CommRing R] (n : ℕ) :
    IsFourAlgebra (heisenbergAlg R n) :=
  isFourAlgebra_of_comm_of_isMetabelianAlg
    (fun x y ↦ by
      ext
      · simp
      · simp
      · simp only [LinearMap.BilinAlg.mul_val, heisenbergMul_apply]
        exact Finset.sum_congr rfl fun i _ ↦ by ring)
    (isMetabelianAlg_heisenbergAlg R n)

/-- The commutative Heisenberg `4`-algebra `heisenbergAlg k n` over a field `k` has dimension
`2 * n + 1`. -/
theorem finrank_heisenbergAlg (k : Type*) [Field k] (n : ℕ) :
    Module.finrank k (heisenbergAlg k n) = 2 * n + 1 := by
  rw [← (LinearMap.toBilinAlg (heisenbergMul k n)).finrank_eq, Module.finrank_prod,
    Module.finrank_prod, Module.finrank_pi, Module.finrank_self, Fintype.card_fin]
  omega

/-- Positive nontrivial witness: `heisenbergAlg ℚ 1` is a `3`-dimensional metabelian `4`-algebra
with nonzero multiplication (`e₀ * f₀ = z ≠ 0`). -/
theorem exists_mul_ne_zero_heisenbergAlg_rat :
    ∃ x y : heisenbergAlg ℚ 1, x * y ≠ 0 := by
  refine ⟨heisenbergBasisE ℚ (0 : Fin 1), heisenbergBasisF ℚ (0 : Fin 1), fun h ↦ ?_⟩
  have h0 := congrArg (fun u : heisenbergAlg ℚ 1 ↦ u.val.2.2) h
  simp at h0

end Heisenberg

end FourAlgebra
