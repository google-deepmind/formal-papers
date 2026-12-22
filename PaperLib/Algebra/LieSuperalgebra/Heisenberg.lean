module

public import PaperLib.Algebra.LieSuperalgebra.HomQuotient
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.QuadraticForm.Basic
import TauCeti.LinearAlgebra.BilinearForm.SymplecticBasis

/-!
# Heisenberg Lie Superalgebras: Models and Classification

Structural classification of finite-dimensional Heisenberg and generalized Heisenberg Lie
superalgebras over fields:

1. **Heisenberg and generalized Heisenberg Lie superalgebras**: definitions (`IsHeisenberg`,
   `IsEvenCenterHeisenberg`, `IsOddCenterHeisenberg`, `IsGeneralizedHeisenberg`) and the
   even/odd center dichotomy (`IsHeisenberg.even_or_odd`).
2. **Canonical concrete models**: the purely abelian superspace model `abelianGrading` /
   `abelianModel` of superdimension `(m | n)`, the even-center Heisenberg model
   `evenHeisenbergGrading` / `evenHeisenbergModel` (`H(m, n)` of superdimension `(2m + 1 | n)`),
   and the odd-center Heisenberg model `oddHeisenbergGrading` / `oddHeisenbergModel` (`H_m` of
   superdimension `(m | m + 1)`).
3. **Classification theorems**: isomorphism of every finite-dimensional odd-center Heisenberg Lie
   superalgebra over any field `F` with `oddHeisenbergModel F m` (`exists_iso_oddHeisenbergModel`),
   and isomorphism of every finite-dimensional even-center Heisenberg Lie superalgebra (over a
   quadratically closed field of characteristic not `2`) with `evenHeisenbergModel F m n`
   (`exists_iso_evenHeisenbergModel`).

## Main declarations

- `LieSuperalgebra.IsHeisenberg`, `LieSuperalgebra.IsEvenCenterHeisenberg`,
  `LieSuperalgebra.IsOddCenterHeisenberg`, `LieSuperalgebra.IsHeisenberg.even_or_odd`,
  `LieSuperalgebra.IsGeneralizedHeisenberg`: Heisenberg and generalized Heisenberg predicates
  and the center-parity dichotomy.
- `LieSuperalgebra.abelianGrading`, `LieSuperalgebra.abelianModel`,
  `LieSuperalgebra.evenHeisenbergGrading`, `LieSuperalgebra.evenHeisenbergModel`,
  `LieSuperalgebra.oddHeisenbergGrading`, `LieSuperalgebra.oddHeisenbergModel`: canonical models
  of abelian, even-center Heisenberg, and odd-center Heisenberg Lie superalgebras.
- `LieSuperalgebra.exists_iso_oddHeisenbergModel`,
  `LieSuperalgebra.exists_iso_evenHeisenbergModel`: classification of finite-dimensional
  Heisenberg Lie superalgebras up to isomorphism.

## References

* Ibrahem Yakzan Hasan, Rudra Narayan Padhan, *Finite-dimensional nilpotent Lie superalgebras of
  class two and skew-supersymmetric bilinear maps*, arXiv:2303.15088 (2023) (source licensed
  under CC0 1.0).
-/

public section

namespace LieSuperalgebra

open Superalgebra

/-! ### Heisenberg and generalized Heisenberg Lie superalgebras -/

section Definitions

variable {F L : Type*} [Field F] [AddCommGroup L] [_root_.Module F L]
variable (ℒ : ZMod 2 → Submodule F L) [DirectSum.Decomposition ℒ] [LieSuperalgebra F ℒ]

/-- A Lie superalgebra `(L, ℒ)` over a field `F` is a **Heisenberg Lie superalgebra** if its
center coincides with its derived submodule and has `F`-dimension `1`. -/
def IsHeisenberg : Prop :=
  centerSubmodule ℒ = derivedSubmodule ℒ ∧ _root_.Module.finrank F (centerSubmodule ℒ) = 1

/-- Definitional unfolding of `IsHeisenberg ℒ`. -/
theorem isHeisenberg_def :
    IsHeisenberg ℒ =
      (centerSubmodule ℒ = derivedSubmodule ℒ ∧
        _root_.Module.finrank F (centerSubmodule ℒ) = 1) := by
  rfl

/-- Characterization of `IsHeisenberg ℒ`. -/
@[simp, grind =] theorem isHeisenberg_iff :
    IsHeisenberg ℒ ↔
      centerSubmodule ℒ = derivedSubmodule ℒ ∧ _root_.Module.finrank F (centerSubmodule ℒ) = 1 :=
  Iff.rfl

/-- A Heisenberg Lie superalgebra `(L, ℒ)` has **even center** if `ℒ 0 ⊓ centerSubmodule ℒ` has
`F`-dimension `1`. -/
def IsEvenCenterHeisenberg : Prop :=
  IsHeisenberg ℒ ∧ _root_.Module.finrank F ↥(ℒ 0 ⊓ centerSubmodule ℒ) = 1

/-- Definitional unfolding of `IsEvenCenterHeisenberg ℒ`. -/
theorem isEvenCenterHeisenberg_def :
    IsEvenCenterHeisenberg ℒ =
      (IsHeisenberg ℒ ∧ _root_.Module.finrank F ↥(ℒ 0 ⊓ centerSubmodule ℒ) = 1) := by rfl

/-- Characterization of `IsEvenCenterHeisenberg ℒ`. -/
@[simp, grind =] theorem isEvenCenterHeisenberg_iff :
    IsEvenCenterHeisenberg ℒ ↔
      IsHeisenberg ℒ ∧ _root_.Module.finrank F ↥(ℒ 0 ⊓ centerSubmodule ℒ) = 1 := Iff.rfl

/-- A Heisenberg Lie superalgebra `(L, ℒ)` has **odd center** if `ℒ 1 ⊓ centerSubmodule ℒ` has
`F`-dimension `1`. -/
def IsOddCenterHeisenberg : Prop :=
  IsHeisenberg ℒ ∧ _root_.Module.finrank F ↥(ℒ 1 ⊓ centerSubmodule ℒ) = 1

/-- Definitional unfolding of `IsOddCenterHeisenberg ℒ`. -/
theorem isOddCenterHeisenberg_def :
    IsOddCenterHeisenberg ℒ =
      (IsHeisenberg ℒ ∧ _root_.Module.finrank F ↥(ℒ 1 ⊓ centerSubmodule ℒ) = 1) := by rfl

/-- Characterization of `IsOddCenterHeisenberg ℒ`. -/
@[simp, grind =] theorem isOddCenterHeisenberg_iff :
    IsOddCenterHeisenberg ℒ ↔
      IsHeisenberg ℒ ∧ _root_.Module.finrank F ↥(ℒ 1 ⊓ centerSubmodule ℒ) = 1 := Iff.rfl

/-- A finite-dimensional Lie superalgebra `(L, ℒ)` over `F` is a **generalized Heisenberg Lie
superalgebra** if its center coincides with its derived submodule (allowing the trivial zero
algebra, where both are `⊥`). -/
def IsGeneralizedHeisenberg : Prop :=
  FiniteDimensional F L ∧ centerSubmodule ℒ = derivedSubmodule ℒ

/-- Definitional unfolding of `IsGeneralizedHeisenberg ℒ`. -/
theorem isGeneralizedHeisenberg_def :
    IsGeneralizedHeisenberg ℒ =
      (FiniteDimensional F L ∧ centerSubmodule ℒ = derivedSubmodule ℒ) := by rfl

/-- Characterization of `IsGeneralizedHeisenberg ℒ`. -/
@[simp, grind =] theorem isGeneralizedHeisenberg_iff :
    IsGeneralizedHeisenberg ℒ ↔
      FiniteDimensional F L ∧ centerSubmodule ℒ = derivedSubmodule ℒ := Iff.rfl

variable {ℒ}

/-- In a Heisenberg Lie superalgebra, the center equals the derived submodule. -/
theorem IsHeisenberg.centerSubmodule_eq_derivedSubmodule (h : IsHeisenberg ℒ) :
    centerSubmodule ℒ = derivedSubmodule ℒ := h.1

/-- The center of a Heisenberg Lie superalgebra has `F`-dimension `1`. -/
theorem IsHeisenberg.finrank_centerSubmodule (h : IsHeisenberg ℒ) :
    _root_.Module.finrank F (centerSubmodule ℒ) = 1 := h.2

/-- The derived submodule of a Heisenberg Lie superalgebra has `F`-dimension `1`. -/
theorem IsHeisenberg.finrank_derivedSubmodule (h : IsHeisenberg ℒ) :
    _root_.Module.finrank F (derivedSubmodule ℒ) = 1 := by
  rw [← h.1, h.2]

/-- Every Heisenberg Lie superalgebra is nilpotent of class two. -/
theorem IsHeisenberg.isNilpotentOfClassTwo (h : IsHeisenberg ℒ) :
    IsNilpotentOfClassTwo ℒ := by
  rw [isNilpotentOfClassTwo_iff]
  refine ⟨fun hbot ↦ ?_, le_of_eq h.1.symm⟩
  have h0 : _root_.Module.finrank F (derivedSubmodule ℒ) = 0 := by rw [hbot, finrank_bot]
  have h1 := h.finrank_derivedSubmodule
  omega

/-- Every finite-dimensional Heisenberg Lie superalgebra is a generalized Heisenberg Lie
superalgebra. -/
theorem IsHeisenberg.isGeneralizedHeisenberg [FiniteDimensional F L] (h : IsHeisenberg ℒ) :
    IsGeneralizedHeisenberg ℒ :=
  ⟨inferInstance, h.1⟩

private def subGradingEquivInf (ℳ : ZMod 2 → Submodule F L) (S : Submodule F L) (i : ZMod 2) :
    ↥(subGrading ℳ S i) ≃ₗ[F] ↥(ℳ i ⊓ S) where
  toFun x := ⟨(x : L), x.property, x.val.property⟩
  invFun y := ⟨⟨(y : L), y.property.2⟩, y.property.1⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma finrank_inf_zero_add_finrank_inf_one
    (ℳ : ZMod 2 → Submodule F L) [DirectSum.Decomposition ℳ]
    {S : Submodule F L} (hS : IsGradedSubmodule ℳ S) [FiniteDimensional F S] :
    _root_.Module.finrank F ↥(ℳ 0 ⊓ S) + _root_.Module.finrank F ↥(ℳ 1 ⊓ S) =
      _root_.Module.finrank F S := by
  let _ := decompositionSubGrading ℳ hS
  have hcompl := Superalgebra.isCompl (subGrading ℳ S)
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq
    (subGrading ℳ S 0) (subGrading ℳ S 1)
  rw [hcompl.sup_eq_top, hcompl.inf_eq_bot, finrank_top, finrank_bot, add_zero] at hsum
  rw [← (subGradingEquivInf ℳ S 0).finrank_eq, ← (subGradingEquivInf ℳ S 1).finrank_eq]
  exact hsum.symm

/-- **Center-Parity Dichotomy**: every Heisenberg Lie superalgebra has either a one-dimensional
even center or a one-dimensional odd center. -/
theorem IsHeisenberg.even_or_odd (h : IsHeisenberg ℒ) :
    IsEvenCenterHeisenberg ℒ ∨ IsOddCenterHeisenberg ℒ := by
  have hfinZ : FiniteDimensional F (centerSubmodule ℒ) :=
    _root_.Module.finite_of_finrank_pos (h.2 ▸ Nat.zero_lt_one)
  have hsum := finrank_inf_zero_add_finrank_inf_one ℒ (isGradedSubmodule_centerSubmodule ℒ)
  change _root_.Module.finrank F ↥(ℒ 0 ⊓ centerSubmodule ℒ) +
    _root_.Module.finrank F ↥(ℒ 1 ⊓ centerSubmodule ℒ) =
      _root_.Module.finrank F (centerSubmodule ℒ) at hsum
  rw [h.2] at hsum
  have h0_le : _root_.Module.finrank F ↥(ℒ 0 ⊓ centerSubmodule ℒ) ≤ 1 := by
    calc _root_.Module.finrank F ↥(ℒ 0 ⊓ centerSubmodule ℒ)
        ≤ _root_.Module.finrank F ↥(ℒ 0 ⊓ centerSubmodule ℒ) +
            _root_.Module.finrank F ↥(ℒ 1 ⊓ centerSubmodule ℒ) := Nat.le_add_right _ _
      _ = 1 := hsum
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h0_le with h0 | h0
  · refine Or.inr ⟨h, ?_⟩
    rw [h0, zero_add] at hsum
    exact hsum
  · exact Or.inl ⟨h, h0⟩

end Definitions

/-! ### Canonical models: abelian, even-center Heisenberg, and odd-center Heisenberg -/

section CanonicalModels

private def prodGradingZeroEquiv (R M₀ M₁ : Type*) [Semiring R] [AddCommMonoid M₀]
    [_root_.Module R M₀]
    [AddCommMonoid M₁] [_root_.Module R M₁] : ↥(Superalgebra.prodGrading R M₀ M₁ 0) ≃ₗ[R] M₀ where
  toFun x := x.val.1
  invFun a := ⟨(a, 0), (mem_prodGrading_zero_iff R M₀ M₁).mpr rfl⟩
  left_inv x := Subtype.ext (Prod.ext rfl ((mem_prodGrading_zero_iff R M₀ M₁).mp x.property).symm)
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def prodGradingOneEquiv (R M₀ M₁ : Type*) [Semiring R] [AddCommMonoid M₀]
    [_root_.Module R M₀]
    [AddCommMonoid M₁] [_root_.Module R M₁] : ↥(Superalgebra.prodGrading R M₀ M₁ 1) ≃ₗ[R] M₁ where
  toFun x := x.val.2
  invFun b := ⟨(0, b), (mem_prodGrading_one_iff R M₀ M₁).mpr rfl⟩
  left_inv x := Subtype.ext (Prod.ext ((mem_prodGrading_one_iff R M₀ M₁).mp x.property).symm rfl)
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Canonical `ZMod 2`-grading on the abelian superspace `(Fin m → F) × (Fin n → F)` of
superdimension `(m | n)`. -/
@[expose] def abelianGrading (F : Type*) [CommRing F] (m n : ℕ) :
    ZMod 2 → Submodule F ((Fin m → F) × (Fin n → F)) :=
  Superalgebra.prodGrading F (Fin m → F) (Fin n → F)

/-- Definitional unfolding of `abelianGrading F m n`. -/
theorem abelianGrading_def (F : Type*) [CommRing F] (m n : ℕ) :
    abelianGrading F m n = Superalgebra.prodGrading F (Fin m → F) (Fin n → F) := rfl

instance instDecompositionAbelianGrading (F : Type*) [CommRing F] (m n : ℕ) :
    DirectSum.Decomposition (abelianGrading F m n) :=
  Superalgebra.instDecompositionProdGrading F (Fin m → F) (Fin n → F)

/-- The canonical abelian Lie superalgebra `A(m | n)` on `(Fin m → F) × (Fin n → F)`. -/
@[instance_reducible] def abelianModel (F : Type*) [CommRing F] (m n : ℕ) :
    LieSuperalgebra F (abelianGrading F m n) where
  bracket := 0
  bracket_mem_grading {_ _ _ _} _ _ := zero_mem _
  bracket_skew {_ _ _ _} _ _ := by simp
  bracket_jacobi {_ _ _ _} _ _ _ := by simp

/-- Evaluation of the bracket on `abelianModel F m n`. -/
@[simp, grind =] theorem abelianModel_bracket_apply (F : Type*) [CommRing F] (m n : ℕ)
    (x y : (Fin m → F) × (Fin n → F)) :
    (abelianModel F m n).bracket x y = 0 := by rfl

/-- `abelianModel F m n` is abelian. -/
theorem isAbelian_abelianModel (F : Type*) [CommRing F] (m n : ℕ) :
    let _ := abelianModel F m n
    IsAbelian (abelianGrading F m n) := by
  let _ := abelianModel F m n
  exact (isAbelian_iff _).mpr fun _ _ ↦ rfl

/-- The even part of `abelianGrading F m n` has `F`-dimension `m`. -/
theorem finrank_abelianGrading_zero (F : Type*) [Field F] (m n : ℕ) :
    _root_.Module.finrank F ↥(abelianGrading F m n 0) = m := by
  rw [abelianGrading_def, (prodGradingZeroEquiv F (Fin m → F) (Fin n → F)).finrank_eq,
    _root_.Module.finrank_fin_fun]

/-- The odd part of `abelianGrading F m n` has `F`-dimension `n`. -/
theorem finrank_abelianGrading_one (F : Type*) [Field F] (m n : ℕ) :
    _root_.Module.finrank F ↥(abelianGrading F m n 1) = n := by
  rw [abelianGrading_def, (prodGradingOneEquiv F (Fin m → F) (Fin n → F)).finrank_eq,
    _root_.Module.finrank_fin_fun]

/-- Canonical `ZMod 2`-grading on the even-center Heisenberg model `H(m, n)` with even space
`(Fin m → F) × (Fin m → F) × F` and odd space `Fin n → F`. -/
@[expose] def evenHeisenbergGrading (F : Type*) [CommRing F] (m n : ℕ) :
    ZMod 2 → Submodule F (((Fin m → F) × (Fin m → F) × F) × (Fin n → F)) :=
  Superalgebra.prodGrading F ((Fin m → F) × (Fin m → F) × F) (Fin n → F)

/-- Definitional unfolding of `evenHeisenbergGrading F m n`. -/
theorem evenHeisenbergGrading_def (F : Type*) [CommRing F] (m n : ℕ) :
    evenHeisenbergGrading F m n =
      Superalgebra.prodGrading F ((Fin m → F) × (Fin m → F) × F) (Fin n → F) := rfl

instance instDecompositionEvenHeisenbergGrading (F : Type*) [CommRing F] (m n : ℕ) :
    DirectSum.Decomposition (evenHeisenbergGrading F m n) :=
  Superalgebra.instDecompositionProdGrading F ((Fin m → F) × (Fin m → F) × F) (Fin n → F)

private def evenHeisenbergBracket (F : Type*) [CommRing F] (m n : ℕ) :
    (((Fin m → F) × (Fin m → F) × F) × (Fin n → F)) →ₗ[F]
    (((Fin m → F) × (Fin m → F) × F) × (Fin n → F)) →ₗ[F]
    (((Fin m → F) × (Fin m → F) × F) × (Fin n → F)) :=
  LinearMap.mk₂ F
    (fun u v ↦
      (((0, 0,
        (∑ i : Fin m, (u.1.1 i * v.1.2.1 i - u.1.2.1 i * v.1.1 i)) +
          ∑ j : Fin n, u.2 j * v.2 j)), 0))
    (fun u₁ u₂ v ↦ Prod.ext (Prod.ext (by simp) (Prod.ext (by simp) <| by
      change (∑ i : Fin m, ((u₁.1.1 i + u₂.1.1 i) * v.1.2.1 i -
          (u₁.1.2.1 i + u₂.1.2.1 i) * v.1.1 i)) + ∑ j : Fin n, (u₁.2 j + u₂.2 j) * v.2 j =
        ((∑ i : Fin m, (u₁.1.1 i * v.1.2.1 i - u₁.1.2.1 i * v.1.1 i)) +
          ∑ j : Fin n, u₁.2 j * v.2 j) +
        ((∑ i : Fin m, (u₂.1.1 i * v.1.2.1 i - u₂.1.2.1 i * v.1.1 i)) +
          ∑ j : Fin n, u₂.2 j * v.2 j)
      rw [add_add_add_comm, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      congr 1 <;> refine Finset.sum_congr rfl fun _ _ ↦ by ring)) (by simp))
    (fun r u v ↦ Prod.ext (Prod.ext (by simp) (Prod.ext (by simp) <| by
      change (∑ i : Fin m, ((r * u.1.1 i) * v.1.2.1 i - (r * u.1.2.1 i) * v.1.1 i)) +
          ∑ j : Fin n, (r * u.2 j) * v.2 j =
        r * ((∑ i : Fin m, (u.1.1 i * v.1.2.1 i - u.1.2.1 i * v.1.1 i)) +
          ∑ j : Fin n, u.2 j * v.2 j)
      rw [mul_add, Finset.mul_sum, Finset.mul_sum]
      congr 1 <;> refine Finset.sum_congr rfl fun _ _ ↦ by ring)) (by simp))
    (fun u v₁ v₂ ↦ Prod.ext (Prod.ext (by simp) (Prod.ext (by simp) <| by
      change (∑ i : Fin m, (u.1.1 i * (v₁.1.2.1 i + v₂.1.2.1 i) -
          u.1.2.1 i * (v₁.1.1 i + v₂.1.1 i))) + ∑ j : Fin n, u.2 j * (v₁.2 j + v₂.2 j) =
        ((∑ i : Fin m, (u.1.1 i * v₁.1.2.1 i - u.1.2.1 i * v₁.1.1 i)) +
          ∑ j : Fin n, u.2 j * v₁.2 j) +
        ((∑ i : Fin m, (u.1.1 i * v₂.1.2.1 i - u.1.2.1 i * v₂.1.1 i)) +
          ∑ j : Fin n, u.2 j * v₂.2 j)
      rw [add_add_add_comm, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      congr 1 <;> refine Finset.sum_congr rfl fun _ _ ↦ by ring)) (by simp))
    (fun r u v ↦ Prod.ext (Prod.ext (by simp) (Prod.ext (by simp) <| by
      change (∑ i : Fin m, (u.1.1 i * (r * v.1.2.1 i) - u.1.2.1 i * (r * v.1.1 i))) +
          ∑ j : Fin n, u.2 j * (r * v.2 j) =
        r * ((∑ i : Fin m, (u.1.1 i * v.1.2.1 i - u.1.2.1 i * v.1.1 i)) +
          ∑ j : Fin n, u.2 j * v.2 j)
      rw [mul_add, Finset.mul_sum, Finset.mul_sum]
      congr 1 <;> refine Finset.sum_congr rfl fun _ _ ↦ by ring)) (by simp))

/-- The canonical even-center Heisenberg Lie superalgebra `H(m, n)` over `F`. -/
@[instance_reducible] def evenHeisenbergModel (F : Type*) [CommRing F] (m n : ℕ) :
    LieSuperalgebra F (evenHeisenbergGrading F m n) where
  bracket := evenHeisenbergBracket F m n
  bracket_mem_grading {i j u v} hu hv := by
    rw [evenHeisenbergGrading_def] at hu hv ⊢
    rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
    · rw [zero_add, mem_prodGrading_zero_iff]; simp [evenHeisenbergBracket, LinearMap.mk₂_apply]
    · have hu2 : u.2 = 0 := (mem_prodGrading_zero_iff F _ _).mp hu
      have hv1 : v.1 = 0 := (mem_prodGrading_one_iff F _ _).mp hv
      have hv1a : v.1.1 = 0 := congrArg Prod.fst hv1
      have hv1b : v.1.2.1 = 0 := congrArg (fun p ↦ p.2.1) hv1
      rw [zero_add, mem_prodGrading_one_iff]
      simp [evenHeisenbergBracket, hu2, hv1a, hv1b]
    · have hu1 : u.1 = 0 := (mem_prodGrading_one_iff F _ _).mp hu
      have hv2 : v.2 = 0 := (mem_prodGrading_zero_iff F _ _).mp hv
      have hu1a : u.1.1 = 0 := congrArg Prod.fst hu1
      have hu1b : u.1.2.1 = 0 := congrArg (fun p ↦ p.2.1) hu1
      rw [add_zero, mem_prodGrading_one_iff]
      simp [evenHeisenbergBracket, hu1a, hu1b, hv2]
    · rw [show (1 : ZMod 2) + 1 = 0 by decide, mem_prodGrading_zero_iff]
      simp [evenHeisenbergBracket, LinearMap.mk₂_apply]
  bracket_skew {i j u v} hu hv := by
    rw [evenHeisenbergGrading_def] at hu hv
    rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
    · have hu2 : u.2 = 0 := (mem_prodGrading_zero_iff F _ _).mp hu
      have hv2 : v.2 = 0 := (mem_prodGrading_zero_iff F _ _).mp hv
      rw [koszulSign_zero_left, one_smul]
      refine Prod.ext (Prod.ext (by simp [evenHeisenbergBracket])
        (Prod.ext (by simp [evenHeisenbergBracket]) ?_)) (by simp [evenHeisenbergBracket])
      simp only [evenHeisenbergBracket, LinearMap.mk₂_apply, hu2, hv2, Pi.zero_apply, mul_zero,
        Prod.neg_mk, Finset.sum_const_zero, add_zero]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    · have hu2 : u.2 = 0 := (mem_prodGrading_zero_iff F _ _).mp hu
      have hv1 : v.1 = 0 := (mem_prodGrading_one_iff F _ _).mp hv
      have hv1a : v.1.1 = 0 := congrArg Prod.fst hv1
      have hv1b : v.1.2.1 = 0 := congrArg (fun p ↦ p.2.1) hv1
      simp [evenHeisenbergBracket, hu2, hv1a, hv1b]
    · have hu1 : u.1 = 0 := (mem_prodGrading_one_iff F _ _).mp hu
      have hv2 : v.2 = 0 := (mem_prodGrading_zero_iff F _ _).mp hv
      have hu1a : u.1.1 = 0 := congrArg Prod.fst hu1
      have hu1b : u.1.2.1 = 0 := congrArg (fun p ↦ p.2.1) hu1
      simp [evenHeisenbergBracket, hu1a, hu1b, hv2]
    · have hu1 : u.1 = 0 := (mem_prodGrading_one_iff F _ _).mp hu
      have hv1 : v.1 = 0 := (mem_prodGrading_one_iff F _ _).mp hv
      have hu1a : u.1.1 = 0 := congrArg Prod.fst hu1
      have hu1b : u.1.2.1 = 0 := congrArg (fun p ↦ p.2.1) hu1
      have hv1a : v.1.1 = 0 := congrArg Prod.fst hv1
      have hv1b : v.1.2.1 = 0 := congrArg (fun p ↦ p.2.1) hv1
      rw [koszulSign_one_one, Units.neg_smul, one_smul, neg_neg]
      refine Prod.ext (Prod.ext (by simp [evenHeisenbergBracket])
        (Prod.ext (by simp [evenHeisenbergBracket]) ?_)) (by simp [evenHeisenbergBracket])
      simp only [evenHeisenbergBracket, LinearMap.mk₂_apply, hu1a, hu1b, hv1a, hv1b,
        Pi.zero_apply, zero_mul, sub_self, Finset.sum_const_zero, zero_add]
      refine Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  bracket_jacobi {_ _ _ _} _ _ _ := by
    simp [evenHeisenbergBracket]

/-- Evaluation of the superbracket on `evenHeisenbergModel F m n`. -/
@[simp, grind =] theorem evenHeisenbergModel_bracket_apply (F : Type*) [CommRing F] (m n : ℕ)
    (u v : ((Fin m → F) × (Fin m → F) × F) × (Fin n → F)) :
    (evenHeisenbergModel F m n).bracket u v =
      (((0, 0,
        (∑ i : Fin m, (u.1.1 i * v.1.2.1 i - u.1.2.1 i * v.1.1 i)) +
          ∑ j : Fin n, u.2 j * v.2 j)), 0) := by rfl

/-- The even part of `evenHeisenbergGrading F m n` has `F`-dimension `2 * m + 1`. -/
theorem finrank_evenHeisenbergGrading_zero (F : Type*) [Field F] (m n : ℕ) :
    _root_.Module.finrank F ↥(evenHeisenbergGrading F m n 0) = 2 * m + 1 := by
  rw [evenHeisenbergGrading_def,
    (prodGradingZeroEquiv F ((Fin m → F) × (Fin m → F) × F) (Fin n → F)).finrank_eq,
    _root_.Module.finrank_prod, _root_.Module.finrank_prod, _root_.Module.finrank_fin_fun,
      _root_.Module.finrank_self]
  omega

/-- The odd part of `evenHeisenbergGrading F m n` has `F`-dimension `n`. -/
theorem finrank_evenHeisenbergGrading_one (F : Type*) [Field F] (m n : ℕ) :
    _root_.Module.finrank F ↥(evenHeisenbergGrading F m n 1) = n := by
  rw [evenHeisenbergGrading_def,
    (prodGradingOneEquiv F ((Fin m → F) × (Fin m → F) × F) (Fin n → F)).finrank_eq,
    _root_.Module.finrank_fin_fun]

/-- When `m + n ≥ 1`, `evenHeisenbergModel F m n` is an even-center Heisenberg Lie superalgebra. -/
theorem isEvenCenterHeisenberg_evenHeisenbergModel (F : Type*) [Field F]
    {m n : ℕ} (hmn : 1 ≤ m + n) :
    let _ := evenHeisenbergModel F m n
    IsEvenCenterHeisenberg (evenHeisenbergGrading F m n) := by
  let _ := evenHeisenbergModel F m n
  let c : ((Fin m → F) × (Fin m → F) × F) × (Fin n → F) := (((0, 0, 1)), 0)
  have hc_ne : c ≠ 0 := by
    intro h
    exact one_ne_zero (congrArg (fun p ↦ p.1.2.2) h)
  have hc_mem_der : c ∈ derivedSubmodule (evenHeisenbergGrading F m n) := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · have hn : 0 < n := by omega
      let i0 : Fin n := ⟨0, hn⟩
      let y : ((Fin 0 → F) × (Fin 0 → F) × F) × (Fin n → F) := (0, Pi.single i0 1)
      have hbr : (evenHeisenbergModel F 0 n).bracket y y = c := by
        rw [evenHeisenbergModel_bracket_apply]
        refine Prod.ext (Prod.ext (by simp [c]) (Prod.ext (by simp [c]) ?_)) (by simp [c])
        simp [y, c, i0, Pi.single_apply]
      rw [← hbr]
      exact bracket_mem_derivedSubmodule _ y y
    · let i0 : Fin m := ⟨0, hm⟩
      let x : ((Fin m → F) × (Fin m → F) × F) × (Fin n → F) := (((Pi.single i0 1, 0, 0)), 0)
      let y : ((Fin m → F) × (Fin m → F) × F) × (Fin n → F) := (((0, Pi.single i0 1, 0)), 0)
      have hbr : (evenHeisenbergModel F m n).bracket x y = c := by
        rw [evenHeisenbergModel_bracket_apply]
        refine Prod.ext (Prod.ext (by simp [c]) (Prod.ext (by simp [c]) ?_)) (by simp [c])
        simp [x, y, c, i0, Pi.single_apply]
      rw [← hbr]
      exact bracket_mem_derivedSubmodule _ x y
  have hder_eq : derivedSubmodule (evenHeisenbergGrading F m n) = F ∙ c := by
    refine le_antisymm ((derivedSubmodule_le_iff _).mpr fun u v ↦ ?_)
      ((Submodule.span_singleton_le_iff_mem c _).mpr hc_mem_der)
    rw [Submodule.mem_span_singleton]
    refine ⟨(∑ i : Fin m, (u.1.1 i * v.1.2.1 i - u.1.2.1 i * v.1.1 i)) +
      ∑ j : Fin n, u.2 j * v.2 j, ?_⟩
    refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ ?_)) ?_ <;> simp [c]
  have hcen_eq : centerSubmodule (evenHeisenbergGrading F m n) = F ∙ c := by
    refine le_antisymm (fun u hu ↦ ?_) ((Submodule.span_singleton_le_iff_mem c _).mpr ?_)
    · rw [mem_centerSubmodule_iff] at hu
      have hx1 : u.1.1 = 0 := by
        ext i
        have h := congrArg (fun p ↦ p.1.2.2) (hu (((0, Pi.single i 1, 0)), 0))
        simpa [Pi.single_apply] using h
      have hx2 : u.1.2.1 = 0 := by
        ext i
        have h := congrArg (fun p ↦ p.1.2.2) (hu (((Pi.single i 1, 0, 0)), 0))
        simpa [Pi.single_apply] using h
      have hy : u.2 = 0 := by
        ext j
        have h := congrArg (fun p ↦ p.1.2.2) (hu (0, Pi.single j 1))
        simpa [Pi.single_apply] using h
      rw [Submodule.mem_span_singleton]
      refine ⟨u.1.2.2, ?_⟩
      refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ ?_)) ?_ <;> simp [c, hx1, hx2, hy]
    · rw [mem_centerSubmodule_iff]
      intro v
      simp [c]
  have hfinZ : _root_.Module.finrank F ↥(centerSubmodule (evenHeisenbergGrading F m n)) = 1 := by
    rw [hcen_eq, finrank_span_singleton hc_ne]
  have hle0 : centerSubmodule (evenHeisenbergGrading F m n) ≤ evenHeisenbergGrading F m n 0 := by
    rw [hcen_eq, Submodule.span_singleton_le_iff_mem, evenHeisenbergGrading_def,
      mem_prodGrading_zero_iff]
  refine ⟨⟨hcen_eq.trans hder_eq.symm, hfinZ⟩, ?_⟩
  rw [inf_of_le_right hle0, hfinZ]

/-- Canonical `ZMod 2`-grading on the odd-center Heisenberg model `H_m` with even space `Fin m → F`
and odd space `(Fin m → F) × F`. -/
@[expose] def oddHeisenbergGrading (F : Type*) [CommRing F] (m : ℕ) :
    ZMod 2 → Submodule F ((Fin m → F) × ((Fin m → F) × F)) :=
  Superalgebra.prodGrading F (Fin m → F) ((Fin m → F) × F)

/-- Definitional unfolding of `oddHeisenbergGrading F m`. -/
theorem oddHeisenbergGrading_def (F : Type*) [CommRing F] (m : ℕ) :
    oddHeisenbergGrading F m = Superalgebra.prodGrading F (Fin m → F) ((Fin m → F) × F) := rfl

instance instDecompositionOddHeisenbergGrading (F : Type*) [CommRing F] (m : ℕ) :
    DirectSum.Decomposition (oddHeisenbergGrading F m) :=
  Superalgebra.instDecompositionProdGrading F (Fin m → F) ((Fin m → F) × F)

private def oddHeisenbergBracket (F : Type*) [CommRing F] (m : ℕ) :
    ((Fin m → F) × ((Fin m → F) × F)) →ₗ[F]
    ((Fin m → F) × ((Fin m → F) × F)) →ₗ[F]
    ((Fin m → F) × ((Fin m → F) × F)) :=
  LinearMap.mk₂ F
    (fun u v ↦ (0, (0, ∑ j : Fin m, (u.1 j * v.2.1 j - v.1 j * u.2.1 j))))
    (fun u₁ u₂ v ↦ Prod.ext (by simp) (Prod.ext (by simp) <| by
      change (∑ j : Fin m, ((u₁.1 j + u₂.1 j) * v.2.1 j - v.1 j * (u₁.2.1 j + u₂.2.1 j))) =
        (∑ j : Fin m, (u₁.1 j * v.2.1 j - v.1 j * u₁.2.1 j)) +
          ∑ j : Fin m, (u₂.1 j * v.2.1 j - v.1 j * u₂.2.1 j)
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun _ _ ↦ by ring))
    (fun r u v ↦ Prod.ext (by simp) (Prod.ext (by simp) <| by
      change (∑ j : Fin m, ((r * u.1 j) * v.2.1 j - v.1 j * (r * u.2.1 j))) =
        r * ∑ j : Fin m, (u.1 j * v.2.1 j - v.1 j * u.2.1 j)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun _ _ ↦ by ring))
    (fun u v₁ v₂ ↦ Prod.ext (by simp) (Prod.ext (by simp) <| by
      change (∑ j : Fin m, (u.1 j * (v₁.2.1 j + v₂.2.1 j) - (v₁.1 j + v₂.1 j) * u.2.1 j)) =
        (∑ j : Fin m, (u.1 j * v₁.2.1 j - v₁.1 j * u.2.1 j)) +
          ∑ j : Fin m, (u.1 j * v₂.2.1 j - v₂.1 j * u.2.1 j)
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun _ _ ↦ by ring))
    (fun r u v ↦ Prod.ext (by simp) (Prod.ext (by simp) <| by
      change (∑ j : Fin m, (u.1 j * (r * v.2.1 j) - (r * v.1 j) * u.2.1 j)) =
        r * ∑ j : Fin m, (u.1 j * v.2.1 j - v.1 j * u.2.1 j)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun _ _ ↦ by ring))

/-- The canonical odd-center Heisenberg Lie superalgebra `H_m` over `F`. -/
@[instance_reducible] def oddHeisenbergModel (F : Type*) [CommRing F] (m : ℕ) :
    LieSuperalgebra F (oddHeisenbergGrading F m) where
  bracket := oddHeisenbergBracket F m
  bracket_mem_grading {i j u v} hu hv := by
    rw [oddHeisenbergGrading_def] at hu hv ⊢
    rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
    · have hu2 : u.2 = 0 := (mem_prodGrading_zero_iff F _ _).mp hu
      have hv2 : v.2 = 0 := (mem_prodGrading_zero_iff F _ _).mp hv
      have hu2a : u.2.1 = 0 := congrArg Prod.fst hu2
      have hv2a : v.2.1 = 0 := congrArg Prod.fst hv2
      rw [zero_add, mem_prodGrading_zero_iff]
      simp [oddHeisenbergBracket, hu2a, hv2a]
    · rw [zero_add, mem_prodGrading_one_iff]; simp [oddHeisenbergBracket]
    · rw [add_zero, mem_prodGrading_one_iff]; simp [oddHeisenbergBracket]
    · have hu1 : u.1 = 0 := (mem_prodGrading_one_iff F _ _).mp hu
      have hv1 : v.1 = 0 := (mem_prodGrading_one_iff F _ _).mp hv
      rw [show (1 : ZMod 2) + 1 = 0 by decide, mem_prodGrading_zero_iff]
      simp [oddHeisenbergBracket, hu1, hv1]
  bracket_skew {i j u v} hu hv := by
    rw [oddHeisenbergGrading_def] at hu hv
    rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
    · have hu2 : u.2 = 0 := (mem_prodGrading_zero_iff F _ _).mp hu
      have hv2 : v.2 = 0 := (mem_prodGrading_zero_iff F _ _).mp hv
      have hu2a : u.2.1 = 0 := congrArg Prod.fst hu2
      have hv2a : v.2.1 = 0 := congrArg Prod.fst hv2
      simp [oddHeisenbergBracket, hu2a, hv2a]
    · rw [koszulSign_zero_left, one_smul]
      refine Prod.ext (by simp [oddHeisenbergBracket])
        (Prod.ext (by simp [oddHeisenbergBracket]) ?_)
      simp only [oddHeisenbergBracket, LinearMap.mk₂_apply, Prod.neg_mk, neg_zero]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    · rw [koszulSign_zero_right, one_smul]
      refine Prod.ext (by simp [oddHeisenbergBracket])
        (Prod.ext (by simp [oddHeisenbergBracket]) ?_)
      simp only [oddHeisenbergBracket, LinearMap.mk₂_apply, Prod.neg_mk, neg_zero]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    · have hu1 : u.1 = 0 := (mem_prodGrading_one_iff F _ _).mp hu
      have hv1 : v.1 = 0 := (mem_prodGrading_one_iff F _ _).mp hv
      simp [oddHeisenbergBracket, hu1, hv1]
  bracket_jacobi {_ _ _ _} _ _ _ := by
    simp [oddHeisenbergBracket]

/-- Evaluation of the superbracket on `oddHeisenbergModel F m`. -/
@[simp, grind =] theorem oddHeisenbergModel_bracket_apply (F : Type*) [CommRing F] (m : ℕ)
    (u v : (Fin m → F) × ((Fin m → F) × F)) :
    (oddHeisenbergModel F m).bracket u v =
      (0, (0, ∑ j : Fin m, (u.1 j * v.2.1 j - v.1 j * u.2.1 j))) := by rfl

/-- The even part of `oddHeisenbergGrading F m` has `F`-dimension `m`. -/
theorem finrank_oddHeisenbergGrading_zero (F : Type*) [Field F] (m : ℕ) :
    _root_.Module.finrank F ↥(oddHeisenbergGrading F m 0) = m := by
  rw [oddHeisenbergGrading_def,
    (prodGradingZeroEquiv F (Fin m → F) ((Fin m → F) × F)).finrank_eq,
    _root_.Module.finrank_fin_fun]

/-- The odd part of `oddHeisenbergGrading F m` has `F`-dimension `m + 1`. -/
theorem finrank_oddHeisenbergGrading_one (F : Type*) [Field F] (m : ℕ) :
    _root_.Module.finrank F ↥(oddHeisenbergGrading F m 1) = m + 1 := by
  rw [oddHeisenbergGrading_def,
    (prodGradingOneEquiv F (Fin m → F) ((Fin m → F) × F)).finrank_eq,
    _root_.Module.finrank_prod, _root_.Module.finrank_fin_fun, _root_.Module.finrank_self]

/-- When `m ≥ 1`, `oddHeisenbergModel F m` is an odd-center Heisenberg Lie superalgebra. -/
theorem isOddCenterHeisenberg_oddHeisenbergModel (F : Type*) [Field F]
    {m : ℕ} (hm : 1 ≤ m) :
    let _ := oddHeisenbergModel F m
    IsOddCenterHeisenberg (oddHeisenbergGrading F m) := by
  let _ := oddHeisenbergModel F m
  let c : (Fin m → F) × ((Fin m → F) × F) := (0, (0, 1))
  have hc_ne : c ≠ 0 := fun h ↦ one_ne_zero (congrArg (fun p ↦ p.2.2) h)
  have hm0 : 0 < m := by omega
  let i0 : Fin m := ⟨0, hm0⟩
  have hc_mem_der : c ∈ derivedSubmodule (oddHeisenbergGrading F m) := by
    let x : (Fin m → F) × ((Fin m → F) × F) := (Pi.single i0 1, 0)
    let y : (Fin m → F) × ((Fin m → F) × F) := (0, (Pi.single i0 1, 0))
    have hbr : (oddHeisenbergModel F m).bracket x y = c := by
      rw [oddHeisenbergModel_bracket_apply]
      refine Prod.ext (by simp [c]) (Prod.ext (by simp [c]) ?_)
      simp [x, y, c, i0, Pi.single_apply]
    rw [← hbr]
    exact bracket_mem_derivedSubmodule _ x y
  have hder_eq : derivedSubmodule (oddHeisenbergGrading F m) = F ∙ c := by
    refine le_antisymm ((derivedSubmodule_le_iff _).mpr fun u v ↦ ?_)
      ((Submodule.span_singleton_le_iff_mem c _).mpr hc_mem_der)
    rw [Submodule.mem_span_singleton]
    refine ⟨∑ j : Fin m, (u.1 j * v.2.1 j - v.1 j * u.2.1 j), ?_⟩
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [c]
  have hcen_eq : centerSubmodule (oddHeisenbergGrading F m) = F ∙ c := by
    refine le_antisymm (fun u hu ↦ ?_) ((Submodule.span_singleton_le_iff_mem c _).mpr ?_)
    · rw [mem_centerSubmodule_iff] at hu
      have hx : u.1 = 0 := by
        ext j
        have h := congrArg (fun p ↦ p.2.2) (hu (0, (Pi.single j 1, 0)))
        simpa [Pi.single_apply] using h
      have hy : u.2.1 = 0 := by
        ext j
        have h := congrArg (fun p ↦ p.2.2) (hu (Pi.single j 1, 0))
        simpa [Pi.single_apply] using h
      rw [Submodule.mem_span_singleton]
      refine ⟨u.2.2, ?_⟩
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [c, hx, hy]
    · rw [mem_centerSubmodule_iff]
      intro v
      simp [c]
  have hfinZ : _root_.Module.finrank F ↥(centerSubmodule (oddHeisenbergGrading F m)) = 1 := by
    rw [hcen_eq, finrank_span_singleton hc_ne]
  have hle1 : centerSubmodule (oddHeisenbergGrading F m) ≤ oddHeisenbergGrading F m 1 := by
    rw [hcen_eq, Submodule.span_singleton_le_iff_mem, oddHeisenbergGrading_def,
      mem_prodGrading_one_iff]
  refine ⟨⟨hcen_eq.trans hder_eq.symm, hfinZ⟩, ?_⟩
  rw [inf_of_le_right hle1, hfinZ]

end CanonicalModels

private lemma bracket_eq_zero_of_mem_center_left {F L : Type*} [Field F] [AddCommGroup L]
    [_root_.Module F L] (ℒ : ZMod 2 → Submodule F L) [DirectSum.Decomposition ℒ]
    [LieSuperalgebra F ℒ]
    {x : L} (hx : x ∈ centerSubmodule ℒ) (y : L) : bracket ℒ x y = 0 :=
  (mem_centerSubmodule_iff ℒ).mp hx y

private lemma bracket_eq_zero_of_mem_center_right {F L : Type*} [Field F] [AddCommGroup L]
    [_root_.Module F L] (ℒ : ZMod 2 → Submodule F L) [DirectSum.Decomposition ℒ]
    [LieSuperalgebra F ℒ]
    (x : L) {y : L} (hy : y ∈ centerSubmodule ℒ) : bracket ℒ x y = 0 := by
  have hhom : ∀ {i j : ZMod 2} {a b : L},
      a ∈ ℒ i → b ∈ ℒ j → b ∈ centerSubmodule ℒ → bracket ℒ a b = 0 :=
    fun {i j a b} ha hb hbZ ↦ by
      rw [bracket_skew ha hb, (mem_centerSubmodule_iff ℒ).mp hbZ a, smul_zero, neg_zero]
  rw [← proj_zero_add_proj_one ℒ x, ← proj_zero_add_proj_one ℒ y]
  simp only [map_add, LinearMap.add_apply]
  rw [hhom (proj_mem ℒ 0 x) (proj_mem ℒ 0 y) (isGradedSubmodule_centerSubmodule ℒ 0 y hy),
      hhom (proj_mem ℒ 0 x) (proj_mem ℒ 1 y) (isGradedSubmodule_centerSubmodule ℒ 1 y hy),
      hhom (proj_mem ℒ 1 x) (proj_mem ℒ 0 y) (isGradedSubmodule_centerSubmodule ℒ 0 y hy),
      hhom (proj_mem ℒ 1 x) (proj_mem ℒ 1 y) (isGradedSubmodule_centerSubmodule ℒ 1 y hy)]
  simp

/-! ### Classification of finite-dimensional Heisenberg Lie superalgebras -/

section Classification

private noncomputable def isoOfGradedEquiv
    {F L₁ L₂ : Type*} [Field F] [AddCommGroup L₁] [_root_.Module F L₁] [AddCommGroup L₂]
      [_root_.Module F L₂]
    (ℒ₁ : ZMod 2 → Submodule F L₁) (ℒ₂ : ZMod 2 → Submodule F L₂)
    [DirectSum.Decomposition ℒ₁] [DirectSum.Decomposition ℒ₂]
    [LieSuperalgebra F ℒ₁] [LieSuperalgebra F ℒ₂]
    (e₀ : ↥(ℒ₁ 0) ≃ₗ[F] ↥(ℒ₂ 0)) (e₁ : ↥(ℒ₁ 1) ≃ₗ[F] ↥(ℒ₂ 1))
    (hbr00 : ∀ x y : ↥(ℒ₁ 0),
      (e₀ ⟨bracket ℒ₁ (x : L₁) (y : L₁), by
        simpa only [zero_add] using bracket_mem_grading x.property y.property⟩ : L₂) =
      bracket ℒ₂ (e₀ x : L₂) (e₀ y : L₂))
    (hbr01 : ∀ (x : ↥(ℒ₁ 0)) (y : ↥(ℒ₁ 1)),
      (e₁ ⟨bracket ℒ₁ (x : L₁) (y : L₁), by
        simpa only [zero_add] using bracket_mem_grading x.property y.property⟩ : L₂) =
      bracket ℒ₂ (e₀ x : L₂) (e₁ y : L₂))
    (hbr10 : ∀ (x : ↥(ℒ₁ 1)) (y : ↥(ℒ₁ 0)),
      (e₁ ⟨bracket ℒ₁ (x : L₁) (y : L₁), by
        simpa only [add_zero] using bracket_mem_grading x.property y.property⟩ : L₂) =
      bracket ℒ₂ (e₁ x : L₂) (e₀ y : L₂))
    (hbr11 : ∀ x y : ↥(ℒ₁ 1),
      (e₀ ⟨bracket ℒ₁ (x : L₁) (y : L₁), by
        have h11 : (1 : ZMod 2) + 1 = 0 := by decide
        simpa only [h11] using bracket_mem_grading x.property y.property⟩ : L₂) =
      bracket ℒ₂ (e₁ x : L₂) (e₁ y : L₂)) :
    Equiv F ℒ₁ ℒ₂ := by
  let p₁0 : L₁ →ₗ[F] ↥(ℒ₁ 0) := (proj ℒ₁ 0).codRestrict (ℒ₁ 0) (proj_mem ℒ₁ 0)
  let p₁1 : L₁ →ₗ[F] ↥(ℒ₁ 1) := (proj ℒ₁ 1).codRestrict (ℒ₁ 1) (proj_mem ℒ₁ 1)
  let p₂0 : L₂ →ₗ[F] ↥(ℒ₂ 0) := (proj ℒ₂ 0).codRestrict (ℒ₂ 0) (proj_mem ℒ₂ 0)
  let p₂1 : L₂ →ₗ[F] ↥(ℒ₂ 1) := (proj ℒ₂ 1).codRestrict (ℒ₂ 1) (proj_mem ℒ₂ 1)
  let φ : L₁ →ₗ[F] L₂ :=
    (ℒ₂ 0).subtype.comp (e₀.toLinearMap.comp p₁0) +
      (ℒ₂ 1).subtype.comp (e₁.toLinearMap.comp p₁1)
  let ψ : L₂ →ₗ[F] L₁ :=
    (ℒ₁ 0).subtype.comp (e₀.symm.toLinearMap.comp p₂0) +
      (ℒ₁ 1).subtype.comp (e₁.symm.toLinearMap.comp p₂1)
  have hφ0 : ∀ x : ↥(ℒ₁ 0), φ (x : L₁) = (e₀ x : L₂) := by
    intro x
    have h0 : p₁0 (x : L₁) = x := Subtype.ext (proj_of_mem_same ℒ₁ x.property)
    have h1 : p₁1 (x : L₁) = 0 :=
      Subtype.ext (proj_of_mem_ne ℒ₁ x.property (by decide : (0 : ZMod 2) ≠ 1))
    dsimp only [φ, LinearMap.add_apply, LinearMap.comp_apply, Submodule.coe_subtype]
    rw [h0, h1, map_zero, ZeroMemClass.coe_zero, add_zero, LinearEquiv.coe_toLinearMap]
  have hφ1 : ∀ y : ↥(ℒ₁ 1), φ (y : L₁) = (e₁ y : L₂) := by
    intro y
    have h0 : p₁0 (y : L₁) = 0 :=
      Subtype.ext (proj_of_mem_ne ℒ₁ y.property (by decide : (1 : ZMod 2) ≠ 0))
    have h1 : p₁1 (y : L₁) = y := Subtype.ext (proj_of_mem_same ℒ₁ y.property)
    dsimp only [φ, LinearMap.add_apply, LinearMap.comp_apply, Submodule.coe_subtype]
    rw [h0, h1, map_zero, ZeroMemClass.coe_zero, zero_add, LinearEquiv.coe_toLinearMap]
  have hψ0 : ∀ x : ↥(ℒ₂ 0), ψ (x : L₂) = (e₀.symm x : L₁) := by
    intro x
    have h0 : p₂0 (x : L₂) = x := Subtype.ext (proj_of_mem_same ℒ₂ x.property)
    have h1 : p₂1 (x : L₂) = 0 :=
      Subtype.ext (proj_of_mem_ne ℒ₂ x.property (by decide : (0 : ZMod 2) ≠ 1))
    dsimp only [ψ, LinearMap.add_apply, LinearMap.comp_apply, Submodule.coe_subtype]
    rw [h0, h1, map_zero, ZeroMemClass.coe_zero, add_zero, LinearEquiv.coe_toLinearMap]
  have hψ1 : ∀ y : ↥(ℒ₂ 1), ψ (y : L₂) = (e₁.symm y : L₁) := by
    intro y
    have h0 : p₂0 (y : L₂) = 0 :=
      Subtype.ext (proj_of_mem_ne ℒ₂ y.property (by decide : (1 : ZMod 2) ≠ 0))
    have h1 : p₂1 (y : L₂) = y := Subtype.ext (proj_of_mem_same ℒ₂ y.property)
    dsimp only [ψ, LinearMap.add_apply, LinearMap.comp_apply, Submodule.coe_subtype]
    rw [h0, h1, map_zero, ZeroMemClass.coe_zero, zero_add, LinearEquiv.coe_toLinearMap]
  refine
    { toFun := φ
      invFun := ψ
      left_inv := fun x ↦ by
        rw [← proj_zero_add_proj_one ℒ₁ x, map_add, map_add]
        exact congrArg₂ (· + ·)
          (by rw [hφ0 ⟨proj ℒ₁ 0 x, proj_mem ℒ₁ 0 x⟩, hψ0 (e₀ _), e₀.symm_apply_apply])
          (by rw [hφ1 ⟨proj ℒ₁ 1 x, proj_mem ℒ₁ 1 x⟩, hψ1 (e₁ _), e₁.symm_apply_apply])
      right_inv := fun y ↦ by
        rw [← proj_zero_add_proj_one ℒ₂ y, map_add, map_add]
        exact congrArg₂ (· + ·)
          (by rw [hψ0 ⟨proj ℒ₂ 0 y, proj_mem ℒ₂ 0 y⟩, hφ0 (e₀.symm _), e₀.apply_symm_apply])
          (by rw [hψ1 ⟨proj ℒ₂ 1 y, proj_mem ℒ₂ 1 y⟩, hφ1 (e₁.symm _), e₁.apply_symm_apply])
      map_add' := φ.map_add'
      map_smul' := φ.map_smul'
      map_mem' := fun i x hx ↦ by
        change φ x ∈ ℒ₂ i
        rcases eq_zero_or_eq_one i with rfl | rfl
        · rw [hφ0 ⟨x, hx⟩]; exact (e₀ ⟨x, hx⟩).property
        · rw [hφ1 ⟨x, hx⟩]; exact (e₁ ⟨x, hx⟩).property
      map_bracket' := fun x y ↦ by
        have hhom : ∀ {i j : ZMod 2} {a b : L₁}, a ∈ ℒ₁ i → b ∈ ℒ₁ j →
            φ (bracket ℒ₁ a b) = bracket ℒ₂ (φ a) (φ b) := by
          intro i j a b ha hb
          rcases eq_zero_or_eq_one i with rfl | rfl <;>
            rcases eq_zero_or_eq_one j with rfl | rfl
          · rw [hφ0 ⟨a, ha⟩, hφ0 ⟨b, hb⟩, ← hbr00 ⟨a, ha⟩ ⟨b, hb⟩]
            exact hφ0 ⟨bracket ℒ₁ a b, by simpa only [zero_add] using bracket_mem_grading ha hb⟩
          · rw [hφ0 ⟨a, ha⟩, hφ1 ⟨b, hb⟩, ← hbr01 ⟨a, ha⟩ ⟨b, hb⟩]
            exact hφ1 ⟨bracket ℒ₁ a b, by simpa only [zero_add] using bracket_mem_grading ha hb⟩
          · rw [hφ1 ⟨a, ha⟩, hφ0 ⟨b, hb⟩, ← hbr10 ⟨a, ha⟩ ⟨b, hb⟩]
            exact hφ1 ⟨bracket ℒ₁ a b, by simpa only [add_zero] using bracket_mem_grading ha hb⟩
          · rw [hφ1 ⟨a, ha⟩, hφ1 ⟨b, hb⟩, ← hbr11 ⟨a, ha⟩ ⟨b, hb⟩]
            have h11 : (1 : ZMod 2) + 1 = 0 := by decide
            exact hφ0 ⟨bracket ℒ₁ a b, by simpa only [h11] using bracket_mem_grading ha hb⟩
        rw [← proj_zero_add_proj_one ℒ₁ x, ← proj_zero_add_proj_one ℒ₁ y]
        simp only [map_add, LinearMap.add_apply]
        rw [hhom (proj_mem ℒ₁ 0 x) (proj_mem ℒ₁ 0 y),
            hhom (proj_mem ℒ₁ 0 x) (proj_mem ℒ₁ 1 y),
            hhom (proj_mem ℒ₁ 1 x) (proj_mem ℒ₁ 0 y),
            hhom (proj_mem ℒ₁ 1 x) (proj_mem ℒ₁ 1 y)] }

private noncomputable def spanSingletonEquiv (F : Type*) {L : Type*} [Field F] [AddCommGroup L]
    [_root_.Module F L] {c : L} (hc : c ≠ 0) : F ≃ₗ[F] ↥(F ∙ c) :=
  LinearEquiv.ofBijective
    (LinearMap.codRestrict (F ∙ c) (LinearMap.toSpanSingleton F L c)
      (fun r ↦ Submodule.mem_span_singleton.mpr ⟨r, rfl⟩))
    ⟨fun r s hrs ↦ by
      have hval : r • c = s • c := congrArg Subtype.val hrs
      have hsub : (r - s) • c = 0 := by rw [sub_smul, hval, sub_self]
      exact (smul_eq_zero.mp hsub).elim sub_eq_zero.mp (fun hc0 ↦ absurd hc0 hc),
     fun ⟨_, hx⟩ ↦ let ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hx; ⟨r, Subtype.ext hr⟩⟩

private noncomputable def coordOnSpanSingleton (F : Type*) {L : Type*} [Field F] [AddCommGroup L]
    [_root_.Module F L] {c : L} (hc : c ≠ 0) : L →ₗ[F] F := by
  classical
  let K := Classical.choose (Submodule.exists_isCompl (F ∙ c))
  have hK : IsCompl (F ∙ c) K := Classical.choose_spec (Submodule.exists_isCompl (F ∙ c))
  exact ((spanSingletonEquiv F hc).symm.toLinearMap).comp (Submodule.projectionOnto (F ∙ c) K hK)

private lemma coordOnSpanSingleton_apply_smul (F : Type*) {L : Type*} [Field F] [AddCommGroup L]
    [_root_.Module F L] {c : L} (hc : c ≠ 0) (r : F) : coordOnSpanSingleton F hc (r • c) = r := by
  classical
  let K := Classical.choose (Submodule.exists_isCompl (F ∙ c))
  have hK : IsCompl (F ∙ c) K := Classical.choose_spec (Submodule.exists_isCompl (F ∙ c))
  change (spanSingletonEquiv F hc).symm (Submodule.projectionOnto (F ∙ c) K hK (r • c)) = r
  have hmem : r • c ∈ F ∙ c := Submodule.mem_span_singleton.mpr ⟨r, rfl⟩
  rw [Submodule.projectionOnto_apply_left hK ⟨r • c, hmem⟩]
  exact (spanSingletonEquiv F hc).symm_apply_apply r

private lemma coordOnSpanSingleton_smul_eq (F : Type*) {L : Type*} [Field F] [AddCommGroup L]
    [_root_.Module F L] {c z : L} (hc : c ≠ 0) (hz : z ∈ F ∙ c) :
    (coordOnSpanSingleton F hc z) • c = z := by
  rcases Submodule.mem_span_singleton.mp hz with ⟨r, rfl⟩
  rw [coordOnSpanSingleton_apply_smul]

/-- **Classification of Odd-Center Heisenberg Lie Superalgebras**: every finite-dimensional
odd-center Heisenberg Lie superalgebra `(L, ℒ)` over a field `F` is isomorphic to
`oddHeisenbergModel F m`, where `m = Module.finrank F (ℒ 0) ≥ 1` and
`Module.finrank F (ℒ 1) = m + 1`. -/
theorem exists_iso_oddHeisenbergModel {F L : Type*} [Field F]
    [AddCommGroup L] [_root_.Module F L] [FiniteDimensional F L]
    (ℒ : ZMod 2 → Submodule F L) [DirectSum.Decomposition ℒ] [LieSuperalgebra F ℒ]
    (h : IsOddCenterHeisenberg ℒ) :
    ∃ (m : ℕ), 1 ≤ m ∧ _root_.Module.finrank F (ℒ 0) = m ∧ _root_.Module.finrank F (ℒ 1) = m + 1 ∧
      Nonempty (
        let _ := oddHeisenbergModel F m
        Equiv F ℒ (oddHeisenbergGrading F m)) := by
  classical
  let Z := centerSubmodule ℒ
  have hZ1_eq : ℒ 1 ⊓ Z = Z := Submodule.eq_of_le_of_finrank_eq inf_le_right (h.2.trans h.1.2.symm)
  have hZ_le1 : Z ≤ ℒ 1 := hZ1_eq ▸ inf_le_left
  have hZ0_bot : ℒ 0 ⊓ Z = ⊥ :=
    eq_bot_iff.mpr fun _ hx ↦ (Superalgebra.isCompl ℒ).disjoint.le_bot ⟨hx.1, hZ_le1 hx.2⟩
  obtain ⟨c0, hc0_ne⟩ := _root_.Module.finrank_pos_iff_exists_ne_zero.mp (h.1.2 ▸ Nat.zero_lt_one :
    0 < _root_.Module.finrank F Z)
  let c : L := c0
  have hc_ne : c ≠ 0 := Subtype.coe_ne_coe.mpr hc0_ne
  have hcZ : c ∈ Z := c0.property
  have hc1 : c ∈ ℒ 1 := hZ_le1 hcZ
  have hZ_span : Z = F ∙ c :=
    (Submodule.eq_of_le_of_finrank_eq ((Submodule.span_singleton_le_iff_mem c Z).mpr hcZ)
      ((finrank_span_singleton hc_ne).trans h.1.2.symm)).symm
  let α : L →ₗ[F] F := coordOnSpanSingleton F hc_ne
  have hα_smul : ∀ z ∈ derivedSubmodule ℒ, (α z) • c = z := fun z hz ↦
    coordOnSpanSingleton_smul_eq F hc_ne (by
      have hzZ : z ∈ centerSubmodule ℒ := by rwa [h.1.1]
      rwa [← hZ_span])
  let Z₁ : Submodule F ↥(ℒ 1) := Z.comap (ℒ 1).subtype
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl Z₁
  let β : ↥(ℒ 0) →ₗ[F] ↥W →ₗ[F] F :=
    LinearMap.mk₂ F (fun x w ↦ α (bracket ℒ (x : L) (w.val : L)))
      (fun _ _ _ ↦ by simp [map_add]) (fun _ _ _ ↦ by simp [map_smul])
      (fun _ _ _ ↦ by simp [map_add]) (fun _ _ _ ↦ by simp [map_smul])
  have hβ_inj : Function.Injective β := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro x hx
    rw [LinearMap.mem_ker] at hx
    have hxZ : (x : L) ∈ Z := by
      refine (mem_centerSubmodule_iff ℒ).mpr fun y ↦ ?_
      rw [← proj_zero_add_proj_one ℒ y, map_add]
      have h0 : bracket ℒ (x : L) (proj ℒ 0 y : L) = 0 := by
        have hmem : bracket ℒ (x : L) (proj ℒ 0 y : L) ∈ ℒ 0 ⊓ centerSubmodule ℒ :=
          ⟨show bracket ℒ (x : L) (proj ℒ 0 y : L) ∈ ℒ 0 by
            simpa only [zero_add] using bracket_mem_grading (show (x : L) ∈ ℒ 0 from x.property)
              (proj_mem ℒ 0 y),
           show bracket ℒ (x : L) (proj ℒ 0 y : L) ∈ centerSubmodule ℒ by
            rw [h.1.1]; exact bracket_mem_derivedSubmodule ℒ _ _⟩
        rwa [hZ0_bot, Submodule.mem_bot] at hmem
      have h1 : bracket ℒ (x : L) (proj ℒ 1 y : L) = 0 := by
        have hsum : (⟨proj ℒ 1 y, proj_mem ℒ 1 y⟩ : ↥(ℒ 1)) ∈ Z₁ ⊔ W :=
          hW.sup_eq_top ▸ Submodule.mem_top
        rcases Submodule.mem_sup.mp hsum with ⟨z₁, hz₁, w₁, hw₁, hzw⟩
        have hy1_eq : (proj ℒ 1 y : L) = (z₁ : L) + (w₁ : L) := congrArg Subtype.val hzw.symm
        have hz1Z : (z₁ : L) ∈ centerSubmodule ℒ := hz₁
        rw [hy1_eq, map_add, bracket_eq_zero_of_mem_center_right ℒ (x : L) hz1Z, zero_add]
        have hbw : α (bracket ℒ (x : L) ((⟨w₁, hw₁⟩ : ↥W).val : L)) = 0 := by
          have hxw := DFunLike.congr_fun hx ⟨w₁, hw₁⟩
          simpa only [β, LinearMap.mk₂_apply, LinearMap.zero_apply] using hxw
        rw [← hα_smul _ (bracket_mem_derivedSubmodule ℒ _ _), hbw, zero_smul]
      rw [h0, h1, add_zero]
    have hx0Z : (x : L) ∈ ℒ 0 ⊓ Z := ⟨x.property, hxZ⟩
    rw [hZ0_bot, Submodule.mem_bot] at hx0Z
    exact Subtype.ext hx0Z
  have hβ_flip_inj : Function.Injective β.flip := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro w hw
    rw [LinearMap.mem_ker] at hw
    have hwZ : (w.val : L) ∈ Z := by
      refine (mem_centerSubmodule_iff ℒ).mpr fun y ↦ ?_
      rw [← proj_zero_add_proj_one ℒ y, map_add]
      have h0 : bracket ℒ (w.val : L) (proj ℒ 0 y : L) = 0 := by
        rw [bracket_skew_of_mem_zero_right ℒ (w.val : L) (proj_mem ℒ 0 y)]
        have hbw : α (bracket ℒ (proj ℒ 0 y : L) (w.val : L)) = 0 := by
          have h0w := DFunLike.congr_fun hw ⟨proj ℒ 0 y, proj_mem ℒ 0 y⟩
          simpa only [β, LinearMap.flip_apply, LinearMap.mk₂_apply, LinearMap.zero_apply] using h0w
        rw [← hα_smul _ (bracket_mem_derivedSubmodule ℒ _ _), hbw, zero_smul, neg_zero]
      have h1 : bracket ℒ (w.val : L) (proj ℒ 1 y : L) = 0 := by
        have hmem : bracket ℒ (w.val : L) (proj ℒ 1 y : L) ∈ ℒ 0 ⊓ centerSubmodule ℒ :=
          ⟨show bracket ℒ (w.val : L) (proj ℒ 1 y : L) ∈ ℒ 0 by
            have h11 : (1 : ZMod 2) + 1 = 0 := by decide
            simpa only [h11] using
              bracket_mem_grading (show (w.val : L) ∈ ℒ 1 from w.val.property) (proj_mem ℒ 1 y),
           show bracket ℒ (w.val : L) (proj ℒ 1 y : L) ∈ centerSubmodule ℒ by
            rw [h.1.1]; exact bracket_mem_derivedSubmodule ℒ _ _⟩
        rwa [hZ0_bot, Submodule.mem_bot] at hmem
      rw [h0, h1, add_zero]
    have hw_inf : w.val ∈ Z₁ ⊓ W := ⟨hwZ, w.property⟩
    rw [hW.inf_eq_bot, Submodule.mem_bot] at hw_inf
    exact Subtype.ext hw_inf
  have hle0W : _root_.Module.finrank F ↥(ℒ 0) ≤ _root_.Module.finrank F ↥W := by
    simpa only [Subspace.dual_finrank_eq] using LinearMap.finrank_le_finrank_of_injective hβ_inj
  have hleW0 : _root_.Module.finrank F ↥W ≤ _root_.Module.finrank F ↥(ℒ 0) := by
    simpa only [Subspace.dual_finrank_eq] using
      LinearMap.finrank_le_finrank_of_injective hβ_flip_inj
  have hfin_eq : _root_.Module.finrank F ↥(ℒ 0) = _root_.Module.finrank F ↥W :=
    le_antisymm hle0W hleW0
  let m := _root_.Module.finrank F ↥(ℒ 0)
  let eβ : ↥(ℒ 0) ≃ₗ[F] _root_.Module.Dual F ↥W :=
    LinearEquiv.ofBijective β ⟨hβ_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (hfin_eq.trans (Subspace.dual_finrank_eq).symm)).mp hβ_inj⟩
  let bW : _root_.Module.Basis (Fin m) F ↥W := _root_.Module.finBasisOfFinrankEq F ↥W hfin_eq.symm
  let b₀ : _root_.Module.Basis (Fin m) F ↥(ℒ 0) := bW.dualBasis.map eβ.symm
  have hb_pair : ∀ i j : Fin m, β (b₀ i) (bW j) = if i = j then 1 else 0 := by
    intro i j
    change eβ (eβ.symm (bW.dualBasis i)) (bW j) = _
    rw [eβ.apply_symm_apply, bW.dualBasis_apply_self]
    simp [eq_comm]
  let eZ₁ : ↥Z₁ ≃ₗ[F] F :=
    { toFun := fun z ↦ α (z.val : L)
      invFun := fun r ↦ ⟨⟨r • c, Submodule.smul_mem _ r hc1⟩, Submodule.smul_mem _ r hcZ⟩
      left_inv := fun z ↦ Subtype.ext (Subtype.ext (hα_smul (z.val : L) (by
        have hz_mem : (z.val : L) ∈ centerSubmodule ℒ := z.property
        rwa [h.1.1] at hz_mem)))
      right_inv := fun r ↦ coordOnSpanSingleton_apply_smul F hc_ne r
      map_add' := fun _ _ ↦ map_add α _ _
      map_smul' := fun _ _ ↦ map_smul α _ _ }
  let e₁_src : ↥(ℒ 1) ≃ₗ[F] (Fin m → F) × F :=
    (Submodule.prodEquivOfIsCompl Z₁ W hW).symm.trans
      ((eZ₁.prodCongr bW.equivFun).trans (LinearEquiv.prodComm F F (Fin m → F)))
  have he₁_src_Z : ∀ r : F, e₁_src (eZ₁.symm r).val = (0, r) := by
    intro r
    have hpair : (Submodule.prodEquivOfIsCompl Z₁ W hW) (eZ₁.symm r, 0) = (eZ₁.symm r).val := by
      change (eZ₁.symm r).val + 0 = (eZ₁.symm r).val; exact add_zero _
    dsimp only [e₁_src, LinearEquiv.trans_apply]
    rw [← hpair, LinearEquiv.symm_apply_apply]
    simp
  have he₁_src_symm : ∀ (f : Fin m → F) (r : F),
      e₁_src.symm (f, r) = (eZ₁.symm r).val + (bW.equivFun.symm f).val := by
    intro f r
    dsimp only [e₁_src, LinearEquiv.symm_trans_apply, LinearEquiv.prodComm_apply,
      LinearEquiv.prodCongr_symm, LinearEquiv.prodCongr_apply]
    rfl
  let e₀_dst : ↥(oddHeisenbergGrading F m 0) ≃ₗ[F] (Fin m → F) :=
    prodGradingZeroEquiv F (Fin m → F) ((Fin m → F) × F)
  let e₁_dst : ↥(oddHeisenbergGrading F m 1) ≃ₗ[F] (Fin m → F) × F :=
    prodGradingOneEquiv F (Fin m → F) ((Fin m → F) × F)
  obtain ⟨e₀, he₀_apply⟩ :
      ∃ e₀ : ↥(ℒ 0) ≃ₗ[F] ↥(oddHeisenbergGrading F m 0),
        ∀ x : ↥(ℒ 0), (e₀ x : (Fin m → F) × ((Fin m → F) × F)) = (b₀.equivFun x, 0) :=
    ⟨b₀.equivFun.trans e₀_dst.symm, fun _ ↦ rfl⟩
  obtain ⟨e₁, he₁_Z, he₁_decomp⟩ :
      ∃ e₁ : ↥(ℒ 1) ≃ₗ[F] ↥(oddHeisenbergGrading F m 1),
        (∀ r : F,
          (e₁ (eZ₁.symm r).val : (Fin m → F) × ((Fin m → F) × F)) = (0, (0, r))) ∧
        (∀ y : ↥(ℒ 1),
          y = (eZ₁.symm (e₁ y : (Fin m → F) × ((Fin m → F) × F)).2.2).val +
            (bW.equivFun.symm (e₁ y : (Fin m → F) × ((Fin m → F) × F)).2.1).val) := by
    refine ⟨e₁_src.trans e₁_dst.symm, ?_, ?_⟩
    · intro r
      change (0, e₁_src (eZ₁.symm r).val) = (0, (0, r))
      rw [he₁_src_Z]
    · intro y
      have hsymm := e₁_src.symm_apply_apply y
      have hpair : e₁_src y =
          ((e₁_src.trans e₁_dst.symm y : (Fin m → F) × ((Fin m → F) × F)).2.1,
           (e₁_src.trans e₁_dst.symm y : (Fin m → F) × ((Fin m → F) × F)).2.2) := rfl
      rw [hpair, he₁_src_symm] at hsymm
      exact hsymm.symm
  have hfinZ₁ : _root_.Module.finrank F ↥Z₁ = 1 :=
    eZ₁.finrank_eq.trans (_root_.Module.finrank_self F)
  have hfin1 : _root_.Module.finrank F (ℒ 1) = m + 1 := by
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq Z₁ W
    rw [hW.sup_eq_top, hW.inf_eq_bot, finrank_top, finrank_bot, add_zero, hfinZ₁, ← hfin_eq] at hsum
    omega
  have hm_pos : 1 ≤ m := by
    by_contra hm0
    have hm_eq : m = 0 := by omega
    have hL0_bot : ℒ 0 = ⊥ := Submodule.finrank_eq_zero.mp hm_eq
    have hW_bot : W = ⊥ := Submodule.finrank_eq_zero.mp (hfin_eq.symm.trans hm_eq)
    have hZ₁_top : Z₁ = ⊤ := by rw [← hW.sup_eq_top, hW_bot, sup_bot_eq]
    have hder_bot : derivedSubmodule ℒ = ⊥ := by
      rw [← le_bot_iff, derivedSubmodule_le_iff]
      intro u v
      rw [← proj_zero_add_proj_one ℒ u, ← proj_zero_add_proj_one ℒ v]
      have hu0 : proj ℒ 0 u = 0 := by
        have hmem := proj_mem ℒ 0 u; rw [hL0_bot, Submodule.mem_bot] at hmem; exact hmem
      have hv0 : proj ℒ 0 v = 0 := by
        have hmem := proj_mem ℒ 0 v; rw [hL0_bot, Submodule.mem_bot] at hmem; exact hmem
      have hu1Z : proj ℒ 1 u ∈ centerSubmodule ℒ := by
        have hmem1 : (⟨proj ℒ 1 u, proj_mem ℒ 1 u⟩ : ↥(ℒ 1)) ∈ Z₁ := hZ₁_top ▸ Submodule.mem_top
        exact hmem1
      rw [hu0, hv0, zero_add, zero_add]
      exact bracket_eq_zero_of_mem_center_left ℒ hu1Z _
    rw [← h.1.1] at hder_bot
    have : _root_.Module.finrank F (centerSubmodule ℒ) = 0 := by rw [hder_bot, finrank_bot]
    have := h.1.2
    omega
  have hbr01_gen : ∀ (x : ↥(ℒ 0)) (y : ↥(ℒ 1)),
      (e₁ ⟨bracket ℒ (x : L) (y : L), by
        simpa only [zero_add] using bracket_mem_grading x.property y.property⟩ :
          (Fin m → F) × ((Fin m → F) × F)) =
      (oddHeisenbergModel F m).bracket (e₀ x : (Fin m → F) × ((Fin m → F) × F))
        (e₁ y : (Fin m → F) × ((Fin m → F) × F)) := by
    intro x y
    have hy_decomp : (y : L) =
        ((eZ₁.symm (e₁ y : (Fin m → F) × ((Fin m → F) × F)).2.2).val : L) +
        ((bW.equivFun.symm (e₁ y : (Fin m → F) × ((Fin m → F) × F)).2.1).val : L) :=
      congrArg Subtype.val (he₁_decomp y)
    have hzR : ((eZ₁.symm (e₁ y : (Fin m → F) × ((Fin m → F) × F)).2.2).val : L) ∈
        centerSubmodule ℒ := (eZ₁.symm _).property
    have hbr_y : bracket ℒ (x : L) (y : L) =
        (∑ j : Fin m, b₀.equivFun x j * (e₁ y : (Fin m → F) × ((Fin m → F) × F)).2.1 j) • c := by
      rw [hy_decomp, map_add,
        bracket_eq_zero_of_mem_center_right ℒ (x : L) hzR, zero_add,
        ← hα_smul _ (bracket_mem_derivedSubmodule ℒ _ _)]
      congr 1
      change β x (bW.equivFun.symm (e₁ y : (Fin m → F) × ((Fin m → F) × F)).2.1) = _
      set f := (e₁ y : (Fin m → F) × ((Fin m → F) × F)).2.1
      conv_lhs => rw [← b₀.sum_repr x, _root_.Module.Basis.equivFun_symm_apply]
      rw [map_sum]
      simp_rw [map_sum, LinearMap.sum_apply]
      simp only [LinearMap.smul_apply, map_smul, smul_eq_mul, hb_pair]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_eq_single j
        (fun i _ hij ↦ by rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hij), mul_zero, mul_zero])
        (fun hj ↦ absurd (Finset.mem_univ j) hj),
        ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), mul_one, mul_comm]
      rfl
    have hbr_mem :
        (⟨bracket ℒ (x : L) (y : L), by
          simpa only [zero_add] using bracket_mem_grading x.property y.property⟩ : ↥(ℒ 1)) =
        (eZ₁.symm (∑ j : Fin m, b₀.equivFun x j *
          (e₁ y : (Fin m → F) × ((Fin m → F) × F)).2.1 j)).val :=
      Subtype.ext hbr_y
    rw [hbr_mem, he₁_Z, oddHeisenbergModel_bracket_apply, he₀_apply]
    have hy1 : (e₁ y : (Fin m → F) × ((Fin m → F) × F)).1 = 0 :=
      (mem_prodGrading_one_iff F _ _).mp (e₁ y).property
    simp [hy1]
  let _ := oddHeisenbergModel F m
  refine ⟨m, hm_pos, rfl, hfin1,
    ⟨isoOfGradedEquiv ℒ (oddHeisenbergGrading F m) e₀ e₁ ?_ hbr01_gen ?_ ?_⟩⟩
  · intro x y
    have h0 : bracket ℒ (x : L) (y : L) = 0 := by
      have hmem : bracket ℒ (x : L) (y : L) ∈ ℒ 0 ⊓ centerSubmodule ℒ :=
        ⟨show bracket ℒ (x : L) (y : L) ∈ ℒ 0 by
          simpa only [zero_add] using
            bracket_mem_grading (show (x : L) ∈ ℒ 0 from x.property) y.property,
         show bracket ℒ (x : L) (y : L) ∈ centerSubmodule ℒ by
          rw [h.1.1]; exact bracket_mem_derivedSubmodule ℒ _ _⟩
      rwa [hZ0_bot, Submodule.mem_bot] at hmem
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
      simp [h0, oddHeisenbergModel_bracket_apply, he₀_apply]
  · intro x y
    have hskew1 :
        (e₁ ⟨bracket ℒ (x : L) (y : L), by
          simpa only [add_zero] using bracket_mem_grading x.property y.property⟩ :
            (Fin m → F) × ((Fin m → F) × F)) =
        -(e₁ ⟨bracket ℒ (y : L) (x : L), by
          simpa only [zero_add] using bracket_mem_grading y.property x.property⟩ :
            (Fin m → F) × ((Fin m → F) × F)) := by
      have hsk : bracket ℒ (x : L) (y : L) = -bracket ℒ (y : L) (x : L) :=
        bracket_skew_of_mem_zero_right ℒ (x : L) y.property
      have hsub :
          (⟨bracket ℒ (x : L) (y : L), by
            simpa only [add_zero] using bracket_mem_grading x.property y.property⟩ : ↥(ℒ 1)) =
          -⟨bracket ℒ (y : L) (x : L), by
            simpa only [zero_add] using bracket_mem_grading y.property x.property⟩ :=
        Subtype.ext hsk
      rw [hsub, map_neg, Submodule.coe_neg]
    rw [hskew1, hbr01_gen y x,
      ← bracket_skew_of_mem_zero_right (oddHeisenbergGrading F m) _ (e₀ y).property]
  · intro x y
    have h0 : bracket ℒ (x : L) (y : L) = 0 := by
      have hmem : bracket ℒ (x : L) (y : L) ∈ ℒ 0 ⊓ centerSubmodule ℒ :=
        ⟨show bracket ℒ (x : L) (y : L) ∈ ℒ 0 by
          have h11 : (1 : ZMod 2) + 1 = 0 := by decide
          simpa only [h11] using
            bracket_mem_grading (show (x : L) ∈ ℒ 1 from x.property) y.property,
         show bracket ℒ (x : L) (y : L) ∈ centerSubmodule ℒ by
          rw [h.1.1]; exact bracket_mem_derivedSubmodule ℒ _ _⟩
      rwa [hZ0_bot, Submodule.mem_bot] at hmem
    have h1 : (e₁ x : (Fin m → F) × ((Fin m → F) × F)).1 = 0 :=
      (mem_prodGrading_one_iff F _ _).mp (e₁ x).property
    have h2 : (e₁ y : (Fin m → F) × ((Fin m → F) × F)).1 = 0 :=
      (mem_prodGrading_one_iff F _ _).mp (e₁ y).property
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
      simp [h0, oddHeisenbergModel_bracket_apply, he₀_apply, h1, h2]

/-- **Classification of Even-Center Heisenberg Lie Superalgebras**: every finite-dimensional
even-center Heisenberg Lie superalgebra `(L, ℒ)` over a quadratically closed field `F` with
`char F ≠ 2` is isomorphic to `evenHeisenbergModel F m n`, where `1 ≤ m + n`,
`Module.finrank F (ℒ 0) = 2 * m + 1`, and `Module.finrank F (ℒ 1) = n`. -/
theorem exists_iso_evenHeisenbergModel {F L : Type*} [Field F] [NeZero (2 : F)]
    (hsq : ∀ a : F, ∃ b : F, b * b = a)
    [AddCommGroup L] [_root_.Module F L] [FiniteDimensional F L]
    (ℒ : ZMod 2 → Submodule F L) [DirectSum.Decomposition ℒ] [LieSuperalgebra F ℒ]
    (h : IsEvenCenterHeisenberg ℒ) :
    ∃ (m n : ℕ), 1 ≤ m + n ∧ _root_.Module.finrank F (ℒ 0) = 2 * m + 1 ∧
      _root_.Module.finrank F (ℒ 1) = n ∧
      Nonempty (
        let _ := evenHeisenbergModel F m n
        Equiv F ℒ (evenHeisenbergGrading F m n)) := by
  classical
  have : Invertible (2 : F) := invertibleOfNonzero (NeZero.ne (2 : F))
  let Z := centerSubmodule ℒ
  have hZ0_eq : ℒ 0 ⊓ Z = Z := Submodule.eq_of_le_of_finrank_eq inf_le_right (h.2.trans h.1.2.symm)
  have hZ_le0 : Z ≤ ℒ 0 := hZ0_eq ▸ inf_le_left
  have hZ1_bot : ℒ 1 ⊓ Z = ⊥ :=
    eq_bot_iff.mpr fun _ hx ↦ (Superalgebra.isCompl ℒ).disjoint.le_bot ⟨hZ_le0 hx.2, hx.1⟩
  obtain ⟨c0, hc0_ne⟩ := _root_.Module.finrank_pos_iff_exists_ne_zero.mp (h.1.2 ▸ Nat.zero_lt_one :
    0 < _root_.Module.finrank F Z)
  let c : L := c0
  have hc_ne : c ≠ 0 := Subtype.coe_ne_coe.mpr hc0_ne
  have hcZ : c ∈ Z := c0.property
  have hc0 : c ∈ ℒ 0 := hZ_le0 hcZ
  have hZ_span : Z = F ∙ c :=
    (Submodule.eq_of_le_of_finrank_eq ((Submodule.span_singleton_le_iff_mem c Z).mpr hcZ)
      ((finrank_span_singleton hc_ne).trans h.1.2.symm)).symm
  let α : L →ₗ[F] F := coordOnSpanSingleton F hc_ne
  have hα_smul : ∀ z ∈ derivedSubmodule ℒ, (α z) • c = z := fun z hz ↦
    coordOnSpanSingleton_smul_eq F hc_ne (by
      have hzZ : z ∈ centerSubmodule ℒ := by rwa [h.1.1]
      rwa [← hZ_span])
  let Z₀ : Submodule F ↥(ℒ 0) := Z.comap (ℒ 0).subtype
  obtain ⟨V₀, hV₀⟩ := Submodule.exists_isCompl Z₀
  let B₀ : LinearMap.BilinForm F ↥V₀ :=
    LinearMap.mk₂ F (fun u v ↦ α (bracket ℒ (u.val : L) (v.val : L)))
      (fun _ _ _ ↦ by simp [map_add]) (fun _ _ _ ↦ by simp [map_smul])
      (fun _ _ _ ↦ by simp [map_add]) (fun _ _ _ ↦ by simp [map_smul])
  have hB₀_alt : B₀.IsAlt := fun u ↦ by
    change α (bracket ℒ (u.val : L) (u.val : L)) = 0
    rw [bracket_self_eq_zero_of_mem_zero ℒ u.val.property, map_zero]
  have hB₀_nd : B₀.Nondegenerate :=
    LinearMap.BilinForm.nondegenerate_iff_ker_eq_bot.mpr
      (LinearMap.ker_eq_bot'.mpr fun (u : ↥V₀) hu ↦ by
        have huZ : (u.val : L) ∈ Z := by
          refine (mem_centerSubmodule_iff ℒ).mpr fun y ↦ ?_
          rw [← proj_zero_add_proj_one ℒ y, map_add]
          have h0 : bracket ℒ (u.val : L) (proj ℒ 0 y : L) = 0 := by
            have hsum : (⟨proj ℒ 0 y, proj_mem ℒ 0 y⟩ : ↥(ℒ 0)) ∈ Z₀ ⊔ V₀ :=
              hV₀.sup_eq_top ▸ Submodule.mem_top
            rcases Submodule.mem_sup.mp hsum with ⟨z₀, hz₀, v₀, hv₀, hzv⟩
            have hy0_eq : (proj ℒ 0 y : L) = (z₀ : L) + (v₀ : L) :=
              congrArg Subtype.val hzv.symm
            have hz0Z : (z₀ : L) ∈ centerSubmodule ℒ := hz₀
            have hbu : α (bracket ℒ (u.val : L) (v₀ : L)) = 0 := by
              have huv := DFunLike.congr_fun hu ⟨v₀, hv₀⟩
              simpa only [B₀, LinearMap.mk₂_apply, LinearMap.zero_apply] using huv
            rw [hy0_eq, map_add, bracket_eq_zero_of_mem_center_right ℒ (u.val : L) hz0Z, zero_add,
              ← hα_smul _ (bracket_mem_derivedSubmodule ℒ _ _), hbu, zero_smul]
          have h1 : bracket ℒ (u.val : L) (proj ℒ 1 y : L) = 0 := by
            have hmem : bracket ℒ (u.val : L) (proj ℒ 1 y : L) ∈ ℒ 1 ⊓ centerSubmodule ℒ :=
              ⟨show bracket ℒ (u.val : L) (proj ℒ 1 y : L) ∈ ℒ 1 by
                simpa only [zero_add] using
                  bracket_mem_grading (show (u.val : L) ∈ ℒ 0 from u.val.property)
                    (proj_mem ℒ 1 y),
               show bracket ℒ (u.val : L) (proj ℒ 1 y : L) ∈ centerSubmodule ℒ by
                rw [h.1.1]; exact bracket_mem_derivedSubmodule ℒ _ _⟩
            rwa [hZ1_bot, Submodule.mem_bot] at hmem
          rw [h0, h1, add_zero]
        have hu_inf : u.val ∈ Z₀ ⊓ V₀ := ⟨huZ, u.property⟩
        rw [hV₀.inf_eq_bot, Submodule.mem_bot] at hu_inf
        exact Subtype.ext hu_inf)
  obtain ⟨m, b₀, hb₀J⟩ := hB₀_alt.exists_basis_toMatrix_eq_J hB₀_nd
  let B₁ : LinearMap.BilinForm F ↥(ℒ 1) :=
    LinearMap.mk₂ F (fun y₁ y₂ ↦ α (bracket ℒ (y₁ : L) (y₂ : L)))
      (fun _ _ _ ↦ by simp [map_add]) (fun _ _ _ ↦ by simp [map_smul])
      (fun _ _ _ ↦ by simp [map_add]) (fun _ _ _ ↦ by simp [map_smul])
  have hB₁_symm : LinearMap.IsSymm B₁ :=
    ⟨fun (y₁ : ↥(ℒ 1)) (y₂ : ↥(ℒ 1)) ↦ by
      change α (bracket ℒ (y₁ : L) (y₂ : L)) = α (bracket ℒ (y₂ : L) (y₁ : L))
      have hsk := bracket_skew y₁.property y₂.property
      rw [koszulSign_one_one, Units.neg_smul, one_smul, neg_neg] at hsk
      rw [hsk]⟩
  have hB₁_nd : B₁.Nondegenerate :=
    LinearMap.BilinForm.nondegenerate_iff_ker_eq_bot.mpr
      (LinearMap.ker_eq_bot'.mpr fun (y₁ : ↥(ℒ 1)) hy₁ ↦ by
        have hyZ : (y₁ : L) ∈ Z := by
          refine (mem_centerSubmodule_iff ℒ).mpr fun w ↦ ?_
          rw [← proj_zero_add_proj_one ℒ w, map_add]
          have h0 : bracket ℒ (y₁ : L) (proj ℒ 0 w : L) = 0 := by
            have hmem : bracket ℒ (y₁ : L) (proj ℒ 0 w : L) ∈ ℒ 1 ⊓ centerSubmodule ℒ :=
              ⟨show bracket ℒ (y₁ : L) (proj ℒ 0 w : L) ∈ ℒ 1 by
                simpa only [add_zero] using
                  bracket_mem_grading (show (y₁ : L) ∈ ℒ 1 from y₁.property) (proj_mem ℒ 0 w),
               show bracket ℒ (y₁ : L) (proj ℒ 0 w : L) ∈ centerSubmodule ℒ by
                rw [h.1.1]; exact bracket_mem_derivedSubmodule ℒ _ _⟩
            rwa [hZ1_bot, Submodule.mem_bot] at hmem
          have h1 : bracket ℒ (y₁ : L) (proj ℒ 1 w : L) = 0 := by
            have hby : α (bracket ℒ (y₁ : L) (proj ℒ 1 w : L)) = 0 := by
              have hyw := DFunLike.congr_fun hy₁ ⟨proj ℒ 1 w, proj_mem ℒ 1 w⟩
              simpa only [B₁, LinearMap.mk₂_apply, LinearMap.zero_apply] using hyw
            rw [← hα_smul _ (bracket_mem_derivedSubmodule ℒ _ _), hby, zero_smul]
          rw [h0, h1, add_zero]
        have hy1Z : (y₁ : L) ∈ ℒ 1 ⊓ Z := ⟨y₁.property, hyZ⟩
        rw [hZ1_bot, Submodule.mem_bot] at hy1Z
        exact Subtype.ext hy1Z)
  let n := _root_.Module.finrank F ↥(ℒ 1)
  obtain ⟨v, hv_ortho⟩ := B₁.exists_orthogonal_basis hB₁_symm
  have hv_diag_ne : ∀ j : Fin n, B₁ (v j) (v j) ≠ 0 := by
    intro j hj0
    have hall : ∀ y : ↥(ℒ 1), B₁ (v j) y = 0 := by
      intro y
      rw [← v.sum_repr y, map_sum]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [map_smul, smul_eq_mul]
      by_cases hkj : j = k
      · subst hkj; rw [hj0, mul_zero]
      · rw [hv_ortho hkj, mul_zero]
    exact v.ne_zero j (LinearMap.ker_eq_bot'.mp
      (LinearMap.BilinForm.nondegenerate_iff_ker_eq_bot.mp hB₁_nd) (v j) (LinearMap.ext hall))
  choose s hs_sq using fun j : Fin n ↦ hsq (B₁ (v j) (v j))
  have hs_ne : ∀ j : Fin n, s j ≠ 0 := fun j hs0 ↦
    hv_diag_ne j (by rw [← hs_sq j, hs0, zero_mul])
  let w : _root_.Module.Basis (Fin n) F ↥(ℒ 1) :=
    v.unitsSMul (fun j ↦ (Units.mk0 (s j) (hs_ne j))⁻¹)
  have hw_orthonorm : ∀ i j : Fin n, B₁ (w i) (w j) = if i = j then 1 else 0 := by
    intro i j
    simp only [w, _root_.Module.Basis.unitsSMul_apply, Units.smul_def, map_smul,
      LinearMap.smul_apply,
      smul_eq_mul]
    split_ifs with hij
    · subst hij
      rw [← hs_sq i]
      have hsi : s i ≠ 0 := hs_ne i
      simp only [Units.val_inv_eq_inv_val, Units.val_mk0]
      field_simp
    · rw [hv_ortho hij, mul_zero, mul_zero]
  let eZ₀ : ↥Z₀ ≃ₗ[F] F :=
    { toFun := fun z ↦ α (z.val : L)
      invFun := fun r ↦ ⟨⟨r • c, Submodule.smul_mem _ r hc0⟩, Submodule.smul_mem _ r hcZ⟩
      left_inv := fun z ↦ Subtype.ext (Subtype.ext (hα_smul (z.val : L) (by
        have hz_mem : (z.val : L) ∈ centerSubmodule ℒ := z.property
        rwa [h.1.1] at hz_mem)))
      right_inv := fun r ↦ coordOnSpanSingleton_apply_smul F hc_ne r
      map_add' := fun _ _ ↦ map_add α _ _
      map_smul' := fun _ _ ↦ map_smul α _ _ }
  let eV₀_coord : ↥V₀ ≃ₗ[F] (Fin m → F) × (Fin m → F) :=
    b₀.equivFun.trans
      { toFun := fun f ↦ (fun i ↦ f (Sum.inr i), fun i ↦ f (Sum.inl i))
        invFun := fun p ↦ Sum.elim p.2 p.1
        left_inv := fun f ↦ funext fun x ↦ by cases x <;> rfl
        right_inv := fun p ↦ by cases p; rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
  let e₀_src : ↥(ℒ 0) ≃ₗ[F] (Fin m → F) × (Fin m → F) × F :=
    (Submodule.prodEquivOfIsCompl Z₀ V₀ hV₀).symm.trans
      ((eZ₀.prodCongr eV₀_coord).trans
        { toFun := fun q ↦ (q.2.1, q.2.2, q.1)
          invFun := fun t ↦ (t.2.2, (t.1, t.2.1))
          left_inv := fun q ↦ by cases q with | mk a b => cases b; rfl
          right_inv := fun t ↦ by cases t with | mk a b => cases b; rfl
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl })
  have he₀_src_Z : ∀ r : F, e₀_src (eZ₀.symm r).val = (0, 0, r) := by
    intro r
    have hpair : (Submodule.prodEquivOfIsCompl Z₀ V₀ hV₀) (eZ₀.symm r, 0) = (eZ₀.symm r).val := by
      change (eZ₀.symm r).val + 0 = (eZ₀.symm r).val; exact add_zero _
    dsimp only [e₀_src, LinearEquiv.trans_apply]
    rw [← hpair, LinearEquiv.symm_apply_apply]
    simp
  have he₀_src_symm : ∀ (u v : Fin m → F) (r : F),
      e₀_src.symm (u, v, r) = (eZ₀.symm r).val + (eV₀_coord.symm (u, v)).val := by
    intro u v r
    dsimp only [e₀_src, LinearEquiv.symm_trans_apply, LinearEquiv.coe_mk,
      LinearEquiv.prodCongr_symm, LinearEquiv.prodCongr_apply]
    rfl
  let e₀_dst := prodGradingZeroEquiv F ((Fin m → F) × (Fin m → F) × F) (Fin n → F)
  let e₁_dst := prodGradingOneEquiv F ((Fin m → F) × (Fin m → F) × F) (Fin n → F)
  obtain ⟨e₀, he₀_Z, he₀_decomp⟩ :
      ∃ e₀ : ↥(ℒ 0) ≃ₗ[F] ↥(evenHeisenbergGrading F m n 0),
        (∀ r : F,
          (e₀ (eZ₀.symm r).val : ((Fin m → F) × (Fin m → F) × F) × (Fin n → F)) =
            (((0, 0, r)), 0)) ∧
        (∀ x : ↥(ℒ 0),
          x = (eZ₀.symm (e₀ x : ((Fin m → F) × (Fin m → F) × F) × (Fin n → F)).1.2.2).val +
            (eV₀_coord.symm
              ((e₀ x : ((Fin m → F) × (Fin m → F) × F) × (Fin n → F)).1.1,
               (e₀ x : ((Fin m → F) × (Fin m → F) × F) × (Fin n → F)).1.2.1)).val) := by
    refine ⟨e₀_src.trans e₀_dst.symm, ?_, ?_⟩
    · intro r
      change (e₀_src (eZ₀.symm r).val, 0) = (((0, 0, r)), 0)
      rw [he₀_src_Z]
    · intro x
      have hsymm := e₀_src.symm_apply_apply x
      have hpair : e₀_src x =
          ((e₀_src.trans e₀_dst.symm x : ((Fin m → F) × (Fin m → F) × F) × (Fin n → F)).1.1,
           (e₀_src.trans e₀_dst.symm x : ((Fin m → F) × (Fin m → F) × F) × (Fin n → F)).1.2.1,
           (e₀_src.trans e₀_dst.symm x : ((Fin m → F) × (Fin m → F) × F) × (Fin n → F)).1.2.2) :=
        rfl
      rw [hpair, he₀_src_symm] at hsymm
      exact hsymm.symm
  obtain ⟨e₁, he₁_apply⟩ :
      ∃ e₁ : ↥(ℒ 1) ≃ₗ[F] ↥(evenHeisenbergGrading F m n 1),
        ∀ y : ↥(ℒ 1),
          (e₁ y : ((Fin m → F) × (Fin m → F) × F) × (Fin n → F)) = (0, w.equivFun y) :=
    ⟨w.equivFun.trans e₁_dst.symm, fun _ ↦ rfl⟩
  have hfinZ₀ : _root_.Module.finrank F ↥Z₀ = 1 :=
    eZ₀.finrank_eq.trans (_root_.Module.finrank_self F)
  have hfinV₀ : _root_.Module.finrank F ↥V₀ = 2 * m := by
    rw [_root_.Module.finrank_eq_card_basis b₀, Fintype.card_sum, Fintype.card_fin]
    omega
  have hfin0 : _root_.Module.finrank F (ℒ 0) = 2 * m + 1 := by
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq Z₀ V₀
    rw [hV₀.sup_eq_top, hV₀.inf_eq_bot, finrank_top, finrank_bot, add_zero, hfinZ₀, hfinV₀] at hsum
    omega
  have hmn_pos : 1 ≤ m + n := by
    by_contra hmn0
    have hm0 : m = 0 := by omega
    have hn0 : n = 0 := by omega
    have hL1_bot : ℒ 1 = ⊥ := Submodule.finrank_eq_zero.mp hn0
    have hV₀_bot : V₀ = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
    have hZ₀_top : Z₀ = ⊤ := by rw [← hV₀.sup_eq_top, hV₀_bot, sup_bot_eq]
    have hder_bot : derivedSubmodule ℒ = ⊥ := by
      rw [← le_bot_iff, derivedSubmodule_le_iff]
      intro u v
      rw [← proj_zero_add_proj_one ℒ u, ← proj_zero_add_proj_one ℒ v]
      have hu1 : proj ℒ 1 u = 0 := by
        have hmem := proj_mem ℒ 1 u; rw [hL1_bot, Submodule.mem_bot] at hmem; exact hmem
      have hv1 : proj ℒ 1 v = 0 := by
        have hmem := proj_mem ℒ 1 v; rw [hL1_bot, Submodule.mem_bot] at hmem; exact hmem
      have hu0Z : proj ℒ 0 u ∈ centerSubmodule ℒ := by
        have hmem0 : (⟨proj ℒ 0 u, proj_mem ℒ 0 u⟩ : ↥(ℒ 0)) ∈ Z₀ := hZ₀_top ▸ Submodule.mem_top
        exact hmem0
      rw [hu1, hv1, add_zero, add_zero]
      exact bracket_eq_zero_of_mem_center_left ℒ hu0Z _
    rw [← h.1.1] at hder_bot
    have : _root_.Module.finrank F (centerSubmodule ℒ) = 0 := by rw [hder_bot, finrank_bot]
    have := h.1.2
    omega
  let _ := evenHeisenbergModel F m n
  refine ⟨m, n, hmn_pos, hfin0, rfl, ⟨isoOfGradedEquiv ℒ (evenHeisenbergGrading F m n)
    e₀ e₁ ?_ ?_ ?_ ?_⟩⟩
  · intro x y
    set ux := (e₀ x : ((Fin m → F) × (Fin m → F) × F) × (Fin n → F)).1.1
    set vx := (e₀ x : ((Fin m → F) × (Fin m → F) × F) × (Fin n → F)).1.2.1
    set uy := (e₀ y : ((Fin m → F) × (Fin m → F) × F) × (Fin n → F)).1.1
    set vy := (e₀ y : ((Fin m → F) × (Fin m → F) × F) × (Fin n → F)).1.2.1
    have hx_decomp : (x : L) =
        ((eZ₀.symm (e₀ x : ((Fin m → F) × (Fin m → F) × F) × (Fin n → F)).1.2.2).val : L) +
        ((eV₀_coord.symm (ux, vx)).val : L) :=
      congrArg Subtype.val (he₀_decomp x)
    have hy_decomp : (y : L) =
        ((eZ₀.symm (e₀ y : ((Fin m → F) × (Fin m → F) × F) × (Fin n → F)).1.2.2).val : L) +
        ((eV₀_coord.symm (uy, vy)).val : L) :=
      congrArg Subtype.val (he₀_decomp y)
    have hB₀_val :
        B₀ (eV₀_coord.symm (ux, vx)) (eV₀_coord.symm (uy, vy)) =
        ∑ i : Fin m, (ux i * vy i - vx i * uy i) := by
      have hJ : ∀ a b : Fin m ⊕ Fin m, B₀ (b₀ a) (b₀ b) = Matrix.J (Fin m) F a b := fun a b ↦ by
        rw [← LinearMap.BilinForm.toMatrix_apply, hb₀J]
      change B₀ (b₀.equivFun.symm (Sum.elim vx ux)) (b₀.equivFun.symm (Sum.elim vy uy)) = _
      rw [_root_.Module.Basis.equivFun_symm_apply, _root_.Module.Basis.equivFun_symm_apply, map_sum]
      simp_rw [map_sum, LinearMap.sum_apply]
      simp only [LinearMap.smul_apply, map_smul, smul_eq_mul, hJ,
        Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have h11 :
          ∑ j : Fin m, vy i * (vx j * Matrix.J (Fin m) F (Sum.inl j) (Sum.inl i)) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by simp [Matrix.J, Matrix.fromBlocks_apply₁₁]
      have h22 :
          ∑ j : Fin m, uy i * (ux j * Matrix.J (Fin m) F (Sum.inr j) (Sum.inr i)) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by simp [Matrix.J, Matrix.fromBlocks_apply₂₂]
      have h21 :
          ∑ j : Fin m, vy i * (ux j * Matrix.J (Fin m) F (Sum.inr j) (Sum.inl i)) =
          vy i * ux i := by
        rw [Finset.sum_eq_single i (fun j _ hji ↦ by
          simp [Matrix.J, Matrix.fromBlocks_apply₂₁, hji])
          (fun hi ↦ absurd (Finset.mem_univ i) hi)]
        simp [Matrix.J, Matrix.fromBlocks_apply₂₁]
      have h12 :
          ∑ j : Fin m, uy i * (vx j * Matrix.J (Fin m) F (Sum.inl j) (Sum.inr i)) =
          -(uy i * vx i) := by
        rw [Finset.sum_eq_single i (fun j _ hji ↦ by
          simp [Matrix.J, Matrix.fromBlocks_apply₁₂, hji])
          (fun hi ↦ absurd (Finset.mem_univ i) hi)]
        simp [Matrix.J, Matrix.fromBlocks_apply₁₂]
      rw [h11, h22, h21, h12]
      ring
    have hbr_xy : bracket ℒ (x : L) (y : L) =
        (∑ i : Fin m, (ux i * vy i - vx i * uy i)) • c := by
      have hzL :
          ((eZ₀.symm (e₀ x : ((Fin m → F) × (Fin m → F) × F) × (Fin n → F)).1.2.2).val : L) ∈
          centerSubmodule ℒ := (eZ₀.symm _).property
      have hzR :
          ((eZ₀.symm (e₀ y : ((Fin m → F) × (Fin m → F) × F) × (Fin n → F)).1.2.2).val : L) ∈
          centerSubmodule ℒ := (eZ₀.symm _).property
      rw [hx_decomp, hy_decomp, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply,
        bracket_eq_zero_of_mem_center_left ℒ hzL
          ((eZ₀.symm (e₀ y : ((Fin m → F) × (Fin m → F) × F) × (Fin n → F)).1.2.2).val : L),
        bracket_eq_zero_of_mem_center_left ℒ hzL
          ((eV₀_coord.symm (uy, vy)).val : L),
        bracket_eq_zero_of_mem_center_right ℒ ((eV₀_coord.symm (ux, vx)).val : L) hzR,
        zero_add, zero_add, zero_add, ← hα_smul _ (bracket_mem_derivedSubmodule ℒ _ _)]
      congr 1
    have hbr_mem :
        (⟨bracket ℒ (x : L) (y : L), by
          simpa only [zero_add] using bracket_mem_grading x.property y.property⟩ : ↥(ℒ 0)) =
        (eZ₀.symm (∑ i : Fin m, (ux i * vy i - vx i * uy i))).val :=
      Subtype.ext hbr_xy
    rw [hbr_mem, he₀_Z, evenHeisenbergModel_bracket_apply]
    have hx2 : (e₀ x : ((Fin m → F) × (Fin m → F) × F) × (Fin n → F)).2 = 0 :=
      (mem_prodGrading_zero_iff F _ _).mp (e₀ x).property
    have hy2 : (e₀ y : ((Fin m → F) × (Fin m → F) × F) × (Fin n → F)).2 = 0 :=
      (mem_prodGrading_zero_iff F _ _).mp (e₀ y).property
    simp [ux, vx, uy, vy, hx2, hy2]
  · intro x y
    have h0 : bracket ℒ (x : L) (y : L) = 0 := by
      have hmem : bracket ℒ (x : L) (y : L) ∈ ℒ 1 ⊓ centerSubmodule ℒ :=
        ⟨show bracket ℒ (x : L) (y : L) ∈ ℒ 1 by
          simpa only [zero_add] using
            bracket_mem_grading (show (x : L) ∈ ℒ 0 from x.property) y.property,
         show bracket ℒ (x : L) (y : L) ∈ centerSubmodule ℒ by
          rw [h.1.1]; exact bracket_mem_derivedSubmodule ℒ _ _⟩
      rwa [hZ1_bot, Submodule.mem_bot] at hmem
    have hx2 : (e₀ x : ((Fin m → F) × (Fin m → F) × F) × (Fin n → F)).2 = 0 :=
      (mem_prodGrading_zero_iff F _ _).mp (e₀ x).property
    refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ ?_)) ?_ <;>
      simp [h0, evenHeisenbergModel_bracket_apply, hx2, he₁_apply]
  · intro x y
    have h0 : bracket ℒ (x : L) (y : L) = 0 := by
      have hmem : bracket ℒ (x : L) (y : L) ∈ ℒ 1 ⊓ centerSubmodule ℒ :=
        ⟨show bracket ℒ (x : L) (y : L) ∈ ℒ 1 by
          simpa only [add_zero] using
            bracket_mem_grading (show (x : L) ∈ ℒ 1 from x.property) y.property,
         show bracket ℒ (x : L) (y : L) ∈ centerSubmodule ℒ by
          rw [h.1.1]; exact bracket_mem_derivedSubmodule ℒ _ _⟩
      rwa [hZ1_bot, Submodule.mem_bot] at hmem
    have hy2 : (e₀ y : ((Fin m → F) × (Fin m → F) × F) × (Fin n → F)).2 = 0 :=
      (mem_prodGrading_zero_iff F _ _).mp (e₀ y).property
    refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ ?_)) ?_ <;>
      simp [h0, evenHeisenbergModel_bracket_apply, he₁_apply, hy2]
  · intro x y
    have hbr_xy : bracket ℒ (x : L) (y : L) =
        (∑ j : Fin n, w.equivFun x j * w.equivFun y j) • c := by
      rw [← hα_smul _ (bracket_mem_derivedSubmodule ℒ _ _)]
      congr 1
      change B₁ x y = _
      rw [← w.sum_repr x, ← w.sum_repr y, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, map_sum, LinearMap.sum_apply]
      simp only [LinearMap.smul_apply, map_smul, smul_eq_mul, hw_orthonorm,
        _root_.Module.Basis.equivFun_apply]
      rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [hji])
        (fun hi ↦ absurd (Finset.mem_univ i) hi)]
      simp [mul_comm]
    have hbr_mem :
        (⟨bracket ℒ (x : L) (y : L), by
          have h11 : (1 : ZMod 2) + 1 = 0 := by decide
          simpa only [h11] using bracket_mem_grading x.property y.property⟩ : ↥(ℒ 0)) =
        (eZ₀.symm (∑ j : Fin n, w.equivFun x j * w.equivFun y j)).val :=
      Subtype.ext hbr_xy
    rw [hbr_mem, he₀_Z, evenHeisenbergModel_bracket_apply, he₁_apply, he₁_apply]
    simp

end Classification

end LieSuperalgebra
