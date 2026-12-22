module

public import PaperLib.Algebra.PolynomialIdentity.AmitsurLevitzki
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

import Mathlib.FieldTheory.Finite.Extension
import Mathlib.LinearAlgebra.Charpoly.ToMatrix

/-!
# Central Polynomials and Formanek's Central Polynomial for Matrix Algebras

This module defines central polynomials for associative algebras over commutative semirings and
constructs Edward Formanek's explicit universal central polynomial `FreeAlgebra.formanekPoly n`
for `n × n` matrix algebras (`n ≥ 1`):

1. **Central polynomials (`Algebra.IsCentralPoly`)**: zero constant term, evaluation into
   `Subalgebra.center R A`, and non-vanishing on `A`, with isomorphism invariance and `[Nontrivial]`
   positive and negative witnesses.
2. **Coefficient base-ring change (`FreeAlgebra.mapRingHom`)**: ring homomorphism pushing
   coefficients of `FreeAlgebra R X` along `φ : R →+* S`, preserving generators and word
   coefficients.
3. **Formanek's commutative and noncommutative polynomials**: `MvPolynomial.formanekCommPoly n`,
   `FreeAlgebra.formanekShiftPoly n k`, `FreeAlgebra.formanekPoly n`, and `Algebra.formanekEval n`,
   with zero constant term, degree `n ^ 2 - n` in variable `0`, and multilinearity in `y_0, ...,
   y_{n-1}`.
4. **Centrality, lower-rank vanishing, and field surjectivity**: diagonal-matrix evaluation,
   generic-matrix specialization proving `∃ c, formanekEval n X Y = c • 1` on `Matrix (Fin n)
   (Fin n) R` and vanishing on `Matrix (Fin k) (Fin k) R` (`k < n`) over every commutative ring
   `R`, and nonvanishing/surjectivity onto `K • 1` over every field `K` (finite or infinite).

## Main declarations

- `Algebra.IsCentralPoly`, `Algebra.isCentralPoly_def`, `Algebra.isCentralPoly_iff`,
  `AlgEquiv.isCentralPoly_iff`, `Algebra.isCentralPoly_ι_int_self`,
  `Algebra.not_isCentralPoly_one`, `Algebra.not_isCentralPoly_zero`,
  `Algebra.not_isCentralPoly_commutatorPoly_int`.
- `FreeAlgebra.mapRingHom`, `FreeAlgebra.mapRingHom_def`, `FreeAlgebra.mapRingHom_ι`,
  `FreeAlgebra.mapRingHom_algebraMap`, `FreeAlgebra.wordCoeff_mapRingHom`,
  `FreeAlgebra.lift_mapRingHom_intCast`.
- `MvPolynomial.formanekCommPoly`, `MvPolynomial.formanekCommPoly_def`,
  `MvPolynomial.isHomogeneous_formanekCommPoly`, `FreeAlgebra.formanekShiftPoly`,
  `FreeAlgebra.formanekPoly`, `FreeAlgebra.formanekPoly_def`, `FreeAlgebra.formanekPoly_zero`,
  `FreeAlgebra.formanekPoly_one`, `FreeAlgebra.wordCoeff_one_formanekPoly`,
  `FreeAlgebra.wordCoeff_formanekPoly_degree_zero`,
  `FreeAlgebra.wordCoeff_formanekPoly_count_succ`, `Algebra.formanekEval`,
  `Algebra.formanekEval_def`, `Algebra.formanekMultilinearMap`, `RingHom.map_formanekEval`.
- `Matrix.formanekEval_diagonal_cycle`, `Matrix.formanekEval_diagonal_single_of_lt`,
  `Matrix.exists_formanekEval_eq_smul_one`, `Matrix.formanekEval_mem_center`,
  `Matrix.formanekEval_eq_zero_of_lt`, `Matrix.satisfiesPoly_formanekPoly_of_lt`,
  `Matrix.exists_separable_charpoly_field`, `Matrix.exists_formanekEval_ne_zero`,
  `Matrix.range_formanekEval_eq_range_smul_one`, `Matrix.isCentralPoly_formanekPoly`.
-/

@[expose] public section

/-! ### 1. Central Polynomials and Coefficient Base-Ring Change -/

namespace Algebra

/-- A noncommutative polynomial `f : FreeAlgebra R X` is a **central polynomial** for an
`R`-algebra `A` if it has zero constant term, evaluates into `Subalgebra.center R A` for every
valuation `v : X → A`, and is not a polynomial identity of `A`. -/
def IsCentralPoly (R : Type*) {X : Type*} (A : Type*) [CommSemiring R] [Semiring A] [Algebra R A]
    (f : FreeAlgebra R X) : Prop :=
  FreeAlgebra.wordCoeff f 1 = 0 ∧
    (∀ v : X → A, FreeAlgebra.lift R v f ∈ Subalgebra.center R A) ∧
    ¬ SatisfiesPoly R A f

section IsCentralPolyAPI

variable {R X A B : Type*} [CommSemiring R] [Semiring A] [Algebra R A] [Semiring B] [Algebra R B]

/-- Definitional expansion of `Algebra.IsCentralPoly`. -/
theorem isCentralPoly_def (f : FreeAlgebra R X) :
    IsCentralPoly R A f =
      (FreeAlgebra.wordCoeff f 1 = 0 ∧
        (∀ v : X → A, FreeAlgebra.lift R v f ∈ Subalgebra.center R A) ∧
        ¬ SatisfiesPoly R A f) := rfl

/-- Characterization of `Algebra.IsCentralPoly`. -/
@[grind =]
theorem isCentralPoly_iff {f : FreeAlgebra R X} :
    IsCentralPoly R A f ↔
      FreeAlgebra.wordCoeff f 1 = 0 ∧
        (∀ v : X → A, FreeAlgebra.lift R v f ∈ Subalgebra.center R A) ∧
        ¬ SatisfiesPoly R A f := Iff.rfl

private lemma lift_mem_center_of_algEquiv {C D : Type*} [Semiring C] [Algebra R C]
    [Semiring D] [Algebra R D] (e : C ≃ₐ[R] D) {f : FreeAlgebra R X}
    (h : ∀ v : X → C, FreeAlgebra.lift R v f ∈ Subalgebra.center R C)
    (w : X → D) : FreeAlgebra.lift R w f ∈ Subalgebra.center R D := by
  have hcomp : e.toAlgHom.comp (FreeAlgebra.lift R (e.symm ∘ w)) = FreeAlgebra.lift R w := by
    ext x; simp
  rw [← hcomp, AlgHom.comp_apply, Subalgebra.mem_center_iff]
  intro d
  simpa using congrArg e (Subalgebra.mem_center_iff.mp (h (e.symm ∘ w)) (e.symm d))

/-- Centrality of a polynomial is invariant under `R`-algebra isomorphism. -/
theorem _root_.AlgEquiv.isCentralPoly_iff (e : A ≃ₐ[R] B) {f : FreeAlgebra R X} :
    IsCentralPoly R A f ↔ IsCentralPoly R B f :=
  ⟨fun ⟨h0, hcent, hnsat⟩ ↦
      ⟨h0, lift_mem_center_of_algEquiv e hcent, fun hsat ↦ hnsat (e.satisfiesPoly_iff.mpr hsat)⟩,
    fun ⟨h0, hcent, hnsat⟩ ↦
      ⟨h0, lift_mem_center_of_algEquiv e.symm hcent,
        fun hsat ↦ hnsat (e.satisfiesPoly_iff.mp hsat)⟩⟩

/-- The zero polynomial is never a central polynomial (it is satisfied by every algebra). -/
@[simp]
theorem not_isCentralPoly_zero : ¬ IsCentralPoly R A (0 : FreeAlgebra R X) :=
  fun h ↦ h.2.2 satisfiesPoly_zero

/-- The constant polynomial `1` is never a central polynomial over a nontrivial base semiring
(its constant term is `1 ≠ 0`). -/
@[simp]
theorem not_isCentralPoly_one [Nontrivial R] : ¬ IsCentralPoly R A (1 : FreeAlgebra R X) :=
  fun h ↦ one_ne_zero (α := R) (by simpa using h.1)

/-- Positive `[Nontrivial]` witness: `FreeAlgebra.ι ℤ (0 : Fin 1)` is a central polynomial for
`ℤ`. -/
theorem isCentralPoly_ι_int_self : IsCentralPoly ℤ ℤ (FreeAlgebra.ι ℤ (0 : Fin 1)) := by
  refine ⟨by simp, fun v ↦ Subalgebra.mem_center_iff.mpr fun _ ↦ mul_comm _ _, fun hsat ↦ ?_⟩
  have h1 := hsat (fun _ ↦ (1 : ℤ))
  simp at h1

/-- Negative `[Nontrivial]` witness: `FreeAlgebra.commutatorPoly ℤ` is not a central polynomial for
`ℤ` (it vanishes identically on `ℤ`). -/
theorem not_isCentralPoly_commutatorPoly_int :
    ¬ IsCentralPoly ℤ ℤ (FreeAlgebra.commutatorPoly ℤ) :=
  fun h ↦ h.2.2 (satisfiesPoly_commutatorPoly_iff.mpr mul_comm)

end IsCentralPolyAPI

end Algebra

namespace FreeAlgebra

section MapRingHom

variable {R S X : Type*} [CommSemiring R] [CommSemiring S]

/-- Coefficient base-ring change `FreeAlgebra R X →+* FreeAlgebra S X` induced by a ring
homomorphism `φ : R →+* S`, fixing generators `FreeAlgebra.ι R x ↦ FreeAlgebra.ι S x`. -/
noncomputable def mapRingHom (φ : R →+* S) : FreeAlgebra R X →+* FreeAlgebra S X :=
  (equivMonoidAlgebraFreeMonoid (R := S) (X := X)).symm.toRingHom.comp
    ((MonoidAlgebra.mapRingHom (FreeMonoid X) φ).comp
      (equivMonoidAlgebraFreeMonoid (R := R) (X := X)).toRingHom)

/-- Definitional expansion of `FreeAlgebra.mapRingHom`. -/
theorem mapRingHom_def (φ : R →+* S) :
    mapRingHom (X := X) φ =
      (equivMonoidAlgebraFreeMonoid (R := S) (X := X)).symm.toRingHom.comp
        ((MonoidAlgebra.mapRingHom (FreeMonoid X) φ).comp
          (equivMonoidAlgebraFreeMonoid (R := R) (X := X)).toRingHom) := rfl

/-- `FreeAlgebra.mapRingHom φ` sends each generator `FreeAlgebra.ι R x` to `FreeAlgebra.ι S x`. -/
@[simp, grind =]
theorem mapRingHom_ι (φ : R →+* S) (x : X) :
    mapRingHom φ (FreeAlgebra.ι R x) = FreeAlgebra.ι S x := by
  change equivMonoidAlgebraFreeMonoid.symm
    (MonoidAlgebra.mapRingHom (FreeMonoid X) φ (equivMonoidAlgebraFreeMonoid (FreeAlgebra.ι R x))) =
      FreeAlgebra.ι S x
  have h1 : equivMonoidAlgebraFreeMonoid (FreeAlgebra.ι R x) =
      MonoidAlgebra.single (FreeMonoid.of x) (1 : R) := by
    simp [equivMonoidAlgebraFreeMonoid, MonoidAlgebra.of_apply]
  have h2 : equivMonoidAlgebraFreeMonoid (FreeAlgebra.ι S x) =
      MonoidAlgebra.single (FreeMonoid.of x) (1 : S) := by
    simp [equivMonoidAlgebraFreeMonoid, MonoidAlgebra.of_apply]
  rw [h1, MonoidAlgebra.mapRingHom_single, map_one, ← h2, AlgEquiv.symm_apply_apply]

/-- `FreeAlgebra.mapRingHom φ` maps scalars `algebraMap R _ r` to `algebraMap S _ (φ r)`. -/
@[simp, grind =]
theorem mapRingHom_algebraMap (φ : R →+* S) (r : R) :
    mapRingHom (X := X) φ (algebraMap R (FreeAlgebra R X) r) =
      algebraMap S (FreeAlgebra S X) (φ r) := by
  change equivMonoidAlgebraFreeMonoid.symm
    (MonoidAlgebra.mapRingHom (FreeMonoid X) φ
      (equivMonoidAlgebraFreeMonoid (algebraMap R (FreeAlgebra R X) r))) =
    algebraMap S (FreeAlgebra S X) (φ r)
  rw [AlgEquiv.commutes]
  have h1 : algebraMap R (MonoidAlgebra R (FreeMonoid X)) r = MonoidAlgebra.single 1 r := rfl
  have h2 : algebraMap S (MonoidAlgebra S (FreeMonoid X)) (φ r) =
      MonoidAlgebra.single 1 (φ r) := rfl
  rw [h1, MonoidAlgebra.mapRingHom_single, ← h2]
  exact (equivMonoidAlgebraFreeMonoid (R := S) (X := X)).symm.commutes (φ r)

/-- `FreeAlgebra.mapRingHom φ` applies `φ` to every word coefficient. -/
@[simp, grind =]
theorem wordCoeff_mapRingHom (φ : R →+* S) (f : FreeAlgebra R X) (w : FreeMonoid X) :
    wordCoeff (mapRingHom φ f) w = φ (wordCoeff f w) := by
  rw [wordCoeff_def]
  change (equivMonoidAlgebraFreeMonoid (equivMonoidAlgebraFreeMonoid.symm
    (MonoidAlgebra.mapRingHom (FreeMonoid X) φ (equivMonoidAlgebraFreeMonoid f)))).coeff w =
      φ (wordCoeff f w)
  rw [AlgEquiv.apply_symm_apply, MonoidAlgebra.coeff_mapRingHom]
  rfl

end MapRingHom

/-- Evaluating a `ℤ`-polynomial pushed forward along `Int.castRingHom R` into an `R`-algebra `A`
coincides with lifting directly over `ℤ`. -/
theorem lift_mapRingHom_intCast {R X A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (v : X → A) (f : FreeAlgebra ℤ X) :
    FreeAlgebra.lift R v (mapRingHom (Int.castRingHom R) f) = FreeAlgebra.lift ℤ v f := by
  induction f using FreeAlgebra.induction with
  | grade0 r => rw [mapRingHom_algebraMap, AlgHom.commutes, AlgHom.commutes]; simp
  | grade1 x => simp
  | mul a b ha hb => rw [map_mul, map_mul, map_mul, ha, hb]
  | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]

end FreeAlgebra

/-! ### 2. Formanek's Commutative and Noncommutative Polynomials -/

namespace MvPolynomial

/-- Formanek's commutative polynomial
$$c_n(t_0, \dots, t_n) = \prod_{i=1}^{n-1} (t_0 - t_i)(t_n - t_i)
  \prod_{1 \le i < j < n} (t_i - t_j)^2 \in \mathbb{Z}[t_0, \dots, t_n].$$ -/
noncomputable def formanekCommPoly (n : ℕ) : MvPolynomial (Fin (n + 1)) ℤ :=
  (∏ i ∈ Finset.univ.filter (fun i : Fin (n + 1) ↦ 1 ≤ i.val ∧ i.val < n),
      (X 0 - X i) * (X (Fin.last n) - X i)) *
    ∏ i ∈ Finset.univ.filter (fun i : Fin (n + 1) ↦ 1 ≤ i.val ∧ i.val < n),
      ∏ j ∈ Finset.univ.filter (fun j : Fin (n + 1) ↦ i.val < j.val ∧ j.val < n),
        (X i - X j) ^ 2

/-- Definitional expansion of `MvPolynomial.formanekCommPoly`. -/
theorem formanekCommPoly_def (n : ℕ) :
    formanekCommPoly n =
      (∏ i ∈ Finset.univ.filter (fun i : Fin (n + 1) ↦ 1 ≤ i.val ∧ i.val < n),
          (X 0 - X i) * (X (Fin.last n) - X i)) *
        ∏ i ∈ Finset.univ.filter (fun i : Fin (n + 1) ↦ 1 ≤ i.val ∧ i.val < n),
          ∏ j ∈ Finset.univ.filter (fun j : Fin (n + 1) ↦ i.val < j.val ∧ j.val < n),
            (X i - X j) ^ 2 := rfl

/-- For `n = 1`, Formanek's commutative polynomial is `1`. -/
@[simp]
theorem formanekCommPoly_one : formanekCommPoly 1 = 1 := by
  have h0 : Finset.univ.filter (fun i : Fin 2 ↦ 1 ≤ i.val ∧ i.val < 1) = ∅ := by
    ext i; simp; omega
  rw [formanekCommPoly, h0]
  simp

private lemma card_filter_lt_of_shift {N a b : ℕ} (hb : b ≤ N) :
    (Finset.univ.filter (fun i : Fin N ↦ a ≤ i.val ∧ i.val < b)).card = b - a := by
  have hcard : (Finset.univ.filter (fun i : Fin N ↦ a ≤ i.val ∧ i.val < b)).card =
      (Finset.Ico a b).card := by
    refine Finset.card_bij (fun i _ ↦ i.val) (fun i hi ↦ ?_) (fun _ _ _ _ h ↦ Fin.ext h)
      (fun k hk ↦ ?_)
    · rw [Finset.mem_filter] at hi; exact Finset.mem_Ico.mpr hi.2
    · rw [Finset.mem_Ico] at hk
      exact ⟨⟨k, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩, rfl⟩
  rw [hcard, Nat.card_Ico]

/-- `MvPolynomial.formanekCommPoly n` is homogeneous of degree `n ^ 2 - n` for every `n : ℕ`. -/
theorem isHomogeneous_formanekCommPoly (n : ℕ) :
    (formanekCommPoly n).IsHomogeneous (n ^ 2 - n) := by
  rcases n with _ | m
  · have h0 : Finset.univ.filter (fun i : Fin 1 ↦ 1 ≤ i.val ∧ i.val < 0) = ∅ := by ext i; simp
    rw [formanekCommPoly, h0]
    simpa using isHomogeneous_one (Fin 1) ℤ
  · let S : Finset (Fin (m + 2)) :=
      Finset.univ.filter (fun i : Fin (m + 2) ↦ 1 ≤ i.val ∧ i.val < m + 1)
    have hS_card : S.card = m := by
      have h := card_filter_lt_of_shift (N := m + 2) (a := 1) (b := m + 1) (by omega)
      change S.card = m + 1 - 1 at h
      omega
    have h1 : (∏ i ∈ S, (X (R := ℤ) (0 : Fin (m + 2)) - X i) *
        (X (Fin.last (m + 1)) - X i)).IsHomogeneous (∑ _i ∈ S, 2) :=
      IsHomogeneous.prod S _ (fun _ ↦ 2) fun i _ ↦
        ((isHomogeneous_X ℤ _).sub (isHomogeneous_X ℤ _)).mul
          ((isHomogeneous_X ℤ _).sub (isHomogeneous_X ℤ _))
    have h2 : (∏ i ∈ S,
        ∏ j ∈ Finset.univ.filter (fun j : Fin (m + 2) ↦ i.val < j.val ∧ j.val < m + 1),
          (X (R := ℤ) i - X j) ^ 2).IsHomogeneous
        (∑ i ∈ S,
          ∑ _j ∈ Finset.univ.filter (fun j : Fin (m + 2) ↦ i.val < j.val ∧ j.val < m + 1), 2) :=
      IsHomogeneous.prod S _ _ fun i _ ↦ IsHomogeneous.prod _ _ (fun _ ↦ 2) fun j _ ↦ by
        simpa using ((isHomogeneous_X ℤ i).sub (isHomogeneous_X ℤ j)).pow 2
    have hdeg1 : (∑ _i ∈ S, 2) = 2 * m := by
      rw [Finset.sum_const, hS_card, smul_eq_mul, mul_comm]
    have hdeg2 : (∑ i ∈ S,
        ∑ _j ∈ Finset.univ.filter (fun j : Fin (m + 2) ↦ i.val < j.val ∧ j.val < m + 1), 2) =
        m * (m - 1) := by
      have hinner : ∀ i ∈ S,
          (Finset.univ.filter (fun j : Fin (m + 2) ↦ i.val < j.val ∧
              j.val < m + 1)).card = m - i.val := by
        intro i hi
        rw [Finset.mem_filter] at hi
        have hEq : Finset.univ.filter (fun j : Fin (m + 2) ↦ i.val < j.val ∧ j.val < m + 1) =
            Finset.univ.filter (fun j : Fin (m + 2) ↦ i.val + 1 ≤ j.val ∧ j.val < m + 1) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
        rw [hEq, card_filter_lt_of_shift (by omega)]; omega
      have hsum : ∑ i ∈ S,
          (Finset.univ.filter (fun j : Fin (m + 2) ↦ i.val < j.val ∧ j.val < m + 1)).card * 2 =
          ∑ k ∈ Finset.range m, k * 2 := by
        refine Finset.sum_bij (fun i _ ↦ m - i.val) (fun i hi ↦ ?_) (fun i₁ hi₁ i₂ hi₂ hEq ↦ ?_)
          (fun k hk ↦ ?_) (fun i hi ↦ by rw [hinner i hi])
        · rw [Finset.mem_filter] at hi; rw [Finset.mem_range]; omega
        · rw [Finset.mem_filter] at hi₁ hi₂; exact Fin.ext (by omega)
        · rw [Finset.mem_range] at hk
          exact ⟨⟨m - k, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
            by dsimp; omega⟩
      simpa only [Finset.sum_const, smul_eq_mul] using
        hsum.trans (by rw [← Finset.sum_mul, Finset.sum_range_id_mul_two])
    have htot : (∑ _i ∈ S, 2) +
        (∑ i ∈ S,
          ∑ _j ∈ Finset.univ.filter (fun j : Fin (m + 2) ↦ i.val < j.val ∧ j.val < m + 1), 2) =
        (m + 1) ^ 2 - (m + 1) := by
      rw [hdeg1, hdeg2]
      rcases m with _ | m'
      · simp
      · have hsub : (m' + 1 + 1) ^ 2 - (m' + 1 + 1) = (m' + 1 + 1) * (m' + 1) := by
          rw [sq]; exact (Nat.mul_sub_one (m' + 1 + 1) (m' + 1 + 1)).symm
        rw [hsub, show m' + 1 - 1 = m' from rfl]; ring
    rw [← htot]
    exact h1.mul h2

/-- Evaluating `MvPolynomial.formanekCommPoly n` on `t : Fin (n + 1) → R` in any commutative
ring `R`. -/
theorem aeval_formanekCommPoly {R : Type*} [CommRing R] (n : ℕ) (t : Fin (n + 1) → R) :
    aeval t (formanekCommPoly n) =
      (∏ i ∈ Finset.univ.filter (fun i : Fin (n + 1) ↦ 1 ≤ i.val ∧ i.val < n),
          (t 0 - t i) * (t (Fin.last n) - t i)) *
        ∏ i ∈ Finset.univ.filter (fun i : Fin (n + 1) ↦ 1 ≤ i.val ∧ i.val < n),
          ∏ j ∈ Finset.univ.filter (fun j : Fin (n + 1) ↦ i.val < j.val ∧ j.val < n),
            (t i - t j) ^ 2 := by
  simp [formanekCommPoly]

end MvPolynomial

namespace Algebra

section FormanekEval

variable {A : Type*} [Ring A]

/-- Noncommutative evaluation of a commutative monomial `e : Fin (n + 1) →₀ ℕ` at `X : A` and
`Y : Fin n → A`: $X^{e_0} Y_0 X^{e_1} Y_1 \cdots Y_{n-1} X^{e_n}$. -/
noncomputable def formanekMonomialEval (n : ℕ) (X : A) (Y : Fin n → A)
    (e : Fin (n + 1) →₀ ℕ) : A :=
  X ^ (e 0) * (List.ofFn fun i : Fin n ↦ Y i * X ^ (e i.succ)).prod

/-- Definitional expansion of `Algebra.formanekMonomialEval`. -/
theorem formanekMonomialEval_def (n : ℕ) (X : A) (Y : Fin n → A) (e : Fin (n + 1) →₀ ℕ) :
    formanekMonomialEval n X Y e =
      X ^ (e 0) * (List.ofFn fun i : Fin n ↦ Y i * X ^ (e i.succ)).prod := rfl

/-- Noncommutative evaluation of a commutative polynomial `p ∈ MvPolynomial (Fin (n + 1)) ℤ` at
`(X, Y)`. -/
noncomputable def formanekPolyEval (n : ℕ) (p : MvPolynomial (Fin (n + 1)) ℤ) (X : A)
    (Y : Fin n → A) : A :=
  ∑ e ∈ p.support, p.coeff e • formanekMonomialEval n X Y e

/-- Definitional expansion of `Algebra.formanekPolyEval`. -/
theorem formanekPolyEval_def (n : ℕ) (p : MvPolynomial (Fin (n + 1)) ℤ) (X : A) (Y : Fin n → A) :
    formanekPolyEval n p X Y =
      ∑ e ∈ p.support, p.coeff e • formanekMonomialEval n X Y e := rfl

/-- Cyclic shift of `Y : Fin n → α` by `k : Fin n`: `i ↦ Y (i + k)`. -/
def cyclicShift {α : Type*} {n : ℕ} (k : Fin n) (Y : Fin n → α) : Fin n → α :=
  fun i ↦ Y (i + k)

/-- Ring-level evaluation of Formanek's degree-`n` central polynomial at `X : A` and
`Y : Fin n → A`: sum over all cyclic shifts `k : Fin n` of `formanekPolyEval n (formanekCommPoly n)
X (cyclicShift k Y)`. -/
noncomputable def formanekEval (n : ℕ) (X : A) (Y : Fin n → A) : A :=
  ∑ k : Fin n, formanekPolyEval n (MvPolynomial.formanekCommPoly n) X (cyclicShift k Y)

/-- Definitional expansion of `Algebra.formanekEval`. -/
theorem formanekEval_def (n : ℕ) (X : A) (Y : Fin n → A) :
    formanekEval n X Y =
      ∑ k : Fin n, formanekPolyEval n (MvPolynomial.formanekCommPoly n) X (cyclicShift k Y) := rfl

/-- For `n = 0`, `Algebra.formanekEval 0 X Y = 0`. -/
@[simp]
theorem formanekEval_zero (X : A) (Y : Fin 0 → A) : formanekEval 0 X Y = 0 := by
  simp [formanekEval]

/-- For `n = 1`, `Algebra.formanekEval 1 X Y = Y 0`. -/
@[simp]
theorem formanekEval_one (X : A) (Y : Fin 1 → A) : formanekEval 1 X Y = Y 0 := by
  rw [formanekEval_def, MvPolynomial.formanekCommPoly_one, Fin.sum_univ_one, formanekPolyEval_def]
  have hsupp : (1 : MvPolynomial (Fin 2) ℤ).support = {0} := by
    rw [show (1 : MvPolynomial (Fin 2) ℤ) = MvPolynomial.monomial 0 1 from rfl,
      MvPolynomial.support_monomial, ite_eq_right_iff.mpr (by decide)]
  rw [hsupp, Finset.sum_singleton]
  have hc : (1 : MvPolynomial (Fin 2) ℤ).coeff 0 = 1 := by
    rw [MvPolynomial.coeff_one]; simp
  rw [hc, one_zsmul, formanekMonomialEval_def]
  simp [cyclicShift]

end FormanekEval

end Algebra

namespace RingHom

/-- Any ring homomorphism commutes with `Algebra.formanekMonomialEval`. -/
theorem map_formanekMonomialEval {A B : Type*} [Ring A] [Ring B] (f : A →+* B) (n : ℕ)
    (X : A) (Y : Fin n → A) (e : Fin (n + 1) →₀ ℕ) :
    f (Algebra.formanekMonomialEval n X Y e) =
      Algebra.formanekMonomialEval n (f X) (f ∘ Y) e := by
  rw [Algebra.formanekMonomialEval_def, Algebra.formanekMonomialEval_def, map_mul, map_pow,
    map_list_prod, List.map_ofFn]
  congr 2; ext i; simp

/-- Any ring homomorphism commutes with `Algebra.formanekPolyEval`. -/
theorem map_formanekPolyEval {A B : Type*} [Ring A] [Ring B] (f : A →+* B) (n : ℕ)
    (p : MvPolynomial (Fin (n + 1)) ℤ) (X : A) (Y : Fin n → A) :
    f (Algebra.formanekPolyEval n p X Y) = Algebra.formanekPolyEval n p (f X) (f ∘ Y) := by
  rw [Algebra.formanekPolyEval_def, Algebra.formanekPolyEval_def, map_sum]
  exact Finset.sum_congr rfl fun e _ ↦ by rw [map_zsmul, map_formanekMonomialEval]

/-- Any ring homomorphism commutes with `Algebra.formanekEval`. -/
theorem map_formanekEval {A B : Type*} [Ring A] [Ring B] (f : A →+* B) (n : ℕ)
    (X : A) (Y : Fin n → A) :
    f (Algebra.formanekEval n X Y) = Algebra.formanekEval n (f X) (f ∘ Y) := by
  rw [Algebra.formanekEval_def, Algebra.formanekEval_def, map_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [map_formanekPolyEval]; rfl

end RingHom

namespace Algebra

section MultilinearFormanek

private lemma fin_add_eq_iff_eq_sub {n : ℕ} (j k i : Fin n) : j + k = i ↔ j = i - k := by
  have : NeZero n := ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt)⟩
  exact ⟨fun h ↦ by rw [← h, add_sub_cancel_right], fun h ↦ by rw [h, sub_add_cancel]⟩

private lemma cyclicShift_update {α : Type*} {n : ℕ} [DecidableEq (Fin n)] (k : Fin n)
    (Y : Fin n → α) (i : Fin n) (u : α) :
    cyclicShift k (Function.update Y i u) = Function.update (cyclicShift k Y) (i - k) u := by
  ext j
  simp only [cyclicShift, Function.update_apply, fin_add_eq_iff_eq_sub]

private lemma formanekMonomialEval_update_add {A : Type*} [Ring A] (n : ℕ) [DecidableEq (Fin n)]
    (X : A) (Y : Fin n → A) (i : Fin n) (a b : A) (e : Fin (n + 1) →₀ ℕ) :
    formanekMonomialEval n X (Function.update Y i (a + b)) e =
      formanekMonomialEval n X (Function.update Y i a) e +
        formanekMonomialEval n X (Function.update Y i b) e := by
  rw [formanekMonomialEval_def, formanekMonomialEval_def, formanekMonomialEval_def, ← mul_add]
  congr 1
  have hupd : ∀ u : A, (fun j : Fin n ↦ Function.update Y i u j * X ^ (e j.succ)) =
      Function.update (fun j : Fin n ↦ Y j * X ^ (e j.succ)) i (u * X ^ (e i.succ)) := fun u ↦ by
    ext j; by_cases hji : j = i <;> simp [hji]
  rw [hupd (a + b), hupd a, hupd b, add_mul]
  simpa only [MultilinearMap.mkPiAlgebraFin_apply] using
    (MultilinearMap.mkPiAlgebraFin ℤ n A).map_update_add
      (fun j : Fin n ↦ Y j * X ^ (e j.succ)) i (a * X ^ (e i.succ)) (b * X ^ (e i.succ))

private lemma formanekMonomialEval_update_smul {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (n : ℕ) [DecidableEq (Fin n)] (X : A) (Y : Fin n → A) (i : Fin n) (r : R) (a : A)
    (e : Fin (n + 1) →₀ ℕ) :
    formanekMonomialEval n X (Function.update Y i (r • a)) e =
      r • formanekMonomialEval n X (Function.update Y i a) e := by
  rw [formanekMonomialEval_def, formanekMonomialEval_def, ← mul_smul_comm]
  congr 1
  have hupd : ∀ u : A, (fun j : Fin n ↦ Function.update Y i u j * X ^ (e j.succ)) =
      Function.update (fun j : Fin n ↦ Y j * X ^ (e j.succ)) i (u * X ^ (e i.succ)) := fun u ↦ by
    ext j; by_cases hji : j = i <;> simp [hji]
  rw [hupd (r • a), hupd a, smul_mul_assoc]
  simpa only [MultilinearMap.mkPiAlgebraFin_apply, RingHom.id_apply] using
    (MultilinearMap.mkPiAlgebraFin R n A).map_update_smul
      (fun j : Fin n ↦ Y j * X ^ (e j.succ)) i r (a * X ^ (e i.succ))

/-- Bundling `Algebra.formanekEval n X` as an `R`-multilinear map in the `n` variables
`Y : Fin n → A`. -/
noncomputable def formanekMultilinearMap (R : Type*) {A : Type*} [CommRing R] [Ring A]
    [Algebra R A] (n : ℕ) (X : A) :
    MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ A) A where
  toFun Y := formanekEval n X Y
  map_update_add' Y i a b := by
    rw [formanekEval_def, formanekEval_def, formanekEval_def, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [cyclicShift_update, cyclicShift_update, cyclicShift_update, formanekPolyEval_def,
      formanekPolyEval_def, formanekPolyEval_def, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun e _ ↦ by rw [formanekMonomialEval_update_add, smul_add]
  map_update_smul' Y i r a := by
    rw [RingHom.id_apply, formanekEval_def, formanekEval_def, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [cyclicShift_update, cyclicShift_update, formanekPolyEval_def, formanekPolyEval_def,
      Finset.smul_sum]
    exact Finset.sum_congr rfl fun e _ ↦ by
      rw [formanekMonomialEval_update_smul (R := R), smul_comm]

/-- Applying `Algebra.formanekMultilinearMap R n X` to `Y` yields `Algebra.formanekEval n X Y`. -/
@[simp]
theorem formanekMultilinearMap_apply {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (n : ℕ) (X : A) (Y : Fin n → A) :
    formanekMultilinearMap R n X Y = formanekEval n X Y := rfl

end MultilinearFormanek

end Algebra

namespace FreeAlgebra

/-- The `k`-th cyclic-shift summand of Formanek's universal polynomial in
`FreeAlgebra ℤ (Fin (n + 1))`, where variable `0` represents `x` and variables `i.succ` represent
`y_i`. -/
noncomputable def formanekShiftPoly (n : ℕ) (k : Fin n) : FreeAlgebra ℤ (Fin (n + 1)) :=
  Algebra.formanekPolyEval n (MvPolynomial.formanekCommPoly n) (FreeAlgebra.ι ℤ 0)
    (Algebra.cyclicShift k fun i : Fin n ↦ FreeAlgebra.ι ℤ i.succ)

/-- Definitional expansion of `FreeAlgebra.formanekShiftPoly`. -/
theorem formanekShiftPoly_def (n : ℕ) (k : Fin n) :
    formanekShiftPoly n k =
      Algebra.formanekPolyEval n (MvPolynomial.formanekCommPoly n) (FreeAlgebra.ι ℤ 0)
        (Algebra.cyclicShift k fun i : Fin n ↦ FreeAlgebra.ι ℤ i.succ) := rfl

/-- **Formanek's universal central polynomial** in `FreeAlgebra ℤ (Fin (n + 1))` (variable `0` is
`x`, variables `1, ..., n` are `y_0, ..., y_{n-1}`): `0` for `n = 0`, `ι ℤ 1` for `n = 1`, and for
all `n ≥ 1` the cyclic sum of the noncommutative evaluation of `MvPolynomial.formanekCommPoly n`. -/
noncomputable def formanekPoly (n : ℕ) : FreeAlgebra ℤ (Fin (n + 1)) :=
  ∑ k : Fin n, formanekShiftPoly n k

/-- Definitional expansion of `FreeAlgebra.formanekPoly`. -/
theorem formanekPoly_def (n : ℕ) :
    formanekPoly n = ∑ k : Fin n, formanekShiftPoly n k := rfl

/-- `FreeAlgebra.formanekPoly 0 = 0`. -/
@[simp]
theorem formanekPoly_zero : formanekPoly 0 = 0 := by
  simp [formanekPoly]

/-- `FreeAlgebra.formanekPoly 1 = FreeAlgebra.ι ℤ 1`. -/
@[simp]
theorem formanekPoly_one : formanekPoly 1 = FreeAlgebra.ι ℤ (1 : Fin 2) := by
  have h : formanekPoly 1 =
      Algebra.formanekEval 1 (FreeAlgebra.ι ℤ (0 : Fin 2))
        (fun i : Fin 1 ↦ FreeAlgebra.ι ℤ i.succ) := rfl
  rw [h, Algebra.formanekEval_one]
  rfl

/-- Lifting `FreeAlgebra.formanekPoly n` over `ℤ` along `Fin.cons X Y` equals
`Algebra.formanekEval n X Y`. -/
theorem lift_formanekPoly {A : Type*} [Ring A] (n : ℕ) (X : A) (Y : Fin n → A) :
    FreeAlgebra.lift ℤ (Fin.cons X Y) (formanekPoly n) = Algebra.formanekEval n X Y := by
  change (FreeAlgebra.lift ℤ (Fin.cons X Y)).toRingHom
    (Algebra.formanekEval n (FreeAlgebra.ι ℤ 0) (fun i : Fin n ↦ FreeAlgebra.ι ℤ i.succ)) = _
  rw [RingHom.map_formanekEval]
  congr 1
  · simp
  · ext i; simp

/-- Lifting the base-changed Formanek polynomial `mapRingHom (Int.castRingHom R) (formanekPoly n)`
along `v : Fin (n + 1) → A` in an `R`-algebra `A` equals
`Algebra.formanekEval n (v 0) (fun i ↦ v i.succ)`. -/
@[simp]
theorem lift_mapRingHom_formanekPoly {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (n : ℕ) (v : Fin (n + 1) → A) :
    FreeAlgebra.lift R v (mapRingHom (Int.castRingHom R) (formanekPoly n)) =
      Algebra.formanekEval n (v 0) (fun i : Fin n ↦ v i.succ) := by
  rw [lift_mapRingHom_intCast]
  have hv : v = Fin.cons (v 0) (fun i : Fin n ↦ v i.succ) := by
    ext j; refine Fin.cases ?_ (fun i ↦ ?_) j <;> simp
  conv_lhs => rw [hv]
  exact lift_formanekPoly n (v 0) (fun i : Fin n ↦ v i.succ)

private def formanekMonomialWord (n : ℕ) (k : Fin n) (e : Fin (n + 1) →₀ ℕ) :
    List (Fin (n + 1)) :=
  List.replicate (e 0) 0 ++
    ((List.ofFn fun i : Fin n ↦ (i + k).succ :: List.replicate (e i.succ) 0).flatten)

private lemma formanekMonomialEval_ι_eq (n : ℕ) (k : Fin n) (e : Fin (n + 1) →₀ ℕ) :
    Algebra.formanekMonomialEval n (FreeAlgebra.ι ℤ (0 : Fin (n + 1)))
      (Algebra.cyclicShift k fun i : Fin n ↦ FreeAlgebra.ι ℤ i.succ) e =
      ((formanekMonomialWord n k e).map (FreeAlgebra.ι ℤ)).prod := by
  rw [Algebra.formanekMonomialEval_def, formanekMonomialWord, List.map_append, List.prod_append,
    List.map_replicate, List.prod_replicate]
  congr 1
  rw [List.map_flatten, List.prod_flatten, List.map_ofFn]
  congr 1
  refine List.ext_getElem (by simp) fun j hj₁ hj₂ ↦ ?_
  simp only [List.length_ofFn] at hj₁
  simp [Algebra.cyclicShift, List.map_replicate, List.prod_replicate]

private lemma count_zero_formanekMonomialWord (n : ℕ) (k : Fin n) (e : Fin (n + 1) →₀ ℕ) :
    (formanekMonomialWord n k e).count (0 : Fin (n + 1)) = ∑ t : Fin (n + 1), e t := by
  rw [formanekMonomialWord, List.count_append, List.count_replicate_self, List.count_flatten,
    List.map_ofFn, List.sum_ofFn, Fin.sum_univ_succ]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change List.count (0 : Fin (n + 1)) ((i + k).succ :: List.replicate (e i.succ) 0) = e i.succ
  rw [List.count_cons, List.count_replicate_self]
  simp [Fin.succ_ne_zero]

private lemma count_succ_formanekMonomialWord (n : ℕ) (k : Fin n) (e : Fin (n + 1) →₀ ℕ)
    (j : Fin n) :
    (formanekMonomialWord n k e).count j.succ = 1 := by
  have : NeZero n := ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt j.isLt)⟩
  have hrep0 : ∀ m : ℕ, (List.replicate m (0 : Fin (n + 1))).count j.succ = 0 := fun m ↦
    List.count_eq_zero.mpr (fun h ↦ Fin.succ_ne_zero j (List.eq_of_mem_replicate h))
  rw [formanekMonomialWord, List.count_append, hrep0, zero_add, List.count_flatten, List.map_ofFn,
    List.sum_ofFn]
  have hterm : ∀ i : Fin n,
      (List.count j.succ ∘ fun i : Fin n ↦ (i + k).succ :: List.replicate (e i.succ) 0) i =
        if i = j - k then 1 else 0 := fun i ↦ by
    change List.count j.succ ((i + k).succ :: List.replicate (e i.succ) 0) = _
    rw [List.count_cons, hrep0, zero_add]
    have hiff : (i + k).succ = j.succ ↔ i = j - k := by
      rw [Fin.succ_inj]
      exact ⟨fun h ↦ by rw [← h, add_sub_cancel_right], fun h ↦ by rw [h, sub_add_cancel]⟩
    by_cases h : i = j - k <;> simp [h, hiff]
  simp_rw [hterm]
  simp

private lemma wordCoeff_zsmul {X : Type*} (k : ℤ) (f : FreeAlgebra ℤ X) (w : FreeMonoid X) :
    wordCoeff (k • f) w = k * wordCoeff f w := by
  have h : (k • f : FreeAlgebra ℤ X) = (k : ℤ) • f := rfl
  change wordCoeff ((k : ℤ) • f) w = k * wordCoeff f w
  exact wordCoeff_smul k f w

/-- Every word in the support of `FreeAlgebra.formanekPoly n` contains variable `0` (`x`) exactly
`n ^ 2 - n` times. -/
theorem wordCoeff_formanekPoly_degree_zero (n : ℕ) {w : FreeMonoid (Fin (n + 1))}
    (hw : wordCoeff (formanekPoly n) w ≠ 0) :
    w.toList.count (0 : Fin (n + 1)) = n ^ 2 - n := by
  by_contra hne
  apply hw
  rw [formanekPoly_def, wordCoeff_sum]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [formanekShiftPoly_def, Algebra.formanekPolyEval_def, wordCoeff_sum]
  refine Finset.sum_eq_zero fun e he ↦ ?_
  rw [wordCoeff_zsmul, formanekMonomialEval_ι_eq, wordCoeff_list_prod_map_ι]
  have hdeg : ∑ t : Fin (n + 1), e t = n ^ 2 - n := by
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using
      (MvPolynomial.isHomogeneous_formanekCommPoly n) (MvPolynomial.mem_support_iff.mp he)
  have hlist_ne : w.toList ≠ formanekMonomialWord n k e := fun hEq ↦
    hne (by rw [hEq, count_zero_formanekMonomialWord, hdeg])
  simp [hlist_ne]

/-- Every word in the support of `FreeAlgebra.formanekPoly n` is multilinear in `y_0, ..., y_{n-1}`,
i.e. contains each generator `j.succ` (`j : Fin n`) with multiplicity exactly `1`. -/
theorem wordCoeff_formanekPoly_count_succ (n : ℕ) {w : FreeMonoid (Fin (n + 1))}
    (hw : wordCoeff (formanekPoly n) w ≠ 0) (j : Fin n) :
    w.toList.count j.succ = 1 := by
  by_contra hne
  apply hw
  rw [formanekPoly_def, wordCoeff_sum]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [formanekShiftPoly_def, Algebra.formanekPolyEval_def, wordCoeff_sum]
  refine Finset.sum_eq_zero fun e _ ↦ ?_
  rw [wordCoeff_zsmul, formanekMonomialEval_ι_eq, wordCoeff_list_prod_map_ι]
  have hlist_ne : w.toList ≠ formanekMonomialWord n k e := fun hEq ↦
    hne (by rw [hEq, count_succ_formanekMonomialWord])
  simp [hlist_ne]

/-- `FreeAlgebra.formanekPoly n` has zero constant term for every `n : ℕ`. -/
@[simp]
theorem wordCoeff_one_formanekPoly (n : ℕ) : wordCoeff (formanekPoly n) 1 = 0 := by
  rcases n with _ | m
  · simp
  · by_contra hne
    have hcount := wordCoeff_formanekPoly_count_succ (m + 1) hne 0
    simp at hcount

end FreeAlgebra

/-! ### 3. Diagonal Evaluation, Generic Matrix Centrality, and Lower-Rank Vanishing -/

namespace Matrix

section DiagonalEval

private lemma diagonal_pow_mul_single {R : Type*} [CommRing R] {m : ℕ}
    (d : Fin m → R) (e : ℕ) (a b : Fin m) :
    (Matrix.diagonal d) ^ e * Matrix.single a b (1 : R) =
      (d a ^ e) • Matrix.single a b (1 : R) := by
  ext i j
  rw [Matrix.diagonal_pow, Matrix.diagonal_mul, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
  by_cases hi : a = i
  · subst hi; simp
  · simp [hi]

private lemma single_mul_diagonal_pow {R : Type*} [CommRing R] {m : ℕ}
    (d : Fin m → R) (e : ℕ) (a b : Fin m) :
    Matrix.single a b (1 : R) * (Matrix.diagonal d) ^ e =
      (d b ^ e) • Matrix.single a b (1 : R) := by
  ext i j
  rw [Matrix.diagonal_pow, Matrix.mul_diagonal, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
  by_cases hj : b = j
  · subst hj; simp
  · simp [hj]

private lemma list_prod_single_mul_diagonal_pow {R : Type*} [CommRing R] {m : ℕ}
    (d : Fin m → R) :
    ∀ (n' : ℕ) (a b : Fin (n' + 1) → Fin m) (e : Fin (n' + 1) → ℕ),
      (List.ofFn fun i : Fin (n' + 1) ↦
          Matrix.single (a i) (b i) (1 : R) * (Matrix.diagonal d) ^ e i).prod =
        if ∀ i : Fin n', b i.castSucc = a i.succ then
          (∏ i : Fin (n' + 1), d (b i) ^ e i) •
            Matrix.single (a 0) (b (Fin.last n')) (1 : R)
        else 0
  | 0, a, b, e => by
    simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one,
      single_mul_diagonal_pow]
    have hvac : ∀ i : Fin 0, b i.castSucc = a i.succ := fun i ↦ Fin.elim0 i
    simp [hvac]
  | n' + 1, a, b, e => by
    rw [List.ofFn_succ, List.prod_cons,
      list_prod_single_mul_diagonal_pow d n' (fun i ↦ a i.succ) (fun i ↦ b i.succ)
        (fun i ↦ e i.succ),
      single_mul_diagonal_pow]
    by_cases htail : ∀ i : Fin n', b i.castSucc.succ = a i.succ.succ
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd htail h), Algebra.smul_mul_assoc,
        Algebra.mul_smul_comm, smul_smul]
      by_cases h0 : b 0 = a 1
      · have hall : ∀ i : Fin (n' + 1), b i.castSucc = a i.succ := fun i ↦
          Fin.cases h0 (fun j ↦ htail j) i
        have hprod : d (b 0) ^ e 0 * ∏ i : Fin (n' + 1), d (b i.succ) ^ e i.succ =
            ∏ i : Fin (n' + 2), d (b i) ^ e i :=
          (Fin.prod_univ_succ fun i : Fin (n' + 2) ↦ d (b i) ^ e i).symm
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hall h), show Fin.succ (0 : Fin (n' + 1)) = 1
          from rfl, ← h0, Matrix.single_mul_single_same, mul_one, hprod]
        rfl
      · have hnotall : ¬ ∀ i : Fin (n' + 1), b i.castSucc = a i.succ := fun hall ↦ h0 (hall 0)
        have hmul0 : Matrix.single (a 0) (b 0) (1 : R) *
            Matrix.single (a 1) (b (Fin.last n').succ) (1 : R) = 0 := by
          ext i j
          rw [Matrix.mul_apply, Matrix.zero_apply]
          refine Finset.sum_eq_zero fun k _ ↦ ?_
          by_cases hk : b 0 = k
          · have hk1 : a 1 ≠ k := fun h ↦ h0 (hk.trans h.symm)
            simp [Matrix.single_apply, hk1]
          · simp [Matrix.single_apply, hk]
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnotall),
          show Fin.succ (0 : Fin (n' + 1)) = 1 from rfl, hmul0, smul_zero]
    · have hnotall : ¬ ∀ i : Fin (n' + 1), b i.castSucc = a i.succ :=
        fun hall ↦ htail (fun j ↦ hall j.succ)
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h htail),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hnotall), mul_zero]

private lemma formanekPolyEval_diagonal_single {R : Type*} [CommRing R] {m n : ℕ} (hn : 1 ≤ n)
    (p : MvPolynomial (Fin (n + 1)) ℤ) (d : Fin m → R) (a b : Fin n → Fin m) :
    Algebra.formanekPolyEval n p (Matrix.diagonal d)
        (fun i ↦ Matrix.single (a i) (b i) (1 : R)) =
      if ∀ i : Fin (n - 1), b ⟨i.val, by omega⟩ = a ⟨i.val + 1, by omega⟩ then
        MvPolynomial.aeval
          (Fin.cons (d (a ⟨0, by omega⟩)) (fun i : Fin n ↦ d (b i))) p •
          Matrix.single (a ⟨0, by omega⟩) (b ⟨n - 1, by omega⟩) (1 : R)
      else 0 := by
  obtain ⟨n', rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Algebra.formanekPolyEval_def]
  have hcond : (∀ i : Fin (n' + 1 - 1), b ⟨i.val, by omega⟩ = a ⟨i.val + 1, by omega⟩) ↔
      (∀ i : Fin n', b i.castSucc = a i.succ) :=
    ⟨fun h i ↦ h ⟨i.val, by omega⟩, fun h i ↦ h ⟨i.val, by omega⟩⟩
  by_cases hchain : ∀ i : Fin n', b i.castSucc = a i.succ
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd (hcond.mpr hchain) h)]
    have hmon : ∀ e : Fin (n' + 2) →₀ ℕ,
        Algebra.formanekMonomialEval (n' + 1) (Matrix.diagonal d)
          (fun i ↦ Matrix.single (a i) (b i) (1 : R)) e =
        (d (a 0) ^ e 0 * ∏ i : Fin (n' + 1), d (b i) ^ e i.succ) •
          Matrix.single (a 0) (b (Fin.last n')) (1 : R) := fun e ↦ by
      rw [Algebra.formanekMonomialEval_def,
        list_prod_single_mul_diagonal_pow d n' a b (fun i ↦ e i.succ),
        ite_eq_left_iff.mpr (fun h ↦ absurd hchain h), Algebra.mul_smul_comm,
        diagonal_pow_mul_single, smul_smul, mul_comm]
    simp_rw [hmon, ← Int.cast_smul_eq_zsmul R, smul_smul, ← Finset.sum_smul]
    congr 1
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    have hprod : ∏ i : Fin (n' + 2),
        Fin.cons (d (a ⟨0, by omega⟩)) (fun i : Fin (n' + 1) ↦ d (b i)) i ^ e i =
        d (a 0) ^ e 0 * ∏ i : Fin (n' + 1), d (b i) ^ e i.succ := by
      rw [Fin.prod_univ_succ]; rfl
    rw [hprod]
    simp
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd (hcond.mp h) hchain)]
    refine Finset.sum_eq_zero fun e _ ↦ ?_
    rw [Algebra.formanekMonomialEval_def,
      list_prod_single_mul_diagonal_pow d n' a b (fun i ↦ e i.succ),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hchain), mul_zero, smul_zero]

private lemma aeval_formanekCommPoly_eq_zero_of_pair {R : Type*} [CommRing R] {m n : ℕ}
    (d : Fin m → R) (t : Fin (n + 1) → Fin m) {u v : Fin (n + 1)}
    (huv_lt : u.val < v.val) (huv_eq : t u = t v) (hnot_ends : ¬ (u.val = 0 ∧ v.val = n)) :
    MvPolynomial.aeval (d ∘ t) (MvPolynomial.formanekCommPoly n) = 0 := by
  rw [MvPolynomial.aeval_formanekCommPoly]
  by_cases hu0 : u.val = 0
  · have hu_zero : u = 0 := Fin.ext hu0
    have hv_mem : v ∈ Finset.univ.filter (fun i : Fin (n + 1) ↦ 1 ≤ i.val ∧ i.val < n) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, by omega⟩
    have hfac : ((d ∘ t) 0 - (d ∘ t) v) * ((d ∘ t) (Fin.last n) - (d ∘ t) v) = 0 := by
      rw [← hu_zero]; simp [huv_eq]
    rw [Finset.prod_eq_zero hv_mem hfac, zero_mul]
  · by_cases hvn : v.val = n
    · have hv_last : v = Fin.last n := Fin.ext hvn
      have hu_mem : u ∈ Finset.univ.filter (fun i : Fin (n + 1) ↦ 1 ≤ i.val ∧ i.val < n) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, by omega⟩
      have hfac : ((d ∘ t) 0 - (d ∘ t) u) * ((d ∘ t) (Fin.last n) - (d ∘ t) u) = 0 := by
        rw [← hv_last]; simp [huv_eq]
      rw [Finset.prod_eq_zero hu_mem hfac, zero_mul]
    · have hu_mem : u ∈ Finset.univ.filter (fun i : Fin (n + 1) ↦ 1 ≤ i.val ∧ i.val < n) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, by omega⟩
      have hv_mem : v ∈ Finset.univ.filter (fun j : Fin (n + 1) ↦ u.val < j.val ∧ j.val < n) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv_lt, by omega⟩
      have houter :
          (∏ i ∈ Finset.univ.filter (fun i : Fin (n + 1) ↦ 1 ≤ i.val ∧ i.val < n),
            ∏ j ∈ Finset.univ.filter (fun j : Fin (n + 1) ↦ i.val < j.val ∧ j.val < n),
              ((d ∘ t) i - (d ∘ t) j) ^ 2) = 0 :=
        Finset.prod_eq_zero hu_mem (Finset.prod_eq_zero hv_mem (by simp [huv_eq]))
      rw [houter, mul_zero]

private lemma aeval_formanekCommPoly_eq_zero_of_not_inj {R : Type*} [CommRing R] {m n : ℕ}
    (d : Fin m → R) (t : Fin (n + 1) → Fin m)
    (hnot : ¬ Function.Injective (fun i : Fin n ↦ t i.castSucc)) :
    MvPolynomial.aeval (d ∘ t) (MvPolynomial.formanekCommPoly n) = 0 := by
  rw [Function.Injective] at hnot; push Not at hnot
  obtain ⟨u, v, huv_eq, huv_ne⟩ := hnot
  rcases Nat.lt_or_gt.mp (Fin.val_ne_of_ne huv_ne) with hlt | hgt
  · exact aeval_formanekCommPoly_eq_zero_of_pair d t (u := u.castSucc) (v := v.castSucc)
      hlt huv_eq (by simp; omega)
  · exact aeval_formanekCommPoly_eq_zero_of_pair d t (u := v.castSucc) (v := u.castSucc)
      hgt huv_eq.symm (by simp; omega)

private lemma prod_lt_sq_perm {R : Type*} [CommRing R] {n : ℕ} (d : Fin n → R)
    (σ : Equiv.Perm (Fin n)) :
    (∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ i.val < j.val), (d (σ i) -
        d (σ j)) ^ 2) =
      ∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ i.val < j.val), (d i - d j) ^ 2 := by
  classical
  let P : Finset (Fin n × Fin n) := Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1.val < p.2.val)
  have hflat : ∀ g : Fin n → Fin n,
      (∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ i.val < j.val), (d (g i) -
          d (g j)) ^ 2) =
        ∏ p ∈ P, (d (g p.1) - d (g p.2)) ^ 2 := fun g ↦ by
    rw [Finset.prod_sigma']
    refine Finset.prod_bij (fun s _ ↦ (s.1, s.2))
      (fun s hs ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (Finset.mem_filter.mp (Finset.mem_sigma.mp hs).2).2⟩)
      (fun s₁ _ s₂ _ hEq ↦ by
        cases s₁; cases s₂; simp only [Prod.mk.injEq] at hEq; cases hEq.1; cases hEq.2; rfl)
      (fun p hp ↦ ⟨⟨p.1, p.2⟩,
        Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩⟩, rfl⟩)
      (fun _ _ ↦ rfl)
  rw [hflat σ, show (∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ i.val < j.val),
      (d i - d j) ^ 2) = ∏ p ∈ P, (d p.1 - d p.2) ^ 2 from hflat id]
  let mapP : Fin n × Fin n → Fin n × Fin n := fun p ↦
    if (σ p.1).val < (σ p.2).val then (σ p.1, σ p.2) else (σ p.2, σ p.1)
  refine Finset.prod_bij (fun p _ ↦ mapP p) (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ hEq ↦ ?_)
    (fun q hq ↦ ?_) (fun p _ ↦ ?_)
  · rw [Finset.mem_filter] at hp ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    have hne : (σ p.1).val ≠ (σ p.2).val :=
      Fin.val_ne_of_ne (fun h ↦ absurd (σ.injective h) (Fin.ne_of_lt hp.2))
    dsimp only [mapP]; split_ifs with h
    · exact h
    · dsimp only; omega
  · rw [Finset.mem_filter] at hp₁ hp₂
    dsimp only [mapP] at hEq
    split_ifs at hEq with h₁ h₂ h₂
    · exact Prod.ext (σ.injective (congrArg Prod.fst hEq)) (σ.injective (congrArg Prod.snd hEq))
    · have h1 := σ.injective (congrArg Prod.fst hEq)
      have h2 := σ.injective (congrArg Prod.snd hEq)
      omega
    · have h1 := σ.injective (congrArg Prod.fst hEq)
      have h2 := σ.injective (congrArg Prod.snd hEq)
      omega
    · exact Prod.ext (σ.injective (congrArg Prod.snd hEq)) (σ.injective (congrArg Prod.fst hEq))
  · rw [Finset.mem_filter] at hq
    have hqlt : q.1.val < q.2.val := hq.2
    have hne : (σ.symm q.1).val ≠ (σ.symm q.2).val :=
      Fin.val_ne_of_ne (fun h ↦ absurd (σ.symm.injective h) (Fin.ne_of_lt hqlt))
    by_cases hlt : (σ.symm q.1).val < (σ.symm q.2).val
    · refine ⟨(σ.symm q.1, σ.symm q.2), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, ?_⟩
      dsimp only [mapP]
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply,
        ite_eq_left_iff.mpr (fun h ↦ absurd hqlt h)]
    · refine ⟨(σ.symm q.2, σ.symm q.1),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩, ?_⟩
      dsimp only [mapP]
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply,
        ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))]
  · dsimp only [mapP]; split_ifs
    · rfl
    · ring

private lemma aeval_formanekCommPoly_of_bijective {R : Type*} [CommRing R] {n : ℕ}
    (d : Fin n → R) (t : Fin (n + 1) → Fin n) (h0n : t 0 = t (Fin.last n))
    (hinj : Function.Injective (fun i : Fin n ↦ t i.castSucc)) :
    MvPolynomial.aeval (d ∘ t) (MvPolynomial.formanekCommPoly n) =
      ∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ i.val < j.val), (d i - d j) ^ 2 := by
  classical
  rw [MvPolynomial.aeval_formanekCommPoly]
  let σ : Equiv.Perm (Fin n) :=
    Equiv.ofBijective (fun i : Fin n ↦ t i.castSucc) (Finite.injective_iff_bijective.mp hinj)
  have hσ : ∀ i : Fin n, t i.castSucc = σ i := fun _ ↦ rfl
  rcases n with _ | m
  · simp
  · have hpart1 :
        ∏ i ∈ Finset.univ.filter (fun i : Fin (m + 2) ↦ 1 ≤ i.val ∧ i.val < m + 1),
          ((d ∘ t) 0 - (d ∘ t) i) * ((d ∘ t) (Fin.last (m + 1)) - (d ∘ t) i) =
        ∏ j ∈ Finset.univ.filter (fun j : Fin (m + 1) ↦ 0 < j.val), (d (σ 0) - d (σ j)) ^ 2 := by
      refine Finset.prod_bij (fun i hi ↦ ⟨i.val, (Finset.mem_filter.mp hi).2.2⟩)
        (fun i hi ↦ Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, by have := (Finset.mem_filter.mp hi).2; dsimp; omega⟩)
        (fun _ _ _ _ hEq ↦ Fin.ext (by simpa using congrArg Fin.val hEq))
        (fun j hj ↦ ⟨j.castSucc, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, by have := (Finset.mem_filter.mp hj).2; simp; omega⟩, Fin.ext rfl⟩)
        (fun i hi ↦ ?_)
      have hti : t i = σ ⟨i.val, (Finset.mem_filter.mp hi).2.2⟩ := by rw [← hσ]; congr 1
      have ht0 : t 0 = σ 0 := hσ 0
      simp only [Function.comp_apply, ← h0n, ht0, hti, sq]
    have hpart2 :
        ∏ i ∈ Finset.univ.filter (fun i : Fin (m + 2) ↦ 1 ≤ i.val ∧ i.val < m + 1),
          ∏ j ∈ Finset.univ.filter (fun j : Fin (m + 2) ↦ i.val < j.val ∧ j.val < m + 1),
            ((d ∘ t) i - (d ∘ t) j) ^ 2 =
        ∏ i ∈ Finset.univ.filter (fun i : Fin (m + 1) ↦ 0 < i.val),
          ∏ j ∈ Finset.univ.filter (fun j : Fin (m + 1) ↦ i.val < j.val),
            (d (σ i) - d (σ j)) ^ 2 := by
      refine Finset.prod_bij (fun i hi ↦ ⟨i.val, (Finset.mem_filter.mp hi).2.2⟩)
        (fun i hi ↦ Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, by have := (Finset.mem_filter.mp hi).2; dsimp; omega⟩)
        (fun _ _ _ _ hEq ↦ Fin.ext (by simpa using congrArg Fin.val hEq))
        (fun i hi ↦ ⟨i.castSucc, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, by have := (Finset.mem_filter.mp hi).2; simp; omega⟩, Fin.ext rfl⟩)
        (fun i hi ↦ ?_)
      refine Finset.prod_bij (fun j hj ↦ ⟨j.val, (Finset.mem_filter.mp hj).2.2⟩)
        (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2.1⟩)
        (fun _ _ _ _ hEq ↦ Fin.ext (by simpa using congrArg Fin.val hEq))
        (fun j hj ↦ ⟨j.castSucc,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              (Finset.mem_filter.mp hj).2, j.isLt⟩, Fin.ext rfl⟩)
        (fun j hj ↦ ?_)
      have hti : t i = σ ⟨i.val, (Finset.mem_filter.mp hi).2.2⟩ := by rw [← hσ]; congr 1
      have htj : t j = σ ⟨j.val, (Finset.mem_filter.mp hj).2.2⟩ := by rw [← hσ]; congr 1
      simp only [Function.comp_apply, hti, htj]
    rw [hpart1, hpart2]
    have hmerge :
        (∏ j ∈ Finset.univ.filter (fun j : Fin (m + 1) ↦ 0 < j.val), (d (σ 0) - d (σ j)) ^ 2) *
          (∏ i ∈ Finset.univ.filter (fun i : Fin (m + 1) ↦ 0 < i.val),
            ∏ j ∈ Finset.univ.filter (fun j : Fin (m +
                1) ↦ i.val < j.val), (d (σ i) - d (σ j)) ^ 2) =
        ∏ i : Fin (m + 1), ∏ j ∈ Finset.univ.filter (fun j : Fin (m + 1) ↦ i.val < j.val),
          (d (σ i) - d (σ j)) ^ 2 := by
      let F : Fin (m + 1) → R := fun i ↦
        ∏ j ∈ Finset.univ.filter (fun j : Fin (m + 1) ↦ i.val < j.val), (d (σ i) - d (σ j)) ^ 2
      have hsplit : (Finset.univ : Finset (Fin (m + 1))) =
          insert 0 (Finset.univ.filter (fun i : Fin (m + 1) ↦ 0 < i.val)) := by
        ext i; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and,
          true_iff, Fin.ext_iff, Fin.val_zero]; omega
      change F 0 * ∏ i ∈ Finset.univ.filter (fun i : Fin (m + 1) ↦ 0 < i.val), F i =
        ∏ i ∈ (Finset.univ : Finset (Fin (m + 1))), F i
      conv_rhs => rw [hsplit, Finset.prod_insert (by simp)]
    rw [hmerge, prod_lt_sq_perm]

private lemma fin_add_one_val_lt {n : ℕ} [NeZero n] (r : Fin n) (hr : r.val + 1 < n) :
    r + 1 = ⟨r.val + 1, hr⟩ := by
  ext
  simp only [Fin.val_add, Fin.val_one']
  rw [Nat.mod_eq_of_lt (show 1 < n by omega), Nat.mod_eq_of_lt hr]

private lemma fin_last_add_one {n : ℕ} [NeZero n] :
    (⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ : Fin n) + 1 = 0 := by
  ext
  have hn : 1 ≤ n := NeZero.pos n
  simp only [Fin.val_add, Fin.val_one', Fin.val_zero]
  rcases eq_or_ne n 1 with rfl | hn1
  · simp
  · rw [Nat.mod_eq_of_lt (show 1 < n by omega), Nat.sub_add_cancel hn, Nat.mod_self]

private lemma cons_castSucc_eq_shift {n : ℕ} [NeZero n] {a b : Fin n → Fin n} (k : Fin n)
    (hchain : ∀ r : Fin n, b r = a (r + 1)) (i : Fin n) :
    Fin.cons (α := fun _ ↦ Fin n) (a k) (fun r : Fin n ↦ b (r + k)) i.castSucc = a (i + k) := by
  rcases Nat.eq_zero_or_pos i.val with hi0 | hipos
  · have hi : i = 0 := Fin.ext hi0
    subst hi; simp
  · have hi_succ : i.castSucc = (⟨i.val - 1, by omega⟩ : Fin n).succ := by ext; simp; omega
    rw [hi_succ, Fin.cons_succ, hchain, add_right_comm,
      fin_add_one_val_lt ⟨i.val - 1, by omega⟩ (by dsimp; omega)]
    congr 2; ext; dsimp; omega

private lemma formanekEval_diagonal_single_cycle {R : Type*} [CommRing R] {n : ℕ} [NeZero n]
    (d : Fin n → R) (a b : Fin n → Fin n)
    (hchain : ∀ r : Fin n, b r = a (r + 1)) (hainj : Function.Injective a) :
    Algebra.formanekEval n (Matrix.diagonal d) (fun r ↦ Matrix.single (a r) (b r) (1 : R)) =
      (∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ i.val < j.val), (d i - d j) ^ 2) •
        (1 : Matrix (Fin n) (Fin n) R) := by
  classical
  have hn1 : 1 ≤ n := NeZero.pos n
  rw [Algebra.formanekEval_def]
  have hterm : ∀ k : Fin n,
      Algebra.formanekPolyEval n (MvPolynomial.formanekCommPoly n) (Matrix.diagonal d)
        (Algebra.cyclicShift k fun r ↦ Matrix.single (a r) (b r) (1 : R)) =
      (∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ i.val < j.val), (d i - d j) ^ 2) •
        Matrix.single (a k) (a k) (1 : R) := fun k ↦ by
    have hfun : (Algebra.cyclicShift k fun r ↦ Matrix.single (a r) (b r) (1 : R)) =
        fun r ↦ Matrix.single (a (r + k)) (b (r + k)) (1 : R) := rfl
    rw [hfun, formanekPolyEval_diagonal_single hn1]
    have hstep : ∀ i : Fin (n - 1),
        b (⟨i.val, by omega⟩ + k) = a (⟨i.val + 1, by omega⟩ + k) := fun i ↦ by
      rw [hchain, add_right_comm, fin_add_one_val_lt ⟨i.val, by omega⟩ (by dsimp; omega)]
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hstep h)]
    have hlast : b (⟨n - 1, by omega⟩ + k) = a k := by
      rw [hchain, add_right_comm, fin_last_add_one, zero_add]
    rw [show (⟨0, by omega⟩ : Fin n) + k = k from zero_add k, hlast]
    let t : Fin (n + 1) → Fin n := Fin.cons (a k) (fun r : Fin n ↦ b (r + k))
    have ht0 : t 0 = t (Fin.last n) := by
      simp only [t, Fin.cons_zero]
      rw [show Fin.last n = (⟨n - 1, by omega⟩ : Fin n).succ from Fin.ext (by simp; omega),
        Fin.cons_succ, hlast]
    have htinj : Function.Injective (fun i : Fin n ↦ t i.castSucc) := by
      have hteq : ∀ i : Fin n, t i.castSucc = a (i + k) := cons_castSucc_eq_shift k hchain
      simp_rw [hteq]
      exact fun _ _ hEq ↦ add_right_cancel (hainj hEq)
    have hcomp : Fin.cons (d (a k)) (fun r : Fin n ↦ d (b (r + k))) = d ∘ t := by
      ext i; refine Fin.cases rfl (fun _ ↦ rfl) i
    rw [hcomp, aeval_formanekCommPoly_of_bijective d t ht0 htinj]
  simp_rw [hterm, ← Finset.smul_sum]
  congr 1
  let e : Equiv.Perm (Fin n) := Equiv.ofBijective a (Finite.injective_iff_bijective.mp hainj)
  have hsum : (∑ k : Fin n, Matrix.single (a k) (a k) (1 : R)) =
      ∑ i : Fin n, Matrix.single i i (1 : R) :=
    Equiv.sum_comp e (fun i : Fin n ↦ Matrix.single i i (1 : R))
  rw [hsum]
  ext i j
  simp only [Matrix.sum_apply, Matrix.single_apply, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij; simp
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hij)]
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd (h.1.symm.trans h.2) hij)]

private lemma formanekEval_diagonal_single_is_scalar {R : Type*} [CommRing R] {n : ℕ}
    (d : Fin n → R) (a b : Fin n → Fin n) :
    ∃ c : R,
      Algebra.formanekEval n (Matrix.diagonal d) (fun r ↦ Matrix.single (a r) (b r) (1 : R)) =
        c • (1 : Matrix (Fin n) (Fin n) R) := by
  classical
  rcases eq_or_ne n 0 with rfl | hn
  · exact ⟨0, Subsingleton.elim _ _⟩
  · have : NeZero n := ⟨hn⟩
    have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn
    by_cases hcyc : (∀ r : Fin n, b r = a (r + 1)) ∧ Function.Injective a
    · exact ⟨_, formanekEval_diagonal_single_cycle d a b hcyc.1 hcyc.2⟩
    · refine ⟨0, ?_⟩
      rw [zero_smul, Algebra.formanekEval_def]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hfun : (Algebra.cyclicShift k fun r ↦ Matrix.single (a r) (b r) (1 : R)) =
          fun r ↦ Matrix.single (a (r + k)) (b (r + k)) (1 : R) := rfl
      rw [hfun, formanekPolyEval_diagonal_single hn1]
      split_ifs with hstep
      · rw [show (⟨0, by omega⟩ : Fin n) + k = k from zero_add k]
        let t : Fin (n + 1) → Fin n := Fin.cons (a k) (fun r : Fin n ↦ b (r + k))
        have hcomp : Fin.cons (d (a k)) (fun r : Fin n ↦ d (b (r + k))) = d ∘ t := by
          ext i; refine Fin.cases rfl (fun _ ↦ rfl) i
        rw [hcomp]
        by_cases hclose : b (⟨n - 1, by omega⟩ + k) = a k
        · have hall : ∀ r : Fin n, b r = a (r + 1) := by
            intro r
            let s : Fin n := r - k
            have hrs : s + k = r := sub_add_cancel r k
            rw [← hrs]
            by_cases hs : s.val < n - 1
            · have h1 := hstep ⟨s.val, hs⟩
              rw [show (⟨s.val, by omega⟩ : Fin n) = s from Fin.ext rfl,
                ← fin_add_one_val_lt s (by omega), ← add_right_comm] at h1
              exact h1
            · have hslast : s = ⟨n - 1, by omega⟩ := Fin.ext (by dsimp; omega)
              rw [hslast, hclose, add_right_comm, fin_last_add_one, zero_add]
          have hnotinj : ¬ Function.Injective a := fun hinj ↦ hcyc ⟨hall, hinj⟩
          have htnotinj : ¬ Function.Injective (fun i : Fin n ↦ t i.castSucc) := by
            have hteq : ∀ i : Fin n, t i.castSucc = a (i + k) := cons_castSucc_eq_shift k hall
            simp_rw [hteq]
            intro hinj
            exact hnotinj fun x y hxy ↦ by
              have := hinj (a₁ := x - k) (a₂ := y - k) (by simpa using hxy)
              simpa using congrArg (· + k) this
          rw [aeval_formanekCommPoly_eq_zero_of_not_inj d t htnotinj, zero_smul]
        · have hnotinj : ¬ Function.Injective t := fun hinj ↦ by
            have hle := Fintype.card_le_of_injective t hinj; simp at hle
          rw [Function.Injective] at hnotinj; push Not at hnotinj
          obtain ⟨u, v, huv_eq, huv_ne⟩ := hnotinj
          have hnot_ends : ∀ {x y : Fin (n + 1)}, t x = t y → ¬ (x.val = 0 ∧ y.val = n) := by
            rintro x y hxy ⟨hx0, hyn⟩
            have hx : x = 0 := Fin.ext hx0
            have hy : y = Fin.last n := Fin.ext hyn
            rw [hx, hy,
              show Fin.last n = (⟨n - 1, by omega⟩ : Fin n).succ from Fin.ext (by simp; omega)]
              at hxy
            exact hclose hxy.symm
          rcases Nat.lt_or_gt.mp (Fin.val_ne_of_ne huv_ne) with hlt | hgt
          · rw [aeval_formanekCommPoly_eq_zero_of_pair d t hlt huv_eq (hnot_ends huv_eq), zero_smul]
          · rw [aeval_formanekCommPoly_eq_zero_of_pair d t hgt huv_eq.symm
              (hnot_ends huv_eq.symm), zero_smul]
      · rfl

/-- On a diagonal matrix `D = Matrix.diagonal d` and the canonical cyclic matrix units
`E_{r, r+1}` in `Matrix (Fin n) (Fin n) R` (`n ≥ 1`), Formanek's polynomial evaluates to the
discriminant-square scalar matrix `(∏_{i < j} (d i - d j)^2) • 1`. -/
theorem formanekEval_diagonal_cycle {R : Type*} [CommRing R] {n : ℕ} [NeZero n]
    (d : Fin n → R) :
    Algebra.formanekEval n (Matrix.diagonal d)
        (fun r : Fin n ↦ Matrix.single r (r + 1) (1 : R)) =
      (∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ i.val < j.val), (d i - d j) ^ 2) •
        (1 : Matrix (Fin n) (Fin n) R) :=
  formanekEval_diagonal_single_cycle d id (fun r ↦ r + 1) (fun _ ↦ rfl) Function.injective_id

/-- For `k < n`, evaluating Formanek's degree-`n` polynomial on any diagonal matrix
`D = Matrix.diagonal d` and arbitrary matrix units in `Matrix (Fin k) (Fin k) R` yields `0`. -/
theorem formanekEval_diagonal_single_of_lt {R : Type*} [CommRing R] {k n : ℕ} (hkn : k < n)
    (d : Fin k → R) (a b : Fin n → Fin k) :
    Algebra.formanekEval n (Matrix.diagonal d)
        (fun r : Fin n ↦ Matrix.single (a r) (b r) (1 : R)) = 0 := by
  have : NeZero n := ⟨by omega⟩
  have hn1 : 1 ≤ n := by omega
  rw [Algebra.formanekEval_def]
  refine Finset.sum_eq_zero fun s _ ↦ ?_
  have hfun : (Algebra.cyclicShift s fun r ↦ Matrix.single (a r) (b r) (1 : R)) =
      fun r ↦ Matrix.single (a (r + s)) (b (r + s)) (1 : R) := rfl
  rw [hfun, formanekPolyEval_diagonal_single hn1]
  split_ifs with hstep
  · rw [show (⟨0, by omega⟩ : Fin n) + s = s from zero_add s]
    let t : Fin (n + 1) → Fin k := Fin.cons (a s) (fun r : Fin n ↦ b (r + s))
    have hcomp : Fin.cons (d (a s)) (fun r : Fin n ↦ d (b (r + s))) = d ∘ t := by
      ext i; refine Fin.cases rfl (fun _ ↦ rfl) i
    have hnotinj : ¬ Function.Injective (fun i : Fin n ↦ t i.castSucc) := fun hinj ↦ by
      have hle := Fintype.card_le_of_injective _ hinj
      simp only [Fintype.card_fin] at hle; omega
    rw [hcomp, aeval_formanekCommPoly_eq_zero_of_not_inj d t hnotinj, zero_smul]
  · rfl

private lemma eq_sum_prod_single {R : Type*} [CommRing R] {m : ℕ}
    (M : Matrix (Fin m) (Fin m) R) :
    M = ∑ p : Fin m × Fin m, M p.1 p.2 • Matrix.single p.1 p.2 (1 : R) := by
  ext i j
  rw [Matrix.sum_apply, Finset.sum_eq_single (i, j)]
  · simp
  · intro p _ hp
    rw [Matrix.smul_apply, Matrix.single_apply,
      ite_eq_right_iff.mpr (fun h ↦ absurd (Prod.ext h.1 h.2) hp), smul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma formanekEval_diagonal_is_scalar {R : Type*} [CommRing R] {n : ℕ}
    (d : Fin n → R) (Y : Fin n → Matrix (Fin n) (Fin n) R) :
    ∃ c : R, Algebra.formanekEval n (Matrix.diagonal d) Y =
      c • (1 : Matrix (Fin n) (Fin n) R) := by
  have hY : Y = fun r ↦ ∑ p : Fin n × Fin n, Y r p.1 p.2 • Matrix.single p.1 p.2 (1 : R) :=
    funext fun r ↦ eq_sum_prod_single (Y r)
  rw [← Algebra.formanekMultilinearMap_apply (R := R), hY, MultilinearMap.map_sum]
  have hterm (f : Fin n → Fin n × Fin n) : ∃ c : R,
      Algebra.formanekMultilinearMap R n (Matrix.diagonal d)
        (fun r ↦ Y r (f r).1 (f r).2 • Matrix.single (f r).1 (f r).2 (1 : R)) =
      c • (1 : Matrix (Fin n) (Fin n) R) := by
    rw [MultilinearMap.map_smul_univ, Algebra.formanekMultilinearMap_apply]
    obtain ⟨c₀, hc₀⟩ := formanekEval_diagonal_single_is_scalar d (fun r ↦ (f r).1) (fun r ↦ (f r).2)
    exact ⟨(∏ r : Fin n, Y r (f r).1 (f r).2) * c₀, by simp [hc₀, smul_smul]⟩
  choose c hc using hterm
  exact ⟨∑ f : Fin n → Fin n × Fin n, c f,
    by rw [Finset.sum_smul]; exact Finset.sum_congr rfl fun f _ ↦ hc f⟩

private lemma formanekEval_diagonal_eq_zero_of_lt {R : Type*} [CommRing R] {k n : ℕ}
    (hkn : k < n) (d : Fin k → R) (Y : Fin n → Matrix (Fin k) (Fin k) R) :
    Algebra.formanekEval n (Matrix.diagonal d) Y = 0 := by
  have hY : Y = fun r ↦ ∑ p : Fin k × Fin k, Y r p.1 p.2 • Matrix.single p.1 p.2 (1 : R) :=
    funext fun r ↦ eq_sum_prod_single (Y r)
  rw [← Algebra.formanekMultilinearMap_apply (R := R), hY, MultilinearMap.map_sum]
  refine Finset.sum_eq_zero fun f _ ↦ ?_
  rw [MultilinearMap.map_smul_univ, Algebra.formanekMultilinearMap_apply,
    formanekEval_diagonal_single_of_lt hkn d (fun r ↦ (f r).1) (fun r ↦ (f r).2), smul_zero]

private lemma formanekEval_conj {R : Type*} [CommRing R] {m n : ℕ}
    (P : Matrix.GeneralLinearGroup (Fin m) R) (X : Matrix (Fin m) (Fin m) R)
    (Y : Fin n → Matrix (Fin m) (Fin m) R) :
    Algebra.formanekEval n (P.val * X * P⁻¹.val) (fun r ↦ P.val * Y r * P⁻¹.val) =
      P.val * Algebra.formanekEval n X Y * P⁻¹.val := by
  let conjHom : Matrix (Fin m) (Fin m) R →+* Matrix (Fin m) (Fin m) R :=
    { toFun := fun M ↦ P.val * M * P⁻¹.val
      map_one' := by simp
      map_mul' := fun A B ↦ by
        calc P.val * (A * B) * P⁻¹.val
            = P.val * A * ((P⁻¹.val * P.val) * B) * P⁻¹.val := by
              rw [Units.inv_mul P, one_mul]; simp only [mul_assoc]
          _ = (P.val * A * P⁻¹.val) * (P.val * B * P⁻¹.val) := by simp only [mul_assoc]
      map_zero' := by simp
      map_add' := fun A B ↦ by rw [mul_add, add_mul] }
  exact (conjHom.map_formanekEval n X Y).symm

private lemma conj_inv_cancel {R : Type*} [CommRing R] {m : ℕ}
    (Q : Matrix.GeneralLinearGroup (Fin m) R) (M : Matrix (Fin m) (Fin m) R) :
    Q⁻¹.val * (Q.val * M * Q⁻¹.val) * Q.val = M := by
  calc Q⁻¹.val * (Q.val * M * Q⁻¹.val) * Q.val
      = (Q⁻¹.val * Q.val) * M * (Q⁻¹.val * Q.val) := by simp only [mul_assoc]
    _ = M := by rw [Units.inv_mul Q, one_mul, mul_one]

private lemma map_formanekEval_matrix {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    {m n : ℕ} (X : Matrix (Fin m) (Fin m) R) (Y : Fin n → Matrix (Fin m) (Fin m) R) :
    (Algebra.formanekEval n X Y).map φ =
      Algebra.formanekEval n (X.map φ) (fun r ↦ (Y r).map φ) :=
  φ.mapMatrix.map_formanekEval n X Y

private abbrev GenericPoly (k n : ℕ) : Type :=
  MvPolynomial (Fin k × Fin k ⊕ Fin n × Fin k × Fin k) ℤ

private noncomputable def genericU (k n : ℕ) : Matrix (Fin k) (Fin k) (GenericPoly k n) :=
  Matrix.of fun i j ↦ MvPolynomial.X (Sum.inl (i, j))

private noncomputable def genericV (k n : ℕ) (r : Fin n) :
    Matrix (Fin k) (Fin k) (GenericPoly k n) :=
  Matrix.of fun i j ↦ MvPolynomial.X (Sum.inr (r, i, j))

private lemma generic_eval_eq {R : Type*} [CommRing R] {k n : ℕ}
    (X : Matrix (Fin k) (Fin k) R) (Y : Fin n → Matrix (Fin k) (Fin k) R) :
    ∃ ev : GenericPoly k n →+* R,
      (Algebra.formanekEval n (genericU k n) (genericV k n)).map ev =
        Algebra.formanekEval n X Y := by
  let ev : GenericPoly k n →+* R :=
    MvPolynomial.eval₂Hom (Int.castRingHom R)
      (Sum.elim (fun p ↦ X p.1 p.2) (fun q ↦ Y q.1 q.2.1 q.2.2))
  refine ⟨ev, ?_⟩
  rw [map_formanekEval_matrix]
  congr 1
  · ext i j
    simp only [Matrix.map_apply, genericU, Matrix.of_apply]
    dsimp only [ev]; rw [MvPolynomial.eval₂Hom_X']; rfl
  · ext r i j
    simp only [Matrix.map_apply, genericV, Matrix.of_apply]
    dsimp only [ev]; rw [MvPolynomial.eval₂Hom_X']; rfl

private lemma generic_matrix_diag (k n : ℕ) :
    ∃ (L : Type) (_ : Field L) (φ : GenericPoly k n →+* L),
      Function.Injective φ ∧
        ∃ (Q : Matrix.GeneralLinearGroup (Fin k) L) (d : Fin k → L),
          Q.val * (genericU k n).map φ * Q⁻¹.val = Matrix.diagonal d := by
  classical
  let L := AlgebraicClosure (FractionRing (GenericPoly k n))
  let φ : GenericPoly k n →+* L :=
    (algebraMap (FractionRing (GenericPoly k n)) L).comp
      (algebraMap (GenericPoly k n) (FractionRing (GenericPoly k n)))
  have hφ : Function.Injective φ :=
    (algebraMap (FractionRing (GenericPoly k n)) L).injective.comp
      (IsFractionRing.injective (GenericPoly k n) (FractionRing (GenericPoly k n)))
  let inlHom : MvPolynomial (Fin k × Fin k) ℤ →+* GenericPoly k n :=
    (MvPolynomial.rename Sum.inl).toRingHom
  have hU_eq : (Matrix.mvPolynomialX (Fin k) (Fin k) ℤ).map (φ.comp inlHom) =
      (genericU k n).map φ := by
    ext i j
    simp only [Matrix.map_apply, Matrix.mvPolynomialX, genericU, Matrix.of_apply,
      RingHom.comp_apply, inlHom, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.rename_X]
  have hsep : ((genericU k n).map φ).charpoly.Separable := by
    rw [← hU_eq]
    exact PaperLib.Matrix.separable_charpoly_mvPolynomialX (φ.comp inlHom)
      (hφ.comp (MvPolynomial.rename_injective Sum.inl Sum.inl_injective))
  obtain ⟨Q, d, _, hQ⟩ :=
    PaperLib.Matrix.exists_conj_diagonal_of_separable_charpoly ((genericU k n).map φ) hsep
  exact ⟨L, inferInstance, φ, hφ, Q, d, hQ⟩

/-- **Centrality of Formanek's polynomial**: over any commutative ring `R` and for every `n : ℕ`,
`Algebra.formanekEval n X Y` is always a scalar matrix `c • 1` in `Matrix (Fin n) (Fin n) R`. -/
theorem exists_formanekEval_eq_smul_one {R : Type*} [CommRing R] {n : ℕ}
    (X : Matrix (Fin n) (Fin n) R) (Y : Fin n → Matrix (Fin n) (Fin n) R) :
    ∃ c : R, Algebra.formanekEval n X Y = c • (1 : Matrix (Fin n) (Fin n) R) := by
  classical
  rcases eq_or_ne n 0 with rfl | hn
  · exact ⟨0, Subsingleton.elim _ _⟩
  · obtain ⟨L, _, φ, hφ, Q, d, hQ⟩ := generic_matrix_diag n n
    obtain ⟨c, hc⟩ :=
      formanekEval_diagonal_is_scalar d (fun r ↦ Q.val * (genericV n n r).map φ * Q⁻¹.val)
    have hconj : Algebra.formanekEval n ((genericU n n).map φ) (fun r ↦ (genericV n n r).map φ) =
        c • (1 : Matrix (Fin n) (Fin n) L) := by
      have h1 := formanekEval_conj Q ((genericU n n).map φ) (fun r ↦ (genericV n n r).map φ)
      rw [hQ, hc] at h1
      have hmul := congrArg (fun M ↦ Q⁻¹.val * M * Q.val) h1
      rw [conj_inv_cancel, Algebra.mul_smul_comm, mul_one, Algebra.smul_mul_assoc,
        Units.inv_mul Q] at hmul
      exact hmul.symm
    have hmap : (Algebra.formanekEval n (genericU n n) (genericV n n)).map φ =
        c • (1 : Matrix (Fin n) (Fin n) L) :=
      (map_formanekEval_matrix φ (genericU n n) (genericV n n)).trans hconj
    obtain ⟨ev, heval⟩ := generic_eval_eq X Y
    let i0 : Fin n := ⟨0, Nat.pos_of_ne_zero hn⟩
    refine ⟨Algebra.formanekEval n X Y i0 i0, ?_⟩
    ext i j
    rw [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    by_cases hij : i = j
    · subst hij
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), mul_one]
      have hgen : Algebra.formanekEval n (genericU n n) (genericV n n) i i =
          Algebra.formanekEval n (genericU n n) (genericV n n) i0 i0 := by
        apply hφ
        have hi : φ (Algebra.formanekEval n (genericU n n) (genericV n n) i i) = c := by
          simpa using congrArg (fun M : Matrix (Fin n) (Fin n) L ↦ M i i) hmap
        have hj : φ (Algebra.formanekEval n (genericU n n) (genericV n n) i0 i0) = c := by
          simpa using congrArg (fun M : Matrix (Fin n) (Fin n) L ↦ M i0 i0) hmap
        exact hi.trans hj.symm
      simpa [← heval] using congrArg ev hgen
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hij), mul_zero]
      have hgen : Algebra.formanekEval n (genericU n n) (genericV n n) i j = 0 := by
        apply hφ
        simpa [hij] using congrArg (fun M : Matrix (Fin n) (Fin n) L ↦ M i j) hmap
      simpa [← heval] using congrArg ev hgen

/-- Over any commutative ring `R`, `Algebra.formanekEval n X Y` always lies in
`Subalgebra.center R (Matrix (Fin n) (Fin n) R)`. -/
theorem formanekEval_mem_center {R : Type*} [CommRing R] {n : ℕ}
    (X : Matrix (Fin n) (Fin n) R) (Y : Fin n → Matrix (Fin n) (Fin n) R) :
    Algebra.formanekEval n X Y ∈ Subalgebra.center R (Matrix (Fin n) (Fin n) R) := by
  obtain ⟨c, hc⟩ := exists_formanekEval_eq_smul_one X Y
  rw [hc, Subalgebra.mem_center_iff]
  intro M; simp

/-- **Lower-rank vanishing of Formanek's polynomial**: over any commutative ring `R`, Formanek's
degree-`n` polynomial vanishes identically on `Matrix (Fin k) (Fin k) R` for every `k < n`. -/
theorem formanekEval_eq_zero_of_lt {R : Type*} [CommRing R] {k n : ℕ} (hkn : k < n)
    (X : Matrix (Fin k) (Fin k) R) (Y : Fin n → Matrix (Fin k) (Fin k) R) :
    Algebra.formanekEval n X Y = 0 := by
  classical
  obtain ⟨L, _, φ, hφ, Q, d, hQ⟩ := generic_matrix_diag k n
  have hconj := formanekEval_conj Q ((genericU k n).map φ) (fun r ↦ (genericV k n r).map φ)
  rw [hQ, formanekEval_diagonal_eq_zero_of_lt hkn d _] at hconj
  have hmul := congrArg (fun M ↦ Q⁻¹.val * M * Q.val) hconj.symm
  rw [conj_inv_cancel, mul_zero, zero_mul] at hmul
  have hgen : Algebra.formanekEval n (genericU k n) (genericV k n) = 0 := by
    refine Matrix.ext fun i j ↦ hφ ?_
    have hmap : (Algebra.formanekEval n (genericU k n) (genericV k n)).map φ = 0 :=
      (map_formanekEval_matrix φ (genericU k n) (genericV k n)).trans hmul
    simpa using congrArg (fun M : Matrix (Fin k) (Fin k) L ↦ M i j) hmap
  obtain ⟨ev, heval⟩ := generic_eval_eq X Y
  rw [← heval, hgen, Matrix.map_zero ev (map_zero ev)]

/-- `Matrix (Fin k) (Fin k) R` satisfies Formanek's degree-`n` polynomial whenever `k < n`. -/
theorem satisfiesPoly_formanekPoly_of_lt (R : Type*) [CommRing R] {k n : ℕ} (hkn : k < n) :
    Algebra.SatisfiesPoly R (Matrix (Fin k) (Fin k) R)
      (FreeAlgebra.mapRingHom (Int.castRingHom R) (FreeAlgebra.formanekPoly n)) := by
  intro v
  rw [FreeAlgebra.lift_mapRingHom_formanekPoly]
  exact formanekEval_eq_zero_of_lt hkn _ _

end DiagonalEval

/-! ### 4. Nonvanishing, Surjectivity onto `K • 1`, and Centrality over Arbitrary Fields -/

section FieldNonvanishing

private lemma charpoly_toMatrix_lmul_eq_minpoly {K L : Type*} [Field K] [Field L] [Algebra K L]
    [Module.Finite K L] {n : ℕ} (b : Module.Basis (Fin n) K L) (α : L)
    (hdeg : (minpoly K α).natDegree = n) :
    (LinearMap.toMatrix b b (Algebra.lmul K L α)).charpoly = minpoly K α := by
  have hint : IsIntegral K α := IsIntegral.of_finite K α
  have hdvd : minpoly K α ∣ (LinearMap.toMatrix b b (Algebra.lmul K L α)).charpoly := by
    rw [LinearMap.charpoly_toMatrix (Algebra.lmul K L α) b]
    exact minpoly.dvd K α (Algebra.aeval_self_charpoly_lmul α)
  have hdeg_cp : (LinearMap.toMatrix b b (Algebra.lmul K L α)).charpoly.natDegree =
      (minpoly K α).natDegree := by
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin, hdeg]
  exact Polynomial.eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint)
    (LinearMap.toMatrix b b (Algebra.lmul K L α)).charpoly_monic hdvd hdeg_cp.le

/-- Over any field `K` (finite or infinite) and any `n ≥ 1`, there exists a matrix
`X : Matrix (Fin n) (Fin n) K` whose characteristic polynomial is separable. -/
theorem exists_separable_charpoly_field (K : Type*) [Field K] {n : ℕ} (hn : 1 ≤ n) :
    ∃ X : Matrix (Fin n) (Fin n) K, X.charpoly.Separable := by
  classical
  rcases finite_or_infinite K with hfin | hinf
  · obtain ⟨p, hp⟩ := CharP.exists K
    have : Fact p.Prime := ⟨CharP.char_is_prime K p⟩
    have : NeZero n := ⟨by omega⟩
    let L := FiniteField.Extension K p n
    have hrank : Module.finrank K L = n := FiniteField.finrank_extension K p n
    obtain ⟨α, hα⟩ := Field.exists_primitive_element_of_finite_bot K L
    have hdeg_min : (minpoly K α).natDegree = n := by
      rw [← IntermediateField.adjoin.finrank (IsIntegral.of_finite K α), hα,
        IntermediateField.finrank_top', hrank]
    let b : Module.Basis (Fin n) K L := (Module.finBasis K L).reindex (finCongr hrank)
    refine ⟨LinearMap.toMatrix b b (Algebra.lmul K L α), ?_⟩
    rw [charpoly_toMatrix_lmul_eq_minpoly b α hdeg_min]
    exact Algebra.IsSeparable.isSeparable K α
  · let d : Fin n → K := fun i ↦ Infinite.natEmbedding K i.val
    have hd : Function.Injective d := fun i j hij ↦
      Fin.ext ((Infinite.natEmbedding K).injective hij)
    refine ⟨Matrix.diagonal d, ?_⟩
    rw [Matrix.charpoly_diagonal]
    refine Polynomial.separable_prod' (fun i _ j _ hij ↦ ?_)
      (fun _ _ ↦ Polynomial.separable_X_sub_C)
    exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub
      (IsUnit.mk0 _ (sub_ne_zero.mpr (fun h ↦ hij (hd h))))

/-- Over every field `K` (finite or infinite) and every `n ≥ 1`, there exist `X` and `Y` in
`Matrix (Fin n) (Fin n) K` with `Algebra.formanekEval n X Y ≠ 0`. -/
theorem exists_formanekEval_ne_zero (K : Type*) [Field K] {n : ℕ} (hn : 1 ≤ n) :
    ∃ (X : Matrix (Fin n) (Fin n) K) (Y : Fin n → Matrix (Fin n) (Fin n) K),
      Algebra.formanekEval n X Y ≠ 0 := by
  classical
  have : NeZero n := ⟨by omega⟩
  obtain ⟨X, hsep⟩ := exists_separable_charpoly_field K hn
  refine ⟨X, ?_⟩
  by_contra hzero
  push Not at hzero
  let L := AlgebraicClosure K
  let ι : K →+* L := algebraMap K L
  have hsepL : (X.map ι).charpoly.Separable := by rw [Matrix.charpoly_map]; exact hsep.map
  obtain ⟨P, d, hd_inj, hP⟩ :=
    PaperLib.Matrix.exists_conj_diagonal_of_separable_charpoly (X.map ι) hsepL
  have hL_zero : ∀ W : Fin n → Matrix (Fin n) (Fin n) L,
      Algebra.formanekEval n (X.map ι) W = 0 := fun W ↦ by
    have hW : W = fun r ↦ ∑ p : Fin n × Fin n,
        W r p.1 p.2 • (Matrix.single p.1 p.2 (1 : K)).map ι := by
      ext r i j
      rw [Matrix.sum_apply, Finset.sum_eq_single (i, j)]
      · simp
      · intro p _ hp
        rw [Matrix.smul_apply, Matrix.map_apply, Matrix.single_apply,
          ite_eq_right_iff.mpr (fun h ↦ absurd (Prod.ext h.1 h.2) hp), map_zero, smul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [← Algebra.formanekMultilinearMap_apply (R := L), hW, MultilinearMap.map_sum]
    refine Finset.sum_eq_zero fun f _ ↦ ?_
    rw [MultilinearMap.map_smul_univ, Algebra.formanekMultilinearMap_apply]
    have hbase : Algebra.formanekEval n (X.map ι)
        (fun r ↦ (Matrix.single (f r).1 (f r).2 (1 : K)).map ι) = 0 := by
      have hmap := ι.mapMatrix.map_formanekEval n X (fun r ↦ Matrix.single (f r).1 (f r).2 (1 : K))
      rw [hzero, map_zero] at hmap
      exact hmap.symm
    rw [hbase, smul_zero]
  let Z : Fin n → Matrix (Fin n) (Fin n) L :=
    fun r ↦ P⁻¹.val * Matrix.single r (r + 1) (1 : L) * P.val
  have hconj : Algebra.formanekEval n (Matrix.diagonal d)
      (fun r ↦ Matrix.single r (r + 1) (1 : L)) = 0 := by
    have hPZ : (fun r ↦ P.val * Z r * P⁻¹.val) = fun r ↦ Matrix.single r (r + 1) (1 : L) := by
      ext r i j
      have hmul : P.val * Z r * P⁻¹.val = Matrix.single r (r + 1) (1 : L) := by
        calc P.val * (P⁻¹.val * Matrix.single r (r + 1) (1 : L) * P.val) * P⁻¹.val
            = (P.val * P⁻¹.val) * Matrix.single r (r + 1) (1 : L) * (P.val * P⁻¹.val) := by
              simp only [mul_assoc]
          _ = Matrix.single r (r + 1) (1 : L) := by rw [Units.mul_inv P, one_mul, mul_one]
      exact congrArg (fun M : Matrix (Fin n) (Fin n) L ↦ M i j) hmul
    have h1 := formanekEval_conj P (X.map ι) Z
    rw [hP, hPZ, hL_zero Z, mul_zero, zero_mul] at h1
    exact h1
  rw [formanekEval_diagonal_cycle d] at hconj
  have hentry := congrArg (fun M : Matrix (Fin n) (Fin n) L ↦ M ⟨0, by omega⟩ ⟨0, by omega⟩) hconj
  simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, Matrix.zero_apply]
    at hentry
  have hne : (∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ i.val < j.val),
      (d i - d j) ^ 2) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun j hj ↦
      pow_ne_zero 2 (sub_ne_zero.mpr (fun h ↦ absurd (hd_inj h)
        (Fin.ne_of_lt (Finset.mem_filter.mp hj).2)))
  exact hne hentry

/-- **Surjectivity of Formanek's polynomial onto the center**: over every field `K` (finite or
infinite) and every `n ≥ 1`, the set of values of `Algebra.formanekEval n` on
`Matrix (Fin n) (Fin n) K` is precisely the set of scalar matrices `K • 1`. -/
theorem range_formanekEval_eq_range_smul_one (K : Type*) [Field K] {n : ℕ} (hn : 1 ≤ n) :
    Set.range (fun p : Matrix (Fin n) (Fin n) K × (Fin n → Matrix (Fin n) (Fin n) K) ↦
        Algebra.formanekEval n p.1 p.2) =
      Set.range (fun c : K ↦ c • (1 : Matrix (Fin n) (Fin n) K)) := by
  ext M
  constructor
  · rintro ⟨⟨X, Y⟩, rfl⟩
    obtain ⟨c, hc⟩ := exists_formanekEval_eq_smul_one X Y
    exact ⟨c, hc.symm⟩
  · rintro ⟨c, rfl⟩
    obtain ⟨X, Y, hne⟩ := exists_formanekEval_ne_zero K hn
    obtain ⟨c₀, hc₀⟩ := exists_formanekEval_eq_smul_one X Y
    have hc₀_ne : c₀ ≠ 0 := fun h0 ↦ hne (by rw [hc₀, h0, zero_smul])
    let i0 : Fin n := ⟨0, by omega⟩
    let Y' : Fin n → Matrix (Fin n) (Fin n) K := Function.update Y i0 ((c * c₀⁻¹) • Y i0)
    refine ⟨(X, Y'), ?_⟩
    have hscale : Algebra.formanekEval n X Y' = (c * c₀⁻¹) • Algebra.formanekEval n X Y := by
      have h := (Algebra.formanekMultilinearMap K n X).map_update_smul Y i0 (c * c₀⁻¹) (Y i0)
      rw [Function.update_eq_self] at h
      exact h
    change Algebra.formanekEval n X Y' = c • (1 : Matrix (Fin n) (Fin n) K)
    rw [hscale, hc₀, smul_smul, mul_assoc, inv_mul_cancel₀ hc₀_ne, mul_one]

/-- **Formanek's central polynomial theorem**: over every field `K` (finite or infinite) and every
`n ≥ 1`, the pushed-forward universal polynomial `FreeAlgebra.mapRingHom (Int.castRingHom K)
(FreeAlgebra.formanekPoly n)` is a central polynomial for `Matrix (Fin n) (Fin n) K`. -/
theorem isCentralPoly_formanekPoly (K : Type*) [Field K] {n : ℕ} (hn : 1 ≤ n) :
    Algebra.IsCentralPoly K (Matrix (Fin n) (Fin n) K)
      (FreeAlgebra.mapRingHom (Int.castRingHom K) (FreeAlgebra.formanekPoly n)) := by
  refine ⟨by simp, fun v ↦ ?_, fun hsat ↦ ?_⟩
  · rw [FreeAlgebra.lift_mapRingHom_formanekPoly]
    exact formanekEval_mem_center _ _
  · obtain ⟨X, Y, hne⟩ := exists_formanekEval_ne_zero K hn
    have hv := hsat (Fin.cons X Y)
    rw [FreeAlgebra.lift_mapRingHom_formanekPoly] at hv
    exact hne (by simpa using hv)

end FieldNonvanishing

end Matrix
