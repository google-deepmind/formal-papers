module

public import PaperLib.Algebra.EvolutionAlgebra.NaturalVector
public import PaperLib.Algebra.EvolutionAlgebra.Structure

import Mathlib.Data.Finset.Sort
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Annihilator Structure and Nilpotent Invariants of Complete Evolution Algebras

Direct-product equivalences, annihilator characterization, pairwise square-sum obstruction,
and maximal nilpotency index invariants for complete evolution algebras over a field `K`:

1. **Direct products and zero-algebra extensions**:
   - `EvolutionAlgebra.prodAlgEquiv`, `EvolutionAlgebra.ofMatrixCastEquiv`,
     `EvolutionAlgebra.ofMatrixSumEquivProd`, `EvolutionAlgebra.mul_eq_zero_ofMatrix_zero`,
     `EvolutionAlgebra.isComplete_ofMatrix_zero`,
     `EvolutionAlgebra.squareSubmodule_ofMatrix_zero`,
     `EvolutionAlgebra.isNilpotent_ofMatrix_zero`, `EvolutionAlgebra.squareSubmodule_prod`,
     `EvolutionAlgebra.finrank_squareSubmodule_prod`,
     `EvolutionAlgebra.finrank_squareSubmodule_eq_of_equiv`,
     `EvolutionAlgebra.finrank_squareSubmodule_ofMatrix_one`,
     `EvolutionAlgebra.isNilpotent_prod`, `EvolutionAlgebra.not_isNilpotent_ofMatrix_one_prod`.
2. **Annihilator characterization and square-sum obstruction**:
   - `EvolutionAlgebra.annihilator_eq_span_mul_self_eq_zero`: in any complete evolution algebra `E`
     with natural basis `b`, `NonAssocAlgebra.annihilator K E` equals the span of
     `{b i | b i * b i = 0}`.
   - `EvolutionAlgebra.not_exists_pair_mul_self_mem_annihilator`: over an algebraically closed
     field `K`, no sum `b i₁ * b i₁ + b i₂ * b i₂` (`i₁ ≠ i₂`) of nonzero basis squares can lie in
     `NonAssocAlgebra.annihilator K E`.
3. **Maximal nilpotency index and square dimension**:
   - `EvolutionAlgebra.isNilpotentOfIndex_of_strictlyUpperTriangular_superdiag`: every
     `s`-dimensional (`1 ≤ s`) evolution algebra `OfMatrix ω` whose structure matrix `ω` is
     strictly upper-triangular with nonzero superdiagonal entries is nilpotent of maximal index
     `2 ^ (s - 1) + 1`.
   - `EvolutionAlgebra.finrank_squareSubmodule_eq_of_isNilpotentOfIndex`: every `s`-dimensional
     (`1 ≤ s`) evolution algebra of maximal nilpotency index `2 ^ (s - 1) + 1` satisfies
     `Module.finrank K (NonAssocAlgebra.squareSubmodule K E') = s - 1`.

## Main declarations

- `EvolutionAlgebra.prodAlgEquiv`, `EvolutionAlgebra.ofMatrixCastEquiv`,
  `EvolutionAlgebra.ofMatrixSumEquivProd`
- `EvolutionAlgebra.isComplete_ofMatrix_zero`, `EvolutionAlgebra.isNilpotent_ofMatrix_zero`
- `EvolutionAlgebra.squareSubmodule_prod`, `EvolutionAlgebra.finrank_squareSubmodule_prod`,
  `EvolutionAlgebra.finrank_squareSubmodule_eq_of_equiv`,
  `EvolutionAlgebra.finrank_squareSubmodule_ofMatrix_one`
- `EvolutionAlgebra.isNilpotent_prod`, `EvolutionAlgebra.not_isNilpotent_ofMatrix_one_prod`
- `EvolutionAlgebra.annihilator_eq_span_mul_self_eq_zero`
- `EvolutionAlgebra.not_exists_pair_mul_self_mem_annihilator`
- `EvolutionAlgebra.isNilpotentOfIndex_of_strictlyUpperTriangular_superdiag`
- `EvolutionAlgebra.finrank_squareSubmodule_eq_of_isNilpotentOfIndex`

## Source correspondence

- Camacho, L. M., Khudoyberdiyev, A. Kh., and Omirov, B. A., *On the property of subalgebras
  of evolution algebras*, Algebr. Represent. Theory 22 (2019), no. 2, 281–296.
- García-Martínez, X. and Pérez-Rodríguez, A., *A note on complete evolution algebras* (2025).
- Extends `PaperLib.Algebra.EvolutionAlgebra.Structure` and
  `PaperLib.Algebra.EvolutionAlgebra.NaturalVector`.
-/

@[expose] public section

universe u v w
open scoped NonUnitalAlgEquiv

namespace EvolutionAlgebra

/-! ### 1. Product Algebras, Block Matrices, and Zero Extensions -/

section ProductAndBlockHelpers

/-- Product of two non-unital `R`-algebra equivalences. -/
def prodAlgEquiv {R A₁ B₁ A₂ B₂ : Type*} [CommSemiring R] [NonUnitalNonAssocSemiring A₁]
    [NonUnitalNonAssocSemiring B₁] [NonUnitalNonAssocSemiring A₂] [NonUnitalNonAssocSemiring B₂]
    [Module R A₁] [Module R B₁] [Module R A₂] [Module R B₂]
    (e₁ : A₁ ≃ₙₐ[R] B₁) (e₂ : A₂ ≃ₙₐ[R] B₂) : (A₁ × A₂) ≃ₙₐ[R] (B₁ × B₂) where
  toFun p := (e₁ p.1, e₂ p.2)
  invFun q := (e₁.symm q.1, e₂.symm q.2)
  left_inv p := Prod.ext (e₁.symm_apply_apply p.1) (e₂.symm_apply_apply p.2)
  right_inv q := Prod.ext (e₁.apply_symm_apply q.1) (e₂.apply_symm_apply q.2)
  map_add' p q := Prod.ext (map_add e₁ p.1 q.1) (map_add e₂ p.2 q.2)
  map_smul' r p := Prod.ext (map_smul e₁ r p.1) (map_smul e₂ r p.2)
  map_mul' p q := Prod.ext (map_mul e₁ p.1 q.1) (map_mul e₂ p.2 q.2)

@[simp] theorem prodAlgEquiv_apply {R A₁ B₁ A₂ B₂ : Type*} [CommSemiring R]
    [NonUnitalNonAssocSemiring A₁] [NonUnitalNonAssocSemiring B₁]
    [NonUnitalNonAssocSemiring A₂] [NonUnitalNonAssocSemiring B₂]
    [Module R A₁] [Module R B₁] [Module R A₂] [Module R B₂]
    (e₁ : A₁ ≃ₙₐ[R] B₁) (e₂ : A₂ ≃ₙₐ[R] B₂) (p : A₁ × A₂) :
    prodAlgEquiv e₁ e₂ p = (e₁ p.1, e₂ p.2) := rfl

@[simp] theorem prodAlgEquiv_symm_apply {R A₁ B₁ A₂ B₂ : Type*} [CommSemiring R]
    [NonUnitalNonAssocSemiring A₁] [NonUnitalNonAssocSemiring B₁]
    [NonUnitalNonAssocSemiring A₂] [NonUnitalNonAssocSemiring B₂]
    [Module R A₁] [Module R B₁] [Module R A₂] [Module R B₂]
    (e₁ : A₁ ≃ₙₐ[R] B₁) (e₂ : A₂ ≃ₙₐ[R] B₂) (q : B₁ × B₂) :
    (prodAlgEquiv e₁ e₂).symm q = (e₁.symm q.1, e₂.symm q.2) := rfl

/-- Transport `OfMatrix` along a propositional matrix equality. -/
def ofMatrixCastEquiv {ι R : Type*} [Fintype ι] [CommRing R]
    {ω₁ ω₂ : Matrix ι ι R} (h : ω₁ = ω₂) : OfMatrix ω₁ ≃ₙₐ[R] OfMatrix ω₂ :=
  h ▸ NonUnitalAlgEquiv.refl R (OfMatrix ω₁)

@[simp] theorem ofMatrixCastEquiv_refl {ι R : Type*} [Fintype ι] [CommRing R]
    (ω : Matrix ι ι R) (x : OfMatrix ω) :
    ofMatrixCastEquiv (rfl : ω = ω) x = x := rfl

/-- Block-diagonal evolution algebras decompose as direct products. -/
def ofMatrixSumEquivProd {ι₁ ι₂ R : Type*} [Fintype ι₁] [Fintype ι₂] [CommRing R]
    (ω₁ : Matrix ι₁ ι₁ R) (ω₂ : Matrix ι₂ ι₂ R) :
    OfMatrix (Matrix.fromBlocks ω₁ 0 0 ω₂) ≃ₙₐ[R] OfMatrix ω₁ × OfMatrix ω₂ where
  toFun x := (fun i ↦ x (Sum.inl i), fun j ↦ x (Sum.inr j))
  invFun p := Sum.elim p.1 p.2
  left_inv x := funext fun i ↦ by rcases i with i | j <;> rfl
  right_inv p := Prod.ext rfl rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_mul' x y := Prod.ext
    (funext fun i' ↦ by
      change (∑ i : ι₁ ⊕ ι₂, (Matrix.fromBlocks ω₁ 0 0 ω₂) i (Sum.inl i') * (x i * y i)) =
        ∑ i₁ : ι₁, ω₁ i₁ i' * (x (Sum.inl i₁) * y (Sum.inl i₁))
      rw [Fintype.sum_sum_type]
      simp)
    (funext fun j' ↦ by
      change (∑ i : ι₁ ⊕ ι₂, (Matrix.fromBlocks ω₁ 0 0 ω₂) i (Sum.inr j') * (x i * y i)) =
        ∑ i₂ : ι₂, ω₂ i₂ j' * (x (Sum.inr i₂) * y (Sum.inr i₂))
      rw [Fintype.sum_sum_type]
      simp)

@[simp] theorem ofMatrixSumEquivProd_apply_fst {ι₁ ι₂ R : Type*} [Fintype ι₁] [Fintype ι₂]
    [CommRing R] (ω₁ : Matrix ι₁ ι₁ R) (ω₂ : Matrix ι₂ ι₂ R)
    (x : OfMatrix (Matrix.fromBlocks ω₁ 0 0 ω₂)) (i : ι₁) :
    (ofMatrixSumEquivProd ω₁ ω₂ x).1 i = x (Sum.inl i) := rfl

@[simp] theorem ofMatrixSumEquivProd_apply_snd {ι₁ ι₂ R : Type*} [Fintype ι₁] [Fintype ι₂]
    [CommRing R] (ω₁ : Matrix ι₁ ι₁ R) (ω₂ : Matrix ι₂ ι₂ R)
    (x : OfMatrix (Matrix.fromBlocks ω₁ 0 0 ω₂)) (j : ι₂) :
    (ofMatrixSumEquivProd ω₁ ω₂ x).2 j = x (Sum.inr j) := rfl

@[simp] theorem ofMatrixSumEquivProd_symm_apply_inl {ι₁ ι₂ R : Type*} [Fintype ι₁] [Fintype ι₂]
    [CommRing R] (ω₁ : Matrix ι₁ ι₁ R) (ω₂ : Matrix ι₂ ι₂ R)
    (p : OfMatrix ω₁ × OfMatrix ω₂) (i : ι₁) :
    (ofMatrixSumEquivProd ω₁ ω₂).symm p (Sum.inl i) = p.1 i := rfl

@[simp] theorem ofMatrixSumEquivProd_symm_apply_inr {ι₁ ι₂ R : Type*} [Fintype ι₁] [Fintype ι₂]
    [CommRing R] (ω₁ : Matrix ι₁ ι₁ R) (ω₂ : Matrix ι₂ ι₂ R)
    (p : OfMatrix ω₁ × OfMatrix ω₂) (j : ι₂) :
    (ofMatrixSumEquivProd ω₁ ω₂).symm p (Sum.inr j) = p.2 j := rfl

/-- Multiplication in the zero-matrix evolution algebra vanishes identically. -/
theorem mul_eq_zero_ofMatrix_zero {ι R : Type*} [Fintype ι] [CommRing R]
    (x y : OfMatrix (0 : Matrix ι ι R)) : x * y = 0 :=
  funext fun j ↦ by
    rw [ofMatrix_mul_apply, ofMatrix_zero_apply]
    simp

/-- Every zero-matrix evolution algebra over a field is complete. -/
theorem isComplete_ofMatrix_zero {ι K : Type*} [Fintype ι] [Field K] :
    IsComplete K (OfMatrix (0 : Matrix ι ι K)) := by
  classical
  have : FiniteDimensional K (OfMatrix (0 : Matrix ι ι K)) :=
    Module.Finite.of_basis (stdBasis (0 : Matrix ι ι K))
  refine ⟨isEvolutionAlgebra_ofMatrix 0, fun S ↦ ?_⟩
  let S₀ : Submodule K (OfMatrix (0 : Matrix ι ι K)) := S.toSubmodule
  obtain ⟨Q, hcompl⟩ := Submodule.exists_isCompl S₀
  let bS₀ : Module.Basis (Fin (Module.finrank K S₀)) K S₀ := Module.finBasis K S₀
  let bQ : Module.Basis (Fin (Module.finrank K Q)) K Q := Module.finBasis K Q
  let bAll : Module.Basis (Fin (Module.finrank K S₀) ⊕ Fin (Module.finrank K Q)) K
      (OfMatrix (0 : Matrix ι ι K)) :=
    (bS₀.prod bQ).map (Submodule.prodEquivOfIsCompl S₀ Q hcompl)
  let eqU : Fin (Module.finrank K S₀) ≃ Set.range bS₀ := Equiv.ofInjective bS₀ bS₀.injective
  let eqT : (Fin (Module.finrank K S₀) ⊕ Fin (Module.finrank K Q)) ≃ Set.range bAll :=
    Equiv.ofInjective bAll bAll.injective
  let bS : Module.Basis (Set.range bS₀) K S := bS₀.reindex eqU
  let b : Module.Basis (Set.range bAll) K (OfMatrix (0 : Matrix ι ι K)) := bAll.reindex eqT
  let f : Set.range bS₀ → Set.range bAll := fun u ↦ eqT (Sum.inl (eqU.symm u))
  refine ⟨Set.range bS₀, bS, fun u₁ u₂ _ ↦ Subtype.ext (mul_eq_zero_ofMatrix_zero _ _),
    Set.range bAll, b, f, fun t₁ t₂ _ ↦ mul_eq_zero_ofMatrix_zero _ _,
    eqT.injective.comp (Sum.inl_injective.comp eqU.symm.injective), fun u ↦ ?_⟩
  simp only [bS, b, f, Module.Basis.reindex_apply, Equiv.symm_apply_apply, bAll,
    Module.Basis.map_apply, Module.Basis.prod_apply]
  have hcop := DFunLike.congr_fun (Submodule.coe_prodEquivOfIsCompl S₀ Q hcompl)
    (LinearMap.inl K S₀ Q (bS₀ (eqU.symm u)))
  refine Eq.trans ?_ hcop.symm
  simp

/-- The square submodule of `OfMatrix 0` is `⊥`. -/
theorem squareSubmodule_ofMatrix_zero {ι K : Type*} [Fintype ι] [Field K] :
    NonAssocAlgebra.squareSubmodule K (OfMatrix (0 : Matrix ι ι K)) = ⊥ := by
  rw [eq_bot_iff, NonAssocAlgebra.squareSubmodule_def, NonAssocAlgebra.mulSubmodule_le_iff]
  intro x _ y _
  rw [mul_eq_zero_ofMatrix_zero]
  exact Submodule.zero_mem ⊥

/-- Every zero-matrix evolution algebra over a field is nilpotent. -/
theorem isNilpotent_ofMatrix_zero {ι K : Type*} [Fintype ι] [Field K] :
    NonAssocAlgebra.IsNilpotent K (OfMatrix (0 : Matrix ι ι K)) :=
  ⟨2, by omega, by rw [NonAssocAlgebra.lowerPower_two, squareSubmodule_ofMatrix_zero]⟩

/-- The square submodule of a direct product equals the product of the square submodules. -/
theorem squareSubmodule_prod {R A B : Type*} [CommSemiring R] [NonUnitalNonAssocSemiring A]
    [NonUnitalNonAssocSemiring B] [Module R A] [Module R B] :
    NonAssocAlgebra.squareSubmodule R (A × B) =
      (NonAssocAlgebra.squareSubmodule R A).prod (NonAssocAlgebra.squareSubmodule R B) := by
  refine le_antisymm ?_ ?_
  · rw [NonAssocAlgebra.squareSubmodule_def, NonAssocAlgebra.mulSubmodule_le_iff]
    exact fun x _ y _ ↦
      ⟨NonAssocAlgebra.mul_mem_squareSubmodule x.1 y.1,
       NonAssocAlgebra.mul_mem_squareSubmodule x.2 y.2⟩
  · rintro ⟨u, v⟩ ⟨hu, hv⟩
    have hu0 : (u, (0 : B)) ∈ NonAssocAlgebra.squareSubmodule R (A × B) := by
      rw [NonAssocAlgebra.squareSubmodule_def, NonAssocAlgebra.mulSubmodule_def] at hu
      refine Submodule.span_induction
        (p := fun u _ ↦ (u, (0 : B)) ∈ NonAssocAlgebra.squareSubmodule R (A × B))
        ?_ ?_ ?_ ?_ hu
      · rintro w ⟨x, _, y, _, rfl⟩
        have hmul : (x, (0 : B)) * (y, (0 : B)) = (x * y, 0) := Prod.ext rfl (mul_zero 0)
        rw [← hmul]
        exact NonAssocAlgebra.mul_mem_squareSubmodule _ _
      · exact Submodule.zero_mem _
      · intro x y _ _ ihx ihy
        have hadd : (x + y, (0 : B)) = (x, 0) + (y, 0) := Prod.ext rfl (add_zero 0).symm
        rw [hadd]
        exact Submodule.add_mem _ ihx ihy
      · intro r x _ ihx
        have hsmul : (r • x, (0 : B)) = r • (x, 0) := Prod.ext rfl (smul_zero r).symm
        rw [hsmul]
        exact Submodule.smul_mem _ r ihx
    have hv0 : ((0 : A), v) ∈ NonAssocAlgebra.squareSubmodule R (A × B) := by
      rw [NonAssocAlgebra.squareSubmodule_def, NonAssocAlgebra.mulSubmodule_def] at hv
      refine Submodule.span_induction
        (p := fun v _ ↦ ((0 : A), v) ∈ NonAssocAlgebra.squareSubmodule R (A × B))
        ?_ ?_ ?_ ?_ hv
      · rintro w ⟨x, _, y, _, rfl⟩
        have hmul : ((0 : A), x) * ((0 : A), y) = (0, x * y) := Prod.ext (mul_zero 0) rfl
        rw [← hmul]
        exact NonAssocAlgebra.mul_mem_squareSubmodule _ _
      · exact Submodule.zero_mem _
      · intro x y _ _ ihx ihy
        have hadd : ((0 : A), x + y) = (0, x) + (0, y) := Prod.ext (add_zero 0).symm rfl
        rw [hadd]
        exact Submodule.add_mem _ ihx ihy
      · intro r x _ ihx
        have hsmul : ((0 : A), r • x) = r • (0, x) := Prod.ext (smul_zero r).symm rfl
        rw [hsmul]
        exact Submodule.smul_mem _ r ihx
    have huv : (u, v) = (u, 0) + (0, v) := Prod.ext (add_zero u).symm (zero_add v).symm
    rw [huv]
    exact Submodule.add_mem _ hu0 hv0

/-- Dimension of the square submodule of a direct product. -/
theorem finrank_squareSubmodule_prod {K A B : Type*} [Field K] [NonUnitalNonAssocRing A]
    [NonUnitalNonAssocRing B] [Module K A] [Module K B] [Module.Finite K A] [Module.Finite K B] :
    Module.finrank K (NonAssocAlgebra.squareSubmodule K (A × B)) =
      Module.finrank K (NonAssocAlgebra.squareSubmodule K A) +
      Module.finrank K (NonAssocAlgebra.squareSubmodule K B) := by
  rw [squareSubmodule_prod]
  exact (Submodule.prodEquiv (NonAssocAlgebra.squareSubmodule K A)
    (NonAssocAlgebra.squareSubmodule K B)).finrank_eq.trans Module.finrank_prod

/-- Dimension of the square submodule is invariant under non-unital algebra equivalence. -/
theorem finrank_squareSubmodule_eq_of_equiv {K A B : Type*} [Field K]
    [NonUnitalNonAssocRing A] [NonUnitalNonAssocRing B] [Module K A] [Module K B]
    (e : A ≃ₙₐ[K] B) :
    Module.finrank K (NonAssocAlgebra.squareSubmodule K A) =
      Module.finrank K (NonAssocAlgebra.squareSubmodule K B) := by
  rw [← NonAssocAlgebra.squareSubmodule_map e, (NonAssocAlgebra.toLinearEquiv e).finrank_map_eq]

/-- The 1-dimensional idempotent algebra `OfMatrix 1` has `1`-dimensional square submodule. -/
theorem finrank_squareSubmodule_ofMatrix_one {K : Type*} [Field K] :
    Module.finrank K
      (NonAssocAlgebra.squareSubmodule K (OfMatrix (1 : Matrix (Fin 1) (Fin 1) K))) = 1 := by
  have hperf : NonAssocAlgebra.IsPerfect K (OfMatrix (1 : Matrix (Fin 1) (Fin 1) K)) := by
    rw [isPerfect_ofMatrix_iff_det_ne_zero, Matrix.det_one]
    exact one_ne_zero
  rw [(NonAssocAlgebra.isPerfect_iff K _).mp hperf, finrank_top, finrank_ofMatrix,
    Fintype.card_fin]

/-- A direct product of two nilpotent algebras is nilpotent. -/
theorem isNilpotent_prod {R A B : Type*} [CommSemiring R] [NonUnitalNonAssocSemiring A]
    [NonUnitalNonAssocSemiring B] [Module R A] [Module R B]
    (hA : NonAssocAlgebra.IsNilpotent R A) (hB : NonAssocAlgebra.IsNilpotent R B) :
    NonAssocAlgebra.IsNilpotent R (A × B) := by
  have hle : ∀ k : ℕ, 1 ≤ k → NonAssocAlgebra.lowerPower R (A × B) k ≤
      (NonAssocAlgebra.lowerPower R A k).prod (NonAssocAlgebra.lowerPower R B k) := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk
      rcases k with _ | _ | k
      · omega
      · simp
      · rw [NonAssocAlgebra.lowerPower_eq_iSup R (A × B) (by omega)]
        refine iSup₂_le fun i hi ↦ ?_
        simp only [Finset.mem_Ico] at hi
        rw [NonAssocAlgebra.mulSubmodule_le_iff]
        intro x hx y hy
        have hx' := ih i (by omega) (by omega) hx
        have hy' := ih (k + 2 - i) (by omega) (by omega) hy
        have h1 : x.1 * y.1 ∈ NonAssocAlgebra.lowerPower R A (k + 2) := by
          have hmem := NonAssocAlgebra.mul_mem_lowerPower (R := R) (A := A)
            (by omega) (by omega) hx'.1 hy'.1
          rwa [Nat.add_sub_of_le hi.2.le] at hmem
        have h2 : x.2 * y.2 ∈ NonAssocAlgebra.lowerPower R B (k + 2) := by
          have hmem := NonAssocAlgebra.mul_mem_lowerPower (R := R) (A := B)
            (by omega) (by omega) hx'.2 hy'.2
          rwa [Nat.add_sub_of_le hi.2.le] at hmem
        exact ⟨h1, h2⟩
  obtain ⟨k₁, hk₁, hbot₁⟩ := hA
  obtain ⟨k₂, hk₂, hbot₂⟩ := hB
  refine ⟨max k₁ k₂, le_trans hk₁ (le_max_left _ _), le_bot_iff.mp ?_⟩
  refine le_trans (hle (max k₁ k₂) (le_trans hk₁ (le_max_left _ _))) ?_
  have h1 : NonAssocAlgebra.lowerPower R A (max k₁ k₂) = ⊥ :=
    le_bot_iff.mp (hbot₁ ▸ NonAssocAlgebra.lowerPower_antitone R A hk₁ (le_max_left _ _))
  have h2 : NonAssocAlgebra.lowerPower R B (max k₁ k₂) = ⊥ :=
    le_bot_iff.mp (hbot₂ ▸ NonAssocAlgebra.lowerPower_antitone R B hk₂ (le_max_right _ _))
  rw [h1, h2]
  rintro ⟨a, b⟩ ⟨ha, hb⟩
  obtain rfl := (Submodule.mem_bot R).mp ha
  obtain rfl := (Submodule.mem_bot R).mp hb
  rfl

/-- `OfMatrix (1 : Matrix (Fin 1) (Fin 1) K) × B` is never nilpotent. -/
theorem not_isNilpotent_ofMatrix_one_prod {K B : Type*} [Field K] [NonUnitalNonAssocRing B]
    [Module K B] :
    ¬ NonAssocAlgebra.IsNilpotent K (OfMatrix (1 : Matrix (Fin 1) (Fin 1) K) × B) := by
  let a₀ : OfMatrix (1 : Matrix (Fin 1) (Fin 1) K) := stdBasis 1 0
  have ha₀_ne : a₀ ≠ 0 := (stdBasis (1 : Matrix (Fin 1) (Fin 1) K)).ne_zero 0
  have ha₀_sq : a₀ * a₀ = a₀ := funext fun j ↦ by
    change (stdBasis (1 : Matrix (Fin 1) (Fin 1) K) 0 *
      stdBasis (1 : Matrix (Fin 1) (Fin 1) K) 0) j =
      stdBasis (1 : Matrix (Fin 1) (Fin 1) K) 0 j
    rw [Fin.eq_zero j, stdBasis_mul_self, Matrix.one_apply_eq, stdBasis_apply]
    simp
  have hmem : ∀ k : ℕ, 1 ≤ k →
      (a₀, (0 : B)) ∈
        NonAssocAlgebra.lowerPower K (OfMatrix (1 : Matrix (Fin 1) (Fin 1) K) × B) k := by
    intro k hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    clear hk
    induction m with
    | zero => simp
    | succ m ih =>
      have hsq : (a₀, (0 : B)) * (a₀, (0 : B)) = (a₀, (0 : B)) :=
        Prod.ext ha₀_sq (mul_zero 0)
      rw [← hsq]
      exact NonAssocAlgebra.mul_mem_lowerPower (by omega) (by omega) ih (by simp)
  rintro ⟨k, hk, hbot⟩
  have hzero : (a₀, (0 : B)) = 0 := (Submodule.mem_bot K).mp (hbot ▸ hmem k hk)
  exact ha₀_ne (congrArg Prod.fst hzero)

end ProductAndBlockHelpers

/-! ### 2. Annihilator Structure and Nilpotent Complete Evolution Algebras -/

section NilpotentComplete

private lemma mem_span_image_iff_nat {ι R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]
    (b : Module.Basis ι R A) (S : Set ι) (x : A) :
    x ∈ Submodule.span R (b '' S) ↔ ∀ i : ι, b.repr x i ≠ 0 → i ∈ S := by
  rw [mem_span_image_iff_support_subset]
  exact ⟨fun h i hi ↦ h (Finset.mem_coe.mpr (mem_support_iff.mpr hi)),
    fun h i hi ↦ h i (mem_support_iff.mp (Finset.mem_coe.mp hi))⟩

/-- In any complete evolution algebra over a field `K` with natural basis `b`, the two-sided
annihilator equals the span of the basis vectors whose squares vanish. -/
theorem annihilator_eq_span_mul_self_eq_zero {ι K E : Type*} [Field K]
    [NonUnitalNonAssocRing E] [Module K E] [IsScalarTower K E E] [SMulCommClass K E E]
    (hcomp : IsComplete K E) (b : Module.Basis ι K E) (hb : IsNaturalBasis b) :
    NonAssocAlgebra.annihilator K E = Submodule.span K (b '' {i : ι | b i * b i = 0}) := by
  refine le_antisymm (fun x hx ↦ ?_) (Submodule.span_le.mpr ?_)
  · rw [mem_span_image_iff_nat]
    intro i hi
    have hmul : x * b i = 0 := ((NonAssocAlgebra.mem_annihilator_iff.mp hx) (b i)).1
    rw [hb.mul_basis_eq_smul_mul_self x i] at hmul
    exact (smul_eq_zero.mp hmul).resolve_left hi
  · rintro _ ⟨i, hi, rfl⟩
    exact hcomp.mem_annihilator_of_mul_self_eq_zero hi

private lemma span_image_subset_not_set {ι K E : Type*} [Field K] [NonUnitalNonAssocSemiring E]
    [Module K E] (b : Module.Basis ι K E) (S : Finset ι) {z : E}
    (hz : z ∈ Submodule.span K ((fun i : ι ↦ b i * b i) '' {i : ι | i ∉ S})) :
    ∃ (s : Finset {i : ι // b i * b i ≠ 0}) (coeff : {i : ι // b i * b i ≠ 0} → K),
      (∀ j ∈ s, j.val ∉ S) ∧ z = ∑ j ∈ s, coeff j • (b j.val * b j.val) := by
  classical
  induction hz using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨i, hiS, hiw⟩ := hw
    rw [← hiw]
    by_cases h0 : b i * b i = 0
    · exact ⟨∅, fun _ ↦ 0, fun _ h ↦ absurd h (Finset.notMem_empty _), by simp [h0]⟩
    · refine ⟨{⟨i, h0⟩}, fun _ ↦ 1, fun j hj ↦ ?_, by simp⟩
      rw [Finset.mem_singleton] at hj
      subst hj
      exact hiS
  | zero =>
    exact ⟨∅, fun _ ↦ 0, fun _ h ↦ absurd h (Finset.notMem_empty _), by simp⟩
  | add x y _ _ ihx ihy =>
    obtain ⟨s₁, c₁, hs₁, rfl⟩ := ihx
    obtain ⟨s₂, c₂, hs₂, rfl⟩ := ihy
    refine ⟨s₁ ∪ s₂, fun j ↦ (if j ∈ s₁ then c₁ j else 0) + (if j ∈ s₂ then c₂ j else 0),
      fun j hj ↦ (Finset.mem_union.mp hj).elim (hs₁ j) (hs₂ j), ?_⟩
    simp_rw [add_smul, Finset.sum_add_distrib]
    congr 1
    · rw [← Finset.sum_subset Finset.subset_union_left fun j _ hnj ↦ by simp [hnj]]
      exact Finset.sum_congr rfl fun j hj ↦ by simp [hj]
    · rw [← Finset.sum_subset Finset.subset_union_right fun j _ hnj ↦ by simp [hnj]]
      exact Finset.sum_congr rfl fun j hj ↦ by simp [hj]
  | smul r x _ ihx =>
    obtain ⟨s, c, hs, rfl⟩ := ihx
    exact ⟨s, fun j ↦ r * c j, hs, by rw [Finset.smul_sum]; simp_rw [smul_smul]⟩

private theorem not_sum_mul_self_mem_annihilator {ι K E : Type*} [Field K] [IsAlgClosed K]
    [NonUnitalNonAssocRing E] [Module K E] [IsScalarTower K E E] [SMulCommClass K E E]
    (hcomp : IsComplete K E) (b : Module.Basis ι K E)
    (hb : IsNaturalBasis b) (S : Finset ι) (hcard : 2 ≤ S.card) (coeff : ι → K)
    (hcoeff : ∀ i ∈ S, coeff i ≠ 0) (hsq : ∀ i ∈ S, b i * b i ≠ 0) :
    (∑ i ∈ S, coeff i • (b i * b i)) ∉ NonAssocAlgebra.annihilator K E := by
  classical
  intro hv
  have hsqrt : ∀ i : ι, ∃ d : K, d ^ 2 = coeff i :=
    fun i ↦ IsAlgClosed.exists_pow_nat_eq (coeff i) (by decide : 0 < 2)
  choose d hd using hsqrt
  let u : E := ∑ i ∈ S, d i • b i
  let v : E := ∑ i ∈ S, coeff i • (b i * b i)
  have huv : u * u = v := by
    calc u * u
        = ∑ i ∈ S, (d i • b i) * (∑ j ∈ S, d j • b j) := Finset.sum_mul _ _ _
      _ = v := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum, Finset.sum_eq_single i]
        · rw [smul_mul_assoc, mul_smul_comm, smul_smul, ← sq, hd i]
        · intro j _ hji
          rw [smul_mul_assoc, mul_smul_comm, smul_smul, hb i j hji.symm, smul_zero]
        · intro hni; exact (hni ‹_›).elim
  have hv_ann := NonAssocAlgebra.mem_annihilator_iff.mp hv
  have huv_ann : u * v = 0 := (hv_ann u).2
  have hvu_ann : v * u = 0 := (hv_ann u).1
  have hvv_ann : v * v = 0 := (hv_ann v).1
  have hmul_span : ∀ x y : E, x ∈ Submodule.span K ({u, v} : Set E) →
      y ∈ Submodule.span K ({u, v} : Set E) → x * y ∈ Submodule.span K ({v} : Set E) := by
    intro x y hx hy
    obtain ⟨a₁, c₁, rfl⟩ := Submodule.mem_span_pair.mp hx
    obtain ⟨a₂, c₂, rfl⟩ := Submodule.mem_span_pair.mp hy
    have hprod : (a₁ • u + c₁ • v) * (a₂ • u + c₂ • v) = (a₁ * a₂) • v := by
      rw [add_mul, mul_add, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul, huv,
        smul_mul_assoc, mul_smul_comm, huv_ann, smul_zero,
        smul_mul_assoc, mul_smul_comm, hvu_ann, smul_zero,
        smul_mul_assoc, mul_smul_comm, hvv_ann, smul_zero]
      simp
    rw [hprod]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton v))
  have hmul : ∀ x y : E, x ∈ Submodule.span K ({u, v} : Set E) →
      y ∈ Submodule.span K ({u, v} : Set E) → x * y ∈ Submodule.span K ({u, v} : Set E) :=
    fun x y hx hy ↦ Submodule.span_mono (Set.singleton_subset_iff.mpr (Set.mem_insert_of_mem u rfl))
      (hmul_span x y hx hy)
  let SubAlg : NonUnitalSubalgebra K E :=
    (Submodule.span K ({u, v} : Set E)).toNonUnitalSubalgebra hmul
  obtain ⟨U, bS, _, T, c, f, hc, _, hcompat⟩ := hcomp.exists_naturalBasis_extension SubAlg
  let W : Submodule K E := Submodule.span K ({v} : Set E) ⊔
    Submodule.span K ((fun i : ι ↦ b i * b i) '' {i : ι | i ∉ S})
  have hli := hcomp.linearIndependent_mul_self_of_ne_zero b hb
  let fS : {i : ι // i ∈ S} → {i : ι // b i * b i ≠ 0} := fun i ↦ ⟨i.val, hsq i.val i.property⟩
  have hfS : Function.Injective fS := fun a b h ↦ Subtype.ext (Subtype.mk.inj h)
  let S' : Finset {i : ι // b i * b i ≠ 0} := S.attach.map ⟨fS, hfS⟩
  have hu_repr : ∀ i : ι, b.repr u i = if i ∈ S then d i else 0 := fun i ↦ by
    change FunLike.evalAddMonoidHom (ι →₀ K) i (b.repr (∑ k ∈ S, d k • b k)) = _
    rw [map_sum, map_sum]
    simp only [FunLike.evalAddMonoidHom_apply, map_smul, smul_apply, smul_eq_mul,
      b.repr_self]
    split_ifs with hi
    · rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hki
        rw [Finsupp.single_eq_of_ne hki.symm, mul_zero]
      · intro hni
        exact (hni hi).elim
    · refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hne : k ≠ i := fun h ↦ hi (h ▸ hk)
      rw [Finsupp.single_eq_of_ne hne.symm, mul_zero]
  have hct_mem : ∀ t : T, c t * c t ∈ W := by
    intro t
    by_cases ht : ∃ x : U, f x = t
    · obtain ⟨x, rfl⟩ := ht
      rw [← hcompat x]
      exact Submodule.mem_sup_left (hmul_span _ _ (bS x).property (bS x).property)
    · push Not at ht
      let uS : SubAlg := ⟨u, Submodule.subset_span (Set.mem_insert u {v})⟩
      have hu_sum : u = ∑ x ∈ support bS uS, bS.repr uS x • c (f x) := by
        have h := congrArg Subtype.val (sum_support_smul_basis bS uS).symm
        simpa [uS, hcompat] using h
      have huct : u * c t = 0 := by
        rw [hu_sum, Finset.sum_mul]
        refine Finset.sum_eq_zero fun x _ ↦ ?_
        rw [smul_mul_assoc, hc (f x) t (ht x), smul_zero]
      have huct_b : u * c t =
          ∑ j ∈ S', (d j.val * b.repr (c t) j.val) • (b j.val * b j.val) := by
        rw [hb.mul_eq_sum_repr]
        have hsub : (b.repr u).support ⊆ S := by
          intro i hi
          rw [Finsupp.mem_support_iff, hu_repr] at hi
          by_contra hni
          simp [hni] at hi
        have hsumS : (∑ i ∈ (b.repr u).support, (b.repr u i * b.repr (c t) i) • (b i * b i)) =
            ∑ i ∈ S, (d i * b.repr (c t) i) • (b i * b i) := by
          rw [Finset.sum_subset hsub]
          · refine Finset.sum_congr rfl fun i hi ↦ ?_
            simp [hu_repr i, hi]
          · intro i _ hni
            rw [Finsupp.notMem_support_iff.mp hni, zero_mul, zero_smul]
        rw [hsumS, Finset.sum_map, ← Finset.sum_attach S]
        rfl
      have hS_sum : ∑ j ∈ S', (d j.val * b.repr (c t) j.val) • (b j.val * b j.val) = 0 :=
        huct_b.symm.trans huct
      have hct_zero : ∀ i ∈ S, b.repr (c t) i = 0 := by
        intro i hi
        have hi' : (⟨i, hsq i hi⟩ : {k : ι // b k * b k ≠ 0}) ∈ S' :=
          Finset.mem_map.mpr ⟨⟨i, hi⟩, Finset.mem_attach S ⟨i, hi⟩, rfl⟩
        have hmul0 := linearIndependent_iff'.mp hli S' (fun j ↦ d j.val * b.repr (c t) j.val)
          hS_sum ⟨i, hsq i hi⟩ hi'
        have hd0 : d i ≠ 0 := fun h ↦ hcoeff i hi (by simpa [h] using (hd i).symm)
        exact (mul_eq_zero.mp hmul0).resolve_left hd0
      refine Submodule.mem_sup_right ?_
      rw [hb.mul_eq_sum_repr]
      refine Submodule.sum_mem _ fun i hi ↦ Submodule.smul_mem _ _ (Submodule.subset_span ?_)
      have hi0 : b.repr (c t) i ≠ 0 := Finsupp.mem_support_iff.mp hi
      exact ⟨i, fun h ↦ hi0 (hct_zero i h), rfl⟩
  have hsq_le : NonAssocAlgebra.squareSubmodule K E ≤ W := by
    rw [squareSubmodule_eq_span_mul_self c hc, Submodule.span_le]
    rintro _ ⟨t, rfl⟩
    exact hct_mem t
  obtain ⟨i₁, hi₁, i₂, hi₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
  have hbi₁_mem : b i₁ * b i₁ ∈ W :=
    hsq_le (NonAssocAlgebra.mul_mem_squareSubmodule (b i₁) (b i₁))
  obtain ⟨z₁, hz₁, z₂, hz₂, hsum_eq⟩ := Submodule.mem_sup.mp hbi₁_mem
  obtain ⟨lam, rfl⟩ := Submodule.mem_span_singleton.mp hz₁
  obtain ⟨s, coeff', hs, rfl⟩ := span_image_subset_not_set b S hz₂
  let j₁ : {i : ι // b i * b i ≠ 0} := ⟨i₁, hsq i₁ hi₁⟩
  let j₂ : {i : ι // b i * b i ≠ 0} := ⟨i₂, hsq i₂ hi₂⟩
  have hj₁₂ : j₁ ≠ j₂ := Subtype.coe_ne_coe.mp hne
  let sAll : Finset {i : ι // b i * b i ≠ 0} := s ∪ S'
  let cAll : {i : ι // b i * b i ≠ 0} → K := fun j ↦
    (if j = j₁ then 1 else 0) - lam * (if j.val ∈ S then coeff j.val else 0) -
      (if j ∈ s then coeff' j else 0)
  have hj₁_mem : j₁ ∈ sAll :=
    Finset.mem_union_right s (Finset.mem_map.mpr ⟨⟨i₁, hi₁⟩, Finset.mem_attach S _, rfl⟩)
  have hj₂_mem : j₂ ∈ sAll :=
    Finset.mem_union_right s (Finset.mem_map.mpr ⟨⟨i₂, hi₂⟩, Finset.mem_attach S _, rfl⟩)
  have hzero_comb : ∑ j ∈ sAll, cAll j • (b j.val * b j.val) = 0 := by
    have hsplit : ∑ j ∈ sAll, cAll j • (b j.val * b j.val) =
        (∑ j ∈ sAll, (if j = j₁ then (1 : K) else 0) • (b j.val * b j.val)) -
        (∑ j ∈ sAll, (lam * (if j.val ∈ S then coeff j.val else 0)) • (b j.val * b j.val)) -
        (∑ j ∈ sAll, (if j ∈ s then coeff' j else 0) • (b j.val * b j.val)) := by
      simp_rw [cAll, sub_smul, Finset.sum_sub_distrib]
    have hterm1 : (∑ j ∈ sAll, (if j = j₁ then (1 : K) else 0) • (b j.val * b j.val)) =
        b i₁ * b i₁ := by
      rw [Finset.sum_eq_single j₁]
      · simp [j₁]
      · intro j _ hjj₁; simp [hjj₁]
      · intro hnj₁; exact (hnj₁ hj₁_mem).elim
    have hterm2 : (∑ j ∈ sAll, (lam * (if j.val ∈ S then coeff j.val else 0)) •
        (b j.val * b j.val)) =
        lam • v := by
      have hsub2 :
          (∑ j ∈ sAll, (lam * (if j.val ∈ S then coeff j.val else 0)) • (b j.val * b j.val)) =
          ∑ j ∈ S', (lam * (if j.val ∈ S then coeff j.val else 0)) • (b j.val * b j.val) := by
        refine (Finset.sum_subset Finset.subset_union_right fun j _ hnj ↦ ?_).symm
        have hns : j.val ∉ S := fun hjS ↦
          hnj (Finset.mem_map.mpr ⟨⟨j.val, hjS⟩, Finset.mem_attach S _, Subtype.ext rfl⟩)
        simp [hns]
      rw [hsub2]
      have hv_eq : v = ∑ j ∈ S', coeff j.val • (b j.val * b j.val) := by
        rw [Finset.sum_map]
        simpa [fS] using (Finset.sum_attach S fun i ↦ coeff i • (b i * b i)).symm
      rw [hv_eq, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      obtain ⟨⟨i, hiS⟩, _, rfl⟩ := Finset.mem_map.mp hj
      simp [fS, hiS, smul_smul]
    have hterm3 : (∑ j ∈ sAll, (if j ∈ s then coeff' j else 0) • (b j.val * b j.val)) =
        ∑ j ∈ s, coeff' j • (b j.val * b j.val) := by
      rw [← Finset.sum_subset Finset.subset_union_left fun j _ hnj ↦ by simp [hnj]]
      exact Finset.sum_congr rfl fun j hj ↦ by simp [hj]
    rw [hsplit, hterm1, hterm2, hterm3, ← hsum_eq, sub_sub, add_comm (lam • v), sub_self]
  have hj₁_ns : j₁ ∉ s := fun h ↦ hs j₁ h hi₁
  have hj₂_ns : j₂ ∉ s := fun h ↦ hs j₂ h hi₂
  have hcoef₁ := linearIndependent_iff'.mp hli sAll cAll hzero_comb j₁ hj₁_mem
  have hcoef₂ := linearIndependent_iff'.mp hli sAll cAll hzero_comb j₂ hj₂_mem
  simp only [cAll, ↓reduceIte, hj₁_ns, hj₂_ns, hj₁₂.symm, j₁, j₂, hi₁, hi₂, sub_zero,
    zero_sub, neg_eq_zero, mul_eq_zero] at hcoef₁ hcoef₂
  rcases hcoef₂ with hlam | hci₂
  · rw [hlam, zero_mul, sub_zero] at hcoef₁
    exact one_ne_zero hcoef₁
  · exact hcoeff i₂ hi₂ hci₂

/-- Over an algebraically closed field `K`, in any complete evolution algebra `E` with natural
basis `b`, the sum `b i₁ * b i₁ + b i₂ * b i₂` of squares of two distinct basis vectors with
nonzero squares cannot lie in `NonAssocAlgebra.annihilator K E`. -/
theorem not_exists_pair_mul_self_mem_annihilator {ι K E : Type*} [Field K] [IsAlgClosed K]
    [NonUnitalNonAssocRing E] [Module K E] [IsScalarTower K E E] [SMulCommClass K E E]
    (hcomp : IsComplete K E) (b : Module.Basis ι K E)
    (hb : IsNaturalBasis b) {i₁ i₂ : ι} (hne : i₁ ≠ i₂)
    (hi₁ : b i₁ * b i₁ ≠ 0) (hi₂ : b i₂ * b i₂ ≠ 0) :
    b i₁ * b i₁ + b i₂ * b i₂ ∉ NonAssocAlgebra.annihilator K E := by
  classical
  have hsum := not_sum_mul_self_mem_annihilator hcomp b hb {i₁, i₂}
    (by rw [Finset.card_pair hne]) (fun _ ↦ 1) (fun _ _ ↦ one_ne_zero)
    (fun i hi ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl <;> assumption)
  rwa [Finset.sum_pair hne, one_smul, one_smul] at hsum

private noncomputable def rankTailSubmodule {ι K A : Type*} [Field K] [NonUnitalNonAssocRing A]
    [Module K A] (b : Module.Basis ι K A) (f : ι → ℕ) (r : ℕ) : Submodule K A :=
  Submodule.span K (b '' {i : ι | r ≤ f i})

private theorem mul_mem_rankTailSubmodule_of_mem_left {ι K A : Type*} [Field K]
    [NonUnitalNonAssocRing A] [Module K A] [IsScalarTower K A A] [SMulCommClass K A A]
    (b : Module.Basis ι K A) (hb : IsNaturalBasis b) (f : ι → ℕ)
    (hf : ∀ i j : ι, structureMatrix b i j ≠ 0 → f i < f j) {r : ℕ} {x y : A}
    (hx : x ∈ rankTailSubmodule b f r) : x * y ∈ rankTailSubmodule b f (r + 1) := by
  simp only [rankTailSubmodule, mem_span_image_iff_nat, Set.mem_ofPred_eq] at hx ⊢
  intro j hj
  rw [hb.mul_eq_sum_repr] at hj
  have hne : ∃ i : ι, b.repr x i ≠ 0 ∧ structureMatrix b i j ≠ 0 := by
    by_contra hall
    push Not at hall
    have hj' : FunLike.evalAddMonoidHom (ι →₀ K) j (∑ i ∈ (b.repr x).support,
        b.repr ((b.repr x i * b.repr y i) • (b i * b i))) ≠ 0 := by
      simpa [map_sum] using hj
    rw [map_sum] at hj'
    apply hj'
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    simp only [FunLike.evalAddMonoidHom_apply, map_smul, smul_apply, smul_eq_mul,
      show b.repr (b i * b i) j = 0 from hall i (Finsupp.mem_support_iff.mp hi), mul_zero]
  obtain ⟨i, hi, hadj⟩ := hne
  have hri : r ≤ f i := hx i hi
  have hlt : f i < f j := hf i j hadj
  omega

private theorem lowerPower_le_rankTailSubmodule {ι K A : Type*} [Field K]
    [NonUnitalNonAssocRing A] [Module K A] [IsScalarTower K A A] [SMulCommClass K A A]
    (b : Module.Basis ι K A) (hb : IsNaturalBasis b) (f : ι → ℕ)
    (hf : ∀ i j : ι, structureMatrix b i j ≠ 0 → f i < f j) :
    ∀ r k : ℕ, 2 ^ r < k → NonAssocAlgebra.lowerPower K A k ≤ rankTailSubmodule b f (r + 1) := by
  intro r
  induction r with
  | zero =>
    intro k hk
    refine le_trans (NonAssocAlgebra.lowerPower_antitone K A (by omega)
      (show 2 ≤ k by simp at hk; omega)) ?_
    rw [NonAssocAlgebra.lowerPower_two, NonAssocAlgebra.squareSubmodule_def,
      NonAssocAlgebra.mulSubmodule_le_iff]
    exact fun x _ y _ ↦ mul_mem_rankTailSubmodule_of_mem_left b hb f hf
      ((mem_span_image_iff_nat b _ x).mpr fun _ _ ↦ Nat.zero_le _)
  | succ r ih =>
    intro k hk
    have hk2 : 2 ≤ k := by have := Nat.one_le_pow (r + 1) 2 (by omega); omega
    rw [NonAssocAlgebra.lowerPower_eq_iSup K A hk2]
    refine iSup₂_le fun i hi ↦ ?_
    simp only [Finset.mem_Ico] at hi
    rw [NonAssocAlgebra.mulSubmodule_le_iff]
    intro x hx y hy
    have hpow : 2 ^ (r + 1) = 2 ^ r + 2 ^ r := by ring
    by_cases hgt : 2 ^ r < i
    · exact mul_mem_rankTailSubmodule_of_mem_left b hb f hf (ih i hgt hx)
    · rw [hb.comm]
      exact mul_mem_rankTailSubmodule_of_mem_left b hb f hf (ih (k - i) (by omega) hy)

private theorem lowerPower_eq_bot_of_rankMap {ι K A : Type*} [Field K]
    [NonUnitalNonAssocRing A] [Module K A] [IsScalarTower K A A] [SMulCommClass K A A]
    (b : Module.Basis ι K A) (hb : IsNaturalBasis b) (f : ι → ℕ) {m : ℕ} (hm : 1 ≤ m)
    (hflt : ∀ i : ι, f i < m) (hf : ∀ i j : ι, structureMatrix b i j ≠ 0 → f i < f j) :
    NonAssocAlgebra.lowerPower K A (2 ^ (m - 1) + 1) = ⊥ := by
  refine le_bot_iff.mp (le_trans (lowerPower_le_rankTailSubmodule b hb f hf (m - 1)
    (2 ^ (m - 1) + 1) (by omega)) fun x hx ↦ (Submodule.mem_bot K).mpr ?_)
  rw [rankTailSubmodule, mem_span_image_iff_nat] at hx
  apply b.repr.injective
  ext i
  rw [map_zero, zero_apply]
  by_contra hxi
  have hle : m - 1 + 1 ≤ f i := hx i hxi
  have hlt := hflt i
  omega

/-- Every `s`-dimensional (`1 ≤ s`) evolution algebra `OfMatrix ω` whose structure matrix `ω` is
strictly upper-triangular with nonzero superdiagonal (`∀ i, ω i (i + 1) ≠ 0`) is nilpotent of
maximal index `2 ^ (s - 1) + 1`. -/
theorem isNilpotentOfIndex_of_strictlyUpperTriangular_superdiag {K : Type u} [Field K] {s : ℕ}
    (hs : 1 ≤ s) (ω : Matrix (Fin s) (Fin s) K)
    (hupper : ∀ i j : Fin s, ω i j ≠ 0 → i < j)
    (hsuper : ∀ (i : Fin s) (hi : i.val + 1 < s), ω i ⟨i.val + 1, hi⟩ ≠ 0) :
    NonAssocAlgebra.IsNilpotentOfIndex K (OfMatrix ω) (2 ^ (s - 1) + 1) := by
  classical
  let A := OfMatrix ω
  let b := stdBasis ω
  have hb : IsNaturalBasis b := isNaturalBasis_stdBasis ω
  have hpow_pos : 1 ≤ 2 ^ (s - 1) := Nat.one_le_pow _ _ (by omega)
  have hbot : NonAssocAlgebra.lowerPower K A (2 ^ (s - 1) + 1) = ⊥ :=
    lowerPower_eq_bot_of_rankMap b hb (fun i ↦ i.val) hs (fun i ↦ i.isLt) fun i j hij ↦ by
      rw [structureMatrix_stdBasis] at hij
      exact Fin.lt_def.mp (hupper i j hij)
  have htail : ∀ r : ℕ, (hr : r < s) →
      b ⟨r, hr⟩ ∈ NonAssocAlgebra.lowerPower K A (2 ^ r) ⊔
        Submodule.span K (b '' {j : Fin s | r < j.val}) := by
    intro r
    induction r with
    | zero =>
      intro hr
      refine Submodule.mem_sup_left ?_
      simp
    | succ r ih =>
      intro hr
      have hr0 : r < s := by omega
      obtain ⟨y, hy, z, hz, hsum_eq⟩ := Submodule.mem_sup.mp (ih hr0)
      have hy_eq : y = b ⟨r, hr0⟩ - z := eq_sub_of_add_eq hsum_eq
      have hdiff : b ⟨r, hr0⟩ - z ∈ NonAssocAlgebra.lowerPower K A (2 ^ r) := hy_eq ▸ hy
      have hsq_mem : (b ⟨r, hr0⟩ - z) * (b ⟨r, hr0⟩ - z) ∈
          NonAssocAlgebra.lowerPower K A (2 ^ (r + 1)) := by
        rw [show 2 ^ (r + 1) = 2 ^ r + 2 ^ r by ring]
        exact NonAssocAlgebra.mul_mem_lowerPower (Nat.one_le_pow _ _ (by omega))
          (Nat.one_le_pow _ _ (by omega)) hdiff hdiff
      have hdisj : Disjoint (support b (b ⟨r, hr0⟩)) (support b z) := by
        rw [Finset.disjoint_left]
        intro j hj₁ hj₂
        have hjr : j = ⟨r, hr0⟩ := Finset.mem_singleton.mp (support_basis b ⟨r, hr0⟩ ▸ hj₁)
        have hlt := (mem_span_image_iff_support_subset b _ _).mp hz hj₂
        rw [hjr] at hlt
        exact lt_irrefl r hlt
      have hsq_expand : (b ⟨r, hr0⟩ - z) * (b ⟨r, hr0⟩ - z) =
          b ⟨r, hr0⟩ * b ⟨r, hr0⟩ + z * z := by
        rw [sub_eq_add_neg, hb.mul_self_add_of_disjoint_support (by simpa using hdisj),
          neg_mul, mul_neg, neg_neg]
      have hsum_sq : z * z ∈ Submodule.span K (b '' {j : Fin s | r + 1 < j.val}) := by
        rw [hb.mul_eq_sum_repr]
        refine Submodule.sum_mem _ fun j hj ↦ ?_
        have hjr : r < j.val :=
          (mem_span_image_iff_nat b _ z).mp hz j (Finsupp.mem_support_iff.mp hj)
        rw [mul_self_eq_sum_structureMatrix, Finset.smul_sum]
        refine Submodule.sum_mem _ fun l _ ↦ ?_
        by_cases hl0 : structureMatrix (stdBasis ω) j l = 0
        · change ((b.repr z) j * (b.repr z) j) • structureMatrix (stdBasis ω) j l • b l ∈
            Submodule.span K (b '' {j : Fin s | r + 1 < j.val})
          rw [hl0, zero_smul, smul_zero]
          exact Submodule.zero_mem _
        · rw [structureMatrix_stdBasis] at hl0
          have hjl : j.val < l.val := Fin.lt_def.mp (hupper j l hl0)
          rw [smul_smul]
          exact Submodule.smul_mem _ _
            (Submodule.subset_span ⟨l, Nat.lt_of_le_of_lt hjr hjl, rfl⟩)
      have hbr_split : b ⟨r, hr0⟩ * b ⟨r, hr0⟩ =
          ω ⟨r, hr0⟩ ⟨r + 1, hr⟩ • b ⟨r + 1, hr⟩ +
          ∑ l ∈ Finset.univ.filter (fun l : Fin s ↦ r + 1 < l.val),
            ω ⟨r, hr0⟩ l • b l := by
        have hmul_b : b ⟨r, hr0⟩ * b ⟨r, hr0⟩ = ∑ l : Fin s, ω ⟨r, hr0⟩ l • b l := by
          rw [mul_self_eq_sum_structureMatrix b ⟨r, hr0⟩]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          simp only [b, structureMatrix_stdBasis]
        rw [hmul_b,
          ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun l : Fin s ↦ r + 1 < l.val),
          add_comm]
        congr 1
        refine Finset.sum_eq_single (⟨r + 1, hr⟩ : Fin s) (fun l hl hne ↦ ?_) (fun hni ↦ ?_)
        · have hnot : ¬ (r + 1 < l.val) := (Finset.mem_filter.mp hl).2
          by_cases h0 : ω ⟨r, hr0⟩ l = 0
          · rw [h0, zero_smul]
          · exfalso
            have hrl : r < l.val := Fin.lt_def.mp (hupper ⟨r, hr0⟩ l h0)
            have hne_val : l.val ≠ r + 1 := fun h ↦ hne (Fin.ext h)
            omega
        · exfalso
          exact hni (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩)
      have hrest_mem : (∑ l ∈ Finset.univ.filter (fun l : Fin s ↦ r + 1 < l.val),
          ω ⟨r, hr0⟩ l • b l) + z * z ∈
          Submodule.span K (b '' {j : Fin s | r + 1 < j.val}) :=
        Submodule.add_mem _ (Submodule.sum_mem _ fun l hl ↦
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, (Finset.mem_filter.mp hl).2, rfl⟩))
          hsum_sq
      have hscaled : ω ⟨r, hr0⟩ ⟨r + 1, hr⟩ • b ⟨r + 1, hr⟩ =
          ((b ⟨r, hr0⟩ - z) * (b ⟨r, hr0⟩ - z)) -
          ((∑ l ∈ Finset.univ.filter (fun l : Fin s ↦ r + 1 < l.val),
            ω ⟨r, hr0⟩ l • b l) + z * z) := by
        rw [hsq_expand, hbr_split]
        abel
      have hscaled_mem : ω ⟨r, hr0⟩ ⟨r + 1, hr⟩ • b ⟨r + 1, hr⟩ ∈
          NonAssocAlgebra.lowerPower K A (2 ^ (r + 1)) ⊔
            Submodule.span K (b '' {j : Fin s | r + 1 < j.val}) := by
        rw [hscaled]
        exact Submodule.sub_mem _ (Submodule.mem_sup_left hsq_mem)
          (Submodule.mem_sup_right hrest_mem)
      have hne0 := hsuper ⟨r, hr0⟩ hr
      have hsmul := Submodule.smul_mem _ (ω ⟨r, hr0⟩ ⟨r + 1, hr⟩)⁻¹ hscaled_mem
      rwa [smul_smul, inv_mul_cancel₀ hne0, one_smul] at hsmul
  refine ⟨by omega, hbot, fun hbot' ↦ ?_⟩
  rw [Nat.add_sub_cancel] at hbot'
  have hlast := htail (s - 1) (by omega)
  have hempty : {j : Fin s | s - 1 < j.val} = ∅ := by
    ext j
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
    omega
  rw [hempty, Set.image_empty, Submodule.span_empty, sup_bot_eq, hbot', Submodule.mem_bot] at hlast
  exact b.ne_zero ⟨s - 1, by omega⟩ hlast

/-- Every `s`-dimensional (`1 ≤ s`) evolution algebra `E'` of maximal nilpotency index
`2 ^ (s - 1) + 1` has `Module.finrank K (NonAssocAlgebra.squareSubmodule K E') = s - 1`. -/
theorem finrank_squareSubmodule_eq_of_isNilpotentOfIndex {K : Type u} {E' : Type w} [Field K]
    [NonUnitalNonAssocRing E'] [Module K E'] [IsScalarTower K E' E'] [SMulCommClass K E' E']
    [FiniteDimensional K E'] {s : ℕ} (hs : 1 ≤ s) (hE : IsEvolutionAlgebra K E')
    (hdim : Module.finrank K E' = s)
    (hnilIdx : NonAssocAlgebra.IsNilpotentOfIndex K E' (2 ^ (s - 1) + 1)) :
    Module.finrank K (NonAssocAlgebra.squareSubmodule K E') = s - 1 := by
  have hnil : NonAssocAlgebra.IsNilpotent K E' :=
    ⟨2 ^ (s - 1) + 1, Nat.le_add_left 1 _, hnilIdx.2.1⟩
  obtain ⟨ι, b₀, hb₀⟩ := isEvolutionAlgebra_iff_exists_basis.mp hE
  have hfin : Finite ι := Module.Finite.finite_basis b₀
  let _ : Fintype ι := Fintype.ofFinite ι
  have hcard : Fintype.card ι = s := by rw [← Module.finrank_eq_card_basis b₀, hdim]
  let b₁ : Module.Basis (Fin s) K E' := b₀.reindex ((Fintype.equivFin ι).trans (finCongr hcard))
  have hb₁ : IsNaturalBasis b₁ := fun i j hij ↦ by
    simp only [b₁, Module.Basis.reindex_apply]
    exact hb₀ _ _ fun h ↦ hij (((Fintype.equivFin ι).trans (finCongr hcard)).symm.injective h)
  obtain ⟨e, he⟩ := (isNilpotent_iff_exists_strictlyUpperTriangular b₁ hb₁).mp hnil
  let b : Module.Basis (Fin s) K E' := b₁.reindex (e.trans (finCongr (Fintype.card_fin s)))
  have hb : IsNaturalBasis b := fun i j hij ↦ by
    simp only [b, Module.Basis.reindex_apply]
    exact hb₁ _ _ fun h ↦ hij ((e.trans (finCongr (Fintype.card_fin s))).symm.injective h)
  have hupper : ∀ i j : Fin s, structureMatrix b i j ≠ 0 → i < j := fun i j hij ↦ by
    simp only [b, structureMatrix_apply, Module.Basis.reindex_apply,
      Module.Basis.repr_reindex_apply] at hij
    have hij' : structureMatrix b₁ ((e.trans (finCongr (Fintype.card_fin s))).symm i)
        ((e.trans (finCongr (Fintype.card_fin s))).symm j) ≠ 0 := hij
    have hlt := Fin.lt_def.mp (he _ _ hij')
    rw [Equiv.symm_trans_apply, Equiv.apply_symm_apply,
      Equiv.symm_trans_apply, Equiv.apply_symm_apply] at hlt
    exact Fin.lt_def.mpr hlt
  rcases eq_or_lt_of_le hs with rfl | hs2
  · simp only [Nat.sub_self, pow_zero, Nat.reduceAdd, NonAssocAlgebra.isNilpotentOfIndex_iff,
      NonAssocAlgebra.lowerPower_two] at hnilIdx
    rw [hnilIdx.2.1, finrank_bot]
  · have hsuper : ∀ r : Fin (s - 1),
        structureMatrix b ⟨r.val, by omega⟩ ⟨r.val + 1, by omega⟩ ≠ 0 := by
      intro r hzero
      let f : Fin s → ℕ := fun j ↦ if j.val ≤ r.val then j.val else j.val - 1
      have hflt : ∀ j : Fin s, f j < s - 1 := fun j ↦ by
        dsimp only [f]
        split_ifs <;> omega
      have hfmono : ∀ i j : Fin s, structureMatrix b i j ≠ 0 → f i < f j := fun i j hij ↦ by
        have hij_lt : i.val < j.val := Fin.lt_def.mp (hupper i j hij)
        dsimp only [f]
        split_ifs with hi hj hj
        · exact hij_lt
        · by_contra hle
          have hrs : r.val + 1 < s := Nat.add_lt_of_lt_sub r.isLt
          have hi_val : i.val = r.val := by omega
          have hj_val : j.val = r.val + 1 := by omega
          have hij_eq : structureMatrix b i j =
              structureMatrix b ⟨r.val, by omega⟩ ⟨r.val + 1, hrs⟩ :=
            congrArg₂ (structureMatrix b) (Fin.ext hi_val) (Fin.ext hj_val)
          exact hij (hij_eq.trans hzero)
        · omega
        · omega
      have hbot_small := lowerPower_eq_bot_of_rankMap b hb f (by omega) hflt hfmono
      have hpow_le : 2 ^ ((s - 1) - 1) + 1 ≤ 2 ^ (s - 1) := by
        have hs_eq : s - 1 = ((s - 1) - 1) + 1 := by omega
        calc 2 ^ ((s - 1) - 1) + 1
            ≤ 2 ^ ((s - 1) - 1) + 2 ^ ((s - 1) - 1) :=
              Nat.add_le_add_left Nat.one_le_two_pow _
          _ = 2 ^ ((s - 1) - 1) * 2 := (mul_two _).symm
          _ = 2 ^ (((s - 1) - 1) + 1) := (pow_succ _ _).symm
          _ = 2 ^ (s - 1) := by rw [← hs_eq]
      have hbot_prev : NonAssocAlgebra.lowerPower K E' ((2 ^ (s - 1) + 1) - 1) = ⊥ := by
        rw [Nat.add_sub_cancel]
        exact le_bot_iff.mp (hbot_small ▸
          NonAssocAlgebra.lowerPower_antitone K E' (Nat.le_add_left 1 _) hpow_le)
      exact hnilIdx.2.2 hbot_prev
    let v : Fin (s - 1) → NonAssocAlgebra.squareSubmodule K E' := fun r ↦
      ⟨b ⟨r.val, by omega⟩ * b ⟨r.val, by omega⟩,
        NonAssocAlgebra.mul_mem_squareSubmodule _ _⟩
    have hv_li : LinearIndependent K v := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have hg_k : ∀ k : ℕ, (hk : k < s - 1) → g ⟨k, hk⟩ = 0 := by
        intro k
        induction k using Nat.strong_induction_on with
        | ind k ih =>
          intro hk
          have hcoord : FunLike.evalAddMonoidHom (Fin s →₀ K) (⟨k + 1, by omega⟩ : Fin s)
              (b.repr (∑ r : Fin (s - 1), (g r • v r : E'))) = 0 := by
            have h0 := congrArg (fun x : NonAssocAlgebra.squareSubmodule K E' ↦
              b.repr x.val ⟨k + 1, by omega⟩) hg
            simpa [Submodule.coe_sum] using h0
          simp only [map_sum, FunLike.evalAddMonoidHom_apply, map_smul, smul_apply,
            smul_eq_mul] at hcoord
          rw [Finset.sum_eq_single ⟨k, hk⟩] at hcoord
          · exact (mul_eq_zero.mp hcoord).resolve_right (hsuper ⟨k, hk⟩)
          · intro r _ hrk
            rcases Nat.lt_trichotomy r.val k with hlt | heq | hgt
            · rw [ih r.val hlt r.isLt, zero_mul]
            · exact False.elim (hrk (Fin.ext heq))
            · have h0 : b.repr (v r : E') ⟨k + 1, by omega⟩ = 0 := by
                by_contra hne0
                have hlt' := hupper ⟨r.val, by omega⟩ ⟨k + 1, by omega⟩ hne0
                exact absurd hlt' (by simp [Fin.lt_def]; omega)
              rw [h0, mul_zero]
          · intro hni; exact (hni (Finset.mem_univ _)).elim
      intro r
      exact hg_k r.val r.isLt
    have hv_span : ⊤ ≤ Submodule.span K (Set.range v) := by
      rintro ⟨x, hx⟩ _
      have hx' : x ∈ Submodule.span K (Set.range fun i ↦ b i * b i) := by
        rwa [← squareSubmodule_eq_span_mul_self b hb]
      obtain ⟨g, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hx'
      have hlast0 : b ⟨s - 1, by omega⟩ * b ⟨s - 1, by omega⟩ = 0 := by
        apply b.repr.injective
        ext j
        rw [map_zero, zero_apply]
        by_contra hne0
        have hlt : (s - 1 : ℕ) < j.val := Fin.lt_def.mp (hupper ⟨s - 1, by omega⟩ j hne0)
        omega
      have hsum_eq : (⟨g.sum fun i a ↦ a • (b i * b i), hx⟩ :
          NonAssocAlgebra.squareSubmodule K E') =
          ∑ r : Fin (s - 1), g ⟨r.val, by omega⟩ • v r := by
        apply Subtype.ext
        rw [Submodule.coe_sum]
        change (g.sum fun i a ↦ a • (b i * b i)) =
          ∑ r : Fin (s - 1), g ⟨r.val, by omega⟩ • (b ⟨r.val, by omega⟩ * b ⟨r.val, by omega⟩)
        rw [Finsupp.sum_fintype _ _ (fun i ↦ zero_smul K (b i * b i)),
          ← Finset.sum_erase_add _ _ (Finset.mem_univ (⟨s - 1, by omega⟩ : Fin s)),
          hlast0, smul_zero, add_zero]
        refine Finset.sum_bij
          (fun i hi ↦ ⟨i.val, Nat.lt_of_le_of_ne (Nat.le_pred_of_lt i.isLt)
            (fun h ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h))⟩)
          (fun _ _ ↦ Finset.mem_univ _)
          (fun (a₁ : Fin s) _ (a₂ : Fin s) _ h ↦ Fin.ext (Fin.mk.inj h))
          (fun r _ ↦ ⟨⟨r.val, by omega⟩, Finset.mem_erase.mpr
            ⟨fun h ↦ by have := Fin.mk.inj h; omega, Finset.mem_univ _⟩, Fin.ext rfl⟩)
          (fun _ _ ↦ rfl)
      rw [hsum_eq]
      exact Submodule.sum_mem _ fun r _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, rfl⟩)
    let bSq : Module.Basis (Fin (s - 1)) K (NonAssocAlgebra.squareSubmodule K E') :=
      Module.Basis.mk hv_li hv_span
    rw [Module.finrank_eq_card_basis bSq, Fintype.card_fin]

end NilpotentComplete

end EvolutionAlgebra
