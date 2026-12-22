module

public import PaperLib.Algebra.PolynomialIdentity.PartialLinearization

import Mathlib.Tactic.NoncommRing

/-!
# Upper Triangular Matrix Algebras: Filtration, Basis, Embeddings, and Commutator Powers

This module develops the structural foundations for polynomial identities of the algebra
$T_m(R) = \mathrm{Matrix.blockTriangularSubalgebra}\;R\;R\;(\mathrm{id} : \mathrm{Fin}\;m \to
\mathrm{Fin}\;m)$ of $m \times m$ upper triangular matrices over a commutative ring $R$:

1. **Filtration ideals (`Matrix.upperTriangularFilter`)**: the descending chain of two-sided
   ideals of $T_m(R)$ consisting of matrices vanishing on `(i, j)` whenever `j ≤ i + t`,
   multiplicative shift `filter t₁ * filter t₂ ⊆ filter (t₁ + t₂ + 1)`, commutator containment in
   `filter 0`, and nilpotency `filter (m - 1) = ⊥`.
2. **Matrix-unit basis and rank (`Matrix.upperTriangularBasis`,
   `Matrix.finrank_blockTriangularSubalgebra_id`)**: explicit `R`-basis indexed by
   `{ p : Fin m × Fin m // p.1 ≤ p.2 }`, yielding
   `finrank R (T_m R) = Fintype.card { p // p.1 ≤ p.2 }`.
3. **Chain embeddings (`Matrix.upperTriangularCastSuccNonUnital`,
   `Matrix.upperTriangularCastLENonUnital`, `Matrix.upperTriangularSuccHom`)**: injective
   zero-padded non-unital embeddings $T_k(R) \hookrightarrow T_m(R)$ (`k ≤ m`) preserving
   identities with `FreeAlgebra.wordCoeff p 1 = 0`, and injective unital diagonal-repeating
   embeddings $T_{m+1}(R) \hookrightarrow T_{m+2}(R)$ yielding
   `Algebra.tIdeal R X (T_{m+2} R) ≤ Algebra.tIdeal R X (T_{m+1} R)`.
4. **Commutator ideal powers (`FreeAlgebra.commutatorTwoSidedIdeal`,
   `FreeAlgebra.commutatorTwoSidedIdealPow`, `FreeAlgebra.commutatorTwoSidedIdealPow_le_tIdeal`,
   `FreeAlgebra.commutatorTwoSidedIdealPow_nat_eq_tIdealSpan`)**: characteristic-free containment
   `C^m ≤ Id_R(T_m(R))` and single-generator $T$-ideal presentation on `ℕ` via
   `((List.range m).map ...).prod`.

## Main declarations

- `Matrix.upperTriangularFilter`, `Matrix.mem_upperTriangularFilter_iff`,
  `Matrix.upperTriangularFilter_antitone`, `Matrix.mul_mem_upperTriangularFilter`,
  `Matrix.sub_mul_mem_upperTriangularFilter_zero`, `Matrix.upperTriangularFilter_eq_bot`.
- `Matrix.upperTriangularBasis`, `Matrix.finrank_blockTriangularSubalgebra_id`.
- `Matrix.upperTriangularCastLENonUnital`, `Matrix.upperTriangularCastSuccNonUnital`,
  `Matrix.satisfiesPoly_upperTriangular_of_le`, `Matrix.upperTriangularSuccHom`,
  `Algebra.tIdeal_upperTriangular_succ_succ_le`.
- `FreeAlgebra.commutatorTwoSidedIdeal`, `FreeAlgebra.commutatorTwoSidedIdealPow`,
  `FreeAlgebra.commutatorTwoSidedIdealPow_le_tIdeal`,
  `FreeAlgebra.commutatorTwoSidedIdealPow_nat_eq_tIdealSpan`.

## References

* Saikat Panja, Sachchidanand Prasad, *The image of polynomials and Waring type problems on
  upper triangular matrix algebras*, arXiv:2206.08827 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

/-! ### 1. Filtration Ideals on Upper Triangular Matrix Algebras -/

namespace Matrix

section UpperTriangularFilter

variable (R : Type*) [CommRing R]

/-- The `t`-th strictly upper-triangular filtration ideal of `T_m(R)`, consisting of upper
triangular `m × m` matrices whose `(i, j)` entries vanish whenever `(j : ℕ) ≤ (i : ℕ) + t`. -/
def upperTriangularFilter (m t : ℕ) :
    TwoSidedIdeal (blockTriangularSubalgebra R R (id : Fin m → Fin m)) :=
  TwoSidedIdeal.mk'
    {A : blockTriangularSubalgebra R R (id : Fin m → Fin m) |
      ∀ i j : Fin m, (j : ℕ) ≤ (i : ℕ) + t → (A : Matrix (Fin m) (Fin m) R) i j = 0}
    (fun i j _ ↦ by simp)
    (fun {A B} hA hB i j hij ↦ by
      rw [Subalgebra.coe_add, Matrix.add_apply, hA i j hij, hB i j hij, add_zero])
    (fun {A} hA i j hij ↦ by
      rw [Subalgebra.coe_neg, Matrix.neg_apply, hA i j hij, neg_zero])
    (fun {A B} hB i j hij ↦ by
      rw [Subalgebra.coe_mul, Matrix.mul_apply]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rcases lt_or_ge (k : ℕ) (i : ℕ) with hki | hik
      · rw [(mem_blockTriangularSubalgebra.mp A.property) hki, zero_mul]
      · rw [hB k j (by omega), mul_zero])
    (fun {A B} hA i j hij ↦ by
      rw [Subalgebra.coe_mul, Matrix.mul_apply]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rcases lt_or_ge (j : ℕ) (k : ℕ) with hjk | hkj
      · rw [(mem_blockTriangularSubalgebra.mp B.property) hjk, mul_zero]
      · rw [hA i k (by omega), zero_mul])

variable {R}

/-- Explicit carrier description of `Matrix.upperTriangularFilter`. -/
theorem upperTriangularFilter_def (m t : ℕ) :
    (upperTriangularFilter R m t :
        Set (blockTriangularSubalgebra R R (id : Fin m → Fin m))) =
      {A : blockTriangularSubalgebra R R (id : Fin m → Fin m) |
        ∀ i j : Fin m, (j : ℕ) ≤ (i : ℕ) + t → (A : Matrix (Fin m) (Fin m) R) i j = 0} :=
  TwoSidedIdeal.coe_mk' _ _ _ _ _ _

/-- Membership characterization for `Matrix.upperTriangularFilter`. -/
@[simp, grind =]
theorem mem_upperTriangularFilter_iff {m t : ℕ}
    {A : blockTriangularSubalgebra R R (id : Fin m → Fin m)} :
    A ∈ upperTriangularFilter R m t ↔
      ∀ i j : Fin m, (j : ℕ) ≤ (i : ℕ) + t → (A : Matrix (Fin m) (Fin m) R) i j = 0 := by
  rw [← SetLike.mem_coe, upperTriangularFilter_def]; rfl

variable (R) in
/-- The filtration `Matrix.upperTriangularFilter R m` is antitone in `t`. -/
theorem upperTriangularFilter_antitone (m : ℕ) : Antitone (upperTriangularFilter R m) :=
  fun _ _ ht _ hA ↦ mem_upperTriangularFilter_iff.mpr fun i j hij ↦
    (mem_upperTriangularFilter_iff.mp hA) i j (hij.trans (Nat.add_le_add_left ht _))

/-- Products of elements in filtration levels `t₁` and `t₂` lie in level `t₁ + t₂ + 1`. -/
theorem mul_mem_upperTriangularFilter {m t₁ t₂ : ℕ}
    {A B : blockTriangularSubalgebra R R (id : Fin m → Fin m)}
    (hA : A ∈ upperTriangularFilter R m t₁) (hB : B ∈ upperTriangularFilter R m t₂) :
    A * B ∈ upperTriangularFilter R m (t₁ + t₂ + 1) := by
  rw [mem_upperTriangularFilter_iff] at hA hB ⊢
  intro i j hij
  rw [Subalgebra.coe_mul, Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rcases le_or_gt (k : ℕ) ((i : ℕ) + t₁) with hki | hik
  · rw [hA i k hki, zero_mul]
  · rw [hB k j (by omega), mul_zero]

/-- Every additive commutator `[A, B] = A * B - B * A` in `T_m(R)` lies in
`Matrix.upperTriangularFilter R m 0`. -/
theorem sub_mul_mem_upperTriangularFilter_zero {m : ℕ}
    (A B : blockTriangularSubalgebra R R (id : Fin m → Fin m)) :
    A * B - B * A ∈ upperTriangularFilter R m 0 := by
  rw [mem_upperTriangularFilter_iff]
  intro i j hij
  rw [add_zero] at hij
  rw [Subalgebra.coe_sub, Subalgebra.coe_mul, Subalgebra.coe_mul, Matrix.sub_apply]
  rcases hij.lt_or_eq with hlt | heq
  · have hAB : ((A * B : blockTriangularSubalgebra R R (id : Fin m → Fin m)) :
        Matrix (Fin m) (Fin m) R) i j = 0 := (mem_blockTriangularSubalgebra.mp (A * B).property) hlt
    have hBA : ((B * A : blockTriangularSubalgebra R R (id : Fin m → Fin m)) :
        Matrix (Fin m) (Fin m) R) i j = 0 := (mem_blockTriangularSubalgebra.mp (B * A).property) hlt
    simp only [Subalgebra.coe_mul] at hAB hBA
    rw [hAB, hBA, sub_zero]
  · have hij_eq : i = j := Fin.ext heq.symm
    subst hij_eq
    have hdiag : ∀ (X Y : blockTriangularSubalgebra R R (id : Fin m → Fin m)),
        ((X : Matrix (Fin m) (Fin m) R) * (Y : Matrix (Fin m) (Fin m) R)) i i =
          (X : Matrix (Fin m) (Fin m) R) i i * (Y : Matrix (Fin m) (Fin m) R) i i := by
      intro X Y
      rw [Matrix.mul_apply, Finset.sum_eq_single i]
      · intro k _ hki
        rcases lt_or_gt_of_ne hki with hlt | hgt
        · rw [(mem_blockTriangularSubalgebra.mp X.property) hlt, zero_mul]
        · rw [(mem_blockTriangularSubalgebra.mp Y.property) hgt, mul_zero]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [hdiag A B, hdiag B A, mul_comm, sub_self]

variable (R) in
/-- The two-sided commutator ideal of `T_m(R)` is contained in `upperTriangularFilter R m 0`. -/
theorem commutator_le_upperTriangularFilter_zero (m : ℕ) :
    TwoSidedIdeal.commutator (blockTriangularSubalgebra R R (id : Fin m → Fin m)) ≤
      upperTriangularFilter R m 0 :=
  TwoSidedIdeal.commutator_le_iff.mpr sub_mul_mem_upperTriangularFilter_zero

/-- Vanishing threshold: `Matrix.upperTriangularFilter R m t = ⊥` whenever `m ≤ t + 1`. -/
theorem upperTriangularFilter_eq_bot {m t : ℕ} (hm : m ≤ t + 1) :
    upperTriangularFilter R m t = ⊥ := by
  rw [eq_bot_iff]
  intro A hA
  rw [mem_upperTriangularFilter_iff] at hA
  rw [TwoSidedIdeal.mem_bot]
  exact Subtype.ext (Matrix.ext fun i j ↦ hA i j (by have hj := j.isLt; omega))

variable (R) in
/-- At filtration level `m - 1`, `Matrix.upperTriangularFilter R m (m - 1)` is `⊥`. -/
theorem upperTriangularFilter_sub_one_eq_bot (m : ℕ) :
    upperTriangularFilter R m (m - 1) = ⊥ :=
  upperTriangularFilter_eq_bot (by omega)

end UpperTriangularFilter

/-! ### 2. Matrix-Unit Basis and Rank of `T_m` -/

section UpperTriangularBasis

variable (R : Type*) [CommSemiring R]

/-- Explicit `R`-basis of the upper triangular matrix algebra `T_m(R)` indexed by
`{ p : Fin m × Fin m // p.1 ≤ p.2 }`, given by the upper triangular matrix units `E_{i, j}`. -/
noncomputable def upperTriangularBasis (m : ℕ) :
    Module.Basis { p : Fin m × Fin m // p.1 ≤ p.2 } R
      (blockTriangularSubalgebra R R (id : Fin m → Fin m)) :=
  Module.Basis.ofEquivFun
    { toFun := fun A p ↦ (A : Matrix (Fin m) (Fin m) R) p.val.1 p.val.2
      invFun := fun f ↦
        ⟨Matrix.of fun i j ↦ if h : i ≤ j then f ⟨(i, j), h⟩ else 0, by
          intro i j hij
          have hnot : ¬ i ≤ j := not_le.mpr hij
          simp [hnot]⟩
      left_inv := fun A ↦ by
        apply Subtype.ext; ext i j
        by_cases h : i ≤ j
        · simp [h]
        · simp [h, (mem_blockTriangularSubalgebra.mp A.property) (lt_of_not_ge h)]
      right_inv := fun f ↦ by ext ⟨⟨i, j⟩, hij⟩; simp [hij]
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

/-- The `(i, j)`-th basis vector of `Matrix.upperTriangularBasis R m` is the matrix unit
`Matrix.single i j 1`. -/
@[simp, grind =]
theorem coe_upperTriangularBasis (m : ℕ) (p : { p : Fin m × Fin m // p.1 ≤ p.2 }) :
    (upperTriangularBasis R m p : Matrix (Fin m) (Fin m) R) =
      Matrix.single p.val.1 p.val.2 (1 : R) := by
  classical
  rw [upperTriangularBasis, Module.Basis.coe_ofEquivFun]
  ext i j
  change (if h : i ≤ j then
    (Pi.single (M := fun _ ↦ R) p (1 : R)) ⟨(i, j), h⟩ else 0) =
    Matrix.single p.val.1 p.val.2 (1 : R) i j
  rw [Matrix.single_apply]
  by_cases h : i ≤ j
  · simp only [h, ↓reduceDIte, Pi.single_apply]
    by_cases heq : (⟨(i, j), h⟩ : { q : Fin m × Fin m // q.1 ≤ q.2 }) = p
    · have hp : p.val.1 = i ∧ p.val.2 = j := by
        have := congrArg Subtype.val heq
        exact ⟨(congrArg Prod.fst this).symm, (congrArg Prod.snd this).symm⟩
      simp [heq, hp]
    · have hp : ¬ (p.val.1 = i ∧ p.val.2 = j) := by
        rintro ⟨h1, h2⟩; apply heq; ext <;> simp [h1, h2]
      simp [heq, hp]
  · simp only [h, ↓reduceDIte]
    have hp : ¬ (p.val.1 = i ∧ p.val.2 = j) := by
      rintro ⟨h1, h2⟩; exact h (h1 ▸ h2 ▸ p.property)
    simp [hp]

/-- Coordinates of an upper triangular matrix in `Matrix.upperTriangularBasis R m` are its
entries `(A : Matrix (Fin m) (Fin m) R) p.1.1 p.1.2`. -/
@[simp, grind =]
theorem upperTriangularBasis_repr_apply (m : ℕ)
    (A : blockTriangularSubalgebra R R (id : Fin m → Fin m))
    (p : { p : Fin m × Fin m // p.1 ≤ p.2 }) :
    (upperTriangularBasis R m).repr A p = (A : Matrix (Fin m) (Fin m) R) p.val.1 p.val.2 := by
  rw [upperTriangularBasis, Module.Basis.ofEquivFun_repr_apply]; rfl

/-- The `R`-dimension of `T_m(R)` equals `Fintype.card { p : Fin m × Fin m // p.1 ≤ p.2 }`
for any commutative semiring `R` satisfying `StrongRankCondition` (in particular, any field). -/
theorem finrank_blockTriangularSubalgebra_id [StrongRankCondition R] (m : ℕ) :
    Module.finrank R (blockTriangularSubalgebra R R (id : Fin m → Fin m)) =
      Fintype.card { p : Fin m × Fin m // p.1 ≤ p.2 } :=
  Module.finrank_eq_card_basis (upperTriangularBasis R m)

end UpperTriangularBasis

/-! ### 3. Chain Embeddings Between Upper Triangular Matrix Algebras -/

section ChainEmbeddings

variable (R : Type*) [CommRing R]

/-- The injective non-unital `R`-algebra embedding `T_k(R) →ₙₐ[R] T_m(R)` (`k ≤ m`) padding the
remaining rows and columns with zeros. -/
def upperTriangularCastLENonUnital {k m : ℕ} (hkm : k ≤ m) :
    blockTriangularSubalgebra R R (id : Fin k → Fin k) →ₙₐ[R]
      blockTriangularSubalgebra R R (id : Fin m → Fin m) where
  toFun A :=
    ⟨Matrix.of fun i j ↦
        if hi : (i : ℕ) < k then
          if hj : (j : ℕ) < k then (A : Matrix (Fin k) (Fin k) R) ⟨i, hi⟩ ⟨j, hj⟩ else 0
        else 0,
      by
        intro i j hij
        simp only [Matrix.of_apply]
        split_ifs with hi hj
        · exact (mem_blockTriangularSubalgebra.mp A.property) (Fin.mk_lt_mk.mpr hij)
        · rfl
        · rfl⟩
  map_zero' := by apply Subtype.ext; ext i j; simp
  map_add' A B := by
    apply Subtype.ext; ext i j
    simp only [Subalgebra.coe_add, Matrix.add_apply, Matrix.of_apply]
    split_ifs <;> simp
  map_smul' r A := by
    apply Subtype.ext; ext i j
    simp only [Subalgebra.coe_smul, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    split_ifs <;> simp
  map_mul' A B := by
    apply Subtype.ext; ext i j
    simp only [Subalgebra.coe_mul, Matrix.of_apply]
    split_ifs with hi hj
    · rw [Matrix.mul_apply, Matrix.mul_apply]
      simp only [Matrix.of_apply]
      have hsum : ∑ l : Fin m,
          (if hi' : (i : ℕ) < k then
              if hl : (l : ℕ) < k then (A : Matrix (Fin k) (Fin k) R) ⟨i, hi'⟩ ⟨l, hl⟩ else 0
            else 0) *
          (if hl : (l : ℕ) < k then
              if hj' : (j : ℕ) < k then (B : Matrix (Fin k) (Fin k) R) ⟨l, hl⟩ ⟨j, hj'⟩ else 0
            else 0) =
          ∑ l : Fin m, if hl : (l : ℕ) < k then
            (A : Matrix (Fin k) (Fin k) R) ⟨i, hi⟩ ⟨l, hl⟩ *
              (B : Matrix (Fin k) (Fin k) R) ⟨l, hl⟩ ⟨j, hj⟩ else 0 := by
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        by_cases hl : (l : ℕ) < k <;> simp [hi, hj, hl]
      rw [hsum, ← Finset.sum_subset
        (Finset.subset_univ (Finset.univ.filter fun l : Fin m ↦ (l : ℕ) < k))
        (fun l _ hl ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl; simp [hl])]
      refine Finset.sum_bij (fun l _ ↦ Fin.castLE hkm l)
        (fun l _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, l.isLt⟩)
        (fun _ _ _ _ h ↦ Fin.castLE_injective hkm h)
        (fun l hl ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
          exact ⟨⟨l, hl⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        (fun l _ ↦ by simp [l.isLt])
    · rw [Matrix.mul_apply]
      exact (Finset.sum_eq_zero fun l _ ↦ by simp [hj]).symm
    · rw [Matrix.mul_apply]
      exact (Finset.sum_eq_zero fun l _ ↦ by simp [hi]).symm

variable {R}

/-- Definitional entrywise expansion of `Matrix.upperTriangularCastLENonUnital`. -/
theorem upperTriangularCastLENonUnital_def {k m : ℕ} (hkm : k ≤ m)
    (A : blockTriangularSubalgebra R R (id : Fin k → Fin k)) (i j : Fin m) :
    (upperTriangularCastLENonUnital R hkm A : Matrix (Fin m) (Fin m) R) i j =
      if hi : (i : ℕ) < k then
        if hj : (j : ℕ) < k then (A : Matrix (Fin k) (Fin k) R) ⟨i, hi⟩ ⟨j, hj⟩ else 0
      else 0 := rfl

/-- Evaluating `Matrix.upperTriangularCastLENonUnital` on `Fin.castLE hkm` indices recovers the
original matrix entry. -/
@[simp, grind =]
theorem upperTriangularCastLENonUnital_castLE {k m : ℕ} (hkm : k ≤ m)
    (A : blockTriangularSubalgebra R R (id : Fin k → Fin k)) (i j : Fin k) :
    (upperTriangularCastLENonUnital R hkm A : Matrix (Fin m) (Fin m) R)
        (Fin.castLE hkm i) (Fin.castLE hkm j) =
      (A : Matrix (Fin k) (Fin k) R) i j := by
  simp [upperTriangularCastLENonUnital_def, i.isLt, j.isLt]

variable (R) in
/-- `Matrix.upperTriangularCastLENonUnital` is injective. -/
theorem upperTriangularCastLENonUnital_injective {k m : ℕ} (hkm : k ≤ m) :
    Function.Injective (upperTriangularCastLENonUnital R hkm) := by
  intro A B hAB
  apply Subtype.ext; ext i j
  simpa using congrArg (fun M : blockTriangularSubalgebra R R (id : Fin m → Fin m) ↦
    (M : Matrix (Fin m) (Fin m) R) (Fin.castLE hkm i) (Fin.castLE hkm j)) hAB

variable (R) in
/-- The injective non-unital zero-padded embedding `T_m(R) →ₙₐ[R] T_{m+1}(R)`. -/
def upperTriangularCastSuccNonUnital (m : ℕ) :
    blockTriangularSubalgebra R R (id : Fin m → Fin m) →ₙₐ[R]
      blockTriangularSubalgebra R R (id : Fin (m + 1) → Fin (m + 1)) :=
  upperTriangularCastLENonUnital R (Nat.le_succ m)

/-- Definitional formula for `Matrix.upperTriangularCastSuccNonUnital`. -/
theorem upperTriangularCastSuccNonUnital_def (m : ℕ) :
    upperTriangularCastSuccNonUnital R m = upperTriangularCastLENonUnital R (Nat.le_succ m) := rfl

/-- Evaluating `Matrix.upperTriangularCastSuccNonUnital` on `Fin.castSucc` indices recovers the
original matrix entry. -/
@[simp, grind =]
theorem coe_upperTriangularCastSuccNonUnital_castSucc (m : ℕ)
    (A : blockTriangularSubalgebra R R (id : Fin m → Fin m)) (i j : Fin m) :
    (upperTriangularCastSuccNonUnital R m A : Matrix (Fin (m + 1)) (Fin (m + 1)) R)
        i.castSucc j.castSucc =
      (A : Matrix (Fin m) (Fin m) R) i j :=
  upperTriangularCastLENonUnital_castLE (Nat.le_succ m) A i j

variable (R) in
/-- `Matrix.upperTriangularCastSuccNonUnital` is injective. -/
theorem upperTriangularCastSuccNonUnital_injective (m : ℕ) :
    Function.Injective (upperTriangularCastSuccNonUnital R m) :=
  upperTriangularCastLENonUnital_injective R (Nat.le_succ m)

end ChainEmbeddings

end Matrix

section NonUnitalFreeAlgebra

variable {R : Type*} [CommRing R]

private theorem nonUnitalAlgHom_map_list_prod_ne_nil {A B : Type*}
    [Ring A] [Algebra R A] [Ring B] [Algebra R B]
    (φ : A →ₙₐ[R] B) : ∀ {l : List A}, l ≠ [] → φ l.prod = (l.map φ).prod
  | [], h => absurd rfl h
  | [_], _ => by simp
  | x :: y :: ys, _ => by
    rw [List.prod_cons, map_mul, nonUnitalAlgHom_map_list_prod_ne_nil φ (List.cons_ne_nil y ys)]
    conv_rhs => rw [List.map_cons, List.prod_cons]

end NonUnitalFreeAlgebra

namespace FreeAlgebra

section NonUnitalLift

variable {R : Type*} [CommRing R]

/-- Non-unital `R`-algebra homomorphisms commute with `FreeAlgebra.lift R` on every polynomial
whose constant-term coefficient `FreeAlgebra.wordCoeff p 1` vanishes. -/
theorem map_lift_of_wordCoeff_one_eq_zero {X A B : Type*}
    [Ring A] [Algebra R A] [Ring B] [Algebra R B]
    (φ : A →ₙₐ[R] B) {p : FreeAlgebra R X} (hp : FreeAlgebra.wordCoeff p 1 = 0) (v : X → A) :
    φ (FreeAlgebra.lift R v p) = FreeAlgebra.lift R (φ ∘ v) p := by
  classical
  conv_lhs => rw [FreeAlgebra.eq_sum_wordCoeff_list_prod_map_ι p]
  conv_rhs => rw [FreeAlgebra.eq_sum_wordCoeff_list_prod_map_ι p]
  rw [map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun w hw ↦ ?_
  have hw_ne : w ≠ 1 := by rintro rfl; exact Finsupp.mem_support_iff.mp hw hp
  have hlist_ne : w.toList ≠ [] := fun hnil ↦ hw_ne (FreeMonoid.ext (by simpa using hnil))
  rw [map_smul, map_smul, map_smul]
  congr 1
  conv_lhs =>
    rw [map_list_prod]
    rw [nonUnitalAlgHom_map_list_prod_ne_nil φ (by simp [hlist_ne])]
  rw [map_list_prod, List.map_map, List.map_map]
  congr 1; ext x; simp

end NonUnitalLift

end FreeAlgebra

namespace Algebra

section NonUnitalSatisfiesPoly

variable {R : Type*} [CommRing R]

/-- Reflection of polynomial satisfaction along an injective non-unital `R`-algebra homomorphism
for polynomials with vanishing constant term (`FreeAlgebra.wordCoeff p 1 = 0`). -/
theorem SatisfiesPoly.of_nonUnital_injective_of_wordCoeff_one_eq_zero
    {X A B : Type*} [Ring A] [Algebra R A] [Ring B] [Algebra R B]
    (φ : A →ₙₐ[R] B) (hφ : Function.Injective φ) {p : FreeAlgebra R X}
    (hp : FreeAlgebra.wordCoeff p 1 = 0) (hsat : Algebra.SatisfiesPoly R B p) :
    Algebra.SatisfiesPoly R A p := fun v ↦ hφ <| by
  rw [map_zero, FreeAlgebra.map_lift_of_wordCoeff_one_eq_zero φ hp v]
  exact hsat (φ ∘ v)

end NonUnitalSatisfiesPoly

end Algebra

namespace Matrix

section ChainEmbeddings

variable {R : Type*} [CommRing R]

/-- Polynomial identities with zero constant term are antitone in the matrix size `m` along the
chain `T_m(R)`. -/
theorem satisfiesPoly_upperTriangular_of_le {X : Type*} {k m : ℕ} (hkm : k ≤ m)
    {p : FreeAlgebra R X} (hp : FreeAlgebra.wordCoeff p 1 = 0)
    (hsat : Algebra.SatisfiesPoly R (blockTriangularSubalgebra R R (id : Fin m → Fin m)) p) :
    Algebra.SatisfiesPoly R (blockTriangularSubalgebra R R (id : Fin k → Fin k)) p :=
  hsat.of_nonUnital_injective_of_wordCoeff_one_eq_zero
    (upperTriangularCastLENonUnital R hkm) (upperTriangularCastLENonUnital_injective R hkm) hp

variable (R) in
/-- The injective unital `R`-algebra embedding `T_{m+1}(R) →ₐ[R] T_{m+2}(R)` repeating the
bottom-right diagonal entry `A (Fin.last m) (Fin.last m)` at `(m + 1, m + 1)`. -/
def upperTriangularSuccHom (m : ℕ) :
    blockTriangularSubalgebra R R (id : Fin (m + 1) → Fin (m + 1)) →ₐ[R]
      blockTriangularSubalgebra R R (id : Fin (m + 2) → Fin (m + 2)) where
  toFun A :=
    ⟨Matrix.of (Fin.lastCases
        (Fin.lastCases ((A : Matrix (Fin (m + 1)) (Fin (m + 1)) R) (Fin.last m) (Fin.last m))
          (fun _ ↦ 0))
        (fun i ↦ Fin.lastCases 0
          (fun j ↦ (A : Matrix (Fin (m + 1)) (Fin (m + 1)) R) i j))),
      by
        intro i j hij
        induction i using Fin.lastCases <;> induction j using Fin.lastCases
        · exact False.elim (lt_irrefl _ hij)
        · simp
        · simp
        · simp only [Matrix.of_apply, Fin.lastCases_castSucc]
          exact (mem_blockTriangularSubalgebra.mp A.property) (Fin.castSucc_lt_castSucc_iff.mp hij)⟩
  map_one' := by
    apply Subtype.ext; ext i j
    induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
      simp [Matrix.one_apply, Fin.ext_iff] <;> omega
  map_mul' A B := by
    apply Subtype.ext; ext i j
    induction i using Fin.lastCases <;> induction j using Fin.lastCases
    · simp only [Subalgebra.coe_mul, Matrix.mul_apply, Matrix.of_apply, Fin.lastCases_last]
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
      have hA : ∀ k : Fin m, (A : Matrix (Fin (m + 1)) (Fin (m + 1)) R) (Fin.last m) k.castSucc =
          0 := fun k ↦ (mem_blockTriangularSubalgebra.mp A.property) (Fin.castSucc_lt_last k)
      simp [hA]
    · simp [Matrix.mul_apply, Fin.sum_univ_castSucc]
    · simp [Matrix.mul_apply, Fin.sum_univ_castSucc]
    · simp [Matrix.mul_apply, Fin.sum_univ_castSucc]
  map_zero' := by
    apply Subtype.ext; ext i j
    induction i using Fin.lastCases <;> induction j using Fin.lastCases <;> simp
  map_add' A B := by
    apply Subtype.ext; ext i j
    induction i using Fin.lastCases <;> induction j using Fin.lastCases <;> simp
  commutes' r := by
    apply Subtype.ext; ext i j
    induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
      simp [Algebra.algebraMap_eq_smul_one, Matrix.one_apply, Fin.ext_iff] <;> omega

/-- Definitional entrywise expansion of `Matrix.upperTriangularSuccHom`. -/
theorem upperTriangularSuccHom_def (m : ℕ)
    (A : blockTriangularSubalgebra R R (id : Fin (m + 1) → Fin (m + 1))) :
    (upperTriangularSuccHom R m A : Matrix (Fin (m + 2)) (Fin (m + 2)) R) =
      Matrix.of (Fin.lastCases
        (Fin.lastCases ((A : Matrix (Fin (m + 1)) (Fin (m + 1)) R) (Fin.last m) (Fin.last m))
          (fun _ ↦ 0))
        (fun i ↦ Fin.lastCases 0
          (fun j ↦ (A : Matrix (Fin (m + 1)) (Fin (m + 1)) R) i j))) := rfl

/-- On `Fin.castSucc` indices, `Matrix.upperTriangularSuccHom` agrees with `A`. -/
@[simp, grind =]
theorem coe_upperTriangularSuccHom_castSucc (m : ℕ)
    (A : blockTriangularSubalgebra R R (id : Fin (m + 1) → Fin (m + 1))) (i j : Fin (m + 1)) :
    (upperTriangularSuccHom R m A : Matrix (Fin (m + 2)) (Fin (m + 2)) R)
        i.castSucc j.castSucc =
      (A : Matrix (Fin (m + 1)) (Fin (m + 1)) R) i j := by
  simp [upperTriangularSuccHom_def]

/-- At `(m + 1, m + 1)`, `Matrix.upperTriangularSuccHom` repeats `A (Fin.last m) (Fin.last m)`. -/
@[simp, grind =]
theorem coe_upperTriangularSuccHom_last_last (m : ℕ)
    (A : blockTriangularSubalgebra R R (id : Fin (m + 1) → Fin (m + 1))) :
    (upperTriangularSuccHom R m A : Matrix (Fin (m + 2)) (Fin (m + 2)) R)
        (Fin.last (m + 1)) (Fin.last (m + 1)) =
      (A : Matrix (Fin (m + 1)) (Fin (m + 1)) R) (Fin.last m) (Fin.last m) := by
  simp [upperTriangularSuccHom_def]

variable (R) in
/-- `Matrix.upperTriangularSuccHom` is injective. -/
theorem upperTriangularSuccHom_injective (m : ℕ) :
    Function.Injective (upperTriangularSuccHom R m) := by
  intro A B hAB
  apply Subtype.ext; ext i j
  simpa using congrArg (fun M : blockTriangularSubalgebra R R (id : Fin (m + 2) → Fin (m + 2)) ↦
    (M : Matrix (Fin (m + 2)) (Fin (m + 2)) R) i.castSucc j.castSucc) hAB

end ChainEmbeddings

end Matrix

namespace Algebra

/-- Unital embedding monotonicity of verbal $T$-ideals: `Id_R(T_{m+2}(R)) ≤ Id_R(T_{m+1}(R))`. -/
theorem tIdeal_upperTriangular_succ_succ_le (R X : Type*) [CommRing R] (m : ℕ) :
    tIdeal R X (Matrix.blockTriangularSubalgebra R R (_root_.id : Fin (m + 2) → Fin (m + 2))) ≤
      tIdeal R X
        (Matrix.blockTriangularSubalgebra R R (_root_.id : Fin (m + 1) → Fin (m + 1))) := by
  intro f hf
  rw [mem_tIdeal_iff] at hf ⊢
  exact hf.of_injective (Matrix.upperTriangularSuccHom R m)
    (Matrix.upperTriangularSuccHom_injective R m)

end Algebra

/-! ### 4. Commutator Ideal Powers and Single-Generator Presentation -/

namespace FreeAlgebra

section CommutatorPowers

variable (R X : Type*) [CommRing R]

/-- The commutator two-sided ideal `C = ([F, F])` of `FreeAlgebra R X`, spanned by all
additive commutators `a * b - b * a`. -/
def commutatorTwoSidedIdeal : TwoSidedIdeal (FreeAlgebra R X) :=
  TwoSidedIdeal.span {g : FreeAlgebra R X | ∃ a b : FreeAlgebra R X, a * b - b * a = g}

/-- The `m`-th power `C^m` of the commutator two-sided ideal of `FreeAlgebra R X` (`C^0 = ⊤`,
`C^{k+1} = TwoSidedIdeal.span {a * b | a ∈ C^k, b ∈ C}`). -/
def commutatorTwoSidedIdealPow : ℕ → TwoSidedIdeal (FreeAlgebra R X)
  | 0 => ⊤
  | k + 1 =>
    TwoSidedIdeal.span
      {g : FreeAlgebra R X | ∃ a ∈ commutatorTwoSidedIdealPow k,
        ∃ b ∈ commutatorTwoSidedIdeal R X, a * b = g}

variable {R X}

/-- Explicit span formula for `FreeAlgebra.commutatorTwoSidedIdeal`. -/
theorem commutatorTwoSidedIdeal_def :
    commutatorTwoSidedIdeal R X =
      TwoSidedIdeal.span {g : FreeAlgebra R X | ∃ a b : FreeAlgebra R X, a * b - b * a = g} := rfl

/-- `FreeAlgebra.commutatorTwoSidedIdeal R X` coincides with `TwoSidedIdeal.commutator`. -/
theorem commutatorTwoSidedIdeal_eq_commutator :
    commutatorTwoSidedIdeal R X = TwoSidedIdeal.commutator (FreeAlgebra R X) := by
  rw [commutatorTwoSidedIdeal_def, TwoSidedIdeal.commutator_def]
  congr 1; ext g; simp

/-- Every commutator `a * b - b * a` lies in `FreeAlgebra.commutatorTwoSidedIdeal R X`. -/
theorem sub_mul_mem_commutatorTwoSidedIdeal (a b : FreeAlgebra R X) :
    a * b - b * a ∈ commutatorTwoSidedIdeal R X :=
  TwoSidedIdeal.subset_span ⟨a, b, rfl⟩

/-- Zeroth power of the commutator ideal is `⊤`. -/
@[simp] theorem commutatorTwoSidedIdealPow_zero : commutatorTwoSidedIdealPow R X 0 = ⊤ := rfl

/-- Inductive step of `FreeAlgebra.commutatorTwoSidedIdealPow`. -/
theorem commutatorTwoSidedIdealPow_succ (k : ℕ) :
    commutatorTwoSidedIdealPow R X (k + 1) =
      TwoSidedIdeal.span
        {g : FreeAlgebra R X | ∃ a ∈ commutatorTwoSidedIdealPow R X k,
          ∃ b ∈ commutatorTwoSidedIdeal R X, a * b = g} := rfl

/-- First power of the commutator ideal equals `FreeAlgebra.commutatorTwoSidedIdeal R X`. -/
@[simp]
theorem commutatorTwoSidedIdealPow_one :
    commutatorTwoSidedIdealPow R X 1 = commutatorTwoSidedIdeal R X := by
  rw [commutatorTwoSidedIdealPow_succ, commutatorTwoSidedIdealPow_zero]
  refine le_antisymm (TwoSidedIdeal.span_le.mpr ?_) (TwoSidedIdeal.span_le.mpr ?_)
  · rintro _ ⟨a, _, b, hb, rfl⟩; exact (commutatorTwoSidedIdeal R X).mul_mem_left a b hb
  · rintro _ ⟨a, b, rfl⟩
    exact TwoSidedIdeal.subset_span ⟨1, TwoSidedIdeal.mem_top _, a * b - b * a,
      sub_mul_mem_commutatorTwoSidedIdeal a b, one_mul _⟩

/-- `FreeAlgebra.commutatorTwoSidedIdealPow R X` is antitone in the exponent `m`. -/
theorem commutatorTwoSidedIdealPow_antitone : Antitone (commutatorTwoSidedIdealPow R X) := by
  intro m n hmn
  induction hmn with
  | refl => exact le_rfl
  | @step k _ ih =>
    refine le_trans ?_ ih
    rw [commutatorTwoSidedIdealPow_succ, TwoSidedIdeal.span_le]
    rintro _ ⟨a, ha, b, _, rfl⟩
    exact (commutatorTwoSidedIdealPow R X k).mul_mem_right a b ha

/-- Product membership `a ∈ C^{k₁} → b ∈ C^{k₂} → a * b ∈ C^{k₁ + k₂}`. -/
theorem mul_mem_commutatorTwoSidedIdealPow {k₁ k₂ : ℕ} {a b : FreeAlgebra R X}
    (ha : a ∈ commutatorTwoSidedIdealPow R X k₁) (hb : b ∈ commutatorTwoSidedIdealPow R X k₂) :
    a * b ∈ commutatorTwoSidedIdealPow R X (k₁ + k₂) := by
  induction k₂ generalizing a b with
  | zero => rw [Nat.add_zero]; exact (commutatorTwoSidedIdealPow R X k₁).mul_mem_right a b ha
  | succ k ih =>
    rw [← Nat.add_assoc]
    change b ∈ commutatorTwoSidedIdealPow R X (k + 1) at hb
    rw [commutatorTwoSidedIdealPow_succ] at hb
    induction hb using TwoSidedIdeal.span_induction generalizing a with
    | mem _ hz =>
      rcases hz with ⟨u, hu, v, hv, rfl⟩
      rw [← mul_assoc]
      exact TwoSidedIdeal.subset_span ⟨a * u, ih ha hu, v, hv, rfl⟩
    | zero => rw [mul_zero]; exact zero_mem _
    | add x y _ _ hx hy => rw [mul_add]; exact add_mem (hx ha) (hy ha)
    | neg x _ hx => rw [mul_neg]; exact neg_mem (hx ha)
    | left_absorb r _ _ hx =>
      rw [← mul_assoc]; exact hx ((commutatorTwoSidedIdealPow R X k₁).mul_mem_right a r ha)
    | right_absorb r _ _ hx =>
      rw [← mul_assoc]
      exact (commutatorTwoSidedIdealPow R X (k₁ + k + 1)).mul_mem_right _ r (hx ha)

/-- Left-right symmetry of commutator ideal powers:
`C^{k+1} = TwoSidedIdeal.span {a * b | a ∈ C, b ∈ C^k}`. -/
theorem commutatorTwoSidedIdealPow_succ_eq_left_span (k : ℕ) :
    commutatorTwoSidedIdealPow R X (k + 1) =
      TwoSidedIdeal.span
        {g : FreeAlgebra R X | ∃ a ∈ commutatorTwoSidedIdeal R X,
          ∃ b ∈ commutatorTwoSidedIdealPow R X k, a * b = g} := by
  induction k with
  | zero =>
    rw [commutatorTwoSidedIdealPow_one, commutatorTwoSidedIdealPow_zero]
    refine le_antisymm ?_ (TwoSidedIdeal.span_le.mpr ?_)
    · intro x hx
      exact TwoSidedIdeal.subset_span ⟨x, hx, 1, TwoSidedIdeal.mem_top _, mul_one x⟩
    · rintro _ ⟨a, ha, b, _, rfl⟩; exact (commutatorTwoSidedIdeal R X).mul_mem_right a b ha
  | succ k ih =>
    refine le_antisymm ?_ ?_
    · rw [commutatorTwoSidedIdealPow_succ, TwoSidedIdeal.span_le]
      rintro _ ⟨u, hu, v, hv, rfl⟩
      rw [ih] at hu
      induction hu using TwoSidedIdeal.span_induction generalizing v with
      | mem _ hz =>
        rcases hz with ⟨a, ha, b, hb, rfl⟩
        rw [mul_assoc]
        exact TwoSidedIdeal.subset_span
          ⟨a, ha, b * v, TwoSidedIdeal.subset_span ⟨b, hb, v, hv, rfl⟩, rfl⟩
      | zero => rw [zero_mul]; exact zero_mem _
      | add x y _ _ hx hy => rw [add_mul]; exact add_mem (hx v hv) (hy v hv)
      | neg x _ hx => rw [neg_mul]; exact neg_mem (hx v hv)
      | left_absorb r _ _ hx => rw [mul_assoc]; exact TwoSidedIdeal.mul_mem_left _ r _ (hx v hv)
      | right_absorb r _ _ hx =>
        rw [mul_assoc]
        exact hx (r * v) ((commutatorTwoSidedIdeal R X).mul_mem_left r v hv)
    · rw [TwoSidedIdeal.span_le]
      rintro _ ⟨a, ha, b, hb, rfl⟩
      rw [← commutatorTwoSidedIdealPow_one (R := R) (X := X)] at ha
      simpa [Nat.add_comm] using mul_mem_commutatorTwoSidedIdealPow ha hb

/-- Every ring homomorphism out of `FreeAlgebra R X` sending commutators into a two-sided ideal
`I` maps `commutatorTwoSidedIdeal R X` into `I`. -/
theorem map_mem_of_commutator_mem {B : Type*} [Ring B] (φ : FreeAlgebra R X →+* B)
    (I : TwoSidedIdeal B) (hcomm : ∀ a b : FreeAlgebra R X, φ a * φ b - φ b * φ a ∈ I)
    {f : FreeAlgebra R X} (hf : f ∈ commutatorTwoSidedIdeal R X) : φ f ∈ I := by
  rw [commutatorTwoSidedIdeal_def] at hf
  induction hf using TwoSidedIdeal.span_induction with
  | mem _ hz => rcases hz with ⟨a, b, rfl⟩; rw [map_sub, map_mul, map_mul]; exact hcomm a b
  | zero => simp
  | add _ _ _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | neg _ _ hx => rw [map_neg]; exact neg_mem hx
  | left_absorb r _ _ hx => rw [map_mul]; exact I.mul_mem_left _ _ hx
  | right_absorb r _ _ hx => rw [map_mul]; exact I.mul_mem_right _ _ hx

/-- Every `R`-algebra homomorphism between free algebras maps `C^m` into `C^m`. -/
theorem map_mem_commutatorTwoSidedIdealPow {Y : Type*}
    (φ : FreeAlgebra R X →ₐ[R] FreeAlgebra R Y) {m : ℕ} {f : FreeAlgebra R X}
    (hf : f ∈ commutatorTwoSidedIdealPow R X m) :
    φ f ∈ commutatorTwoSidedIdealPow R Y m := by
  induction m generalizing f with
  | zero => simp
  | succ k ih =>
    rw [commutatorTwoSidedIdealPow_succ] at hf ⊢
    induction hf using TwoSidedIdeal.span_induction with
    | mem _ hz =>
      rcases hz with ⟨a, ha, b, hb, rfl⟩; rw [map_mul]
      exact TwoSidedIdeal.subset_span ⟨φ a, ih ha, φ b,
        map_mem_of_commutator_mem φ.toRingHom _
          (fun _ _ ↦ sub_mul_mem_commutatorTwoSidedIdeal _ _) hb, rfl⟩
    | zero => simp
    | add _ _ _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | neg _ _ hx => rw [map_neg]; exact neg_mem hx
    | left_absorb _ _ _ hx => rw [map_mul]; exact TwoSidedIdeal.mul_mem_left _ _ _ hx
    | right_absorb _ _ _ hx => rw [map_mul]; exact TwoSidedIdeal.mul_mem_right _ _ _ hx

variable (R X) in
/-- Every commutator ideal power `commutatorTwoSidedIdealPow R X m` is a $T$-ideal. -/
theorem isTIdeal_commutatorTwoSidedIdealPow (m : ℕ) :
    IsTIdeal (commutatorTwoSidedIdealPow R X m) :=
  fun φ _ hf ↦ map_mem_commutatorTwoSidedIdealPow φ hf

private theorem lift_commutatorPow_mem_upperTriangularFilter {m t : ℕ}
    (v : X → Matrix.blockTriangularSubalgebra R R (id : Fin m → Fin m))
    {f : FreeAlgebra R X} (hf : f ∈ commutatorTwoSidedIdealPow R X (t + 1)) :
    FreeAlgebra.lift R v f ∈ Matrix.upperTriangularFilter R m t := by
  induction t generalizing f with
  | zero =>
    rw [commutatorTwoSidedIdealPow_one] at hf
    exact map_mem_of_commutator_mem (FreeAlgebra.lift R v).toRingHom _
      (fun _ _ ↦ Matrix.sub_mul_mem_upperTriangularFilter_zero _ _) hf
  | succ k ih =>
    rw [commutatorTwoSidedIdealPow_succ] at hf
    induction hf using TwoSidedIdeal.span_induction with
    | mem _ hz =>
      rcases hz with ⟨a, ha, b, hb, rfl⟩; rw [map_mul]
      have hb' := map_mem_of_commutator_mem (FreeAlgebra.lift R v).toRingHom _
        (fun _ _ ↦ Matrix.sub_mul_mem_upperTriangularFilter_zero _ _) hb
      simpa [Nat.add_zero] using Matrix.mul_mem_upperTriangularFilter (ih ha) hb'
    | zero => simp
    | add _ _ _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | neg _ _ hx => rw [map_neg]; exact neg_mem hx
    | left_absorb _ _ _ hx => rw [map_mul]; exact TwoSidedIdeal.mul_mem_left _ _ _ hx
    | right_absorb _ _ _ hx => rw [map_mul]; exact TwoSidedIdeal.mul_mem_right _ _ _ hx

variable (R X) in
/-- Characteristic-free containment of `C^m` in the verbal $T$-ideal of `T_m(R)`. -/
theorem commutatorTwoSidedIdealPow_le_tIdeal (m : ℕ) :
    commutatorTwoSidedIdealPow R X m ≤
      Algebra.tIdeal R X (Matrix.blockTriangularSubalgebra R R (id : Fin m → Fin m)) := by
  intro f hf; rw [Algebra.mem_tIdeal_iff]; intro v
  rcases m with _ | k
  · exact Subsingleton.elim _ _
  · have hmem := lift_commutatorPow_mem_upperTriangularFilter v hf
    rw [Matrix.upperTriangularFilter_eq_bot (R := R) (m := k + 1) (t := k) le_rfl,
      TwoSidedIdeal.mem_bot] at hmem
    exact hmem

private def commutatorProdPoly (m : ℕ) : FreeAlgebra R ℕ :=
  ((List.range m).map fun k ↦
    FreeAlgebra.ι R (2 * k) * FreeAlgebra.ι R (2 * k + 1) -
      FreeAlgebra.ι R (2 * k + 1) * FreeAlgebra.ι R (2 * k)).prod

private theorem commutatorProdPoly_zero : commutatorProdPoly (R := R) 0 = 1 := by
  simp [commutatorProdPoly]

private theorem commutatorProdPoly_succ (m : ℕ) :
    commutatorProdPoly (R := R) (m + 1) =
      commutatorProdPoly (R := R) m *
        (FreeAlgebra.ι R (2 * m) * FreeAlgebra.ι R (2 * m + 1) -
          FreeAlgebra.ι R (2 * m + 1) * FreeAlgebra.ι R (2 * m)) := by
  simp [commutatorProdPoly, List.range_succ]

private theorem commutatorProdPoly_congr {m : ℕ}
    (θ₁ θ₂ : FreeAlgebra R ℕ →ₐ[R] FreeAlgebra R ℕ)
    (h : ∀ i < 2 * m, θ₁ (FreeAlgebra.ι R i) = θ₂ (FreeAlgebra.ι R i)) :
    θ₁ (commutatorProdPoly (R := R) m) = θ₂ (commutatorProdPoly (R := R) m) := by
  induction m with
  | zero => simp [commutatorProdPoly_zero]
  | succ k ih =>
    rw [commutatorProdPoly_succ, map_mul, map_mul, ih fun i hi ↦ h i (by omega)]
    congr 1; simp only [map_sub, map_mul, h (2 * k) (by omega), h (2 * k + 1) (by omega)]

private theorem commutatorProdPoly_mem_pow (m : ℕ) :
    commutatorProdPoly (R := R) m ∈ commutatorTwoSidedIdealPow R ℕ m := by
  induction m with
  | zero => simp [commutatorProdPoly_zero]
  | succ k ih =>
    rw [commutatorProdPoly_succ]
    exact TwoSidedIdeal.subset_span ⟨commutatorProdPoly (R := R) k, ih,
      FreeAlgebra.ι R (2 * k) * FreeAlgebra.ι R (2 * k + 1) -
        FreeAlgebra.ι R (2 * k + 1) * FreeAlgebra.ι R (2 * k),
      sub_mul_mem_commutatorTwoSidedIdeal _ _, rfl⟩

variable (R) in
/-- Single-generator $T$-ideal presentation of `commutatorTwoSidedIdealPow R ℕ m` via the
product of `m` disjoint two-variable commutators. -/
theorem commutatorTwoSidedIdealPow_nat_eq_tIdealSpan (m : ℕ) :
    commutatorTwoSidedIdealPow R ℕ m =
      tIdealSpan R {((List.range m).map fun k ↦
        FreeAlgebra.ι R (2 * k) * FreeAlgebra.ι R (2 * k + 1) -
          FreeAlgebra.ι R (2 * k + 1) * FreeAlgebra.ι R (2 * k)).prod} := by
  change commutatorTwoSidedIdealPow R ℕ m = tIdealSpan R {commutatorProdPoly (R := R) m}
  refine le_antisymm ?_
    ((tIdealSpan_le_iff (isTIdeal_commutatorTwoSidedIdealPow R ℕ m)).mpr
      (Set.singleton_subset_iff.mpr (commutatorProdPoly_mem_pow m)))
  induction m with
  | zero =>
    rw [commutatorTwoSidedIdealPow_zero, top_le_iff]
    exact top_unique fun f _ ↦ by
      simpa [commutatorProdPoly_zero] using
        (tIdealSpan R {commutatorProdPoly (R := R) 0}).mul_mem_left
          f 1 (subset_tIdealSpan (Set.mem_singleton _))
  | succ k ih =>
    rw [commutatorTwoSidedIdealPow_succ, TwoSidedIdeal.span_le]
    rintro _ ⟨a, ha, b, hb, rfl⟩
    have ha' : a ∈ tIdealSpan R {commutatorProdPoly (R := R) k} := ih ha
    have hmul_comm : ∀ p ∈ tIdealSpan R {commutatorProdPoly (R := R) k},
        ∀ c d : FreeAlgebra R ℕ,
          p * (c * d - d * c) ∈ tIdealSpan R {commutatorProdPoly (R := R) (k + 1)} := by
      intro p hp
      rw [tIdealSpan_def] at hp
      induction hp using TwoSidedIdeal.span_induction with
      | mem _ hz =>
        rcases hz with ⟨_, hf', θ, rfl⟩
        rw [Set.mem_singleton_iff] at hf'; subst hf'
        intro c d
        let θ' : FreeAlgebra R ℕ →ₐ[R] FreeAlgebra R ℕ := FreeAlgebra.lift R fun i ↦
          if i = 2 * k then c else if i = 2 * k + 1 then d else θ (FreeAlgebra.ι R i)
        have hcomp : θ' (commutatorProdPoly (R := R) (k + 1)) =
            θ (commutatorProdPoly (R := R) k) * (c * d - d * c) := by
          rw [commutatorProdPoly_succ, map_mul, commutatorProdPoly_congr θ' θ fun i hi ↦ by
            simp [θ', Nat.ne_of_lt hi, Nat.ne_of_lt (by omega : i < 2 * k + 1)]]
          simp [θ']
        exact hcomp ▸ apply_mem_tIdealSpan (Set.mem_singleton _) θ'
      | zero => intro _ _; simp
      | add _ _ _ _ hx hy => intro c d; rw [add_mul]; exact add_mem (hx c d) (hy c d)
      | neg _ _ hx => intro c d; rw [neg_mul]; exact neg_mem (hx c d)
      | left_absorb _ _ _ hx =>
        intro c d; rw [mul_assoc]; exact TwoSidedIdeal.mul_mem_left _ _ _ (hx c d)
      | right_absorb r _ _ hx =>
        intro c d
        have hid : r * (c * d - d * c) =
            ((r * c) * d - d * (r * c)) - (r * d - d * r) * c := by noncomm_ring
        rw [mul_assoc, hid, mul_sub]
        refine sub_mem (hx (r * c) d) ?_
        rw [← mul_assoc]; exact TwoSidedIdeal.mul_mem_right _ _ _ (hx r d)
    have hmul_b : ∀ {x : FreeAlgebra R ℕ}, x ∈ commutatorTwoSidedIdeal R ℕ →
        ∀ {p : FreeAlgebra R ℕ}, p ∈ tIdealSpan R {commutatorProdPoly (R := R) k} →
          p * x ∈ tIdealSpan R {commutatorProdPoly (R := R) (k + 1)} := by
      intro x hx
      rw [commutatorTwoSidedIdeal_def] at hx
      induction hx using TwoSidedIdeal.span_induction with
      | mem _ hz => rcases hz with ⟨c, d, rfl⟩; intro p hp; exact hmul_comm p hp c d
      | zero => intro _ _; simp
      | add _ _ _ _ hx hy => intro p hp; rw [mul_add]; exact add_mem (hx hp) (hy hp)
      | neg _ _ hx => intro p hp; rw [mul_neg]; exact neg_mem (hx hp)
      | left_absorb _ _ _ hx =>
        intro p hp; rw [← mul_assoc]; exact hx (TwoSidedIdeal.mul_mem_right _ _ _ hp)
      | right_absorb _ _ _ hx =>
        intro p hp; rw [← mul_assoc]; exact TwoSidedIdeal.mul_mem_right _ _ _ (hx hp)
    exact hmul_b hb ha'

end CommutatorPowers

end FreeAlgebra
