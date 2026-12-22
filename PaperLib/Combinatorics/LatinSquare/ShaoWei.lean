module

public import PaperLib.Combinatorics.LatinSquare.Basic
public import PaperLib.Dynamics.SymbolicDynamics.TopologicalMarkov
public import Mathlib.LinearAlgebra.Matrix.Permanent
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# The Shao–Wei Permanent Formula and Row-Set Enumeration of Latin Squares

This module formalizes the Shao–Wei permanent formula (Jia-yu Shao and Wan-di Wei, *A Formula for
the Number of Latin Squares*, Discrete Mathematics 110 (1992), pp. 293–296) for the number of
Latin squares of order `n`, together with the row-permutation-invariant (unordered-row) enumeration
`Nat.card {S : Finset (Equiv.Perm α) // IsLatinRowSet S} = Nat.card (LatinSquare α) / n!`, the
general reduction cardinality formula at any basepoint `e : α`, and exact small-order values for
`0 ≤ n ≤ 4`.

## Main declarations

- `Matrix.zeroOneMat`, `Matrix.zeroOneEquiv`, `Matrix.instDecidableIsZeroOne`,
  `Matrix.instFintypeIsZeroOne`, `Matrix.zeroCount`, `Matrix.permanent_zeroOneMat_eq_card`:
  zero-one `{0, 1}`-valued matrices over `ℕ` (using canonical `Matrix.IsZeroOne`), equivalence with
  `Bool`-valued matrices, zero-entry counts, and permanent evaluation as the number of all-one
  diagonals.
- `LatinSquare.instDecidableIsLatinSquare`, `LatinSquare.instDecidableEq`,
  `LatinSquare.instFintype`: decidable equality and finite enumeration instances on `LatinSquare α`.
- `LatinSquare.IsLatinRowSet`, `LatinSquare.isLatinRowSet_iff_exists_apply`,
  `LatinSquare.rowSet`, `LatinSquare.isLatinRowSet_rowSet`,
  `LatinSquare.factorial_mul_card_latinRowSet_eq_card_latinSquare`,
  `LatinSquare.factorial_dvd_card_latinSquare`,
  `LatinSquare.card_latinRowSet_eq_card_latinSquare_div_factorial`,
  `LatinSquare.reducedProdEquiv`,
  `LatinSquare.card_latinSquare_eq_factorial_mul_reduced`: unordered Latin row sets, fiber
  enumeration of `LatinSquare α` over `rowSet`, and isotopic reduction counting at a basepoint `e`.
- `LatinSquare.shaoWeiSum`, `LatinSquare.shaoWeiSum_eq_sum_isZeroOne`,
  `LatinSquare.card_latinRowSet_eq_shaoWeiSum`,
  `LatinSquare.card_latinSquare_eq_factorial_mul_shaoWeiSum`: the Shao–Wei alternating binomial
  permanent sum and its equality with unordered and ordered Latin-square counts for all `n : ℕ`.
- `LatinSquare.card_latinSquare_fin_zero`, `LatinSquare.card_isReducedAt_fin_one`,
  `LatinSquare.card_latinSquare_fin_one`, `LatinSquare.card_isReducedAt_fin_two`,
  `LatinSquare.card_latinSquare_fin_two`, `LatinSquare.card_isReducedAt_fin_three`,
  `LatinSquare.card_latinSquare_fin_three`, `LatinSquare.card_isReducedAt_fin_four`,
  `LatinSquare.card_latinSquare_fin_four`, `LatinSquare.shaoWeiSum_zero`,
  `LatinSquare.shaoWeiSum_one`, `LatinSquare.shaoWeiSum_two`, `LatinSquare.shaoWeiSum_three`,
  `LatinSquare.shaoWeiSum_four`: exact small-order counts for `0 ≤ n ≤ 4`.

## References

* Anant Asthana, Shreev Goyal, *Rainbow Stars and Rota's Basis Conjecture for Graphic Matroids*,
  arXiv:2310.19242 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Matrix

/-! ### Zero-one matrices, zero counts, and permanent evaluation -/

section ZeroOne

variable {α β : Type*}

/-- Embed a `Bool`-valued matrix `M : Matrix α β Bool` as a `{0, 1}`-valued matrix over `ℕ`. -/
def zeroOneMat (M : Matrix α β Bool) : Matrix α β ℕ :=
  Matrix.of fun i j ↦ if M i j then 1 else 0

/-- Definitional unfolding of `Matrix.zeroOneMat`. -/
lemma zeroOneMat_def (M : Matrix α β Bool) :
    zeroOneMat M = Matrix.of fun i j ↦ if M i j then 1 else 0 := rfl

@[simp, grind =]
lemma zeroOneMat_apply (M : Matrix α β Bool) (i : α) (j : β) :
    zeroOneMat M i j = if M i j then 1 else 0 := rfl

/-- Decidable predicate instance on `Matrix.IsZeroOne A` over finite index types. -/
instance instDecidableIsZeroOne [Fintype α] [Fintype β] (A : Matrix α β ℕ) :
    Decidable A.IsZeroOne :=
  decidable_of_iff (∀ p : α × β, A p.1 p.2 = 0 ∨ A p.1 p.2 = 1)
    ⟨fun h i j ↦ h (i, j), fun h ⟨i, j⟩ ↦ h i j⟩

/-- Every matrix `Matrix.zeroOneMat M` satisfies `Matrix.IsZeroOne`. -/
theorem isZeroOne_zeroOneMat (M : Matrix α β Bool) : (zeroOneMat M).IsZeroOne := fun i j ↦ by
  by_cases h : M i j <;> simp [h]

/-- Canonical equivalence between `Bool`-valued `α × β` matrices and `{0, 1}`-valued `ℕ`
matrices. -/
def zeroOneEquiv (α β : Type*) : Matrix α β Bool ≃ {A : Matrix α β ℕ // A.IsZeroOne} where
  toFun M := ⟨zeroOneMat M, isZeroOne_zeroOneMat M⟩
  invFun A := Matrix.of fun i j ↦ decide (A.val i j = 1)
  left_inv M := by
    ext i j
    cases h : M i j <;> simp [h]
  right_inv A := by
    ext i j
    rcases A.property i j with h | h <;> simp [h]

/-- Definitional unfolding of `Matrix.zeroOneEquiv`. -/
lemma zeroOneEquiv_def (α β : Type*) :
    zeroOneEquiv α β =
      ⟨fun M ↦ ⟨zeroOneMat M, isZeroOne_zeroOneMat M⟩,
        fun A ↦ Matrix.of fun i j ↦ decide (A.val i j = 1),
        (zeroOneEquiv α β).left_inv, (zeroOneEquiv α β).right_inv⟩ := rfl

@[simp, grind =]
lemma zeroOneEquiv_apply_coe (M : Matrix α β Bool) :
    ((zeroOneEquiv α β M : {A : Matrix α β ℕ // A.IsZeroOne}) : Matrix α β ℕ) = zeroOneMat M := rfl

@[simp, grind =]
lemma zeroOneEquiv_symm_apply (A : {A : Matrix α β ℕ // A.IsZeroOne}) (i : α) (j : β) :
    (zeroOneEquiv α β).symm A i j = decide (A.val i j = 1) := rfl

/-- Finite enumeration of `{A : Matrix α β ℕ // A.IsZeroOne}` over finite index types with
decidable equality. -/
instance instFintypeIsZeroOne [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] :
    Fintype {A : Matrix α β ℕ // A.IsZeroOne} :=
  Fintype.ofEquiv (Matrix α β Bool) (zeroOneEquiv α β)

/-- Number of zero entries `σ(A) = |{(i, j) ∈ α × β | A i j = 0}|` of a finite matrix
`A : Matrix α β ℕ`. -/
def zeroCount [Fintype α] [Fintype β] (A : Matrix α β ℕ) : ℕ :=
  (Finset.univ.filter fun p : α × β ↦ A p.1 p.2 = 0).card

/-- Definitional unfolding of `Matrix.zeroCount`. -/
lemma zeroCount_def [Fintype α] [Fintype β] (A : Matrix α β ℕ) :
    A.zeroCount = (Finset.univ.filter fun p : α × β ↦ A p.1 p.2 = 0).card := rfl

@[simp]
lemma zeroCount_zeroOneMat [Fintype α] [Fintype β] (M : Matrix α β Bool) :
    (zeroOneMat M).zeroCount =
      (Finset.univ.filter fun p : α × β ↦ M p.1 p.2 = false).card := by
  rw [zeroCount_def]
  congr 1
  ext ⟨i, j⟩
  cases M i j <;> simp

@[simp]
lemma zeroCount_zero [Fintype α] [Fintype β] :
    (0 : Matrix α β ℕ).zeroCount = Fintype.card α * Fintype.card β := by
  simp [zeroCount_def]

/-- The permanent of `Matrix.zeroOneMat M` equals the number of permutations `σ : Equiv.Perm α`
selecting a `true` entry in every column `i`. -/
theorem permanent_zeroOneMat_eq_card [Fintype α] [DecidableEq α] (M : Matrix α α Bool) :
    (zeroOneMat M).permanent =
      (Finset.univ.filter fun σ : Equiv.Perm α ↦ ∀ i, M (σ i) i = true).card := by
  rw [Matrix.permanent]
  have hterm : ∀ σ : Equiv.Perm α,
      (∏ i : α, zeroOneMat M (σ i) i) = if (∀ i, M (σ i) i = true) then 1 else 0 := by
    intro σ
    by_cases h : ∀ i, M (σ i) i = true
    · rw [ite_eq_left h]
      exact Finset.prod_eq_one fun i _ ↦ by simp [h i]
    · rw [ite_eq_right h]
      push Not at h
      obtain ⟨i, hi⟩ := h
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
  simp_rw [hterm]
  simp [Finset.sum_boole]

end ZeroOne

end Matrix

namespace LatinSquare

/-! ### Finite and decidable instances on `LatinSquare α` -/

section Fintype

variable {α : Type*}

/-- Decidable predicate instance on `IsLatinSquare f` over a finite carrier with decidable
equality. -/
instance instDecidableIsLatinSquare [Fintype α] [DecidableEq α] (f : α → α → α) :
    Decidable (IsLatinSquare f) :=
  decidable_of_iff
    ((∀ i a b, f i a = f i b → a = b) ∧ ∀ j a b, f a j = f b j → a = b)
    isLatinSquare_iff_isLatinRectangle.symm

/-- Decidable equality on `LatinSquare α` over a finite carrier with decidable equality. -/
instance instDecidableEq [Fintype α] [DecidableEq α] : DecidableEq (LatinSquare α) :=
  fun L₁ L₂ ↦ decidable_of_iff (L₁.toFun = L₂.toFun) ⟨fun h ↦ ext fun i j ↦ by rw [h],
    congrArg LatinSquare.toFun⟩

/-- Finite enumeration of `LatinSquare α` over a finite carrier with decidable equality. -/
instance instFintype [Fintype α] [DecidableEq α] : Fintype (LatinSquare α) :=
  Fintype.ofEquiv {f : α → α → α // IsLatinSquare f}
    { toFun := fun f ↦ ⟨f.val, f.property.1, f.property.2⟩
      invFun := fun L ↦ ⟨L.toFun, L.isLatinSquare⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- Decidable predicate instance on `L.IsReducedAt e` over a finite carrier with decidable
equality. -/
instance instDecidableIsReducedAt [Fintype α] [DecidableEq α] (L : LatinSquare α) (e : α) :
    Decidable (L.IsReducedAt e) :=
  decidable_of_iff ((∀ j, L e j = j) ∧ ∀ i, L i e = i) Iff.rfl

end Fintype

/-! ### Unordered Latin row sets and row-permutation fibers -/

section RowSet

/-- A finite set `S : Finset (Equiv.Perm α)` of permutations is a Latin row set on `α` when
`S.card = Fintype.card α` and distinct permutations in `S` disagree at every column `j : α`. -/
def IsLatinRowSet {α : Type*} [Fintype α] (S : Finset (Equiv.Perm α)) : Prop :=
  S.card = Fintype.card α ∧ (S : Set (Equiv.Perm α)).Pairwise (fun σ τ ↦ ∀ j, σ j ≠ τ j)

/-- Definitional unfolding of `LatinSquare.IsLatinRowSet`. -/
lemma isLatinRowSet_def {α : Type*} [Fintype α] (S : Finset (Equiv.Perm α)) :
    IsLatinRowSet S =
      (S.card = Fintype.card α ∧ (S : Set (Equiv.Perm α)).Pairwise (fun σ τ ↦ ∀ j, σ j ≠ τ j)) :=
  rfl

@[simp, grind =]
lemma isLatinRowSet_iff {α : Type*} [Fintype α] {S : Finset (Equiv.Perm α)} :
    IsLatinRowSet S ↔
      S.card = Fintype.card α ∧ (S : Set (Equiv.Perm α)).Pairwise (fun σ τ ↦ ∀ j, σ j ≠ τ j) :=
  Iff.rfl

/-- Decidable predicate instance on `IsLatinRowSet S` over a finite carrier with decidable
equality. -/
instance instDecidableIsLatinRowSet {α : Type*} [Fintype α] [DecidableEq α]
    (S : Finset (Equiv.Perm α)) : Decidable (IsLatinRowSet S) :=
  decidable_of_iff
    (S.card = Fintype.card α ∧ ∀ σ ∈ S, ∀ τ ∈ S, σ ≠ τ → ∀ j, σ j ≠ τ j)
    Iff.rfl

/-- Column-surjectivity characterization of `IsLatinRowSet`: a set `S` of `|α|` permutations of a
finite type `α` consists of pairwise point-disjoint permutations if and only if for every symbol
`i : α` and column `j : α` some permutation `σ ∈ S` satisfies `σ j = i`. -/
theorem isLatinRowSet_iff_exists_apply {α : Type*} [Fintype α] {S : Finset (Equiv.Perm α)} :
    IsLatinRowSet S ↔ S.card = Fintype.card α ∧ ∀ i j : α, ∃ σ ∈ S, σ j = i := by
  classical
  refine ⟨fun ⟨hcard, hpair⟩ ↦ ⟨hcard, fun i j ↦ ?_⟩, fun ⟨hcard, hsurj⟩ ↦ ⟨hcard, ?_⟩⟩
  · have hinj : Set.InjOn (fun σ : Equiv.Perm α ↦ σ j) S := fun σ hσ τ hτ hστ ↦
      by_contra fun hne ↦ hpair hσ hτ hne j hστ
    have himg : S.image (fun σ : Equiv.Perm α ↦ σ j) = Finset.univ :=
      Finset.eq_univ_of_card _ ((Finset.card_image_of_injOn hinj).trans hcard)
    have hi : i ∈ S.image (fun σ : Equiv.Perm α ↦ σ j) := himg ▸ Finset.mem_univ i
    exact Finset.mem_image.mp hi
  · intro σ hσ τ hτ hne j hστ
    have hsurj_j : (S.image fun π : Equiv.Perm α ↦ π j) = Finset.univ := by
      ext i
      simp only [Finset.mem_image, Finset.mem_univ, iff_true]
      exact hsurj i j
    have hcard_img : (S.image fun π : Equiv.Perm α ↦ π j).card = S.card := by
      rw [hsurj_j, Finset.card_univ, hcard]
    have hinj : Set.InjOn (fun π : Equiv.Perm α ↦ π j) S :=
      Finset.injOn_of_card_image_eq hcard_img
    exact hne (hinj hσ hτ hστ)

/-- The unordered set of row permutations `{L.rowEquiv i | i : α}` of a Latin square `L`. -/
noncomputable def rowSet {α : Type*} [Fintype α] [DecidableEq α] (L : LatinSquare α) :
    Finset (Equiv.Perm α) :=
  Finset.univ.image L.rowEquiv

/-- Definitional unfolding of `LatinSquare.rowSet`. -/
lemma rowSet_def {α : Type*} [Fintype α] [DecidableEq α] (L : LatinSquare α) :
    L.rowSet = Finset.univ.image L.rowEquiv := rfl

@[simp, grind =]
lemma mem_rowSet_iff {α : Type*} [Fintype α] [DecidableEq α] {L : LatinSquare α}
    {σ : Equiv.Perm α} : σ ∈ L.rowSet ↔ ∃ i : α, L.rowEquiv i = σ := by
  simp [rowSet_def]

private lemma rowEquiv_injective {α : Type*} (L : LatinSquare α) :
    Function.Injective L.rowEquiv := by
  by_cases hα : Nonempty α
  · obtain ⟨j₀⟩ := hα
    intro i₁ i₂ h
    exact L.col_injective j₀ (by simpa using Equiv.congr_fun h j₀)
  · rw [not_nonempty_iff] at hα
    exact fun i ↦ hα.elim i

/-- The unordered row set `L.rowSet` of any Latin square `L` satisfies `IsLatinRowSet`. -/
theorem isLatinRowSet_rowSet {α : Type*} [Fintype α] [DecidableEq α] (L : LatinSquare α) :
    IsLatinRowSet L.rowSet := by
  rw [isLatinRowSet_iff]
  refine ⟨?_, ?_⟩
  · rw [rowSet_def, Finset.card_image_of_injective _ (rowEquiv_injective L), Finset.card_univ]
  · intro σ hσ τ hτ hne j hστ
    rw [Finset.mem_coe, mem_rowSet_iff] at hσ hτ
    rcases hσ with ⟨i₁, rfl⟩
    rcases hτ with ⟨i₂, rfl⟩
    apply hne
    congr 1
    exact L.col_injective j hστ

private def latinSquareOfRowEquiv {α : Type*} [Fintype α]
    {S : Finset (Equiv.Perm α)} (hS : IsLatinRowSet S) (e : α ≃ S) : LatinSquare α :=
  ofIsLatinRectangle ⟨fun i _ _ h ↦ (e i).val.injective h, fun j i₁ i₂ h ↦ by
    by_contra hne
    exact hS.2 (e i₁).property (e i₂).property (Subtype.coe_ne_coe.mpr (e.injective.ne hne)) j h⟩

private lemma rowEquiv_mem_of_rowSet_eq {α : Type*} [Fintype α] [DecidableEq α]
    (L : LatinSquare α) {S : Finset (Equiv.Perm α)} (hL : L.rowSet = S) (i : α) :
    L.rowEquiv i ∈ S := by
  rw [← hL, mem_rowSet_iff]
  exact ⟨i, rfl⟩

private noncomputable def rowSetFiberEquiv {α : Type*} [Fintype α] [DecidableEq α]
    (S : {S : Finset (Equiv.Perm α) // IsLatinRowSet S}) :
    {L : LatinSquare α // L.rowSet = S.val} ≃ (α ≃ S.val) where
  toFun L := Equiv.ofBijective
    (fun i ↦ ⟨L.val.rowEquiv i, rowEquiv_mem_of_rowSet_eq L.val L.property i⟩)
    ⟨fun i₁ i₂ h ↦ rowEquiv_injective L.val (congrArg Subtype.val h), fun ⟨σ, hσ⟩ ↦ by
      have hmem : σ ∈ L.val.rowSet := L.property.symm ▸ hσ
      rw [mem_rowSet_iff] at hmem
      obtain ⟨i, rfl⟩ := hmem
      exact ⟨i, rfl⟩⟩
  invFun e := ⟨latinSquareOfRowEquiv S.property e, by
    ext σ
    rw [mem_rowSet_iff]
    refine ⟨fun ⟨i, hi⟩ ↦ ?_, fun hσ ↦ ⟨e.symm ⟨σ, hσ⟩, ?_⟩⟩
    · have heq : σ = (e i).val := by
        ext j
        exact (Equiv.congr_fun hi j).symm
      exact heq ▸ (e i).property
    · ext j
      change (e (e.symm ⟨σ, hσ⟩)).val j = σ j
      simp⟩
  left_inv L := by
    ext i j
    rfl
  right_inv e := by
    ext i j
    rfl

/-- Every Latin row set of size `n = |α|` underlies exactly `n!` Latin squares on `α`, so
`|α|! * |{S | IsLatinRowSet S}| = |LatinSquare α|`. -/
theorem factorial_mul_card_latinRowSet_eq_card_latinSquare (α : Type*) [Fintype α] :
    (Fintype.card α).factorial * Nat.card {S : Finset (Equiv.Perm α) // IsLatinRowSet S} =
      Nat.card (LatinSquare α) := by
  classical
  let rowSetSub := {S : Finset (Equiv.Perm α) // IsLatinRowSet S}
  have hsigma : LatinSquare α ≃ Σ S : rowSetSub, {L : LatinSquare α // L.rowSet = S.val} :=
    (Equiv.sigmaFiberEquiv (fun L : LatinSquare α ↦
      (⟨L.rowSet, L.isLatinRowSet_rowSet⟩ : rowSetSub))).symm.trans
      (Equiv.sigmaCongrRight fun _ ↦ Equiv.subtypeEquivRight fun _ ↦ Subtype.ext_iff)
  have hcard_fiber : ∀ S : {S : Finset (Equiv.Perm α) // IsLatinRowSet S},
      Fintype.card {L : LatinSquare α // L.rowSet = S.val} = (Fintype.card α).factorial := by
    intro S
    rw [Fintype.card_congr (rowSetFiberEquiv S)]
    have heq : Fintype.card α = Fintype.card S.val := by
      rw [Fintype.card_coe, S.property.1]
    have e₀ : α ≃ S.val := Fintype.equivOfCardEq heq
    rw [Fintype.card_congr (Equiv.equivCongr (Equiv.refl α) e₀.symm), Fintype.card_perm]
  simp only [Nat.card_eq_fintype_card]
  rw [Fintype.card_congr hsigma, Fintype.card_sigma]
  simp_rw [hcard_fiber]
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]

/-- The factorial `|α|!` divides the number of Latin squares on any finite carrier `α`. -/
theorem factorial_dvd_card_latinSquare (α : Type*) [Fintype α] :
    (Fintype.card α).factorial ∣ Nat.card (LatinSquare α) :=
  ⟨Nat.card {S : Finset (Equiv.Perm α) // IsLatinRowSet S},
    (factorial_mul_card_latinRowSet_eq_card_latinSquare α).symm⟩

/-- The number of unordered Latin row sets on `α` equals `|LatinSquare α| / |α|!`. -/
theorem card_latinRowSet_eq_card_latinSquare_div_factorial (α : Type*) [Fintype α] :
    Nat.card {S : Finset (Equiv.Perm α) // IsLatinRowSet S} =
      Nat.card (LatinSquare α) / (Fintype.card α).factorial := by
  rw [← factorial_mul_card_latinRowSet_eq_card_latinSquare α,
    Nat.mul_div_right _ (Nat.factorial_pos _)]

end RowSet

/-! ### General reduction cardinality at a basepoint -/

section ReductionCount

/-- Explicit bijection between `LatinSquare α` and triples `(L, σ, τ)` consisting of a Latin square
`L` reduced at `e : α`, an arbitrary symbol/first-row permutation `σ : Equiv.Perm α`, and a row
permutation `τ : Equiv.Perm α` fixing `e`, via `M i j = σ (L (τ i) j)`. -/
noncomputable def reducedProdEquiv (α : Type*) (e : α) :
    ({L : LatinSquare α // L.IsReducedAt e} × Equiv.Perm α × {τ : Equiv.Perm α // τ e = e}) ≃
      LatinSquare α where
  toFun p := p.1.val.isotopicMap p.2.2.val.symm (Equiv.refl α) p.2.1
  invFun M :=
    ⟨⟨M.reduceAt e, M.isReducedAt_reduceAt e⟩, M.rowEquiv e,
      ⟨(M.colEquiv e).trans (M.rowEquiv e).symm, by
        change (M.rowEquiv e).symm (M.colEquiv e e) = e
        rw [colEquiv_apply, ← rowEquiv_apply, Equiv.symm_apply_apply]⟩⟩
  left_inv := by
    rintro ⟨⟨L, hL⟩, σ, ⟨τ, hτ⟩⟩
    have hrow : (L.isotopicMap τ.symm (Equiv.refl α) σ).rowEquiv e = σ := by
      ext j
      simp [hτ, hL.1 j]
    have hcol : (L.isotopicMap τ.symm (Equiv.refl α) σ).colEquiv e = τ.trans σ := by
      ext i
      simp [hL.2 (τ i)]
    refine Prod.ext (Subtype.ext ?_) (Prod.ext hrow (Subtype.ext ?_))
    · ext i j
      change (L.isotopicMap τ.symm (Equiv.refl α) σ).reduceAt e i j = L i j
      rw [reduceAt_apply, ldiv_def, rdiv_def]
      simp [hrow, hcol, hτ, hL.1 i]
    · ext i
      change ((L.isotopicMap τ.symm (Equiv.refl α) σ).colEquiv e).trans
        ((L.isotopicMap τ.symm (Equiv.refl α) σ).rowEquiv e).symm i = τ i
      simp [hrow, hcol]
  right_inv M := by
    ext i j
    change (M.rowEquiv e)
      ((M.reduceAt e) (((M.colEquiv e).trans (M.rowEquiv e).symm) i) j) = M i j
    rw [reduceAt_apply, Equiv.trans_apply, ldiv_def, rdiv_def]
    have h1 : M e ((M.rowEquiv e).symm (M.colEquiv e i)) = M i e :=
      (M.rowEquiv e).apply_symm_apply (M i e)
    have h2 : (M.colEquiv e).symm (M i e) = i :=
      (M.colEquiv e).symm_apply_apply i
    rw [h1, h2]
    exact (M.rowEquiv e).apply_symm_apply (M i j)

/-- Definitional unfolding of `LatinSquare.reducedProdEquiv`. -/
lemma reducedProdEquiv_def (α : Type*) (e : α) :
    reducedProdEquiv α e =
      ⟨fun p ↦ p.1.val.isotopicMap p.2.2.val.symm (Equiv.refl α) p.2.1,
        (reducedProdEquiv α e).invFun,
        (reducedProdEquiv α e).left_inv,
        (reducedProdEquiv α e).right_inv⟩ := rfl

@[simp, grind =]
lemma reducedProdEquiv_apply {α : Type*} (e : α)
    (p : {L : LatinSquare α // L.IsReducedAt e} × Equiv.Perm α × {τ : Equiv.Perm α // τ e = e})
    (i j : α) :
    reducedProdEquiv α e p i j = p.2.1 (p.1.val (p.2.2.val i) j) := rfl

@[simp, grind =]
lemma reducedProdEquiv_symm_fst {α : Type*} (e : α) (M : LatinSquare α) :
    (((reducedProdEquiv α e).symm M).1 : LatinSquare α) = M.reduceAt e := rfl

private def permFixEquiv {α : Type*} [DecidableEq α] (e : α) :
    {τ : Equiv.Perm α // τ e = e} ≃ Equiv.Perm {x : α // x ≠ e} where
  toFun τ :=
    { toFun := fun x ↦ ⟨τ.val x.val, fun h ↦ x.property (τ.val.injective (h.trans τ.property.symm))⟩
      invFun := fun x ↦ ⟨τ.val.symm x.val, fun h ↦ x.property
          ((τ.val.symm_apply_eq.mp h).trans τ.property)⟩
      left_inv := fun x ↦ Subtype.ext (τ.val.symm_apply_apply x.val)
      right_inv := fun x ↦ Subtype.ext (τ.val.apply_symm_apply x.val) }
  invFun π :=
    ⟨{ toFun := fun x ↦ if hx : x = e then e else (π ⟨x, hx⟩).val
       invFun := fun x ↦ if hx : x = e then e else (π.symm ⟨x, hx⟩).val
       left_inv := fun x ↦ by
         by_cases hx : x = e
         · simp [hx]
         · have hne : (π ⟨x, hx⟩).val ≠ e := (π ⟨x, hx⟩).property
           simp [hx, hne]
       right_inv := fun x ↦ by
         by_cases hx : x = e
         · simp [hx]
         · have hne : (π.symm ⟨x, hx⟩).val ≠ e := (π.symm ⟨x, hx⟩).property
           simp [hx, hne] },
     by simp⟩
  left_inv τ := by
    ext x
    by_cases hx : x = e
    · subst hx
      simpa using τ.property.symm
    · simp [hx]
  right_inv π := by
    ext ⟨x, hx⟩
    simp [hx]

/-- For any finite carrier `α` and any basepoint `e : α`, the total number of Latin squares on `α`
equals `|α|! * (|α| - 1)! * |{L : LatinSquare α // L.IsReducedAt e}|`. -/
theorem card_latinSquare_eq_factorial_mul_reduced (α : Type*) [Fintype α] (e : α) :
    Nat.card (LatinSquare α) =
      (Fintype.card α).factorial * (Fintype.card α - 1).factorial *
        Nat.card {L : LatinSquare α // L.IsReducedAt e} := by
  classical
  simp only [Nat.card_eq_fintype_card]
  have hne : Fintype.card {x : α // x ≠ e} = Fintype.card α - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  rw [← Fintype.card_congr (reducedProdEquiv α e), Fintype.card_prod, Fintype.card_prod,
    Fintype.card_perm, Fintype.card_congr (permFixEquiv e), Fintype.card_perm, hne]
  ring

end ReductionCount

/-! ### The Shao–Wei permanent formula -/

section ShaoWei

/-- The Shao–Wei alternating binomial permanent sum for order `n`:
`∑_{A ∈ {0, 1}^{n × n}} (-1)^{σ(A)} C(per(A), n)`. -/
def shaoWeiSum (n : ℕ) : ℤ :=
  ∑ A : Matrix (Fin n) (Fin n) Bool,
    (-1 : ℤ) ^ (Matrix.zeroOneMat A).zeroCount * (((Matrix.zeroOneMat A).permanent).choose n : ℤ)

/-- Definitional unfolding of `LatinSquare.shaoWeiSum`. -/
lemma shaoWeiSum_def (n : ℕ) :
    shaoWeiSum n =
      ∑ A : Matrix (Fin n) (Fin n) Bool,
        (-1 : ℤ) ^ (Matrix.zeroOneMat A).zeroCount *
          (((Matrix.zeroOneMat A).permanent).choose n : ℤ) := rfl

/-- Reformulation of `LatinSquare.shaoWeiSum` directly as a sum over the subtype
`{A : Matrix (Fin n) (Fin n) ℕ // A.IsZeroOne}` of `{0, 1}`-valued natural-number matrices. -/
theorem shaoWeiSum_eq_sum_isZeroOne (n : ℕ) :
    shaoWeiSum n =
      ∑ A : {A : Matrix (Fin n) (Fin n) ℕ // A.IsZeroOne},
        (-1 : ℤ) ^ A.val.zeroCount * ((A.val.permanent).choose n : ℤ) := by
  rw [shaoWeiSum_def]
  exact Fintype.sum_equiv (Matrix.zeroOneEquiv (Fin n) (Fin n)) _ _ fun _ ↦ rfl

private def coveredCells {n : ℕ} (S : Finset (Equiv.Perm (Fin n))) : Finset (Fin n × Fin n) :=
  S.biUnion fun σ ↦ Finset.univ.image fun j : Fin n ↦ (σ j, j)

private lemma mem_coveredCells_iff {n : ℕ} {S : Finset (Equiv.Perm (Fin n))} {p : Fin n × Fin n} :
    p ∈ coveredCells S ↔ ∃ σ ∈ S, σ p.2 = p.1 := by
  simp only [coveredCells, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and]
  refine ⟨fun ⟨σ, hσ, j, hj⟩ ↦ ?_, fun ⟨σ, hσ, hp⟩ ↦ ⟨σ, hσ, p.2, Prod.ext hp rfl⟩⟩
  rw [← hj]
  exact ⟨σ, hσ, rfl⟩

private lemma forall_mem_true_iff_coveredCells_subset {n : ℕ} {S : Finset (Equiv.Perm (Fin n))}
    {A : Matrix (Fin n) (Fin n) Bool} :
    (∀ σ ∈ S, ∀ j : Fin n, A (σ j) j = true) ↔
      ∀ p ∈ coveredCells S, A p.1 p.2 = true := by
  refine ⟨fun h p hp ↦ ?_, fun h σ hσ j ↦ h (σ j, j) (mem_coveredCells_iff.mpr ⟨σ, hσ, rfl⟩)⟩
  obtain ⟨σ, hσ, hσp⟩ := mem_coveredCells_iff.mp hp
  rw [← hσp]
  exact h σ hσ p.2

private lemma coveredCells_eq_univ_iff_isLatinRowSet {n : ℕ} {S : Finset (Equiv.Perm (Fin n))}
    (hcard : S.card = n) :
    coveredCells S = Finset.univ ↔ IsLatinRowSet S := by
  rw [isLatinRowSet_iff_exists_apply]
  have hcard_fin : Fintype.card (Fin n) = n := Fintype.card_fin n
  refine ⟨fun huniv ↦ ⟨hcard.trans hcard_fin.symm, fun i j ↦ ?_⟩, fun ⟨_, hsurj⟩ ↦ ?_⟩
  · have hm : (i, j) ∈ coveredCells S := huniv ▸ Finset.mem_univ (i, j)
    exact mem_coveredCells_iff.mp hm
  · ext ⟨i, j⟩
    simp only [Finset.mem_univ, iff_true, mem_coveredCells_iff]
    exact hsurj i j

private lemma sum_filter_covered_neg_one_pow {n : ℕ} (C : Finset (Fin n × Fin n)) :
    (∑ A ∈ (Finset.univ : Finset (Matrix (Fin n) (Fin n) Bool)).filter
        (fun A ↦ ∀ p ∈ C, A p.1 p.2 = true),
        (-1 : ℤ) ^ (Matrix.zeroOneMat A).zeroCount) =
      if C = Finset.univ then 1 else 0 := by
  let falseSet (A : Matrix (Fin n) (Fin n) Bool) : Finset (Fin n × Fin n) :=
    Finset.univ.filter fun p : Fin n × Fin n ↦ A p.1 p.2 = false
  let matOfFalse (T : Finset (Fin n × Fin n)) : Matrix (Fin n) (Fin n) Bool :=
    Matrix.of fun i j ↦ decide ((i, j) ∉ T)
  have hbij : (∑ A ∈ (Finset.univ : Finset (Matrix (Fin n) (Fin n) Bool)).filter
        (fun A ↦ ∀ p ∈ C, A p.1 p.2 = true),
        (-1 : ℤ) ^ (Matrix.zeroOneMat A).zeroCount) =
      ∑ T ∈ Cᶜ.powerset, (-1 : ℤ) ^ T.card := by
    refine Finset.sum_bij (fun A _ ↦ falseSet A) ?_ ?_ ?_ ?_
    · intro A hA
      rw [Finset.mem_filter] at hA
      rw [Finset.mem_powerset]
      intro p hp
      rw [Finset.mem_compl]
      simp only [falseSet, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      intro hpC
      have htrue := hA.2 p hpC
      rw [htrue] at hp
      exact Bool.noConfusion hp
    · intro A₁ _ A₂ _ hfalse
      ext i j
      have hmem : ((i, j) ∈ falseSet A₁) ↔ ((i, j) ∈ falseSet A₂) := by rw [hfalse]
      simp only [falseSet, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      cases h1 : A₁ i j <;> cases h2 : A₂ i j <;> simp_all
    · intro T hT
      rw [Finset.mem_powerset] at hT
      refine ⟨matOfFalse T, ?_, ?_⟩
      · rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, fun p hpC ↦ ?_⟩
        have hpT : p ∉ T := fun hm ↦ (Finset.mem_compl.mp (hT hm)) hpC
        simpa [matOfFalse] using hpT
      · ext ⟨i, j⟩
        simp [falseSet, matOfFalse]
    · intro A _
      rw [Matrix.zeroCount_zeroOneMat]
  rw [hbij, Finset.sum_powerset_neg_one_pow_card]
  have hcompl : Cᶜ = ∅ ↔ C = Finset.univ := by
    rw [Finset.compl_eq_empty_iff]
  by_cases hC : C = Finset.univ <;> simp [hcompl, hC]

/-- **Shao–Wei Formula (unordered row-set form)**: for every natural number `n`, the number of
Latin row sets on `Fin n` equals `LatinSquare.shaoWeiSum n`. -/
theorem card_latinRowSet_eq_shaoWeiSum (n : ℕ) :
    (Nat.card {S : Finset (Equiv.Perm (Fin n)) // IsLatinRowSet S} : ℤ) = shaoWeiSum n := by
  rw [shaoWeiSum_def]
  have hchoose : ∀ A : Matrix (Fin n) (Fin n) Bool,
      (((Matrix.zeroOneMat A).permanent).choose n : ℤ) =
        ∑ S ∈ ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter
            fun σ ↦ ∀ i, A (σ i) i = true).powersetCard n, (1 : ℤ) := by
    intro A
    rw [Finset.sum_const, Int.nsmul_eq_mul, mul_one, Nat.cast_inj, Finset.card_powersetCard,
      Matrix.permanent_zeroOneMat_eq_card]
    congr 2
    ext σ
    simp
  simp_rw [hchoose, Finset.mul_sum, mul_one]
  have hsub : ∀ (A : Matrix (Fin n) (Fin n) Bool) (S : Finset (Equiv.Perm (Fin n))),
      S ∈ ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter
          fun σ ↦ ∀ j, A (σ j) j = true).powersetCard n ↔
        S ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))).powersetCard n ∧
          ∀ σ ∈ S, ∀ j, A (σ j) j = true := by
    intro A S
    simp only [Finset.mem_powersetCard, Finset.subset_iff, Finset.mem_filter, Finset.mem_univ,
      true_and]
    tauto
  have hswap :
      (∑ A : Matrix (Fin n) (Fin n) Bool,
        ∑ S ∈ ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter
            fun σ ↦ ∀ j, A (σ j) j = true).powersetCard n,
          (-1 : ℤ) ^ (Matrix.zeroOneMat A).zeroCount) =
      ∑ S ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))).powersetCard n,
        ∑ A ∈ (Finset.univ : Finset (Matrix (Fin n) (Fin n) Bool)).filter
            (fun A ↦ ∀ σ ∈ S, ∀ j, A (σ j) j = true),
          (-1 : ℤ) ^ (Matrix.zeroOneMat A).zeroCount := by
    calc
      _ = ∑ A : Matrix (Fin n) (Fin n) Bool,
            ∑ S ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))).powersetCard n,
              if (∀ σ ∈ S, ∀ j, A (σ j) j = true) then
                (-1 : ℤ) ^ (Matrix.zeroOneMat A).zeroCount else 0 := by
            refine Finset.sum_congr rfl fun A _ ↦ ?_
            rw [← Finset.sum_filter]
            refine Finset.sum_congr ?_ fun _ _ ↦ rfl
            ext S
            rw [Finset.mem_filter, hsub]
      _ = ∑ S ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))).powersetCard n,
            ∑ A : Matrix (Fin n) (Fin n) Bool,
              if (∀ σ ∈ S, ∀ j, A (σ j) j = true) then
                (-1 : ℤ) ^ (Matrix.zeroOneMat A).zeroCount else 0 := Finset.sum_comm
      _ = _ := by
            refine Finset.sum_congr rfl fun S _ ↦ ?_
            rw [← Finset.sum_filter]
  rw [hswap]
  have hinner : ∀ S ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))).powersetCard n,
      (∑ A ∈ (Finset.univ : Finset (Matrix (Fin n) (Fin n) Bool)).filter
          (fun A ↦ ∀ σ ∈ S, ∀ j, A (σ j) j = true),
        (-1 : ℤ) ^ (Matrix.zeroOneMat A).zeroCount) =
        if IsLatinRowSet S then (1 : ℤ) else 0 := by
    intro S hS
    have hcardS : S.card = n := (Finset.mem_powersetCard.mp hS).2
    have hfilt : (Finset.univ : Finset (Matrix (Fin n) (Fin n) Bool)).filter
        (fun A ↦ ∀ σ ∈ S, ∀ j, A (σ j) j = true) =
      (Finset.univ : Finset (Matrix (Fin n) (Fin n) Bool)).filter
        (fun A ↦ ∀ p ∈ coveredCells S, A p.1 p.2 = true) := by
      ext A
      simp [forall_mem_true_iff_coveredCells_subset]
    rw [hfilt, sum_filter_covered_neg_one_pow]
    exact ite_congr (propext (coveredCells_eq_univ_iff_isLatinRowSet hcardS))
      (fun _ ↦ rfl) (fun _ ↦ rfl)
  rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter, Finset.sum_const, Int.nsmul_eq_mul,
    mul_one]
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Nat.cast_inj]
  congr 1
  ext S
  simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_univ, Finset.subset_univ,
    true_and]
  exact ⟨fun h ↦ ⟨by simpa using h.1, h⟩, fun ⟨_, h⟩ ↦ h⟩

/-- **Shao–Wei Permanent Formula**: for every natural number `n`, the number of Latin squares on
`Fin n` is given by
`Nat.card (LatinSquare (Fin n)) = n! * ∑_{A ∈ {0, 1}^{n × n}} (-1)^{σ(A)} C(per(A), n)`. -/
theorem card_latinSquare_eq_factorial_mul_shaoWeiSum (n : ℕ) :
    (Nat.card (LatinSquare (Fin n)) : ℤ) = (n.factorial : ℤ) * shaoWeiSum n := by
  have h := factorial_mul_card_latinRowSet_eq_card_latinSquare (Fin n)
  rw [Fintype.card_fin] at h
  rw [← h, Nat.cast_mul, card_latinRowSet_eq_shaoWeiSum]

end ShaoWei

/-! ### Exact small-order counts (`0 ≤ n ≤ 4`) -/

section SmallOrders

/-- There is a unique Latin square on `Fin 0` (the empty function). -/
theorem card_latinSquare_fin_zero : Nat.card (LatinSquare (Fin 0)) = 1 := by
  rw [Nat.card_eq_fintype_card]
  have hsub : Subsingleton (LatinSquare (Fin 0)) := ⟨fun L₁ L₂ ↦ ext fun i ↦ Fin.elim0 i⟩
  have hinh : Nonempty (LatinSquare (Fin 0)) :=
    ⟨⟨fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun j ↦ Fin.elim0 j⟩⟩
  exact Fintype.card_eq_one_iff_nonempty_unique.mpr ⟨@Unique.mk' _ ⟨hinh.some⟩ hsub⟩

/-- There is exactly `1` reduced Latin square of order `1` normalized at `0 : Fin 1`. -/
theorem card_isReducedAt_fin_one :
    Nat.card {L : LatinSquare (Fin 1) // L.IsReducedAt 0} = 1 := by
  rw [Nat.card_eq_fintype_card]
  have hsub : Subsingleton {L : LatinSquare (Fin 1) // L.IsReducedAt 0} := ⟨by
    rintro ⟨L₁, h₁⟩ ⟨L₂, h₂⟩
    refine Subtype.ext (ext fun i j ↦ ?_)
    fin_cases i
    fin_cases j
    exact (h₁.1 0).trans (h₂.1 0).symm⟩
  exact Fintype.card_eq_one_iff_nonempty_unique.mpr
    ⟨@Unique.mk' _ ⟨⟨LatinSquare.add (Fin 1), isReducedAt_zero_add⟩⟩ hsub⟩

/-- There is `1` Latin square on `Fin 1`. -/
theorem card_latinSquare_fin_one : Nat.card (LatinSquare (Fin 1)) = 1 := by
  rw [card_latinSquare_eq_factorial_mul_reduced (Fin 1) 0, Fintype.card_fin,
    card_isReducedAt_fin_one]
  rfl

/-- There is exactly `1` reduced Latin square of order `2` normalized at `0 : Fin 2`. -/
theorem card_isReducedAt_fin_two :
    Nat.card {L : LatinSquare (Fin 2) // L.IsReducedAt 0} = 1 := by
  rw [Nat.card_eq_fintype_card]
  have hsub : Subsingleton {L : LatinSquare (Fin 2) // L.IsReducedAt 0} := ⟨by
    rintro ⟨L₁, h₁⟩ ⟨L₂, h₂⟩
    have h11 : ∀ L : LatinSquare (Fin 2), L.IsReducedAt 0 → L 1 1 = 0 := by
      intro L hL
      have hne1 : L 1 1 ≠ 1 := fun heq ↦
        absurd (L.row_injective 1 (heq.trans (hL.2 1).symm)) (by decide)
      rcases hv : L 1 1 with ⟨v, hlt⟩
      match v with
      | 0 => rfl
      | 1 => exact absurd hv hne1
      | _ + 2 => omega
    refine Subtype.ext (ext fun i j ↦ ?_)
    fin_cases i <;> fin_cases j
    · exact (h₁.1 0).trans (h₂.1 0).symm
    · exact (h₁.1 1).trans (h₂.1 1).symm
    · exact (h₁.2 1).trans (h₂.2 1).symm
    · exact (h11 L₁ h₁).trans (h11 L₂ h₂).symm⟩
  exact Fintype.card_eq_one_iff_nonempty_unique.mpr
    ⟨@Unique.mk' _ ⟨⟨LatinSquare.add (Fin 2), isReducedAt_zero_add⟩⟩ hsub⟩

/-- There are `2` Latin squares on `Fin 2`. -/
theorem card_latinSquare_fin_two : Nat.card (LatinSquare (Fin 2)) = 2 := by
  rw [card_latinSquare_eq_factorial_mul_reduced (Fin 2) 0, Fintype.card_fin,
    card_isReducedAt_fin_two]
  rfl

private lemma fin3_eq_of_ne {x a b c : Fin 3} (hab : x ≠ a) (hbc : x ≠ b)
    (hc : ∀ v : Fin 3, v ≠ a → v ≠ b → v = c) : x = c :=
  hc x hab hbc

/-- There is exactly `1` reduced Latin square of order `3` normalized at `0 : Fin 3`. -/
theorem card_isReducedAt_fin_three :
    Nat.card {L : LatinSquare (Fin 3) // L.IsReducedAt 0} = 1 := by
  have huniq : Subsingleton {L : LatinSquare (Fin 3) // L.IsReducedAt 0} := ⟨by
    rintro ⟨L₁, h₁⟩ ⟨L₂, h₂⟩
    have hforce : ∀ (L : LatinSquare (Fin 3)), L.IsReducedAt 0 →
        L 1 1 = 2 ∧ L 1 2 = 0 ∧ L 2 1 = 0 ∧ L 2 2 = 1 := by
      intro L hL
      have h10 : L 1 0 = 1 := hL.2 1
      have h20 : L 2 0 = 2 := hL.2 2
      have h01 : L 0 1 = 1 := hL.1 1
      have h02 : L 0 2 = 2 := hL.1 2
      have h11_ne1 : L 1 1 ≠ 1 := fun h ↦ absurd (L.row_injective 1 (h.trans h10.symm)) (by decide)
      have h11_ne0 : L 1 1 ≠ 0 := fun h0 ↦ by
        have hn0 : L 1 2 ≠ 0 := fun h ↦ absurd (L.row_injective 1 (h.trans h0.symm)) (by decide)
        have hn1 : L 1 2 ≠ 1 := fun h ↦ absurd (L.row_injective 1 (h.trans h10.symm)) (by decide)
        have hn2 : L 1 2 ≠ 2 := fun h ↦ absurd (L.col_injective 2 (h.trans h02.symm)) (by decide)
        exact hn2 (fin3_eq_of_ne hn0 hn1 (by decide))
      have h11 : L 1 1 = 2 := fin3_eq_of_ne h11_ne0 h11_ne1 (by decide)
      have h12 : L 1 2 = 0 := fin3_eq_of_ne
        (fun h ↦ absurd (L.row_injective 1 (h.trans h10.symm)) (by decide))
        (fun h ↦ absurd (L.row_injective 1 (h.trans h11.symm)) (by decide)) (by decide)
      have h21 : L 2 1 = 0 := fin3_eq_of_ne
        (fun h ↦ absurd (L.col_injective 1 (h.trans h01.symm)) (by decide))
        (fun h ↦ absurd (L.col_injective 1 (h.trans h11.symm)) (by decide)) (by decide)
      have h22 : L 2 2 = 1 := fin3_eq_of_ne
        (fun h ↦ absurd (L.row_injective 2 (h.trans h20.symm)) (by decide))
        (fun h ↦ absurd (L.row_injective 2 (h.trans h21.symm)) (by decide)) (by decide)
      exact ⟨h11, h12, h21, h22⟩
    obtain ⟨a₁, b₁, c₁, d₁⟩ := hforce L₁ h₁
    obtain ⟨a₂, b₂, c₂, d₂⟩ := hforce L₂ h₂
    refine Subtype.ext (ext fun i j ↦ ?_)
    fin_cases i <;> fin_cases j
    exacts [(h₁.1 0).trans (h₂.1 0).symm, (h₁.1 1).trans (h₂.1 1).symm,
      (h₁.1 2).trans (h₂.1 2).symm, (h₁.2 1).trans (h₂.2 1).symm, a₁.trans a₂.symm,
      b₁.trans b₂.symm, (h₁.2 2).trans (h₂.2 2).symm, c₁.trans c₂.symm, d₁.trans d₂.symm]⟩
  rw [Nat.card_eq_fintype_card]
  exact Fintype.card_eq_one_iff_nonempty_unique.mpr
    ⟨@Unique.mk' _ ⟨⟨LatinSquare.add (Fin 3), isReducedAt_zero_add⟩⟩ huniq⟩

/-- There are `12` Latin squares on `Fin 3` (`3! * 2! * 1 = 12`). -/
theorem card_latinSquare_fin_three : Nat.card (LatinSquare (Fin 3)) = 12 := by
  rw [card_latinSquare_eq_factorial_mul_reduced (Fin 3) 0, Fintype.card_fin,
    card_isReducedAt_fin_three]
  rfl

private def reducedFin4Table : Fin 4 → Fin 4 → Fin 4 → Fin 4
  | 0 => fun i ↦ match i with
    | 0 => ![0, 1, 2, 3] | 1 => ![1, 0, 3, 2] | 2 => ![2, 3, 0, 1] | 3 => ![3, 2, 1, 0]
  | 1 => fun i ↦ match i with
    | 0 => ![0, 1, 2, 3] | 1 => ![1, 0, 3, 2] | 2 => ![2, 3, 1, 0] | 3 => ![3, 2, 0, 1]
  | 2 => fun i ↦ match i with
    | 0 => ![0, 1, 2, 3] | 1 => ![1, 2, 3, 0] | 2 => ![2, 3, 0, 1] | 3 => ![3, 0, 1, 2]
  | 3 => fun i ↦ match i with
    | 0 => ![0, 1, 2, 3] | 1 => ![1, 3, 0, 2] | 2 => ![2, 0, 3, 1] | 3 => ![3, 2, 1, 0]

private lemma isLatinRectangle_reducedFin4Table (k : Fin 4) :
    IsLatinRectangle (reducedFin4Table k) := by
  refine ⟨fun i a b h ↦ ?_, fun j a b h ↦ ?_⟩
  · fin_cases k <;> fin_cases i <;> fin_cases a <;> fin_cases b <;>
      first | rfl | exact absurd h (by decide)
  · fin_cases k <;> fin_cases j <;> fin_cases a <;> fin_cases b <;>
      first | rfl | exact absurd h (by decide)

private def reducedFin4 (k : Fin 4) : {L : LatinSquare (Fin 4) // L.IsReducedAt 0} :=
  ⟨ofIsLatinRectangle (isLatinRectangle_reducedFin4Table k),
    ⟨fun j ↦ by fin_cases k <;> fin_cases j <;> rfl,
     fun i ↦ by fin_cases k <;> fin_cases i <;> rfl⟩⟩

private lemma reducedFin4_injective : Function.Injective reducedFin4 := by
  intro k₁ k₂ h
  have hval : ∀ i j, reducedFin4Table k₁ i j = reducedFin4Table k₂ i j := fun i j ↦
    congrFun (congrFun (congrArg (LatinSquare.toFun ∘ Subtype.val) h) i) j
  fin_cases k₁ <;> fin_cases k₂ <;>
    first | rfl | exact absurd (hval 1 1) (by decide) | exact absurd (hval 2 2) (by decide)

private lemma perm_fin4_row1 : ∀ σ : Equiv.Perm (Fin 4),
    σ 0 = 1 → (∀ j : Fin 4, j ≠ 0 → σ j ≠ j) →
      σ = Equiv.swap 0 1 * Equiv.swap 2 3 ∨
        σ = Equiv.ofBijective ![1, 2, 3, 0] (by decide) ∨
        σ = Equiv.ofBijective ![1, 3, 0, 2] (by decide) := by decide

private lemma perm_fin4_row2_a : ∀ σ : Equiv.Perm (Fin 4),
    σ 0 = 2 → (∀ j : Fin 4, j ≠ 0 → σ j ≠ j) →
      (∀ j : Fin 4, (Equiv.swap 0 1 * Equiv.swap 2 3 : Equiv.Perm (Fin 4)) j ≠ σ j) →
      σ = Equiv.swap 0 2 * Equiv.swap 1 3 ∨
        σ = Equiv.ofBijective ![2, 3, 1, 0] (by decide) := by decide

private lemma perm_fin4_row3_a1 : ∀ σ : Equiv.Perm (Fin 4),
    σ 0 = 3 → (∀ j : Fin 4, j ≠ 0 → σ j ≠ j) →
      (∀ j : Fin 4, (Equiv.swap 0 1 * Equiv.swap 2 3 : Equiv.Perm (Fin 4)) j ≠ σ j) →
      (∀ j : Fin 4, (Equiv.swap 0 2 * Equiv.swap 1 3 : Equiv.Perm (Fin 4)) j ≠ σ j) →
      σ = Equiv.swap 0 3 * Equiv.swap 1 2 := by decide

private lemma perm_fin4_row3_a2 : ∀ σ : Equiv.Perm (Fin 4),
    σ 0 = 3 → (∀ j : Fin 4, j ≠ 0 → σ j ≠ j) →
      (∀ j : Fin 4, (Equiv.swap 0 1 * Equiv.swap 2 3 : Equiv.Perm (Fin 4)) j ≠ σ j) →
      (∀ j : Fin 4, (Equiv.ofBijective ![2, 3, 1, 0] (by decide) : Equiv.Perm (Fin 4)) j ≠ σ j) →
      σ = Equiv.ofBijective ![3, 2, 0, 1] (by decide) := by decide

private lemma perm_fin4_row2_b : ∀ σ : Equiv.Perm (Fin 4),
    σ 0 = 2 → (∀ j : Fin 4, j ≠ 0 → σ j ≠ j) →
      (∀ j : Fin 4, (Equiv.ofBijective ![1, 2, 3, 0] (by decide) : Equiv.Perm (Fin 4)) j ≠ σ j) →
      σ = Equiv.swap 0 2 * Equiv.swap 1 3 := by decide

private lemma perm_fin4_row3_b : ∀ σ : Equiv.Perm (Fin 4),
    σ 0 = 3 → (∀ j : Fin 4, j ≠ 0 → σ j ≠ j) →
      (∀ j : Fin 4, (Equiv.ofBijective ![1, 2, 3, 0] (by decide) : Equiv.Perm (Fin 4)) j ≠ σ j) →
      (∀ j : Fin 4, (Equiv.swap 0 2 * Equiv.swap 1 3 : Equiv.Perm (Fin 4)) j ≠ σ j) →
      σ = Equiv.ofBijective ![3, 0, 1, 2] (by decide) := by decide

private lemma perm_fin4_row2_c : ∀ σ : Equiv.Perm (Fin 4),
    σ 0 = 2 → (∀ j : Fin 4, j ≠ 0 → σ j ≠ j) →
      (∀ j : Fin 4, (Equiv.ofBijective ![1, 3, 0, 2] (by decide) : Equiv.Perm (Fin 4)) j ≠ σ j) →
      σ = Equiv.ofBijective ![2, 0, 3, 1] (by decide) := by decide

private lemma perm_fin4_row3_c : ∀ σ : Equiv.Perm (Fin 4),
    σ 0 = 3 → (∀ j : Fin 4, j ≠ 0 → σ j ≠ j) →
      (∀ j : Fin 4, (Equiv.ofBijective ![1, 3, 0, 2] (by decide) : Equiv.Perm (Fin 4)) j ≠ σ j) →
      (∀ j : Fin 4, (Equiv.ofBijective ![2, 0, 3, 1] (by decide) : Equiv.Perm (Fin 4)) j ≠ σ j) →
      σ = Equiv.swap 0 3 * Equiv.swap 1 2 := by decide

private lemma eq_reducedFin4_of_rows (x : {L : LatinSquare (Fin 4) // L.IsReducedAt 0})
    (k : Fin 4) (h1 : ∀ j, x.val.rowEquiv 1 j = reducedFin4Table k 1 j)
    (h2 : ∀ j, x.val.rowEquiv 2 j = reducedFin4Table k 2 j)
    (h3 : ∀ j, x.val.rowEquiv 3 j = reducedFin4Table k 3 j) :
    reducedFin4 k = x := by
  refine Subtype.ext (ext fun i j ↦ ?_)
  fin_cases i
  · have h0 : reducedFin4Table k 0 j = j := by fin_cases k <;> fin_cases j <;> rfl
    exact h0.trans (x.property.1 j).symm
  · exact (h1 j).symm
  · exact (h2 j).symm
  · exact (h3 j).symm

private lemma reducedFin4_surjective : Function.Surjective reducedFin4 := by
  intro x
  have hrow0 : ∀ j, x.val 0 j = j := x.property.1
  have hcol0 : ∀ i, x.val i 0 = i := x.property.2
  have hd10 : ∀ j : Fin 4, j ≠ 0 → x.val.rowEquiv 1 j ≠ j := fun j _ heq ↦
    absurd (x.val.col_injective j (heq.trans (hrow0 j).symm)) (by decide)
  have hd20 : ∀ j : Fin 4, j ≠ 0 → x.val.rowEquiv 2 j ≠ j := fun j _ heq ↦
    absurd (x.val.col_injective j (heq.trans (hrow0 j).symm)) (by decide)
  have hd30 : ∀ j : Fin 4, j ≠ 0 → x.val.rowEquiv 3 j ≠ j := fun j _ heq ↦
    absurd (x.val.col_injective j (heq.trans (hrow0 j).symm)) (by decide)
  have hd12 : ∀ j : Fin 4, x.val.rowEquiv 1 j ≠ x.val.rowEquiv 2 j := fun j heq ↦
    absurd (x.val.col_injective j heq) (by decide)
  have hd13 : ∀ j : Fin 4, x.val.rowEquiv 1 j ≠ x.val.rowEquiv 3 j := fun j heq ↦
    absurd (x.val.col_injective j heq) (by decide)
  have hd23 : ∀ j : Fin 4, x.val.rowEquiv 2 j ≠ x.val.rowEquiv 3 j := fun j heq ↦
    absurd (x.val.col_injective j heq) (by decide)
  rcases perm_fin4_row1 (x.val.rowEquiv 1) (hcol0 1) hd10 with hr1 | hr1 | hr1
  · rcases perm_fin4_row2_a (x.val.rowEquiv 2) (hcol0 2) hd20 (hr1 ▸ hd12) with hr2 | hr2
    · have hr3 := perm_fin4_row3_a1 (x.val.rowEquiv 3) (hcol0 3) hd30 (hr1 ▸ hd13) (hr2 ▸ hd23)
      exact ⟨0, eq_reducedFin4_of_rows x 0
        (fun j ↦ by rw [hr1]; fin_cases j <;> rfl)
        (fun j ↦ by rw [hr2]; fin_cases j <;> rfl)
        (fun j ↦ by rw [hr3]; fin_cases j <;> rfl)⟩
    · have hr3 := perm_fin4_row3_a2 (x.val.rowEquiv 3) (hcol0 3) hd30 (hr1 ▸ hd13) (hr2 ▸ hd23)
      exact ⟨1, eq_reducedFin4_of_rows x 1
        (fun j ↦ by rw [hr1]; fin_cases j <;> rfl)
        (fun j ↦ by rw [hr2]; fin_cases j <;> rfl)
        (fun j ↦ by rw [hr3]; fin_cases j <;> rfl)⟩
  · have hr2 := perm_fin4_row2_b (x.val.rowEquiv 2) (hcol0 2) hd20 (hr1 ▸ hd12)
    have hr3 := perm_fin4_row3_b (x.val.rowEquiv 3) (hcol0 3) hd30 (hr1 ▸ hd13) (hr2 ▸ hd23)
    exact ⟨2, eq_reducedFin4_of_rows x 2
      (fun j ↦ by rw [hr1]; fin_cases j <;> rfl)
      (fun j ↦ by rw [hr2]; fin_cases j <;> rfl)
      (fun j ↦ by rw [hr3]; fin_cases j <;> rfl)⟩
  · have hr2 := perm_fin4_row2_c (x.val.rowEquiv 2) (hcol0 2) hd20 (hr1 ▸ hd12)
    have hr3 := perm_fin4_row3_c (x.val.rowEquiv 3) (hcol0 3) hd30 (hr1 ▸ hd13) (hr2 ▸ hd23)
    exact ⟨3, eq_reducedFin4_of_rows x 3
      (fun j ↦ by rw [hr1]; fin_cases j <;> rfl)
      (fun j ↦ by rw [hr2]; fin_cases j <;> rfl)
      (fun j ↦ by rw [hr3]; fin_cases j <;> rfl)⟩

/-- There are exactly `4` reduced Latin squares of order `4` normalized at `0 : Fin 4`. -/
theorem card_isReducedAt_fin_four :
    Nat.card {L : LatinSquare (Fin 4) // L.IsReducedAt 0} = 4 := by
  rw [Nat.card_eq_fintype_card,
    ← Fintype.card_congr (Equiv.ofBijective reducedFin4 ⟨reducedFin4_injective,
      reducedFin4_surjective⟩),
    Fintype.card_fin]

/-- There are exactly `576` Latin squares on `Fin 4` (`4! * 3! * 4 = 576`). -/
theorem card_latinSquare_fin_four : Nat.card (LatinSquare (Fin 4)) = 576 := by
  rw [card_latinSquare_eq_factorial_mul_reduced (Fin 4) 0, Fintype.card_fin,
    card_isReducedAt_fin_four]
  rfl

/-- Exact evaluation `shaoWeiSum 0 = 1`. -/
@[simp] theorem shaoWeiSum_zero : shaoWeiSum 0 = 1 := by
  have h := card_latinSquare_eq_factorial_mul_shaoWeiSum 0
  rw [card_latinSquare_fin_zero] at h; simpa using h.symm

/-- Exact evaluation `shaoWeiSum 1 = 1`. -/
@[simp] theorem shaoWeiSum_one : shaoWeiSum 1 = 1 := by
  have h := card_latinSquare_eq_factorial_mul_shaoWeiSum 1
  rw [card_latinSquare_fin_one] at h; simpa using h.symm

/-- Exact evaluation `shaoWeiSum 2 = 1`. -/
@[simp] theorem shaoWeiSum_two : shaoWeiSum 2 = 1 := by
  have h := card_latinSquare_eq_factorial_mul_shaoWeiSum 2
  rw [card_latinSquare_fin_two, show ((2 : ℕ).factorial : ℤ) = 2 from rfl] at h; omega

/-- Exact evaluation `shaoWeiSum 3 = 2`. -/
@[simp] theorem shaoWeiSum_three : shaoWeiSum 3 = 2 := by
  have h := card_latinSquare_eq_factorial_mul_shaoWeiSum 3
  rw [card_latinSquare_fin_three, show ((3 : ℕ).factorial : ℤ) = 6 from rfl] at h; omega

/-- Exact evaluation `shaoWeiSum 4 = 24`. -/
@[simp] theorem shaoWeiSum_four : shaoWeiSum 4 = 24 := by
  have h := card_latinSquare_eq_factorial_mul_shaoWeiSum 4
  rw [card_latinSquare_fin_four, show ((4 : ℕ).factorial : ℤ) = 24 from rfl] at h; omega

end SmallOrders

end LatinSquare
