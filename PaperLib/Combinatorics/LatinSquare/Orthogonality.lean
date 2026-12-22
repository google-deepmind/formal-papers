module

public import PaperLib.Combinatorics.LatinSquare.Basic
public import Mathlib.Algebra.Field.Defs
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Ring

/-!
# Transversals, the Additive Group Delta-Lemma, and Mutually Orthogonal Latin Squares

This module develops transversals, orthogonal pairs, and mutually orthogonal families of Latin
squares on arbitrary (finite or infinite) carriers, together with algebraic obstructions and
constructions:

1. **Transversals, orthogonality, and mutually orthogonal families (`IsLatinTransversal`,
   `AreOrthogonalArrays`, `LatinSquare.IsTransversal`, `LatinSquare.HasTransversal`,
   `LatinSquare.Orthogonal`, `LatinSquare.AreMutuallyOrthogonal`)**: column-selection transversals,
   bijectivity of the joint superposition map `(x, y) ↦ (L₁ x y, L₂ x y)`, finite injectivity and
   surjectivity criteria (`areOrthogonalArrays_iff_injective`,
   `areOrthogonalArrays_iff_surjective`), and pairwise orthogonal families.
2. **Additive group $\Delta$-lemma and Euler's even-cyclic obstruction
   (`sum_univ_eq_zero_of_isLatinTransversal_add`, `sum_univ_zmod_even_eq`,
   `sum_univ_zmod_even_ne_zero`, `LatinSquare.not_hasTransversal_add_zmod_even`,
   `LatinSquare.not_exists_orthogonal_add_zmod_even`,
   `LatinSquare.not_hasTransversal_of_card_eq_two`, `LatinSquare.not_orthogonal_of_card_eq_two`)**:
   vanishing of $\sum_{a \in A} a$ whenever the addition table of a finite abelian group `A` admits
   a transversal, non-vanishing sum $k + 1 \ne 0$ in `ZMod (2 * k + 2)`, absence of transversals
   and orthogonal mates for cyclic addition squares of positive even order, and impossibility of
   transversals or orthogonal Latin squares on any `2`-element carrier.
3. **Symmetry, irreflexivity, isotopic invariance, and transversal-partition equivalence
   (`AreOrthogonalArrays.symm`, `not_areOrthogonalArrays_self`, `AreOrthogonalArrays.comp_perm`,
   `LatinSquare.Orthogonal.isotopicMap`, `LatinSquare.Orthogonal.isTransversal_ldiv`,
   `LatinSquare.orthogonalMateOfTransversals`,
   `LatinSquare.exists_orthogonal_iff_exists_transversal_partition`)**: invariance of orthogonality
   under coordinate swaps, simultaneous coordinate permutations, and independent symbol
   permutations, irreflexivity on nontrivial carriers, and the exact equivalence between orthogonal
   mates of `L₁` and row-bijective families of transversals of `L₁`.
4. **Sharp MOLS upper bound, MacNeish's Kronecker product, and linear field families
   (`LatinSquare.card_add_one_le_of_areMutuallyOrthogonal`, `AreOrthogonalArrays.prod`,
   `LatinSquare.Orthogonal.prod`, `LatinSquare.AreMutuallyOrthogonal.prod`,
   `LatinSquare.linearField`, `LatinSquare.orthogonal_linearField`,
   `LatinSquare.areMutuallyOrthogonal_linearField`,
   `LatinSquare.areMutuallyOrthogonal_linearField_and_nat_card_eq`,
   `LatinSquare.exists_areMutuallyOrthogonal_card_add_one_eq`)**: the bound
   `Fintype.card ι + 1 ≤ Fintype.card α` for mutually orthogonal families on a finite nontrivial
   carrier, preservation of orthogonality under direct products, and the `Kˣ`-indexed linear family
   `x, y ↦ a * x + y` over any field `K` attaining `|Kˣ| + 1 = |K|` on finite fields.

## Main declarations

- `IsLatinTransversal`, `AreOrthogonalArrays`, `areOrthogonalArrays_iff_injective`,
  `areOrthogonalArrays_iff_surjective`: unbundled transversal and orthogonality predicates and
  finite criteria.
- `LatinSquare.IsTransversal`, `LatinSquare.HasTransversal`, `LatinSquare.Orthogonal`,
  `LatinSquare.AreMutuallyOrthogonal`: bundled transversal, orthogonality, and MOLS predicates.
- `sum_univ_eq_zero_of_isLatinTransversal_add`,
  `LatinSquare.sum_univ_eq_zero_of_hasTransversal_add`,
  `sum_univ_zmod_even_eq`, `sum_univ_zmod_even_ne_zero`,
  `LatinSquare.not_hasTransversal_add_zmod_even`, `LatinSquare.not_exists_orthogonal_add_zmod_even`,
  `LatinSquare.not_hasTransversal_of_card_eq_two`, `LatinSquare.not_orthogonal_of_card_eq_two`:
  Hall--Paige additive $\Delta$-lemma, even cyclic obstruction, and order-`2` impossibility.
- `AreOrthogonalArrays.symm`, `areOrthogonalArrays_comm`, `not_areOrthogonalArrays_self`,
  `AreOrthogonalArrays.comp_perm`, `LatinSquare.Orthogonal.symm`, `LatinSquare.orthogonal_comm`,
  `LatinSquare.not_orthogonal_self`, `LatinSquare.Orthogonal.isotopicMap`: symmetry, irreflexivity,
  and isotopic invariance of orthogonality.
- `LatinSquare.Orthogonal.isTransversal_ldiv`, `LatinSquare.Orthogonal.hasTransversal`,
  `LatinSquare.orthogonalMateOfTransversals`,
  `LatinSquare.orthogonal_orthogonalMateOfTransversals`,
  `LatinSquare.exists_orthogonal_iff_exists_transversal_partition`: two-way correspondence between
  orthogonal mates and transversal partitions on arbitrary carriers.
- `LatinSquare.card_add_one_le_of_areMutuallyOrthogonal`, `AreOrthogonalArrays.prod`,
  `LatinSquare.Orthogonal.prod`, `LatinSquare.AreMutuallyOrthogonal.prod`,
  `LatinSquare.linearField`, `LatinSquare.orthogonal_linearField`,
  `LatinSquare.areMutuallyOrthogonal_linearField`,
  `LatinSquare.areMutuallyOrthogonal_linearField_and_nat_card_eq`,
  `LatinSquare.exists_areMutuallyOrthogonal_card_add_one_eq`: sharp MOLS bound, MacNeish product
  theorem, and complete linear field MOLS family attaining the upper bound.

## References

* Omar Aceval, Paige Beidelman, Jieqi Di, James Hammer, Mitchel O'Connor, et al., *Distance in
  Latin Squares*, arXiv:2107.06437 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

/-! ### Unbundled transversal and orthogonality predicates -/

section ArrayOrthogonality

variable {α β : Type*}

/-- A map `c : α → α` is a transversal of an array `L : α → α → α` when `c` is bijective and the
diagonal symbol map `x ↦ L x (c x)` is bijective. -/
def IsLatinTransversal (L : α → α → α) (c : α → α) : Prop :=
  Function.Bijective c ∧ Function.Bijective (fun x ↦ L x (c x))

/-- Characterization of `IsLatinTransversal L c` by bijectivity of `c` and the diagonal map
`x ↦ L x (c x)`. -/
@[simp, grind =]
lemma isLatinTransversal_iff {L : α → α → α} {c : α → α} :
    IsLatinTransversal L c ↔ Function.Bijective c ∧ Function.Bijective (fun x ↦ L x (c x)) :=
  Iff.rfl

/-- The column-selection map of a transversal is bijective. -/
theorem IsLatinTransversal.bijective_col {L : α → α → α} {c : α → α}
    (hc : IsLatinTransversal L c) : Function.Bijective c :=
  hc.1

/-- The diagonal symbol map `x ↦ L x (c x)` along a transversal is bijective. -/
theorem IsLatinTransversal.bijective_diag {L : α → α → α} {c : α → α}
    (hc : IsLatinTransversal L c) : Function.Bijective (fun x ↦ L x (c x)) :=
  hc.2

/-- Two arrays `L₁, L₂ : α → α → α` are orthogonal when the joint superposition map
`(x, y) ↦ (L₁ x y, L₂ x y)` is a bijection on `α × α`. -/
def AreOrthogonalArrays (L₁ L₂ : α → α → α) : Prop :=
  Function.Bijective (fun p : α × α ↦ (L₁ p.1 p.2, L₂ p.1 p.2))

/-- Characterization of `AreOrthogonalArrays L₁ L₂` by bijectivity of the joint superposition
map `(x, y) ↦ (L₁ x y, L₂ x y)`. -/
@[simp, grind =]
lemma areOrthogonalArrays_iff {L₁ L₂ : α → α → α} :
    AreOrthogonalArrays L₁ L₂ ↔
      Function.Bijective (fun p : α × α ↦ (L₁ p.1 p.2, L₂ p.1 p.2)) :=
  Iff.rfl

/-- On a finite carrier `α`, two arrays `L₁, L₂` are orthogonal if and only if their joint
superposition map `(x, y) ↦ (L₁ x y, L₂ x y)` is injective. -/
theorem areOrthogonalArrays_iff_injective [Finite α] {L₁ L₂ : α → α → α} :
    AreOrthogonalArrays L₁ L₂ ↔
      Function.Injective (fun p : α × α ↦ (L₁ p.1 p.2, L₂ p.1 p.2)) :=
  Finite.injective_iff_bijective.symm

/-- On a finite carrier `α`, two arrays `L₁, L₂` are orthogonal if and only if their joint
superposition map `(x, y) ↦ (L₁ x y, L₂ x y)` is surjective. -/
theorem areOrthogonalArrays_iff_surjective [Finite α] {L₁ L₂ : α → α → α} :
    AreOrthogonalArrays L₁ L₂ ↔
      Function.Surjective (fun p : α × α ↦ (L₁ p.1 p.2, L₂ p.1 p.2)) :=
  Finite.surjective_iff_bijective.symm

/-- Orthogonality of arrays is symmetric. -/
theorem AreOrthogonalArrays.symm {L₁ L₂ : α → α → α} (h : AreOrthogonalArrays L₁ L₂) :
    AreOrthogonalArrays L₂ L₁ := by
  have hcomp :
      (fun p : α × α ↦ (L₂ p.1 p.2, L₁ p.1 p.2)) =
        (Equiv.prodComm α α) ∘ (fun p : α × α ↦ (L₁ p.1 p.2, L₂ p.1 p.2)) := rfl
  rw [areOrthogonalArrays_iff, hcomp]
  exact (Equiv.prodComm α α).bijective.comp h

/-- Symmetry equivalence for array orthogonality. -/
theorem areOrthogonalArrays_comm {L₁ L₂ : α → α → α} :
    AreOrthogonalArrays L₁ L₂ ↔ AreOrthogonalArrays L₂ L₁ :=
  ⟨AreOrthogonalArrays.symm, AreOrthogonalArrays.symm⟩

/-- On a nontrivial carrier `α` (containing at least two distinct elements), no array is orthogonal
to itself. -/
theorem not_areOrthogonalArrays_self [Nontrivial α] (L : α → α → α) :
    ¬ AreOrthogonalArrays L L := by
  intro h
  obtain ⟨a, b, hab⟩ := exists_pair_ne α
  obtain ⟨p, hp⟩ := h.surjective (a, b)
  obtain ⟨ha, hb⟩ := Prod.mk.inj hp
  exact hab (ha.symm.trans hb)

/-- Array orthogonality is preserved under simultaneous row and column permutations `σR, σC` and
independent symbol permutations `α₁, α₂`. -/
theorem AreOrthogonalArrays.comp_perm {L₁ L₂ : α → α → α} (h : AreOrthogonalArrays L₁ L₂)
    (σR σC α₁ α₂ : Equiv.Perm α) :
    AreOrthogonalArrays (fun x y ↦ α₁ (L₁ (σR x) (σC y)))
      (fun x y ↦ α₂ (L₂ (σR x) (σC y))) := by
  have hcomp :
      (fun p : α × α ↦ (α₁ (L₁ (σR p.1) (σC p.2)), α₂ (L₂ (σR p.1) (σC p.2)))) =
        (α₁.prodCongr α₂) ∘ (fun p : α × α ↦ (L₁ p.1 p.2, L₂ p.1 p.2)) ∘
          (σR.prodCongr σC) := by
    ext ⟨x, y⟩ <;> rfl
  rw [areOrthogonalArrays_iff, hcomp]
  exact (α₁.prodCongr α₂).bijective.comp (h.comp (σR.prodCongr σC).bijective)

/-- MacNeish's Kronecker-product theorem for orthogonal arrays: the Cartesian products of two pairs
of orthogonal arrays are orthogonal on `α × β`. -/
theorem AreOrthogonalArrays.prod {L₁ L₂ : α → α → α} {M₁ M₂ : β → β → β}
    (hL : AreOrthogonalArrays L₁ L₂) (hM : AreOrthogonalArrays M₁ M₂) :
    AreOrthogonalArrays (fun p q : α × β ↦ (L₁ p.1 q.1, M₁ p.2 q.2))
      (fun p q : α × β ↦ (L₂ p.1 q.1, M₂ p.2 q.2)) := by
  let τ : (α × β) × (α × β) ≃ (α × α) × (β × β) := Equiv.prodProdProdComm α β α β
  have hcomp :
      (fun r : (α × β) × (α × β) ↦
          ((L₁ r.1.1 r.2.1, M₁ r.1.2 r.2.2), (L₂ r.1.1 r.2.1, M₂ r.1.2 r.2.2))) =
        τ.symm ∘ (Prod.map (fun p : α × α ↦ (L₁ p.1 p.2, L₂ p.1 p.2))
          (fun q : β × β ↦ (M₁ q.1 q.2, M₂ q.1 q.2))) ∘ τ := by
    ext ⟨⟨x₁, x₂⟩, ⟨y₁, y₂⟩⟩ <;> rfl
  rw [areOrthogonalArrays_iff, hcomp]
  exact τ.symm.bijective.comp ((hL.prodMap hM).comp τ.bijective)

end ArrayOrthogonality

/-! ### Additive group $\Delta$-lemma and even cyclic sums -/

section AdditiveDelta

/-- Additive group $\Delta$-lemma (Hall--Paige): if the addition table `(· + ·)` of a finite
abelian group `A` admits a transversal `c : A → A`, then the sum of all elements of `A` vanishes. -/
theorem sum_univ_eq_zero_of_isLatinTransversal_add {A : Type*} [AddCommGroup A] [Fintype A]
    {c : A → A} (hc : IsLatinTransversal (· + ·) c) :
    ∑ a : A, a = 0 := by
  have hsum_c : ∑ x : A, c x = ∑ a : A, a :=
    Fintype.sum_bijective c hc.1 c (fun a ↦ a) (fun _ ↦ rfl)
  have hsum_d : ∑ x : A, (x + c x) = ∑ a : A, a :=
    Fintype.sum_bijective (fun x ↦ x + c x) hc.2 (fun x ↦ x + c x) (fun a ↦ a) (fun _ ↦ rfl)
  have hdouble : (∑ a : A, a) + ∑ a : A, a = 0 + ∑ a : A, a :=
    calc
      (∑ a : A, a) + ∑ a : A, a = (∑ a : A, a) + ∑ x : A, c x := by rw [hsum_c]
      _ = ∑ x : A, (x + c x) := (Finset.sum_add_distrib).symm
      _ = ∑ a : A, a := hsum_d
      _ = 0 + ∑ a : A, a := (zero_add _).symm
  exact add_right_cancel hdouble

/-- In the cyclic group `ZMod (2 * k + 2)` of positive even order, the sum of all elements equals
`k + 1`. -/
theorem sum_univ_zmod_even_eq (k : ℕ) :
    ∑ a : ZMod (2 * k + 2), a = (k + 1 : ZMod (2 * k + 2)) := by
  let n := 2 * k + 2
  have : NeZero n := ⟨by omega⟩
  have hbij : Function.Bijective (fun i : Fin n ↦ (i.val : ZMod n)) := by
    refine ⟨fun i j hij ↦ ?_, fun a ↦ ⟨⟨a.val, a.val_lt⟩, ZMod.natCast_zmod_val a⟩⟩
    have hval := congrArg ZMod.val hij
    rw [ZMod.val_natCast_of_lt i.isLt, ZMod.val_natCast_of_lt j.isLt] at hval
    exact Fin.ext hval
  have hsum : ∑ i : Fin n, (i.val : ZMod n) = ∑ a : ZMod n, a :=
    Fintype.sum_bijective (fun i : Fin n ↦ (i.val : ZMod n)) hbij
      (fun i ↦ (i.val : ZMod n)) (fun a ↦ a) (fun _ ↦ rfl)
  change ∑ a : ZMod n, a = _
  rw [← hsum, ← Nat.cast_sum, Fin.sum_univ_eq_sum_range (fun m ↦ m)]
  have hgauss : ∑ m ∈ Finset.range n, m = k * n + (k + 1) := by
    have h2 : (∑ m ∈ Finset.range n, m) * 2 = n * (n - 1) := Finset.sum_range_id_mul_two n
    have hn : n * (n - 1) = (k * n + (k + 1)) * 2 := by
      change (2 * k + 2) * (2 * k + 1) = (k * (2 * k + 2) + (k + 1)) * 2
      ring
    omega
  rw [hgauss, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, zero_add, Nat.cast_add,
    Nat.cast_one]

private lemma zmod_even_half_ne_zero (k : ℕ) :
    ((k : ZMod (2 * k + 2)) + 1) ≠ 0 := by
  have hcast : ((k : ZMod (2 * k + 2)) + 1) = ((k + 1 : ℕ) : ZMod (2 * k + 2)) := by
    push_cast
    rfl
  rw [hcast]
  intro h
  have hval := congrArg ZMod.val h
  rw [ZMod.val_natCast, ZMod.val_zero, Nat.mod_eq_of_lt (by omega)] at hval
  omega

/-- In the cyclic group `ZMod (2 * k + 2)` of positive even order, the sum of all elements is
nonzero. -/
theorem sum_univ_zmod_even_ne_zero (k : ℕ) :
    (∑ a : ZMod (2 * k + 2), a) ≠ 0 := by
  rw [sum_univ_zmod_even_eq]
  exact zmod_even_half_ne_zero k

end AdditiveDelta

/-! ### Bundled `LatinSquare` transversals, orthogonality, and MOLS -/

namespace LatinSquare

section DefsAndSymmetry

variable {ι α : Type*}

/-- A map `c : α → α` is a transversal of a bundled Latin square `L` when both `c` and
`x ↦ L x (c x)` are bijections on `α`. -/
def IsTransversal (L : LatinSquare α) (c : α → α) : Prop :=
  IsLatinTransversal L c

/-- Characterization of `L.IsTransversal c` by bijectivity of `c` and `x ↦ L x (c x)`. -/
@[simp, grind =]
lemma isTransversal_iff {L : LatinSquare α} {c : α → α} :
    L.IsTransversal c ↔ Function.Bijective c ∧ Function.Bijective (fun x ↦ L x (c x)) :=
  Iff.rfl

/-- A Latin square `L` admits a transversal when `L.IsTransversal c` holds for some `c : α → α`. -/
def HasTransversal (L : LatinSquare α) : Prop :=
  ∃ c : α → α, L.IsTransversal c

/-- Characterization of `L.HasTransversal` as existence of a transversal `c` of `L`. -/
@[simp, grind =]
lemma hasTransversal_iff {L : LatinSquare α} :
    L.HasTransversal ↔ ∃ c : α → α, L.IsTransversal c :=
  Iff.rfl

/-- Two bundled Latin squares `L₁, L₂` on `α` are orthogonal (each is an orthogonal mate of the
other) when `(x, y) ↦ (L₁ x y, L₂ x y)` is bijective on `α × α`. -/
def Orthogonal (L₁ L₂ : LatinSquare α) : Prop :=
  AreOrthogonalArrays L₁ L₂

/-- Characterization of `L₁.Orthogonal L₂` by bijectivity of the joint superposition map. -/
@[simp, grind =]
lemma orthogonal_iff {L₁ L₂ : LatinSquare α} :
    L₁.Orthogonal L₂ ↔ Function.Bijective (fun p : α × α ↦ (L₁ p.1 p.2, L₂ p.1 p.2)) :=
  Iff.rfl

/-- On a finite carrier `α`, two Latin squares `L₁, L₂` are orthogonal if and only if their joint
superposition map is injective. -/
theorem orthogonal_iff_injective [Finite α] {L₁ L₂ : LatinSquare α} :
    L₁.Orthogonal L₂ ↔ Function.Injective (fun p : α × α ↦ (L₁ p.1 p.2, L₂ p.1 p.2)) :=
  areOrthogonalArrays_iff_injective

/-- On a finite carrier `α`, two Latin squares `L₁, L₂` are orthogonal if and only if their joint
superposition map is surjective. -/
theorem orthogonal_iff_surjective [Finite α] {L₁ L₂ : LatinSquare α} :
    L₁.Orthogonal L₂ ↔ Function.Surjective (fun p : α × α ↦ (L₁ p.1 p.2, L₂ p.1 p.2)) :=
  areOrthogonalArrays_iff_surjective

/-- An indexed family `L : ι → LatinSquare α` consists of mutually orthogonal Latin squares when
`(L j).Orthogonal (L k)` holds for all distinct indices `j ≠ k`. -/
def AreMutuallyOrthogonal (L : ι → LatinSquare α) : Prop :=
  Pairwise (fun j k ↦ (L j).Orthogonal (L k))

/-- Characterization of `AreMutuallyOrthogonal L` by pairwise orthogonality for distinct indices. -/
@[simp, grind =]
lemma areMutuallyOrthogonal_iff {L : ι → LatinSquare α} :
    AreMutuallyOrthogonal L ↔ ∀ ⦃j k⦄, j ≠ k → (L j).Orthogonal (L k) :=
  Iff.rfl

/-- Orthogonality of Latin squares is symmetric. -/
theorem Orthogonal.symm {L₁ L₂ : LatinSquare α} (h : L₁.Orthogonal L₂) : L₂.Orthogonal L₁ :=
  AreOrthogonalArrays.symm h

/-- Symmetry equivalence for `LatinSquare.Orthogonal`. -/
theorem orthogonal_comm {L₁ L₂ : LatinSquare α} : L₁.Orthogonal L₂ ↔ L₂.Orthogonal L₁ :=
  areOrthogonalArrays_comm

/-- On a nontrivial carrier `α`, no Latin square is orthogonal to itself. -/
theorem not_orthogonal_self [Nontrivial α] (L : LatinSquare α) : ¬ L.Orthogonal L :=
  not_areOrthogonalArrays_self L

/-- `LatinSquare.isotopicMap` preserves orthogonality when two Latin squares undergo the same row
and column permutations `σR, σC` and arbitrary independent symbol permutations `α₁, α₂`. -/
theorem Orthogonal.isotopicMap {L₁ L₂ : LatinSquare α} (h : L₁.Orthogonal L₂)
    (σR σC α₁ α₂ : Equiv.Perm α) :
    (L₁.isotopicMap σR σC α₁).Orthogonal (L₂.isotopicMap σR σC α₂) := by
  simpa [Orthogonal] using AreOrthogonalArrays.comp_perm h σR.symm σC.symm α₁ α₂

end DefsAndSymmetry

/-! ### Transversal-partition characterization of orthogonal mates -/

section TransversalPartition

variable {α : Type*}

/-- If `L₁` and `L₂` are orthogonal Latin squares on `α`, then for every symbol `b : α` the
`b`-level column-selection map `x ↦ L₂.ldiv x b` is a transversal of `L₁`. -/
theorem Orthogonal.isTransversal_ldiv {L₁ L₂ : LatinSquare α} (h : L₁.Orthogonal L₂) (b : α) :
    L₁.IsTransversal (fun x ↦ L₂.ldiv x b) := by
  refine ⟨?_, ?_⟩
  · rw [Function.bijective_iff_existsUnique]
    intro y
    refine ⟨L₂.rdiv b y, L₂.ldiv_eq_iff.mpr (L₂.apply_rdiv b y),
      fun x hx ↦ (L₂.rdiv_eq_iff.mpr (L₂.ldiv_eq_iff.mp hx)).symm⟩
  · rw [Function.bijective_iff_existsUnique]
    intro a
    obtain ⟨⟨x, y⟩, hxy, huniq⟩ := h.existsUnique (a, b)
    obtain ⟨h1, h2⟩ := Prod.mk.inj hxy
    have hy : L₂.ldiv x b = y := L₂.ldiv_eq_iff.mpr h2
    refine ⟨x, ?_, fun x' hx' ↦ ?_⟩
    · dsimp only
      rw [hy]
      exact h1
    · have hp : (L₁ x' (L₂.ldiv x' b), L₂ x' (L₂.ldiv x' b)) = (a, b) := by
        rw [hx', L₂.apply_ldiv]
      exact (Prod.mk.inj (huniq (x', L₂.ldiv x' b) hp)).1

/-- Every Latin square that admits an orthogonal mate admits a transversal. -/
theorem Orthogonal.hasTransversal {L₁ L₂ : LatinSquare α} (h : L₁.Orthogonal L₂) :
    L₁.HasTransversal := by
  rcases isEmpty_or_nonempty α with hEmpty | ⟨⟨b⟩⟩
  · exact ⟨id, Function.bijective_id, fun x ↦ (IsEmpty.false x).elim,
      fun y ↦ (IsEmpty.false y).elim⟩
  · exact ⟨fun x ↦ L₂.ldiv x b, h.isTransversal_ldiv b⟩

/-- Row bijectivity for the orthogonal mate constructed from a row-bijective family of
transversals. -/
theorem bijective_orthogonalMate_row {c : α → α → α}
    (hpart : ∀ x, Function.Bijective (fun b ↦ c b x)) (x : α) :
    Function.Bijective (fun y ↦ (Equiv.ofBijective (fun b ↦ c b x) (hpart x)).symm y) :=
  (Equiv.ofBijective (fun b ↦ c b x) (hpart x)).symm.bijective

/-- Column bijectivity for the orthogonal mate constructed from a row-bijective family of
transversals. -/
theorem bijective_orthogonalMate_col {L₁ : LatinSquare α} {c : α → α → α}
    (htrans : ∀ b, L₁.IsTransversal (c b))
    (hpart : ∀ x, Function.Bijective (fun b ↦ c b x)) (y : α) :
    Function.Bijective (fun x ↦ (Equiv.ofBijective (fun b ↦ c b x) (hpart x)).symm y) := by
  rw [Function.bijective_iff_existsUnique]
  intro b
  obtain ⟨x, hx, huniq⟩ := (htrans b).1.existsUnique y
  refine ⟨x, (Equiv.ofBijective (fun b' ↦ c b' x) (hpart x)).symm_apply_eq.mpr hx.symm,
    fun x' hx' ↦ huniq x' ?_⟩
  exact ((Equiv.ofBijective (fun b' ↦ c b' x') (hpart x')).symm_apply_eq.mp hx').symm

/-- Construct an orthogonal mate of `L₁` from a family `c : α → α → α` of transversals of `L₁`
whose evaluations `b ↦ c b x` are bijective at every row `x`, sending `(x, y)` to the unique `b`
with `c b x = y`. -/
noncomputable def orthogonalMateOfTransversals {L₁ : LatinSquare α} {c : α → α → α}
    (htrans : ∀ b, L₁.IsTransversal (c b))
    (hpart : ∀ x, Function.Bijective (fun b ↦ c b x)) : LatinSquare α where
  toFun x y := (Equiv.ofBijective (fun b ↦ c b x) (hpart x)).symm y
  row_bijective := bijective_orthogonalMate_row hpart
  col_bijective := bijective_orthogonalMate_col htrans hpart

/-- Definitional unfolding of `LatinSquare.orthogonalMateOfTransversals`. -/
lemma orthogonalMateOfTransversals_def {L₁ : LatinSquare α} {c : α → α → α}
    (htrans : ∀ b, L₁.IsTransversal (c b))
    (hpart : ∀ x, Function.Bijective (fun b ↦ c b x)) :
    orthogonalMateOfTransversals htrans hpart =
      ⟨fun x y ↦ (Equiv.ofBijective (fun b ↦ c b x) (hpart x)).symm y,
        bijective_orthogonalMate_row hpart, bijective_orthogonalMate_col htrans hpart⟩ := rfl

/-- Evaluating `orthogonalMateOfTransversals htrans hpart` at `(x, y)` returns the inverse of
`b ↦ c b x` applied to `y`. -/
@[simp, grind =]
lemma orthogonalMateOfTransversals_apply {L₁ : LatinSquare α} {c : α → α → α}
    (htrans : ∀ b, L₁.IsTransversal (c b))
    (hpart : ∀ x, Function.Bijective (fun b ↦ c b x)) (x y : α) :
    orthogonalMateOfTransversals htrans hpart x y =
      (Equiv.ofBijective (fun b ↦ c b x) (hpart x)).symm y := rfl

/-- Evaluating `orthogonalMateOfTransversals` along the `b`-th transversal `(x, c b x)` yields `b`.
-/
theorem orthogonalMateOfTransversals_apply_col {L₁ : LatinSquare α} {c : α → α → α}
    (htrans : ∀ b, L₁.IsTransversal (c b))
    (hpart : ∀ x, Function.Bijective (fun b ↦ c b x)) (b x : α) :
    orthogonalMateOfTransversals htrans hpart x (c b x) = b :=
  (Equiv.ofBijective (fun b' ↦ c b' x) (hpart x)).symm_apply_apply b

/-- Entry characterization of `orthogonalMateOfTransversals`: the `(x, y)`-entry equals `b` if and
only if `c b x = y`. -/
theorem orthogonalMateOfTransversals_apply_eq_iff {L₁ : LatinSquare α} {c : α → α → α}
    (htrans : ∀ b, L₁.IsTransversal (c b))
    (hpart : ∀ x, Function.Bijective (fun b ↦ c b x)) (x y b : α) :
    orthogonalMateOfTransversals htrans hpart x y = b ↔ c b x = y := by
  rw [orthogonalMateOfTransversals_apply, Equiv.symm_apply_eq]
  exact eq_comm

/-- The Latin square `orthogonalMateOfTransversals htrans hpart` is orthogonal to `L₁`. -/
theorem orthogonal_orthogonalMateOfTransversals {L₁ : LatinSquare α} {c : α → α → α}
    (htrans : ∀ b, L₁.IsTransversal (c b))
    (hpart : ∀ x, Function.Bijective (fun b ↦ c b x)) :
    L₁.Orthogonal (orthogonalMateOfTransversals htrans hpart) := by
  rw [orthogonal_iff, Function.bijective_iff_existsUnique]
  rintro ⟨a, b⟩
  obtain ⟨x, hx, huniq⟩ := (htrans b).2.existsUnique a
  refine ⟨(x, c b x), ?_, ?_⟩
  · ext
    · exact hx
    · exact orthogonalMateOfTransversals_apply_col htrans hpart b x
  · rintro ⟨x', y'⟩ hxy'
    obtain ⟨h1, h2⟩ := Prod.mk.inj hxy'
    have hy' : c b x' = y' :=
      (orthogonalMateOfTransversals_apply_eq_iff htrans hpart x' y' b).mp h2
    have hx' : x' = x := huniq x' (by dsimp only; rwa [hy'])
    exact Prod.ext hx' (hx' ▸ hy'.symm)

/-- Transversal-partition characterization of orthogonal mates: a Latin square `L₁` on an arbitrary
carrier `α` admits an orthogonal mate if and only if `α × α` can be partitioned into a
row-bijective `α`-indexed family of transversals of `L₁`. -/
theorem exists_orthogonal_iff_exists_transversal_partition (L₁ : LatinSquare α) :
    (∃ L₂ : LatinSquare α, L₁.Orthogonal L₂) ↔
      ∃ c : α → α → α, (∀ b, L₁.IsTransversal (c b)) ∧ ∀ x, Function.Bijective (fun b ↦ c b x) :=
  ⟨fun ⟨L₂, h⟩ ↦ ⟨fun b x ↦ L₂.ldiv x b, h.isTransversal_ldiv, L₂.ldiv_bijective⟩,
    fun ⟨_, htrans, hpart⟩ ↦
      ⟨orthogonalMateOfTransversals htrans hpart,
        orthogonal_orthogonalMateOfTransversals htrans hpart⟩⟩

end TransversalPartition

/-! ### Even-cyclic and order-`2` obstructions for `LatinSquare` -/

section Obstructions

/-- If the addition Latin square `LatinSquare.add A` of a finite abelian group `A` admits a
transversal, then `∑ a : A, a = 0`. -/
theorem sum_univ_eq_zero_of_hasTransversal_add {A : Type*} [AddCommGroup A] [Fintype A]
    (h : (LatinSquare.add A).HasTransversal) :
    ∑ a : A, a = 0 := by
  obtain ⟨c, hc⟩ := h
  exact sum_univ_eq_zero_of_isLatinTransversal_add hc

/-- Euler--Hall--Paige parity obstruction: for every `k : ℕ`, the cyclic addition Latin square
`LatinSquare.add (ZMod (2 * k + 2))` of positive even order admits no transversal. -/
theorem not_hasTransversal_add_zmod_even (k : ℕ) :
    ¬ (LatinSquare.add (ZMod (2 * k + 2))).HasTransversal :=
  fun h ↦ sum_univ_zmod_even_ne_zero k (sum_univ_eq_zero_of_hasTransversal_add h)

/-- For every `k : ℕ`, the cyclic addition Latin square `LatinSquare.add (ZMod (2 * k + 2))` of
positive even order admits no orthogonal mate. -/
theorem not_exists_orthogonal_add_zmod_even (k : ℕ) :
    ¬ ∃ M : LatinSquare (ZMod (2 * k + 2)),
        (LatinSquare.add (ZMod (2 * k + 2))).Orthogonal M := by
  rintro ⟨M, hM⟩
  exact not_hasTransversal_add_zmod_even k hM.hasTransversal

/-- On any `2`-element carrier `α`, no Latin square admits a transversal. -/
theorem not_hasTransversal_of_card_eq_two {α : Type*} [Fintype α] (hcard : Fintype.card α = 2)
    (L : LatinSquare α) : ¬ L.HasTransversal := by
  rintro ⟨c, hc, hd⟩
  let e : α ≃ Fin 2 := Fintype.equivFinOfCardEq hcard
  have huniv : ∀ z : α, z = e.symm 0 ∨ z = e.symm 1 := by
    intro z
    have hfin : e z = 0 ∨ e z = 1 := by
      rcases e z with ⟨k, hk⟩
      match k with
      | 0 => exact Or.inl rfl
      | 1 => exact Or.inr rfl
      | _ + 2 => omega
    rcases hfin with h0 | h1
    · exact Or.inl (e.eq_symm_apply.mpr h0)
    · exact Or.inr (e.eq_symm_apply.mpr h1)
  have hx : e.symm 0 ≠ e.symm 1 := e.symm.injective.ne (by decide)
  have hcx : c (e.symm 1) ≠ c (e.symm 0) := hc.injective.ne hx.symm
  have hrow : L (e.symm 0) (c (e.symm 1)) ≠ L (e.symm 0) (c (e.symm 0)) :=
    (L.row_injective (e.symm 0)).ne hcx
  have hcol : L (e.symm 1) (c (e.symm 1)) ≠ L (e.symm 0) (c (e.symm 1)) :=
    (L.col_injective (c (e.symm 1))).ne hx.symm
  have hdiag : L (e.symm 1) (c (e.symm 1)) ≠ L (e.symm 0) (c (e.symm 0)) :=
    hd.injective.ne hx.symm
  rcases huniv (L (e.symm 0) (c (e.symm 0))) with h0 | h0 <;>
    rcases huniv (L (e.symm 0) (c (e.symm 1))) with h1 | h1 <;>
    rcases huniv (L (e.symm 1) (c (e.symm 1))) with h2 | h2 <;>
    grind

/-- Euler's order-`2` impossibility theorem: on any `2`-element carrier `α`, no two Latin squares
are orthogonal. -/
theorem not_orthogonal_of_card_eq_two {α : Type*} [Fintype α] (hcard : Fintype.card α = 2)
    (L₁ L₂ : LatinSquare α) : ¬ L₁.Orthogonal L₂ :=
  fun h ↦ not_hasTransversal_of_card_eq_two hcard L₁ h.hasTransversal

end Obstructions

/-! ### Sharp upper bound, MacNeish product, and linear field MOLS -/

section BoundsAndConstructions

/-- Sharp upper bound on mutually orthogonal Latin squares: on a finite carrier `α` with
`|α| ≥ 2` (`[Nontrivial α]`), any finite `ι`-indexed family of mutually orthogonal Latin squares
satisfies `Fintype.card ι + 1 ≤ Fintype.card α`. -/
theorem card_add_one_le_of_areMutuallyOrthogonal {ι α : Type*} [Fintype α] [Nontrivial α]
    [Fintype ι] {L : ι → LatinSquare α} (hL : AreMutuallyOrthogonal L) :
    Fintype.card ι + 1 ≤ Fintype.card α := by
  obtain ⟨e, x₀, hx⟩ := exists_pair_ne α
  let L' : ι → LatinSquare α := fun k ↦
    (L k).isotopicMap (Equiv.refl α) (Equiv.refl α) ((L k).rowEquiv e).symm
  have hrow_e : ∀ k y, L' k e y = y := fun k y ↦ by
    simp only [L', isotopicMap_apply, Equiv.refl_symm, Equiv.refl_apply]
    exact ((L k).rowEquiv e).symm_apply_apply y
  have hne_e : ∀ k, L' k x₀ e ≠ e := by
    intro k hk
    have heq : L' k x₀ e = L' k e e := hk.trans (hrow_e k e).symm
    exact hx.symm ((L' k).col_injective e heq)
  let ψ : Option ι → α
    | none => e
    | some k => L' k x₀ e
  have hψ_inj : Function.Injective ψ := by
    rintro (_ | j) (_ | k) hjk
    · rfl
    · exact (hne_e k hjk.symm).elim
    · exact (hne_e j hjk).elim
    · congr 1
      by_contra hne
      have horth : (L' j).Orthogonal (L' k) :=
        (hL hne).isotopicMap (Equiv.refl α) (Equiv.refl α)
          ((L j).rowEquiv e).symm ((L k).rowEquiv e).symm
      let s : α := L' j x₀ e
      have hs : L' k x₀ e = s := hjk.symm
      have hp : (L' j x₀ e, L' k x₀ e) = (L' j e s, L' k e s) := by
        rw [hs, hrow_e j s, hrow_e k s]
      have hcell : (x₀, e) = (e, s) := horth.injective hp
      exact hx.symm (Prod.ext_iff.mp hcell).1
  have hle : Fintype.card (Option ι) ≤ Fintype.card α := Fintype.card_le_of_injective ψ hψ_inj
  rwa [Fintype.card_option] at hle

/-- MacNeish's Kronecker-product theorem for bundled Latin squares: if `L₁` is orthogonal to `L₂`
on `α` and `M₁` is orthogonal to `M₂` on `β`, then `L₁.prod M₁` is orthogonal to `L₂.prod M₂` on
`α × β`. -/
theorem Orthogonal.prod {α β : Type*} {L₁ L₂ : LatinSquare α} {M₁ M₂ : LatinSquare β}
    (hL : L₁.Orthogonal L₂) (hM : M₁.Orthogonal M₂) :
    (L₁.prod M₁).Orthogonal (L₂.prod M₂) :=
  AreOrthogonalArrays.prod hL hM

/-- MacNeish's product theorem for mutually orthogonal families: taking componentwise direct
products of two `ι`-indexed MOLS families yields an `ι`-indexed MOLS family on `α × β`. -/
theorem AreMutuallyOrthogonal.prod {ι α β : Type*} {L : ι → LatinSquare α} {M : ι → LatinSquare β}
    (hL : AreMutuallyOrthogonal L) (hM : AreMutuallyOrthogonal M) :
    AreMutuallyOrthogonal (fun k ↦ (L k).prod (M k)) :=
  fun _ _ hjk ↦ (hL hjk).prod (hM hjk)

/-- The affine Latin square `(x, y) ↦ a * x + y` over a field `K` associated with a nonzero scalar
`a : Kˣ`. -/
def linearField {K : Type*} [Field K] (a : Kˣ) : LatinSquare K where
  toFun x y := (a : K) * x + y
  row_bijective x := (Equiv.addLeft ((a : K) * x)).bijective
  col_bijective y := (Equiv.addRight y).bijective.comp a.mulLeft_bijective

/-- Definitional unfolding of `LatinSquare.linearField`. -/
lemma linearField_def {K : Type*} [Field K] (a : Kˣ) :
    linearField a =
      ⟨fun x y ↦ (a : K) * x + y,
        fun x ↦ (Equiv.addLeft ((a : K) * x)).bijective,
        fun y ↦ (Equiv.addRight y).bijective.comp a.mulLeft_bijective⟩ := rfl

/-- Evaluating `linearField a` at `(x, y)` returns `(a : K) * x + y`. -/
@[simp, grind =]
lemma linearField_apply {K : Type*} [Field K] (a : Kˣ) (x y : K) :
    linearField a x y = (a : K) * x + y := rfl

/-- Over any field `K`, the affine Latin squares `linearField a` and `linearField b` for distinct
units `a ≠ b` in `Kˣ` are orthogonal. -/
theorem orthogonal_linearField {K : Type*} [Field K] {a b : Kˣ} (hab : a ≠ b) :
    (linearField a).Orthogonal (linearField b) := by
  have hsub : (a : K) - (b : K) ≠ 0 := sub_ne_zero.mpr (Units.ext_iff.not.mp hab)
  let Φ : K × K → K × K := fun p ↦ ((a : K) * p.1 + p.2, (b : K) * p.1 + p.2)
  let Ψ : K × K → K × K := fun q ↦
    (((a : K) - (b : K))⁻¹ * (q.1 - q.2),
      q.1 - (a : K) * (((a : K) - (b : K))⁻¹ * (q.1 - q.2)))
  change Function.Bijective Φ
  refine Function.bijective_iff_has_inverse.mpr ⟨Ψ, fun ⟨x, y⟩ ↦ ?_, fun ⟨u, v⟩ ↦ ?_⟩
  · have h1 : (a : K) * x + y - ((b : K) * x + y) = ((a : K) - (b : K)) * x := by ring
    ext <;> dsimp [Φ, Ψ]
    · rw [h1, inv_mul_cancel_left₀ hsub]
    · rw [h1, inv_mul_cancel_left₀ hsub]
      ring
  · ext <;> dsimp [Φ, Ψ]
    · ring
    · calc
        (b : K) * (((a : K) - (b : K))⁻¹ * (u - v)) +
            (u - (a : K) * (((a : K) - (b : K))⁻¹ * (u - v)))
          = u - ((a : K) - (b : K)) * (((a : K) - (b : K))⁻¹ * (u - v)) := by ring
        _ = u - (u - v) := by rw [mul_inv_cancel_left₀ hsub]
        _ = v := by ring

/-- Over any field `K`, the `Kˣ`-indexed family `linearField : Kˣ → LatinSquare K` is a family of
mutually orthogonal Latin squares. -/
theorem areMutuallyOrthogonal_linearField (K : Type*) [Field K] :
    AreMutuallyOrthogonal (linearField (K := K)) :=
  fun _ _ hab ↦ orthogonal_linearField hab

/-- Over any finite field `K`, the `Kˣ`-indexed linear family `linearField (K := K)` is mutually
orthogonal and has cardinality `Nat.card Kˣ + 1 = Nat.card K`, attaining the MOLS upper bound. -/
theorem areMutuallyOrthogonal_linearField_and_nat_card_eq (K : Type*) [Field K] [Finite K] :
    AreMutuallyOrthogonal (linearField (K := K)) ∧ Nat.card Kˣ + 1 = Nat.card K :=
  ⟨areMutuallyOrthogonal_linearField K, (Nat.card_eq_card_units_add_one K).symm⟩

/-- Over any finite field `K`, there exists a finite `Kˣ`-indexed family of mutually orthogonal
Latin squares on `K` attaining equality `Fintype.card ι + 1 = Fintype.card K` in the MOLS upper
bound (without requiring `[DecidableEq K]`). -/
theorem exists_areMutuallyOrthogonal_card_add_one_eq.{u} (K : Type u) [Field K] [Fintype K] :
    ∃ (ι : Type u) (_ : Fintype ι) (L : ι → LatinSquare K),
      AreMutuallyOrthogonal L ∧ Fintype.card ι + 1 = Fintype.card K := by
  classical
  exact ⟨Kˣ, inferInstance, linearField, areMutuallyOrthogonal_linearField K,
    (Fintype.card_eq_card_units_add_one K).symm⟩

end BoundsAndConstructions

/-! ### Non-vacuity and separation witnesses on `[Nontrivial]` carriers -/

section Witnesses

/-- Positive and negative witnesses for `IsTransversal` on the nontrivial carrier `ZMod 3`. -/
theorem exists_isTransversal_and_not_zmodThree :
    (∃ c : ZMod 3 → ZMod 3, (LatinSquare.add (ZMod 3)).IsTransversal c) ∧
      ∃ c : ZMod 3 → ZMod 3, ¬ (LatinSquare.add (ZMod 3)).IsTransversal c := by
  have h12 : (Units.mk0 (1 : ZMod 3) (by decide)) ≠ Units.mk0 2 (by decide) := by
    intro h
    have hv : (1 : ZMod 3) = 2 := congrArg Units.val h
    revert hv
    decide
  have horth : (linearField (Units.mk0 (1 : ZMod 3) (by decide))).Orthogonal
      (linearField (Units.mk0 2 (by decide))) := orthogonal_linearField h12
  have heq : linearField (Units.mk0 (1 : ZMod 3) (by decide)) = LatinSquare.add (ZMod 3) := by
    ext x y
    simp
  rw [heq] at horth
  refine ⟨horth.hasTransversal, ⟨fun _ ↦ 0, fun h ↦ ?_⟩⟩
  have h01 : (0 : ZMod 3) = 1 := h.1.injective rfl
  revert h01
  decide

/-- Positive (`ZMod 3`) and negative (`ZMod 2`) nontrivial witnesses for `HasTransversal`. -/
theorem hasTransversal_add_zmodThree_and_not_zmodTwo :
    (LatinSquare.add (ZMod 3)).HasTransversal ∧ ¬ (LatinSquare.add (ZMod 2)).HasTransversal :=
  ⟨exists_isTransversal_and_not_zmodThree.1, not_hasTransversal_add_zmod_even 0⟩

/-- Positive and negative witnesses for `Orthogonal` on the nontrivial carrier `ZMod 3`. -/
theorem exists_orthogonal_and_not_zmodThree :
    (∃ L₁ L₂ : LatinSquare (ZMod 3), L₁.Orthogonal L₂) ∧
      ∃ L₁ L₂ : LatinSquare (ZMod 3), ¬ L₁.Orthogonal L₂ := by
  have h12 : (Units.mk0 (1 : ZMod 3) (by decide)) ≠ Units.mk0 2 (by decide) := by
    intro h
    have hv : (1 : ZMod 3) = 2 := congrArg Units.val h
    revert hv
    decide
  exact ⟨⟨linearField (Units.mk0 1 (by decide)), linearField (Units.mk0 2 (by decide)),
      orthogonal_linearField h12⟩,
    ⟨LatinSquare.add (ZMod 3), LatinSquare.add (ZMod 3),
      not_orthogonal_self (LatinSquare.add (ZMod 3))⟩⟩

/-- Positive and negative witnesses for `AreMutuallyOrthogonal` indexed by `Fin 2` on `ZMod 3`. -/
theorem exists_areMutuallyOrthogonal_and_not_zmodThree :
    (∃ L : Fin 2 → LatinSquare (ZMod 3), AreMutuallyOrthogonal L) ∧
      ∃ L : Fin 2 → LatinSquare (ZMod 3), ¬ AreMutuallyOrthogonal L := by
  let u : Fin 2 → (ZMod 3)ˣ := ![Units.mk0 1 (by decide), Units.mk0 2 (by decide)]
  have hu : Function.Injective u := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · exfalso
      have hv : (1 : ZMod 3) = 2 := congrArg Units.val hij
      revert hv
      decide
    · exfalso
      have hv : (2 : ZMod 3) = 1 := congrArg Units.val hij
      revert hv
      decide
    · rfl
  refine ⟨⟨fun i ↦ linearField (u i), fun i j hij ↦ orthogonal_linearField (hu.ne hij)⟩,
    ⟨fun _ ↦ LatinSquare.add (ZMod 3), fun h ↦
      not_orthogonal_self (LatinSquare.add (ZMod 3)) (h (by decide : (0 : Fin 2) ≠ 1))⟩⟩

end Witnesses

end LatinSquare

/-- Positive and negative witnesses for `IsLatinTransversal` on the nontrivial carrier `ZMod 3`. -/
theorem exists_isLatinTransversal_and_not_zmodThree :
    (∃ c : ZMod 3 → ZMod 3, IsLatinTransversal (· + ·) c) ∧
      ∃ c : ZMod 3 → ZMod 3, ¬ IsLatinTransversal (· + ·) c :=
  LatinSquare.exists_isTransversal_and_not_zmodThree

/-- Positive and negative witnesses for `AreOrthogonalArrays` on the nontrivial carrier `ZMod 3`. -/
theorem exists_areOrthogonalArrays_and_not_zmodThree :
    (∃ L₁ L₂ : ZMod 3 → ZMod 3 → ZMod 3, AreOrthogonalArrays L₁ L₂) ∧
      ∃ L₁ L₂ : ZMod 3 → ZMod 3 → ZMod 3, ¬ AreOrthogonalArrays L₁ L₂ := by
  obtain ⟨⟨L₁, L₂, hpos⟩, ⟨M₁, M₂, hneg⟩⟩ := LatinSquare.exists_orthogonal_and_not_zmodThree
  exact ⟨⟨L₁, L₂, hpos⟩, ⟨M₁, M₂, hneg⟩⟩
