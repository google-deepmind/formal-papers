/-
Copyright (c) 2026 Google LLC. Apache-2.0 license.
-/
module

public import PaperLib.LinearAlgebra.ExteriorAlgebra.HodgeStar.Algebra

import TauCeti.LinearAlgebra.ExteriorAlgebra.Contraction

/-!
# Crossing Signs, Exterior Basis Change by Transition Minors, and the Left Interior Product

For a linearly ordered index type `ι`, a commutative ring `R`, an `R`-module `M`, and a bilinear
form `B : LinearMap.BilinForm R M`, this module develops, under standard Lean axioms, the
combinatorial sign calculus of exterior basis wedges, basis-change expansion by transition minors,
orthonormality permanence for the graded bilinear extension `B.exteriorAlgebra`, and the adjoint
left interior product `B.leftInteriorProduct`:

1. **Disjoint-set crossing count and crossing sign**: counts inversions `(s, t) ∈ S ×ˢ T` with
   `t < s`, defines `Finset.crossSign S T = (-1) ^ Finset.crossCount S T` and the iterated list
   crossing sign `Finset.listCrossSign`, and proves empty, singleton, disjoint-union, swap, and
   shuffle-permutation sign identities.
2. **Wedge products of exterior basis elements and multilinear expansion**: computes
   `b.ExteriorAlgebra S * b.ExteriorAlgebra T` via `Finset.crossSign` and expands ordered wedge
   products of homogeneous sums over pairwise disjoint ground sets.
3. **Transition minors, Gram determinants, and orthonormality permanence**: expands
   `f.ExteriorAlgebra S` in another basis `e.ExteriorAlgebra T` by minor determinants, proves the
   Gram determinant pairing formula, orthonormality permanence from `M` to `ExteriorAlgebra R M`,
   coordinate extraction, and transition-minor pairings.
4. **Left interior product**: for finite free `M` with symmetric bijective `B`, constructs the
   unique bilinear map `B.leftInteriorProduct hB hBsymm` adjoint to right exterior multiplication,
   and proves orthonormal basis expansion, sub-degree vanishing, homogeneous degree lowering,
   left-action composition, unit law, same-basis and cross-basis contraction formulas, same-degree
   scalar contraction, and concrete rank-two witnesses on `Fin 2 → ℤ`.

## Main definitions

- `Finset.crossCount`, `Finset.crossSign`, `Finset.listCrossSign`: inversion count, crossing sign,
  and iterated list crossing sign for finite subsets of a linearly ordered index type.
- `LinearMap.BilinForm.leftInteriorProduct`: the `R`-bilinear left interior product on
  `ExteriorAlgebra R M` adjoint to right wedge multiplication under `B.exteriorAlgebra`.

## Main results

- `Finset.crossCount_add_swap`, `Finset.crossSign_swap`, `Finset.crossSign_eq_permOfDisjoint_sign`:
  complementary inversion count, swap law, and identification with Mathlib's shuffle sign.
- `Module.Basis.exteriorAlgebra_mul_exteriorAlgebra`,
  `Module.Basis.prod_map_exteriorAlgebra_of_pairwise_disjoint`,
  `Module.Basis.prod_ofFn_sum_exteriorAlgebra_powersetCard`: basis wedge product law and
  multilinear expansion over pairwise disjoint ground sets.
- `Module.Basis.exteriorAlgebra_eq_sum_det_submatrix_powersetCard`,
  `Module.Basis.exteriorAlgebra_eq_sum_det_submatrix`,
  `Module.Basis.exteriorAlgebra_eq_sum_det_submatrix_of_eq`: exterior basis change by transition
  minors.
- `LinearMap.BilinForm.exteriorAlgebra_basis_basis`,
  `LinearMap.BilinForm.exteriorAlgebra_basis_of_orthonormal`,
  `LinearMap.BilinForm.exteriorAlgebra_basis_repr_of_orthonormal`,
  `LinearMap.BilinForm.eq_sum_exteriorAlgebra_basis_of_orthonormal`,
  `LinearMap.BilinForm.exteriorAlgebra_basis_eq_det_submatrix`: Gram determinant pairing,
  orthonormality permanence, coordinate extraction, and transition-minor pairing.
- `LinearMap.BilinForm.exteriorAlgebra_leftInteriorProduct`,
  `LinearMap.BilinForm.existsUnique_leftInteriorProduct`,
  `LinearMap.BilinForm.leftInteriorProduct_eq_sum_of_orthonormal`,
  `LinearMap.BilinForm.leftInteriorProduct_eq_zero_of_lt`,
  `LinearMap.BilinForm.leftInteriorProduct_mem_exteriorPower`,
  `LinearMap.BilinForm.leftInteriorProduct_leftInteriorProduct`,
  `LinearMap.BilinForm.leftInteriorProduct_one`,
  `LinearMap.BilinForm.leftInteriorProduct_basis_basis`,
  `LinearMap.BilinForm.leftInteriorProduct_basis_basis_other`,
  `LinearMap.BilinForm.leftInteriorProduct_basis_eq_smul_one_of_card_eq`: characterization,
  degree-lowering, left-action, and basis contraction laws for the left interior product.

## References

- N. Bourbaki, *Algebra. I. Chapters 1–3*, Springer-Verlag, Berlin, 1998, ISBN `3-540-64243-9`.
- M. Marcus, *Finite Dimensional Multilinear Algebra, Part I*, Pure and Applied Mathematics 23,
  Marcel Dekker, New York, 1973, ISBN `0-8247-6077-8`.
- J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Graduate Texts in Mathematics 218,
  Springer, New York, 2012, `doi:10.1007/978-1-4419-9982-5`.
- Companion blueprint:.
* Denys Bulavka, Martin Tancer, Mykhaylo Tyomkyn, *Weak Saturation of Multipartite Hypergraphs*,
  arXiv:2109.03703 (2021) (source licensed under CC BY 4.0).

## Tags

exterior algebra, crossing sign, transition minors, Gram determinant, interior product, contraction
-/

public section

/-! ### 1. Disjoint-Set Crossing Count and Crossing Sign -/

namespace Finset

section CrossSign

variable {ι : Type*} [LinearOrder ι]

/-- **Crossing count** between two finite subsets `S, T` of a linearly ordered type `ι`: the number
of inverted pairs `(s, t) ∈ S ×ˢ T` with `t < s`. -/
@[expose] def crossCount (S T : Finset ι) : ℕ :=
  ((S ×ˢ T).filter fun p ↦ p.2 < p.1).card

/-- Definitional unfolding of `Finset.crossCount`. -/
theorem crossCount_def (S T : Finset ι) :
    crossCount S T = ((S ×ˢ T).filter fun p ↦ p.2 < p.1).card := rfl

/-- **Crossing sign** between two finite subsets `S, T` of a linearly ordered type `ι`:
`(-1 : ℤˣ) ^ crossCount S T`. -/
@[expose] def crossSign (S T : Finset ι) : ℤˣ :=
  (-1 : ℤˣ) ^ crossCount S T

/-- Definitional unfolding of `Finset.crossSign`. -/
theorem crossSign_def (S T : Finset ι) :
    crossSign S T = (-1 : ℤˣ) ^ crossCount S T := rfl

/-- Crossing count with the empty set on the left is `0`. -/
@[simp, grind =]
theorem crossCount_empty_left (T : Finset ι) : crossCount ∅ T = 0 := by
  simp [crossCount_def]

/-- Crossing count with the empty set on the right is `0`. -/
@[simp, grind =]
theorem crossCount_empty_right (S : Finset ι) : crossCount S ∅ = 0 := by
  simp [crossCount_def]

/-- Crossing count of a singleton `{i}` against `T` counts elements of `T` strictly below `i`. -/
@[simp, grind =]
theorem crossCount_singleton_left (i : ι) (T : Finset ι) :
    crossCount {i} T = (T.filter (· < i)).card := by
  rw [crossCount_def]
  refine Finset.card_bij (fun p _ ↦ p.2) (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ h ↦ ?_) (fun t ht ↦ ?_)
  · simp only [mem_filter, mem_product, mem_singleton] at hp ⊢
    exact ⟨hp.1.2, hp.1.1 ▸ hp.2⟩
  · simp only [mem_filter, mem_product, mem_singleton] at hp₁ hp₂
    exact Prod.ext (hp₁.1.1.trans hp₂.1.1.symm) h
  · simp only [mem_filter] at ht
    exact ⟨(i, t), by simp [ht.1, ht.2], rfl⟩

/-- Crossing count of `S` against a singleton `{j}` counts elements of `S` strictly above `j`. -/
@[simp, grind =]
theorem crossCount_singleton_right (S : Finset ι) (j : ι) :
    crossCount S {j} = (S.filter (j < ·)).card := by
  rw [crossCount_def]
  refine Finset.card_bij (fun p _ ↦ p.1) (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ h ↦ ?_) (fun s hs ↦ ?_)
  · simp only [mem_filter, mem_product, mem_singleton] at hp ⊢
    exact ⟨hp.1.1, hp.1.2 ▸ hp.2⟩
  · simp only [mem_filter, mem_product, mem_singleton] at hp₁ hp₂
    exact Prod.ext h (hp₁.1.2.trans hp₂.1.2.symm)
  · simp only [mem_filter] at hs
    exact ⟨(s, j), by simp [hs.1, hs.2], rfl⟩

/-- Crossing count is additive under disjoint union in the left argument. -/
theorem crossCount_union_left {S₁ S₂ : Finset ι} (h : Disjoint S₁ S₂) (T : Finset ι) :
    crossCount (S₁ ∪ S₂) T = crossCount S₁ T + crossCount S₂ T := by
  classical
  simp only [crossCount_def, union_product, filter_union]
  refine card_union_of_disjoint ?_
  rw [Finset.disjoint_left]
  intro p hp₁ hp₂
  exact Finset.disjoint_left.mp h (mem_product.mp (mem_filter.mp hp₁).1).1
    (mem_product.mp (mem_filter.mp hp₂).1).1

/-- Crossing count is additive under disjoint union in the right argument. -/
theorem crossCount_union_right (S : Finset ι) {T₁ T₂ : Finset ι} (h : Disjoint T₁ T₂) :
    crossCount S (T₁ ∪ T₂) = crossCount S T₁ + crossCount S T₂ := by
  classical
  simp only [crossCount_def, product_union, filter_union]
  refine card_union_of_disjoint ?_
  rw [Finset.disjoint_left]
  intro p hp₁ hp₂
  exact Finset.disjoint_left.mp h (mem_product.mp (mem_filter.mp hp₁).1).2
    (mem_product.mp (mem_filter.mp hp₂).1).2

/-- **Complementary inversion sum for disjoint sets**: if `Disjoint S T`, then
`crossCount S T + crossCount T S = S.card * T.card`. -/
theorem crossCount_add_swap {S T : Finset ι} (h : Disjoint S T) :
    crossCount S T + crossCount T S = S.card * T.card := by
  classical
  have hswap : crossCount T S = ((S ×ˢ T).filter fun p ↦ p.1 < p.2).card := by
    rw [crossCount_def]
    refine Finset.card_bij (fun p _ ↦ p.swap) (fun p hp ↦ ?_)
      (fun _ _ _ _ h' ↦ Prod.swap_injective h') (fun p hp ↦ ?_)
    · simp only [mem_filter, mem_product, Prod.fst_swap, Prod.snd_swap] at hp ⊢
      exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
    · simp only [mem_filter, mem_product] at hp
      exact ⟨p.swap, by simp [hp.1.1, hp.1.2, hp.2], Prod.swap_swap p⟩
  rw [crossCount_def, hswap, ← card_union_of_disjoint]
  · have hunion : ((S ×ˢ T).filter fun p ↦ p.2 < p.1) ∪ ((S ×ˢ T).filter fun p ↦ p.1 < p.2) =
        S ×ˢ T := by
      ext p
      simp only [mem_union, mem_filter, mem_product]
      constructor
      · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
      · intro hp
        rcases lt_trichotomy p.2 p.1 with hlt | heq | hgt
        · exact Or.inl ⟨hp, hlt⟩
        · exact (Finset.disjoint_left.mp h hp.1 (heq ▸ hp.2)).elim
        · exact Or.inr ⟨hp, hgt⟩
    rw [hunion, card_product]
  · rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    exact (lt_asymm (mem_filter.mp hp₁).2 (mem_filter.mp hp₂).2).elim

/-- Crossing sign with the empty set on the left is `1`. -/
@[simp, grind =]
theorem crossSign_empty_left (T : Finset ι) : crossSign ∅ T = 1 := by
  simp [crossSign_def]

/-- Crossing sign with the empty set on the right is `1`. -/
@[simp, grind =]
theorem crossSign_empty_right (S : Finset ι) : crossSign S ∅ = 1 := by
  simp [crossSign_def]

/-- Crossing sign of a singleton `{i}` against `T` equals `(-1 : ℤˣ) ^ (T.filter (· < i)).card`. -/
@[simp, grind =]
theorem crossSign_singleton_left (i : ι) (T : Finset ι) :
    crossSign {i} T = (-1 : ℤˣ) ^ (T.filter (· < i)).card := by
  rw [crossSign_def, crossCount_singleton_left]

/-- Crossing sign of `S` against a singleton `{j}` equals `(-1 : ℤˣ) ^ (S.filter (j < ·)).card`. -/
@[simp, grind =]
theorem crossSign_singleton_right (S : Finset ι) (j : ι) :
    crossSign S {j} = (-1 : ℤˣ) ^ (S.filter (j < ·)).card := by
  rw [crossSign_def, crossCount_singleton_right]

/-- Crossing sign is multiplicative under disjoint union in the left argument. -/
theorem crossSign_union_left {S₁ S₂ : Finset ι} (h : Disjoint S₁ S₂) (T : Finset ι) :
    crossSign (S₁ ∪ S₂) T = crossSign S₁ T * crossSign S₂ T := by
  rw [crossSign_def, crossCount_union_left h, pow_add, crossSign_def, crossSign_def]

/-- Crossing sign is multiplicative under disjoint union in the right argument. -/
theorem crossSign_union_right (S : Finset ι) {T₁ T₂ : Finset ι} (h : Disjoint T₁ T₂) :
    crossSign S (T₁ ∪ T₂) = crossSign S T₁ * crossSign S T₂ := by
  rw [crossSign_def, crossCount_union_right S h, pow_add, crossSign_def, crossSign_def]

/-- **Swap law for crossing signs of disjoint sets**:
`crossSign T S = (-1 : ℤˣ) ^ (S.card * T.card) * crossSign S T`. -/
theorem crossSign_swap {S T : Finset ι} (h : Disjoint S T) :
    crossSign T S = (-1 : ℤˣ) ^ (S.card * T.card) * crossSign S T := by
  have hmul : crossSign S T * crossSign T S = (-1 : ℤˣ) ^ (S.card * T.card) := by
    rw [crossSign_def, crossSign_def, ← pow_add, crossCount_add_swap h]
  calc
    crossSign T S = crossSign S T * (crossSign S T * crossSign T S) := by
      rw [← mul_assoc, Int.units_mul_self, one_mul]
    _ = (-1 : ℤˣ) ^ (S.card * T.card) * crossSign S T := by
      rw [hmul, mul_comm]

/-- **Iterated crossing sign** of a list of finite sets, giving the sign incurred when sorting the
concatenation of their increasing enumerations. -/
@[expose] def listCrossSign : List (Finset ι) → ℤˣ
  | [] => 1
  | S :: L => crossSign S (L.foldr (· ∪ ·) ∅) * listCrossSign L

/-- Definitional unfolding of `Finset.listCrossSign` on `[]`. -/
@[simp, grind =]
theorem listCrossSign_nil : listCrossSign ([] : List (Finset ι)) = 1 := rfl

/-- Definitional unfolding of `Finset.listCrossSign` on `S :: L`. -/
@[simp, grind =]
theorem listCrossSign_cons (S : Finset ι) (L : List (Finset ι)) :
    listCrossSign (S :: L) = crossSign S (L.foldr (· ∪ ·) ∅) * listCrossSign L := rfl

/-- Concrete `Fin 2` crossing-sign separation witness: `crossSign {1} {0} = -1 ≠ 1 =
crossSign {0} {1}`. -/
theorem crossSign_finTwo_witness :
    crossSign ({1} : Finset (Fin 2)) {0} = -1 ∧
      crossSign ({0} : Finset (Fin 2)) {1} = 1 ∧
      crossSign ({1} : Finset (Fin 2)) {0} ≠ crossSign ({0} : Finset (Fin 2)) {1} := by
  decide

end CrossSign

end Finset

/-! ### 2. Wedge Product of Exterior Basis Elements and Multilinear Expansion -/

namespace Module.Basis

section BasisWedge

variable {ι R M : Type*} [LinearOrder ι] [CommRing R] [AddCommGroup M] [Module R M]

/-- The exterior-algebra basis element indexed by `∅` is the algebra unit `1`. -/
theorem exteriorAlgebra_empty (b : Module.Basis ι R M) :
    b.ExteriorAlgebra ∅ = 1 := by
  simp [b.exteriorAlgebra_eq_prod_map_sort]

/-- Every exterior-algebra basis element `b.ExteriorAlgebra S` is homogeneous of degree `S.card`. -/
theorem exteriorAlgebra_mem_exteriorPower (b : Module.Basis ι R M) (S : Finset ι) :
    b.ExteriorAlgebra S ∈ ⋀[R]^S.card M := by
  rw [ExteriorAlgebra.basis_apply]
  exact ExteriorAlgebra.ιMulti_range R _ ⟨_, rfl⟩

/-- **Wedge product of exterior basis elements**: for any linearly ordered basis `b` of `M` and
subsets `S, T : Finset ι`, `b.ExteriorAlgebra S * b.ExteriorAlgebra T` equals
`(Finset.crossSign S T : ℤ) • b.ExteriorAlgebra (S ∪ T)` when `Disjoint S T` and `0` otherwise. -/
theorem exteriorAlgebra_mul_exteriorAlgebra (b : Module.Basis ι R M) (S T : Finset ι) :
    b.ExteriorAlgebra S * b.ExteriorAlgebra T =
      if Disjoint S T then (Finset.crossSign S T : ℤ) • b.ExteriorAlgebra (S ∪ T) else 0 := by
  classical
  induction hcard : S.card using Nat.strong_induction_on generalizing S with
  | ind n ih =>
    rcases S.eq_empty_or_nonempty with rfl | hS
    · simp [exteriorAlgebra_empty]
    · let a : ι := S.min' hS
      let S' : Finset ι := S.erase a
      have haS : a ∈ S := Finset.min'_mem S hS
      have hS_eq : insert a S' = S := Finset.insert_erase haS
      have haS' : a ∉ S' := Finset.notMem_erase a S
      have hlt : ∀ x ∈ S', a < x := fun x hx ↦
        lt_of_le_of_ne (Finset.min'_le S x (Finset.mem_of_mem_erase hx))
          (Ne.symm (Finset.ne_of_mem_erase hx))
      have hcard' : S'.card < n := by
        rw [← hcard]
        exact Finset.card_erase_lt_of_mem haS
      have hS_decomp : b.ExteriorAlgebra S = ExteriorAlgebra.ι R (b a) * b.ExteriorAlgebra S' := by
        rw [TauCeti.ExteriorAlgebra.ι_mul_basis, ite_eq_right haS', hS_eq,
          TauCeti.ExteriorAlgebra.basisEraseSign_eq_neg_one_pow_card_filter_lt]
        have hfilt : S.filter (fun j ↦ j < a) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro x hx
          exact not_lt.mpr (Finset.min'_le S x hx)
        rw [hfilt, Finset.card_empty, pow_zero, one_smul]
      rw [hS_decomp, mul_assoc, ih S'.card hcard' S' rfl]
      by_cases hdisj : Disjoint S T
      · have hdisj' : Disjoint S' T := hdisj.mono_left (Finset.erase_subset a S)
        have haT : a ∉ T := Finset.disjoint_left.mp hdisj haS
        have haU : a ∉ S' ∪ T := by simp [haS', haT]
        rw [ite_eq_left hdisj, ite_eq_left hdisj', mul_smul_comm,
          TauCeti.ExteriorAlgebra.ι_mul_basis, ite_eq_right haU,
          TauCeti.ExteriorAlgebra.basisEraseSign_eq_neg_one_pow_card_filter_lt,
          Units.smul_def, smul_smul]
        have hfilt : (insert a (S' ∪ T)).filter (fun j ↦ j < a) = T.filter (fun j ↦ j < a) := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_union]
          constructor
          · rintro ⟨rfl | hxS' | hxT, hxa⟩
            · exact (lt_irrefl a hxa).elim
            · exact (lt_asymm (hlt x hxS') hxa).elim
            · exact ⟨hxT, hxa⟩
          · exact fun ⟨hxT, hxa⟩ ↦ ⟨Or.inr (Or.inr hxT), hxa⟩
        have hU_eq : insert a (S' ∪ T) = S ∪ T := by
          rw [← Finset.insert_union, hS_eq]
        have hsign : Finset.crossSign S T =
            Finset.crossSign {a} T * Finset.crossSign S' T := by
          have hdisj_aS' : Disjoint ({a} : Finset ι) S' := by simp [haS']
          rw [← hS_eq, Finset.insert_eq, Finset.crossSign_union_left hdisj_aS']
        rw [hfilt, hU_eq, hsign, Units.val_mul, mul_comm (Finset.crossSign S' T : ℤ),
          Finset.crossSign_singleton_left]
      · rw [ite_eq_right hdisj]
        by_cases hdisj' : Disjoint S' T
        · have haT : a ∈ T := by
            by_contra haT
            apply hdisj
            rw [← hS_eq, Finset.disjoint_insert_left]
            exact ⟨haT, hdisj'⟩
          rw [ite_eq_left hdisj', mul_smul_comm, TauCeti.ExteriorAlgebra.ι_mul_basis,
            ite_eq_left (Finset.mem_union_right S' haT), smul_zero]
        · rw [ite_eq_right hdisj', mul_zero]

/-- Specialization of `exteriorAlgebra_mul_exteriorAlgebra` to disjoint index sets `S` and `T`. -/
theorem exteriorAlgebra_mul_exteriorAlgebra_of_disjoint (b : Module.Basis ι R M)
    {S T : Finset ι} (h : Disjoint S T) :
    b.ExteriorAlgebra S * b.ExteriorAlgebra T =
      (Finset.crossSign S T : ℤ) • b.ExteriorAlgebra (S ∪ T) := by
  rw [b.exteriorAlgebra_mul_exteriorAlgebra, ite_eq_left h]

/-- Specialization of `exteriorAlgebra_mul_exteriorAlgebra` to intersecting sets `S` and `T`. -/
theorem exteriorAlgebra_mul_exteriorAlgebra_of_not_disjoint (b : Module.Basis ι R M)
    {S T : Finset ι} (h : ¬ Disjoint S T) :
    b.ExteriorAlgebra S * b.ExteriorAlgebra T = 0 := by
  rw [b.exteriorAlgebra_mul_exteriorAlgebra, ite_eq_right h]

/-- **Product of a pairwise disjoint list of exterior basis elements**:
`(L.map b.ExteriorAlgebra).prod` equals
`(Finset.listCrossSign L : ℤ) • b.ExteriorAlgebra (L.foldr (· ∪ ·) ∅)`. -/
theorem prod_map_exteriorAlgebra_of_pairwise_disjoint (b : Module.Basis ι R M)
    (L : List (Finset ι)) (hL : L.Pairwise Disjoint) :
    (L.map b.ExteriorAlgebra).prod =
      (Finset.listCrossSign L : ℤ) • b.ExteriorAlgebra (L.foldr (· ∪ ·) ∅) := by
  induction L with
  | nil => simp [exteriorAlgebra_empty]
  | cons S L ih =>
    rw [List.pairwise_cons] at hL
    have hdisj : Disjoint S (L.foldr (· ∪ ·) ∅) := by
      have hS := hL.1
      clear ih hL
      induction L with
      | nil => simp
      | cons T L' ih' =>
        simp only [List.foldr_cons, Finset.disjoint_union_right]
        exact ⟨hS T (by simp), ih' (fun U hU ↦ hS U (by simp [hU]))⟩
    simp only [List.map_cons, List.prod_cons, ih hL.2, mul_smul_comm,
      b.exteriorAlgebra_mul_exteriorAlgebra_of_disjoint hdisj, smul_smul,
      Finset.listCrossSign_cons, Units.val_mul, List.foldr_cons, mul_comm]

private lemma list_ofFn_foldr_union_eq_biUnion {α : Type*} [DecidableEq α] :
    ∀ {ℓ : ℕ} (S : Fin ℓ → Finset α),
      (List.ofFn S).foldr (· ∪ ·) ∅ = Finset.univ.biUnion S
  | 0, S => by simp
  | ℓ + 1, S => by
    rw [List.ofFn_succ, List.foldr_cons,
      list_ofFn_foldr_union_eq_biUnion (fun i : Fin ℓ ↦ S i.succ)]
    ext x
    simp [Fin.exists_fin_succ]

private lemma prod_ofFn_sum {A α : Type*} [Semiring A] :
    ∀ {ℓ : ℕ} (F : Fin ℓ → Finset α) (g : Fin ℓ → α → A),
      (List.ofFn fun i ↦ ∑ x ∈ F i, g i x).prod =
        ∑ f ∈ Fintype.piFinset F, (List.ofFn fun i ↦ g i (f i)).prod
  | 0, F, g => by
    have huniv : Fintype.piFinset F = {Fin.elim0} := by
      ext f
      simp only [Fintype.mem_piFinset, Finset.mem_singleton]
      exact ⟨fun _ ↦ Subsingleton.elim _ _, fun _ i ↦ Fin.elim0 i⟩
    rw [huniv]
    simp
  | ℓ + 1, F, g => by
    rw [List.ofFn_succ, List.prod_cons, prod_ofFn_sum (fun i ↦ F i.succ) (fun i ↦ g i.succ),
      Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_product']
    refine Finset.sum_bij (fun p _ ↦ Fin.cons p.1 p.2) (fun p hp ↦ ?_) (fun p₁ _ p₂ _ h ↦ ?_)
      (fun f hf ↦ ?_) (fun p _ ↦ ?_)
    · simp only [Finset.mem_product, Fintype.mem_piFinset] at hp ⊢
      intro i
      refine Fin.cases hp.1 (fun j ↦ hp.2 j) i
    · refine Prod.ext ?_ ?_
      · simpa using congrFun h 0
      · ext j
        simpa using congrFun h j.succ
    · refine ⟨(f 0, fun j ↦ f j.succ), ?_, ?_⟩
      · simp only [Finset.mem_product, Fintype.mem_piFinset] at hf ⊢
        exact ⟨hf 0, fun j ↦ hf j.succ⟩
      · ext i
        refine Fin.cases rfl (fun _ ↦ rfl) i
    · rw [List.ofFn_succ, List.prod_cons]
      simp

private lemma prod_ofFn_smul {A : Type*} [Semiring A] [Algebra R A] :
    ∀ {ℓ : ℕ} (c : Fin ℓ → R) (x : Fin ℓ → A),
      (List.ofFn fun i ↦ c i • x i).prod = (∏ i : Fin ℓ, c i) • (List.ofFn x).prod
  | 0, c, x => by simp
  | ℓ + 1, c, x => by
    rw [List.ofFn_succ, List.prod_cons, prod_ofFn_smul, Fin.prod_univ_succ,
      List.ofFn_succ, List.prod_cons, smul_mul_smul_comm]

/-- **Multilinear wedge expansion over pairwise disjoint ground sets**: given pairwise disjoint
ground sets `M_sets : Fin ℓ → Finset ι`, sizes `s : Fin ℓ → ℕ`, and coefficients
`c : ∀ i, Finset ι → R`, the ordered exterior product of the homogeneous sums
`∑ S ∈ (M_sets i).powersetCard (s i), c i S • b.ExteriorAlgebra S` expands over
`Fintype.piFinset (fun i ↦ (M_sets i).powersetCard (s i))` with explicit signs
`Finset.listCrossSign (List.ofFn S)`. -/
theorem prod_ofFn_sum_exteriorAlgebra_powersetCard (b : Module.Basis ι R M)
    {ℓ : ℕ} (M_sets : Fin ℓ → Finset ι) (hM : Pairwise (Function.onFun Disjoint M_sets))
    (s : Fin ℓ → ℕ) (c : Fin ℓ → Finset ι → R) :
    (List.ofFn fun i : Fin ℓ ↦
        ∑ S ∈ (M_sets i).powersetCard (s i), c i S • b.ExteriorAlgebra S).prod =
      ∑ S ∈ Fintype.piFinset (fun i : Fin ℓ ↦ (M_sets i).powersetCard (s i)),
        ((Finset.listCrossSign (List.ofFn S) : ℤ) • (∏ i : Fin ℓ, c i (S i))) •
          b.ExteriorAlgebra (Finset.univ.biUnion S) := by
  classical
  rw [prod_ofFn_sum]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  rw [prod_ofFn_smul]
  have hpair : (List.ofFn S).Pairwise Disjoint := by
    rw [List.pairwise_ofFn]
    intro i j hij
    have hSi : S i ⊆ M_sets i := (Finset.mem_powersetCard.mp (Fintype.mem_piFinset.mp hS i)).1
    have hSj : S j ⊆ M_sets j := (Finset.mem_powersetCard.mp (Fintype.mem_piFinset.mp hS j)).1
    exact (hM hij.ne).mono hSi hSj
  have hmap : (List.ofFn fun i ↦ b.ExteriorAlgebra (S i)) =
      (List.ofFn S).map b.ExteriorAlgebra := by
    rw [List.map_ofFn]
    rfl
  rw [hmap, b.prod_map_exteriorAlgebra_of_pairwise_disjoint (List.ofFn S) hpair,
    list_ofFn_foldr_union_eq_biUnion, smul_comm, smul_assoc]

end BasisWedge

end Module.Basis

namespace Finset

section PermOfDisjoint

variable {ι : Type*} [LinearOrder ι]

/-- **Identification of `Finset.crossSign` with Mathlib's disjoint-union shuffle sign**:
for any disjoint fixed-cardinality subsets `s, t` of a linearly ordered type `ι`,
`Finset.crossSign s.val t.val = (Set.powersetCard.permOfDisjoint h).sign`. -/
theorem crossSign_eq_permOfDisjoint_sign {m n : ℕ}
    {s : Set.powersetCard ι m} {t : Set.powersetCard ι n} (h : Disjoint s.val t.val) :
    crossSign s.val t.val = (Set.powersetCard.permOfDisjoint h).sign := by
  let b : Module.Basis ι ℤ (ι →₀ ℤ) := Finsupp.basisSingleOne
  have h1 := b.exteriorAlgebra_mul_exteriorAlgebra_of_disjoint h
  have h2 := ExteriorAlgebra.basis_mul_of_disjoint b s t h
  have hval : (Set.powersetCard.disjUnion h).val = s.val ∪ t.val :=
    Finset.disjUnion_eq_union s.val t.val h
  rw [hval, Units.smul_def] at h2
  have heq := congrArg (fun x ↦ b.ExteriorAlgebra.repr x (s.val ∪ t.val)) (h1.symm.trans h2)
  simp only [map_zsmul, Module.Basis.repr_self, smul_apply, Finsupp.single_eq_same,
    smul_eq_mul, mul_one] at heq
  exact Units.ext heq

end PermOfDisjoint

end Finset

/-! ### 3. Transition Minors, Gram Determinants, and Orthonormality Permanence -/

namespace Module.Basis

section TransitionMinors

variable {ι R M : Type*} [Fintype ι] [LinearOrder ι] [CommRing R] [AddCommGroup M] [Module R M]

/-- **Change of exterior basis by transition minors** (indexed by `Set.powersetCard ι S.card`):
for finite linearly ordered bases `e, f` of `M`, `f.ExteriorAlgebra S` expands in
`e.ExteriorAlgebra` with coefficients equal to the `S.card × S.card` minor determinants of the
transition matrix `v, w ↦ e.repr (f v) w`. -/
theorem exteriorAlgebra_eq_sum_det_submatrix_powersetCard (e f : Module.Basis ι R M)
    (S : Finset ι) :
    f.ExteriorAlgebra S =
      ∑ T : Set.powersetCard ι S.card,
        ((Matrix.of fun v w ↦ e.repr (f v) w).submatrix
          (S.orderEmbOfFin rfl) (T.val.orderEmbOfFin T.property)).det •
          e.ExteriorAlgebra T.val := by
  let s : Set.powersetCard ι S.card := ⟨S, rfl⟩
  have hfS : f.ExteriorAlgebra S = (f.exteriorPower S.card s : _root_.ExteriorAlgebra R M) :=
    _root_.ExteriorAlgebra.basis_eq_coe_basis f s
  rw [hfS, ← (e.exteriorPower S.card).sum_repr (f.exteriorPower S.card s), Submodule.coe_sum]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  rw [Submodule.coe_smul_of_tower, ← _root_.ExteriorAlgebra.basis_eq_coe_basis e T,
    exteriorPower.basis_repr_apply, exteriorPower.basis_apply, exteriorPower.ιMulti_family,
    exteriorPower.ιMultiDual_apply_ιMulti]
  congr 2

/-- **Change of exterior basis by transition minors** (indexed by
`(Finset.univ.powersetCard S.card).attach`): `f.ExteriorAlgebra S` expands over subsets `T` of
cardinality `S.card` with minor-determinant coefficients of `v, w ↦ e.repr (f v) w`. -/
theorem exteriorAlgebra_eq_sum_det_submatrix (e f : Module.Basis ι R M) (S : Finset ι) :
    f.ExteriorAlgebra S =
      ∑ T ∈ (Finset.univ.powersetCard S.card).attach,
        ((Matrix.of fun v w ↦ e.repr (f v) w).submatrix
          (S.orderEmbOfFin rfl)
          (T.val.orderEmbOfFin (Finset.mem_powersetCard.mp T.property).2)).det •
          e.ExteriorAlgebra T.val := by
  rw [exteriorAlgebra_eq_sum_det_submatrix_powersetCard e f S]
  refine Finset.sum_bij
      (fun T _ ↦ ⟨T.val, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, T.property⟩⟩)
    (fun _ _ ↦ Finset.mem_attach _ _) (fun _ _ _ _ h ↦ Subtype.ext (by simpa using h))
    (fun T _ ↦ ⟨⟨T.val, (Finset.mem_powersetCard.mp T.property).2⟩, Finset.mem_univ _, Subtype.ext
        rfl⟩)
    (fun _ _ ↦ rfl)

/-- **Change of exterior basis with an explicit transition matrix `A`**: if
`f v = ∑ w, A v w • e w` for all `v : ι`, then `f.ExteriorAlgebra S` expands over
`T : Set.powersetCard ι S.card` with coefficients `(A.submatrix (S.orderEmbOfFin rfl)
(T.1.orderEmbOfFin T.2)).det`. -/
theorem exteriorAlgebra_eq_sum_det_submatrix_of_eq (e f : Module.Basis ι R M) (A : Matrix ι ι R)
    (hA : ∀ v : ι, f v = ∑ w : ι, A v w • e w) (S : Finset ι) :
    f.ExteriorAlgebra S =
      ∑ T : Set.powersetCard ι S.card,
        (A.submatrix (S.orderEmbOfFin rfl) (T.val.orderEmbOfFin T.property)).det •
          e.ExteriorAlgebra T.val := by
  have hmat : (Matrix.of fun v w ↦ e.repr (f v) w) = A := by
    ext v w
    rw [Matrix.of_apply, hA v, map_sum]
    simp [Finsupp.single_apply]
  rw [exteriorAlgebra_eq_sum_det_submatrix_powersetCard e f S, hmat]

end TransitionMinors

end Module.Basis

namespace LinearMap.BilinForm

section OrthonormalBasis

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- **Gram determinant pairing of two exterior basis elements**: if `S.card = T.card`, then
`B.exteriorAlgebra (f.ExteriorAlgebra S) (e.ExteriorAlgebra T)` is the determinant of the
`S.card × S.card` Gram matrix `(B (f s_i) (e t_j))`; otherwise it is `0`. -/
theorem exteriorAlgebra_basis_basis {ι : Type*} [LinearOrder ι]
    (B : LinearMap.BilinForm R M) (f e : Module.Basis ι R M) (S T : Finset ι) :
    B.exteriorAlgebra (f.ExteriorAlgebra S) (e.ExteriorAlgebra T) =
      if hST : S.card = T.card then
        (Matrix.of fun i j : Fin S.card ↦
          B (f (S.orderEmbOfFin rfl i)) (e (T.orderEmbOfFin hST.symm j))).det
      else 0 := by
  split_ifs with hST
  · rw [ExteriorAlgebra.basis_apply_ofCard f (rfl : S.card = S.card),
      ExteriorAlgebra.basis_apply_ofCard e hST.symm,
      ExteriorAlgebra.ιMulti_family, ExteriorAlgebra.ιMulti_family,
      B.exteriorAlgebra_ιMulti_ιMulti]
    rfl
  · exact B.exteriorAlgebra_of_mem_ne hST (f.exteriorAlgebra_mem_exteriorPower S)
      (e.exteriorAlgebra_mem_exteriorPower T)

/-- Gram determinant pairing of exterior basis elements of equal cardinality. -/
theorem exteriorAlgebra_basis_basis_of_card_eq {ι : Type*} [LinearOrder ι]
    (B : LinearMap.BilinForm R M) (f e : Module.Basis ι R M) {S T : Finset ι}
    (hST : S.card = T.card) :
    B.exteriorAlgebra (f.ExteriorAlgebra S) (e.ExteriorAlgebra T) =
      (Matrix.of fun i j : Fin S.card ↦
        B (f (S.orderEmbOfFin rfl i)) (e (T.orderEmbOfFin hST.symm j))).det := by
  rw [B.exteriorAlgebra_basis_basis, dite_eq_left hST]

/-- Vanishing of `B.exteriorAlgebra` on exterior basis elements of distinct cardinalities. -/
theorem exteriorAlgebra_basis_basis_of_card_ne {ι : Type*} [LinearOrder ι]
    (B : LinearMap.BilinForm R M) (f e : Module.Basis ι R M) {S T : Finset ι}
    (hST : S.card ≠ T.card) :
    B.exteriorAlgebra (f.ExteriorAlgebra S) (e.ExteriorAlgebra T) = 0 := by
  rw [B.exteriorAlgebra_basis_basis, dite_eq_right hST]

/-- **Orthonormality permanence**: if `f` is a `B`-orthonormal basis of `M`, then the induced
exterior basis `f.ExteriorAlgebra` is `B.exteriorAlgebra`-orthonormal. -/
theorem exteriorAlgebra_basis_of_orthonormal {ι : Type*} [LinearOrder ι]
    (B : LinearMap.BilinForm R M) (f : Module.Basis ι R M)
    (hf : ∀ u v : ι, B (f u) (f v) = if u = v then 1 else 0) (S T : Finset ι) :
    B.exteriorAlgebra (f.ExteriorAlgebra S) (f.ExteriorAlgebra T) = if S = T then 1 else 0 := by
  rw [B.exteriorAlgebra_basis_basis]
  by_cases hST : S = T
  · subst hST
    rw [dite_eq_left rfl, ite_eq_left rfl]
    convert Matrix.det_one (R := R) (n := Fin S.card)
    ext i j
    simp [hf, Matrix.one_apply]
  · rw [ite_eq_right hST]
    split_ifs with hcard
    · have hex : ∃ x ∈ S, x ∉ T := by
        by_contra! hsub
        exact hST (Finset.eq_of_subset_of_card_le hsub hcard.ge)
      obtain ⟨x, hxS, hxT⟩ := hex
      let i₀ : Fin S.card := (S.orderIsoOfFin rfl).symm ⟨x, hxS⟩
      have hi₀ : S.orderEmbOfFin rfl i₀ = x :=
        congrArg Subtype.val ((S.orderIsoOfFin rfl).apply_symm_apply ⟨x, hxS⟩)
      refine Matrix.det_eq_zero_of_row_eq_zero i₀ fun j ↦ ?_
      rw [Matrix.of_apply, hf, hi₀, ite_eq_right]
      rintro rfl
      exact hxT (Finset.orderEmbOfFin_mem T hcard.symm j)
    · rfl

/-- Coordinate extraction on `M` with respect to a `B`-orthonormal basis `e`:
`B x (e w) = e.repr x w`. -/
theorem apply_basis_eq_repr_of_orthonormal {ι : Type*} [DecidableEq ι]
    (B : LinearMap.BilinForm R M) (e : Module.Basis ι R M)
    (he : ∀ u v : ι, B (e u) (e v) = if u = v then 1 else 0) (x : M) (w : ι) :
    B x (e w) = e.repr x w := by
  conv_lhs => rw [← e.linearCombination_repr x]
  rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, LinearMap.sum_apply]
  simp_rw [map_smul, LinearMap.smul_apply, smul_eq_mul, he, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · exact (Finsupp.notMem_support_iff.mp h).symm

/-- Left-slot coordinate extraction in an orthonormal exterior basis. -/
theorem exteriorAlgebra_basis_repr_of_orthonormal {ι : Type*} [LinearOrder ι]
    (B : LinearMap.BilinForm R M) (f : Module.Basis ι R M)
    (hf : ∀ u v : ι, B (f u) (f v) = if u = v then 1 else 0)
    (S : Finset ι) (x : _root_.ExteriorAlgebra R M) :
    B.exteriorAlgebra (f.ExteriorAlgebra S) x = f.ExteriorAlgebra.repr x S := by
  classical
  exact apply_basis_eq_repr_of_orthonormal B.exteriorAlgebra.flip f.ExteriorAlgebra
    (fun U V ↦ by
      rw [LinearMap.flip_apply, B.exteriorAlgebra_basis_of_orthonormal f hf]
      simp [eq_comm]) x S

/-- Right-slot coordinate extraction in an orthonormal exterior basis. -/
theorem exteriorAlgebra_repr_basis_of_orthonormal {ι : Type*} [LinearOrder ι]
    (B : LinearMap.BilinForm R M) (f : Module.Basis ι R M)
    (hf : ∀ u v : ι, B (f u) (f v) = if u = v then 1 else 0)
    (x : _root_.ExteriorAlgebra R M) (S : Finset ι) :
    B.exteriorAlgebra x (f.ExteriorAlgebra S) = f.ExteriorAlgebra.repr x S := by
  classical
  exact B.exteriorAlgebra.apply_basis_eq_repr_of_orthonormal f.ExteriorAlgebra
    (B.exteriorAlgebra_basis_of_orthonormal f hf) x S

/-- Orthonormal basis expansion of any multivector in `ExteriorAlgebra R M`. -/
theorem eq_sum_exteriorAlgebra_basis_of_orthonormal {ι : Type*} [Fintype ι] [LinearOrder ι]
    (B : LinearMap.BilinForm R M) (f : Module.Basis ι R M)
    (hf : ∀ u v : ι, B (f u) (f v) = if u = v then 1 else 0)
    (x : _root_.ExteriorAlgebra R M) :
    x = ∑ S : Finset ι, B.exteriorAlgebra (f.ExteriorAlgebra S) x • f.ExteriorAlgebra S := by
  simp_rw [B.exteriorAlgebra_basis_repr_of_orthonormal f hf]
  exact (f.ExteriorAlgebra.sum_repr x).symm

/-- Homogeneous degree-`k` orthonormal basis expansion of `x ∈ ⋀[R]^k M`. -/
theorem eq_sum_exteriorAlgebra_basis_of_orthonormal_powersetCard {ι : Type*} [Fintype ι]
    [LinearOrder ι] (B : LinearMap.BilinForm R M) (f : Module.Basis ι R M)
    (hf : ∀ u v : ι, B (f u) (f v) = if u = v then 1 else 0)
    {k : ℕ} {x : _root_.ExteriorAlgebra R M} (hx : x ∈ ⋀[R]^k M) :
    x = ∑ S ∈ (Finset.univ : Finset ι).powersetCard k,
      B.exteriorAlgebra (f.ExteriorAlgebra S) x • f.ExteriorAlgebra S := by
  conv_lhs => rw [B.eq_sum_exteriorAlgebra_basis_of_orthonormal f hf x]
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun S _ hS ↦ ?_
  have hcard : S.card ≠ k := fun h ↦ hS (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, h⟩)
  rw [B.exteriorAlgebra_of_mem_ne hcard (f.exteriorAlgebra_mem_exteriorPower S) hx, zero_smul]

/-- **Transition-minor pairing formula**: if `e` is `B`-orthonormal and `f` is any basis of `M`,
then for subsets `S, T` of equal cardinality, `B.exteriorAlgebra (f.ExteriorAlgebra S)
(e.ExteriorAlgebra T)` equals the `(S, T)` minor determinant of the transition matrix
`v, w ↦ e.repr (f v) w`. -/
theorem exteriorAlgebra_basis_eq_det_submatrix {ι : Type*} [LinearOrder ι]
    (B : LinearMap.BilinForm R M) (e f : Module.Basis ι R M)
    (he : ∀ u v : ι, B (e u) (e v) = if u = v then 1 else 0)
    {S T : Finset ι} (hST : S.card = T.card) :
    B.exteriorAlgebra (f.ExteriorAlgebra S) (e.ExteriorAlgebra T) =
      ((Matrix.of fun v w ↦ e.repr (f v) w).submatrix
        (S.orderEmbOfFin rfl) (T.orderEmbOfFin hST.symm)).det := by
  rw [B.exteriorAlgebra_basis_basis_of_card_eq f e hST]
  congr 1
  ext i j
  simp [B.apply_basis_eq_repr_of_orthonormal e he]

/-- If `e` is `B`-orthonormal and the `(S, T)` transition minor determinant is nonzero, then
`B.exteriorAlgebra (f.ExteriorAlgebra S) (e.ExteriorAlgebra T) ≠ 0`. -/
theorem exteriorAlgebra_basis_ne_zero_of_det_submatrix_ne_zero {ι : Type*} [LinearOrder ι]
    (B : LinearMap.BilinForm R M) (e f : Module.Basis ι R M)
    (he : ∀ u v : ι, B (e u) (e v) = if u = v then 1 else 0)
    {S T : Finset ι} (hST : S.card = T.card)
    (hdet : ((Matrix.of fun v w ↦ e.repr (f v) w).submatrix
      (S.orderEmbOfFin rfl) (T.orderEmbOfFin hST.symm)).det ≠ 0) :
    B.exteriorAlgebra (f.ExteriorAlgebra S) (e.ExteriorAlgebra T) ≠ 0 := by
  rwa [B.exteriorAlgebra_basis_eq_det_submatrix e f he hST]

end OrthonormalBasis

/-! ### 4. Left Interior Product on `ExteriorAlgebra R M` -/

section LeftInteriorProduct

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [Module.Free R M] [Module.Finite R M]

/-- **Left interior product** `g ⨼ f` on `ExteriorAlgebra R M` induced by a bijective symmetric
bilinear form `B : LinearMap.BilinForm R M`: the unique `R`-bilinear map satisfying
`B.exteriorAlgebra h (B.leftInteriorProduct hB hBsymm g f) = B.exteriorAlgebra (h * g) f` for all
`h, g, f : ExteriorAlgebra R M`. -/
@[expose] noncomputable def leftInteriorProduct (B : LinearMap.BilinForm R M)
    (hB : Function.Bijective B) (_hBsymm : B.IsSymm) :
    _root_.ExteriorAlgebra R M →ₗ[R] _root_.ExteriorAlgebra R M →ₗ[R] _root_.ExteriorAlgebra R M :=
  LinearMap.mk₂ R
    (fun g f ↦ (LinearEquiv.ofBijective B.exteriorAlgebra (B.bijective_exteriorAlgebra hB)).symm
      (B.exteriorAlgebra.flip f ∘ₗ LinearMap.mulRight R g))
    (fun g₁ g₂ f ↦ by
      rw [← map_add]; congr 1; ext h; simp [mul_add])
    (fun r g f ↦ by
      rw [← map_smul]; congr 1; ext h; simp)
    (fun g f₁ f₂ ↦ by
      rw [← map_add]; congr 1; ext h; simp)
    (fun r g f ↦ by
      rw [← map_smul]; congr 1; ext h; simp)

/-- Definitional unfolding of `LinearMap.BilinForm.leftInteriorProduct`. -/
theorem leftInteriorProduct_def (B : LinearMap.BilinForm R M) (hB : Function.Bijective B)
    (hBsymm : B.IsSymm) (g f : _root_.ExteriorAlgebra R M) :
    B.leftInteriorProduct hB hBsymm g f =
      (LinearEquiv.ofBijective B.exteriorAlgebra (B.bijective_exteriorAlgebra hB)).symm
        (B.exteriorAlgebra.flip f ∘ₗ LinearMap.mulRight R g) := rfl

/-- **Defining adjointness of the left interior product**:
`B.exteriorAlgebra h (B.leftInteriorProduct hB hBsymm g f) = B.exteriorAlgebra (h * g) f`. -/
@[simp, grind =]
theorem exteriorAlgebra_leftInteriorProduct (B : LinearMap.BilinForm R M)
    (hB : Function.Bijective B) (hBsymm : B.IsSymm)
    (h g f : _root_.ExteriorAlgebra R M) :
    B.exteriorAlgebra h (B.leftInteriorProduct hB hBsymm g f) =
      B.exteriorAlgebra (h * g) f := by
  have hsymm : B.exteriorAlgebra h (B.leftInteriorProduct hB hBsymm g f) =
      B.exteriorAlgebra (B.leftInteriorProduct hB hBsymm g f) h :=
    (hBsymm.exteriorAlgebra.eq (B.leftInteriorProduct hB hBsymm g f) h).symm
  rw [hsymm, B.leftInteriorProduct_def hB hBsymm g f]
  exact LinearMap.congr_fun
    ((LinearEquiv.ofBijective B.exteriorAlgebra (B.bijective_exteriorAlgebra hB)).apply_symm_apply
      (B.exteriorAlgebra.flip f ∘ₗ LinearMap.mulRight R g)) h

/-- Left-slot form of the defining adjointness of `leftInteriorProduct`. -/
theorem exteriorAlgebra_leftInteriorProduct_left (B : LinearMap.BilinForm R M)
    (hB : Function.Bijective B) (hBsymm : B.IsSymm)
    (h g f : _root_.ExteriorAlgebra R M) :
    B.exteriorAlgebra (B.leftInteriorProduct hB hBsymm g f) h =
      B.exteriorAlgebra (h * g) f := by
  have hsymm : B.exteriorAlgebra (B.leftInteriorProduct hB hBsymm g f) h =
      B.exteriorAlgebra h (B.leftInteriorProduct hB hBsymm g f) :=
    hBsymm.exteriorAlgebra.eq (B.leftInteriorProduct hB hBsymm g f) h
  rw [hsymm, B.exteriorAlgebra_leftInteriorProduct]

/-- Uniqueness characterization of `B.leftInteriorProduct hB hBsymm g f`. -/
theorem eq_leftInteriorProduct_iff (B : LinearMap.BilinForm R M)
    (hB : Function.Bijective B) (hBsymm : B.IsSymm)
    (g f z : _root_.ExteriorAlgebra R M) :
    z = B.leftInteriorProduct hB hBsymm g f ↔
      ∀ h : _root_.ExteriorAlgebra R M, B.exteriorAlgebra h z = B.exteriorAlgebra (h * g) f := by
  refine ⟨fun hz h ↦ hz ▸ B.exteriorAlgebra_leftInteriorProduct hB hBsymm h g f, fun hz ↦ ?_⟩
  apply (B.bijective_exteriorAlgebra hB).injective
  refine LinearMap.ext fun h ↦ ?_
  have h1 : B.exteriorAlgebra z h = B.exteriorAlgebra h z := hBsymm.exteriorAlgebra.eq z h
  have h2 : B.exteriorAlgebra (B.leftInteriorProduct hB hBsymm g f) h =
      B.exteriorAlgebra h (B.leftInteriorProduct hB hBsymm g f) :=
    hBsymm.exteriorAlgebra.eq (B.leftInteriorProduct hB hBsymm g f) h
  rw [h1, h2, hz h, B.exteriorAlgebra_leftInteriorProduct]

/-- **Existence and uniqueness of the left interior product**: for `g, f : ExteriorAlgebra R M`,
there exists a unique `z` satisfying `B.exteriorAlgebra h z = B.exteriorAlgebra (h * g) f` for
all `h`. -/
theorem existsUnique_leftInteriorProduct (B : LinearMap.BilinForm R M)
    (hB : Function.Bijective B) (hBsymm : B.IsSymm)
    (g f : _root_.ExteriorAlgebra R M) :
    ∃! z : _root_.ExteriorAlgebra R M,
      ∀ h : _root_.ExteriorAlgebra R M, B.exteriorAlgebra h z = B.exteriorAlgebra (h * g) f :=
  ⟨B.leftInteriorProduct hB hBsymm g f,
    fun h ↦ B.exteriorAlgebra_leftInteriorProduct hB hBsymm h g f,
    fun z hz ↦ (B.eq_leftInteriorProduct_iff hB hBsymm g f z).mpr hz⟩

/-- Orthonormal basis formula for `B.leftInteriorProduct`:
`g ⨼ f = ∑ S, B.exteriorAlgebra (e.ExteriorAlgebra S * g) f • e.ExteriorAlgebra S`. -/
theorem leftInteriorProduct_eq_sum_of_orthonormal {ι : Type*} [Fintype ι] [LinearOrder ι]
    (B : LinearMap.BilinForm R M) (hB : Function.Bijective B) (hBsymm : B.IsSymm)
    (e : Module.Basis ι R M) (he : ∀ u v : ι, B (e u) (e v) = if u = v then 1 else 0)
    (g f : _root_.ExteriorAlgebra R M) :
    B.leftInteriorProduct hB hBsymm g f =
      ∑ S : Finset ι, B.exteriorAlgebra (e.ExteriorAlgebra S * g) f • e.ExteriorAlgebra S := by
  conv_lhs =>
    rw [B.eq_sum_exteriorAlgebra_basis_of_orthonormal e he (B.leftInteriorProduct hB hBsymm g f)]
  simp_rw [B.exteriorAlgebra_leftInteriorProduct]

/-- **Sub-degree vanishing**: if `f ∈ ⋀[R]^s M`, `g ∈ ⋀[R]^t M`, and `s < t`, then
`B.leftInteriorProduct hB hBsymm g f = 0`. -/
theorem leftInteriorProduct_eq_zero_of_lt (B : LinearMap.BilinForm R M)
    (hB : Function.Bijective B) (hBsymm : B.IsSymm)
    {s t : ℕ} {f g : _root_.ExteriorAlgebra R M}
    (hf : f ∈ ⋀[R]^s M) (hg : g ∈ ⋀[R]^t M) (hst : s < t) :
    B.leftInteriorProduct hB hBsymm g f = 0 := by
  symm
  rw [B.eq_leftInteriorProduct_iff]
  intro h
  rw [map_zero]
  induction h using DirectSum.Decomposition.inductionOn (fun p : ℕ ↦ ⋀[R]^p M) with
  | zero => simp
  | add _ _ iha ihb => rw [add_mul, map_add, LinearMap.add_apply, ← iha, ← ihb, add_zero]
  | @homogeneous p x =>
    exact (B.exteriorAlgebra_of_mem_ne (by omega : p + t ≠ s)
      (SetLike.mul_mem_graded x.property hg) hf).symm

/-- **Homogeneous degree lowering**: if `f ∈ ⋀[R]^s M`, `g ∈ ⋀[R]^t M`, and `t ≤ s`, then
`B.leftInteriorProduct hB hBsymm g f ∈ ⋀[R]^(s - t) M`. -/
theorem leftInteriorProduct_mem_exteriorPower (B : LinearMap.BilinForm R M)
    (hB : Function.Bijective B) (hBsymm : B.IsSymm)
    {s t : ℕ} {f g : _root_.ExteriorAlgebra R M}
    (hf : f ∈ ⋀[R]^s M) (hg : g ∈ ⋀[R]^t M) (hts : t ≤ s) :
    B.leftInteriorProduct hB hBsymm g f ∈ ⋀[R]^(s - t) M := by
  classical
  set z := B.leftInteriorProduct hB hBsymm g f
  have hproj : ∀ k : ℕ, k ≠ s - t → TauCeti.homogeneousProj (fun p : ℕ ↦ ⋀[R]^p M) k z = 0 := by
    intro k hk
    apply (B.bijective_exteriorPower k hB).injective
    refine LinearMap.ext fun x ↦ ?_
    have hsymm : B.exteriorPower k (TauCeti.homogeneousProj (fun p : ℕ ↦ ⋀[R]^p M) k z) x =
        B.exteriorPower k x (TauCeti.homogeneousProj (fun p : ℕ ↦ ⋀[R]^p M) k z) :=
      (hBsymm.exteriorPower k).eq (TauCeti.homogeneousProj (fun p : ℕ ↦ ⋀[R]^p M) k z) x
    rw [map_zero, LinearMap.zero_apply, hsymm, ← B.exteriorAlgebra_coe_left,
      B.exteriorAlgebra_leftInteriorProduct]
    exact B.exteriorAlgebra_of_mem_ne (by omega : k + t ≠ s)
      (SetLike.mul_mem_graded x.property hg) hf
  rw [← DirectSum.sum_support_decompose (fun k : ℕ ↦ ⋀[R]^k M) z]
  refine Submodule.sum_mem _ fun k hk ↦ ?_
  have hkd : k = s - t := by
    by_contra hne
    exact (DFinsupp.mem_support_toFun _ _).mp hk
      ((TauCeti.homogeneousProj_apply (fun p : ℕ ↦ ⋀[R]^p M) k z).symm.trans (hproj k hne))
  subst hkd
  exact (DirectSum.decompose (fun p : ℕ ↦ ⋀[R]^p M) z (s - t)).property

/-- **Left-action associativity** of the left interior product:
`h ⨼ (g ⨼ f) = (h * g) ⨼ f`. -/
theorem leftInteriorProduct_leftInteriorProduct (B : LinearMap.BilinForm R M)
    (hB : Function.Bijective B) (hBsymm : B.IsSymm)
    (h g f : _root_.ExteriorAlgebra R M) :
    B.leftInteriorProduct hB hBsymm h (B.leftInteriorProduct hB hBsymm g f) =
      B.leftInteriorProduct hB hBsymm (h * g) f := by
  rw [B.eq_leftInteriorProduct_iff]
  intro u
  rw [B.exteriorAlgebra_leftInteriorProduct, B.exteriorAlgebra_leftInteriorProduct, mul_assoc]

/-- Contracting by the algebra unit `1` acts as the identity. -/
@[simp, grind =]
theorem leftInteriorProduct_one (B : LinearMap.BilinForm R M)
    (hB : Function.Bijective B) (hBsymm : B.IsSymm) (f : _root_.ExteriorAlgebra R M) :
    B.leftInteriorProduct hB hBsymm 1 f = f := by
  symm
  rw [B.eq_leftInteriorProduct_iff]
  intro h
  rw [mul_one]

/-- **Same-degree scalar contraction**: if `g, f ∈ ⋀[R]^k M`, then
`B.leftInteriorProduct hB hBsymm g f = B.exteriorAlgebra g f • 1`. -/
theorem leftInteriorProduct_eq_smul_one_of_mem_exteriorPower (B : LinearMap.BilinForm R M)
    (hB : Function.Bijective B) (hBsymm : B.IsSymm) {k : ℕ}
    {g f : _root_.ExteriorAlgebra R M} (hg : g ∈ ⋀[R]^k M) (hf : f ∈ ⋀[R]^k M) :
    B.leftInteriorProduct hB hBsymm g f = B.exteriorAlgebra g f • 1 := by
  symm
  rw [B.eq_leftInteriorProduct_iff]
  intro h
  induction h using DirectSum.Decomposition.inductionOn (fun p : ℕ ↦ ⋀[R]^p M) with
  | zero => simp
  | add _ _ iha ihb =>
    rw [map_add, LinearMap.add_apply, add_mul, map_add, LinearMap.add_apply, iha, ihb]
  | @homogeneous p x =>
    rcases p with _ | p
    · have hx : (x : _root_.ExteriorAlgebra R M) ∈
          (1 : Submodule R (_root_.ExteriorAlgebra R M)) := by
        simpa [_root_.ExteriorAlgebra.exteriorPower] using x.property
      obtain ⟨r, hr⟩ := Submodule.mem_one.mp hx
      rw [← hr, Algebra.algebraMap_eq_smul_one, map_smul, map_smul, LinearMap.smul_apply,
        B.exteriorAlgebra_one_one, smul_mul_assoc, one_mul, map_smul, LinearMap.smul_apply,
        smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_one, mul_comm]
    · have h1 : (1 : _root_.ExteriorAlgebra R M) ∈ ⋀[R]^0 M := by
        rw [_root_.ExteriorAlgebra.exteriorPower, pow_zero]
        exact Submodule.mem_one.mpr ⟨1, map_one _⟩
      rw [map_smul, B.exteriorAlgebra_of_mem_ne (Nat.succ_ne_zero p) x.property h1, smul_zero,
        B.exteriorAlgebra_of_mem_ne (by omega : p + 1 +
            k ≠ k) (SetLike.mul_mem_graded x.property hg) hf]

/-- **Same-cardinality basis contraction**: for any two bases `e, f` of `M` and sets `T, R_set` of
equal cardinality, `f_T ⨼ e_{R_set} = B.exteriorAlgebra (f_T) (e_{R_set}) • 1`. -/
theorem leftInteriorProduct_basis_eq_smul_one_of_card_eq {ι : Type*} [LinearOrder ι]
    (B : LinearMap.BilinForm R M) (hB : Function.Bijective B) (hBsymm : B.IsSymm)
    (e f : Module.Basis ι R M) {T R_set : Finset ι} (hTR : T.card = R_set.card) :
    B.leftInteriorProduct hB hBsymm (f.ExteriorAlgebra T) (e.ExteriorAlgebra R_set) =
      B.exteriorAlgebra (f.ExteriorAlgebra T) (e.ExteriorAlgebra R_set) • 1 :=
  B.leftInteriorProduct_eq_smul_one_of_mem_exteriorPower hB hBsymm
    (hTR ▸ f.exteriorAlgebra_mem_exteriorPower T) (e.exteriorAlgebra_mem_exteriorPower R_set)

/-- **Same-basis left interior product formula**: for a `B`-orthonormal basis `f` of `M` and
subsets `S, T : Finset ι`, `f_T ⨼ f_S = (crossSign (S \ T) T : ℤ) • f_{S \ T}` if `T ⊆ S` and `0`
otherwise. -/
theorem leftInteriorProduct_basis_basis {ι : Type*} [Finite ι] [LinearOrder ι]
    (B : LinearMap.BilinForm R M) (hB : Function.Bijective B) (hBsymm : B.IsSymm)
    (f : Module.Basis ι R M) (hf : ∀ u v : ι, B (f u) (f v) = if u = v then 1 else 0)
    (S T : Finset ι) :
    B.leftInteriorProduct hB hBsymm (f.ExteriorAlgebra T) (f.ExteriorAlgebra S) =
      if T ⊆ S then (Finset.crossSign (S \ T) T : ℤ) • f.ExteriorAlgebra (S \ T) else 0 := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  rw [B.leftInteriorProduct_eq_sum_of_orthonormal hB hBsymm f hf]
  have hzero : ∀ L : Finset ι, (Disjoint L T → L ∪ T ≠ S) →
      B.exteriorAlgebra (f.ExteriorAlgebra L * f.ExteriorAlgebra T) (f.ExteriorAlgebra S) •
        f.ExteriorAlgebra L = 0 := by
    intro L hne
    by_cases hdisj : Disjoint L T
    · rw [f.exteriorAlgebra_mul_exteriorAlgebra_of_disjoint hdisj, map_zsmul,
        LinearMap.smul_apply, B.exteriorAlgebra_basis_of_orthonormal f hf,
        ite_eq_right (hne hdisj), smul_zero, zero_smul]
    · rw [f.exteriorAlgebra_mul_exteriorAlgebra_of_not_disjoint hdisj, map_zero,
        LinearMap.zero_apply, zero_smul]
  split_ifs with hTS
  · rw [Finset.sum_eq_single (S \ T)]
    · rw [f.exteriorAlgebra_mul_exteriorAlgebra_of_disjoint Finset.sdiff_disjoint,
        Finset.sdiff_union_of_subset hTS, map_zsmul, LinearMap.smul_apply,
        B.exteriorAlgebra_basis_of_orthonormal f hf, ite_eq_left rfl, smul_assoc, one_smul]
    · exact fun L _ hL ↦ hzero L fun hdisj heq ↦
        hL (by rw [← heq, Finset.union_sdiff_cancel_right hdisj])
    · exact fun h ↦ (h (Finset.mem_univ _)).elim
  · exact Finset.sum_eq_zero fun L _ ↦ hzero L fun _ heq ↦ hTS (heq ▸ Finset.subset_union_right)

/-- **Cross-basis left interior product expansion**: for a `B`-orthonormal basis `f` and any basis
`e` of `M`, and `T, R_set : Finset ι` with `T.card ≤ R_set.card`, `f_T ⨼ e_{R_set}` expands over
`S ∈ (Finset.univ \ T).powersetCard (R_set.card - T.card)` with coefficients
`(crossSign S T : ℤ) • B.exteriorAlgebra (f.ExteriorAlgebra (S ∪ T)) (e.ExteriorAlgebra R_set)`. -/
theorem leftInteriorProduct_basis_basis_other {ι : Type*} [Fintype ι] [LinearOrder ι]
    (B : LinearMap.BilinForm R M) (hB : Function.Bijective B) (hBsymm : B.IsSymm)
    (e f : Module.Basis ι R M) (hf : ∀ u v : ι, B (f u) (f v) = if u = v then 1 else 0)
    {T R_set : Finset ι} (hTR : T.card ≤ R_set.card) :
    B.leftInteriorProduct hB hBsymm (f.ExteriorAlgebra T) (e.ExteriorAlgebra R_set) =
      ∑ S ∈ (Finset.univ \ T).powersetCard (R_set.card - T.card),
        ((Finset.crossSign S T : ℤ) •
          B.exteriorAlgebra (f.ExteriorAlgebra (S ∪ T)) (e.ExteriorAlgebra R_set)) •
          f.ExteriorAlgebra S := by
  classical
  have hmem : B.leftInteriorProduct hB hBsymm (f.ExteriorAlgebra T) (e.ExteriorAlgebra R_set) ∈
      ⋀[R]^(R_set.card - T.card) M :=
    B.leftInteriorProduct_mem_exteriorPower hB hBsymm
      (e.exteriorAlgebra_mem_exteriorPower R_set) (f.exteriorAlgebra_mem_exteriorPower T) hTR
  conv_lhs =>
    rw [B.eq_sum_exteriorAlgebra_basis_of_orthonormal_powersetCard f hf hmem]
  simp_rw [B.exteriorAlgebra_leftInteriorProduct]
  have hsub : (Finset.univ \ T).powersetCard (R_set.card - T.card) ⊆
      (Finset.univ : Finset ι).powersetCard (R_set.card - T.card) :=
    Finset.powersetCard_mono (Finset.subset_univ _)
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun S hS ↦ ?_
    have hdisj : Disjoint S T :=
      Finset.sdiff_disjoint.mono_left (Finset.mem_powersetCard.mp hS).1
    rw [f.exteriorAlgebra_mul_exteriorAlgebra_of_disjoint hdisj, map_zsmul, LinearMap.smul_apply]
  · intro S hS hSnot
    have hnotdisj : ¬ Disjoint S T := by
      intro hdisj
      apply hSnot
      rw [Finset.mem_powersetCard] at hS ⊢
      refine ⟨fun x hxS ↦ Finset.mem_sdiff.mpr
        ⟨Finset.mem_univ x, Finset.disjoint_left.mp hdisj hxS⟩, hS.2⟩
    rw [f.exteriorAlgebra_mul_exteriorAlgebra_of_not_disjoint hnotdisj, map_zero,
      LinearMap.zero_apply, zero_smul]

omit [Module.Free R M] [Module.Finite R M] in
/-- Nonvanishing of every coefficient in `leftInteriorProduct_basis_basis_other` when all
equal-cardinality pairings `B.exteriorAlgebra (f_A) (e_B)` are nonzero. -/
theorem leftInteriorProduct_basis_basis_other_coeff_ne_zero {ι : Type*} [Fintype ι] [LinearOrder ι]
    (B : LinearMap.BilinForm R M) (e f : Module.Basis ι R M)
    (hgen : ∀ A B_set : Finset ι, A.card = B_set.card →
      B.exteriorAlgebra (f.ExteriorAlgebra A) (e.ExteriorAlgebra B_set) ≠ 0)
    {T R_set S : Finset ι} (hTR : T.card ≤ R_set.card)
    (hS : S ∈ (Finset.univ \ T).powersetCard (R_set.card - T.card)) :
    (Finset.crossSign S T : ℤ) •
      B.exteriorAlgebra (f.ExteriorAlgebra (S ∪ T)) (e.ExteriorAlgebra R_set) ≠ 0 := by
  have hdisj : Disjoint S T :=
    Finset.sdiff_disjoint.mono_left (Finset.mem_powersetCard.mp hS).1
  have hcard : (S ∪ T).card = R_set.card := by
    rw [Finset.card_union_of_disjoint hdisj, (Finset.mem_powersetCard.mp hS).2]
    omega
  have hne := hgen (S ∪ T) R_set hcard
  rcases Int.units_eq_one_or (Finset.crossSign S T) with h1 | h1
  · simpa [h1] using hne
  · simpa [h1] using neg_ne_zero.mpr hne

end LeftInteriorProduct

/-! ### 5. Concrete Non-Vacuity and Separation Witnesses on `Fin 2 → ℤ` -/

section Witnesses

/-- Concrete `ℤ` witness on `Fin 2 → ℤ` with `euclidBilinFinTwo ℤ` and standard basis
`b = Pi.basisFun ℤ (Fin 2)`:
- `e_{1} ⨼ e_{0, 1} = e_{0} ≠ 0`,
- `e_{0} ⨼ e_{0, 1} = -e_{1}`,
- `e_{0, 1} ⨼ e_{0} = 0`. -/
theorem leftInteriorProduct_euclidBilinFinTwo_witness :
    let B := euclidBilinFinTwo ℤ
    let hB := bijective_euclidBilinFinTwo ℤ
    let hBsymm := isSymm_euclidBilinFinTwo ℤ
    let b := Pi.basisFun ℤ (Fin 2)
    B.leftInteriorProduct hB hBsymm (b.ExteriorAlgebra {1}) (b.ExteriorAlgebra {0, 1}) =
        b.ExteriorAlgebra {0} ∧
      b.ExteriorAlgebra {0} ≠ 0 ∧
      B.leftInteriorProduct hB hBsymm (b.ExteriorAlgebra {0}) (b.ExteriorAlgebra {0, 1}) =
        -b.ExteriorAlgebra {1} ∧
      B.leftInteriorProduct hB hBsymm (b.ExteriorAlgebra {0, 1}) (b.ExteriorAlgebra {0}) = 0 := by
  intro B hB hBsymm b
  have hb : ∀ u v : Fin 2, B (b u) (b v) = if u = v then 1 else 0 := by
    intro u v
    fin_cases u <;> fin_cases v <;> simp [B, b]
  refine ⟨?_, b.ExteriorAlgebra.ne_zero {0}, ?_, ?_⟩
  · rw [B.leftInteriorProduct_basis_basis hB hBsymm b hb {0, 1} {1}]
    have hsub : ({1} : Finset (Fin 2)) ⊆ {0, 1} := by decide
    have hsdiff : ({0, 1} : Finset (Fin 2)) \ {1} = {0} := by decide
    have hsign : Finset.crossSign ({0} : Finset (Fin 2)) {1} = 1 := by decide
    rw [ite_eq_left hsub, hsdiff, hsign]
    simp
  · rw [B.leftInteriorProduct_basis_basis hB hBsymm b hb {0, 1} {0}]
    have hsub : ({0} : Finset (Fin 2)) ⊆ {0, 1} := by decide
    have hsdiff : ({0, 1} : Finset (Fin 2)) \ {0} = {1} := by decide
    have hsign : Finset.crossSign ({1} : Finset (Fin 2)) {0} = -1 := by decide
    rw [ite_eq_left hsub, hsdiff, hsign]
    simp
  · rw [B.leftInteriorProduct_basis_basis hB hBsymm b hb {0} {0, 1}]
    have hnot : ¬ (({0, 1} : Finset (Fin 2)) ⊆ {0}) := by decide
    rw [ite_eq_right hnot]

end Witnesses

end LinearMap.BilinForm
