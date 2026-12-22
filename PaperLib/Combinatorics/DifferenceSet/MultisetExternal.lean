module

public import PaperLib.Combinatorics.DifferenceSet.StrongExternal
public import Mathlib.Data.Multiset.Bind
public import Mathlib.Data.Multiset.Count
public import Mathlib.Data.Multiset.UnionInter

import PaperLib.Analysis.Fourier.FiniteAbelian
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Data.Finset.Prod

/-!
# Multiset External Difference Families and Abelian Pairwise Collapse

This module extends the canonical external difference hierarchy from `Finset` to `Multiset`,
formalizing multiset generalized strong and pairwise strong external difference families in both
non-disjoint and classical regimes (`Multiset.IsMulNonDisjointMGSEDF`,
`Multiset.IsMulNonDisjointMGPSEDF`, `Multiset.IsMulClassicalMGSEDF`,
`Multiset.IsMulClassicalMGPSEDF`, together with their `@[to_additive]` additive counterparts).

## Main declarations

- **Multiset difference multiplicities**: `Multiset.mulDiffCount`, `Multiset.addDiffCount`,
  linearity in sums and scalar multiples (`mulDiffCount_add_left`, `mulDiffCount_nsmul_left`,
  `mulDiffCount_sum_left`), translation invariance, group isomorphism transport, total count
  `Multiset.sum_mulDiffCount`, and `Finset.mulDiffCount_eq_multiset_mulDiffCount`.
- **Multiset EDF predicates and $\lambda$-matrix**: `Multiset.IsMulNonDisjointMGSEDF`,
  `Multiset.IsNonDisjointMGSEDF`, `Multiset.IsMulNonDisjointMGPSEDF`,
  `Multiset.IsNonDisjointMGPSEDF`, `Multiset.IsMulClassicalMGSEDF`, `Multiset.IsClassicalMGSEDF`,
  `Multiset.IsMulClassicalMGPSEDF`, `Multiset.IsClassicalMGPSEDF`,
  `Multiset.mgpsedfLambdaMatrix`.
- **Hierarchy, lifting, and block-union characterizations**:
  - `Finset.IsMulNonDisjointGSEDF.isMulNonDisjointMGSEDF`,
    `Finset.IsMulNonDisjointGPSEDF.isMulNonDisjointMGPSEDF`,
    `Finset.IsMulGeneralizedStrongEDF.isMulClassicalMGSEDF`,
    `Finset.IsMulGeneralizedPairwiseStrongEDF.isMulClassicalMGPSEDF`.
  - `Finset.isMulNonDisjointGSEDF_iff_biUnion_mgpsedf` and
    `Finset.isMulGeneralizedStrongEDF_iff_biUnion_gsedf`: reduction of GSEDFs to 2-block
    MGPSEDFs and 2-block classical GSEDFs against the complement union.
- **Abelian pairwise collapse via characters**:
  - `Multiset.IsNonDisjointMGSEDF.isNonDisjointMGPSEDF_of_addCommGroup`,
    `Multiset.IsMulNonDisjointMGSEDF.isMulNonDisjointMGPSEDF_of_commGroup`,
    `Finset.IsNonDisjointGSEDF.isNonDisjointGPSEDF_of_addCommGroup`,
    `Finset.IsMulNonDisjointGSEDF.isMulNonDisjointGPSEDF_of_commGroup`:
    in any finite abelian group, every non-disjoint MGSEDF (resp. GSEDF) is automatically a
    non-disjoint MGPSEDF (resp. GPSEDF).
- **Concrete `[Nontrivial]` witnesses**: positive and negative witnesses on `ZMod 4` and `ZMod 5`.

## References

* Sophie Huczynska, Sophie Hume, *New results on non-disjoint and classical strong external
  difference families*, arXiv:2403.16284 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace Multiset

section DiffCount

variable {G : Type*} [Group G] [DecidableEq G]

/-- Number of pairs `(a, b) ∈ A ×ˢ B` (counted with multiplicity) satisfying `a * b⁻¹ = g`. -/
@[to_additive
/-- Number of pairs `(a, b) ∈ A ×ˢ B` (counted with multiplicity) satisfying `a - b = g`. -/]
def mulDiffCount (A B : Multiset G) (g : G) : ℕ :=
  (A ×ˢ B).countP (fun p ↦ p.1 * p.2⁻¹ = g)

@[to_additive]
theorem mulDiffCount_def (A B : Multiset G) (g : G) :
    mulDiffCount A B g = (A ×ˢ B).countP (fun p ↦ p.1 * p.2⁻¹ = g) := by
  rfl

@[to_additive]
theorem mulDiffCount_eq_countP_div (A B : Multiset G) (g : G) :
    mulDiffCount A B g = (A ×ˢ B).countP (fun p ↦ p.1 / p.2 = g) := by
  simp only [mulDiffCount, div_eq_mul_inv]

@[to_additive (attr := simp)]
theorem mulDiffCount_zero_left (B : Multiset G) (g : G) : mulDiffCount 0 B g = 0 := by
  simp [mulDiffCount]

@[to_additive (attr := simp)]
theorem mulDiffCount_zero_right (A : Multiset G) (g : G) : mulDiffCount A 0 g = 0 := by
  simp [mulDiffCount]

@[to_additive]
theorem mulDiffCount_add_left (A₁ A₂ B : Multiset G) (g : G) :
    mulDiffCount (A₁ + A₂) B g = mulDiffCount A₁ B g + mulDiffCount A₂ B g := by
  simp [mulDiffCount, add_product, countP_add]

@[to_additive]
theorem mulDiffCount_add_right (A B₁ B₂ : Multiset G) (g : G) :
    mulDiffCount A (B₁ + B₂) g = mulDiffCount A B₁ g + mulDiffCount A B₂ g := by
  simp [mulDiffCount, product_add, countP_add]

@[to_additive]
theorem mulDiffCount_singleton (a b g : G) :
    mulDiffCount ({a} : Multiset G) ({b} : Multiset G) g = if a * b⁻¹ = g then 1 else 0 := by
  rw [mulDiffCount, product_singleton, ← cons_zero, countP_cons, countP_zero, zero_add]

@[to_additive]
theorem mulDiffCount_cons_left (a : G) (A B : Multiset G) (g : G) :
    mulDiffCount (a ::ₘ A) B g = mulDiffCount ({a} : Multiset G) B g + mulDiffCount A B g := by
  rw [← singleton_add, mulDiffCount_add_left]

@[to_additive]
theorem mulDiffCount_cons_right (A : Multiset G) (b : G) (B : Multiset G) (g : G) :
    mulDiffCount A (b ::ₘ B) g = mulDiffCount A ({b} : Multiset G) g + mulDiffCount A B g := by
  rw [← singleton_add, mulDiffCount_add_right]

@[to_additive]
theorem mulDiffCount_nsmul_left (n : ℕ) (A B : Multiset G) (g : G) :
    mulDiffCount (n • A) B g = n * mulDiffCount A B g := by
  induction n with
  | zero => simp
  | succ n ih => rw [succ_nsmul, mulDiffCount_add_left, ih, Nat.succ_mul, add_comm]

@[to_additive]
theorem mulDiffCount_nsmul_right (n : ℕ) (A B : Multiset G) (g : G) :
    mulDiffCount A (n • B) g = n * mulDiffCount A B g := by
  induction n with
  | zero => simp
  | succ n ih => rw [succ_nsmul, mulDiffCount_add_right, ih, Nat.succ_mul, add_comm]

@[to_additive]
theorem mulDiffCount_sum_left {ι : Type*} (s : Finset ι) (F : ι → Multiset G)
    (B : Multiset G) (g : G) :
    mulDiffCount (∑ i ∈ s, F i) B g = ∑ i ∈ s, mulDiffCount (F i) B g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, mulDiffCount_add_left, ih]

@[to_additive]
theorem mulDiffCount_sum_right {ι : Type*} (s : Finset ι) (A : Multiset G)
    (F : ι → Multiset G) (g : G) :
    mulDiffCount A (∑ i ∈ s, F i) g = ∑ i ∈ s, mulDiffCount A (F i) g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, mulDiffCount_add_right, ih]

@[to_additive]
theorem mulDiffCount_pos_iff {A B : Multiset G} {g : G} :
    0 < mulDiffCount A B g ↔ ∃ a ∈ A, ∃ b ∈ B, a * b⁻¹ = g := by
  rw [mulDiffCount, countP_pos]
  constructor
  · rintro ⟨⟨a, b⟩, hab, heq⟩
    rw [mem_product] at hab
    exact ⟨a, hab.1, b, hab.2, heq⟩
  · rintro ⟨a, ha, b, hb, heq⟩
    exact ⟨(a, b), mem_product.mpr ⟨ha, hb⟩, heq⟩

@[to_additive]
theorem mulDiffCount_one_eq_zero_of_disjoint {A B : Multiset G} (hAB : Disjoint A B) :
    mulDiffCount A B 1 = 0 := by
  rw [mulDiffCount, countP_eq_zero]
  rintro ⟨a, b⟩ hab heq
  rw [mem_product] at hab
  have heq' : a = b := mul_inv_eq_one.mp heq
  exact disjoint_left.mp hAB hab.1 (heq' ▸ hab.2)

@[to_additive]
private lemma mulDiffCount_inv_comm_singleton (a : G) (B : Multiset G) (g : G) :
    mulDiffCount ({a} : Multiset G) B g⁻¹ = mulDiffCount B ({a} : Multiset G) g := by
  induction B using Multiset.induction_on with
  | empty => simp
  | @cons b B ihB =>
    rw [mulDiffCount_cons_right, mulDiffCount_cons_left, ihB, mulDiffCount_singleton,
      mulDiffCount_singleton]
    have heq : (a * b⁻¹ = g⁻¹) ↔ (b * a⁻¹ = g) := by
      constructor <;> intro h
      · simpa [mul_inv_rev] using congrArg (·⁻¹) h
      · simpa [mul_inv_rev] using congrArg (·⁻¹) h
    simp [heq]

@[to_additive]
theorem mulDiffCount_inv_comm (A B : Multiset G) (g : G) :
    mulDiffCount A B g⁻¹ = mulDiffCount B A g := by
  induction A using Multiset.induction_on with
  | empty => simp
  | @cons a A ihA =>
    rw [mulDiffCount_cons_left, mulDiffCount_cons_right, mulDiffCount_inv_comm_singleton, ihA]

@[to_additive]
theorem mulDiffCount_inv (A : Multiset G) (g : G) :
    mulDiffCount A A g⁻¹ = mulDiffCount A A g :=
  mulDiffCount_inv_comm A A g

@[to_additive]
private lemma mulDiffCount_map_mul_right_singleton (a : G) (B : Multiset G) (g x : G) :
    mulDiffCount ({a * x} : Multiset G) (B.map (· * x)) g =
      mulDiffCount ({a} : Multiset G) B g := by
  induction B using Multiset.induction_on with
  | empty => simp
  | @cons b B ihB =>
    rw [map_cons, mulDiffCount_cons_right, mulDiffCount_cons_right, ihB, mulDiffCount_singleton,
      mulDiffCount_singleton]
    simp [mul_assoc]

@[to_additive]
theorem mulDiffCount_map_mul_right (A B : Multiset G) (g x : G) :
    mulDiffCount (A.map (· * x)) (B.map (· * x)) g = mulDiffCount A B g := by
  induction A using Multiset.induction_on with
  | empty => simp
  | @cons a A ihA =>
    rw [map_cons, mulDiffCount_cons_left, mulDiffCount_cons_left,
      mulDiffCount_map_mul_right_singleton, ihA]

@[to_additive]
private lemma mulDiffCount_map_mul_left_left_singleton (a : G) (B : Multiset G) (x g : G) :
    mulDiffCount ({x * a} : Multiset G) B g = mulDiffCount ({a} : Multiset G) B (x⁻¹ * g) := by
  induction B using Multiset.induction_on with
  | empty => simp
  | @cons b B ihB =>
    rw [mulDiffCount_cons_right, mulDiffCount_cons_right, ihB, mulDiffCount_singleton,
      mulDiffCount_singleton]
    have heq : (x * a * b⁻¹ = g) ↔ (a * b⁻¹ = x⁻¹ * g) := by
      rw [mul_assoc]; exact ⟨fun h ↦ eq_inv_mul_of_mul_eq h, fun h ↦ mul_eq_of_eq_inv_mul h⟩
    simp [heq]

@[to_additive]
theorem mulDiffCount_map_mul_left_left (A B : Multiset G) (x g : G) :
    mulDiffCount (A.map (x * ·)) B g = mulDiffCount A B (x⁻¹ * g) := by
  induction A using Multiset.induction_on with
  | empty => simp
  | @cons a A ihA =>
    rw [map_cons, mulDiffCount_cons_left, mulDiffCount_cons_left,
      mulDiffCount_map_mul_left_left_singleton, ihA]

@[to_additive]
theorem mulDiffCount_map_mul_left_right (A B : Multiset G) (x g : G) :
    mulDiffCount A (B.map (x * ·)) g = mulDiffCount A B (g * x) := by
  calc mulDiffCount A (B.map (x * ·)) g
      = mulDiffCount (B.map (x * ·)) A g⁻¹ := (mulDiffCount_inv_comm (B.map (x * ·)) A g).symm
    _ = mulDiffCount B A (x⁻¹ * g⁻¹) := mulDiffCount_map_mul_left_left B A x g⁻¹
    _ = mulDiffCount B A (g * x)⁻¹ := by rw [mul_inv_rev]
    _ = mulDiffCount A B (g * x) := mulDiffCount_inv_comm B A (g * x)

@[to_additive]
private lemma mulDiffCount_map_mulEquiv_singleton {H : Type*} [Group H] [DecidableEq H]
    (e : G ≃* H) (a : G) (B : Multiset G) (g : G) :
    mulDiffCount ({e a} : Multiset H) (B.map e) (e g) = mulDiffCount ({a} : Multiset G) B g := by
  induction B using Multiset.induction_on with
  | empty => simp
  | @cons b B ihB =>
    rw [map_cons, mulDiffCount_cons_right, mulDiffCount_cons_right, ihB, mulDiffCount_singleton,
      mulDiffCount_singleton]
    have heq : (e a * (e b)⁻¹ = e g) ↔ (a * b⁻¹ = g) := by
      rw [← map_inv, ← map_mul, e.apply_eq_iff_eq]
    simp [heq]

@[to_additive]
theorem mulDiffCount_map_mulEquiv {H : Type*} [Group H] [DecidableEq H]
    (e : G ≃* H) (A B : Multiset G) (g : G) :
    mulDiffCount (A.map e) (B.map e) (e g) = mulDiffCount A B g := by
  induction A using Multiset.induction_on with
  | empty => simp
  | @cons a A ihA =>
    rw [map_cons, mulDiffCount_cons_left, mulDiffCount_cons_left,
      mulDiffCount_map_mulEquiv_singleton, ihA]

private lemma mulDiffCount_map_ofAdd_singleton {H : Type*} [AddGroup H] [DecidableEq H]
    (a : H) (B : Multiset H) (g : H) :
    mulDiffCount ({Multiplicative.ofAdd a} : Multiset (Multiplicative H))
        (B.map Multiplicative.ofAdd) (Multiplicative.ofAdd g) =
      addDiffCount ({a} : Multiset H) B g := by
  induction B using Multiset.induction_on with
  | empty => simp
  | @cons b B ihB =>
    rw [map_cons, mulDiffCount_cons_right, addDiffCount_cons_right, ihB, mulDiffCount_singleton,
      addDiffCount_singleton]
    rfl

/-- Passing from `H` to `Multiplicative H` via `Multiplicative.ofAdd` preserves multiset
difference multiplicities. -/
theorem mulDiffCount_map_ofAdd {H : Type*} [AddGroup H] [DecidableEq H]
    (A B : Multiset H) (g : H) :
    mulDiffCount (A.map Multiplicative.ofAdd) (B.map Multiplicative.ofAdd)
      (Multiplicative.ofAdd g) = addDiffCount A B g := by
  induction A using Multiset.induction_on with
  | empty => simp
  | @cons a A ihA =>
    rw [map_cons, mulDiffCount_cons_left, addDiffCount_cons_left,
      mulDiffCount_map_ofAdd_singleton, ihA]

private lemma addDiffCount_map_ofMul_singleton (a : G) (B : Multiset G) (g : G) :
    addDiffCount ({Additive.ofMul a} : Multiset (Additive G))
        (B.map Additive.ofMul) (Additive.ofMul g) =
      mulDiffCount ({a} : Multiset G) B g := by
  induction B using Multiset.induction_on with
  | empty => simp
  | @cons b B ihB =>
    rw [map_cons, addDiffCount_cons_right, mulDiffCount_cons_right, ihB, addDiffCount_singleton,
      mulDiffCount_singleton]
    rfl

/-- Passing from `G` to `Additive G` via `Additive.ofMul` preserves multiset difference
multiplicities. -/
theorem addDiffCount_map_ofMul (A B : Multiset G) (g : G) :
    addDiffCount (A.map Additive.ofMul) (B.map Additive.ofMul) (Additive.ofMul g) =
      mulDiffCount A B g := by
  induction A using Multiset.induction_on with
  | empty => simp
  | @cons a A ihA =>
    rw [map_cons, addDiffCount_cons_left, mulDiffCount_cons_left,
      addDiffCount_map_ofMul_singleton, ihA]

@[to_additive]
private lemma sum_mulDiffCount_singleton [Fintype G] (a : G) (B : Multiset G) :
    ∑ g : G, mulDiffCount ({a} : Multiset G) B g = B.card := by
  induction B using Multiset.induction_on with
  | empty => simp
  | @cons b B ihB =>
    simp only [mulDiffCount_cons_right, Finset.sum_add_distrib, ihB, mulDiffCount_singleton,
      card_cons]
    have h1 : (∑ g : G, if a * b⁻¹ = g then 1 else 0) = 1 := by
      simp [eq_comm]
    rw [h1, add_comm]

/-- Summing `Multiset.mulDiffCount A B g` over all `g : G` yields `A.card * B.card`. -/
@[to_additive
/-- Summing `Multiset.addDiffCount A B g` over all `g : G` yields `A.card * B.card`. -/]
theorem sum_mulDiffCount [Fintype G] (A B : Multiset G) :
    ∑ g : G, mulDiffCount A B g = A.card * B.card := by
  induction A using Multiset.induction_on with
  | empty => simp
  | @cons a A ihA =>
    simp only [mulDiffCount_cons_left, Finset.sum_add_distrib, sum_mulDiffCount_singleton, ihA,
      card_cons, Nat.succ_mul, add_comm]

end DiffCount

section FinsetBridge

variable {G : Type*} [Group G] [DecidableEq G]

/-- `Finset.mulDiffCount A B g` agrees with `Multiset.mulDiffCount A.val B.val g`. -/
@[to_additive
/-- `Finset.addDiffCount A B g` agrees with `Multiset.addDiffCount A.val B.val g`. -/]
theorem _root_.Finset.mulDiffCount_eq_multiset_mulDiffCount (A B : Finset G) (g : G) :
    Finset.mulDiffCount A B g = Multiset.mulDiffCount A.val B.val g := by
  rw [Finset.mulDiffCount_def, Multiset.mulDiffCount_def, Finset.card_def, Finset.filter_val,
    Finset.product_val, Multiset.countP_eq_card_filter]

end FinsetBridge

section MGSEDFAndMGPSEDF

section IndexedWithErase

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A family of multisets `F : ι → Multiset G` is a non-disjoint `(v, m; k; lam)`-*MGSEDF* if
`|G| = v`, `|ι| = m`, `(F i).card = k i`, and for each `i : ι` and `g : G`,
`∑_{j ≠ i} mulDiffCount (F i) (F j) g = lam i`. -/
@[to_additive IsNonDisjointMGSEDF
/-- A family of multisets `F : ι → Multiset G` in an additive group is a non-disjoint
`(v, m; k; lam)`-*MGSEDF* if `|G| = v`, `|ι| = m`, `(F i).card = k i`, and for each `i : ι` and
`g : G`, `∑_{j ≠ i} addDiffCount (F i) (F j) g = lam i`. -/]
def IsMulNonDisjointMGSEDF (v m : ℕ) (k lam : ι → ℕ) (F : ι → Multiset G) : Prop :=
  Fintype.card G = v ∧ Fintype.card ι = m ∧ (∀ i : ι, (F i).card = k i) ∧
    ∀ i : ι, ∀ g : G, (∑ j ∈ (Finset.univ : Finset ι).erase i, mulDiffCount (F i) (F j) g) = lam i

@[to_additive isNonDisjointMGSEDF_def]
theorem isMulNonDisjointMGSEDF_def (v m : ℕ) (k lam : ι → ℕ) (F : ι → Multiset G) :
    IsMulNonDisjointMGSEDF v m k lam F = (Fintype.card G = v ∧ Fintype.card ι = m ∧
      (∀ i : ι, (F i).card = k i) ∧ ∀ i : ι, ∀ g : G,
        (∑ j ∈ (Finset.univ : Finset ι).erase i, mulDiffCount (F i) (F j) g) = lam i) := by
  rfl

@[to_additive (attr := simp, grind =) isNonDisjointMGSEDF_iff]
theorem isMulNonDisjointMGSEDF_iff {v m : ℕ} {k lam : ι → ℕ} {F : ι → Multiset G} :
    IsMulNonDisjointMGSEDF v m k lam F ↔ Fintype.card G = v ∧ Fintype.card ι = m ∧
      (∀ i : ι, (F i).card = k i) ∧ ∀ i : ι, ∀ g : G,
        (∑ j ∈ (Finset.univ : Finset ι).erase i, mulDiffCount (F i) (F j) g) = lam i := by
  rfl

/-- A family of multisets `F : ι → Multiset G` is a classical `(v, m; k; lam)`-*MGSEDF* if
`|G| = v`, `|ι| = m`, `(F i).card = k i`, the supports of `F i` are pairwise disjoint, and for each
`i : ι` and `g ≠ 1`, `∑_{j ≠ i} mulDiffCount (F i) (F j) g = lam i`. -/
@[to_additive IsClassicalMGSEDF
/-- A family of multisets `F : ι → Multiset G` in an additive group is a classical
`(v, m; k; lam)`-*MGSEDF* if `|G| = v`, `|ι| = m`, `(F i).card = k i`, the supports of `F i` are
pairwise disjoint, and for each `i : ι` and `g ≠ 0`,
`∑_{j ≠ i} addDiffCount (F i) (F j) g = lam i`. -/]
def IsMulClassicalMGSEDF (v m : ℕ) (k lam : ι → ℕ) (F : ι → Multiset G) : Prop :=
  Fintype.card G = v ∧ Fintype.card ι = m ∧ (∀ i : ι, (F i).card = k i) ∧
    _root_.Pairwise (fun i j ↦ Disjoint (F i) (F j)) ∧
    ∀ i : ι, ∀ g : G, g ≠ 1 →
      (∑ j ∈ (Finset.univ : Finset ι).erase i, mulDiffCount (F i) (F j) g) = lam i

@[to_additive isClassicalMGSEDF_def]
theorem isMulClassicalMGSEDF_def (v m : ℕ) (k lam : ι → ℕ) (F : ι → Multiset G) :
    IsMulClassicalMGSEDF v m k lam F = (Fintype.card G = v ∧ Fintype.card ι = m ∧
      (∀ i : ι, (F i).card = k i) ∧ _root_.Pairwise (fun i j ↦ Disjoint (F i) (F j)) ∧
      ∀ i : ι, ∀ g : G, g ≠ 1 →
        (∑ j ∈ (Finset.univ : Finset ι).erase i, mulDiffCount (F i) (F j) g) = lam i) := by
  rfl

@[to_additive (attr := simp, grind =) isClassicalMGSEDF_iff]
theorem isMulClassicalMGSEDF_iff {v m : ℕ} {k lam : ι → ℕ} {F : ι → Multiset G} :
    IsMulClassicalMGSEDF v m k lam F ↔ Fintype.card G = v ∧ Fintype.card ι = m ∧
      (∀ i : ι, (F i).card = k i) ∧ _root_.Pairwise (fun i j ↦ Disjoint (F i) (F j)) ∧
      ∀ i : ι, ∀ g : G, g ≠ 1 →
        (∑ j ∈ (Finset.univ : Finset ι).erase i, mulDiffCount (F i) (F j) g) = lam i := by
  rfl

end IndexedWithErase

section PairwiseDefs

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {ι : Type*} [Fintype ι]

/-- A family of multisets `F : ι → Multiset G` is a non-disjoint `(v, m; k)`-*MGPSEDF* if
`|G| = v`, `|ι| = m`, `(F i).card = k i`, and for all `i ≠ j` and `g : G`,
`mulDiffCount (F i) (F j) g = (k i * k j) / v`. -/
@[to_additive IsNonDisjointMGPSEDF
/-- A family of multisets `F : ι → Multiset G` in an additive group is a non-disjoint
`(v, m; k)`-*MGPSEDF* if `|G| = v`, `|ι| = m`, `(F i).card = k i`, and for all `i ≠ j` and `g : G`,
`addDiffCount (F i) (F j) g = (k i * k j) / v`. -/]
def IsMulNonDisjointMGPSEDF (v m : ℕ) (k : ι → ℕ) (F : ι → Multiset G) : Prop :=
  Fintype.card G = v ∧ Fintype.card ι = m ∧ (∀ i : ι, (F i).card = k i) ∧
    ∀ ⦃i j : ι⦄, i ≠ j → ∀ g : G, mulDiffCount (F i) (F j) g = (k i * k j) / v

@[to_additive isNonDisjointMGPSEDF_def]
theorem isMulNonDisjointMGPSEDF_def (v m : ℕ) (k : ι → ℕ) (F : ι → Multiset G) :
    IsMulNonDisjointMGPSEDF v m k F = (Fintype.card G = v ∧ Fintype.card ι = m ∧
      (∀ i : ι, (F i).card = k i) ∧
      ∀ ⦃i j : ι⦄, i ≠ j → ∀ g : G, mulDiffCount (F i) (F j) g = (k i * k j) / v) := by
  rfl

@[to_additive (attr := simp, grind =) isNonDisjointMGPSEDF_iff]
theorem isMulNonDisjointMGPSEDF_iff {v m : ℕ} {k : ι → ℕ} {F : ι → Multiset G} :
    IsMulNonDisjointMGPSEDF v m k F ↔ Fintype.card G = v ∧ Fintype.card ι = m ∧
      (∀ i : ι, (F i).card = k i) ∧
      ∀ ⦃i j : ι⦄, i ≠ j → ∀ g : G, mulDiffCount (F i) (F j) g = (k i * k j) / v := by
  rfl

/-- A family of multisets `F : ι → Multiset G` is a classical `(v, m; k)`-*MGPSEDF* if
`|G| = v`, `|ι| = m`, `(F i).card = k i`, the supports of `F i` are pairwise disjoint, and for all
`i ≠ j` there exists `lam` with `(v - 1) * lam = k i * k j` such that every `g ≠ 1` occurs `lam`
times in `Δ(F i, F j)`. -/
@[to_additive IsClassicalMGPSEDF
/-- A family of multisets `F : ι → Multiset G` in an additive group is a classical
`(v, m; k)`-*MGPSEDF* if `|G| = v`, `|ι| = m`, `(F i).card = k i`, the supports of `F i` are
pairwise disjoint, and for all `i ≠ j` there exists `lam` with `(v - 1) * lam = k i * k j` such that
every `g ≠ 0` occurs `lam` times in `Δ(F i, F j)`. -/]
def IsMulClassicalMGPSEDF (v m : ℕ) (k : ι → ℕ) (F : ι → Multiset G) : Prop :=
  Fintype.card G = v ∧ Fintype.card ι = m ∧ (∀ i : ι, (F i).card = k i) ∧
    _root_.Pairwise (fun i j ↦ Disjoint (F i) (F j)) ∧
    ∀ ⦃i j : ι⦄, i ≠ j → ∃ lam : ℕ, (v - 1) * lam = k i * k j ∧
      ∀ g : G, g ≠ 1 → mulDiffCount (F i) (F j) g = lam

@[to_additive isClassicalMGPSEDF_def]
theorem isMulClassicalMGPSEDF_def (v m : ℕ) (k : ι → ℕ) (F : ι → Multiset G) :
    IsMulClassicalMGPSEDF v m k F = (Fintype.card G = v ∧ Fintype.card ι = m ∧
      (∀ i : ι, (F i).card = k i) ∧ _root_.Pairwise (fun i j ↦ Disjoint (F i) (F j)) ∧
      ∀ ⦃i j : ι⦄, i ≠ j → ∃ lam : ℕ, (v - 1) * lam = k i * k j ∧
        ∀ g : G, g ≠ 1 → mulDiffCount (F i) (F j) g = lam) := by
  rfl

@[to_additive (attr := simp, grind =) isClassicalMGPSEDF_iff]
theorem isMulClassicalMGPSEDF_iff {v m : ℕ} {k : ι → ℕ} {F : ι → Multiset G} :
    IsMulClassicalMGPSEDF v m k F ↔ Fintype.card G = v ∧ Fintype.card ι = m ∧
      (∀ i : ι, (F i).card = k i) ∧ _root_.Pairwise (fun i j ↦ Disjoint (F i) (F j)) ∧
      ∀ ⦃i j : ι⦄, i ≠ j → ∃ lam : ℕ, (v - 1) * lam = k i * k j ∧
        ∀ g : G, g ≠ 1 → mulDiffCount (F i) (F j) g = lam := by
  rfl

/-- The `λ`-matrix `[a_{ij}]` of a non-disjoint MGPSEDF with multiset cardinalities `k : ι → ℕ` in
a group of order `v`, defined by `a_{ii} = 0` and `a_{ij} = (k i * k j) / v` for `i ≠ j`. -/
def mgpsedfLambdaMatrix {ι : Type*} [DecidableEq ι] (v : ℕ) (k : ι → ℕ) : Matrix ι ι ℕ :=
  Matrix.of fun i j ↦ if i = j then 0 else (k i * k j) / v

theorem mgpsedfLambdaMatrix_def {ι : Type*} [DecidableEq ι] (v : ℕ) (k : ι → ℕ) :
    mgpsedfLambdaMatrix v k = Matrix.of fun i j ↦ if i = j then 0 else (k i * k j) / v := by
  rfl

@[simp, grind =]
theorem mgpsedfLambdaMatrix_apply {ι : Type*} [DecidableEq ι] (v : ℕ) (k : ι → ℕ) (i j : ι) :
    mgpsedfLambdaMatrix v k i j = if i = j then 0 else (k i * k j) / v := by
  rfl

theorem mgpsedfLambdaMatrix_eq_gpsedfLambdaMatrix {ι : Type*} [DecidableEq ι]
    (v : ℕ) (k : ι → ℕ) :
    mgpsedfLambdaMatrix v k = Finset.gpsedfLambdaMatrix v k := by
  ext i j
  simp [Finset.gpsedfLambdaMatrix_apply]

end PairwiseDefs

end MGSEDFAndMGPSEDF

section HierarchyAndLifts

section WithoutDecidableEqIota

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {ι : Type*} [Fintype ι]

/-- In a non-disjoint `(v, m; k)`-MGPSEDF, `v` divides `k i * k j` for all `i ≠ j`. -/
@[to_additive dvd_mul
/-- In an additive non-disjoint `(v, m; k)`-MGPSEDF, `v` divides `k i * k j` for all `i ≠ j`. -/]
theorem IsMulNonDisjointMGPSEDF.dvd_mul {v m : ℕ} {k : ι → ℕ} {F : ι → Multiset G}
    (hF : IsMulNonDisjointMGPSEDF v m k F) {i j : ι} (hij : i ≠ j) : v ∣ k i * k j := by
  have hsum := sum_mulDiffCount (F i) (F j)
  have hconst : ∑ g : G, mulDiffCount (F i) (F j) g = v * ((k i * k j) / v) := by
    rw [Finset.sum_congr rfl fun g _ ↦ hF.2.2.2 hij g, Finset.sum_const, Finset.card_univ, hF.1,
      smul_eq_mul]
  rw [hF.2.2.1 i, hF.2.2.1 j] at hsum
  rw [← hsum, hconst]
  exact dvd_mul_right v _

/-- If for every `i ≠ j` there exists `lam` with `mulDiffCount (F i) (F j) g = lam` for all
`g : G`, then `F` is a non-disjoint `(v, m; k)`-MGPSEDF. -/
@[to_additive
/-- If for every `i ≠ j` there exists `lam` with `addDiffCount (F i) (F j) g = lam` for all
`g : G`, then `F` is an additive non-disjoint `(v, m; k)`-MGPSEDF. -/]
theorem IsMulNonDisjointMGPSEDF.of_const {v m : ℕ} {k : ι → ℕ} {F : ι → Multiset G}
    (hv : Fintype.card G = v) (hm : Fintype.card ι = m) (hk : ∀ i : ι, (F i).card = k i)
    (hdiff : ∀ ⦃i j : ι⦄, i ≠ j → ∃ lam : ℕ, ∀ g : G, mulDiffCount (F i) (F j) g = lam) :
    IsMulNonDisjointMGPSEDF v m k F := by
  refine ⟨hv, hm, hk, fun i j hij g ↦ ?_⟩
  rcases hdiff hij with ⟨lam, hlam⟩
  have hsum := sum_mulDiffCount (F i) (F j)
  have hconst : ∑ x : G, mulDiffCount (F i) (F j) x = v * lam := by
    rw [Finset.sum_congr rfl fun x _ ↦ hlam x, Finset.sum_const, Finset.card_univ, hv, smul_eq_mul]
  rw [hk i, hk j, hconst] at hsum
  have hvpos : 0 < v := hv ▸ Fintype.card_pos
  have hdiv : lam = (k i * k j) / v := by rw [← hsum, Nat.mul_div_right _ hvpos]
  rw [hlam g, hdiv]

/-- Pairwise characterization of a non-disjoint `(v, m; k)`-MGPSEDF (`2 ≤ m`). -/
@[to_additive isNonDisjointMGPSEDF_iff_pair
/-- Pairwise characterization of an additive non-disjoint `(v, m; k)`-MGPSEDF (`2 ≤ m`). -/]
theorem isMulNonDisjointMGPSEDF_iff_pair {v m : ℕ} {k : ι → ℕ} {F : ι → Multiset G}
    (hv : Fintype.card G = v) (hm : Fintype.card ι = m) (hm2 : 2 ≤ m) :
    IsMulNonDisjointMGPSEDF v m k F ↔
      ∀ ⦃i j : ι⦄, i ≠ j → IsMulNonDisjointMGPSEDF v 2 ![k i, k j] ![F i, F j] := by
  constructor
  · intro hF i j hij
    refine ⟨hv, Fintype.card_fin 2, fun r ↦ by fin_cases r <;> exact hF.2.2.1 _,
      fun r s hrs g ↦ ?_⟩
    fin_cases r <;> fin_cases s
    · exact False.elim (hrs rfl)
    · simpa using hF.2.2.2 hij g
    · simpa [Nat.mul_comm] using hF.2.2.2 hij.symm g
    · exact False.elim (hrs rfl)
  · intro hpair
    have hnt : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    refine ⟨hv, hm, fun i ↦ ?_, fun i j hij g ↦ ?_⟩
    · obtain ⟨j, hij⟩ := exists_ne i
      simpa using (hpair hij.symm).2.2.1 0
    · simpa using (hpair hij).2.2.2 Fin.zero_ne_one g

end WithoutDecidableEqIota

section WithDecidableEqIota

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Every non-disjoint `(v, m; k)`-MGPSEDF is a non-disjoint MGSEDF with
`lam i = ∑ j ∈ Finset.univ.erase i, (k i * k j) / v`. -/
@[to_additive isNonDisjointMGSEDF
/-- Every additive non-disjoint `(v, m; k)`-MGPSEDF is an additive non-disjoint MGSEDF with
`lam i = ∑ j ∈ Finset.univ.erase i, (k i * k j) / v`. -/]
theorem IsMulNonDisjointMGPSEDF.isMulNonDisjointMGSEDF {v m : ℕ} {k : ι → ℕ}
    {F : ι → Multiset G} (hF : IsMulNonDisjointMGPSEDF v m k F) :
    IsMulNonDisjointMGSEDF v m k
      (fun i ↦ ∑ j ∈ (Finset.univ : Finset ι).erase i, (k i * k j) / v) F :=
  ⟨hF.1, hF.2.1, hF.2.2.1, fun _ g ↦ Finset.sum_congr rfl fun _ hj ↦
    hF.2.2.2 (Finset.mem_erase.mp hj).1.symm g⟩

/-- Every classical `(v, m; k)`-MGPSEDF is a classical MGSEDF with
`lam i = if 1 < v then ∑ j ∈ Finset.univ.erase i, (k i * k j) / (v - 1) else 0`. -/
@[to_additive isClassicalMGSEDF
/-- Every additive classical `(v, m; k)`-MGPSEDF is an additive classical MGSEDF with
`lam i = if 1 < v then ∑ j ∈ Finset.univ.erase i, (k i * k j) / (v - 1) else 0`. -/]
theorem IsMulClassicalMGPSEDF.isMulClassicalMGSEDF {v m : ℕ} {k : ι → ℕ}
    {F : ι → Multiset G} (hF : IsMulClassicalMGPSEDF v m k F) :
    IsMulClassicalMGSEDF v m k
      (fun i ↦ if 1 < v then ∑ j ∈ (Finset.univ : Finset ι).erase i, (k i * k j) / (v - 1)
        else 0)
      F := by
  refine ⟨hF.1, hF.2.1, hF.2.2.1, hF.2.2.2.1, fun i g hg ↦ ?_⟩
  by_cases hv : 1 < v
  · simp only [hv, ↓reduceIte]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rcases hF.2.2.2.2 (Finset.mem_erase.mp hj).1.symm with ⟨lam, hmul, hcnt⟩
    have hdiv : lam = (k i * k j) / (v - 1) := by rw [← hmul, Nat.mul_div_right _ (by omega)]
    rw [hcnt g hg, hdiv]
  · exfalso
    have hle : Fintype.card G ≤ 1 := hF.1 ▸ not_lt.mp hv
    have _ : Subsingleton G := Fintype.card_le_one_iff_subsingleton.mp hle
    exact hg (Subsingleton.elim g 1)

/-- A `2`-block non-disjoint `(v, 2; k; lam)`-MGSEDF is a non-disjoint `(v, 2; k)`-MGPSEDF with
equal `lam` parameters across both blocks. -/
@[to_additive isNonDisjointMGPSEDF_of_card_two
/-- A `2`-block additive non-disjoint `(v, 2; k; lam)`-MGSEDF is a non-disjoint
`(v, 2; k)`-MGPSEDF with equal `lam` parameters across both blocks. -/]
theorem IsMulNonDisjointMGSEDF.isMulNonDisjointMGPSEDF_of_card_two {v : ℕ} {k lam : ι → ℕ}
    {F : ι → Multiset G} (hF : IsMulNonDisjointMGSEDF v 2 k lam F) :
    IsMulNonDisjointMGPSEDF v 2 k F ∧ ∀ i j : ι, lam i = lam j := by
  have hdiff : ∀ ⦃i j : ι⦄, i ≠ j → ∀ g : G, mulDiffCount (F i) (F j) g = lam i := by
    intro i j hij g
    have hcard : ((Finset.univ : Finset ι).erase i).card = 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, hF.2.1]
    rcases Finset.card_eq_one.mp hcard with ⟨j', hj'⟩
    have hjmem : j ∈ (Finset.univ : Finset ι).erase i :=
      Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
    rw [hj', Finset.mem_singleton] at hjmem
    have hsum := hF.2.2.2 i g
    rw [hj', Finset.sum_singleton, ← hjmem] at hsum
    exact hsum
  refine ⟨IsMulNonDisjointMGPSEDF.of_const hF.1 hF.2.1 hF.2.2.1
    fun i j hij ↦ ⟨lam i, hdiff hij⟩, fun i j ↦ ?_⟩
  by_cases hij : i = j
  · subst hij; rfl
  · have hsum_i := sum_mulDiffCount (F i) (F j)
    have hsum_j := sum_mulDiffCount (F j) (F i)
    have ci : ∑ g : G, mulDiffCount (F i) (F j) g = v * lam i := by
      rw [Finset.sum_congr rfl fun g _ ↦ hdiff hij g, Finset.sum_const, Finset.card_univ, hF.1,
        smul_eq_mul]
    have cj : ∑ g : G, mulDiffCount (F j) (F i) g = v * lam j := by
      rw [Finset.sum_congr rfl fun g _ ↦ hdiff (Ne.symm hij) g, Finset.sum_const, Finset.card_univ,
        hF.1, smul_eq_mul]
    rw [ci] at hsum_i; rw [cj] at hsum_j
    have hmul : v * lam i = v * lam j := by rw [hsum_i, hsum_j, Nat.mul_comm]
    exact Nat.mul_left_cancel (hF.1 ▸ Fintype.card_pos) hmul

end WithDecidableEqIota

section Transport

variable {G H : Type*} [Group G] [Fintype G] [DecidableEq G]
  [Group H] [Fintype H] [DecidableEq H] {ι : Type*} [Fintype ι]

/-- Transporting across `e : G ≃* H` preserves and reflects `Multiset.IsMulNonDisjointMGPSEDF`. -/
@[to_additive AddEquiv.isNonDisjointMGPSEDF_map_iff
/-- Transporting across `e : G ≃+ H` preserves and reflects `Multiset.IsNonDisjointMGPSEDF`. -/]
theorem _root_.MulEquiv.isMulNonDisjointMGPSEDF_map_iff (e : G ≃* H)
    {v m : ℕ} {k : ι → ℕ} {F : ι → Multiset G} :
    IsMulNonDisjointMGPSEDF v m k (fun i ↦ (F i).map e) ↔ IsMulNonDisjointMGPSEDF v m k F := by
  have hcard : Fintype.card H = Fintype.card G := Fintype.card_congr e.toEquiv.symm
  simp only [isMulNonDisjointMGPSEDF_iff, hcard, card_map]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  constructor
  · intro h i j hij g
    simpa only [mulDiffCount_map_mulEquiv] using h hij (e g)
  · intro h i j hij g'
    have heq : g' = e (e.symm g') := (e.apply_symm_apply g').symm
    have h1 := h hij (e.symm g')
    simpa only [← mulDiffCount_map_mulEquiv e, ← heq] using h1

end Transport

end HierarchyAndLifts

end Multiset

namespace Finset

section Lifts

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {ι : Type*} [Fintype ι]

/-- Lifting a `Finset` non-disjoint GPSEDF `F` to `fun i ↦ (F i).val` yields a non-disjoint
MGPSEDF. -/
@[to_additive isNonDisjointMGPSEDF
/-- Lifting an additive `Finset` non-disjoint GPSEDF `F` to `fun i ↦ (F i).val` yields an
additive non-disjoint MGPSEDF. -/]
theorem IsMulNonDisjointGPSEDF.isMulNonDisjointMGPSEDF {v m : ℕ} {k : ι → ℕ}
    {F : ι → Finset G} (hF : IsMulNonDisjointGPSEDF v m k F) :
    Multiset.IsMulNonDisjointMGPSEDF v m k (fun i ↦ (F i).val) := by
  rw [isMulNonDisjointGPSEDF_iff] at hF
  exact ⟨hF.1, hF.2.1, hF.2.2.1, fun i j hij g ↦ by
    simpa only [← mulDiffCount_eq_multiset_mulDiffCount] using hF.2.2.2 hij g⟩

/-- Lifting a `Finset` classical GPSEDF `F` to `fun i ↦ (F i).val` yields a classical MGPSEDF.
-/
@[to_additive isClassicalMGPSEDF
/-- Lifting an additive `Finset` classical GPSEDF `F` to `fun i ↦ (F i).val` yields an
additive classical MGPSEDF. -/]
theorem IsMulGeneralizedPairwiseStrongEDF.isMulClassicalMGPSEDF {v m : ℕ} {k : ι → ℕ}
    {F : ι → Finset G} (hF : IsMulGeneralizedPairwiseStrongEDF v m k F) :
    Multiset.IsMulClassicalMGPSEDF v m k (fun i ↦ (F i).val) := by
  rw [isMulGeneralizedPairwiseStrongEDF_iff] at hF
  refine ⟨hF.1, hF.2.1, hF.2.2.1,
    (fun _ _ hij ↦ Multiset.disjoint_left.mpr (by
      intro _ hx hxt
      exact disjoint_left.mp (hF.2.2.2.1 hij) hx hxt)),
    fun i j hij ↦ let ⟨lam, hm, hd⟩ := hF.2.2.2.2 hij
      ⟨lam, hm, fun g hg ↦ ?_⟩⟩
  simpa only [← mulDiffCount_eq_multiset_mulDiffCount] using hd g hg

/-- Lifting a `Finset` non-disjoint GSEDF `F` to `fun i ↦ (F i).val` yields a non-disjoint
MGSEDF. -/
@[to_additive isNonDisjointMGSEDF
/-- Lifting an additive `Finset` non-disjoint GSEDF `F` to `fun i ↦ (F i).val` yields an
additive non-disjoint MGSEDF. -/]
theorem IsMulNonDisjointGSEDF.isMulNonDisjointMGSEDF [DecidableEq ι] {v m : ℕ} {k lam : ι → ℕ}
    {F : ι → Finset G} (hF : IsMulNonDisjointGSEDF v m k lam F) :
    Multiset.IsMulNonDisjointMGSEDF v m k lam (fun i ↦ (F i).val) := by
  rw [isMulNonDisjointGSEDF_iff] at hF
  exact ⟨hF.1, hF.2.1, hF.2.2.1, fun i g ↦ by
    simpa only [← mulDiffCount_eq_multiset_mulDiffCount] using hF.2.2.2 i g⟩

/-- Lifting a `Finset` classical GSEDF `F` to `fun i ↦ (F i).val` yields a classical MGSEDF. -/
@[to_additive isClassicalMGSEDF
/-- Lifting an additive `Finset` classical GSEDF `F` to `fun i ↦ (F i).val` yields an
additive classical MGSEDF. -/]
theorem IsMulGeneralizedStrongEDF.isMulClassicalMGSEDF [DecidableEq ι] {v m : ℕ} {k lam : ι → ℕ}
    {F : ι → Finset G} (hF : IsMulGeneralizedStrongEDF v m k lam F) :
    Multiset.IsMulClassicalMGSEDF v m k lam (fun i ↦ (F i).val) := by
  rw [isMulGeneralizedStrongEDF_iff] at hF
  refine ⟨hF.1, hF.2.1, hF.2.2.1,
    (fun _ _ hij ↦ Multiset.disjoint_left.mpr (by
      intro _ hx hxt
      exact disjoint_left.mp (hF.2.2.2.1 hij) hx hxt)),
    fun i g hg ↦ ?_⟩
  simpa only [← mulDiffCount_eq_multiset_mulDiffCount] using hF.2.2.2.2 i g hg

end Lifts

section TwoBlockUnionChar

private lemma finTwo_eq_zero_or_one (r : Fin 2) : r = 0 ∨ r = 1 := by
  fin_cases r <;> simp

private lemma biUnion_val_eq_sum {α β : Type*} [DecidableEq β]
    (s : Finset α) (F : α → Finset β)
    (hdisj : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → Disjoint (F a) (F b)) :
    (s.biUnion F).val = ∑ j ∈ s, (F j).val := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hdisj_s : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → Disjoint (F x) (F y) := fun x hx y hy hxy ↦
      hdisj x (mem_insert_of_mem hx) y (mem_insert_of_mem hy) hxy
    have hadisj : Disjoint (F a) (s.biUnion F) :=
      (disjoint_biUnion_right (F a) s F).mpr fun b hb ↦
        hdisj a (mem_insert_self a s) b (mem_insert_of_mem hb) fun heq ↦ ha (heq ▸ hb)
    rw [biUnion_insert, sum_insert ha, ← ih hdisj_s,
      ← disjUnion_eq_union (F a) (s.biUnion F) hadisj, disjUnion_val]

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **2-block reduction of non-disjoint GSEDFs**: for a family `F : ι → Finset G` (`|G| = v`,
`|ι| = m`, `#(F i) = k i`), `F` is a non-disjoint `(v, m; k; lam)`-GSEDF (with
`lam i = (k i * ∑ j ∈ univ.erase i, k j) / v`) if and only if for every `i : ι`, the two-element
multiset family `{ (F i).val, ∑ j ∈ univ.erase i, (F j).val }` is a non-disjoint MGPSEDF. -/
@[to_additive isNonDisjointGSEDF_iff_biUnion_mgpsedf
/-- **2-block reduction of additive non-disjoint GSEDFs**: for a family `F : ι → Finset G`
(`|G| = v`, `|ι| = m`, `#(F i) = k i`), `F` is an additive non-disjoint `(v, m; k; lam)`-GSEDF
(with `lam i = (k i * ∑ j ∈ univ.erase i, k j) / v`) if and only if for every `i : ι`, the
two-element multiset family `{ (F i).val, ∑ j ∈ univ.erase i, (F j).val }` is an additive
non-disjoint MGPSEDF. -/]
theorem isMulNonDisjointGSEDF_iff_biUnion_mgpsedf {v m : ℕ} {k : ι → ℕ} {F : ι → Finset G}
    (hv : Fintype.card G = v) (hm : Fintype.card ι = m) (hk : ∀ i : ι, #(F i) = k i) :
    IsMulNonDisjointGSEDF v m k
        (fun i ↦ (k i * ∑ j ∈ (univ : Finset ι).erase i, k j) / v) F ↔
      ∀ i : ι, Multiset.IsMulNonDisjointMGPSEDF v 2
        ![k i, ∑ j ∈ (univ : Finset ι).erase i, k j]
        ![(F i).val, ∑ j ∈ (univ : Finset ι).erase i, (F j).val] := by
  have hsum_card (i : ι) :
      (∑ j ∈ (univ : Finset ι).erase i, (F j).val).card =
        ∑ j ∈ (univ : Finset ι).erase i, k j := by
    rw [Multiset.card_sum]
    exact sum_congr rfl fun j _ ↦ hk j
  have hdiff_eq (i : ι) (g : G) :
      Multiset.mulDiffCount (F i).val (∑ j ∈ (univ : Finset ι).erase i, (F j).val) g =
        ∑ j ∈ (univ : Finset ι).erase i, mulDiffCount (F i) (F j) g := by
    rw [Multiset.mulDiffCount_sum_right]
    exact sum_congr rfl fun j _ ↦ (mulDiffCount_eq_multiset_mulDiffCount (F i) (F j) g).symm
  rw [isMulNonDisjointGSEDF_iff]
  constructor
  · intro hF i
    refine ⟨hv, Fintype.card_fin 2, fun r ↦ ?_, fun r s hrs g ↦ ?_⟩
    · rcases finTwo_eq_zero_or_one r with rfl | rfl
      · exact hk i
      · exact hsum_card i
    · rcases finTwo_eq_zero_or_one r with rfl | rfl <;>
        rcases finTwo_eq_zero_or_one s with rfl | rfl
      · exact absurd rfl hrs
      · simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, hdiff_eq i g] using hF.2.2.2 i g
      · dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [← inv_inv g, Multiset.mulDiffCount_inv_comm, hdiff_eq i g⁻¹, Nat.mul_comm]
        exact hF.2.2.2 i g⁻¹
      · exact absurd rfl hrs
  · intro hpair
    refine ⟨hv, hm, hk, fun i g ↦ ?_⟩
    have h01 := (hpair i).2.2.2 Fin.zero_ne_one g
    simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, hdiff_eq i g] using h01

/-- **2-block reduction of additive classical GSEDFs**: for a family `F : ι → Finset G` (`|G| = v`,
`|ι| = m`, `#(F i) = k i`), `F` is an additive classical `(v, m; k; lam)`-GSEDF iff for each
`i : ι`, `{ F i, (univ.erase i).biUnion F }` is an additive classical 2-block GSEDF with parameters
`lam i`. -/
theorem isGeneralizedStrongEDF_iff_biUnion_gsedf {H : Type*} [AddGroup H] [Fintype H]
    [DecidableEq H] {v m : ℕ} {k lam : ι → ℕ} {F : ι → Finset H}
    (hv : Fintype.card H = v) (hm : Fintype.card ι = m) (hk : ∀ i : ι, #(F i) = k i) :
    IsGeneralizedStrongEDF v m k lam F ↔
      ∀ i : ι, IsGeneralizedStrongEDF v 2 ![k i, ∑ j ∈ (univ : Finset ι).erase i, k j]
        (fun _ ↦ lam i) ![F i, (univ.erase i).biUnion F] := by
  constructor
  · intro hF i
    rw [isGeneralizedStrongEDF_iff] at hF
    have hdisj_i : Disjoint (F i) ((univ.erase i).biUnion F) :=
      (disjoint_biUnion_right (F i) (univ.erase i) F).mpr
        fun j hj ↦ hF.2.2.2.1 (mem_erase.mp hj).1.symm
    have hcard_u : #((univ.erase i).biUnion F) = ∑ j ∈ (univ : Finset ι).erase i, k j := by
      rw [card_biUnion fun a _ b _ hab ↦ hF.2.2.2.1 hab]
      exact sum_congr rfl fun j _ ↦ hk j
    have hdiff_sum (g : H) :
        addDiffCount (F i) ((univ.erase i).biUnion F) g =
          ∑ j ∈ (univ : Finset ι).erase i, addDiffCount (F i) (F j) g := by
      rw [addDiffCount_eq_multiset_addDiffCount,
        biUnion_val_eq_sum (univ.erase i) F fun _ _ _ _ hab ↦ hF.2.2.2.1 hab,
        Multiset.addDiffCount_sum_right]
      exact sum_congr rfl fun j _ ↦ (addDiffCount_eq_multiset_addDiffCount (F i) (F j) g).symm
    rw [isGeneralizedStrongEDF_iff]
    refine ⟨hv, Fintype.card_fin 2, fun r ↦ ?_, fun r s hrs ↦ ?_, fun r g hg ↦ ?_⟩
    · rcases finTwo_eq_zero_or_one r with rfl | rfl
      · exact hk i
      · exact hcard_u
    · rcases finTwo_eq_zero_or_one r with rfl | rfl <;>
        rcases finTwo_eq_zero_or_one s with rfl | rfl
      · exact absurd rfl hrs
      · exact hdisj_i
      · exact hdisj_i.symm
      · exact absurd rfl hrs
    · rcases finTwo_eq_zero_or_one r with rfl | rfl
      · have h1 : ((univ : Finset (Fin 2)).erase 0) = {1} := by decide
        rw [h1, sum_singleton]
        dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [hdiff_sum g]
        exact hF.2.2.2.2 i g hg
      · have h0 : ((univ : Finset (Fin 2)).erase 1) = {0} := by decide
        rw [h0, sum_singleton]
        dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [← neg_neg g, addDiffCount_neg_comm, hdiff_sum (-g)]
        exact hF.2.2.2.2 i (-g) (neg_ne_zero.mpr hg)
  · intro hpair
    have hdisj : Pairwise fun i j ↦ Disjoint (F i) (F j) := by
      intro i j hij
      have hi := (isGeneralizedStrongEDF_iff).mp (hpair i)
      have hdisj_i : Disjoint (F i) ((univ.erase i).biUnion F) :=
        hi.2.2.2.1 Fin.zero_ne_one
      exact hdisj_i.mono_right (subset_biUnion_of_mem F (mem_erase.mpr ⟨hij.symm, mem_univ j⟩))
    rw [isGeneralizedStrongEDF_iff]
    refine ⟨hv, hm, hk, hdisj, fun i g hg ↦ ?_⟩
    have hdiff_sum :
        addDiffCount (F i) ((univ.erase i).biUnion F) g =
          ∑ j ∈ (univ : Finset ι).erase i, addDiffCount (F i) (F j) g := by
      rw [addDiffCount_eq_multiset_addDiffCount,
        biUnion_val_eq_sum (univ.erase i) F fun _ _ _ _ hab ↦ hdisj hab,
        Multiset.addDiffCount_sum_right]
      exact sum_congr rfl fun j _ ↦ (addDiffCount_eq_multiset_addDiffCount (F i) (F j) g).symm
    have h1 : ((univ : Finset (Fin 2)).erase 0) = {1} := by decide
    have h0 := ((isGeneralizedStrongEDF_iff).mp (hpair i)).2.2.2.2 0 g hg
    rw [h1, sum_singleton] at h0
    dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0
    rwa [← hdiff_sum]

/-- **2-block reduction of classical GSEDFs**: for a family `F : ι → Finset G` (`|G| = v`,
`|ι| = m`, `#(F i) = k i`), `F` is a classical `(v, m; k; lam)`-GSEDF iff for each `i : ι`,
`{ F i, (univ.erase i).biUnion F }` is a classical 2-block GSEDF with parameters `lam i`. -/
@[to_additive existing isGeneralizedStrongEDF_iff_biUnion_gsedf]
theorem isMulGeneralizedStrongEDF_iff_biUnion_gsedf {v m : ℕ} {k lam : ι → ℕ}
    {F : ι → Finset G} (hv : Fintype.card G = v) (hm : Fintype.card ι = m)
    (hk : ∀ i : ι, #(F i) = k i) :
    IsMulGeneralizedStrongEDF v m k lam F ↔
      ∀ i : ι, IsMulGeneralizedStrongEDF v 2 ![k i, ∑ j ∈ (univ : Finset ι).erase i, k j]
        (fun _ ↦ lam i) ![F i, (univ.erase i).biUnion F] := by
  constructor
  · intro hF i
    rw [isMulGeneralizedStrongEDF_iff] at hF
    have hdisj_i : Disjoint (F i) ((univ.erase i).biUnion F) :=
      (disjoint_biUnion_right (F i) (univ.erase i) F).mpr
        fun j hj ↦ hF.2.2.2.1 (mem_erase.mp hj).1.symm
    have hcard_u : #((univ.erase i).biUnion F) = ∑ j ∈ (univ : Finset ι).erase i, k j := by
      rw [card_biUnion fun a _ b _ hab ↦ hF.2.2.2.1 hab]
      exact sum_congr rfl fun j _ ↦ hk j
    have hdiff_sum (g : G) :
        mulDiffCount (F i) ((univ.erase i).biUnion F) g =
          ∑ j ∈ (univ : Finset ι).erase i, mulDiffCount (F i) (F j) g := by
      rw [mulDiffCount_eq_multiset_mulDiffCount,
        biUnion_val_eq_sum (univ.erase i) F fun _ _ _ _ hab ↦ hF.2.2.2.1 hab,
        Multiset.mulDiffCount_sum_right]
      exact sum_congr rfl fun j _ ↦ (mulDiffCount_eq_multiset_mulDiffCount (F i) (F j) g).symm
    rw [isMulGeneralizedStrongEDF_iff]
    refine ⟨hv, Fintype.card_fin 2, fun r ↦ ?_, fun r s hrs ↦ ?_, fun r g hg ↦ ?_⟩
    · rcases finTwo_eq_zero_or_one r with rfl | rfl
      · exact hk i
      · exact hcard_u
    · rcases finTwo_eq_zero_or_one r with rfl | rfl <;>
        rcases finTwo_eq_zero_or_one s with rfl | rfl
      · exact absurd rfl hrs
      · exact hdisj_i
      · exact hdisj_i.symm
      · exact absurd rfl hrs
    · rcases finTwo_eq_zero_or_one r with rfl | rfl
      · have h1 : ((univ : Finset (Fin 2)).erase 0) = {1} := by decide
        rw [h1, sum_singleton]
        dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [hdiff_sum g]
        exact hF.2.2.2.2 i g hg
      · have h0 : ((univ : Finset (Fin 2)).erase 1) = {0} := by decide
        rw [h0, sum_singleton]
        dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [← inv_inv g, mulDiffCount_inv_comm, hdiff_sum g⁻¹]
        exact hF.2.2.2.2 i g⁻¹ (inv_ne_one.mpr hg)
  · intro hpair
    have hdisj : Pairwise fun i j ↦ Disjoint (F i) (F j) := by
      intro i j hij
      have hi := (isMulGeneralizedStrongEDF_iff).mp (hpair i)
      have hdisj_i : Disjoint (F i) ((univ.erase i).biUnion F) :=
        hi.2.2.2.1 Fin.zero_ne_one
      exact hdisj_i.mono_right (subset_biUnion_of_mem F (mem_erase.mpr ⟨hij.symm, mem_univ j⟩))
    rw [isMulGeneralizedStrongEDF_iff]
    refine ⟨hv, hm, hk, hdisj, fun i g hg ↦ ?_⟩
    have hdiff_sum :
        mulDiffCount (F i) ((univ.erase i).biUnion F) g =
          ∑ j ∈ (univ : Finset ι).erase i, mulDiffCount (F i) (F j) g := by
      rw [mulDiffCount_eq_multiset_mulDiffCount,
        biUnion_val_eq_sum (univ.erase i) F fun _ _ _ _ hab ↦ hdisj hab,
        Multiset.mulDiffCount_sum_right]
      exact sum_congr rfl fun j _ ↦ (mulDiffCount_eq_multiset_mulDiffCount (F i) (F j) g).symm
    have h1 : ((univ : Finset (Fin 2)).erase 0) = {1} := by decide
    have h0 := ((isMulGeneralizedStrongEDF_iff).mp (hpair i)).2.2.2.2 0 g hg
    rw [h1, sum_singleton] at h0
    dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0
    rwa [← hdiff_sum]

end TwoBlockUnionChar

end Finset

namespace Multiset

section AbelianCollapse

open scoped ComplexConjugate

private lemma sum_addDiffCount_mul_addChar_singleton {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] (a : G) (B : Multiset G) (ψ : AddChar G ℂ) :
    ∑ g : G, (addDiffCount ({a} : Multiset G) B g : ℂ) * ψ (-g) =
      ψ (-a) * star (B.map fun b ↦ ψ (-b)).sum := by
  induction B using Multiset.induction_on with
  | empty => simp
  | @cons b B ihB =>
    simp only [addDiffCount_cons_right, Nat.cast_add, add_mul, Finset.sum_add_distrib, ihB,
      map_cons, sum_cons, star_add, mul_add]
    congr 1
    simp only [addDiffCount_singleton]
    have hterm : ∑ g : G, ((if a + -b = g then 1 else 0 : ℕ) : ℂ) * ψ (-g) = ψ (-(a + -b)) := by
      have hrw : ∀ g : G, ((if a + -b = g then 1 else 0 : ℕ) : ℂ) * ψ (-g) =
          if g = a + -b then ψ (-g) else 0 := by
        intro g
        by_cases hg : a + -b = g
        · simp [hg]
        · have hne : g ≠ a + -b := fun h ↦ hg h.symm
          simp [hg, hne]
      simp only [hrw, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hconj : star (ψ (-b)) = ψ b := by
      rw [RCLike.star_def, ← AddChar.inv_apply_eq_conj, ← ψ.map_neg_eq_inv, neg_neg]
    rw [hterm, hconj, neg_add_rev, neg_neg, add_comm, ψ.map_add_eq_mul]

private lemma sum_addDiffCount_mul_addChar {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] (A B : Multiset G) (ψ : AddChar G ℂ) :
    ∑ g : G, (addDiffCount A B g : ℂ) * ψ (-g) =
      (A.map fun a ↦ ψ (-a)).sum * star (B.map fun b ↦ ψ (-b)).sum := by
  induction A using Multiset.induction_on with
  | empty => simp
  | @cons a A ihA =>
    simp only [addDiffCount_cons_left, Nat.cast_add, add_mul, Finset.sum_add_distrib,
      sum_addDiffCount_mul_addChar_singleton, ihA, map_cons, sum_cons]

private lemma sum_addChar_neg_eq_zero {G : Type*} [AddCommGroup G] [Fintype G]
    {ψ : AddChar G ℂ} (hψ : ψ ≠ 0) : ∑ g : G, ψ (-g) = 0 := by
  rw [Fintype.sum_equiv (Equiv.neg G) (fun g ↦ ψ (-g)) (fun g ↦ ψ g) fun _ ↦ rfl]
  simpa [AddChar.sum_eq_ite] using hψ

/-- **Abelian pairwise collapse for non-disjoint MGSEDFs**: in any finite additive abelian group
`G`, every non-disjoint `(v, m; k; lam)`-MGSEDF is automatically a non-disjoint `(v, m; k)`-MGPSEDF.
-/
theorem IsNonDisjointMGSEDF.isNonDisjointMGPSEDF_of_addCommGroup {G : Type*} [AddCommGroup G]
    [Fintype G] [DecidableEq G] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {v m : ℕ} {k lam : ι → ℕ} {F : ι → Multiset G} (hF : IsNonDisjointMGSEDF v m k lam F) :
    IsNonDisjointMGPSEDF v m k F := by
  refine IsNonDisjointMGPSEDF.of_const hF.1 hF.2.1 hF.2.2.1 fun i j hij ↦ ?_
  have hchar (ψ : AddChar G ℂ) (hψ : ψ ≠ 0) :
      ((F i).map fun a ↦ ψ (-a)).sum * star ((F j).map fun b ↦ ψ (-b)).sum = 0 := by
    let W : ι → ℂ := fun r ↦ ((F r).map fun a ↦ ψ (-a)).sum
    have hrow : ∀ r : ι, W r = 0 ∨ ∑ s ∈ (Finset.univ : Finset ι).erase r, W s = 0 := by
      intro r
      have hprod : W r * ∑ s ∈ (Finset.univ : Finset ι).erase r, star (W s) = 0 := by
        calc W r * ∑ s ∈ (Finset.univ : Finset ι).erase r, star (W s)
            = ∑ s ∈ (Finset.univ : Finset ι).erase r, W r * star (W s) := Finset.mul_sum _ _ _
          _ = ∑ s ∈ (Finset.univ : Finset ι).erase r,
                ∑ g : G, (addDiffCount (F r) (F s) g : ℂ) * ψ (-g) := by
              refine Finset.sum_congr rfl fun s _ ↦
                (sum_addDiffCount_mul_addChar (F r) (F s) ψ).symm
          _ = ∑ g : G, (∑ s ∈ (Finset.univ : Finset ι).erase r,
                (addDiffCount (F r) (F s) g : ℂ)) * ψ (-g) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun g _ ↦ by rw [Finset.sum_mul]
          _ = ∑ g : G, (lam r : ℂ) * ψ (-g) := by
              refine Finset.sum_congr rfl fun g _ ↦ ?_
              norm_cast
              rw [hF.2.2.2 r g]
          _ = (lam r : ℂ) * ∑ g : G, ψ (-g) := (Finset.mul_sum _ _ _).symm
          _ = 0 := by rw [sum_addChar_neg_eq_zero hψ, mul_zero]
      rcases mul_eq_zero.mp hprod with hz | hs
      · exact Or.inl hz
      · right
        have hst := congrArg star hs
        simpa [star_sum, star_zero] using hst
    let S : ℂ := ∑ r : ι, W r
    let supp : Finset ι := Finset.univ.filter (fun r : ι ↦ W r ≠ 0)
    have hmemS : ∀ r ∈ supp, W r = S := by
      intro r hr
      have hr0 : W r ≠ 0 := (Finset.mem_filter.mp hr).2
      have herase := (hrow r).resolve_left hr0
      have hadd := Finset.add_sum_erase (Finset.univ : Finset ι) W (Finset.mem_univ r)
      dsimp only [S]
      rw [← hadd, herase, add_zero]
    have hS_eq : S = (supp.card : ℂ) * S := by
      have hsub : ∑ r ∈ Finset.univ, W r = ∑ r ∈ supp, W r := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun r _ hr ↦ ?_
        simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hr
        exact hr
      calc S = ∑ r ∈ supp, W r := hsub
        _ = ∑ _r ∈ supp, S := Finset.sum_congr rfl hmemS
        _ = (supp.card : ℂ) * S := by rw [Finset.sum_const, nsmul_eq_mul]
    have hcard_le : supp.card ≤ 1 := by
      by_contra hgt
      have h2 : 2 ≤ supp.card := by omega
      have hne : ((supp.card : ℂ) - 1) ≠ 0 := by
        intro h0
        have h1 : supp.card = 1 := by exact_mod_cast sub_eq_zero.mp h0
        omega
      have hS0 : ((supp.card : ℂ) - 1) * S = 0 := by linear_combination -hS_eq
      have hSz : S = 0 := (mul_eq_zero.mp hS0).resolve_left hne
      obtain ⟨r, hr⟩ := Finset.card_pos.mp (by omega : 0 < supp.card)
      have hr0 := (Finset.mem_filter.mp hr).2
      exact hr0 ((hmemS r hr).trans hSz)
    by_cases hi : i ∈ supp
    · have hj : j ∉ supp := fun hj ↦ by
        rcases Finset.card_le_one.mp hcard_le i hi j hj with heq
        exact hij heq
      have hj0 : W j = 0 := by
        simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hj
        exact hj
      change W i * star (W j) = 0
      rw [hj0, star_zero, mul_zero]
    · have hi0 : W i = 0 := by
        simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
        exact hi
      change W i * star (W j) = 0
      rw [hi0, zero_mul]
  let d : G → ℂ := fun g ↦ (addDiffCount (F i) (F j) g : ℂ) - ((k i * k j : ℂ) / (v : ℂ))
  have hdft_zero : AddChar.dft d = 0 := by
    ext ψ
    rw [AddChar.dft_apply, Pi.zero_apply]
    dsimp only [d]
    simp_rw [smul_eq_mul, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    have hvpos : (v : ℂ) ≠ 0 := by
      have hp : 0 < v := hF.1 ▸ Fintype.card_pos
      exact Nat.cast_ne_zero.mpr hp.ne'
    by_cases hψ : ψ = 0
    · subst hψ
      have hsum : ∑ x : G, (addDiffCount (F i) (F j) x : ℂ) = (k i * k j : ℂ) := by
        norm_cast
        rw [sum_addDiffCount, hF.2.2.1 i, hF.2.2.1 j]
      have hcard : ∑ _x : G, (1 : ℂ) = (v : ℂ) := by
        rw [Finset.sum_const, Finset.card_univ, hF.1, nsmul_eq_mul, mul_one]
      simp [hsum, hcard, mul_div_cancel₀ _ hvpos]
    · have hsum1 : ∑ x : G, ψ (-x) * (addDiffCount (F i) (F j) x : ℂ) = 0 := by
        simp_rw [mul_comm (ψ _)]
        rw [sum_addDiffCount_mul_addChar]
        exact hchar ψ hψ
      have hsum2 : ∑ x : G, ψ (-x) = 0 := sum_addChar_neg_eq_zero hψ
      rw [hsum1, hsum2, zero_mul, sub_zero]
  have hd_zero : d = 0 := AddChar.dft_injective (hdft_zero.trans AddChar.dft_zero.symm)
  refine ⟨addDiffCount (F i) (F j) 0, fun g ↦ ?_⟩
  have hg := congrFun hd_zero g
  have h0 := congrFun hd_zero 0
  dsimp only [d, Pi.zero_apply] at hg h0
  have heqC : (addDiffCount (F i) (F j) g : ℂ) = (addDiffCount (F i) (F j) 0 : ℂ) := by
    linear_combination hg - h0
  exact Nat.cast_injective heqC

/-- Passing from `G` to `Additive G` preserves and reflects `Multiset.IsMulNonDisjointMGSEDF`. -/
theorem isNonDisjointMGSEDF_map_ofMul_iff {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {ι : Type*} [Fintype ι] [DecidableEq ι] {v m : ℕ} {k lam : ι → ℕ} {F : ι → Multiset G} :
    IsNonDisjointMGSEDF v m k lam (fun i ↦ (F i).map Additive.ofMul) ↔
      IsMulNonDisjointMGSEDF v m k lam F := by
  have hcard : Fintype.card (Additive G) = Fintype.card G := Fintype.card_congr Additive.ofMul.symm
  simp only [isNonDisjointMGSEDF_iff, isMulNonDisjointMGSEDF_iff, hcard, card_map]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  constructor
  · intro h i g
    have h1 := h i (Additive.ofMul g)
    simpa only [addDiffCount_map_ofMul] using h1
  · intro h i g'
    have h1 := h i (Additive.toMul g')
    refine Eq.trans ?_ h1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    exact addDiffCount_map_ofMul (F i) (F j) (Additive.toMul g')

/-- Passing from `G` to `Additive G` preserves and reflects `Multiset.IsMulNonDisjointMGPSEDF`. -/
theorem isNonDisjointMGPSEDF_map_ofMul_iff {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {ι : Type*} [Fintype ι] {v m : ℕ} {k : ι → ℕ} {F : ι → Multiset G} :
    IsNonDisjointMGPSEDF v m k (fun i ↦ (F i).map Additive.ofMul) ↔
      IsMulNonDisjointMGPSEDF v m k F := by
  have hcard : Fintype.card (Additive G) = Fintype.card G := Fintype.card_congr Additive.ofMul.symm
  simp only [isNonDisjointMGPSEDF_iff, isMulNonDisjointMGPSEDF_iff, hcard, card_map]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  constructor
  · intro h i j hij g
    have h1 := h hij (Additive.ofMul g)
    simpa only [addDiffCount_map_ofMul] using h1
  · intro h i j hij g'
    have h1 := h hij (Additive.toMul g')
    exact (addDiffCount_map_ofMul (F i) (F j) (Additive.toMul g')).trans h1

/-- **Abelian pairwise collapse for multiplicative non-disjoint MGSEDFs**: in any finite
multiplicative abelian group `G`, every non-disjoint MGSEDF is automatically a non-disjoint MGPSEDF.
-/
theorem IsMulNonDisjointMGSEDF.isMulNonDisjointMGPSEDF_of_commGroup {G : Type*} [CommGroup G]
    [Fintype G] [DecidableEq G] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {v m : ℕ} {k lam : ι → ℕ} {F : ι → Multiset G} (hF : IsMulNonDisjointMGSEDF v m k lam F) :
    IsMulNonDisjointMGPSEDF v m k F :=
  isNonDisjointMGPSEDF_map_ofMul_iff.mp
    ((isNonDisjointMGSEDF_map_ofMul_iff.mpr hF).isNonDisjointMGPSEDF_of_addCommGroup)

end AbelianCollapse

end Multiset

namespace Finset

section AbelianFinsetCollapse

/-- **Abelian pairwise collapse for additive non-disjoint GSEDFs**: in any finite additive abelian
group `G`, every non-disjoint `(v, m; k; lam)`-GSEDF is automatically a non-disjoint
`(v, m; k)`-GPSEDF. -/
theorem IsNonDisjointGSEDF.isNonDisjointGPSEDF_of_addCommGroup {G : Type*} [AddCommGroup G]
    [Fintype G] [DecidableEq G] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {v m : ℕ} {k lam : ι → ℕ} {F : ι → Finset G} (hF : IsNonDisjointGSEDF v m k lam F) :
    IsNonDisjointGPSEDF v m k F := by
  have hm := hF.isNonDisjointMGSEDF.isNonDisjointMGPSEDF_of_addCommGroup
  rw [isNonDisjointGPSEDF_iff]
  refine ⟨hm.1, hm.2.1, hm.2.2.1, fun i j hij g ↦ ?_⟩
  simpa only [addDiffCount_eq_multiset_addDiffCount] using hm.2.2.2 hij g

/-- **Abelian pairwise collapse for multiplicative non-disjoint GSEDFs**: in any finite
multiplicative abelian group `G`, every non-disjoint `(v, m; k; lam)`-GSEDF is automatically a
non-disjoint `(v, m; k)`-GPSEDF. -/
theorem IsMulNonDisjointGSEDF.isMulNonDisjointGPSEDF_of_commGroup {G : Type*} [CommGroup G]
    [Fintype G] [DecidableEq G] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {v m : ℕ} {k lam : ι → ℕ} {F : ι → Finset G} (hF : IsMulNonDisjointGSEDF v m k lam F) :
    IsMulNonDisjointGPSEDF v m k F := by
  have hm := hF.isMulNonDisjointMGSEDF.isMulNonDisjointMGPSEDF_of_commGroup
  rw [isMulNonDisjointGPSEDF_iff]
  refine ⟨hm.1, hm.2.1, hm.2.2.1, fun i j hij g ↦ ?_⟩
  simpa only [mulDiffCount_eq_multiset_mulDiffCount] using hm.2.2.2 hij g

end AbelianFinsetCollapse

end Finset

namespace Multiset

section Witnesses

/-- Positive non-disjoint MGPSEDF witness: `({0, 0, 1, 1}, {0, 2})` in `ZMod 4` is a non-disjoint
`(4, 2; 4, 2)`-MGPSEDF with `λ_{1,2} = 2`. -/
theorem isNonDisjointMGPSEDF_zmod_four_witness :
    IsNonDisjointMGPSEDF 4 2 ![4, 2]
      ![({0, 0, 1, 1} : Multiset (ZMod 4)), ({0, 2} : Multiset (ZMod 4))] := by
  rw [isNonDisjointMGPSEDF_iff, ZMod.card 4, Fintype.card_fin]
  refine ⟨rfl, rfl, fun i ↦ by fin_cases i <;> decide, fun i j hij g ↦ ?_⟩
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | (fin_cases g <;> decide)

/-- Positive classical MGPSEDF witness: `({1, 1, 4, 4}, {2, 2, 2, 3, 3, 3})` in `ZMod 5` is a
classical `(5, 2; 4, 6)`-MGPSEDF with disjoint supports and `λ_{1,2} = 6`. -/
theorem isClassicalMGPSEDF_zmod_five_witness :
    IsClassicalMGPSEDF 5 2 ![4, 6]
      ![({1, 1, 4, 4} : Multiset (ZMod 5)), ({2, 2, 2, 3, 3, 3} : Multiset (ZMod 5))] := by
  rw [isClassicalMGPSEDF_iff, ZMod.card 5, Fintype.card_fin]
  refine ⟨rfl, rfl, fun i ↦ by fin_cases i <;> decide, ?_, fun i j hij ↦ ⟨6, ?_, fun g hg ↦ ?_⟩⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> first
      | exact absurd rfl hij
      | (rw [Multiset.disjoint_left]; decide)
  · fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide
  · fin_cases i <;> fin_cases j <;> first
      | exact absurd rfl hij
      | (fin_cases g <;> first | exact absurd rfl hg | decide)

/-- Negative MGPSEDF witness: `({0, 0, 1}, {0, 2})` in `ZMod 4` is not a non-disjoint
`(4, 2; 3, 2)`-MGPSEDF (indeed `4 ∤ 3 * 2`), nor a classical MGPSEDF (since `0` lies in both
supports). -/
theorem not_isNonDisjointMGPSEDF_zmod_four_witness :
    ¬ IsNonDisjointMGPSEDF 4 2 ![3, 2]
        ![({0, 0, 1} : Multiset (ZMod 4)), ({0, 2} : Multiset (ZMod 4))] ∧
      ¬ IsClassicalMGPSEDF 4 2 ![3, 2]
        ![({0, 0, 1} : Multiset (ZMod 4)), ({0, 2} : Multiset (ZMod 4))] := by
  constructor
  · intro h
    have hd := h.dvd_mul Fin.zero_ne_one
    norm_num at hd
  · rw [isClassicalMGPSEDF_iff]
    rintro ⟨_, _, _, hdisj, _⟩
    have h0 : (0 : ZMod 4) ∈ ({0, 0, 1} : Multiset (ZMod 4)) := by decide
    have h1 : (0 : ZMod 4) ∈ ({0, 2} : Multiset (ZMod 4)) := by decide
    exact Multiset.disjoint_left.mp (hdisj Fin.zero_ne_one) h0 h1

end Witnesses

end Multiset
