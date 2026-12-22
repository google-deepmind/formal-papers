module

public import PaperLib.Combinatorics.BlockDesign.DifferenceSet
public import PaperLib.Combinatorics.DifferenceSet.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
# Strong Difference Families and Paley Difference Multisets

This module develops strong difference families (`Multiset.IsStrongDiffFamily`) and additive
strong difference families (`Multiset.IsAdditiveSDF`) in finite additive commutative groups,
difference multisets (`Multiset.diffMultiset`) on multisets and finite sets together with
homomorphism and product-projection functoriality, and Paley difference multisets of the first
type over arbitrary odd-order finite fields together with quadratic-residue partial-difference
counts for $q \equiv 1 \pmod 4$ and replicated Paley strong difference families, proved under
standard Lean axioms.

## Main declarations

- `Multiset.diffMultiset`, `Multiset.card_diffMultiset`, `Multiset.count_diffMultiset_zero`,
  `Multiset.even_count_diffMultiset_zero`, `Multiset.count_diffMultiset_zero_eq_zero_iff`,
  `Multiset.count_diffMultiset_of_ne`, `Multiset.count_diffMultiset_finset_val`,
  `Multiset.diffMultiset_finset_val`, `Multiset.diffMultiset_univ_val`,
  `Multiset.diffMultiset_ofFn`, `Multiset.diffMultiset_map`, `Multiset.bind_diffMultiset_map`,
  `Multiset.diffMultiset_nsmul`: difference multisets of multisets in additive groups.
- `Multiset.IsStrongDiffFamily`, `Multiset.IsAdditiveSDF`,
  `Multiset.IsStrongDiffFamily.card_mul_eq`, `Multiset.IsStrongDiffFamily.even_lambda`,
  `Multiset.IsStrongDiffFamily.two_le_lambda`, `Multiset.IsStrongDiffFamily.card_pos`,
  `Multiset.IsStrongDiffFamily.two_le_k`, `Multiset.IsStrongDiffFamily.nsmul`,
  `Multiset.IsAdditiveSDF.nsmul`, `Multiset.IsStrongDiffFamily.map_fst`,
  `Multiset.IsStrongDiffFamily.map_snd`, `AddEquiv.isStrongDiffFamily_map_iff`,
  `AddEquiv.isAdditiveSDF_map_iff`, `Multiset.isAdditiveSDF_zmodFiveSDF`: strong difference
  families, additive SDFs, counting and parity bounds, projections, isomorphism invariance, and a
  `(5, 5, 4)` witness.
- `FiniteField.card_filter_sub_eq_of_mem_quadraticResidues`,
  `FiniteField.card_filter_sub_eq_of_notMem_quadraticResidues`,
  `FiniteField.isRegularPDS_quadraticResidues`, `FiniteField.paleyDiffMultiset`,
  `FiniteField.card_paleyDiffMultiset`, `FiniteField.sum_paleyDiffMultiset`,
  `FiniteField.isStrongDiffFamily_paleyDiffMultiset`,
  `FiniteField.isAdditiveSDF_paleyDiffMultiset`,
  `FiniteField.isAdditiveSDF_paleyReplicatedFamily`: quadratic-residue partial-difference counts
  for $q \equiv 1 \pmod 4$, Paley difference multisets, and replicated Paley + full-field SDFs.

## References

* Marco Buratti, Anamari Nakić, *Super-regular Steiner 2-designs*, arXiv:2202.04588 (2022)
  (source licensed under CC BY 4.0).
-/

public section

namespace Multiset

section DiffMultiset

variable {G H : Type*}

/-- Difference multiset `Δ(B)` of a multiset `B` in an additive group `G`, obtained by removing
`B.card` copies of `0` (corresponding to diagonal pairs `(x, x)`) from all pairwise differences
`x - y` over `(x, y) ∈ B ×ˢ B`. -/
noncomputable def diffMultiset [AddGroup G] (B : Multiset G) : Multiset G :=
  by classical exact ((B ×ˢ B).map fun p ↦ p.1 - p.2) - replicate B.card 0

/-- Propositional equality unfolding `Multiset.diffMultiset`. -/
lemma diffMultiset_def [AddGroup G] (B : Multiset G) :
    B.diffMultiset =
      by classical exact ((B ×ˢ B).map fun p ↦ p.1 - p.2) - replicate B.card 0 := by rfl

/-- Definitional unfolding of `Multiset.diffMultiset` using a local `[DecidableEq G]` instance. -/
lemma diffMultiset_eq_sub [AddGroup G] [DecidableEq G] (B : Multiset G) :
    B.diffMultiset = ((B ×ˢ B).map fun p ↦ p.1 - p.2) - replicate B.card 0 := by
  change (@Multiset.sub G (Classical.decEq G) _ _) = (@Multiset.sub G ‹_› _ _)
  congr 1
  exact Subsingleton.elim _ _

private lemma replicate_card_le_product_sub [AddGroup G] (B : Multiset G) :
    replicate B.card (0 : G) ≤ (B ×ˢ B).map fun p ↦ p.1 - p.2 := by
  have hdiag : B.map (fun x : G ↦ (x, x)) ≤ B ×ˢ B := by
    induction B using Multiset.induction_on with
    | empty => simp
    | cons a B ih =>
      rw [map_cons, cons_product, product_cons, map_cons, cons_add, cons_le_cons_iff]
      exact ih.trans (le_add_left _ _ |>.trans (le_add_left _ _))
  have hmap := map_le_map (f := fun p : G × G ↦ p.1 - p.2) hdiag
  simpa [map_map, Function.comp_def, sub_self, map_const'] using hmap

/-- The difference multiset of the empty multiset is empty. -/
@[simp]
lemma diffMultiset_zero [AddGroup G] : (0 : Multiset G).diffMultiset = 0 := by
  classical
  rw [diffMultiset_eq_sub]
  simp

/-- The difference multiset of a singleton `{a}` is empty. -/
@[simp]
lemma diffMultiset_singleton [AddGroup G] (a : G) : ({a} : Multiset G).diffMultiset = 0 := by
  classical
  rw [diffMultiset_eq_sub]
  simp

/-- The cardinality of `B.diffMultiset` is `B.card * (B.card - 1)`. -/
@[simp]
theorem card_diffMultiset [AddGroup G] (B : Multiset G) :
    B.diffMultiset.card = B.card * (B.card - 1) := by
  classical
  rw [diffMultiset_eq_sub, card_sub (replicate_card_le_product_sub B), card_map, card_product,
    card_replicate, Nat.mul_sub_left_distrib, mul_one]

private lemma count_map_sub_product [AddGroup G] [DecidableEq G] (A B : Multiset G) (c : G) :
    ((A ×ˢ B).map fun p ↦ p.1 - p.2).count c = (A.map fun x ↦ B.count (-c + x)).sum := by
  induction A using Multiset.induction_on with
  | empty => simp
  | cons a A ih =>
    rw [cons_product, map_add, count_add, map_map]
    have hcnt : (B.map ((fun p : G × G ↦ p.1 - p.2) ∘ Prod.mk a)).count c =
        B.count (-c + a) := by
      have hinj : Function.Injective (fun y : G ↦ a - y) := fun y₁ y₂ h ↦ sub_right_inj.mp h
      have hsub : a - (-c + a) = c := by
        rw [sub_eq_add_neg, neg_add_rev, neg_neg, ← add_assoc, add_neg_cancel, zero_add]
      have hmap_eq : B.map ((fun p : G × G ↦ p.1 - p.2) ∘ Prod.mk a) = B.map (fun y ↦ a - y) :=
        rfl
      rw [hmap_eq, ← hsub]
      simpa [hsub] using count_map_eq_count' (fun y : G ↦ a - y) B hinj (-c + a)
    rw [hcnt, ih, map_cons, sum_cons]

/-- Multiplicity of `0` in `B.diffMultiset` equals
`∑ x ∈ B.toFinset, B.count x * (B.count x - 1)`. -/
theorem count_diffMultiset_zero [AddGroup G] [DecidableEq G] (B : Multiset G) :
    B.diffMultiset.count 0 = ∑ x ∈ B.toFinset, B.count x * (B.count x - 1) := by
  rw [diffMultiset_eq_sub, count_sub, count_replicate_self, count_map_sub_product]
  simp only [neg_zero, zero_add]
  rw [Finset.sum_multiset_map_count]
  simp only [smul_eq_mul]
  have hcard : B.card = ∑ x ∈ B.toFinset, B.count x := (Multiset.toFinset_sum_count_eq B).symm
  rw [hcard, ← Finset.sum_tsub_distrib _ (fun x _ ↦ Nat.le_mul_self (B.count x))]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Nat.mul_sub_left_distrib, mul_one]

/-- The multiplicity of `0` in `B.diffMultiset` is always even. -/
theorem even_count_diffMultiset_zero [AddGroup G] [DecidableEq G] (B : Multiset G) :
    Even (B.diffMultiset.count 0) := by
  rw [count_diffMultiset_zero]
  exact Finset.even_sum _ fun x _ ↦ Nat.even_mul_pred_self (B.count x)

/-- `0` has multiplicity `0` in `B.diffMultiset` iff `B` has no duplicate elements (`B.Nodup`). -/
theorem count_diffMultiset_zero_eq_zero_iff [AddGroup G] [DecidableEq G] (B : Multiset G) :
    B.diffMultiset.count 0 = 0 ↔ B.Nodup := by
  rw [count_diffMultiset_zero, Finset.sum_eq_zero_iff, nodup_iff_count_le_one]
  constructor
  · intro h x
    by_cases hx : x ∈ B
    · have hmul := h x (mem_toFinset.mpr hx)
      rcases mul_eq_zero.mp hmul with h0 | h1 <;> omega
    · simp [count_eq_zero.mpr hx]
  · intro h x _
    have hle := h x
    have h1 : B.count x - 1 = 0 := by omega
    rw [h1, mul_zero]

/-- For `x ≠ 0`, the multiplicity of `x` in `B.diffMultiset` is the number of pairs
`(a, b) ∈ B ×ˢ B` with `a - b = x`. -/
theorem count_diffMultiset_of_ne [AddGroup G] [DecidableEq G] (B : Multiset G) {x : G}
    (hx : x ≠ 0) :
    B.diffMultiset.count x = ((B ×ˢ B).filter fun p ↦ p.1 - p.2 = x).card := by
  rw [diffMultiset_eq_sub, count_sub, count_replicate]
  split_ifs with h0
  · exact absurd h0.symm hx
  · rw [Nat.sub_zero, count_map]
    congr 1
    ext p
    simp [eq_comm]

/-- For `x ≠ 0`, `B.diffMultiset.count x = ∑ y ∈ B.toFinset, B.count (x + y) * B.count y`. -/
theorem count_diffMultiset_of_ne_eq_sum [AddGroup G] [DecidableEq G] (B : Multiset G) {x : G}
    (hx : x ≠ 0) :
    B.diffMultiset.count x = ∑ y ∈ B.toFinset, B.count (x + y) * B.count y := by
  rw [diffMultiset_eq_sub, count_sub, count_replicate]
  split_ifs with h0
  · exact absurd h0.symm hx
  · rw [Nat.sub_zero]
    have hswap : (B ×ˢ B).map (fun p ↦ p.1 - p.2) =
        ((B ×ˢ B).map fun p ↦ p.1 - p.2).map Neg.neg := by
      conv_lhs => rw [← map_swap_product B B]
      rw [map_map, map_map]
      refine map_congr rfl fun p _ ↦ ?_
      simp [neg_sub]
    have hcnt : (((B ×ˢ B).map fun p ↦ p.1 - p.2).map Neg.neg).count (-(-x)) =
        ((B ×ˢ B).map fun p ↦ p.1 - p.2).count (-x) :=
      count_map_eq_count' Neg.neg _ neg_injective (-x)
    rw [neg_neg] at hcnt
    rw [hswap, hcnt, count_map_sub_product, neg_neg, Finset.sum_multiset_map_count]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [smul_eq_mul, Nat.mul_comm]

/-- For a finite set `D : Finset G`, `D.val.diffMultiset` has count `0` at `0` and
`addDiffCount D D x` at every nonzero `x : G`. -/
lemma count_diffMultiset_finset_val [AddGroup G] [DecidableEq G] (D : Finset G) (x : G) :
    D.val.diffMultiset.count x = if x = 0 then 0 else Finset.addDiffCount D D x := by
  split_ifs with hx
  · subst hx
    exact (count_diffMultiset_zero_eq_zero_iff D.val).mpr D.nodup
  · rw [count_diffMultiset_of_ne D.val hx, Finset.addDiffCount_eq_card_filter_sub]
    rfl

/-- For a finite set `D : Finset G`, `D.val.diffMultiset` equals the off-diagonal difference
multiset `D.offDiag.val.map fun p ↦ p.1 - p.2`. -/
theorem diffMultiset_finset_val [AddGroup G] (D : Finset G) :
    D.val.diffMultiset = D.offDiag.val.map fun p ↦ p.1 - p.2 := by
  classical
  rw [diffMultiset_eq_sub, ← Finset.product_val]
  have hunion : (D ×ˢ D).val = D.diag.val + D.offDiag.val := by
    rw [← D.diag_union_offDiag, Finset.union_val,
      add_eq_union_iff_disjoint.mpr (Finset.disjoint_val.mpr D.disjoint_diag_offDiag)]
  have hdiag : D.diag.val.map (fun p ↦ p.1 - p.2) = replicate D.val.card 0 := by
    have hdiag_eq : D.diag = D.image (fun x : G ↦ (x, x)) := by
      ext ⟨a, b⟩
      simp only [Finset.mem_diag, Finset.mem_image, Prod.mk.injEq, exists_eq_right_right]
      exact ⟨fun ⟨ha, hab⟩ ↦ ⟨hab ▸ ha, hab.symm⟩, fun ⟨hb, hab⟩ ↦ ⟨hab ▸ hb, hab.symm⟩⟩
    have hinj : Function.Injective (fun x : G ↦ (x, x)) := fun a b h ↦ by simpa using h
    rw [hdiag_eq, Finset.image_val_of_injOn hinj.injOn, map_map]
    simp [sub_self, map_const']
  rw [hunion, map_add, hdiag]
  ext z
  simp

private lemma count_finset_val {α : Type*} [DecidableEq α] (s : Finset α) (x : α) :
    s.val.count x = if x ∈ s then 1 else 0 := by
  split_ifs with h
  · exact count_eq_one_of_mem s.nodup h
  · exact count_eq_zero.mpr h

/-- For a finite additive group `G`, the difference multiset of `(Finset.univ : Finset G).val`
equals `Fintype.card G` copies of `((Finset.univ : Finset G).erase 0).val`. -/
theorem diffMultiset_univ_val [AddGroup G] [Fintype G] [DecidableEq G] :
    (Finset.univ : Finset G).val.diffMultiset =
      Fintype.card G • ((Finset.univ : Finset G).erase 0).val := by
  ext x
  rw [count_diffMultiset_finset_val, count_nsmul, count_finset_val]
  by_cases hx : x = 0
  · subst hx
    simp
  · simp only [hx, ↓reduceIte, Finset.mem_erase, ne_eq, not_false_eq_true, Finset.mem_univ,
      and_self, mul_one, Finset.addDiffCount_eq_card_filter_sub, ← Finset.card_univ]
    refine Finset.card_bij (fun p _ ↦ p.2) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
    · rintro ⟨a₁, b₁⟩ hp₁ ⟨a₂, b₂⟩ hp₂ (rfl : b₁ = b₂)
      have h1 := (Finset.mem_filter.mp hp₁).2
      have h2 := (Finset.mem_filter.mp hp₂).2
      exact Prod.ext (sub_left_inj.mp (h1.trans h2.symm)) rfl
    · intro y _
      exact ⟨(x + y, y), Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
          add_sub_cancel_right x y⟩, rfl⟩

private lemma map_product_map {α β γ δ ε : Type*} (s : Multiset α) (t : Multiset β)
    (f : α → γ) (g : β → δ) (h : γ × δ → ε) :
    ((s.map f) ×ˢ (t.map g)).map h = (s ×ˢ t).map (fun p ↦ h (f p.1, g p.2)) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [ih, map_map]

/-- Difference multiset of the image of `Finset.univ` under `b : ι → G` equals the image of
`Finset.univ.offDiag` under `(i, j) ↦ b i - b j`. -/
theorem diffMultiset_map_univ [AddGroup G] {ι : Type*} [Fintype ι] (b : ι → G) :
    ((Finset.univ : Finset ι).val.map b).diffMultiset =
      by
        classical
        exact ((Finset.univ : Finset ι).offDiag.val).map fun p ↦ b p.1 - b p.2 := by
  classical
  rw [diffMultiset_eq_sub, card_map]
  set U : Finset ι := Finset.univ
  have hprod : ((U.val.map b) ×ˢ (U.val.map b)).map (fun p ↦ p.1 - p.2) =
      (U ×ˢ U).val.map (fun p ↦ b p.1 - b p.2) := by
    rw [map_product_map, Finset.product_val]
  have hunion : (U ×ˢ U).val = U.diag.val + U.offDiag.val := by
    rw [← U.diag_union_offDiag, Finset.union_val,
      add_eq_union_iff_disjoint.mpr (Finset.disjoint_val.mpr U.disjoint_diag_offDiag)]
  have hdiag : U.diag.val.map (fun p ↦ b p.1 - b p.2) = replicate U.val.card 0 := by
    have hdiag_eq : U.diag = U.image (fun i : ι ↦ (i, i)) := by
      ext ⟨i, j⟩
      simp [U]
    have hinj : Function.Injective (fun i : ι ↦ (i, i)) := fun i j h ↦ by simpa using h
    rw [hdiag_eq, Finset.image_val_of_injOn hinj.injOn, map_map]
    simp [sub_self, map_const']
  rw [hprod, hunion, map_add, hdiag]
  ext z
  simp

/-- Difference multiset of `List.ofFn b : Multiset G` for `b : Fin k → G`. -/
theorem diffMultiset_ofFn [AddGroup G] {k : ℕ} (b : Fin k → G) :
    (List.ofFn b : Multiset G).diffMultiset =
      ((Finset.univ : Finset (Fin k)).offDiag.val).map fun p ↦ b p.1 - b p.2 := by
  rw [← Fin.univ_val_map]
  exact diffMultiset_map_univ b

private lemma exists_fun_map_univ_eq {B : Multiset G} {ι : Type*} [Fintype ι]
    (hcard : B.card = Fintype.card ι) :
    ∃ b : ι → G, (Finset.univ : Finset ι).val.map b = B := by
  have hlen : B.toList.length = Fintype.card ι := by simpa using hcard
  let e : ι ≃ Fin B.toList.length := (Fintype.equivFin ι).trans (finCongr hlen.symm)
  refine ⟨fun i ↦ B.toList.get (e i), ?_⟩
  have hmap : (Finset.univ : Finset ι).val.map e =
      (Finset.univ : Finset (Fin B.toList.length)).val := by
    rw [← Finset.image_val_of_injOn e.injective.injOn,
      Finset.image_univ_of_surjective e.surjective]
  have hcomp : (fun i : ι ↦ B.toList.get (e i)) = B.toList.get ∘ e := rfl
  rw [hcomp, ← map_map, hmap, Fin.univ_val_map, List.ofFn_get, coe_toList]

/-- Difference multisets commute with additive group homomorphisms `f : G →+ H`. -/
theorem diffMultiset_map [AddGroup G] [AddGroup H] (f : G →+ H) (B : Multiset G) :
    (B.map f).diffMultiset = B.diffMultiset.map f := by
  classical
  obtain ⟨b, hb⟩ := exists_fun_map_univ_eq (B := B) (ι := Fin B.card) (by simp)
  rw [← hb, map_map, diffMultiset_map_univ, diffMultiset_map_univ, map_map]
  refine map_congr rfl fun p _ ↦ ?_
  simp [map_sub]

/-- Binding `diffMultiset` commutes with mapping blocks along an additive group homomorphism
`f : G →+ H`. -/
theorem bind_diffMultiset_map [AddGroup G] [AddGroup H] (f : G →+ H)
    (S : Multiset (Multiset G)) :
    (S.map (Multiset.map f)).bind diffMultiset = (S.bind diffMultiset).map f := by
  rw [bind_map, map_bind]
  exact bind_congr fun B _ ↦ diffMultiset_map f B

private lemma nsmul_product {α β : Type*} (n : ℕ) (s : Multiset α) (t : Multiset β) :
    (n • s) ×ˢ t = n • (s ×ˢ t) := by
  induction n with
  | zero => simp
  | succ n ih => simp [add_nsmul, ih]

private lemma product_nsmul {α β : Type*} (n : ℕ) (s : Multiset α) (t : Multiset β) :
    s ×ˢ (n • t) = n • (s ×ˢ t) := by
  induction n with
  | zero => simp
  | succ n ih => simp [add_nsmul, ih]

/-- Difference multiset of a scalar multiple `r • B`. -/
theorem diffMultiset_nsmul [AddGroup G] (r : ℕ) (B : Multiset G) :
    (r • B).diffMultiset = r • (r - 1) • replicate B.card 0 + r ^ 2 • B.diffMultiset := by
  classical
  have hprod : (((r • B) ×ˢ (r • B)).map fun p ↦ p.1 - p.2) =
      r ^ 2 • ((B ×ˢ B).map fun p ↦ p.1 - p.2) := by
    rw [nsmul_product, product_nsmul, ← mul_smul, map_nsmul, sq]
  set D : Multiset G := (B ×ˢ B).map fun p ↦ p.1 - p.2
  set Z : Multiset G := replicate B.card 0
  have hle : Z ≤ D := replicate_card_le_product_sub B
  have hD : D = B.diffMultiset + Z := by
    rw [diffMultiset_eq_sub]
    exact (Multiset.sub_add_cancel hle).symm
  have hZcard : replicate (r • B).card (0 : G) = r • Z := by
    rw [card_nsmul, nsmul_replicate]
  have hrle : r ≤ r ^ 2 := by
    rw [sq]
    exact Nat.le_mul_self r
  have hZle : r • Z ≤ r ^ 2 • Z := by
    rw [le_iff_count]
    intro x
    simp only [count_nsmul]
    exact Nat.mul_le_mul_right _ hrle
  have hZsub : r ^ 2 • Z - r • Z = (r ^ 2 - r) • Z := by
    ext x
    simp [count_sub, count_nsmul, Nat.mul_sub_right_distrib]
  rw [diffMultiset_eq_sub, hprod, hZcard, hD, nsmul_add, Multiset.add_sub_assoc hZle, hZsub,
    add_comm]
  congr 1
  rw [← mul_smul, sq, Nat.mul_sub_left_distrib, mul_one]

private lemma nsmul_bind_left {α β : Type*} (n : ℕ) (s : Multiset α) (f : α → Multiset β) :
    (n • s).bind f = n • s.bind f := by
  induction n with
  | zero => simp
  | succ n ih => simp [add_nsmul, ih]

end DiffMultiset

section StrongDiffFamily

variable {G H : Type*}

/-- A multiset `S` of multisets in a finite additive commutative group `G` is a
`(G, k, l)`-*strong difference family* (SDF) if `0 < l`, every block `B ∈ S` has cardinality `k`,
and the multiset sum (bind) of all block difference multisets `B.diffMultiset` equals `l` copies
of `G`. -/
def IsStrongDiffFamily [AddCommGroup G] [Fintype G]
    (S : Multiset (Multiset G)) (k l : ℕ) : Prop :=
  0 < l ∧ (∀ B ∈ S, B.card = k) ∧ S.bind diffMultiset = l • (Finset.univ : Finset G).val

/-- Propositional equality unfolding `Multiset.IsStrongDiffFamily`. -/
lemma isStrongDiffFamily_def [AddCommGroup G] [Fintype G]
    (S : Multiset (Multiset G)) (k l : ℕ) :
    IsStrongDiffFamily S k l =
      (0 < l ∧ (∀ B ∈ S, B.card = k) ∧
        S.bind diffMultiset = l • (Finset.univ : Finset G).val) := by rfl

/-- Characterization of `Multiset.IsStrongDiffFamily`. -/
@[simp, grind =]
lemma isStrongDiffFamily_iff [AddCommGroup G] [Fintype G]
    {S : Multiset (Multiset G)} {k l : ℕ} :
    IsStrongDiffFamily S k l ↔
      0 < l ∧ (∀ B ∈ S, B.card = k) ∧
        S.bind diffMultiset = l • (Finset.univ : Finset G).val := by rfl

/-- The index `l` of a `(G, k, l)`-strong difference family is strictly positive. -/
lemma IsStrongDiffFamily.pos [AddCommGroup G] [Fintype G]
    {S : Multiset (Multiset G)} {k l : ℕ} (hS : IsStrongDiffFamily S k l) : 0 < l := hS.1

/-- Every block in a `(G, k, l)`-strong difference family has cardinality `k`. -/
lemma IsStrongDiffFamily.card_mem [AddCommGroup G] [Fintype G]
    {S : Multiset (Multiset G)} {k l : ℕ} (hS : IsStrongDiffFamily S k l)
    {B : Multiset G} (hB : B ∈ S) : B.card = k := hS.2.1 B hB

/-- The union of difference multisets of a `(G, k, l)`-SDF equals `l • univ.val`. -/
lemma IsStrongDiffFamily.bind_diffMultiset_eq [AddCommGroup G] [Fintype G]
    {S : Multiset (Multiset G)} {k l : ℕ} (hS : IsStrongDiffFamily S k l) :
    S.bind diffMultiset = l • (Finset.univ : Finset G).val := hS.2.2

/-- A strong difference family `S` is *additive* (`Multiset.IsAdditiveSDF`) if every block `B ∈ S`
sums to `0` in `G`. -/
def IsAdditiveSDF [AddCommGroup G] [Fintype G]
    (S : Multiset (Multiset G)) (k l : ℕ) : Prop :=
  IsStrongDiffFamily S k l ∧ ∀ B ∈ S, B.sum = 0

/-- Propositional equality unfolding `Multiset.IsAdditiveSDF`. -/
lemma isAdditiveSDF_def [AddCommGroup G] [Fintype G]
    (S : Multiset (Multiset G)) (k l : ℕ) :
    IsAdditiveSDF S k l = (IsStrongDiffFamily S k l ∧ ∀ B ∈ S, B.sum = 0) := by rfl

/-- Characterization of `Multiset.IsAdditiveSDF`. -/
@[simp, grind =]
lemma isAdditiveSDF_iff [AddCommGroup G] [Fintype G]
    {S : Multiset (Multiset G)} {k l : ℕ} :
    IsAdditiveSDF S k l ↔ IsStrongDiffFamily S k l ∧ ∀ B ∈ S, B.sum = 0 := by rfl

/-- Every additive SDF is a strong difference family. -/
lemma IsAdditiveSDF.isStrongDiffFamily [AddCommGroup G] [Fintype G]
    {S : Multiset (Multiset G)} {k l : ℕ} (hS : IsAdditiveSDF S k l) :
    IsStrongDiffFamily S k l := hS.1

/-- Every block of an additive SDF sums to `0`. -/
lemma IsAdditiveSDF.sum_eq_zero [AddCommGroup G] [Fintype G]
    {S : Multiset (Multiset G)} {k l : ℕ} (hS : IsAdditiveSDF S k l)
    {B : Multiset G} (hB : B ∈ S) : B.sum = 0 := hS.2 B hB

/-- Fundamental counting identity for a `(G, k, l)`-strong difference family:
`S.card * (k * (k - 1)) = l * Fintype.card G`. -/
theorem IsStrongDiffFamily.card_mul_eq [AddCommGroup G] [Fintype G]
    {S : Multiset (Multiset G)} {k l : ℕ} (hS : IsStrongDiffFamily S k l) :
    S.card * (k * (k - 1)) = l * Fintype.card G := by
  have hcard := congrArg Multiset.card hS.bind_diffMultiset_eq
  rw [card_bind, card_nsmul, Finset.card_val, Finset.card_univ] at hcard
  have hmap : S.map (card ∘ diffMultiset) = S.map (fun _ ↦ k * (k - 1)) := by
    refine map_congr rfl fun B hB ↦ ?_
    simp [card_diffMultiset, hS.card_mem hB]
  rw [hmap, map_const', sum_replicate, smul_eq_mul] at hcard
  exact hcard

/-- In any `(G, k, l)`-strong difference family, `l` is even. -/
theorem IsStrongDiffFamily.even_lambda [AddCommGroup G] [Fintype G]
    {S : Multiset (Multiset G)} {k l : ℕ} (hS : IsStrongDiffFamily S k l) : Even l := by
  classical
  have hcnt := congrArg (Multiset.count (0 : G)) hS.bind_diffMultiset_eq
  rw [count_nsmul, count_finset_val] at hcnt
  simp only [Finset.mem_univ, ↓reduceIte, mul_one, count_bind] at hcnt
  have heven : ∀ T : Multiset (Multiset G),
      Even (T.map fun B : Multiset G ↦ B.diffMultiset.count 0).sum := by
    intro T
    induction T using Multiset.induction_on with
    | empty => simp
    | cons B T ih =>
      rw [map_cons, sum_cons]
      exact (even_count_diffMultiset_zero B).add ih
  exact hcnt ▸ heven S

/-- In any `(G, k, l)`-strong difference family, `2 ≤ l`. -/
theorem IsStrongDiffFamily.two_le_lambda [AddCommGroup G] [Fintype G]
    {S : Multiset (Multiset G)} {k l : ℕ} (hS : IsStrongDiffFamily S k l) : 2 ≤ l := by
  rcases hS.even_lambda with ⟨m, rfl⟩
  have hpos := hS.pos
  omega

/-- Every `(G, k, l)`-strong difference family is nonempty (`0 < S.card`). -/
theorem IsStrongDiffFamily.card_pos [AddCommGroup G] [Fintype G]
    {S : Multiset (Multiset G)} {k l : ℕ} (hS : IsStrongDiffFamily S k l) : 0 < S.card := by
  have hpos : 0 < l * Fintype.card G := Nat.mul_pos hS.pos Fintype.card_pos
  rw [← hS.card_mul_eq] at hpos
  exact Nat.pos_of_mul_pos_right hpos

/-- Every `(G, k, l)`-strong difference family has block size `2 ≤ k`. -/
theorem IsStrongDiffFamily.two_le_k [AddCommGroup G] [Fintype G]
    {S : Multiset (Multiset G)} {k l : ℕ} (hS : IsStrongDiffFamily S k l) : 2 ≤ k := by
  have hpos : 0 < l * Fintype.card G := Nat.mul_pos hS.pos Fintype.card_pos
  rw [← hS.card_mul_eq] at hpos
  have hkpos : 0 < k * (k - 1) := Nat.pos_of_mul_pos_left hpos
  have hk1 : 0 < k - 1 := Nat.pos_of_mul_pos_left hkpos
  omega

/-- Scaling a `(G, k, l)`-SDF by `0 < m` yields a `(G, k, m * l)`-SDF. -/
theorem IsStrongDiffFamily.nsmul [AddCommGroup G] [Fintype G]
    {S : Multiset (Multiset G)} {k l m : ℕ} (hS : IsStrongDiffFamily S k l) (hm : 0 < m) :
    (m • S).IsStrongDiffFamily k (m * l) :=
  ⟨Nat.mul_pos hm hS.pos, fun _ hB ↦ hS.card_mem (mem_nsmul.mp hB).2,
    by rw [nsmul_bind_left, hS.bind_diffMultiset_eq, mul_smul]⟩

/-- Scaling an additive `(G, k, l)`-SDF by `0 < m` yields an additive `(G, k, m * l)`-SDF. -/
theorem IsAdditiveSDF.nsmul [AddCommGroup G] [Fintype G]
    {S : Multiset (Multiset G)} {k l m : ℕ} (hS : IsAdditiveSDF S k l) (hm : 0 < m) :
    (m • S).IsAdditiveSDF k (m * l) :=
  ⟨hS.1.nsmul hm, fun _ hB ↦ hS.sum_eq_zero (mem_nsmul.mp hB).2⟩

private lemma map_fst_product {α β : Type*} (s : Multiset α) (t : Multiset β) :
    (s ×ˢ t).map Prod.fst = t.card • s := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have hrep : t.card • ({a} : Multiset α) = replicate t.card a := by
      induction t.card with
      | zero => simp
      | succ n ihn => simp [succ_nsmul, ihn, replicate_succ, ← singleton_add, add_comm]
    rw [cons_product, map_add, ih, map_map]
    simp only [Function.comp_apply, map_const']
    rw [← singleton_add a s, smul_add, hrep]

private lemma map_snd_product {α β : Type*} (s : Multiset α) (t : Multiset β) :
    (s ×ˢ t).map Prod.snd = s.card • t := by
  rw [← map_swap_product t s, map_map]
  exact map_fst_product t s

/-- Projecting every block of a `(G × H, k, l)`-strong difference family onto the first factor
`G` produces a `(G, k, l * Fintype.card H)`-strong difference family. -/
theorem IsStrongDiffFamily.map_fst [AddCommGroup G] [Fintype G] [AddCommGroup H] [Fintype H]
    {S : Multiset (Multiset (G × H))} {k l : ℕ} (hS : IsStrongDiffFamily S k l) :
    (S.map (Multiset.map Prod.fst)).IsStrongDiffFamily k (l * Fintype.card H) := by
  refine ⟨Nat.mul_pos hS.pos Fintype.card_pos, ?_, ?_⟩
  · intro B' hB'
    rcases mem_map.mp hB' with ⟨B, hB, rfl⟩
    rw [card_map, hS.card_mem hB]
  · have hbind := bind_diffMultiset_map (AddMonoidHom.fst G H) S
    change (S.map (Multiset.map Prod.fst)).bind diffMultiset =
      (S.bind diffMultiset).map Prod.fst at hbind
    rw [hbind, hS.bind_diffMultiset_eq, map_nsmul, ← Finset.univ_product_univ,
      Finset.product_val, map_fst_product, Finset.card_val, Finset.card_univ, mul_smul]

/-- Projecting every block of a `(G × H, k, l)`-strong difference family onto the second factor
`H` produces an `(H, k, l * Fintype.card G)`-strong difference family. -/
theorem IsStrongDiffFamily.map_snd [AddCommGroup G] [Fintype G] [AddCommGroup H] [Fintype H]
    {S : Multiset (Multiset (G × H))} {k l : ℕ} (hS : IsStrongDiffFamily S k l) :
    (S.map (Multiset.map Prod.snd)).IsStrongDiffFamily k (l * Fintype.card G) := by
  refine ⟨Nat.mul_pos hS.pos Fintype.card_pos, ?_, ?_⟩
  · intro B' hB'
    rcases mem_map.mp hB' with ⟨B, hB, rfl⟩
    rw [card_map, hS.card_mem hB]
  · have hbind := bind_diffMultiset_map (AddMonoidHom.snd G H) S
    change (S.map (Multiset.map Prod.snd)).bind diffMultiset =
      (S.bind diffMultiset).map Prod.snd at hbind
    rw [hbind, hS.bind_diffMultiset_eq, map_nsmul, ← Finset.univ_product_univ,
      Finset.product_val, map_snd_product, Finset.card_val, Finset.card_univ, mul_smul]

/-- Projecting every block of an additive `(G × H, k, l)`-strong difference family onto the first
factor `G` produces an additive `(G, k, l * Fintype.card H)`-strong difference family. -/
theorem IsAdditiveSDF.map_fst [AddCommGroup G] [Fintype G] [AddCommGroup H] [Fintype H]
    {S : Multiset (Multiset (G × H))} {k l : ℕ} (hS : IsAdditiveSDF S k l) :
    (S.map (Multiset.map Prod.fst)).IsAdditiveSDF k (l * Fintype.card H) := by
  refine ⟨hS.isStrongDiffFamily.map_fst, fun B' hB' ↦ ?_⟩
  rcases mem_map.mp hB' with ⟨B, hB, rfl⟩
  change (B.map (AddMonoidHom.fst G H)).sum = 0
  rw [← map_multiset_sum (AddMonoidHom.fst G H) B, hS.sum_eq_zero hB]
  rfl

/-- Projecting every block of an additive `(G × H, k, l)`-strong difference family onto the second
factor `H` produces an additive `(H, k, l * Fintype.card G)`-strong difference family. -/
theorem IsAdditiveSDF.map_snd [AddCommGroup G] [Fintype G] [AddCommGroup H] [Fintype H]
    {S : Multiset (Multiset (G × H))} {k l : ℕ} (hS : IsAdditiveSDF S k l) :
    (S.map (Multiset.map Prod.snd)).IsAdditiveSDF k (l * Fintype.card G) := by
  refine ⟨hS.isStrongDiffFamily.map_snd, fun B' hB' ↦ ?_⟩
  rcases mem_map.mp hB' with ⟨B, hB, rfl⟩
  change (B.map (AddMonoidHom.snd G H)).sum = 0
  rw [← map_multiset_sum (AddMonoidHom.snd G H) B, hS.sum_eq_zero hB]
  rfl

/-- Base block `{0, 1, 1, 4, 4}` in `ZMod 5` forming a `(5, 5, 4)` additive SDF. -/
def zmodFiveSDFBlock : Multiset (ZMod 5) := {0, 1, 1, 4, 4}

/-- Definitional unfolding of `Multiset.zmodFiveSDFBlock`. -/
lemma zmodFiveSDFBlock_def : zmodFiveSDFBlock = ({0, 1, 1, 4, 4} : Multiset (ZMod 5)) := by rfl

/-- Single-block `(5, 5, 4)` additive strong difference family `{ {0, 1, 1, 4, 4} }` in
`ZMod 5`. -/
def zmodFiveSDF : Multiset (Multiset (ZMod 5)) := {zmodFiveSDFBlock}

/-- Definitional unfolding of `Multiset.zmodFiveSDF`. -/
lemma zmodFiveSDF_def :
    zmodFiveSDF = ({zmodFiveSDFBlock} : Multiset (Multiset (ZMod 5))) := by rfl

/-- Positive witness: `{ {0, 1, 1, 4, 4} }` is a `(ZMod 5, 5, 4)`-strong difference family. -/
theorem isStrongDiffFamily_zmodFiveSDF : IsStrongDiffFamily zmodFiveSDF 5 4 := by
  rw [isStrongDiffFamily_iff]
  refine ⟨by decide, fun B hB ↦ ?_, ?_⟩
  · rw [zmodFiveSDF_def, mem_singleton] at hB
    subst hB
    rw [zmodFiveSDFBlock_def]
    decide
  · rw [zmodFiveSDF_def, singleton_bind, diffMultiset_eq_sub, zmodFiveSDFBlock_def]
    decide

/-- Positive witness: `{ {0, 1, 1, 4, 4} }` is an additive `(ZMod 5, 5, 4)`-SDF. -/
theorem isAdditiveSDF_zmodFiveSDF : IsAdditiveSDF zmodFiveSDF 5 4 :=
  ⟨isStrongDiffFamily_zmodFiveSDF, fun B hB ↦ by
    rw [zmodFiveSDF_def, mem_singleton] at hB
    subst hB
    rw [zmodFiveSDFBlock_def]
    decide⟩

/-- Negative witness: `{ {0, 1, 2, 3, 4} }` in `ZMod 5` is not a `(ZMod 5, 5, 4)`-SDF (its
difference multiset has multiplicity `0` at `0` rather than `4`). -/
theorem not_isStrongDiffFamily_univ_zmodFive :
    ¬ IsStrongDiffFamily ({(Finset.univ : Finset (ZMod 5)).val} : Multiset (Multiset (ZMod 5)))
      5 4 := by
  intro h
  have hcnt := congrArg (Multiset.count (0 : ZMod 5)) h.bind_diffMultiset_eq
  rw [singleton_bind, count_diffMultiset_finset_val, count_nsmul, count_finset_val] at hcnt
  simp at hcnt

end StrongDiffFamily

end Multiset

namespace AddEquiv

section StrongDiffFamily

variable {G H : Type*} [AddCommGroup G] [Fintype G] [AddCommGroup H] [Fintype H]

/-- Transporting along `e : G ≃+ H` preserves and reflects `Multiset.IsStrongDiffFamily`. -/
theorem isStrongDiffFamily_map_iff (e : G ≃+ H) {S : Multiset (Multiset G)} {k l : ℕ} :
    (S.map (Multiset.map e)).IsStrongDiffFamily k l ↔ S.IsStrongDiffFamily k l := by
  classical
  have huniv : (Finset.univ : Finset H).val = (Finset.univ : Finset G).val.map e := by
    rw [← Finset.image_val_of_injOn e.injective.injOn,
      Finset.image_univ_of_surjective e.surjective]
  have hbind : (S.map (Multiset.map e)).bind Multiset.diffMultiset =
      (S.bind Multiset.diffMultiset).map e :=
    Multiset.bind_diffMultiset_map e.toAddMonoidHom S
  simp only [Multiset.isStrongDiffFamily_iff, Multiset.mem_map, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, Multiset.card_map, hbind, huniv, ← Multiset.map_nsmul]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
    ⟨fun h ↦ ?_, fun h ↦ congrArg (Multiset.map e) h⟩
  have h' := congrArg (Multiset.map e.symm) h
  simpa [Multiset.map_map, Function.comp_def] using h'

/-- Transporting along `e : G ≃+ H` preserves and reflects `Multiset.IsAdditiveSDF`. -/
theorem isAdditiveSDF_map_iff (e : G ≃+ H) {S : Multiset (Multiset G)} {k l : ℕ} :
    (S.map (Multiset.map e)).IsAdditiveSDF k l ↔ S.IsAdditiveSDF k l := by
  simp only [Multiset.isAdditiveSDF_iff, e.isStrongDiffFamily_map_iff, Multiset.mem_map,
    forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  refine and_congr_right fun _ ↦ forall₂_congr fun B _ ↦ ?_
  change (B.map e.toAddMonoidHom).sum = 0 ↔ B.sum = 0
  rw [← map_multiset_sum e.toAddMonoidHom B]
  exact ⟨fun h ↦ e.injective (by simpa using h), fun h ↦ by simp [h]⟩

end StrongDiffFamily

end AddEquiv

namespace FiniteField

open Multiset
open scoped Finset

section PaleyStrongDifferenceFamily

variable {F : Type*} [Field F] [Fintype F]

private lemma ringChar_ne_two_of_card_odd (hF : Fintype.card F % 2 = 1) :
    ringChar F ≠ 2 := fun h ↦ by
  have := (FiniteField.even_card_iff_char_two (F := F)).mp h
  omega

omit [Fintype F] in
private lemma isSquare_mul_left_iff {a b : F} (ha0 : a ≠ 0) (ha : IsSquare a) :
    IsSquare (a * b) ↔ IsSquare b :=
  ⟨fun h ↦ by simpa [ha0] using ha.inv.mul h, fun hb ↦ ha.mul hb⟩

omit [Fintype F] in
private lemma isSquare_mul_left_iff_not_of_not_isSquare [Finite F] (hF : ringChar F ≠ 2)
    {a b : F} (ha : ¬ IsSquare a) (hb0 : b ≠ 0) : IsSquare (a * b) ↔ ¬ IsSquare b :=
  ⟨fun h hb ↦ ha (by simpa [hb0] using h.mul hb.inv),
    fun hb ↦ isSquare_mul_of_not_isSquare hF ha hb⟩

private lemma neg_one_mem_quadraticResidues [DecidableEq F] (hq : Fintype.card F % 4 = 1) :
    (-1 : F) ∈ quadraticResidues F :=
  mem_quadraticResidues_iff.mpr
    ⟨neg_ne_zero.mpr one_ne_zero, FiniteField.isSquare_neg_one_iff.mpr (by omega)⟩

private lemma mem_quadraticResidues_neg_iff [DecidableEq F]
    (hq : Fintype.card F % 4 = 1) (x : F) :
    -x ∈ quadraticResidues F ↔ x ∈ quadraticResidues F := by
  have hneg1 := neg_one_mem_quadraticResidues hq
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · simpa using mul_mem_quadraticResidues hneg1 h
  · simpa using mul_mem_quadraticResidues hneg1 h

private lemma add_one_ne_zero_of_mem_quadraticNonResidues [DecidableEq F]
    (hq : Fintype.card F % 4 = 1) {y : F} (hy : y ∈ quadraticNonResidues F) : y + 1 ≠ 0 := by
  intro h0
  rw [eq_neg_of_add_eq_zero_left h0] at hy
  exact Finset.disjoint_left.mp disjoint_quadraticResidues_quadraticNonResidues
    (neg_one_mem_quadraticResidues hq) hy

private lemma card_filter_add_one_quadraticNonResidues [DecidableEq F]
    (hq : Fintype.card F % 4 = 1) :
    #((quadraticNonResidues F).filter fun y : F ↦ y + 1 ∈ quadraticNonResidues F) =
      (Fintype.card F - 1) / 4 := by
  have hF : ringChar F ≠ 2 := ringChar_ne_two_of_card_odd (by omega)
  set Q := quadraticResidues F
  set N := quadraticNonResidues F
  set S₁ := N.filter fun y : F ↦ y + 1 ∈ Q
  set S₂ := N.filter fun y : F ↦ y + 1 ∈ N
  have hdisj : Disjoint S₁ S₂ :=
    Finset.disjoint_left.mpr fun y hy1 hy2 ↦
      Finset.disjoint_left.mp disjoint_quadraticResidues_quadraticNonResidues
        (Finset.mem_filter.mp hy1).2 (Finset.mem_filter.mp hy2).2
  have hunion : S₁ ∪ S₂ = N := by
    ext y
    simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter]
    refine ⟨fun h ↦ h.elim And.left And.left, fun hy ↦ ?_⟩
    have hy1 := add_one_ne_zero_of_mem_quadraticNonResidues hq hy
    have hmem : y + 1 ∈ Q ∪ N := by
      rw [union_quadraticResidues_quadraticNonResidues]
      exact Finset.mem_erase.mpr ⟨hy1, Finset.mem_univ _⟩
    exact (Finset.mem_union.mp hmem).imp (fun hQ ↦ ⟨hy, hQ⟩) (fun hN ↦ ⟨hy, hN⟩)
  have hinv_N : ∀ {y : F}, y ∈ N → y⁻¹ ∈ N := by
    intro y hy
    rw [mem_quadraticNonResidues_iff] at hy ⊢
    exact ⟨inv_ne_zero hy.1, fun hsq ↦ hy.2 (by simpa using hsq.inv)⟩
  have hcardS : #S₁ = #S₂ := by
    refine Finset.card_bij (fun y _ ↦ y⁻¹) ?_ ?_ ?_
    · intro y hy
      rcases Finset.mem_filter.mp hy with ⟨hyN, hy1Q⟩
      have hy0 : y ≠ 0 := (mem_quadraticNonResidues_iff.mp hyN).1
      have hy1_eq : y⁻¹ + 1 = y⁻¹ * (y + 1) := by
        rw [mul_add, inv_mul_cancel₀ hy0, mul_one, add_comm]
      have hy10 : y + 1 ≠ 0 := (mem_quadraticResidues_iff.mp hy1Q).1
      have hy1sq : IsSquare (y + 1) := (mem_quadraticResidues_iff.mp hy1Q).2
      refine Finset.mem_filter.mpr ⟨hinv_N hyN, mem_quadraticNonResidues_iff.mpr ?_⟩
      rw [hy1_eq]
      refine ⟨mul_ne_zero (inv_ne_zero hy0) hy10, ?_⟩
      rw [mul_comm]
      exact (isSquare_mul_left_iff hy10 hy1sq).not.mpr
        (mem_quadraticNonResidues_iff.mp (hinv_N hyN)).2
    · intro _ _ _ _ h
      exact inv_inj.mp h
    · intro u hu
      rcases Finset.mem_filter.mp hu with ⟨huN, hu1N⟩
      have hu0 : u ≠ 0 := (mem_quadraticNonResidues_iff.mp huN).1
      have hu10 : u + 1 ≠ 0 := (mem_quadraticNonResidues_iff.mp hu1N).1
      have hu1n : ¬ IsSquare (u + 1) := (mem_quadraticNonResidues_iff.mp hu1N).2
      have huinvN : u⁻¹ ∈ N := hinv_N huN
      have huinv_n : ¬ IsSquare u⁻¹ := (mem_quadraticNonResidues_iff.mp huinvN).2
      have hu1_eq : u⁻¹ + 1 = u⁻¹ * (u + 1) := by
        rw [mul_add, inv_mul_cancel₀ hu0, mul_one, add_comm]
      refine ⟨u⁻¹, Finset.mem_filter.mpr ⟨huinvN, mem_quadraticResidues_iff.mpr ?_⟩, inv_inv u⟩
      rw [hu1_eq]
      exact ⟨mul_ne_zero (inv_ne_zero hu0) hu10, isSquare_mul_of_not_isSquare hF huinv_n hu1n⟩
  have hsum : #S₁ + #S₂ = #N := by rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hNcard : #N = (Fintype.card F - 1) / 2 := card_quadraticNonResidues hF
  obtain ⟨k4, hk4⟩ : ∃ k4 : ℕ, Fintype.card F = 4 * k4 + 1 := ⟨Fintype.card F / 4, by omega⟩
  rw [hcardS, hNcard, hk4] at hsum
  rw [hk4]
  omega

private lemma card_filter_add_one_quadraticResidues [DecidableEq F]
    (hq : Fintype.card F % 4 = 1) :
    #((quadraticResidues F).filter fun y : F ↦ y + 1 ∈ quadraticResidues F) =
      (Fintype.card F - 5) / 4 := by
  have hF : ringChar F ≠ 2 := ringChar_ne_two_of_card_odd (by omega)
  have hS2 := card_filter_add_one_quadraticNonResidues hq
  set Q := quadraticResidues F
  set N := quadraticNonResidues F
  set T₁ := Q.filter fun y : F ↦ y + 1 ∈ Q
  set S₁ := N.filter fun y : F ↦ y + 1 ∈ Q
  set S₂ := N.filter fun y : F ↦ y + 1 ∈ N
  have hdisj : Disjoint T₁ S₁ :=
    Finset.disjoint_left.mpr fun y hy1 hy2 ↦
      Finset.disjoint_left.mp disjoint_quadraticResidues_quadraticNonResidues
        (Finset.mem_filter.mp hy1).1 (Finset.mem_filter.mp hy2).1
  have himg : T₁ ∪ S₁ = (Q.erase 1).image (fun u : F ↦ u - 1) := by
    ext y
    simp only [T₁, S₁, Finset.mem_union, Finset.mem_filter, Finset.mem_image, Finset.mem_erase]
    constructor
    · rintro (⟨hyQ, hy1Q⟩ | ⟨hyN, hy1Q⟩)
      · have hy0 : y ≠ 0 := (mem_quadraticResidues_iff.mp hyQ).1
        exact ⟨y + 1, ⟨fun h ↦ hy0 (by simpa using h), hy1Q⟩, add_sub_cancel_right y 1⟩
      · have hy0 : y ≠ 0 := (mem_quadraticNonResidues_iff.mp hyN).1
        exact ⟨y + 1, ⟨fun h ↦ hy0 (by simpa using h), hy1Q⟩, add_sub_cancel_right y 1⟩
    · rintro ⟨u, ⟨hu1, huQ⟩, rfl⟩
      have hy0 : u - 1 ≠ 0 := sub_ne_zero.mpr hu1
      have hymem : u - 1 ∈ Q ∪ N := by
        rw [union_quadraticResidues_quadraticNonResidues]
        exact Finset.mem_erase.mpr ⟨hy0, Finset.mem_univ _⟩
      rw [sub_add_cancel]
      exact (Finset.mem_union.mp hymem).imp (fun hyQ ↦ ⟨hyQ, huQ⟩) (fun hyN ↦ ⟨hyN, huQ⟩)
  have hcard_union : #T₁ + #S₁ = #Q - 1 := by
    rw [← Finset.card_union_of_disjoint hdisj, himg,
      Finset.card_image_of_injective _ sub_left_injective,
      Finset.card_erase_of_mem one_mem_quadraticResidues]
  have hdisjS : Disjoint S₁ S₂ :=
    Finset.disjoint_left.mpr fun y hy1 hy2 ↦
      Finset.disjoint_left.mp disjoint_quadraticResidues_quadraticNonResidues
        (Finset.mem_filter.mp hy1).2 (Finset.mem_filter.mp hy2).2
  have hunionS : S₁ ∪ S₂ = N := by
    ext y
    simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter]
    refine ⟨fun h ↦ h.elim And.left And.left, fun hy ↦ ?_⟩
    have hy1 := add_one_ne_zero_of_mem_quadraticNonResidues hq hy
    have hmem : y + 1 ∈ Q ∪ N := by
      rw [union_quadraticResidues_quadraticNonResidues]
      exact Finset.mem_erase.mpr ⟨hy1, Finset.mem_univ _⟩
    exact (Finset.mem_union.mp hmem).imp (fun hQ ↦ ⟨hy, hQ⟩) (fun hN ↦ ⟨hy, hN⟩)
  have hsumS : #S₁ + #S₂ = #N := by rw [← Finset.card_union_of_disjoint hdisjS, hunionS]
  have hQcard : #Q = (Fintype.card F - 1) / 2 := card_quadraticResidues hF
  have hNcard : #N = (Fintype.card F - 1) / 2 := card_quadraticNonResidues hF
  obtain ⟨k4, hk4⟩ : ∃ k4 : ℕ, Fintype.card F = 4 * k4 + 1 := ⟨Fintype.card F / 4, by omega⟩
  rw [hS2, hNcard, hk4] at hsumS
  rw [hQcard, hk4] at hcard_union
  rw [hk4]
  omega

/-- When `Fintype.card F % 4 = 1`, every quadratic residue `x ∈ quadraticResidues F` has
`(Fintype.card F - 5) / 4` difference representations `p.1 - p.2 = x` in `quadraticResidues F`. -/
theorem card_filter_sub_eq_of_mem_quadraticResidues [DecidableEq F]
    (hq : Fintype.card F % 4 = 1) {x : F} (hx : x ∈ quadraticResidues F) :
    #(((quadraticResidues F) ×ˢ (quadraticResidues F)).filter fun p ↦ p.1 - p.2 = x) =
      (Fintype.card F - 5) / 4 := by
  rw [← card_filter_add_one_quadraticResidues hq]
  have hx0 : x ≠ 0 := (mem_quadraticResidues_iff.mp hx).1
  have hxinv : x⁻¹ ∈ quadraticResidues F := inv_mem_quadraticResidues hx
  refine Finset.card_bij (fun p _ ↦ p.2 * x⁻¹) ?_ ?_ ?_
  · rintro ⟨a, b⟩ hp
    rcases Finset.mem_filter.mp hp with ⟨hpab, hab⟩
    rcases Finset.mem_product.mp hpab with ⟨ha, hb⟩
    have ha' : b * x⁻¹ + 1 = a * x⁻¹ := by
      calc b * x⁻¹ + 1 = b * x⁻¹ + x * x⁻¹ := by rw [mul_inv_cancel₀ hx0]
        _ = (b + x) * x⁻¹ := (add_mul _ _ _).symm
        _ = a * x⁻¹ := by rw [← hab, add_sub_cancel]
    refine Finset.mem_filter.mpr ⟨mul_mem_quadraticResidues hb hxinv, ?_⟩
    rw [ha']
    exact mul_mem_quadraticResidues ha hxinv
  · rintro ⟨a₁, b₁⟩ hp₁ ⟨a₂, b₂⟩ hp₂ h
    have hb : b₁ = b₂ := mul_right_cancel₀ (inv_ne_zero hx0) h
    have h1 := (Finset.mem_filter.mp hp₁).2
    have h2 := (Finset.mem_filter.mp hp₂).2
    change a₁ - b₁ = x at h1
    change a₂ - b₂ = x at h2
    rw [← h1, hb] at h2
    exact Prod.ext (sub_left_inj.mp h2).symm hb
  · intro y hy
    rcases Finset.mem_filter.mp hy with ⟨hyQ, hy1Q⟩
    refine ⟨((y + 1) * x, y * x), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨mul_mem_quadraticResidues hy1Q hx, mul_mem_quadraticResidues hyQ hx⟩, ?_⟩,
      mul_inv_cancel_right₀ hx0 y⟩
    dsimp
    ring

/-- When `Fintype.card F % 4 = 1`, every nonzero non-residue `x ≠ 0` (`x ∉ quadraticResidues F`)
has `(Fintype.card F - 1) / 4` difference representations `p.1 - p.2 = x` in
`quadraticResidues F`. -/
theorem card_filter_sub_eq_of_notMem_quadraticResidues [DecidableEq F]
    (hq : Fintype.card F % 4 = 1) {x : F} (hx0 : x ≠ 0) (hx : x ∉ quadraticResidues F) :
    #(((quadraticResidues F) ×ˢ (quadraticResidues F)).filter fun p ↦ p.1 - p.2 = x) =
      (Fintype.card F - 1) / 4 := by
  rw [← card_filter_add_one_quadraticNonResidues hq]
  have hF : ringChar F ≠ 2 := ringChar_ne_two_of_card_odd (by omega)
  have hxn : ¬ IsSquare x := fun hsq ↦ hx (mem_quadraticResidues_iff.mpr ⟨hx0, hsq⟩)
  have hxinv_n : ¬ IsSquare x⁻¹ := fun hsq ↦ hxn (by simpa using hsq.inv)
  refine Finset.card_bij (fun p _ ↦ p.2 * x⁻¹) ?_ ?_ ?_
  · rintro ⟨a, b⟩ hp
    rcases Finset.mem_filter.mp hp with ⟨hpab, hab⟩
    rcases Finset.mem_product.mp hpab with ⟨ha, hb⟩
    have ha0 : a ≠ 0 := (mem_quadraticResidues_iff.mp ha).1
    have hasq : IsSquare a := (mem_quadraticResidues_iff.mp ha).2
    have hb0 : b ≠ 0 := (mem_quadraticResidues_iff.mp hb).1
    have hbsq : IsSquare b := (mem_quadraticResidues_iff.mp hb).2
    have ha' : b * x⁻¹ + 1 = a * x⁻¹ := by
      calc b * x⁻¹ + 1 = b * x⁻¹ + x * x⁻¹ := by rw [mul_inv_cancel₀ hx0]
        _ = (b + x) * x⁻¹ := (add_mul _ _ _).symm
        _ = a * x⁻¹ := by rw [← hab, add_sub_cancel]
    refine Finset.mem_filter.mpr ⟨mem_quadraticNonResidues_iff.mpr
      ⟨mul_ne_zero hb0 (inv_ne_zero hx0), ?_⟩, ?_⟩
    · rw [mul_comm]
      exact (isSquare_mul_left_iff_not_of_not_isSquare hF hxinv_n hb0).not.mpr (not_not.mpr hbsq)
    · rw [ha']
      refine mem_quadraticNonResidues_iff.mpr ⟨mul_ne_zero ha0 (inv_ne_zero hx0), ?_⟩
      rw [mul_comm]
      exact (isSquare_mul_left_iff_not_of_not_isSquare hF hxinv_n ha0).not.mpr (not_not.mpr hasq)
  · rintro ⟨a₁, b₁⟩ hp₁ ⟨a₂, b₂⟩ hp₂ h
    have hb : b₁ = b₂ := mul_right_cancel₀ (inv_ne_zero hx0) h
    have h1 := (Finset.mem_filter.mp hp₁).2
    have h2 := (Finset.mem_filter.mp hp₂).2
    change a₁ - b₁ = x at h1
    change a₂ - b₂ = x at h2
    rw [← h1, hb] at h2
    exact Prod.ext (sub_left_inj.mp h2).symm hb
  · intro y hy
    rcases Finset.mem_filter.mp hy with ⟨hyN, hy1N⟩
    have hy0 : y ≠ 0 := (mem_quadraticNonResidues_iff.mp hyN).1
    have hyn : ¬ IsSquare y := (mem_quadraticNonResidues_iff.mp hyN).2
    have hy10 : y + 1 ≠ 0 := (mem_quadraticNonResidues_iff.mp hy1N).1
    have hy1n : ¬ IsSquare (y + 1) := (mem_quadraticNonResidues_iff.mp hy1N).2
    refine ⟨((y + 1) * x, y * x), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨mem_quadraticResidues_iff.mpr ⟨mul_ne_zero hy10 hx0,
        isSquare_mul_of_not_isSquare hF hy1n hxn⟩,
       mem_quadraticResidues_iff.mpr ⟨mul_ne_zero hy0 hx0,
        isSquare_mul_of_not_isSquare hF hyn hxn⟩⟩, ?_⟩,
      mul_inv_cancel_right₀ hx0 y⟩
    dsimp
    ring

/-- When `Fintype.card F % 4 = 1`, `quadraticResidues F` is a regular
`(|F|, (|F| - 1) / 2, (|F| - 5) / 4, (|F| - 1) / 4)`-partial difference set in `F`. -/
theorem isRegularPDS_quadraticResidues [DecidableEq F] (hq : Fintype.card F % 4 = 1) :
    (quadraticResidues F).IsRegularPDS
      (Fintype.card F) ((Fintype.card F - 1) / 2)
      ((Fintype.card F - 5) / 4) ((Fintype.card F - 1) / 4) := by
  have hF : ringChar F ≠ 2 := ringChar_ne_two_of_card_odd (by omega)
  refine ⟨⟨rfl, card_quadraticResidues hF, fun x hx0 ↦ ⟨fun hxQ ↦ ?_, fun hxQ ↦ ?_⟩⟩,
    zero_notMem_quadraticResidues, fun x hxQ ↦ (mem_quadraticResidues_neg_iff hq x).mpr hxQ⟩
  · rw [Finset.addDiffCount_eq_card_filter_sub]
    exact card_filter_sub_eq_of_mem_quadraticResidues hq hxQ
  · rw [Finset.addDiffCount_eq_card_filter_sub]
    exact card_filter_sub_eq_of_notMem_quadraticResidues hq hx0 hxQ

variable (F) in
/-- Paley difference multiset of the first type over a finite field `F`:
`{0} + 2 • (quadraticResidues F).val`. -/
noncomputable def paleyDiffMultiset : Multiset F :=
  by classical exact {0} + 2 • (quadraticResidues F).val

variable (F) in
/-- Propositional equality unfolding `FiniteField.paleyDiffMultiset`. -/
lemma paleyDiffMultiset_def :
    paleyDiffMultiset F = by classical exact {0} + 2 • (quadraticResidues F).val := by rfl

/-- Definitional unfolding of `FiniteField.paleyDiffMultiset` using a local `[DecidableEq F]`. -/
lemma paleyDiffMultiset_eq [DecidableEq F] :
    paleyDiffMultiset F = {0} + 2 • (quadraticResidues F).val := by
  have hQ : @quadraticResidues F _ _ (Classical.decEq F) = quadraticResidues F := by
    congr 1
    exact Subsingleton.elim _ _
  rw [paleyDiffMultiset_def, hQ]

/-- When `Fintype.card F` is odd, `paleyDiffMultiset F` has cardinality `Fintype.card F`. -/
@[simp]
theorem card_paleyDiffMultiset (hF : Fintype.card F % 2 = 1) :
    (paleyDiffMultiset F).card = Fintype.card F := by
  classical
  have hchar : ringChar F ≠ 2 := ringChar_ne_two_of_card_odd hF
  rw [paleyDiffMultiset_eq, card_add, Multiset.card_singleton, card_nsmul, Finset.card_val,
    card_quadraticResidues hchar]
  omega

/-- When `3 < Fintype.card F` and `Fintype.card F` is odd, `paleyDiffMultiset F` sums to `0`. -/
theorem sum_paleyDiffMultiset (hq : 3 < Fintype.card F) (hF : Fintype.card F % 2 = 1) :
    (paleyDiffMultiset F).sum = 0 := by
  classical
  have hchar : ringChar F ≠ 2 := ringChar_ne_two_of_card_odd hF
  rw [paleyDiffMultiset_eq, sum_add, Multiset.sum_singleton, zero_add, Multiset.sum_nsmul]
  have hQcard : 2 ≤ #(quadraticResidues F) := by
    rw [card_quadraticResidues hchar]
    omega
  have hne : quadraticResidues F ≠ {1} := fun h ↦ by
    rw [h, Finset.card_singleton] at hQcard
    omega
  obtain ⟨a, haQ, ha1⟩ : ∃ a ∈ quadraticResidues F, a ≠ 1 := by
    by_contra! hall
    exact hne (Finset.ext fun x ↦ ⟨fun hx ↦ Finset.mem_singleton.mpr (hall x hx),
      fun h ↦ (Finset.mem_singleton.mp h) ▸ one_mem_quadraticResidues⟩)
  have ha0 : a ≠ 0 := (mem_quadraticResidues_iff.mp haQ).1
  have hsum_eq : ∑ x ∈ quadraticResidues F, x = a * ∑ x ∈ quadraticResidues F, x := by
    conv_lhs => rw [← image_mul_left_quadraticResidues haQ]
    rw [Finset.sum_image (fun x _ y _ h ↦ mul_left_cancel₀ ha0 h), Finset.mul_sum]
  have hzero : (a - 1) * ∑ x ∈ quadraticResidues F, x = 0 := by
    rw [sub_mul, one_mul, ← hsum_eq, sub_self]
  have hQsum : ∑ x ∈ quadraticResidues F, x = 0 :=
    (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr ha1)
  have hval : (quadraticResidues F).val.sum = ∑ x ∈ quadraticResidues F, x := by simp
  rw [hval, hQsum, smul_zero]

/-- Difference multiset of `paleyDiffMultiset F` equals `(Fintype.card F - 1) • univ.val`
whenever `Fintype.card F` is odd. -/
theorem diffMultiset_paleyDiffMultiset (hF : Fintype.card F % 2 = 1) :
    (paleyDiffMultiset F).diffMultiset =
      (Fintype.card F - 1) • (Finset.univ : Finset F).val := by
  classical
  have hchar : ringChar F ≠ 2 := ringChar_ne_two_of_card_odd hF
  have hcard_gt : 1 < Fintype.card F := Fintype.one_lt_card
  set Q := quadraticResidues F
  have h0Q : (0 : F) ∉ Q := zero_notMem_quadraticResidues
  have hQcnt : ∀ z : F, Q.val.count z = if z ∈ Q then 1 else 0 :=
    fun z ↦ count_finset_val Q z
  have hcnt_B : ∀ z : F, (paleyDiffMultiset F).count z =
      (if z = 0 then 1 else 0) + (if z ∈ Q then 2 else 0) := by
    intro z
    rw [paleyDiffMultiset_eq, count_add, count_singleton, count_nsmul, hQcnt z]
    by_cases hz1 : z = 0
    · subst hz1; simp [h0Q]
    · by_cases hz2 : z ∈ Q <;> simp [hz1, hz2]
  have htoFinset : (paleyDiffMultiset F).toFinset = insert 0 Q := by
    ext z
    rw [mem_toFinset, Finset.mem_insert, ← count_pos, hcnt_B z]
    by_cases hz1 : z = 0
    · subst hz1; simp [h0Q]
    · by_cases hz2 : z ∈ Q <;> simp [hz1, hz2]
  ext x
  rw [count_nsmul, count_finset_val]
  simp only [Finset.mem_univ, ↓reduceIte, mul_one]
  by_cases hx : x = 0
  · subst hx
    rw [count_diffMultiset_zero, htoFinset, Finset.sum_insert h0Q]
    have h0term : (paleyDiffMultiset F).count 0 * ((paleyDiffMultiset F).count 0 - 1) = 0 := by
      simp [hcnt_B 0, h0Q]
    have hQsum : ∑ y ∈ Q, (paleyDiffMultiset F).count y * ((paleyDiffMultiset F).count y - 1) =
        ∑ _y ∈ Q, 2 := by
      refine Finset.sum_congr rfl fun y hy ↦ ?_
      have hy0 : y ≠ 0 := fun h ↦ h0Q (h ▸ hy)
      simp [hcnt_B y, hy0, hy]
    rw [h0term, zero_add, hQsum, Finset.sum_const, smul_eq_mul, card_quadraticResidues hchar]
    omega
  · rw [count_diffMultiset_of_ne_eq_sum _ hx, htoFinset, Finset.sum_insert h0Q]
    have h0term : (paleyDiffMultiset F).count (x + 0) * (paleyDiffMultiset F).count 0 =
        if x ∈ Q then 2 else 0 := by
      simp [hcnt_B x, hcnt_B 0, hx, h0Q]
    have hQsum : ∑ y ∈ Q, (paleyDiffMultiset F).count (x + y) * (paleyDiffMultiset F).count y =
        (if -x ∈ Q then 2 else 0) +
          4 * #((Q ×ˢ Q).filter fun p : F × F ↦ p.1 - p.2 = x) := by
      have hterm : ∀ y ∈ Q, (paleyDiffMultiset F).count (x + y) * (paleyDiffMultiset F).count y =
          (if y = -x then 2 else 0) + (if x + y ∈ Q then 4 else 0) := by
        intro y hy
        have hy0 : y ≠ 0 := fun h ↦ h0Q (h ▸ hy)
        have hxy0 : x + y = 0 ↔ y = -x :=
          ⟨fun h ↦ eq_neg_of_add_eq_zero_right h, fun h ↦ by rw [h, add_neg_cancel]⟩
        rw [hcnt_B (x + y), hcnt_B y]
        simp only [hy0, ↓reduceIte, hy, add_mul, hxy0]
        split_ifs <;> rfl
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
      congr 1
      · by_cases hnx : -x ∈ Q <;> simp [hnx]
      · have hfilt : #((Q ×ˢ Q).filter fun p : F × F ↦ p.1 - p.2 = x) =
            ∑ y ∈ Q, if x + y ∈ Q then 1 else 0 := by
          rw [Finset.sum_boole]
          refine Finset.card_bij (fun p _ ↦ p.2) ?_ ?_ ?_
          · rintro ⟨a, b⟩ hp
            rcases Finset.mem_filter.mp hp with ⟨hpab, hab⟩
            rcases Finset.mem_product.mp hpab with ⟨ha, hb⟩
            have ha' : x + b = a := by rw [← hab]; abel
            exact Finset.mem_filter.mpr ⟨hb, ha'.symm ▸ ha⟩
          · rintro ⟨a₁, b₁⟩ hp₁ ⟨a₂, b₂⟩ hp₂ h
            have h1 : a₁ - b₁ = x := (Finset.mem_filter.mp hp₁).2
            have h2 : a₂ - b₂ = x := (Finset.mem_filter.mp hp₂).2
            have hb : b₁ = b₂ := h
            rw [← h1, hb] at h2
            exact Prod.ext (sub_left_inj.mp h2).symm hb
          · intro y hy
            rcases Finset.mem_filter.mp hy with ⟨hyQ, hxyQ⟩
            exact ⟨(x + y, y), Finset.mem_filter.mpr
              ⟨Finset.mem_product.mpr ⟨hxyQ, hyQ⟩, add_sub_cancel_right x y⟩, rfl⟩
        rw [hfilt, Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        split_ifs <;> simp
    rw [h0term, hQsum]
    have hmod4 : Fintype.card F % 4 = 1 ∨ Fintype.card F % 4 = 3 := by omega
    rcases hmod4 with h1 | h3
    · obtain ⟨k4, hk4⟩ : ∃ k4 : ℕ, Fintype.card F = 4 * k4 + 1 := ⟨Fintype.card F / 4, by omega⟩
      have hneg_iff : -x ∈ Q ↔ x ∈ Q := mem_quadraticResidues_neg_iff h1 x
      by_cases hxQ : x ∈ Q
      · have hdiv : (Fintype.card F - 5) / 4 = k4 - 1 := by omega
        have hcntQ : #((Q ×ˢ Q).filter fun p : F × F ↦ p.1 - p.2 = x) = k4 - 1 := by
          rw [← hdiv]
          exact card_filter_sub_eq_of_mem_quadraticResidues h1 hxQ
        have hnxQ : -x ∈ Q := hneg_iff.mpr hxQ
        rw [hcntQ, hk4]
        simp only [hxQ, hnxQ, ↓reduceIte]
        omega
      · have hdiv : (Fintype.card F - 1) / 4 = k4 := by omega
        have hcntN : #((Q ×ˢ Q).filter fun p : F × F ↦ p.1 - p.2 = x) = k4 := by
          rw [← hdiv]
          exact card_filter_sub_eq_of_notMem_quadraticResidues h1 hx hxQ
        have hnxQ : -x ∉ Q := mt hneg_iff.mp hxQ
        rw [hcntN, hk4]
        simp only [hxQ, hnxQ, ↓reduceIte]
        omega
    · obtain ⟨k4, hk4⟩ : ∃ k4 : ℕ, Fintype.card F = 4 * k4 + 3 := ⟨Fintype.card F / 4, by omega⟩
      have hneg_iff : -x ∈ Q ↔ x ∈ quadraticNonResidues F :=
        mem_quadraticResidues_neg_iff_mem_quadraticNonResidues h3 x
      have hxmem : x ∈ Q ∪ quadraticNonResidues F := by
        rw [union_quadraticResidues_quadraticNonResidues]
        exact Finset.mem_erase.mpr ⟨hx, Finset.mem_univ x⟩
      have hpair : (if x ∈ Q then 2 else 0) + (if -x ∈ Q then 2 else 0) = 2 := by
        rcases Finset.mem_union.mp hxmem with hxQ | hxN
        · have hxnotN : x ∉ quadraticNonResidues F :=
            Finset.disjoint_left.mp disjoint_quadraticResidues_quadraticNonResidues hxQ
          simp [hxQ, mt hneg_iff.mp hxnotN]
        · have hxnotQ : x ∉ Q :=
            Finset.disjoint_right.mp disjoint_quadraticResidues_quadraticNonResidues hxN
          simp [hxnotQ, hneg_iff.mpr hxN]
      have hdiv : (Fintype.card F - 3) / 4 = k4 := by omega
      have hcnt3 : #((Q ×ˢ Q).filter fun p : F × F ↦ p.1 - p.2 = x) = k4 := by
        rw [← hdiv]
        exact card_filter_sub_eq_quadraticResidues h3 hx
      rw [← add_assoc, hpair, hcnt3, hk4]
      omega

/-- The singleton `{paleyDiffMultiset F}` is a `(F, |F|, |F| - 1)`-strong difference family
for any finite field `F` of odd order. -/
theorem isStrongDiffFamily_paleyDiffMultiset (hF : Fintype.card F % 2 = 1) :
    IsStrongDiffFamily ({paleyDiffMultiset F} : Multiset (Multiset F))
      (Fintype.card F) (Fintype.card F - 1) :=
  ⟨Nat.sub_pos_of_lt Fintype.one_lt_card,
    fun _ hB ↦ (Multiset.mem_singleton.mp hB) ▸ card_paleyDiffMultiset hF,
    by rw [singleton_bind]; exact diffMultiset_paleyDiffMultiset hF⟩

/-- The singleton `{paleyDiffMultiset F}` is an additive `(F, |F|, |F| - 1)`-strong difference
family for any finite field `F` of odd order `3 < |F|`. -/
theorem isAdditiveSDF_paleyDiffMultiset (hq : 3 < Fintype.card F)
    (hF : Fintype.card F % 2 = 1) :
    IsAdditiveSDF ({paleyDiffMultiset F} : Multiset (Multiset F))
      (Fintype.card F) (Fintype.card F - 1) :=
  ⟨isStrongDiffFamily_paleyDiffMultiset hF,
    fun _ hB ↦ (Multiset.mem_singleton.mp hB) ▸ sum_paleyDiffMultiset hq hF⟩

private lemma sum_univ_eq_zero_of_card_odd (hF : Fintype.card F % 2 = 1) :
    ∑ x : F, x = 0 := by
  have hchar : ringChar F ≠ 2 := ringChar_ne_two_of_card_odd hF
  have hneg : ∑ x : F, x = ∑ x : F, (-x) := (Equiv.sum_comp (Equiv.neg F) id).symm
  rw [Finset.sum_neg_distrib] at hneg
  have htwo : (2 : F) * ∑ x : F, x = 0 := by
    rw [two_mul]
    nth_rw 2 [hneg]
    exact add_neg_cancel _
  exact (mul_eq_zero.mp htwo).resolve_left (Ring.two_ne_zero hchar)

/-- Replicated Paley + full-field strong difference family: for `3 < |F|` (`|F| % 2 = 1`) and
`1 ≤ r`, setting `A = r • {0} + (2 * r) • (quadraticResidues F).val` and
`B = r • (Finset.univ : Finset F).val`, the family `{A} + (r - 1) • {B}` is an additive
`(F, |F| * r, (|F| * r - 1) * r ^ 2)`-strong difference family. -/
theorem isAdditiveSDF_paleyReplicatedFamily (hq : 3 < Fintype.card F)
    (hF : Fintype.card F % 2 = 1) {r : ℕ} (hr : 1 ≤ r) :
    let A : Multiset F := r • ({0} : Multiset F) +
      (2 * r) • (by classical exact (quadraticResidues F).val)
    let B : Multiset F := r • (Finset.univ : Finset F).val
    IsAdditiveSDF ({A} + (r - 1) • {B})
      (Fintype.card F * r) ((Fintype.card F * r - 1) * r ^ 2) := by
  classical
  intro A B
  have hA_eq : A = r • paleyDiffMultiset F := by
    rw [paleyDiffMultiset_eq, nsmul_add, ← mul_smul, Nat.mul_comm r 2]
  have hcardA : A.card = Fintype.card F * r := by
    rw [hA_eq, card_nsmul, card_paleyDiffMultiset hF, Nat.mul_comm]
  have hcardB : B.card = Fintype.card F * r := by
    rw [card_nsmul, Finset.card_val, Finset.card_univ, Nat.mul_comm]
  have hsumA : A.sum = 0 := by
    rw [hA_eq, Multiset.sum_nsmul, sum_paleyDiffMultiset hq hF, smul_zero]
  have hsumB : B.sum = 0 := by
    rw [Multiset.sum_nsmul, Finset.sum_val]
    change r • (∑ x : F, x) = 0
    rw [sum_univ_eq_zero_of_card_odd hF, smul_zero]
  have hlpos : 0 < (Fintype.card F * r - 1) * r ^ 2 := by
    have h1 : 1 < Fintype.card F * r := by
      calc 1 < Fintype.card F * 1 := by omega
        _ ≤ Fintype.card F * r := Nat.mul_le_mul_left _ hr
    exact Nat.mul_pos (Nat.sub_pos_of_lt h1) (Nat.pow_pos (by omega))
  refine ⟨⟨hlpos, fun X hX ↦ ?_, ?_⟩, fun X hX ↦ ?_⟩
  · rcases mem_add.mp hX with hXA | hXB
    · exact (Multiset.mem_singleton.mp hXA) ▸ hcardA
    · exact (Multiset.mem_singleton.mp (Multiset.mem_nsmul.mp hXB).2) ▸ hcardB
  · rw [add_bind, singleton_bind, nsmul_bind_left, singleton_bind]
    have hAdiff : A.diffMultiset =
        (r * (r - 1)) • replicate (Fintype.card F) 0 +
          (r ^ 2 * (Fintype.card F - 1)) • (Finset.univ : Finset F).val := by
      rw [hA_eq, diffMultiset_nsmul, card_paleyDiffMultiset hF,
        diffMultiset_paleyDiffMultiset hF, mul_smul, mul_smul]
    have hBdiff : B.diffMultiset =
        (r * (r - 1)) • replicate (Fintype.card F) 0 +
          (r ^ 2 * Fintype.card F) • ((Finset.univ : Finset F).erase 0).val := by
      rw [diffMultiset_nsmul, Finset.card_val, Finset.card_univ, diffMultiset_univ_val,
        mul_smul, mul_smul]
    rw [hAdiff, hBdiff]
    obtain ⟨r', rfl⟩ := Nat.exists_eq_add_of_le' hr
    obtain ⟨m, hm⟩ : ∃ m : ℕ, Fintype.card F = 2 * m + 1 := ⟨Fintype.card F / 2, by omega⟩
    have hsub1 : r' + 1 - 1 = r' := Nat.add_sub_cancel r' 1
    have hsubF : Fintype.card F - 1 = 2 * m := by omega
    have hsubFR : Fintype.card F * (r' + 1) - 1 = 2 * m * (r' + 1) + r' := by
      rw [hm]
      ring_nf
      omega
    rw [hsub1, hsubF, hsubFR, hm]
    ext x
    have hmemU : (Finset.univ : Finset F).val.count x = 1 :=
      (count_finset_val _ _).trans (by simp)
    by_cases hx : x = 0
    · subst hx
      have hmemE : ((Finset.univ : Finset F).erase (0 : F)).val.count 0 = 0 :=
        (count_finset_val _ _).trans (by simp)
      have hrep0 : (replicate (2 * m + 1) (0 : F)).count 0 = 2 * m + 1 :=
        count_replicate_self _ _
      simp only [nsmul_add, count_add, count_nsmul, hmemU, hmemE, hrep0]
      ring
    · have hmemE : ((Finset.univ : Finset F).erase 0).val.count x = 1 :=
        (count_finset_val _ _).trans (by simp [hx])
      have hrep0 : (replicate (2 * m + 1) (0 : F)).count x = 0 := by
        rw [count_replicate]
        exact ite_eq_right_iff.mpr fun h0 ↦ absurd h0.symm hx
      simp only [nsmul_add, count_add, count_nsmul, hmemU, hmemE, hrep0]
      ring
  · rcases mem_add.mp hX with hX | hX
    · exact (Multiset.mem_singleton.mp hX) ▸ hsumA
    · exact (Multiset.mem_singleton.mp (Multiset.mem_nsmul.mp hX).2) ▸ hsumB

end PaleyStrongDifferenceFamily

end FiniteField
