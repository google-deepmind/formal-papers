module

public import PaperLib.Combinatorics.DifferenceSet.DennistonEven
public import PaperLib.FieldTheory.Finite.SubfieldLattice

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.Trace
import TauCeti.FieldTheory.Finite.FrobeniusFixed

/-!
# Quadratic Norm Fibers and Cyclotomic Presentation for Odd-Characteristic Denniston Sets

This module establishes the quadratic norm-fiber identities, prime-subfield cyclotomic-coset
characterization, cardinality, and vertical `(0, b)` difference counts for the odd-characteristic
(and arbitrary-prime-characteristic) Denniston partial difference set construction of
Davis, Huczynska, Johnson, and Polhill (2023) on `(F × E, +) ≅ C_p^{3m}`, where `E / F` is a
quadratic extension of finite fields (`|F| = p ^ m`, `|E| = p ^ (2 * m)`):

1. **Quadratic norm and norm-difference fiber counts**:
   for a degree-`2` extension `E / F` of finite fields (`Fintype.card E = Fintype.card F ^ 2`),
   the canonical field norm `Algebra.norm F : E →* F` satisfies
   `algebraMap F E (Algebra.norm F y) = y ^ (Fintype.card F + 1)`, has uniform nonzero fiber
   cardinality `Fintype.card F + 1` (reusing `FiniteField.natCard_norm_fiber_of_ne_zero` from
   `PaperLib.FieldTheory.Finite.SubfieldLattice`), and satisfies the completing-the-norm
   identity
   `u * Algebra.norm F (y + b) - v * Algebra.norm F y =
     (u - v) * Algebra.norm F (y + (u / (u - v)) • b) - (u * v / (u - v)) * Algebra.norm F b`.
2. **Odd-characteristic Denniston finset and cyclotomic-coset equivalence**:
   the norm-fiber cone
   `oddDennistonFinset p F E = {(x, y) : F × E | x ≠ 0 ∧ x⁻¹ * Algebra.norm F y ∈ 𝔽_p}`
   is identified with the cyclotomic coset union
   `⋃_{i = 0}^{e - 1} (ω^i ⟨ω^e⟩) × (α^i ⟨α^e⟩ ∪ {0})` whenever `α` generates `Eˣ` and
   `ω = Algebra.norm F α` (`mem_oddDennistonFinset_iff_cyclotomic`), with
   `e = (|F| - 1) / (p - 1)`.
3. **Cardinality and vertical difference counts**:
   `card_oddDennistonFinset` proves
   `#(oddDennistonFinset p F E) = (|F| - 1) * ((p - 1) * (|F| + 1) + 1)`, and
   `card_oddDennistonFinset_diff_a0` computes `addDiffCount` at `(0, b)` for `b ≠ 0`.

## Main declarations

- `Finset.memPrimeSubfield`, `Finset.memPrimeSubfield_iff`,
  `Finset.memPrimeSubfield_iff_pow_eq`: prime-subfield membership predicate `x ∈ 𝔽_p ⊆ F`.
- `Finset.oddDennistonFinset`, `Finset.mem_oddDennistonFinset_iff`,
  `Finset.zero_notMem_oddDennistonFinset`, `Finset.isNegClosed_oddDennistonFinset`:
  norm-fiber cone in `F × E` and symmetry properties.
- `Finset.mem_oddDennistonFinset_iff_cyclotomic`, `Finset.card_oddDennistonFinset`:
  cyclotomic-coset product characterization and exact cardinality.

## References

* James A. Davis, Sophie Huczynska, Laura Johnson, John Polhill, *Denniston partial difference
  sets exist in the odd prime case*, arXiv:2311.00512 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Finset

section OddDennistonNormFibers

variable (p : ℕ) [hp : Fact p.Prime] {F E : Type*} [Field F] [CharP F p]
  [Field E] [Algebra F E]

/-- Prime-subfield membership predicate `x ∈ 𝔽_p ⊆ F`: `∃ c : ZMod p, (c : F) = x`. -/
def memPrimeSubfield (x : F) : Prop :=
  ∃ c : ZMod p, ZMod.castHom dvd_rfl F c = x

omit hp in
lemma memPrimeSubfield_iff (x : F) :
    memPrimeSubfield p x ↔ ∃ c : ZMod p, ZMod.castHom dvd_rfl F c = x :=
  Iff.rfl

omit hp in
lemma memPrimeSubfield_zero : memPrimeSubfield p (0 : F) := ⟨0, map_zero _⟩

omit hp in
lemma memPrimeSubfield_one : memPrimeSubfield p (1 : F) := ⟨1, map_one _⟩

omit hp in
lemma memPrimeSubfield_add {a b : F}
    (ha : memPrimeSubfield p a) (hb : memPrimeSubfield p b) :
    memPrimeSubfield p (a + b) := by
  rcases ha with ⟨c, rfl⟩; rcases hb with ⟨d, rfl⟩; exact ⟨c + d, map_add _ c d⟩

omit hp in
lemma memPrimeSubfield_sub {a b : F}
    (ha : memPrimeSubfield p a) (hb : memPrimeSubfield p b) :
    memPrimeSubfield p (a - b) := by
  rcases ha with ⟨c, rfl⟩; rcases hb with ⟨d, rfl⟩; exact ⟨c - d, map_sub _ c d⟩

omit hp in
lemma memPrimeSubfield_neg {a : F} (ha : memPrimeSubfield p a) :
    memPrimeSubfield p (-a) := by
  rcases ha with ⟨c, rfl⟩; exact ⟨-c, map_neg _ c⟩

lemma memPrimeSubfield_inv {a : F} (ha : memPrimeSubfield p a) :
    memPrimeSubfield p a⁻¹ := by
  rcases ha with ⟨c, rfl⟩; exact ⟨c⁻¹, map_inv₀ _ c⟩

lemma memPrimeSubfield_iff_pow_eq (x : F) :
    memPrimeSubfield p x ↔ x ^ p = x := by
  let _ : Algebra (ZMod p) F := (ZMod.castHom dvd_rfl F).toAlgebra
  have h1 := TauCeti.FiniteField.pow_natCard_eq_self_iff_mem_range_algebraMap
    (K := ZMod p) (L := F) (a := x)
  rw [Nat.card_zmod] at h1
  exact Iff.trans ⟨fun ⟨c, hc⟩ ↦ ⟨c, hc⟩, fun ⟨c, hc⟩ ↦ ⟨c, hc⟩⟩ h1.symm

end OddDennistonNormFibers

section PrimeSubfieldFinset

/-- The `𝔽_p`-subfield inside `F` filtered by `x ^ p = x`. -/
def primeSubfieldFinset (F : Type*) [Field F] [Fintype F] [DecidableEq F] (p : ℕ) : Finset F :=
  (univ : Finset F).filter fun x ↦ x ^ p = x

@[simp]
lemma mem_primeSubfieldFinset_iff (p : ℕ) [Fact p.Prime] {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] [CharP F p] (x : F) :
    x ∈ primeSubfieldFinset F p ↔ memPrimeSubfield p x := by
  rw [primeSubfieldFinset, mem_filter, and_iff_right (mem_univ x), memPrimeSubfield_iff_pow_eq]

lemma card_primeSubfieldFinset (p : ℕ) [Fact p.Prime] {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] [CharP F p] :
    #(primeSubfieldFinset F p) = p := by
  let f : ZMod p →+* F := ZMod.castHom dvd_rfl F
  have hbij : #(primeSubfieldFinset F p) = Fintype.card (ZMod p) := by
    refine (card_bij (fun (c : ZMod p) _ ↦ f c) ?_ ?_ ?_).symm
    · intro c _; exact (mem_primeSubfieldFinset_iff p (f c)).mpr ⟨c, rfl⟩
    · intro c₁ _ c₂ _ h; exact f.injective h
    · intro x hx
      rcases (mem_primeSubfieldFinset_iff p x).mp hx with ⟨c, rfl⟩
      exact ⟨c, mem_univ c, rfl⟩
  rw [hbij, ZMod.card p]

end PrimeSubfieldFinset

section OddDennistonNormFibers

variable (p : ℕ) [hp : Fact p.Prime] {F E : Type*} [Field F] [CharP F p]
  [Field E] [Algebra F E]

section WithFintype

variable [Fintype F] [Fintype E] [DecidableEq F] [DecidableEq E]

omit [DecidableEq F] in
lemma exists_card_eq_prime_pow : ∃ m : ℕ, 1 ≤ m ∧ Fintype.card F = p ^ m := by
  let _ : Algebra (ZMod p) F := (ZMod.castHom dvd_rfl F).toAlgebra
  refine ⟨Module.finrank (ZMod p) F, Module.finrank_pos, ?_⟩
  rw [← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := ZMod p) (V := F),
    Nat.card_zmod]

omit [DecidableEq F] in
lemma prime_le_card_field : p ≤ Fintype.card F := by
  obtain ⟨m, hm, hq⟩ := exists_card_eq_prime_pow p (F := F)
  rw [hq]
  exact Nat.le_self_pow (Nat.ne_of_gt hm) p

omit [CharP F p] [DecidableEq F] [DecidableEq E] in
lemma finrank_eq_two_of_card_sq
    (hE : Fintype.card E = Fintype.card F ^ 2) :
    Module.finrank F E = 2 := by
  have hcard := Module.natCard_eq_pow_finrank (K := F) (V := E)
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hE] at hcard
  exact (Nat.pow_right_injective Fintype.one_lt_card hcard).symm

omit [CharP F p] [DecidableEq F] [DecidableEq E] in
lemma algebraMap_norm_eq_pow_succ
    (hE : Fintype.card E = Fintype.card F ^ 2) (y : E) :
    algebraMap F E (Algebra.norm F y) = y ^ (Fintype.card F + 1) := by
  have h := FiniteField.algebraMap_norm_eq_pow (K := F) (K' := E) (x := y)
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hE] at h
  have hq : 1 < Fintype.card F := Fintype.one_lt_card
  have hdiv : (Fintype.card F ^ 2 - 1) / (Fintype.card F - 1) = Fintype.card F + 1 := by
    have hmul : (Fintype.card F + 1) * (Fintype.card F - 1) = Fintype.card F ^ 2 - 1 := by
      zify [hq.le, show 1 ≤ Fintype.card F ^ 2 by nlinarith]; ring
    rw [← hmul, Nat.mul_div_cancel _ (Nat.sub_pos_of_lt hq)]
  rwa [hdiv] at h

omit [CharP F p] [DecidableEq F] [DecidableEq E] in
lemma algebraMap_trace_eq_add_pow
    (hE : Fintype.card E = Fintype.card F ^ 2) (y : E) :
    algebraMap F E (Algebra.trace F E y) = y + y ^ Fintype.card F := by
  have hfin := finrank_eq_two_of_card_sq (F := F) (E := E) hE
  have h := FiniteField.algebraMap_trace_eq_sum_pow (K := F) (L := E) y
  rw [hfin, Nat.card_eq_fintype_card, sum_range_succ, sum_range_one] at h
  simpa using h

include p hp in
omit [DecidableEq F] [DecidableEq E] in
lemma norm_add_smul_eq
    (hE : Fintype.card E = Fintype.card F ^ 2) (u v : E) (t : F) :
    Algebra.norm F (u + t • v) =
      Algebra.norm F v * t ^ 2 +
        Algebra.trace F E (u * v ^ Fintype.card F) * t + Algebra.norm F u := by
  obtain ⟨m, _, hq⟩ := exists_card_eq_prime_pow p (F := F)
  have _ : CharP E p := charP_of_injective_algebraMap (algebraMap F E).injective p
  have hadd_pow : ∀ a b : E,
      (a + b) ^ Fintype.card F = a ^ Fintype.card F + b ^ Fintype.card F := by
    intro a b; rw [hq]; exact add_pow_char_pow a b p m
  have ht_pow : (algebraMap F E t) ^ Fintype.card F = algebraMap F E t := by
    rw [← map_pow, FiniteField.pow_card]
  have hv_pow2 : (v ^ Fintype.card F) ^ Fintype.card F = v := by
    rw [← pow_mul, ← sq, ← hE, FiniteField.pow_card]
  apply (algebraMap F E).injective
  rw [Algebra.smul_def]
  simp only [map_add, map_mul, map_pow, algebraMap_norm_eq_pow_succ (F := F) (E := E) hE,
    algebraMap_trace_eq_add_pow (F := F) (E := E) hE]
  simp_rw [pow_succ, hadd_pow, mul_pow, ht_pow, hv_pow2]
  ring

include p hp in
omit [DecidableEq F] [DecidableEq E] in
lemma norm_sub_mul_norm_complete_square
    (hE : Fintype.card E = Fintype.card F ^ 2)
    {u v : F} (huv : u ≠ v) (y b : E) :
    u * Algebra.norm F (y + b) - v * Algebra.norm F y =
      (u - v) * Algebra.norm F (y + (u / (u - v)) • b) -
        (u * v / (u - v)) * Algebra.norm F b := by
  have h1 := norm_add_smul_eq p hE y b 1
  have h2 := norm_add_smul_eq p hE y b (u / (u - v))
  rw [one_smul, one_pow, mul_one, mul_one] at h1
  rw [h1, h2]
  have huv0 : u - v ≠ 0 := sub_ne_zero.mpr huv
  field_simp [huv0]
  ring

omit [CharP F p] [DecidableEq F] [DecidableEq E] in
lemma norm_eq_zero_iff
    (hE : Fintype.card E = Fintype.card F ^ 2) (y : E) :
    Algebra.norm F y = 0 ↔ y = 0 := by
  constructor
  · intro h
    have hpow : y ^ (Fintype.card F + 1) = 0 := by
      rw [← algebraMap_norm_eq_pow_succ (F := F) (E := E) hE, h, map_zero]
    exact pow_eq_zero_iff (Nat.succ_ne_zero _) |>.mp hpow
  · rintro rfl; exact Algebra.norm_zero

omit [CharP F p] [DecidableEq F] [DecidableEq E] in
lemma norm_neg_of_card_sq
    (hE : Fintype.card E = Fintype.card F ^ 2) (y : E) :
    Algebra.norm F (-y) = Algebra.norm F y := by
  have hneg : (-y : E) = algebraMap F E (-1 : F) * y := by simp
  rw [hneg, map_mul, Algebra.norm_algebraMap, finrank_eq_two_of_card_sq (F := F) (E := E) hE]
  simp

omit [CharP F p] [DecidableEq E] in
lemma card_norm_fiber_of_ne_zero
    (hE : Fintype.card E = Fintype.card F ^ 2)
    {c : F} (hc : c ≠ 0) :
    #((univ : Finset E).filter fun y ↦ Algebra.norm F y = c) = Fintype.card F + 1 := by
  have h := FiniteField.natCard_norm_fiber_of_ne_zero (K := F) (L := E) hc
  have hq : 1 < Fintype.card F := Fintype.one_lt_card
  have hdiv : (Fintype.card F ^ 2 - 1) / (Fintype.card F - 1) = Fintype.card F + 1 := by
    have hmul : (Fintype.card F + 1) * (Fintype.card F - 1) = Fintype.card F ^ 2 - 1 := by
      zify [hq.le, show 1 ≤ Fintype.card F ^ 2 by nlinarith]; ring
    rw [← hmul, Nat.mul_div_cancel _ (Nat.sub_pos_of_lt hq)]
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hE, Nat.card_eq_fintype_card, hdiv] at h
  exact (Fintype.card_subtype _).symm.trans h

omit [CharP F p] [DecidableEq E] in
lemma card_norm_fiber_ite
    (hE : Fintype.card E = Fintype.card F ^ 2) (c : F) :
    #((univ : Finset E).filter fun y ↦ Algebra.norm F y = c) =
      if c = 0 then 1 else Fintype.card F + 1 := by
  split_ifs with hc
  · subst hc
    have hset : (univ : Finset E).filter (fun y ↦ Algebra.norm F y = 0) = {0} := by
      ext y; simp [norm_eq_zero_iff (F := F) (E := E) hE]
    rw [hset, card_singleton]
  · exact card_norm_fiber_of_ne_zero (F := F) (E := E) hE hc

omit [CharP F p] [DecidableEq E] in
lemma card_trace_fiber
    (hE : Fintype.card E = Fintype.card F ^ 2) (c : F) :
    #((univ : Finset E).filter fun y ↦ Algebra.trace F E y = c) = Fintype.card F := by
  have h := FiniteField.natCard_trace_fiber (K := F) (L := E) c
  rw [finrank_eq_two_of_card_sq (F := F) (E := E) hE, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card] at h
  simpa using (Fintype.card_subtype _).symm.trans h

include p hp in
omit [DecidableEq E] in
lemma card_filter_norm_sub_eq_self
    (hE : Fintype.card E = Fintype.card F ^ 2)
    {u : F} (hu : u ≠ 0) {b : E} (hb : b ≠ 0) (a : F) :
    #((univ : Finset E).filter fun y ↦
      u * Algebra.norm F (y + b) - u * Algebra.norm F y = a) = Fintype.card F := by
  classical
  have hbq0 : b ^ Fintype.card F ≠ 0 := pow_ne_zero _ hb
  have hrew : (univ : Finset E).filter (fun y ↦
      u * Algebra.norm F (y + b) - u * Algebra.norm F y = a) =
      ((univ : Finset E).filter fun z ↦ Algebra.trace F E z = u⁻¹ * a - Algebra.norm F b).image
        (fun z ↦ z * (b ^ Fintype.card F)⁻¹) := by
    ext y
    simp only [mem_filter, mem_univ, true_and, mem_image]
    have hN_add : Algebra.norm F (y + b) - Algebra.norm F y =
        Algebra.trace F E (y * b ^ Fintype.card F) + Algebra.norm F b := by
      have h := norm_add_smul_eq p hE y b 1
      rw [one_smul, one_pow, mul_one, mul_one] at h; linear_combination h
    constructor
    · intro hy
      refine ⟨y * b ^ Fintype.card F, ?_, by rw [mul_assoc, mul_inv_cancel₀ hbq0, mul_one]⟩
      have h1 : u * (Algebra.trace F E (y * b ^ Fintype.card F) + Algebra.norm F b) = a := by
        rw [← hN_add]; linear_combination hy
      have h2 := congrArg (u⁻¹ * ·) h1
      rw [inv_mul_cancel_left₀ hu] at h2; linear_combination h2
    · rintro ⟨z, hz, rfl⟩
      have hN' := norm_add_smul_eq p hE (z * (b ^ Fintype.card F)⁻¹) b 1
      rw [one_smul, one_pow, mul_one, mul_one, mul_assoc, inv_mul_cancel₀ hbq0, mul_one] at hN'
      have h1 : u * (Algebra.norm F (z * (b ^ Fintype.card F)⁻¹ + b) -
          Algebra.norm F (z * (b ^ Fintype.card F)⁻¹)) = u * (Algebra.trace F E z +
            Algebra.norm F b) := by
        congr 1; linear_combination hN'
      rw [← mul_sub, h1, hz]; linear_combination a * (mul_inv_cancel₀ hu)
  rw [hrew, card_image_of_injective _ (mul_left_injective₀ (inv_ne_zero hbq0)),
    card_trace_fiber (F := F) (E := E) hE]

include p hp in
omit [DecidableEq E] in
lemma card_filter_norm_sub_eq_of_ne
    (hE : Fintype.card E = Fintype.card F ^ 2)
    {u v : F} (huv : u ≠ v) (b : E) (a : F) :
    #((univ : Finset E).filter fun y ↦
      u * Algebra.norm F (y + b) - v * Algebra.norm F y = a) =
      if a + (u * v / (u - v)) * Algebra.norm F b = 0 then 1 else Fintype.card F + 1 := by
  classical
  have huv0 : u - v ≠ 0 := sub_ne_zero.mpr huv
  let rhs := (a + (u * v / (u - v)) * Algebra.norm F b) / (u - v)
  have hrhs0 : rhs = 0 ↔ a + (u * v / (u - v)) * Algebra.norm F b = 0 :=
    div_eq_zero_iff.trans (or_iff_left huv0)
  have hrew : (univ : Finset E).filter (fun y ↦
      u * Algebra.norm F (y + b) - v * Algebra.norm F y = a) =
      ((univ : Finset E).filter fun w ↦ Algebra.norm F w = rhs).image
        (fun w ↦ w - (u / (u - v)) • b) := by
    ext y
    simp only [mem_filter, mem_univ, true_and, mem_image]
    have hsq := norm_sub_mul_norm_complete_square p hE huv y b
    constructor
    · intro hy
      refine ⟨y + (u / (u - v)) • b, ?_, add_sub_cancel_right y _⟩
      rw [hsq] at hy
      dsimp [rhs]
      exact (eq_div_iff huv0).mpr (by linear_combination hy)
    · rintro ⟨w, hw, rfl⟩
      rw [hsq, sub_add_cancel, hw]
      dsimp [rhs]; field_simp [huv0]; ring
  rw [hrew, card_image_of_injective _ sub_left_injective,
    card_norm_fiber_ite (F := F) (E := E) hE rhs]
  simp only [hrhs0]

omit [Field F] [CharP F p] [Field E] [Algebra F E] [Fintype F] [Fintype E]
  [DecidableEq F] [DecidableEq E] in
lemma card_prod_filter_eq_sum_sigma {α β : Type*}
    (A : Finset α) (B : Finset β) (P : α → β → Prop)
    [∀ a, DecidablePred (P a)] :
    #((A ×ˢ B).filter fun t : α × β ↦ P t.1 t.2) = ∑ a ∈ A, #(B.filter (P a)) := by
  have hbij : #((A ×ˢ B).filter fun t : α × β ↦ P t.1 t.2) = #(A.sigma fun a ↦ B.filter (P a)) := by
    refine card_bij (fun t _ ↦ ⟨t.1, t.2⟩) ?_ ?_ ?_
    · rintro ⟨a, b⟩ h; rw [mem_filter, mem_product] at h
      exact mem_sigma.mpr ⟨h.1.1, mem_filter.mpr ⟨h.1.2, h.2⟩⟩
    · rintro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h
      exact Prod.ext (congrArg Sigma.fst h) (by simpa using congrArg Sigma.snd h)
    · rintro ⟨a, b⟩ h; rw [mem_sigma, mem_filter] at h
      exact ⟨(a, b), mem_filter.mpr ⟨mem_product.mpr ⟨h.1, h.2.1⟩, h.2.2⟩, rfl⟩
  rw [hbij, card_sigma]

omit [Field F] [CharP F p] [Field E] [Algebra F E] [Fintype F] [Fintype E]
  [DecidableEq F] [DecidableEq E] in
lemma filter_prod_diag_eq_image {α : Type*} [DecidableEq α] (s : Finset α) :
    (s ×ˢ s).filter (fun uv : α × α ↦ uv.1 = uv.2) = s.image fun u ↦ (u, u) := by
  ext ⟨u, v⟩
  simp only [mem_filter, mem_product, mem_image]
  exact ⟨fun ⟨⟨hu, _⟩, huv⟩ ↦ ⟨u, hu, Prod.ext rfl huv⟩,
    fun ⟨a, ha, h⟩ ↦ by obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp h; exact ⟨⟨ha, ha⟩, rfl⟩⟩

omit [Field F] [CharP F p] [Field E] [Algebra F E] [Fintype F] [Fintype E]
  [DecidableEq F] [DecidableEq E] in
lemma card_filter_prod_offDiag {α : Type*} [DecidableEq α] (s : Finset α) :
    #((s ×ˢ s).filter fun uv : α × α ↦ uv.1 ≠ uv.2) = #s * (#s - 1) := by
  have hpart := card_filter_add_card_filter_not (s := s ×ˢ s) (fun uv : α × α ↦ uv.1 = uv.2)
  rw [card_product, filter_prod_diag_eq_image,
    card_image_of_injective _ (fun _ _ h ↦ (Prod.ext_iff.mp h).1)] at hpart
  have h1 : #s * #s = #s + #s * (#s - 1) := by
    cases #s with
    | zero => simp
    | succ k => simp; ring
  exact Nat.add_left_cancel (hpart.trans h1)

end WithFintype

end OddDennistonNormFibers

section OddDennistonSet

/-- The odd-characteristic Denniston subset of `F × E`:
`oddDennistonFinset p F E =`
`{(x, y) : F × E | x ≠ 0 ∧ memPrimeSubfield p (x⁻¹ * Algebra.norm F y)}`. -/
noncomputable def oddDennistonFinset (p : ℕ) (F E : Type*) [Field F] [Fintype F]
    [DecidableEq F] [Field E] [Fintype E] [Algebra F E] : Finset (F × E) :=
  (univ : Finset (F × E)).filter fun q ↦
    q.1 ≠ 0 ∧ (q.1⁻¹ * Algebra.norm F q.2) ^ p = q.1⁻¹ * Algebra.norm F q.2

end OddDennistonSet

section OddDennistonNormFibers

variable (p : ℕ) [hp : Fact p.Prime] {F E : Type*} [Field F] [CharP F p]
  [Field E] [Algebra F E]

section WithFintype

variable [Fintype F] [Fintype E] [DecidableEq F]

@[simp, grind =]
lemma mem_oddDennistonFinset_iff (q : F × E) :
    q ∈ oddDennistonFinset p F E ↔
      q.1 ≠ 0 ∧ memPrimeSubfield p (q.1⁻¹ * Algebra.norm F q.2) := by
  rw [oddDennistonFinset, mem_filter, and_iff_right (mem_univ q), memPrimeSubfield_iff_pow_eq]

lemma zero_notMem_oddDennistonFinset :
    (0 : F × E) ∉ oddDennistonFinset p F E := by
  simp

lemma isNegClosed_oddDennistonFinset
    (hE : Fintype.card E = Fintype.card F ^ 2) :
    (oddDennistonFinset p F E).IsNegClosed := by
  rintro ⟨x, y⟩ hxy
  rw [mem_oddDennistonFinset_iff] at hxy ⊢
  change (-x) ≠ 0 ∧ memPrimeSubfield p ((-x)⁻¹ * Algebra.norm F (-y))
  refine ⟨neg_ne_zero.mpr hxy.1, ?_⟩
  rw [norm_neg_of_card_sq (F := F) (E := E) hE, inv_neg, neg_mul]
  exact memPrimeSubfield_neg p hxy.2

/-- **Cyclotomic coset product equivalence**: if `α : E` generates `Eˣ` and `ω = Algebra.norm F α`,
then `q ∈ oddDennistonFinset p F E` iff
`q ∈ ⋃_{i = 0}^{e - 1} (ω^i ⟨ω^e⟩) × (α^i ⟨α^e⟩ ∪ {0})`
where `e = (|F| - 1) / (p - 1)`. -/
theorem mem_oddDennistonFinset_iff_cyclotomic
    (hE : Fintype.card E = Fintype.card F ^ 2) {α : E}
    (hα : ∀ y : E, y ≠ 0 → ∃ m : ℕ, α ^ m = y) (q : F × E) :
    q ∈ oddDennistonFinset p F E ↔
      ∃ i < (Fintype.card F - 1) / (p - 1),
        (∃ j : ℕ, q.1 = (Algebra.norm F α) ^ i *
          ((Algebra.norm F α) ^ ((Fintype.card F - 1) / (p - 1))) ^ j) ∧
        (q.2 = 0 ∨ ∃ k : ℕ, q.2 = α ^ i *
          (α ^ ((Fintype.card F - 1) / (p - 1))) ^ k) := by
  classical
  rcases q with ⟨x, y⟩
  rw [mem_oddDennistonFinset_iff]
  have hp1 : 1 < p := hp.out.one_lt
  have hp_sub_pos : 0 < p - 1 := Nat.sub_pos_of_lt hp1
  obtain ⟨mF, _, hq⟩ := exists_card_eq_prime_pow p (F := F)
  have hdvd_e : p - 1 ∣ Fintype.card F - 1 := by
    rw [hq]; simpa only [one_pow] using Nat.sub_dvd_pow_sub_pow p 1 mF
  set e := (Fintype.card F - 1) / (p - 1)
  have he_mul : (p - 1) * e = Fintype.card F - 1 := Nat.mul_div_cancel' hdvd_e
  have he_pos : 0 < e := by
    have hq1 : 0 < Fintype.card F - 1 := Nat.sub_pos_of_lt Fintype.one_lt_card
    exact Nat.pos_of_ne_zero fun he0 ↦ by rw [he0, mul_zero] at he_mul; exact hq1.ne' he_mul.symm
  have hω_gen : ∀ z : F, z ≠ 0 → ∃ m : ℕ, (Algebra.norm F α) ^ m = z := by
    intro z hz
    obtain ⟨u, hu⟩ := FiniteField.unitsMap_norm_surjective F E (Units.mk0 z hz)
    obtain ⟨m, hm⟩ := hα (u : E) u.ne_zero
    refine ⟨m, ?_⟩
    rw [← map_pow, hm]
    exact congrArg Units.val hu
  have hω_pow_card : ∀ a : F, a ≠ 0 → a ^ (Fintype.card F - 1) = 1 :=
    fun a ha ↦ FiniteField.pow_card_sub_one_eq_one a ha
  have hmem_prime_pow : ∀ u : F, u ≠ 0 → (memPrimeSubfield p u ↔ u ^ (p - 1) = 1) := by
    intro u hu
    rw [memPrimeSubfield_iff_pow_eq]
    constructor
    · intro h
      have h1 : u ^ (p - 1 + 1) = u * 1 := by rw [Nat.sub_add_cancel hp1.le, mul_one]; exact h
      have h2 : u * u ^ (p - 1) = u * 1 := by rw [← pow_succ', h1]
      exact mul_left_cancel₀ hu h2
    · intro h
      have h1 : u ^ p = u ^ (p - 1 + 1) := by rw [Nat.sub_add_cancel hp1.le]
      rw [h1, pow_succ', h, mul_one]
  have hα0 : α ≠ 0 := by
    classical
    have hE_gt2 : 2 < Fintype.card E := by
      have hq2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
      rw [hE]; nlinarith
    have hcard_s : 0 < #(((univ : Finset E).erase 0).erase 1) := by
      have h1 : #((univ : Finset E).erase 0) = Fintype.card E - 1 := by
        rw [card_erase_of_mem (mem_univ _), card_univ]
      have h2 : #(((univ : Finset E).erase 0).erase 1) ≥ #((univ : Finset E).erase 0) - 1 :=
        pred_card_le_card_erase
      omega
    obtain ⟨w, hw⟩ := card_pos.mp hcard_s
    rw [mem_erase, mem_erase] at hw
    obtain ⟨r, hr⟩ := hα w hw.2.1
    intro h0
    rcases r with _ | r
    · simp only [pow_zero] at hr; exact hw.1 hr.symm
    · rw [pow_succ, h0, mul_zero] at hr; exact hw.2.1 hr.symm
  have hω0 : Algebra.norm F α ≠ 0 := (norm_eq_zero_iff (F := F) (E := E) hE α).not.mpr hα0
  have hω_inj : ∀ k₁ k₂ : Fin (Fintype.card F - 1),
      (Algebra.norm F α) ^ k₁.val = (Algebra.norm F α) ^ k₂.val → k₁ = k₂ := by
    have hlt_ord : ∀ a b : Fin (Fintype.card F - 1),
        a.val < b.val → (Algebra.norm F α) ^ a.val = (Algebra.norm F α) ^ b.val → False := by
      intro a b hab hk
      have hdiff : (Algebra.norm F α) ^ (b.val - a.val) = 1 := by
        apply mul_left_cancel₀ (pow_ne_zero a.val hω0)
        rw [← pow_add, Nat.add_sub_cancel' hab.le, mul_one]; exact hk.symm
      have hsurj : ∀ z : F, z ≠ 0 → ∃ r < b.val - a.val, (Algebra.norm F α) ^ r = z := by
        intro z hz
        obtain ⟨r, hr⟩ := hω_gen z hz
        refine ⟨r % (b.val - a.val), Nat.mod_lt r (Nat.sub_pos_of_lt hab), ?_⟩
        rw [← hr]
        conv_rhs => rw [← Nat.div_add_mod r (b.val - a.val)]
        rw [pow_add, pow_mul, hdiff, one_pow, one_mul]
      have hle_nz : #((univ : Finset F).erase 0) ≤ b.val - a.val := by
        have hsub : (univ : Finset F).erase 0 ⊆
            (range (b.val - a.val)).image (fun r ↦ (Algebra.norm F α) ^ r) := by
          intro z hz
          obtain ⟨r, hr, rfl⟩ := hsurj z (ne_of_mem_erase hz)
          exact mem_image_of_mem _ (mem_range.mpr hr)
        exact (card_le_card hsub).trans (card_image_le.trans (by rw [card_range]))
      rw [card_erase_of_mem (mem_univ (0 : F)), card_univ] at hle_nz
      omega
    intro k₁ k₂ hk
    rcases lt_trichotomy k₁.val k₂.val with h12 | h12 | h21
    · exact (hlt_ord k₁ k₂ h12 hk).elim
    · exact Fin.ext h12
    · exact (hlt_ord k₂ k₁ h21 hk.symm).elim
  constructor
  · rintro ⟨hx0, hmem⟩
    obtain ⟨m, hm⟩ := hω_gen x hx0
    by_cases hy0 : y = 0
    · subst hy0
      refine ⟨m % e, Nat.mod_lt m he_pos, ⟨m / e, ?_⟩, Or.inl rfl⟩
      rw [← hm, ← pow_mul, ← pow_add, Nat.mod_add_div]
    · obtain ⟨n, hn⟩ := hα y hy0
      have hN : Algebra.norm F y = (Algebra.norm F α) ^ n := by rw [← hn, map_pow]
      have hprod : ((Algebra.norm F α) ^ (n + (Fintype.card F - 1 - m % (Fintype.card F - 1)))) =
          x⁻¹ * Algebra.norm F y := by
        have hxm : x = (Algebra.norm F α) ^ (m % (Fintype.card F - 1)) := by
          rw [← hm]
          conv_lhs => rw [← Nat.div_add_mod m (Fintype.card F - 1)]
          rw [pow_add, pow_mul, hω_pow_card _ hω0, one_pow, one_mul]
        have hle : m % (Fintype.card F - 1) ≤ Fintype.card F - 1 :=
          (Nat.mod_lt m (Nat.sub_pos_of_lt Fintype.one_lt_card)).le
        rw [hN, hxm]
        apply mul_left_cancel₀ (pow_ne_zero (m % (Fintype.card F - 1)) hω0)
        rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hω0), one_mul, ← pow_add,
          show m % (Fintype.card F - 1) +
            (n + (Fintype.card F - 1 - m % (Fintype.card F - 1))) =
            (Fintype.card F - 1) + n by omega,
          pow_add, hω_pow_card _ hω0, one_mul]
      have hne0 : x⁻¹ * Algebra.norm F y ≠ 0 :=
        mul_ne_zero (inv_ne_zero hx0) ((norm_eq_zero_iff (F := F) (E := E) hE y).not.mpr hy0)
      have hpow1 := (hmem_prime_pow _ hne0).mp hmem
      rw [← hprod, ← pow_mul] at hpow1
      have hord : Fintype.card F - 1 ∣
          (n + (Fintype.card F - 1 - m % (Fintype.card F - 1))) * (p - 1) := by
        by_contra hdvd
        set rem := ((n + (Fintype.card F - 1 - m % (Fintype.card F - 1))) * (p - 1)) %
            (Fintype.card F - 1)
        have hlt : rem < Fintype.card F - 1 :=
          Nat.mod_lt _ (Nat.sub_pos_of_lt Fintype.one_lt_card)
        have hpos : 0 < rem := Nat.pos_of_ne_zero fun h0 ↦ hdvd (Nat.dvd_of_mod_eq_zero h0)
        have hrem_pow : (Algebra.norm F α) ^ rem = 1 := by
          have hdiv_mod := Nat.div_add_mod
            ((n + (Fintype.card F - 1 - m % (Fintype.card F - 1))) * (p - 1))
            (Fintype.card F - 1)
          rw [← hdiv_mod, pow_add, pow_mul, hω_pow_card _ hω0, one_pow, one_mul] at hpow1
          exact hpow1
        have h0_lt : 0 < Fintype.card F - 1 := Nat.sub_pos_of_lt Fintype.one_lt_card
        have heq_fin := hω_inj ⟨rem, hlt⟩ ⟨0, h0_lt⟩ (by simpa using hrem_pow)
        exact hpos.ne' (congrArg Fin.val heq_fin)
      have he_dvd : e ∣ n + (Fintype.card F - 1 - m % (Fintype.card F - 1)) := by
        rcases hord with ⟨t, ht⟩
        have ht' : (p - 1) * (n + (Fintype.card F - 1 - m % (Fintype.card F - 1))) =
            (p - 1) * (e * t) := by
          calc
            (p - 1) * (n + (Fintype.card F - 1 - m % (Fintype.card F - 1)))
                = (n + (Fintype.card F - 1 - m % (Fintype.card F - 1))) * (p - 1) :=
              mul_comm _ _
            _ = (Fintype.card F - 1) * t := ht
            _ = (p - 1) * e * t := by rw [he_mul]
            _ = (p - 1) * (e * t) := mul_assoc _ _ _
        exact ⟨t, mul_left_cancel₀ hp_sub_pos.ne' ht'⟩
      have he_dvd_card : e ∣ Fintype.card F - 1 := ⟨p - 1, by rw [mul_comm, he_mul]⟩
      have he_mod : n % e = m % e := by
        have h1 : (n + (Fintype.card F - 1 - m % (Fintype.card F - 1))) % e = 0 :=
          Nat.mod_eq_zero_of_dvd he_dvd
        have hle : m % (Fintype.card F - 1) ≤ Fintype.card F - 1 :=
          (Nat.mod_lt m (Nat.sub_pos_of_lt Fintype.one_lt_card)).le
        have hsum : n + (Fintype.card F - 1 - m % (Fintype.card F - 1)) +
            m % (Fintype.card F - 1) = n + (Fintype.card F - 1) := by omega
        have hm1 : (m % (Fintype.card F - 1)) % e = m % e :=
          Nat.mod_mod_of_dvd m he_dvd_card
        have hc1 : (Fintype.card F - 1) % e = 0 := Nat.mod_eq_zero_of_dvd he_dvd_card
        calc
          n % e = (n % e + (Fintype.card F - 1) % e) % e := by simp [hc1]
          _ = (n + (Fintype.card F - 1)) % e := (Nat.add_mod _ _ _).symm
          _ = ((n + (Fintype.card F - 1 - m % (Fintype.card F - 1))) +
              m % (Fintype.card F - 1)) % e := by rw [hsum]
          _ = (0 + m % e) % e := by rw [Nat.add_mod, h1, hm1]
          _ = m % e := by simp
      refine ⟨m % e, Nat.mod_lt m he_pos, ⟨m / e, ?_⟩, Or.inr ⟨n / e, ?_⟩⟩
      · rw [← hm, ← pow_mul, ← pow_add, Nat.mod_add_div]
      · rw [← hn, ← he_mod, ← pow_mul, ← pow_add, Nat.mod_add_div]
  · rintro ⟨i, _, ⟨j, rfl⟩, hy⟩
    refine ⟨mul_ne_zero (pow_ne_zero i hω0) (pow_ne_zero j (pow_ne_zero e hω0)), ?_⟩
    rcases hy with rfl | ⟨k, rfl⟩
    · simp [memPrimeSubfield_zero]
    · have hN : Algebra.norm F (α ^ i * (α ^ e) ^ k) =
          (Algebra.norm F α) ^ i * ((Algebra.norm F α) ^ e) ^ k := by
        simp only [map_mul, map_pow]
      rw [hN]
      have hdiv : ((Algebra.norm F α) ^ i * ((Algebra.norm F α) ^ e) ^ j)⁻¹ *
          ((Algebra.norm F α) ^ i * ((Algebra.norm F α) ^ e) ^ k) =
          (((Algebra.norm F α) ^ j)⁻¹ * (Algebra.norm F α) ^ k) ^ e := by
        simp only [← pow_mul, mul_comm e, mul_pow, inv_pow]
        field_simp [hω0]
      rw [hdiv]
      have hu0 : ((Algebra.norm F α) ^ j)⁻¹ * (Algebra.norm F α) ^ k ≠ 0 :=
        mul_ne_zero (inv_ne_zero (pow_ne_zero j hω0)) (pow_ne_zero k hω0)
      rw [hmem_prime_pow _ (pow_ne_zero e hu0), ← pow_mul, mul_comm e (p - 1), he_mul]
      exact hω_pow_card _ hu0

/-- Cardinality of `oddDennistonFinset p F E`:
`#(oddDennistonFinset p F E) = (|F| - 1) * ((p - 1) * (|F| + 1) + 1)`. -/
theorem card_oddDennistonFinset
    (hE : Fintype.card E = Fintype.card F ^ 2) :
    #(oddDennistonFinset p F E) = (Fintype.card F - 1) * ((p - 1) * (Fintype.card F + 1) + 1) := by
  classical
  have hfib : ∀ x : F, x ≠ 0 →
      #((univ : Finset E).filter fun y ↦ (x⁻¹ * Algebra.norm F y) ^ p = x⁻¹ * Algebra.norm F y) =
        (p - 1) * (Fintype.card F + 1) + 1 := by
    intro x hx
    let P : Finset F := primeSubfieldFinset F p
    have hPcard : #P = p := card_primeSubfieldFinset p
    have h0P : (0 : F) ∈ P := (mem_primeSubfieldFinset_iff p 0).mpr (memPrimeSubfield_zero p)
    have hpart :
        #((univ : Finset E).filter fun y ↦ (x⁻¹ * Algebra.norm F y) ^ p = x⁻¹ * Algebra.norm F y) =
          ∑ c ∈ P, #((univ : Finset E).filter fun y ↦ Algebra.norm F y = x * c) := by
      rw [← card_biUnion]
      · congr 1; ext y
        simp only [mem_filter, mem_univ, true_and, mem_biUnion, P, mem_primeSubfieldFinset_iff,
          memPrimeSubfield_iff_pow_eq]
        constructor
        · intro h; exact ⟨x⁻¹ * Algebra.norm F y, h, by rw [mul_inv_cancel_left₀ hx]⟩
        · rintro ⟨c, hc, hEq⟩; rw [hEq, inv_mul_cancel_left₀ hx]; exact hc
      · intro c₁ _ c₂ _ hne
        change Disjoint _ _
        rw [disjoint_left]
        intro y hy₁ hy₂
        exact hne (mul_left_cancel₀ hx ((mem_filter.mp hy₁).2.symm.trans (mem_filter.mp hy₂).2))
    rw [hpart, ← add_sum_erase P _ h0P]
    have hzero : #((univ : Finset E).filter fun y ↦ Algebra.norm F y = x * 0) = 1 := by
      rw [mul_zero]; simpa using card_norm_fiber_ite (F := F) (E := E) hE 0
    have hnz : ∑ c ∈ P.erase 0, #((univ : Finset E).filter fun y ↦ Algebra.norm F y = x * c) =
        (p - 1) * (Fintype.card F + 1) := by
      have hcongr : ∑ c ∈ P.erase 0, #((univ : Finset E).filter fun y ↦ Algebra.norm F y = x * c) =
          ∑ _c ∈ P.erase 0, (Fintype.card F + 1) :=
        sum_congr rfl fun c hc ↦
          card_norm_fiber_of_ne_zero (F := F) (E := E) hE (mul_ne_zero hx (ne_of_mem_erase hc))
      rw [hcongr, sum_const, card_erase_of_mem h0P, hPcard, smul_eq_mul]
    rw [hzero, hnz, add_comm]
  have hsigma : #(oddDennistonFinset p F E) =
      #(((univ : Finset F).erase 0).sigma fun x ↦
        (univ : Finset E).filter fun y ↦
          (x⁻¹ * Algebra.norm F y) ^ p = x⁻¹ * Algebra.norm F y) := by
    refine card_bij (fun q _ ↦ ⟨q.1, q.2⟩) ?_ ?_ ?_
    · rintro ⟨x, y⟩ hq
      rw [oddDennistonFinset, mem_filter] at hq
      exact mem_sigma.mpr ⟨mem_erase.mpr ⟨hq.2.1, mem_univ _⟩, mem_filter.mpr ⟨mem_univ _, hq.2.2⟩⟩
    · rintro ⟨x₁, y₁⟩ _ ⟨x₂, y₂⟩ _ h
      exact Prod.ext (congrArg Sigma.fst h) (by simpa using congrArg Sigma.snd h)
    · rintro ⟨x, y⟩ h
      rw [mem_sigma, mem_erase, mem_filter] at h
      exact ⟨(x, y), by rw [oddDennistonFinset, mem_filter]; exact ⟨mem_univ _, h.1.1, h.2.2⟩, rfl⟩
  rw [hsigma, card_sigma]
  have hcongr : ∑ x ∈ (univ : Finset F).erase 0,
        #((univ : Finset E).filter fun y ↦ (x⁻¹ * Algebra.norm F y) ^ p = x⁻¹ * Algebra.norm F y) =
      ∑ _x ∈ (univ : Finset F).erase 0, ((p - 1) * (Fintype.card F + 1) + 1) :=
    sum_congr rfl fun x hx ↦ hfib x (ne_of_mem_erase hx)
  rw [hcongr, sum_const, card_erase_of_mem (mem_univ (0 : F)), card_univ, smul_eq_mul]

/-- Vertical difference count `addDiffCount D D (0, b)` for `b ≠ 0`. -/
lemma card_oddDennistonFinset_diff_a0 [DecidableEq E]
    (hE : Fintype.card E = Fintype.card F ^ 2) {b : E} (hb : b ≠ 0) :
    addDiffCount (oddDennistonFinset p F E) (oddDennistonFinset p F E) (0, b) =
      (p * Fintype.card F - Fintype.card F + p) * (p - 1) := by
  have hp1 : 1 ≤ p := hp.out.pos
  have hp2 : 2 ≤ p := hp.out.two_le
  have hp_le_q : p ≤ Fintype.card F := prime_le_card_field p (F := F)
  let P : Finset F := primeSubfieldFinset F p
  have hPcard : #P = p := card_primeSubfieldFinset p
  have h0P : (0 : F) ∈ P := (mem_primeSubfieldFinset_iff p 0).mpr (memPrimeSubfield_zero p)
  let P0 : Finset F := P.erase 0
  have hP0card : #P0 = p - 1 := by rw [card_erase_of_mem h0P, hPcard]
  have hNb : Algebra.norm F b ≠ 0 := (norm_eq_zero_iff (F := F) (E := E) hE b).not.mpr hb
  let S0 : Finset (F × E) :=
    ((univ : Finset F).erase 0 ×ˢ (univ : Finset E)).filter fun q ↦
      (q.1⁻¹ * Algebra.norm F (q.2 + b)) ^ p = q.1⁻¹ * Algebra.norm F (q.2 + b) ∧
      (q.1⁻¹ * Algebra.norm F q.2) ^ p = q.1⁻¹ * Algebra.norm F q.2
  have hdiff : addDiffCount (oddDennistonFinset p F E) (oddDennistonFinset p F E) (0, b) = #S0 := by
    rw [addDiffCount_eq_card_filter_sub]
    refine card_bij (fun pq _ ↦ pq.2) ?_ ?_ ?_
    · rintro ⟨⟨x₁, y₁⟩, ⟨x₂, y₂⟩⟩ h
      rw [mem_filter, mem_product, oddDennistonFinset, mem_filter, mem_filter] at h
      obtain ⟨⟨⟨_, hx₁, h₁⟩, ⟨_, hx₂, h₂⟩⟩, hsub⟩ := h
      simp only [Prod.mk_sub_mk, Prod.mk.injEq] at hsub
      have hx12 : x₁ = x₂ := sub_eq_zero.mp hsub.1
      have hy12 : y₁ = y₂ + b := by rw [add_comm]; exact sub_eq_iff_eq_add.mp hsub.2
      rw [hx12, hy12] at h₁
      exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_erase.mpr ⟨hx₂, mem_univ _⟩, mem_univ _⟩,
        h₁, h₂⟩
    · rintro ⟨⟨x₁, y₁⟩, q₁⟩ h₁ ⟨⟨x₂, y₂⟩, q₂⟩ h₂ (rfl : q₁ = q₂)
      rw [mem_filter] at h₁ h₂
      exact Prod.ext (sub_left_injective (h₁.2.trans h₂.2.symm)) rfl
    · rintro ⟨x, y⟩ h
      rw [mem_filter, mem_product, mem_erase] at h
      refine ⟨((x, y + b), (x, y)), ?_, rfl⟩
      rw [mem_filter, mem_product, oddDennistonFinset, mem_filter, mem_filter]
      exact ⟨⟨⟨mem_univ _, h.1.1.1, h.2.1⟩, ⟨mem_univ _, h.1.1.1, h.2.2⟩⟩, by ext <;> simp⟩
  rw [hdiff]
  have hS0_split : #S0 =
      #(S0.filter fun q ↦ q.2 = -b) + #(S0.filter fun q ↦ q.2 = 0) +
        #(S0.filter fun q ↦ q.2 ≠ -b ∧ q.2 ≠ 0) := by
    have h1 := card_filter_add_card_filter_not (s := S0) (fun q : F × E ↦ q.2 = -b ∨ q.2 = 0)
    have hdisj : Disjoint (S0.filter fun q ↦ q.2 = -b) (S0.filter fun q ↦ q.2 = 0) := by
      rw [disjoint_left]; rintro ⟨x, y⟩ h1 h2
      exact hb (neg_eq_zero.mp ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2))
    have hunion : S0.filter (fun q ↦ q.2 = -b ∨ q.2 = 0) =
        (S0.filter fun q ↦ q.2 = -b) ∪ (S0.filter fun q ↦ q.2 = 0) := by
      ext q; simp only [mem_filter, mem_union]; tauto
    have hrest : S0.filter (fun q ↦ ¬ (q.2 = -b ∨ q.2 = 0)) =
        S0.filter (fun q ↦ q.2 ≠ -b ∧ q.2 ≠ 0) := by
      ext q; simp only [mem_filter, not_or]
    rw [hunion, card_union_of_disjoint hdisj, hrest] at h1
    exact h1.symm
  have hNneg : Algebra.norm F (-b) = Algebra.norm F b := norm_neg_of_card_sq (F := F) (E := E) hE b
  have hyb_card : #(S0.filter fun q ↦ q.2 = -b) = p - 1 := by
    have hbij : #(S0.filter fun q ↦ q.2 = -b) = #P0 := by
      refine card_bij (fun q _ ↦ q.1⁻¹ * Algebra.norm F b) ?_ ?_ ?_
      · rintro ⟨x, y⟩ h
        rcases mem_filter.mp h with ⟨hS, rfl⟩
        rcases mem_filter.mp hS with ⟨hprod, _, h₂⟩
        have hx0 : x ≠ 0 := ne_of_mem_erase (mem_product.mp hprod).1
        rw [hNneg] at h₂
        exact mem_erase.mpr ⟨mul_ne_zero (inv_ne_zero hx0) hNb,
          mem_filter.mpr ⟨mem_univ _, h₂⟩⟩
      · rintro ⟨x₁, y₁⟩ h₁ ⟨x₂, y₂⟩ h₂ hEq
        exact Prod.ext (inv_injective (mul_right_cancel₀ hNb hEq))
          ((mem_filter.mp h₁).2.trans (mem_filter.mp h₂).2.symm)
      · intro v hv
        rcases mem_erase.mp hv with ⟨hv0, hvP⟩
        have hv_pow : v ^ p = v := (mem_filter.mp hvP).2
        refine ⟨(Algebra.norm F b * v⁻¹, -b), ?_, ?_⟩
        · refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr
            ⟨mem_erase.mpr ⟨mul_ne_zero hNb (inv_ne_zero hv0), mem_univ _⟩, mem_univ _⟩, ?_, ?_⟩,
            rfl⟩
          · rw [neg_add_cancel, Algebra.norm_zero, mul_zero, zero_pow hp.out.ne_zero]
          · rw [hNneg, show (Algebra.norm F b * v⁻¹)⁻¹ * Algebra.norm F b = v by
              field_simp [hNb, hv0]]
            exact hv_pow
        · field_simp [hNb, hv0]
    rw [hbij, hP0card]
  have hy0_card : #(S0.filter fun q ↦ q.2 = 0) = p - 1 := by
    have hbij : #(S0.filter fun q ↦ q.2 = 0) = #P0 := by
      refine card_bij (fun q _ ↦ q.1⁻¹ * Algebra.norm F b) ?_ ?_ ?_
      · rintro ⟨x, y⟩ h
        rcases mem_filter.mp h with ⟨hS, rfl⟩
        rcases mem_filter.mp hS with ⟨hprod, h₁, _⟩
        have hx0 : x ≠ 0 := ne_of_mem_erase (mem_product.mp hprod).1
        rw [zero_add] at h₁
        exact mem_erase.mpr ⟨mul_ne_zero (inv_ne_zero hx0) hNb,
          mem_filter.mpr ⟨mem_univ _, h₁⟩⟩
      · rintro ⟨x₁, y₁⟩ h₁ ⟨x₂, y₂⟩ h₂ hEq
        exact Prod.ext (inv_injective (mul_right_cancel₀ hNb hEq))
          ((mem_filter.mp h₁).2.trans (mem_filter.mp h₂).2.symm)
      · intro u hu
        rcases mem_erase.mp hu with ⟨hu0, huP⟩
        have hu_pow : u ^ p = u := (mem_filter.mp huP).2
        refine ⟨(Algebra.norm F b * u⁻¹, 0), ?_, ?_⟩
        · refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr
            ⟨mem_erase.mpr ⟨mul_ne_zero hNb (inv_ne_zero hu0), mem_univ _⟩, mem_univ _⟩, ?_, ?_⟩,
            rfl⟩
          · rw [zero_add, show (Algebra.norm F b * u⁻¹)⁻¹ * Algebra.norm F b = u by
              field_simp [hNb, hu0]]
            exact hu_pow
          · rw [Algebra.norm_zero, mul_zero, zero_pow hp.out.ne_zero]
        · field_simp [hNb, hu0]
    rw [hbij, hP0card]
  have hrest_card : #(S0.filter fun q ↦ q.2 ≠ -b ∧ q.2 ≠ 0) =
      (p - 1) * Fintype.card F + (p - 1) * (p - 2) * (Fintype.card F + 1) := by
    let T : Finset ((F × F) × E) := ((P0 ×ˢ P0) ×ˢ (univ : Finset E)).filter fun t ↦
      t.1.1 * Algebra.norm F (t.2 + b) - t.1.2 * Algebra.norm F t.2 = 0
    have hbij : #(S0.filter fun q ↦ q.2 ≠ -b ∧ q.2 ≠ 0) = #T := by
      refine card_bij (fun q _ ↦ (((Algebra.norm F (q.2 + b))⁻¹ * q.1,
          (Algebra.norm F q.2)⁻¹ * q.1), q.2)) ?_ ?_ ?_
      · rintro ⟨x, y⟩ h
        rcases mem_filter.mp h with ⟨hS, hyb, hy0⟩
        rcases mem_filter.mp hS with ⟨hprod, h₁, h₂⟩
        have hx0 : x ≠ 0 := ne_of_mem_erase (mem_product.mp hprod).1
        have hNyb : Algebra.norm F (y + b) ≠ 0 :=
          (norm_eq_zero_iff (F := F) (E := E) hE _).not.mpr fun h0 ↦
            hyb (eq_neg_of_add_eq_zero_left h0)
        have hNy : Algebra.norm F y ≠ 0 := (norm_eq_zero_iff (F := F) (E := E) hE y).not.mpr hy0
        have hc : (Algebra.norm F (y + b))⁻¹ * x ∈ P0 := by
          refine mem_erase.mpr ⟨mul_ne_zero (inv_ne_zero hNyb) hx0,
            (mem_primeSubfieldFinset_iff p _).mpr ?_⟩
          rw [show (Algebra.norm F (y + b))⁻¹ * x = (x⁻¹ * Algebra.norm F (y + b))⁻¹ by
            field_simp [hx0, hNyb]]
          exact memPrimeSubfield_inv p ((memPrimeSubfield_iff_pow_eq p _).mpr h₁)
        have hd : (Algebra.norm F y)⁻¹ * x ∈ P0 := by
          refine mem_erase.mpr ⟨mul_ne_zero (inv_ne_zero hNy) hx0,
            (mem_primeSubfieldFinset_iff p _).mpr ?_⟩
          rw [show (Algebra.norm F y)⁻¹ * x = (x⁻¹ * Algebra.norm F y)⁻¹ by
            field_simp [hx0, hNy]]
          exact memPrimeSubfield_inv p ((memPrimeSubfield_iff_pow_eq p _).mpr h₂)
        refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_product.mpr ⟨hc, hd⟩, mem_univ _⟩, ?_⟩
        field_simp [hNyb, hNy]
        ring
      · rintro ⟨x₁, y₁⟩ h₁ ⟨x₂, y₂⟩ h₂ hEq
        have hy : y₁ = y₂ := congrArg Prod.snd hEq
        subst hy
        have h1 : (Algebra.norm F y₁)⁻¹ * x₁ = (Algebra.norm F y₁)⁻¹ * x₂ :=
          congrArg (fun t ↦ t.1.2) hEq
        have hNy : Algebra.norm F y₁ ≠ 0 :=
          (norm_eq_zero_iff (F := F) (E := E) hE y₁).not.mpr (mem_filter.mp h₁).2.2
        exact Prod.ext (mul_left_cancel₀ (inv_ne_zero hNy) h1) rfl
      · rintro ⟨⟨c, d⟩, y⟩ h
        rcases mem_filter.mp h with ⟨hprod, hcd⟩
        rcases mem_product.mp (mem_product.mp hprod).1 with ⟨hc, hd⟩
        have hc0 : c ≠ 0 := ne_of_mem_erase hc
        have hd0 : d ≠ 0 := ne_of_mem_erase hd
        have heq_norm : c * Algebra.norm F (y + b) = d * Algebra.norm F y := sub_eq_zero.mp hcd
        have hyb : y ≠ -b := by
          rintro rfl
          rw [neg_add_cancel, Algebra.norm_zero, mul_zero, hNneg] at heq_norm
          exact hNb (mul_eq_zero.mp heq_norm.symm |>.resolve_left hd0)
        have hy0 : y ≠ 0 := by
          rintro rfl
          rw [zero_add, Algebra.norm_zero, mul_zero] at heq_norm
          exact hNb (mul_eq_zero.mp heq_norm |>.resolve_left hc0)
        have hNyb : Algebra.norm F (y + b) ≠ 0 :=
          (norm_eq_zero_iff (F := F) (E := E) hE _).not.mpr fun h0 ↦
            hyb (eq_neg_of_add_eq_zero_left h0)
        have hNy : Algebra.norm F y ≠ 0 := (norm_eq_zero_iff (F := F) (E := E) hE y).not.mpr hy0
        let x := c * Algebra.norm F (y + b)
        have hx0 : x ≠ 0 := mul_ne_zero hc0 hNyb
        refine ⟨(x, y), ?_, ?_⟩
        · refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr
            ⟨mem_erase.mpr ⟨hx0, mem_univ _⟩, mem_univ _⟩, ?_, ?_⟩, hyb, hy0⟩
          · rw [← memPrimeSubfield_iff_pow_eq p,
              show x⁻¹ * Algebra.norm F (y + b) = c⁻¹ by dsimp [x]; field_simp [hc0, hNyb]]
            exact memPrimeSubfield_inv p ((mem_primeSubfieldFinset_iff p c).mp (mem_erase.mp hc).2)
          · rw [← memPrimeSubfield_iff_pow_eq p,
              show x⁻¹ * Algebra.norm F y = d⁻¹ by
                dsimp [x]; rw [heq_norm]; field_simp [hd0, hNy]]
            exact memPrimeSubfield_inv p ((mem_primeSubfieldFinset_iff p d).mp (mem_erase.mp hd).2)
        · refine Prod.ext (Prod.ext ?_ ?_) rfl
          · dsimp [x]; field_simp [hNyb]
          · dsimp [x]; rw [heq_norm]; field_simp [hNy]
    have hT_sigma : #T = ∑ cd ∈ P0 ×ˢ P0, #((univ : Finset E).filter fun y ↦
        cd.1 * Algebra.norm F (y + b) - cd.2 * Algebra.norm F y = 0) :=
      card_prod_filter_eq_sum_sigma (P0 ×ˢ P0) (univ : Finset E)
        (fun cd y ↦ cd.1 * Algebra.norm F (y + b) - cd.2 * Algebra.norm F y = 0)
    have hpart := sum_filter_add_sum_filter_not (P0 ×ˢ P0) (fun cd : F × F ↦ cd.1 = cd.2)
      (fun cd : F × F ↦ #((univ : Finset E).filter fun y ↦
        cd.1 * Algebra.norm F (y + b) - cd.2 * Algebra.norm F y = 0))
    have hdiag_sum :
        ∑ cd ∈ (P0 ×ˢ P0).filter (fun cd : F × F ↦ cd.1 = cd.2),
            #((univ : Finset E).filter fun y ↦
              cd.1 * Algebra.norm F (y + b) - cd.2 * Algebra.norm F y = 0) =
          (p - 1) * Fintype.card F := by
      rw [filter_prod_diag_eq_image, sum_image (fun _ _ _ _ h ↦ (Prod.ext_iff.mp h).1)]
      dsimp only
      have hcongr : ∑ c ∈ P0, #((univ : Finset E).filter fun y ↦
            c * Algebra.norm F (y + b) - c * Algebra.norm F y = 0) =
          ∑ _c ∈ P0, Fintype.card F := sum_congr rfl fun c hc ↦
        card_filter_norm_sub_eq_self p hE (ne_of_mem_erase hc) hb 0
      rw [hcongr, sum_const, hP0card, smul_eq_mul]
    have hoff_sum :
        ∑ cd ∈ (P0 ×ˢ P0).filter (fun cd : F × F ↦ ¬ cd.1 = cd.2),
            #((univ : Finset E).filter fun y ↦
              cd.1 * Algebra.norm F (y + b) - cd.2 * Algebra.norm F y = 0) =
          (p - 1) * (p - 2) * (Fintype.card F + 1) := by
      have hcongr :
          ∑ cd ∈ (P0 ×ˢ P0).filter (fun cd : F × F ↦ ¬ cd.1 = cd.2),
              #((univ : Finset E).filter fun y ↦
                cd.1 * Algebra.norm F (y + b) - cd.2 * Algebra.norm F y = 0) =
            ∑ _cd ∈ (P0 ×ˢ P0).filter (fun cd : F × F ↦ ¬ cd.1 = cd.2),
              (Fintype.card F + 1) := by
        refine sum_congr rfl fun cd hcd ↦ ?_
        rw [mem_filter, mem_product] at hcd
        rw [card_filter_norm_sub_eq_of_ne p hE hcd.2 b 0, zero_add]
        have hnz : cd.1 * cd.2 / (cd.1 - cd.2) * Algebra.norm F b ≠ 0 :=
          mul_ne_zero (div_ne_zero (mul_ne_zero (ne_of_mem_erase hcd.1.1)
            (ne_of_mem_erase hcd.1.2)) (sub_ne_zero.mpr hcd.2)) hNb
        simp only [hnz, ↓reduceIte]
      have hoff_card : #((P0 ×ˢ P0).filter fun cd : F × F ↦ ¬ cd.1 = cd.2) = (p - 1) * (p - 2) := by
        have hc := card_filter_prod_offDiag P0
        rw [hP0card, show p - 1 - 1 = p - 2 by omega] at hc
        exact hc
      rw [hcongr, sum_const, hoff_card, smul_eq_mul]
    rw [hbij, hT_sigma, ← hpart, hdiag_sum, hoff_sum]
  have hle_pq : Fintype.card F ≤ p * Fintype.card F := Nat.le_mul_of_pos_left _ hp1
  rw [hS0_split, hyb_card, hy0_card, hrest_card]
  zify [hp1, hp2, hp_le_q, hle_pq]
  ring

end WithFintype

end OddDennistonNormFibers

end Finset
