module

public import PaperLib.Combinatorics.BlockDesign.SteinerTripleExistence

/-!
# Skolem's Construction and Complete Spectrum of Steiner Triple Systems

Explicit algebraic construction due to Skolem establishing the existence of Steiner triple designs
(`IsSteinerTriple`) for all orders `n ≡ 1 [MOD 6]`, combined with Bose's `6k + 3` construction from
`PaperLib.Combinatorics.BlockDesign.SteinerTripleExistence` to yield the complete Kirkman
existence spectrum (`n ≡ 1 [MOD 6]` or `n ≡ 3 [MOD 6]`) under standard Lean axioms:

1. **Skolem–Lindner–Rodger Construction (`n = 6m + 7 = 6(m + 1) + 1`)**: for every `m : ℕ`, the
   ground set `Option (ZMod (2 * m + 2) × Fin 3)` carries the half-sum apex operation
   `SteinerTriple.skolemApex`, vertical blocks on the lower half (`j < m + 1`), infinity triples
   pairing `none` with `(j + m + 1, i)` and `(j, i + 1)`, and slant blocks forming
   `SteinerTriple.skolemBlocks m`.
2. **Complete Existence Spectrum**: transporting along cardinality equivalences (and handling
   degenerate orders `0` and `1` via `∅`) gives complete `iff` characterizations
   `SteinerTriple.exists_isSteinerTriple_iff`, `SteinerTriple.exists_isSteinerTriple_fin_iff`,
   `SteinerTriple.exists_nonempty_isSteinerTriple_iff`, and
   `SteinerTriple.exists_nonempty_isSteinerTriple_fin_iff` under standard Lean axioms.

## Main declarations

- `SteinerTriple.skolemApex`, `SteinerTriple.skolemVerticalBlock`, `SteinerTriple.skolemInfBlock`,
  `SteinerTriple.skolemSlantBlock`, `SteinerTriple.skolemBlocks`,
  `SteinerTriple.instIsSteinerTripleSkolemBlocks`, `SteinerTriple.card_skolemBlocks`,
  `SteinerTriple.exists_isSteinerTriple_of_mod_six_eq_one`,
  `SteinerTriple.exists_isSteinerTriple_fin_of_mod_six_eq_one`: `6m + 7` construction and
  existence theorem for `n ≡ 1 [MOD 6]`.
- `SteinerTriple.exists_isSteinerTriple_of_isAdmissibleOrder`,
  `SteinerTriple.exists_isSteinerTriple_fin_of_isAdmissibleOrder`,
  `SteinerTriple.exists_isSteinerTriple_iff`, `SteinerTriple.exists_isSteinerTriple_fin_iff`,
  `SteinerTriple.exists_nonempty_isSteinerTriple_iff`,
  `SteinerTriple.exists_nonempty_isSteinerTriple_fin_iff`: complete Steiner triple existence
  spectrum under standard Lean axioms.

## References

* R. H. Hammack, P. C. Kainen, *Factorization of Platonic Polytopes into canonical spheres*,
  arXiv:2108.07867 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset

namespace SteinerTriple

section SkolemBlocks

private lemma finThree_ne_add_one (i : Fin 3) : i ≠ i + 1 := by
  fin_cases i <;> decide

private lemma finThree_eq_of_mem_pair_succ {a b : Fin 3}
    (ha : a = b ∨ a = b + 1) (ha1 : a + 1 = b ∨ a + 1 = b + 1) : a = b := by
  revert a b; decide

private lemma finThree_trichotomy (i₁ i₂ : Fin 3) :
    i₁ = i₂ ∨ i₂ = i₁ + 1 ∨ i₁ = i₂ + 1 := by
  revert i₁ i₂; decide

private lemma zmod_val_one (m : ℕ) : (1 : ZMod (2 * m + 2)).val = 1 := by
  change ((1 : ℕ) : ZMod (2 * m + 2)).val = 1
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]

private lemma zmod_two_mul_val {m : ℕ} (z : ZMod (2 * m + 2)) :
    (2 * z).val = 2 * z.val % (2 * m + 2) := by
  change (((2 : ℕ) : ZMod (2 * m + 2)) * z).val = 2 * z.val % (2 * m + 2)
  rw [ZMod.val_mul, ZMod.val_natCast, Nat.mod_mul_mod]

private lemma zmod_two_mul_add_one_val {m : ℕ} (z : ZMod (2 * m + 2)) :
    (2 * z + 1).val = (2 * z.val % (2 * m + 2) + 1) % (2 * m + 2) := by
  rw [ZMod.val_add, zmod_two_mul_val, zmod_val_one]

private lemma zmod_two_mul_half (m : ℕ) :
    2 * ((m + 1 : ℕ) : ZMod (2 * m + 2)) = 0 := by
  calc 2 * ((m + 1 : ℕ) : ZMod (2 * m + 2))
      = ((2 * m + 2 : ℕ) : ZMod (2 * m + 2)) := by push_cast; ring
    _ = 0 := ZMod.natCast_self _

private lemma zmod_two_mul_add_two_val_add_half {m : ℕ} (j : ZMod (2 * m + 2))
    (hj : j.val < m + 1) :
    (j + ((m + 1 : ℕ) : ZMod (2 * m + 2))).val = j.val + (m + 1) := by
  have hlt : j.val + (m + 1) < 2 * m + 2 := by omega
  rw [ZMod.val_add, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : m + 1 < 2 * m + 2),
    Nat.mod_eq_of_lt hlt]

private lemma zmod_two_mul_add_two_two_mul_ne_add_one {m : ℕ} (x z : ZMod (2 * m + 2)) :
    2 * x ≠ 2 * z + 1 := by
  intro h
  have hval := congrArg (fun w : ZMod (2 * m + 2) ↦ w.val % 2) h
  have hdiv : 2 ∣ 2 * m + 2 := ⟨m + 1, by ring⟩
  rw [zmod_two_mul_val, Nat.mod_mod_of_dvd _ hdiv, zmod_two_mul_add_one_val,
    Nat.mod_mod_of_dvd _ hdiv, Nat.add_mod, Nat.mod_mod_of_dvd _ hdiv] at hval
  omega

private lemma zmod_two_mul_add_two_two_mul_eq_iff {m : ℕ} (x z : ZMod (2 * m + 2))
    (hz : z.val < m + 1) :
    2 * x = 2 * z ↔ x = z ∨ x = z + ((m + 1 : ℕ) : ZMod (2 * m + 2)) := by
  constructor
  · intro h
    have hval := congrArg ZMod.val h
    rw [zmod_two_mul_val, zmod_two_mul_val] at hval
    have hxz : x.val = z.val ∨ x.val = z.val + (m + 1) := by
      have hxlt : x.val < 2 * m + 2 := ZMod.val_lt x
      have h2z : 2 * z.val % (2 * m + 2) = 2 * z.val := Nat.mod_eq_of_lt (by omega)
      rw [h2z] at hval
      rcases lt_or_ge (2 * x.val) (2 * m + 2) with hlt | hge
      · rw [Nat.mod_eq_of_lt hlt] at hval
        exact Or.inl (by omega)
      · have hsub : 2 * x.val - (2 * m + 2) < 2 * m + 2 := by omega
        rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hsub] at hval
        exact Or.inr (by omega)
    rcases hxz with h1 | h2
    · exact Or.inl (ZMod.val_injective (2 * m + 2) h1)
    · refine Or.inr (ZMod.val_injective (2 * m + 2) ?_)
      rw [zmod_two_mul_add_two_val_add_half z hz, h2]
  · rintro (rfl | rfl)
    · rfl
    · calc 2 * (z + ((m + 1 : ℕ) : ZMod (2 * m + 2)))
          = 2 * z + 2 * ((m + 1 : ℕ) : ZMod (2 * m + 2)) := by ring
        _ = 2 * z + 0 := by rw [zmod_two_mul_half]
        _ = 2 * z := add_zero _

/-- Half-sum apex operation on `ZMod (2 * m + 2)` used in the `6 * m + 7` Steiner triple
construction: maps `x, y` to `(x + y).val / 2` when `(x + y).val` is even, and to
`m + 1 + (x + y).val / 2` when `(x + y).val` is odd. -/
def skolemApex (m : ℕ) (x y : ZMod (2 * m + 2)) : ZMod (2 * m + 2) :=
  if (x + y).val % 2 = 0 then (((x + y).val / 2 : ℕ) : ZMod (2 * m + 2))
  else (((m + 1 + (x + y).val / 2 : ℕ) : ZMod (2 * m + 2)))

/-- Definitional unfolding of `SteinerTriple.skolemApex`. -/
lemma skolemApex_def (m : ℕ) (x y : ZMod (2 * m + 2)) :
    skolemApex m x y =
      if (x + y).val % 2 = 0 then (((x + y).val / 2 : ℕ) : ZMod (2 * m + 2))
      else (((m + 1 + (x + y).val / 2 : ℕ) : ZMod (2 * m + 2))) := rfl

/-- Commutativity of `SteinerTriple.skolemApex`. -/
lemma skolemApex_comm (m : ℕ) (x y : ZMod (2 * m + 2)) :
    skolemApex m x y = skolemApex m y x := by
  rw [skolemApex_def, skolemApex_def, add_comm x y]

/-- Exact algebraic characterization of `SteinerTriple.skolemApex`:
`skolemApex m x y = z` iff `x + y = 2 * z` (when `z.val < m + 1`) or `x + y = 2 * z + 1` (when
`m + 1 ≤ z.val`). -/
theorem skolemApex_eq_iff (m : ℕ) (x y z : ZMod (2 * m + 2)) :
    skolemApex m x y = z ↔ x + y = if z.val < m + 1 then 2 * z else 2 * z + 1 := by
  set s : ℕ := (x + y).val
  have hs_lt : s < 2 * m + 2 := ZMod.val_lt (x + y)
  have hz_lt : z.val < 2 * m + 2 := ZMod.val_lt z
  constructor
  · intro h
    rw [skolemApex_def] at h
    split_ifs at h with heven
    · have hzv : z.val = s / 2 := by
        have hv := congrArg ZMod.val h
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : s / 2 < 2 * m + 2)] at hv
        exact hv.symm
      split_ifs with hzl
      · apply ZMod.val_injective (2 * m + 2)
        rw [zmod_two_mul_val, hzv, Nat.mod_eq_of_lt (by omega : 2 * (s / 2) < 2 * m + 2)]
        change s = 2 * (s / 2)
        omega
      · exfalso; omega
    · have hhalf_lt : m + 1 + s / 2 < 2 * m + 2 := by omega
      have hzv : z.val = m + 1 + s / 2 := by
        have hv := congrArg ZMod.val h
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt hhalf_lt] at hv
        exact hv.symm
      split_ifs with hzl
      · exfalso; omega
      · apply ZMod.val_injective (2 * m + 2)
        rw [zmod_two_mul_add_one_val, hzv]
        have hmod1 : 2 * (m + 1 + s / 2) % (2 * m + 2) = 2 * (s / 2) := by
          rw [show 2 * (m + 1 + s / 2) = (2 * m + 2) + 2 * (s / 2) by ring,
            Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        rw [hmod1, Nat.mod_eq_of_lt (by omega : 2 * (s / 2) + 1 < 2 * m + 2)]
        change s = 2 * (s / 2) + 1
        omega
  · intro h
    split_ifs at h with hzl
    · have hval : s = 2 * z.val := by
        have hv := congrArg ZMod.val h
        rwa [zmod_two_mul_val, Nat.mod_eq_of_lt (by omega : 2 * z.val < 2 * m + 2)] at hv
      rw [skolemApex_def]
      split_ifs with heven
      · apply ZMod.val_injective (2 * m + 2)
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : s / 2 < 2 * m + 2)]
        omega
      · exfalso; omega
    · have hval : s = 2 * (z.val - (m + 1)) + 1 := by
        have hv := congrArg ZMod.val h
        rw [zmod_two_mul_add_one_val] at hv
        have hmod1 : 2 * z.val % (2 * m + 2) = 2 * (z.val - (m + 1)) := by
          rw [show 2 * z.val = (2 * m + 2) + 2 * (z.val - (m + 1)) by omega,
            Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        rw [hmod1, Nat.mod_eq_of_lt (by omega : 2 * (z.val - (m + 1)) + 1 < 2 * m + 2)] at hv
        exact hv
      rw [skolemApex_def]
      split_ifs with heven
      · exfalso; omega
      · apply ZMod.val_injective (2 * m + 2)
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : m + 1 + s / 2 < 2 * m + 2)]
        omega

/-- Vertical block `{some (j, 0), some (j, 1), some (j, 2)}` in `Option (ZMod (2 * m + 2) × Fin 3)`
for `j : Fin (m + 1)`. -/
def skolemVerticalBlock (m : ℕ) (j : Fin (m + 1)) :
    Finset (Option (ZMod (2 * m + 2) × Fin 3)) :=
  {some (((j : ℕ) : ZMod (2 * m + 2)), 0),
    some (((j : ℕ) : ZMod (2 * m + 2)), 1),
    some (((j : ℕ) : ZMod (2 * m + 2)), 2)}

/-- Definitional unfolding of `SteinerTriple.skolemVerticalBlock`. -/
lemma skolemVerticalBlock_def (m : ℕ) (j : Fin (m + 1)) :
    skolemVerticalBlock m j =
      {some (((j : ℕ) : ZMod (2 * m + 2)), 0),
        some (((j : ℕ) : ZMod (2 * m + 2)), 1),
        some (((j : ℕ) : ZMod (2 * m + 2)), 2)} := rfl

/-- Membership characterization for `SteinerTriple.skolemVerticalBlock`. -/
@[simp, grind =] lemma mem_skolemVerticalBlock_iff {m : ℕ} {j : Fin (m + 1)}
    {p : Option (ZMod (2 * m + 2) × Fin 3)} :
    p ∈ skolemVerticalBlock m j ↔
      ∃ i : Fin 3, p = some (((j : ℕ) : ZMod (2 * m + 2)), i) := by
  rcases p with _ | ⟨x, i⟩
  · simp [skolemVerticalBlock_def]
  · simp only [skolemVerticalBlock_def, mem_insert, mem_singleton, Option.some.injEq,
      Prod.mk.injEq]
    constructor
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨0, rfl, rfl⟩
      · exact ⟨1, rfl, rfl⟩
      · exact ⟨2, rfl, rfl⟩
    · rintro ⟨i', h1, h2⟩
      rw [h1, h2]
      fin_cases i'
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      · exact Or.inr (Or.inr ⟨rfl, rfl⟩)

/-- Every vertical block `SteinerTriple.skolemVerticalBlock m j` has cardinality `3`. -/
@[simp, grind =] lemma card_skolemVerticalBlock (m : ℕ) (j : Fin (m + 1)) :
    #(skolemVerticalBlock m j) = 3 := by
  rw [skolemVerticalBlock_def, card_insert_of_notMem, card_insert_of_notMem, card_singleton] <;>
    simp

/-- Infinity block `{none, some (j + m + 1, i), some (j, i + 1)}` in
`Option (ZMod (2 * m + 2) × Fin 3)` for `j : Fin (m + 1)` and `i : Fin 3`. -/
def skolemInfBlock (m : ℕ) (j : Fin (m + 1)) (i : Fin 3) :
    Finset (Option (ZMod (2 * m + 2) × Fin 3)) :=
  {none,
    some ((((j : ℕ) + (m + 1) : ℕ) : ZMod (2 * m + 2)), i),
    some (((j : ℕ) : ZMod (2 * m + 2)), i + 1)}

/-- Definitional unfolding of `SteinerTriple.skolemInfBlock`. -/
lemma skolemInfBlock_def (m : ℕ) (j : Fin (m + 1)) (i : Fin 3) :
    skolemInfBlock m j i =
      {none,
        some ((((j : ℕ) + (m + 1) : ℕ) : ZMod (2 * m + 2)), i),
        some (((j : ℕ) : ZMod (2 * m + 2)), i + 1)} := rfl

/-- Membership characterization for `SteinerTriple.skolemInfBlock`. -/
@[simp, grind =] lemma mem_skolemInfBlock_iff {m : ℕ} {j : Fin (m + 1)} {i : Fin 3}
    {p : Option (ZMod (2 * m + 2) × Fin 3)} :
    p ∈ skolemInfBlock m j i ↔
      p = none ∨
        p = some ((((j : ℕ) + (m + 1) : ℕ) : ZMod (2 * m + 2)), i) ∨
        p = some (((j : ℕ) : ZMod (2 * m + 2)), i + 1) := by
  simp [skolemInfBlock_def]

/-- Every infinity block `SteinerTriple.skolemInfBlock m j i` has cardinality `3`. -/
@[simp, grind =] lemma card_skolemInfBlock (m : ℕ) (j : Fin (m + 1)) (i : Fin 3) :
    #(skolemInfBlock m j i) = 3 := by
  have hi : i ≠ i + 1 := finThree_ne_add_one i
  rw [skolemInfBlock_def, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
  · simp [hi]
  · simp

/-- Slant block `{some (x, i), some (y, i), some (skolemApex m x y, i + 1)}` in
`Option (ZMod (2 * m + 2) × Fin 3)`. -/
def skolemSlantBlock (m : ℕ) (x y : ZMod (2 * m + 2)) (i : Fin 3) :
    Finset (Option (ZMod (2 * m + 2) × Fin 3)) :=
  {some (x, i), some (y, i), some (skolemApex m x y, i + 1)}

/-- Definitional unfolding of `SteinerTriple.skolemSlantBlock`. -/
lemma skolemSlantBlock_def (m : ℕ) (x y : ZMod (2 * m + 2)) (i : Fin 3) :
    skolemSlantBlock m x y i =
      {some (x, i), some (y, i), some (skolemApex m x y, i + 1)} := rfl

/-- Membership characterization for `SteinerTriple.skolemSlantBlock`. -/
@[simp, grind =] lemma mem_skolemSlantBlock_iff {m : ℕ} {x y : ZMod (2 * m + 2)} {i : Fin 3}
    {p : Option (ZMod (2 * m + 2) × Fin 3)} :
    p ∈ skolemSlantBlock m x y i ↔
      p = some (x, i) ∨ p = some (y, i) ∨ p = some (skolemApex m x y, i + 1) := by
  simp [skolemSlantBlock_def]

/-- Symmetry of `SteinerTriple.skolemSlantBlock` in `x` and `y`. -/
lemma skolemSlantBlock_comm (m : ℕ) (x y : ZMod (2 * m + 2)) (i : Fin 3) :
    skolemSlantBlock m x y i = skolemSlantBlock m y x i := by
  ext p
  simp only [mem_skolemSlantBlock_iff, skolemApex_comm]
  tauto

/-- Every slant block `SteinerTriple.skolemSlantBlock m x y i` with `x ≠ y` has cardinality `3`. -/
lemma card_skolemSlantBlock_of_ne {m : ℕ} {x y : ZMod (2 * m + 2)} (hxy : x ≠ y) (i : Fin 3) :
    #(skolemSlantBlock m x y i) = 3 := by
  have hi : i ≠ i + 1 := finThree_ne_add_one i
  rw [skolemSlantBlock_def, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
  · simp [hi]
  · simp [hxy, hi]

/-- The `6 * m + 7` Steiner triple block family on `Option (ZMod (2 * m + 2) × Fin 3)`. -/
def skolemBlocks (m : ℕ) : Finset (Finset (Option (ZMod (2 * m + 2) × Fin 3))) :=
  Finset.univ.image (skolemVerticalBlock m) ∪
    ((Finset.univ : Finset (Fin (m + 1))) ×ˢ (Finset.univ : Finset (Fin 3))).image
      (fun ji ↦ skolemInfBlock m ji.1 ji.2) ∪
    (((Finset.univ : Finset (ZMod (2 * m + 2))).offDiag ×ˢ
      (Finset.univ : Finset (Fin 3))).image
      fun xyi ↦ skolemSlantBlock m xyi.1.1 xyi.1.2 xyi.2)

/-- Definitional unfolding of `SteinerTriple.skolemBlocks`. -/
lemma skolemBlocks_def (m : ℕ) :
    skolemBlocks m =
      Finset.univ.image (skolemVerticalBlock m) ∪
        ((Finset.univ : Finset (Fin (m + 1))) ×ˢ (Finset.univ : Finset (Fin 3))).image
          (fun ji ↦ skolemInfBlock m ji.1 ji.2) ∪
        (((Finset.univ : Finset (ZMod (2 * m + 2))).offDiag ×ˢ
          (Finset.univ : Finset (Fin 3))).image
          fun xyi ↦ skolemSlantBlock m xyi.1.1 xyi.1.2 xyi.2) := rfl

/-- Membership characterization for `SteinerTriple.skolemBlocks`. -/
@[simp, grind =] lemma mem_skolemBlocks_iff {m : ℕ}
    {B : Finset (Option (ZMod (2 * m + 2) × Fin 3))} :
    B ∈ skolemBlocks m ↔
      (∃ j : Fin (m + 1), B = skolemVerticalBlock m j) ∨
        (∃ (j : Fin (m + 1)) (i : Fin 3), B = skolemInfBlock m j i) ∨
        (∃ (x y : ZMod (2 * m + 2)) (i : Fin 3), x ≠ y ∧ B = skolemSlantBlock m x y i) := by
  simp only [skolemBlocks_def, mem_union, mem_image, mem_univ, true_and, mem_product, mem_offDiag,
    and_true, Prod.exists]
  constructor
  · rintro ((⟨j, rfl⟩ | ⟨j, i, rfl⟩) | ⟨x, y, i, hxy, rfl⟩)
    · exact Or.inl ⟨j, rfl⟩
    · exact Or.inr (Or.inl ⟨j, i, rfl⟩)
    · exact Or.inr (Or.inr ⟨x, y, i, hxy, rfl⟩)
  · rintro (⟨j, rfl⟩ | ⟨j, i, rfl⟩ | ⟨x, y, i, hxy, rfl⟩)
    · exact Or.inl (Or.inl ⟨j, rfl⟩)
    · exact Or.inl (Or.inr ⟨j, i, rfl⟩)
    · exact Or.inr ⟨x, y, i, hxy, rfl⟩

private lemma finThree_add_two_eq_of_eq_add_one {i k : Fin 3} (h : i = k + 1) :
    k = i + 2 := by
  subst h; revert k; decide

private lemma finThree_ne_of_eq_add_one_add_one {i k : Fin 3} (h1 : i = k + 1) (h2 : i + 1 = k) :
    False := by
  subst h2; revert i; decide

private lemma existsUnique_skolemBlocks_none_step {m : ℕ} (x : ZMod (2 * m + 2)) (i : Fin 3) :
    ∃! B, B ∈ skolemBlocks m ∧ none ∈ B ∧ some (x, i) ∈ B := by
  rcases lt_or_ge x.val (m + 1) with hx_lt | hx_ge
  · let j : Fin (m + 1) := ⟨x.val, hx_lt⟩
    have hjx : ((j : ℕ) : ZMod (2 * m + 2)) = x := ZMod.natCast_zmod_val x
    refine ⟨skolemInfBlock m j (i + 2), ⟨?_, ?_, ?_⟩, ?_⟩
    · rw [mem_skolemBlocks_iff]
      exact Or.inr (Or.inl ⟨j, i + 2, rfl⟩)
    · simp
    · have hi3 : i + 2 + 1 = i := by revert i; decide
      simp [hjx, hi3]
    · rintro B ⟨hB, hnone, hxi⟩
      rw [mem_skolemBlocks_iff] at hB
      rcases hB with ⟨j', rfl⟩ | ⟨j', k, rfl⟩ | ⟨u, v, k, _, rfl⟩
      · simp at hnone
      · simp only [mem_skolemInfBlock_iff, reduceCtorEq, Option.some.injEq, Prod.mk.injEq,
          false_or] at hxi
        rcases hxi with ⟨hx1, _⟩ | ⟨hx1, hik⟩
        · have hv := congrArg ZMod.val hx1
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : (j' : ℕ) + (m + 1) < 2 * m + 2)] at hv
          omega
        · have hv := congrArg ZMod.val hx1
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : (j' : ℕ) < 2 * m + 2)] at hv
          have hj_eq : j' = j := Fin.ext hv.symm
          have hk_eq : k = i + 2 := finThree_add_two_eq_of_eq_add_one hik
          rw [hj_eq, hk_eq]
      · simp at hnone
  · let j : Fin (m + 1) := ⟨x.val - (m + 1), by have := ZMod.val_lt x; omega⟩
    have hjx : (((j : ℕ) + (m + 1) : ℕ) : ZMod (2 * m + 2)) = x := by
      apply ZMod.val_injective (2 * m + 2)
      have hjd : (j : ℕ) = x.val - (m + 1) := rfl
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
      omega
    refine ⟨skolemInfBlock m j i, ⟨?_, ?_, ?_⟩, ?_⟩
    · rw [mem_skolemBlocks_iff]
      exact Or.inr (Or.inl ⟨j, i, rfl⟩)
    · simp
    · simp [hjx]
    · rintro B ⟨hB, hnone, hxi⟩
      rw [mem_skolemBlocks_iff] at hB
      rcases hB with ⟨j', rfl⟩ | ⟨j', k, rfl⟩ | ⟨u, v, k, _, rfl⟩
      · simp at hnone
      · simp only [mem_skolemInfBlock_iff, reduceCtorEq, Option.some.injEq, Prod.mk.injEq,
          false_or] at hxi
        rcases hxi with ⟨hx1, rfl⟩ | ⟨hx1, _⟩
        · have hv := congrArg ZMod.val hx1
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : (j' : ℕ) + (m + 1) < 2 * m + 2)] at hv
          have hj_eq : j' = j := Fin.ext (by change (j' : ℕ) = x.val - (m + 1); omega)
          rw [hj_eq]
        · have hv := congrArg ZMod.val hx1
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : (j' : ℕ) < 2 * m + 2)] at hv
          omega
      · simp at hnone

private lemma existsUnique_skolemBlocks_same_fst {m : ℕ} (x : ZMod (2 * m + 2)) {i₁ i₂ : Fin 3}
    (hi : i₁ ≠ i₂) :
    ∃! B, B ∈ skolemBlocks m ∧ some (x, i₁) ∈ B ∧ some (x, i₂) ∈ B := by
  rcases lt_or_ge x.val (m + 1) with hx_lt | hx_ge
  · let j : Fin (m + 1) := ⟨x.val, hx_lt⟩
    have hjx : ((j : ℕ) : ZMod (2 * m + 2)) = x := ZMod.natCast_zmod_val x
    refine ⟨skolemVerticalBlock m j, ⟨?_, ?_, ?_⟩, ?_⟩
    · rw [mem_skolemBlocks_iff]; exact Or.inl ⟨j, rfl⟩
    · exact mem_skolemVerticalBlock_iff.mpr ⟨i₁, by rw [hjx]⟩
    · exact mem_skolemVerticalBlock_iff.mpr ⟨i₂, by rw [hjx]⟩
    · rintro B ⟨hB, h₁, h₂⟩
      rw [mem_skolemBlocks_iff] at hB
      rcases hB with ⟨j', rfl⟩ | ⟨j', k, rfl⟩ | ⟨u, v, k, huv, rfl⟩
      · obtain ⟨_, h1'⟩ := mem_skolemVerticalBlock_iff.mp h₁
        have hx1 := (Prod.mk.inj (Option.some.inj h1')).1
        have hv := congrArg ZMod.val hx1
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : (j' : ℕ) < 2 * m + 2)] at hv
        have hj_eq : j' = j := Fin.ext hv.symm
        rw [hj_eq]
      · exfalso
        simp only [mem_skolemInfBlock_iff, Option.some.injEq, Prod.mk.injEq, reduceCtorEq,
          false_or] at h₁ h₂
        rcases h₁ with ⟨h1x, h1i⟩ | ⟨h1x, h1i⟩ <;> rcases h₂ with ⟨h2x, h2i⟩ | ⟨h2x, h2i⟩
        · exact hi (h1i.trans h2i.symm)
        · have hv1 := congrArg ZMod.val h1x
          have hv2 := congrArg ZMod.val h2x
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : (j' : ℕ) + (m + 1) < 2 * m + 2)]
            at hv1
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : (j' : ℕ) < 2 * m + 2)] at hv2
          omega
        · have hv1 := congrArg ZMod.val h1x
          have hv2 := congrArg ZMod.val h2x
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : (j' : ℕ) < 2 * m + 2)] at hv1
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : (j' : ℕ) + (m + 1) < 2 * m + 2)]
            at hv2
          omega
        · exact hi (h1i.trans h2i.symm)
      · exfalso
        simp only [mem_skolemSlantBlock_iff, Option.some.injEq, Prod.mk.injEq] at h₁ h₂
        have hapex : skolemApex m u v = x := by
          rcases h₁ with ⟨hx, hi1⟩ | ⟨hx, hi1⟩ | ⟨hx, _⟩ <;>
            rcases h₂ with ⟨_, hi2⟩ | ⟨_, hi2⟩ | ⟨hx', _⟩
          · exact False.elim (hi (hi1.trans hi2.symm))
          · exact False.elim (hi (hi1.trans hi2.symm))
          · exact hx'.symm
          · exact False.elim (hi (hi1.trans hi2.symm))
          · exact False.elim (hi (hi1.trans hi2.symm))
          · exact hx'.symm
          · exact hx.symm
          · exact hx.symm
          · exact hx.symm
        have hxuv : x = u ∨ x = v := by
          rcases h₁ with ⟨hx, hi1⟩ | ⟨hx, hi1⟩ | ⟨_, hi1⟩ <;>
            rcases h₂ with ⟨hx', hi2⟩ | ⟨hx', hi2⟩ | ⟨_, hi2⟩
          · exact False.elim (hi (hi1.trans hi2.symm))
          · exact False.elim (hi (hi1.trans hi2.symm))
          · exact Or.inl hx
          · exact False.elim (hi (hi1.trans hi2.symm))
          · exact False.elim (hi (hi1.trans hi2.symm))
          · exact Or.inr hx
          · exact Or.inl hx'
          · exact Or.inr hx'
          · exact False.elim (hi (hi1.trans hi2.symm))
        have hsum := (skolemApex_eq_iff m u v x).mp hapex
        split_ifs at hsum with hlt
        · rcases hxuv with rfl | rfl
          · exact huv (by calc x = 2 * x - x := by ring
              _ = (x + v) - x := by rw [← hsum]
              _ = v := by ring)
          · exact huv (by calc u = (u + x) - x := by ring
              _ = 2 * x - x := by rw [hsum]
              _ = x := by ring)
        · omega
  · have hsucc_pair : ∀ k0 : Fin 3,
        ∃! B, B ∈ skolemBlocks m ∧ some (x, k0) ∈ B ∧ some (x, k0 + 1) ∈ B := by
      intro k0
      refine ⟨skolemSlantBlock m x (x + 1) k0, ⟨?_, ?_, ?_⟩, ?_⟩
      · rw [mem_skolemBlocks_iff]
        refine Or.inr (Or.inr ⟨x, x + 1, k0, ?_, rfl⟩)
        intro h
        have h1 : (0 : ZMod (2 * m + 2)) = 1 := by
          calc (0 : ZMod (2 * m + 2)) = x - x := (sub_self x).symm
            _ = (x + 1) - x := by rw [← h]
            _ = 1 := by ring
        have hv := congrArg ZMod.val h1
        rw [ZMod.val_zero, zmod_val_one] at hv
        omega
      · simp
      · have hapex : skolemApex m x (x + 1) = x := by
          rw [skolemApex_eq_iff]
          split_ifs with hlt
          · omega
          · ring
        simp [hapex]
      · rintro B ⟨hB, h1, h2⟩
        rw [mem_skolemBlocks_iff] at hB
        rcases hB with ⟨j', rfl⟩ | ⟨j', k', rfl⟩ | ⟨u, v, k', huv, rfl⟩
        · obtain ⟨_, h1'⟩ := mem_skolemVerticalBlock_iff.mp h1
          have hx1 := (Prod.mk.inj (Option.some.inj h1')).1
          have hv := congrArg ZMod.val hx1
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : (j' : ℕ) < 2 * m + 2)] at hv
          omega
        · simp only [mem_skolemInfBlock_iff, reduceCtorEq, Option.some.injEq, Prod.mk.injEq,
            false_or] at h1 h2
          rcases h1 with ⟨h1x, h1i⟩ | ⟨h1x, h1i⟩ <;> rcases h2 with ⟨h2x, h2i⟩ | ⟨h2x, h2i⟩
          · exact False.elim (finThree_ne_add_one k0 (h1i.trans h2i.symm))
          · have hv1 := congrArg ZMod.val h1x
            have hv2 := congrArg ZMod.val h2x
            rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : (j' : ℕ) + (m + 1) < 2 * m + 2)]
              at hv1
            rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : (j' : ℕ) < 2 * m + 2)] at hv2
            omega
          · have hv1 := congrArg ZMod.val h1x
            have hv2 := congrArg ZMod.val h2x
            rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : (j' : ℕ) < 2 * m + 2)] at hv1
            rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : (j' : ℕ) + (m + 1) < 2 * m + 2)]
              at hv2
            omega
          · exact False.elim (finThree_ne_add_one k0 (h1i.trans h2i.symm))
        · simp only [mem_skolemSlantBlock_iff, Option.some.injEq, Prod.mk.injEq] at h1 h2
          have hk' : k0 = k' := by
            have ha : k0 = k' ∨ k0 = k' + 1 := by tauto
            have ha1 : k0 + 1 = k' ∨ k0 + 1 = k' + 1 := by tauto
            exact finThree_eq_of_mem_pair_succ ha ha1
          subst hk'
          have hapex : skolemApex m u v = x := by
            rcases h2 with ⟨_, h0⟩ | ⟨_, h0⟩ | ⟨hx', _⟩
            · exact False.elim (finThree_ne_add_one k0 h0.symm)
            · exact False.elim (finThree_ne_add_one k0 h0.symm)
            · exact hx'.symm
          have hsum := (skolemApex_eq_iff m u v x).mp hapex
          split_ifs at hsum with hlt
          · omega
          · rcases h1 with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨_, h0⟩
            · have hv : v = x + 1 := by
                calc v = (x + v) - x := by ring
                  _ = (2 * x + 1) - x := by rw [hsum]
                  _ = x + 1 := by ring
              rw [hv]
            · have hu : u = x + 1 := by
                calc u = (u + x) - x := by ring
                  _ = (2 * x + 1) - x := by rw [hsum]
                  _ = x + 1 := by ring
              rw [hu, skolemSlantBlock_comm]
            · exact False.elim (finThree_ne_add_one k0 h0)
    rcases finThree_trichotomy i₁ i₂ with rfl | rfl | rfl
    · exact False.elim (hi rfl)
    · exact hsucc_pair i₁
    · obtain ⟨B, hB, huniq⟩ := hsucc_pair i₂
      exact ⟨B, ⟨hB.1, hB.2.2, hB.2.1⟩, fun B' hB' ↦ huniq B' ⟨hB'.1, hB'.2.2, hB'.2.1⟩⟩

private lemma existsUnique_skolemBlocks_same_snd {m : ℕ} {x₁ x₂ : ZMod (2 * m + 2)}
    (hx : x₁ ≠ x₂) (i : Fin 3) :
    ∃! B, B ∈ skolemBlocks m ∧ some (x₁, i) ∈ B ∧ some (x₂, i) ∈ B := by
  refine ⟨skolemSlantBlock m x₁ x₂ i, ⟨?_, ?_, ?_⟩, ?_⟩
  · rw [mem_skolemBlocks_iff]
    exact Or.inr (Or.inr ⟨x₁, x₂, i, hx, rfl⟩)
  · simp
  · simp
  · rintro B ⟨hB, h₁, h₂⟩
    rw [mem_skolemBlocks_iff] at hB
    rcases hB with ⟨j', rfl⟩ | ⟨j', k', rfl⟩ | ⟨u, v, k', huv, rfl⟩
    · obtain ⟨_, h1'⟩ := mem_skolemVerticalBlock_iff.mp h₁
      obtain ⟨_, h2'⟩ := mem_skolemVerticalBlock_iff.mp h₂
      have hx1 := (Prod.mk.inj (Option.some.inj h1')).1
      have hx2 := (Prod.mk.inj (Option.some.inj h2')).1
      exact False.elim (hx (hx1.trans hx2.symm))
    · simp only [mem_skolemInfBlock_iff, reduceCtorEq, Option.some.injEq, Prod.mk.injEq,
        false_or] at h₁ h₂
      rcases h₁ with ⟨h1x, h1i⟩ | ⟨h1x, h1i⟩ <;> rcases h₂ with ⟨h2x, h2i⟩ | ⟨h2x, h2i⟩
      · exact False.elim (hx (h1x.trans h2x.symm))
      · exact False.elim (finThree_ne_add_one k' (h1i.symm.trans h2i))
      · exact False.elim (finThree_ne_add_one k' (h2i.symm.trans h1i))
      · exact False.elim (hx (h1x.trans h2x.symm))
    · simp only [mem_skolemSlantBlock_iff, Option.some.injEq, Prod.mk.injEq] at h₁ h₂
      rcases h₁ with ⟨hux, hk⟩ | ⟨hvx, hk⟩ | ⟨hux, hk⟩
      · rcases h₂ with ⟨huy, _⟩ | ⟨hvy, _⟩ | ⟨_, hk'⟩
        · exact False.elim (hx (hux.trans huy.symm))
        · rw [hux, hvy, hk]
        · exact False.elim (finThree_ne_add_one k' (hk.symm.trans hk'))
      · rcases h₂ with ⟨huy, _⟩ | ⟨hvy, _⟩ | ⟨_, hk'⟩
        · rw [hvx, huy, hk, skolemSlantBlock_comm]
        · exact False.elim (hx (hvx.trans hvy.symm))
        · exact False.elim (finThree_ne_add_one k' (hk.symm.trans hk'))
      · rcases h₂ with ⟨_, hk'⟩ | ⟨_, hk'⟩ | ⟨hx2, _⟩
        · exact False.elim (finThree_ne_add_one k' (hk'.symm.trans hk))
        · exact False.elim (finThree_ne_add_one k' (hk'.symm.trans hk))
        · exact False.elim (hx (hux.trans hx2.symm))

private lemma existsUnique_skolemBlocks_step {m : ℕ} {x₁ x₂ : ZMod (2 * m + 2)}
    (hx : x₁ ≠ x₂) (i : Fin 3) :
    ∃! B, B ∈ skolemBlocks m ∧ some (x₁, i) ∈ B ∧ some (x₂, i + 1) ∈ B := by
  rcases lt_or_ge x₂.val (m + 1) with hx2_lt | hx2_ge
  · by_cases hhalf : x₁ = x₂ + ((m + 1 : ℕ) : ZMod (2 * m + 2))
    · let j : Fin (m + 1) := ⟨x₂.val, hx2_lt⟩
      have hj2 : ((j : ℕ) : ZMod (2 * m + 2)) = x₂ := ZMod.natCast_zmod_val x₂
      have hj1 : (((j : ℕ) + (m + 1) : ℕ) : ZMod (2 * m + 2)) = x₁ := by
        rw [hhalf, ← hj2]; push_cast; rfl
      refine ⟨skolemInfBlock m j i, ⟨?_, ?_, ?_⟩, ?_⟩
      · rw [mem_skolemBlocks_iff]; exact Or.inr (Or.inl ⟨j, i, rfl⟩)
      · simp [hj1]
      · simp [hj2]
      · rintro B ⟨hB, h1, h2⟩
        rw [mem_skolemBlocks_iff] at hB
        rcases hB with ⟨j', rfl⟩ | ⟨j', k', rfl⟩ | ⟨u, v, k', huv, rfl⟩
        · obtain ⟨_, h1'⟩ := mem_skolemVerticalBlock_iff.mp h1
          obtain ⟨_, h2'⟩ := mem_skolemVerticalBlock_iff.mp h2
          have hx1 := (Prod.mk.inj (Option.some.inj h1')).1
          have hx2 := (Prod.mk.inj (Option.some.inj h2')).1
          exact False.elim (hx (hx1.trans hx2.symm))
        · simp only [mem_skolemInfBlock_iff, reduceCtorEq, Option.some.injEq, Prod.mk.injEq,
            false_or] at h1 h2
          rcases h2 with ⟨h2x, h2i⟩ | ⟨h2x, h2i⟩
          · have hv2 := congrArg ZMod.val h2x
            rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : (j' : ℕ) + (m + 1) < 2 * m + 2)]
              at hv2
            omega
          · have hv2 := congrArg ZMod.val h2x
            rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : (j' : ℕ) < 2 * m + 2)] at hv2
            have hj_eq : j' = j := Fin.ext hv2.symm
            have hk_eq : k' = i := by
              rcases h1 with ⟨_, h1i⟩ | ⟨h1x, _⟩
              · exact h1i.symm
              · exfalso
                have hv1 := congrArg ZMod.val h1x
                rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : (j' : ℕ) < 2 * m + 2)] at hv1
                exact hx (ZMod.val_injective (2 * m + 2) (hv1.trans hv2.symm))
            rw [hj_eq, hk_eq]
        · simp only [mem_skolemSlantBlock_iff, Option.some.injEq, Prod.mk.injEq] at h1 h2
          exfalso
          have hk' : i = k' := by
            have ha : i = k' ∨ i = k' + 1 := by tauto
            have ha1 : i + 1 = k' ∨ i + 1 = k' + 1 := by tauto
            exact finThree_eq_of_mem_pair_succ ha ha1
          subst hk'
          have hapex : skolemApex m u v = x₂ := by
            rcases h2 with ⟨_, h0⟩ | ⟨_, h0⟩ | ⟨hx', _⟩
            · exact False.elim (finThree_ne_add_one i h0.symm)
            · exact False.elim (finThree_ne_add_one i h0.symm)
            · exact hx'.symm
          have hsum := (skolemApex_eq_iff m u v x₂).mp hapex
          split_ifs at hsum with hlt
          · have h2sub : 2 * x₂ - (x₂ + ((m + 1 : ℕ) : ZMod (2 * m + 2))) =
                x₂ + ((m + 1 : ℕ) : ZMod (2 * m + 2)) := by
              calc 2 * x₂ - (x₂ + ((m + 1 : ℕ) : ZMod (2 * m + 2)))
                  = x₂ + ((m + 1 : ℕ) : ZMod (2 * m + 2)) -
                      2 * ((m + 1 : ℕ) : ZMod (2 * m + 2)) := by ring
                _ = x₂ + ((m + 1 : ℕ) : ZMod (2 * m + 2)) := by rw [zmod_two_mul_half, sub_zero]
            rcases h1 with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨_, h0⟩
            · have hv : v = x₁ := by
                calc v = (x₁ + v) - x₁ := by ring
                  _ = 2 * x₂ - x₁ := by rw [hsum]
                  _ = x₁ := by rw [hhalf, h2sub]
              exact huv hv.symm
            · have hu : u = x₁ := by
                calc u = (u + x₁) - x₁ := by ring
                  _ = 2 * x₂ - x₁ := by rw [hsum]
                  _ = x₁ := by rw [hhalf, h2sub]
              exact huv hu
            · exact False.elim (finThree_ne_add_one i h0)
          · omega
    · set y : ZMod (2 * m + 2) := 2 * x₂ - x₁
      have hxy : x₁ ≠ y := by
        intro h
        have h2 : 2 * x₁ = 2 * x₂ := by
          calc 2 * x₁ = x₁ + x₁ := by ring
            _ = x₁ + y := by rw [← h]
            _ = 2 * x₂ := by dsimp [y]; ring
        rcases (zmod_two_mul_add_two_two_mul_eq_iff x₁ x₂ hx2_lt).mp h2 with rfl | heq
        · exact hx rfl
        · exact hhalf heq
      have hapex : skolemApex m x₁ y = x₂ := by
        rw [skolemApex_eq_iff]
        split_ifs with hlt
        · dsimp [y]; ring
        · omega
      refine ⟨skolemSlantBlock m x₁ y i, ⟨?_, ?_, ?_⟩, ?_⟩
      · rw [mem_skolemBlocks_iff]; exact Or.inr (Or.inr ⟨x₁, y, i, hxy, rfl⟩)
      · simp
      · simp [hapex]
      · rintro B ⟨hB, h1, h2⟩
        rw [mem_skolemBlocks_iff] at hB
        rcases hB with ⟨j', rfl⟩ | ⟨j', k', rfl⟩ | ⟨u, v, k', _, rfl⟩
        · obtain ⟨_, h1'⟩ := mem_skolemVerticalBlock_iff.mp h1
          obtain ⟨_, h2'⟩ := mem_skolemVerticalBlock_iff.mp h2
          have hx1 := (Prod.mk.inj (Option.some.inj h1')).1
          have hx2 := (Prod.mk.inj (Option.some.inj h2')).1
          exact False.elim (hx (hx1.trans hx2.symm))
        · simp only [mem_skolemInfBlock_iff, reduceCtorEq, Option.some.injEq, Prod.mk.injEq,
            false_or] at h1 h2
          rcases h2 with ⟨h2x, h2i⟩ | ⟨h2x, h2i⟩
          · have hv2 := congrArg ZMod.val h2x
            rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : (j' : ℕ) + (m + 1) < 2 * m + 2)]
              at hv2
            omega
          · have hv2 := congrArg ZMod.val h2x
            rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : (j' : ℕ) < 2 * m + 2)] at hv2
            rcases h1 with ⟨h1x, _⟩ | ⟨h1x, _⟩
            · exfalso
              apply hhalf
              apply ZMod.val_injective (2 * m + 2)
              have hv1 := congrArg ZMod.val h1x
              rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : (j' : ℕ) + (m + 1) < 2 * m + 2)]
                at hv1
              rw [zmod_two_mul_add_two_val_add_half x₂ hx2_lt]
              omega
            · exfalso
              have hv1 := congrArg ZMod.val h1x
              rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : (j' : ℕ) < 2 * m + 2)] at hv1
              exact hx (ZMod.val_injective (2 * m + 2) (hv1.trans hv2.symm))
        · simp only [mem_skolemSlantBlock_iff, Option.some.injEq, Prod.mk.injEq] at h1 h2
          have hk' : i = k' := by
            have ha : i = k' ∨ i = k' + 1 := by tauto
            have ha1 : i + 1 = k' ∨ i + 1 = k' + 1 := by tauto
            exact finThree_eq_of_mem_pair_succ ha ha1
          subst hk'
          have hapex_uv : skolemApex m u v = x₂ := by
            rcases h2 with ⟨_, h0⟩ | ⟨_, h0⟩ | ⟨hx', _⟩
            · exact False.elim (finThree_ne_add_one i h0.symm)
            · exact False.elim (finThree_ne_add_one i h0.symm)
            · exact hx'.symm
          have hsum := (skolemApex_eq_iff m u v x₂).mp hapex_uv
          split_ifs at hsum with hlt
          · rcases h1 with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨_, h0⟩
            · have hv : v = y := by
                dsimp [y]; calc v = (x₁ + v) - x₁ := by ring
                  _ = 2 * x₂ - x₁ := by rw [hsum]
              rw [hv]
            · have hu : u = y := by
                dsimp [y]; calc u = (u + x₁) - x₁ := by ring
                  _ = 2 * x₂ - x₁ := by rw [hsum]
              rw [hu, skolemSlantBlock_comm]
            · exact False.elim (finThree_ne_add_one i h0)
          · omega
  · set y : ZMod (2 * m + 2) := 2 * x₂ + 1 - x₁
    have hxy : x₁ ≠ y := by
      intro h
      have h2 : 2 * x₁ = 2 * x₂ + 1 := by
        calc 2 * x₁ = x₁ + x₁ := by ring
          _ = x₁ + y := by rw [← h]
          _ = 2 * x₂ + 1 := by dsimp [y]; ring
      exact zmod_two_mul_add_two_two_mul_ne_add_one x₁ x₂ h2
    have hapex : skolemApex m x₁ y = x₂ := by
      rw [skolemApex_eq_iff]
      split_ifs with hlt
      · omega
      · dsimp [y]; ring
    refine ⟨skolemSlantBlock m x₁ y i, ⟨?_, ?_, ?_⟩, ?_⟩
    · rw [mem_skolemBlocks_iff]; exact Or.inr (Or.inr ⟨x₁, y, i, hxy, rfl⟩)
    · simp
    · simp [hapex]
    · rintro B ⟨hB, h1, h2⟩
      rw [mem_skolemBlocks_iff] at hB
      rcases hB with ⟨j', rfl⟩ | ⟨j', k', rfl⟩ | ⟨u, v, k', _, rfl⟩
      · obtain ⟨_, h1'⟩ := mem_skolemVerticalBlock_iff.mp h1
        obtain ⟨_, h2'⟩ := mem_skolemVerticalBlock_iff.mp h2
        have hx1 := (Prod.mk.inj (Option.some.inj h1')).1
        have hx2 := (Prod.mk.inj (Option.some.inj h2')).1
        exact False.elim (hx (hx1.trans hx2.symm))
      · simp only [mem_skolemInfBlock_iff, reduceCtorEq, Option.some.injEq, Prod.mk.injEq,
          false_or] at h1 h2
        rcases h2 with ⟨h2x, h2i⟩ | ⟨h2x, h2i⟩
        · exfalso
          rcases h1 with ⟨_, h1i⟩ | ⟨_, h1i⟩
          · exact finThree_ne_add_one k' (h1i ▸ h2i).symm
          · exact finThree_ne_of_eq_add_one_add_one h1i h2i
        · exfalso
          have hv2 := congrArg ZMod.val h2x
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : (j' : ℕ) < 2 * m + 2)] at hv2
          omega
      · simp only [mem_skolemSlantBlock_iff, Option.some.injEq, Prod.mk.injEq] at h1 h2
        have hk' : i = k' := by
          have ha : i = k' ∨ i = k' + 1 := by tauto
          have ha1 : i + 1 = k' ∨ i + 1 = k' + 1 := by tauto
          exact finThree_eq_of_mem_pair_succ ha ha1
        subst hk'
        have hapex_uv : skolemApex m u v = x₂ := by
          rcases h2 with ⟨_, h0⟩ | ⟨_, h0⟩ | ⟨hx', _⟩
          · exact False.elim (finThree_ne_add_one i h0.symm)
          · exact False.elim (finThree_ne_add_one i h0.symm)
          · exact hx'.symm
        have hsum := (skolemApex_eq_iff m u v x₂).mp hapex_uv
        split_ifs at hsum with hlt
        · omega
        · rcases h1 with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨_, h0⟩
          · have hv : v = y := by
              dsimp [y]; calc v = (x₁ + v) - x₁ := by ring
                _ = 2 * x₂ + 1 - x₁ := by rw [hsum]
            rw [hv]
          · have hu : u = y := by
              dsimp [y]; calc u = (u + x₁) - x₁ := by ring
                _ = 2 * x₂ + 1 - x₁ := by rw [hsum]
            rw [hu, skolemSlantBlock_comm]
          · exact False.elim (finThree_ne_add_one i h0)

/-- `SteinerTriple.skolemBlocks m` is a Steiner triple design on `Option (ZMod (2 * m + 2) × Fin 3)`
of order `6 * m + 7` for every `m : ℕ`. -/
instance instIsSteinerTripleSkolemBlocks (m : ℕ) : IsSteinerTriple (skolemBlocks m) where
  card_eq_three B hB := by
    rw [mem_skolemBlocks_iff] at hB
    rcases hB with ⟨j, rfl⟩ | ⟨j, i, rfl⟩ | ⟨x, y, i, hxy, rfl⟩
    · exact card_skolemVerticalBlock m j
    · exact card_skolemInfBlock m j i
    · exact card_skolemSlantBlock_of_ne hxy i
  existsUnique_block {p q} hpq := by
    rcases p with _ | ⟨x₁, i₁⟩
    · rcases q with _ | ⟨x₂, i₂⟩
      · exact False.elim (hpq rfl)
      · exact existsUnique_skolemBlocks_none_step x₂ i₂
    · rcases q with _ | ⟨x₂, i₂⟩
      · obtain ⟨B, hB, huniq⟩ := existsUnique_skolemBlocks_none_step x₁ i₁
        exact ⟨B, ⟨hB.1, hB.2.2, hB.2.1⟩, fun B' hB' ↦ huniq B' ⟨hB'.1, hB'.2.2, hB'.2.1⟩⟩
      · by_cases hx : x₁ = x₂
        · subst hx
          exact existsUnique_skolemBlocks_same_fst x₁ (fun h ↦ hpq (by rw [h]))
        · rcases finThree_trichotomy i₁ i₂ with rfl | rfl | rfl
          · exact existsUnique_skolemBlocks_same_snd hx i₁
          · exact existsUnique_skolemBlocks_step hx i₁
          · obtain ⟨B, hB, huniq⟩ := existsUnique_skolemBlocks_step (Ne.symm hx) i₂
            exact ⟨B, ⟨hB.1, hB.2.2, hB.2.1⟩, fun B' hB' ↦ huniq B' ⟨hB'.1, hB'.2.2, hB'.2.1⟩⟩

/-- Exact cardinality of `SteinerTriple.skolemBlocks m`:
`#(skolemBlocks m) = (m + 1) * (6 * m + 7)`. -/
theorem card_skolemBlocks (m : ℕ) : #(skolemBlocks m) = (m + 1) * (6 * m + 7) := by
  rw [SteinerTriple.card_blocks (skolemBlocks m)]
  have hcard : Fintype.card (Option (ZMod (2 * m + 2) × Fin 3)) = 6 * m + 7 := by
    rw [Fintype.card_option, Fintype.card_prod, ZMod.card, Fintype.card_fin]
    ring
  rw [hcard, Nat.choose_two_right]
  have hnum : (6 * m + 7) * (6 * m + 7 - 1) = 2 * (3 * ((m + 1) * (6 * m + 7))) := by
    rw [show 6 * m + 7 - 1 = 6 * m + 6 by omega]
    ring
  rw [hnum, Nat.mul_div_right _ (by decide), Nat.mul_div_right _ (by decide)]

/-- Existence of Steiner triple designs on arbitrary finite types of cardinality congruent to `1`
modulo `6` (Skolem 1958; order `1` via `∅` and `6 * m + 7` via `SteinerTriple.skolemBlocks`). -/
theorem exists_isSteinerTriple_of_mod_six_eq_one {V : Type*} [Fintype V]
    (hcard : Fintype.card V % 6 = 1) :
    ∃ blocks : Finset (Finset V), IsSteinerTriple blocks := by
  rcases eq_or_ne (Fintype.card V) 1 with h1 | hne1
  · have : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    exact ⟨∅, inferInstance⟩
  · set m : ℕ := Fintype.card V / 6 - 1
    have hcard_eq : Fintype.card (Option (ZMod (2 * m + 2) × Fin 3)) = Fintype.card V := by
      rw [Fintype.card_option, Fintype.card_prod, ZMod.card, Fintype.card_fin]
      omega
    let e : Option (ZMod (2 * m + 2) × Fin 3) ≃ V := Fintype.equivOfCardEq hcard_eq
    exact ⟨SteinerTriple.map e (skolemBlocks m), inferInstance⟩

/-- Existence of Steiner triple designs on `Fin n` whenever `n % 6 = 1`. -/
theorem exists_isSteinerTriple_fin_of_mod_six_eq_one {n : ℕ} (hn : n % 6 = 1) :
    ∃ blocks : Finset (Finset (Fin n)), IsSteinerTriple blocks :=
  exists_isSteinerTriple_of_mod_six_eq_one (by simpa using hn)

end SkolemBlocks

section CompleteExistence

/-- **Kirkman–Bose–Skolem Existence Theorem**: every finite type `V` whose cardinality is an
admissible order (`Fintype.card V % 6 = 1 ∨ Fintype.card V % 6 = 3`) admits a Steiner triple design
under standard Lean axioms. -/
theorem exists_isSteinerTriple_of_isAdmissibleOrder {V : Type*} [Fintype V]
    (hadm : IsAdmissibleOrder (Fintype.card V)) :
    ∃ blocks : Finset (Finset V), IsSteinerTriple blocks := by
  rcases isAdmissibleOrder_iff.mp hadm with h1 | h3
  · exact exists_isSteinerTriple_of_mod_six_eq_one h1
  · exact exists_isSteinerTriple_of_mod_six_eq_three h3

/-- **Kirkman–Bose–Skolem Existence Theorem on `Fin n`**: every admissible order `n` admits a
Steiner triple design on `Fin n` under standard Lean axioms. -/
theorem exists_isSteinerTriple_fin_of_isAdmissibleOrder {n : ℕ} (hadm : IsAdmissibleOrder n) :
    ∃ blocks : Finset (Finset (Fin n)), IsSteinerTriple blocks :=
  exists_isSteinerTriple_of_isAdmissibleOrder (by simpa using hadm)

/-- **Complete STS Existence Spectrum on Arbitrary Finite Types**: a Steiner triple design exists
on `V` iff `Fintype.card V ≤ 1` (vacuously `∅`) or `IsAdmissibleOrder (Fintype.card V)`. -/
theorem exists_isSteinerTriple_iff {V : Type*} [Fintype V] :
    (∃ blocks : Finset (Finset V), IsSteinerTriple blocks) ↔
      Fintype.card V ≤ 1 ∨ IsAdmissibleOrder (Fintype.card V) := by
  constructor
  · rintro ⟨blocks, _⟩
    by_cases hle : Fintype.card V ≤ 1
    · exact Or.inl hle
    · have _ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
      exact Or.inr (isAdmissibleOrder_card blocks)
  · rintro (hle | hadm)
    · have : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp hle
      exact ⟨∅, inferInstance⟩
    · exact exists_isSteinerTriple_of_isAdmissibleOrder hadm

/-- **Complete STS Existence Spectrum on `Fin n`**: a Steiner triple design exists on `Fin n` iff
`n ≤ 1 ∨ n % 6 = 1 ∨ n % 6 = 3`. -/
theorem exists_isSteinerTriple_fin_iff {n : ℕ} :
    (∃ blocks : Finset (Finset (Fin n)), IsSteinerTriple blocks) ↔
      n ≤ 1 ∨ n % 6 = 1 ∨ n % 6 = 3 := by
  simpa [isAdmissibleOrder_iff] using exists_isSteinerTriple_iff (V := Fin n)

/-- **Complete Nonempty STS Spectrum on Arbitrary Finite Types**: a nonempty Steiner triple design
exists on `V` iff `3 ≤ Fintype.card V` and `IsAdmissibleOrder (Fintype.card V)`. -/
theorem exists_nonempty_isSteinerTriple_iff {V : Type*} [Fintype V] :
    (∃ blocks : Finset (Finset V), blocks.Nonempty ∧ IsSteinerTriple blocks) ↔
      3 ≤ Fintype.card V ∧ IsAdmissibleOrder (Fintype.card V) := by
  constructor
  · rintro ⟨blocks, ⟨B, hB⟩, _⟩
    have h3 : 3 ≤ Fintype.card V := by
      simpa [card_of_mem hB] using card_le_univ B
    have _ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    exact ⟨h3, isAdmissibleOrder_card blocks⟩
  · rintro ⟨h3, hadm⟩
    obtain ⟨blocks, _⟩ := exists_isSteinerTriple_of_isAdmissibleOrder hadm
    refine ⟨blocks, card_pos.mp ?_, inferInstance⟩
    rw [card_blocks blocks]
    have hch : 3 ≤ (Fintype.card V).choose 2 := by
      rw [Nat.choose_two_right]
      have : 6 ≤ Fintype.card V * (Fintype.card V - 1) := by
        calc 6 = 3 * 2 := by decide
          _ ≤ Fintype.card V * (Fintype.card V - 1) := Nat.mul_le_mul h3 (by omega)
      omega
    omega

/-- **Complete Nonempty STS Spectrum on `Fin n`**: a nonempty Steiner triple design exists on
`Fin n` iff `3 ≤ n ∧ (n % 6 = 1 ∨ n % 6 = 3)`. -/
theorem exists_nonempty_isSteinerTriple_fin_iff {n : ℕ} :
    (∃ blocks : Finset (Finset (Fin n)), blocks.Nonempty ∧ IsSteinerTriple blocks) ↔
      3 ≤ n ∧ (n % 6 = 1 ∨ n % 6 = 3) := by
  simpa [isAdmissibleOrder_iff] using exists_nonempty_isSteinerTriple_iff (V := Fin n)

end CompleteExistence

end SteinerTriple

