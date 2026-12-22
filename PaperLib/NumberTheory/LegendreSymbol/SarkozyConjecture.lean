module

public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

import Mathlib.Combinatorics.Additive.CauchyDavenport

/-!
# Finite-Field Roots-of-Unity Finsets, Sumset Decompositions, and Sárközy's Conjecture

This module develops reusable Layer 3 infrastructure for multiplicative roots-of-unity finsets
`Z_d(F)` over finite fields, nontrivial additive sumset decompositions, and Sárközy's open
conjecture on the additive indecomposability of nonzero quadratic residues modulo primes `p > 3`:

1. **Roots-of-unity and nonzero-square finsets**: `FiniteField.rootsOfUnityFinset F d` (the finset
   of solutions to `z ^ d = 1` in a finite field `F`), membership and coercion API, boundary cases
   (`d = 0`, `d = 1`, `d = |F| - 1`), multiplicative closure and divisibility monotonicity,
   ring-isomorphism equivariance, exact cyclic-group cardinality `|Z_d(F)| = Nat.gcd d (|F| - 1)`
   (and `|Z_d(F)| = d` when `d ∣ |F| - 1`), and `FiniteField.nonzeroSquaresFinset F` (the finset of
   nonzero squares in `F`), its multiplicative and `quadraticChar` API, its identification with
   `Finset.univ.erase 0` in characteristic `2`, and its identification with `Z_{(|F| - 1) / 2}(F)`
   in odd characteristic.
2. **Nontrivial sumset decompositions**: `FiniteField.HasNontrivialSumsetDecomp S` (existence of
   finsets `A, B` with `2 ≤ A.card`, `2 ≤ B.card`, and `(A : Set α) + (B : Set α) = (S : Set α)`),
   `Finset` sumset equivalence under `[DecidableEq α]`, commutativity WLOG ordering `|A| ≤ |B|`,
   `AddEquiv` invariance, left-cancellative cardinality obstruction (`S.card < 2`), and the explicit
   full-unit-group decomposition `Z_{p - 1}(ZMod p) = {0, (p - 1)/2} + {1, ..., (p - 1)/2}` for
   every prime `p ≥ 5`.
3. **Sárközy's Conjecture** (open standard Lean axioms `Prop`, following the `Mathlib`
   `RiemannHypothesis`
   pattern): `FiniteField.SarkozyConjectureAt p` (defined directly on
   `FiniteField.nonzeroSquaresFinset (ZMod p)`) and `FiniteField.SarkozyConjecture`, `_def` /
   `_iff` / nonzero-square / roots-of-unity (`p ≠ 2`) / quadratic-character reformulations,
   unconditional base cases at `p = 2`, `p = 3`, `p = 5`, and `p = 7` (via cardinality `< 2`,
   Cauchy–Davenport, and the sum-balance obstruction on `{1, 2, 4} ⊆ ZMod 7`), sharpness witnesses
   (`Z_2(ZMod 3)` and `Z_4(ZMod 5) = {0, 2} + {1, 2}`), and the standard Lean axioms conditional
   consequence
   for nonzero squares.

## Main declarations

- `FiniteField.rootsOfUnityFinset`, `FiniteField.rootsOfUnityFinset_def`,
  `FiniteField.mem_rootsOfUnityFinset_iff`, `FiniteField.coe_rootsOfUnityFinset`,
  `FiniteField.one_mem_rootsOfUnityFinset`, `FiniteField.zero_notMem_rootsOfUnityFinset`,
  `FiniteField.ne_zero_of_mem_rootsOfUnityFinset`, `FiniteField.rootsOfUnityFinset_zero`,
  `FiniteField.rootsOfUnityFinset_one`, `FiniteField.rootsOfUnityFinset_subset_of_dvd`,
  `FiniteField.mul_mem_rootsOfUnityFinset`, `FiniteField.inv_mem_rootsOfUnityFinset`,
  `FiniteField.rootsOfUnityFinset_map_ringEquiv`,
  `FiniteField.rootsOfUnityFinset_card_sub_one_eq_univ_erase_zero`,
  `FiniteField.card_rootsOfUnityFinset_eq_gcd`, `FiniteField.card_rootsOfUnityFinset_of_dvd`,
  `FiniteField.mem_rootsOfUnityFinset_half_iff_isSquare`,
  `FiniteField.coe_rootsOfUnityFinset_half`,
  `FiniteField.mem_rootsOfUnityFinset_half_iff_quadraticChar_eq_one`,
  `FiniteField.card_rootsOfUnityFinset_half`:
  finite-field roots-of-unity finsets and their algebraic, enumerative, and quadratic-residue API.
- `FiniteField.nonzeroSquaresFinset`, `FiniteField.nonzeroSquaresFinset_def`,
  `FiniteField.mem_nonzeroSquaresFinset_iff`, `FiniteField.coe_nonzeroSquaresFinset`,
  `FiniteField.one_mem_nonzeroSquaresFinset`, `FiniteField.zero_notMem_nonzeroSquaresFinset`,
  `FiniteField.ne_zero_of_mem_nonzeroSquaresFinset`, `FiniteField.mul_mem_nonzeroSquaresFinset`,
  `FiniteField.inv_mem_nonzeroSquaresFinset`, `FiniteField.nonzeroSquaresFinset_map_ringEquiv`,
  `FiniteField.mem_nonzeroSquaresFinset_iff_quadraticChar_eq_one`,
  `FiniteField.nonzeroSquaresFinset_eq_univ_erase_zero_of_char_two`,
  `FiniteField.nonzeroSquaresFinset_eq_rootsOfUnityFinset_half`,
  `FiniteField.card_nonzeroSquaresFinset_of_char_two`,
  `FiniteField.card_nonzeroSquaresFinset_of_char_ne_two`:
  finite-field nonzero-square finsets, multiplicative and quadratic-character API, and
  identification with `rootsOfUnityFinset` in odd characteristic.
- `FiniteField.HasNontrivialSumsetDecomp`, `FiniteField.hasNontrivialSumsetDecomp_def`,
  `FiniteField.hasNontrivialSumsetDecomp_iff`, `FiniteField.hasNontrivialSumsetDecomp_iff_finset`,
  `FiniteField.HasNontrivialSumsetDecomp.symm`,
  `FiniteField.HasNontrivialSumsetDecomp.map_addEquiv`,
  `FiniteField.hasNontrivialSumsetDecomp_map_addEquiv_iff`,
  `FiniteField.two_le_card_of_hasNontrivialSumsetDecomp`,
  `FiniteField.not_hasNontrivialSumsetDecomp_of_card_lt_two`,
  `FiniteField.add_Icc_eq_rootsOfUnityFinset_pred`,
  `FiniteField.hasNontrivialSumsetDecomp_rootsOfUnityFinset_pred_of_five_le`,
  `FiniteField.not_hasNontrivialSumsetDecomp_zmod_three_units`:
  nontrivial additive sumset decompositions and the full-unit-group decomposition for primes
  `p ≥ 5`.
- `FiniteField.SarkozyConjectureAt`, `FiniteField.sarkozyConjectureAt_def`,
  `FiniteField.sarkozyConjectureAt_iff`, `FiniteField.sarkozyConjectureAt_iff_isSquare`,
  `FiniteField.sarkozyConjectureAt_iff_rootsOfUnity`,
  `FiniteField.sarkozyConjectureAt_iff_quadraticChar`, `FiniteField.SarkozyConjecture`,
  `FiniteField.sarkozyConjecture_def`, `FiniteField.sarkozyConjecture_iff`,
  `FiniteField.sarkozyConjecture_iff_rootsOfUnity`, `FiniteField.sarkozyConjectureAt_two`,
  `FiniteField.sarkozyConjectureAt_three`, `FiniteField.sarkozyConjectureAt_five`,
  `FiniteField.sarkozyConjectureAt_seven`,
  `FiniteField.hasNontrivialSumsetDecomp_zmod_five_units`,
  `FiniteField.not_add_eq_nonzeroSquares_of_sarkozyConjecture`:
  canonical standard Lean axioms formulation of Sárközy's conjecture, unconditional small-prime base
  cases,
  sharpness witnesses, and conditional consequence.

## References

* Brandon Hanson, Giorgis Petridis, *Refined Estimates Concerning Sumsets Contained in the Roots
  of Unity*, arXiv:1905.09134 (2019) (source licensed under CC0 1.0).
-/

@[expose] public section

open scoped Pointwise

namespace FiniteField

/-! ### 1. Roots-of-Unity Finsets in Finite Fields -/

section RootsOfUnityFinset

/-- The finset of `d`-th roots of unity in a finite field `F`, consisting of all `z : F` such that
`z ^ d = 1`. -/
noncomputable def rootsOfUnityFinset (F : Type*) [Field F] [Fintype F] (d : ℕ) : Finset F := by
  classical exact Finset.univ.filter fun z : F ↦ z ^ d = 1

variable {F : Type*} [Field F] [Fintype F]

/-- Definitional characterization of `FiniteField.rootsOfUnityFinset` as a filtered `Finset.univ`
when equality on `F` is decidable. -/
lemma rootsOfUnityFinset_def [DecidableEq F] (d : ℕ) :
    rootsOfUnityFinset F d = Finset.univ.filter fun z : F ↦ z ^ d = 1 := by
  classical
  ext z
  simp [rootsOfUnityFinset]

/-- Membership characterization for `FiniteField.rootsOfUnityFinset`. -/
@[simp, grind =]
lemma mem_rootsOfUnityFinset_iff {d : ℕ} {z : F} :
    z ∈ rootsOfUnityFinset F d ↔ z ^ d = 1 := by
  classical
  simp [rootsOfUnityFinset]

/-- Set coercion of `FiniteField.rootsOfUnityFinset`. -/
theorem coe_rootsOfUnityFinset (d : ℕ) :
    (rootsOfUnityFinset F d : Set F) = {z : F | z ^ d = 1} := by
  ext z
  simp

/-- `1` belongs to `FiniteField.rootsOfUnityFinset F d` for every `d : ℕ`. -/
theorem one_mem_rootsOfUnityFinset (d : ℕ) : (1 : F) ∈ rootsOfUnityFinset F d := by
  simp

/-- `0` does not belong to `FiniteField.rootsOfUnityFinset F d` whenever `d ≠ 0`. -/
theorem zero_notMem_rootsOfUnityFinset {d : ℕ} (hd : d ≠ 0) :
    (0 : F) ∉ rootsOfUnityFinset F d := by
  simp [zero_pow hd]

/-- Every element of `FiniteField.rootsOfUnityFinset F d` is nonzero when `d ≠ 0`. -/
theorem ne_zero_of_mem_rootsOfUnityFinset {d : ℕ} (hd : d ≠ 0) {z : F}
    (hz : z ∈ rootsOfUnityFinset F d) : z ≠ 0 := by
  rintro rfl
  exact zero_notMem_rootsOfUnityFinset hd hz

/-- At exponent `d = 0`, every element of `F` satisfies `z ^ 0 = 1`, so
`rootsOfUnityFinset F 0 = Finset.univ`. -/
@[simp]
theorem rootsOfUnityFinset_zero : rootsOfUnityFinset F 0 = Finset.univ := by
  ext z
  simp

/-- At exponent `d = 1`, the only first root of unity in `F` is `1`. -/
@[simp]
theorem rootsOfUnityFinset_one : rootsOfUnityFinset F 1 = {1} := by
  ext z
  simp

/-- Divisibility monotonicity of `FiniteField.rootsOfUnityFinset`: if `d₁ ∣ d₂`, then every
`d₁`-th root of unity in `F` is also a `d₂`-th root of unity. -/
theorem rootsOfUnityFinset_subset_of_dvd {d₁ d₂ : ℕ} (hd : d₁ ∣ d₂) :
    rootsOfUnityFinset F d₁ ⊆ rootsOfUnityFinset F d₂ := by
  rcases hd with ⟨k, rfl⟩
  intro z hz
  rw [mem_rootsOfUnityFinset_iff] at hz ⊢
  rw [pow_mul, hz, one_pow]

/-- `FiniteField.rootsOfUnityFinset F d` is closed under multiplication. -/
theorem mul_mem_rootsOfUnityFinset {d : ℕ} {x y : F}
    (hx : x ∈ rootsOfUnityFinset F d) (hy : y ∈ rootsOfUnityFinset F d) :
    x * y ∈ rootsOfUnityFinset F d := by
  rw [mem_rootsOfUnityFinset_iff] at hx hy ⊢
  rw [mul_pow, hx, hy, one_mul]

/-- `FiniteField.rootsOfUnityFinset F d` is closed under multiplicative inversion. -/
theorem inv_mem_rootsOfUnityFinset {d : ℕ} {z : F} (hz : z ∈ rootsOfUnityFinset F d) :
    z⁻¹ ∈ rootsOfUnityFinset F d := by
  rw [mem_rootsOfUnityFinset_iff] at hz ⊢
  rw [inv_pow, hz, inv_one]

/-- Ring-isomorphism equivariance of `FiniteField.rootsOfUnityFinset`. -/
theorem rootsOfUnityFinset_map_ringEquiv {F' : Type*} [Field F'] [Fintype F']
    (e : F ≃+* F') (d : ℕ) :
    (rootsOfUnityFinset F d).map e.toEquiv.toEmbedding = rootsOfUnityFinset F' d := by
  ext w
  simp only [Finset.mem_map, mem_rootsOfUnityFinset_iff, RingEquiv.toEquiv_eq_coe,
    Equiv.toEmbedding_apply, EquivLike.coe_coe]
  constructor
  · rintro ⟨z, hz, rfl⟩
    rw [← map_pow, hz, map_one]
  · intro hw
    refine ⟨e.symm w, ?_, e.apply_symm_apply w⟩
    rw [← map_pow, hw, map_one]

/-- In any finite field `F`, the `(|F| - 1)`-th roots of unity are precisely the nonzero elements
`Finset.univ.erase 0`. -/
theorem rootsOfUnityFinset_card_sub_one_eq_univ_erase_zero [DecidableEq F] :
    rootsOfUnityFinset F (Fintype.card F - 1) = Finset.univ.erase 0 := by
  have hne : Fintype.card F - 1 ≠ 0 := Nat.sub_ne_zero_of_lt Fintype.one_lt_card
  ext z
  simp only [mem_rootsOfUnityFinset_iff, Finset.mem_erase, Finset.mem_univ, and_true]
  constructor
  · intro hz h0
    subst h0
    rw [zero_pow hne] at hz
    exact zero_ne_one hz
  · exact FiniteField.pow_card_sub_one_eq_one z

/-- For any nonzero exponent `d`, the cardinality of `FiniteField.rootsOfUnityFinset F d` equals
`Nat.gcd d (Fintype.card F - 1)`. -/
theorem card_rootsOfUnityFinset_eq_gcd {d : ℕ} (hd : d ≠ 0) :
    (rootsOfUnityFinset F d).card = Nat.gcd d (Fintype.card F - 1) := by
  classical
  let e : {z : F // z ∈ rootsOfUnityFinset F d} ≃ (powMonoidHom d : Fˣ →* Fˣ).ker :=
    { toFun := fun ⟨z, hz⟩ ↦
        ⟨Units.mk0 z (ne_zero_of_mem_rootsOfUnityFinset hd hz), by
          rw [MonoidHom.mem_ker, powMonoidHom_apply]
          ext
          simpa using mem_rootsOfUnityFinset_iff.mp hz⟩
      invFun := fun ⟨u, hu⟩ ↦
        ⟨(u : F), by
          rw [mem_rootsOfUnityFinset_iff]
          have h := congrArg Units.val hu
          simpa [powMonoidHom_apply] using h⟩
      left_inv := fun ⟨z, _⟩ ↦ Subtype.ext rfl
      right_inv := fun ⟨u, _⟩ ↦ Subtype.ext (Units.ext rfl) }
  calc
    (rootsOfUnityFinset F d).card
        = Fintype.card {z : F // z ∈ rootsOfUnityFinset F d} := (Fintype.card_coe _).symm
    _ = Nat.card {z : F // z ∈ rootsOfUnityFinset F d} := (Nat.card_eq_fintype_card).symm
    _ = Nat.card (powMonoidHom d : Fˣ →* Fˣ).ker := Nat.card_congr e
    _ = (Nat.card Fˣ).gcd d := IsCyclic.card_powMonoidHom_ker (G := Fˣ) d
    _ = Nat.gcd d (Fintype.card F - 1) := by
      rw [Nat.gcd_comm, Nat.card_eq_fintype_card, Fintype.card_units]

/-- Whenever `d ∣ Fintype.card F - 1`, the finset `FiniteField.rootsOfUnityFinset F d` has
cardinality exactly `d`. -/
theorem card_rootsOfUnityFinset_of_dvd {d : ℕ} (hd : d ∣ Fintype.card F - 1) :
    (rootsOfUnityFinset F d).card = d := by
  have hcard : Fintype.card F - 1 ≠ 0 := Nat.sub_ne_zero_of_lt Fintype.one_lt_card
  have hd0 : d ≠ 0 := fun h0 ↦ hcard (zero_dvd_iff.mp (h0 ▸ hd))
  rw [card_rootsOfUnityFinset_eq_gcd hd0, Nat.gcd_eq_left hd]

/-- In a finite field `F` of odd characteristic (`ringChar F ≠ 2`), an element `z : F` belongs to
`rootsOfUnityFinset F ((Fintype.card F - 1) / 2)` if and only if `z` is a nonzero square. -/
theorem mem_rootsOfUnityFinset_half_iff_isSquare (hF : ringChar F ≠ 2) {z : F} :
    z ∈ rootsOfUnityFinset F ((Fintype.card F - 1) / 2) ↔ z ≠ 0 ∧ IsSquare z := by
  have hodd : Fintype.card F % 2 = 1 := FiniteField.odd_card_of_char_ne_two hF
  have hcard : 3 ≤ Fintype.card F := by
    have := Fintype.one_lt_card (α := F)
    omega
  have hhalf : (Fintype.card F - 1) / 2 = Fintype.card F / 2 := by omega
  have hne0 : (Fintype.card F - 1) / 2 ≠ 0 := by omega
  rw [mem_rootsOfUnityFinset_iff]
  by_cases hz : z = 0
  · subst hz
    simp [zero_pow hne0]
  · simp only [hz, ne_eq, not_false_eq_true, true_and, hhalf]
    exact (FiniteField.isSquare_iff hF hz).symm

/-- In a finite field `F` of odd characteristic (`ringChar F ≠ 2`), the set coercion of
`rootsOfUnityFinset F ((Fintype.card F - 1) / 2)` equals the set of nonzero squares in `F`. -/
theorem coe_rootsOfUnityFinset_half (hF : ringChar F ≠ 2) :
    (rootsOfUnityFinset F ((Fintype.card F - 1) / 2) : Set F) = {z : F | z ≠ 0 ∧ IsSquare z} := by
  ext z
  exact mem_rootsOfUnityFinset_half_iff_isSquare hF

/-- In a finite field `F` of odd characteristic (`ringChar F ≠ 2`), an element `z : F` belongs to
`rootsOfUnityFinset F ((Fintype.card F - 1) / 2)` if and only if `quadraticChar F z = 1`. -/
theorem mem_rootsOfUnityFinset_half_iff_quadraticChar_eq_one [DecidableEq F]
    (hF : ringChar F ≠ 2) {z : F} :
    z ∈ rootsOfUnityFinset F ((Fintype.card F - 1) / 2) ↔ quadraticChar F z = 1 := by
  rw [mem_rootsOfUnityFinset_half_iff_isSquare hF]
  by_cases hz : z = 0
  · subst hz
    simp
  · simp only [hz, ne_eq, not_false_eq_true, true_and]
    exact (quadraticChar_one_iff_isSquare hz).symm

/-- In a finite field `F` of odd characteristic (`ringChar F ≠ 2`), the subgroup of nonzero squares
`rootsOfUnityFinset F ((Fintype.card F - 1) / 2)` has cardinality `(Fintype.card F - 1) / 2`. -/
theorem card_rootsOfUnityFinset_half (hF : ringChar F ≠ 2) :
    (rootsOfUnityFinset F ((Fintype.card F - 1) / 2)).card = (Fintype.card F - 1) / 2 := by
  have hodd : Fintype.card F % 2 = 1 := FiniteField.odd_card_of_char_ne_two hF
  exact card_rootsOfUnityFinset_of_dvd ⟨2, by omega⟩

end RootsOfUnityFinset

section NonzeroSquaresFinset

/-- The finset of nonzero squares in a finite field `F`, consisting of all `z : F` such that
`z ≠ 0` and `IsSquare z`. -/
noncomputable def nonzeroSquaresFinset (F : Type*) [Field F] [Fintype F] : Finset F := by
  classical exact Finset.univ.filter fun z : F ↦ z ≠ 0 ∧ IsSquare z

variable {F : Type*} [Field F] [Fintype F]

/-- Definitional characterization of `FiniteField.nonzeroSquaresFinset` as a filtered
`Finset.univ` when equality on `F` is decidable. -/
lemma nonzeroSquaresFinset_def [DecidableEq F] :
    nonzeroSquaresFinset F = Finset.univ.filter fun z : F ↦ z ≠ 0 ∧ IsSquare z := by
  classical
  ext z
  simp [nonzeroSquaresFinset]

/-- Membership characterization for `FiniteField.nonzeroSquaresFinset`. -/
@[simp, grind =]
lemma mem_nonzeroSquaresFinset_iff {z : F} :
    z ∈ nonzeroSquaresFinset F ↔ z ≠ 0 ∧ IsSquare z := by
  classical
  simp [nonzeroSquaresFinset]

/-- Set coercion of `FiniteField.nonzeroSquaresFinset`. -/
theorem coe_nonzeroSquaresFinset :
    (nonzeroSquaresFinset F : Set F) = {z : F | z ≠ 0 ∧ IsSquare z} := by
  ext z
  simp

/-- `1` belongs to `FiniteField.nonzeroSquaresFinset F`. -/
theorem one_mem_nonzeroSquaresFinset : (1 : F) ∈ nonzeroSquaresFinset F := by
  simp

/-- `0` does not belong to `FiniteField.nonzeroSquaresFinset F`. -/
theorem zero_notMem_nonzeroSquaresFinset : (0 : F) ∉ nonzeroSquaresFinset F := by
  simp

/-- Every element of `FiniteField.nonzeroSquaresFinset F` is nonzero. -/
theorem ne_zero_of_mem_nonzeroSquaresFinset {z : F} (hz : z ∈ nonzeroSquaresFinset F) : z ≠ 0 :=
  (mem_nonzeroSquaresFinset_iff.mp hz).1

/-- `FiniteField.nonzeroSquaresFinset F` is closed under multiplication. -/
theorem mul_mem_nonzeroSquaresFinset {x y : F}
    (hx : x ∈ nonzeroSquaresFinset F) (hy : y ∈ nonzeroSquaresFinset F) :
    x * y ∈ nonzeroSquaresFinset F := by
  rw [mem_nonzeroSquaresFinset_iff] at hx hy ⊢
  exact ⟨mul_ne_zero hx.1 hy.1, hx.2.mul hy.2⟩

/-- `FiniteField.nonzeroSquaresFinset F` is closed under multiplicative inversion. -/
theorem inv_mem_nonzeroSquaresFinset {z : F} (hz : z ∈ nonzeroSquaresFinset F) :
    z⁻¹ ∈ nonzeroSquaresFinset F := by
  rw [mem_nonzeroSquaresFinset_iff] at hz ⊢
  exact ⟨inv_ne_zero hz.1, hz.2.inv⟩

/-- Ring-isomorphism equivariance of `FiniteField.nonzeroSquaresFinset`. -/
theorem nonzeroSquaresFinset_map_ringEquiv {F' : Type*} [Field F'] [Fintype F']
    (e : F ≃+* F') :
    (nonzeroSquaresFinset F).map e.toEquiv.toEmbedding = nonzeroSquaresFinset F' := by
  ext w
  simp only [Finset.mem_map, mem_nonzeroSquaresFinset_iff, RingEquiv.toEquiv_eq_coe,
    Equiv.toEmbedding_apply, EquivLike.coe_coe]
  constructor
  · rintro ⟨z, ⟨hz0, hzsq⟩, rfl⟩
    exact ⟨(map_ne_zero_iff e e.injective).mpr hz0, hzsq.map e⟩
  · rintro ⟨hw0, hwsq⟩
    refine ⟨e.symm w, ⟨(map_ne_zero_iff e.symm e.symm.injective).mpr hw0, hwsq.map e.symm⟩,
      e.apply_symm_apply w⟩

/-- In any finite field `F`, an element `z : F` belongs to `FiniteField.nonzeroSquaresFinset F`
if and only if `quadraticChar F z = 1`. -/
theorem mem_nonzeroSquaresFinset_iff_quadraticChar_eq_one [DecidableEq F] {z : F} :
    z ∈ nonzeroSquaresFinset F ↔ quadraticChar F z = 1 := by
  rw [mem_nonzeroSquaresFinset_iff]
  by_cases hz : z = 0
  · subst hz
    simp
  · simp only [hz, ne_eq, not_false_eq_true, true_and]
    exact (quadraticChar_one_iff_isSquare hz).symm

/-- In a finite field `F` of characteristic `2`, every element is a square, so
`nonzeroSquaresFinset F = Finset.univ.erase 0`. -/
theorem nonzeroSquaresFinset_eq_univ_erase_zero_of_char_two [DecidableEq F]
    (hF : ringChar F = 2) :
    nonzeroSquaresFinset F = Finset.univ.erase 0 := by
  ext z
  simp only [mem_nonzeroSquaresFinset_iff, Finset.mem_erase, Finset.mem_univ, and_true]
  exact ⟨fun hz ↦ hz.1, fun hz ↦ ⟨hz, FiniteField.isSquare_of_char_two hF z⟩⟩

/-- In a finite field `F` of odd characteristic (`ringChar F ≠ 2`),
`FiniteField.nonzeroSquaresFinset F` coincides with
`rootsOfUnityFinset F ((Fintype.card F - 1) / 2)`. -/
theorem nonzeroSquaresFinset_eq_rootsOfUnityFinset_half (hF : ringChar F ≠ 2) :
    nonzeroSquaresFinset F = rootsOfUnityFinset F ((Fintype.card F - 1) / 2) := by
  ext z
  rw [mem_nonzeroSquaresFinset_iff, mem_rootsOfUnityFinset_half_iff_isSquare hF]

/-- In a finite field `F` of characteristic `2`, the finset of nonzero squares
`FiniteField.nonzeroSquaresFinset F` has cardinality `Fintype.card F - 1`. -/
theorem card_nonzeroSquaresFinset_of_char_two (hF : ringChar F = 2) :
    (nonzeroSquaresFinset F).card = Fintype.card F - 1 := by
  classical
  rw [nonzeroSquaresFinset_eq_univ_erase_zero_of_char_two hF,
    Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ]

/-- In a finite field `F` of odd characteristic (`ringChar F ≠ 2`), the finset of nonzero squares
`FiniteField.nonzeroSquaresFinset F` has cardinality `(Fintype.card F - 1) / 2`. -/
theorem card_nonzeroSquaresFinset_of_char_ne_two (hF : ringChar F ≠ 2) :
    (nonzeroSquaresFinset F).card = (Fintype.card F - 1) / 2 := by
  rw [nonzeroSquaresFinset_eq_rootsOfUnityFinset_half hF, card_rootsOfUnityFinset_half hF]

end NonzeroSquaresFinset

/-! ### 2. Nontrivial Sumset Decompositions -/

section SumsetDecomp

/-- A finite subset `S` of an additive magma `α` admits a **nontrivial sumset decomposition** if
there exist finite subsets `A, B ⊆ α` with `2 ≤ A.card`, `2 ≤ B.card`, and
`(A : Set α) + (B : Set α) = (S : Set α)`. -/
def HasNontrivialSumsetDecomp {α : Type*} [Add α] (S : Finset α) : Prop :=
  ∃ A B : Finset α, 2 ≤ A.card ∧ 2 ≤ B.card ∧ (A : Set α) + (B : Set α) = (S : Set α)

/-- Definitional unfolding of `FiniteField.HasNontrivialSumsetDecomp`. -/
lemma hasNontrivialSumsetDecomp_def {α : Type*} [Add α] (S : Finset α) :
    HasNontrivialSumsetDecomp S =
      (∃ A B : Finset α, 2 ≤ A.card ∧ 2 ≤ B.card ∧ (A : Set α) + (B : Set α) = (S : Set α)) :=
  rfl

/-- Characterization of `FiniteField.HasNontrivialSumsetDecomp`. -/
@[simp, grind =]
lemma hasNontrivialSumsetDecomp_iff {α : Type*} [Add α] {S : Finset α} :
    HasNontrivialSumsetDecomp S ↔
      ∃ A B : Finset α, 2 ≤ A.card ∧ 2 ≤ B.card ∧ (A : Set α) + (B : Set α) = (S : Set α) :=
  Iff.rfl

/-- Characterization of `FiniteField.HasNontrivialSumsetDecomp` via `Finset` pointwise addition
when equality on `α` is decidable. -/
theorem hasNontrivialSumsetDecomp_iff_finset {α : Type*} [Add α] [DecidableEq α] {S : Finset α} :
    HasNontrivialSumsetDecomp S ↔
      ∃ A B : Finset α, 2 ≤ A.card ∧ 2 ≤ B.card ∧ A + B = S := by
  simp only [hasNontrivialSumsetDecomp_iff, ← Finset.coe_add, Finset.coe_inj]

/-- Symmetry reduction for nontrivial sumset decompositions in a commutative additive magma: if `S`
admits a nontrivial sumset decomposition, then we may assume `2 ≤ A.card ≤ B.card`. -/
theorem HasNontrivialSumsetDecomp.symm {α : Type*} [AddCommMagma α] {S : Finset α}
    (h : HasNontrivialSumsetDecomp S) :
    ∃ A B : Finset α, 2 ≤ A.card ∧ A.card ≤ B.card ∧ (A : Set α) + (B : Set α) = (S : Set α) := by
  rcases h with ⟨A, B, hA, hB, hAB⟩
  rcases le_total A.card B.card with hle | hle
  · exact ⟨A, B, hA, hle, hAB⟩
  · refine ⟨B, A, hB, hle, ?_⟩
    simpa only [← Set.image2_add] using (Set.image2_comm add_comm).trans hAB

/-- Pushforward of a nontrivial sumset decomposition along an additive equivalence `e : α ≃+ β`. -/
theorem HasNontrivialSumsetDecomp.map_addEquiv {α β : Type*} [Add α] [Add β]
    {S : Finset α} (h : HasNontrivialSumsetDecomp S) (e : α ≃+ β) :
    HasNontrivialSumsetDecomp (S.map e.toEquiv.toEmbedding) := by
  rcases h with ⟨A, B, hA, hB, hAB⟩
  refine ⟨A.map e.toEquiv.toEmbedding, B.map e.toEquiv.toEmbedding, by simpa using hA,
    by simpa using hB, ?_⟩
  ext y
  simp only [Set.mem_add, Finset.mem_coe, Finset.mem_map, Equiv.toEmbedding_apply]
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
    refine ⟨a + b, ?_, map_add e a b⟩
    rw [← Finset.mem_coe, ← hAB]
    exact Set.add_mem_add ha hb
  · rintro ⟨x, hx, rfl⟩
    rw [← Finset.mem_coe, ← hAB] at hx
    rcases Set.mem_add.mp hx with ⟨a, ha, b, hb, rfl⟩
    exact ⟨e a, ⟨a, ha, rfl⟩, e b, ⟨b, hb, rfl⟩, (map_add e a b).symm⟩

/-- Invariance of `FiniteField.HasNontrivialSumsetDecomp` under additive equivalences. -/
theorem hasNontrivialSumsetDecomp_map_addEquiv_iff {α β : Type*} [Add α] [Add β]
    (e : α ≃+ β) (S : Finset α) :
    HasNontrivialSumsetDecomp (S.map e.toEquiv.toEmbedding) ↔ HasNontrivialSumsetDecomp S := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map_addEquiv e⟩
  have hback := h.map_addEquiv e.symm
  have hS : (S.map e.toEquiv.toEmbedding).map e.symm.toEquiv.toEmbedding = S := by
    ext x
    simp
  rwa [hS] at hback

/-- In any additive cancellative monoid, every finite subset admitting a nontrivial sumset
decomposition has cardinality at least `2`. -/
theorem two_le_card_of_hasNontrivialSumsetDecomp {α : Type*} [AddCancelMonoid α] {S : Finset α}
    (h : HasNontrivialSumsetDecomp S) : 2 ≤ S.card := by
  classical
  rcases h with ⟨A, B, hA, hB, hAB⟩
  obtain ⟨a, ha⟩ : A.Nonempty := Finset.card_pos.mp (by omega)
  have hsub : B.image (a + ·) ⊆ S := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨b, hb, rfl⟩
    have hmem : a + b ∈ (A : Set α) + (B : Set α) :=
      Set.add_mem_add (Finset.mem_coe.mpr ha) (Finset.mem_coe.mpr hb)
    rw [hAB] at hmem
    exact Finset.mem_coe.mp hmem
  have hcard : B.card ≤ S.card := by
    rw [← Finset.card_image_of_injective B (add_right_injective a)]
    exact Finset.card_le_card hsub
  exact hB.trans hcard

/-- In any additive cancellative monoid, no finite subset of cardinality less than `2` admits a
nontrivial sumset decomposition. -/
theorem not_hasNontrivialSumsetDecomp_of_card_lt_two {α : Type*} [AddCancelMonoid α]
    {S : Finset α} (hS : S.card < 2) : ¬ HasNontrivialSumsetDecomp S :=
  fun h ↦ (not_le_of_gt hS) (two_le_card_of_hasNontrivialSumsetDecomp h)

/-- **Explicit full-unit-group sumset identity for odd primes `p ≥ 3`.** In `ZMod p` for any prime
`p ≥ 3`, the full multiplicative group `Z_{p - 1}(ZMod p) = (ZMod p) \ {0}` equals
`{0, (p - 1) / 2} + {1, ..., (p - 1) / 2}`. -/
theorem add_Icc_eq_rootsOfUnityFinset_pred {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) :
    ({0, (((p - 1) / 2 : ℕ) : ZMod p)} : Finset (ZMod p)) +
        (Finset.Icc 1 ((p - 1) / 2)).image (Nat.cast : ℕ → ZMod p) =
      rootsOfUnityFinset (ZMod p) (p - 1) := by
  have hp : p.Prime := Fact.out
  have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  set m : ℕ := (p - 1) / 2
  have hunits : rootsOfUnityFinset (ZMod p) (p - 1) = Finset.univ.erase 0 := by
    simpa only [ZMod.card] using rootsOfUnityFinset_card_sub_one_eq_univ_erase_zero (F := ZMod p)
  rw [hunits]
  ext z
  simp only [Finset.mem_add, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
    Finset.mem_Icc, Finset.mem_erase, Finset.mem_univ, and_true]
  constructor
  · rintro ⟨a, ha, b, ⟨k, ⟨hk1, hkm⟩, rfl⟩, rfl⟩
    rcases ha with rfl | rfl
    · rw [zero_add]
      intro hk0
      exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega : k < p)
        ((ZMod.natCast_eq_zero_iff k p).mp hk0)
    · rw [← Nat.cast_add]
      intro hmk0
      exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega : m + k < p)
        ((ZMod.natCast_eq_zero_iff (m + k) p).mp hmk0)
  · intro hz
    have hval_pos : 0 < z.val := Nat.pos_of_ne_zero fun h0 ↦ hz (by
      rw [← ZMod.natCast_zmod_val z, h0, Nat.cast_zero])
    have hval_lt : z.val < p := ZMod.val_lt z
    by_cases hle : z.val ≤ m
    · refine ⟨0, Or.inl rfl, (z.val : ZMod p), ⟨z.val, ⟨hval_pos, hle⟩, rfl⟩, ?_⟩
      rw [zero_add, ZMod.natCast_zmod_val]
    · refine ⟨(m : ZMod p), Or.inr rfl, ((z.val - m : ℕ) : ZMod p),
        ⟨z.val - m, ⟨by omega, by omega⟩, rfl⟩, ?_⟩
      rw [← Nat.cast_add, Nat.add_sub_of_le (by omega), ZMod.natCast_zmod_val]

/-- **Full-unit-group decomposition for primes `p ≥ 5`.** For every prime `p ≥ 5`, the full
multiplicative group `Z_{p - 1}(ZMod p) = (ZMod p) \ {0}` admits the nontrivial sumset
decomposition `{0, (p - 1) / 2} + {1, ..., (p - 1) / 2}`. -/
theorem hasNontrivialSumsetDecomp_rootsOfUnityFinset_pred_of_five_le
    {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) :
    HasNontrivialSumsetDecomp (rootsOfUnityFinset (ZMod p) (p - 1)) := by
  have hp : p.Prime := Fact.out
  have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  set m : ℕ := (p - 1) / 2
  have hm_two : 2 ≤ m := by omega
  have hm_lt : m < p := by omega
  rw [hasNontrivialSumsetDecomp_iff_finset]
  refine ⟨{0, (m : ZMod p)}, (Finset.Icc 1 m).image (Nat.cast : ℕ → ZMod p), ?_, ?_,
    add_Icc_eq_rootsOfUnityFinset_pred (by omega)⟩
  · have hm_ne : (0 : ZMod p) ≠ (m : ZMod p) := by
      intro h0
      have hdvd : p ∣ m := (ZMod.natCast_eq_zero_iff m p).mp h0.symm
      exact (Nat.not_dvd_of_pos_of_lt (by omega) hm_lt) hdvd
    rw [Finset.card_pair hm_ne]
  · have hinj : Set.InjOn (Nat.cast : ℕ → ZMod p) (Finset.Icc 1 m : Set ℕ) := by
      intro x hx y hy hxy
      simp only [Finset.coe_Icc, Set.mem_Icc] at hx hy
      have hx' : x < p := by omega
      have hy' : y < p := by omega
      have hval := congrArg ZMod.val hxy
      rwa [ZMod.val_natCast_of_lt hx', ZMod.val_natCast_of_lt hy'] at hval
    rw [Finset.card_image_of_injOn hinj, Nat.card_Icc]
    omega

/-- Sharpness of `5 ≤ p` in `hasNontrivialSumsetDecomp_rootsOfUnityFinset_pred_of_five_le`: in
`ZMod 3`, the full unit group `Z_2(ZMod 3) = {1, 2}` admits no nontrivial sumset decomposition. -/
theorem not_hasNontrivialSumsetDecomp_zmod_three_units :
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    ¬ HasNontrivialSumsetDecomp (rootsOfUnityFinset (ZMod 3) 2) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  dsimp only
  rw [hasNontrivialSumsetDecomp_iff_finset]
  rintro ⟨A, B, hA, hB, hAB⟩
  have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
  have hBne : B.Nonempty := Finset.card_pos.mp (by omega)
  have hcd := ZMod.cauchy_davenport Nat.prime_three hAne hBne
  have hcard : (rootsOfUnityFinset (ZMod 3) 2).card = 2 :=
    card_rootsOfUnityFinset_of_dvd (F := ZMod 3) (d := 2) (by simp)
  rw [hAB, hcard] at hcd
  omega

end SumsetDecomp

/-! ### 3. Sárközy's Conjecture, Small-Prime Base Cases, and Sharpness Witnesses -/

section SarkozyConjecture

/-- **Sárközy's conjecture at a prime `p`**: the finset `nonzeroSquaresFinset (ZMod p)` of nonzero
quadratic residues in `ZMod p` admits no nontrivial additive sumset decomposition. -/
def SarkozyConjectureAt (p : ℕ) [Fact p.Prime] : Prop :=
  ¬ HasNontrivialSumsetDecomp (nonzeroSquaresFinset (ZMod p))

/-- Definitional unfolding of `FiniteField.SarkozyConjectureAt`. -/
lemma sarkozyConjectureAt_def (p : ℕ) [Fact p.Prime] :
    SarkozyConjectureAt p = ¬ HasNontrivialSumsetDecomp (nonzeroSquaresFinset (ZMod p)) :=
  rfl

/-- Characterization of `FiniteField.SarkozyConjectureAt p` via `Finset` sumsets in `ZMod p`. -/
@[simp, grind =]
lemma sarkozyConjectureAt_iff (p : ℕ) [Fact p.Prime] :
    SarkozyConjectureAt p ↔
      ∀ A B : Finset (ZMod p), 2 ≤ A.card → 2 ≤ B.card →
        A + B ≠ nonzeroSquaresFinset (ZMod p) := by
  rw [sarkozyConjectureAt_def, hasNontrivialSumsetDecomp_iff_finset]
  push Not
  rfl

/-- For every prime `p`, `FiniteField.SarkozyConjectureAt p` is equivalent to the nonexistence of
finite subsets `A, B ⊆ ZMod p` with `2 ≤ A.card`, `2 ≤ B.card`, and
`(A : Set (ZMod p)) + (B : Set (ZMod p)) = {z : ZMod p | z ≠ 0 ∧ IsSquare z}`. -/
theorem sarkozyConjectureAt_iff_isSquare {p : ℕ} [Fact p.Prime] :
    SarkozyConjectureAt p ↔
      ∀ A B : Finset (ZMod p), 2 ≤ A.card → 2 ≤ B.card →
        (A : Set (ZMod p)) + (B : Set (ZMod p)) ≠ {z : ZMod p | z ≠ 0 ∧ IsSquare z} := by
  rw [sarkozyConjectureAt_def, hasNontrivialSumsetDecomp_iff, coe_nonzeroSquaresFinset]
  push Not
  rfl

/-- For every odd prime `p` (`p ≠ 2`), `FiniteField.SarkozyConjectureAt p` is equivalent to the
absence of a nontrivial sumset decomposition of `rootsOfUnityFinset (ZMod p) ((p - 1) / 2)`. -/
theorem sarkozyConjectureAt_iff_rootsOfUnity {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) :
    SarkozyConjectureAt p ↔
      ¬ HasNontrivialSumsetDecomp (rootsOfUnityFinset (ZMod p) ((p - 1) / 2)) := by
  have hchar : ringChar (ZMod p) ≠ 2 := by
    rwa [ZMod.ringChar_zmod_n]
  have heq : nonzeroSquaresFinset (ZMod p) = rootsOfUnityFinset (ZMod p) ((p - 1) / 2) := by
    simpa only [ZMod.card] using nonzeroSquaresFinset_eq_rootsOfUnityFinset_half (F := ZMod p) hchar
  rw [sarkozyConjectureAt_def, heq]

/-- For every prime `p`, `FiniteField.SarkozyConjectureAt p` is equivalent to the nonexistence of
finite subsets `A, B ⊆ ZMod p` with `2 ≤ A.card`, `2 ≤ B.card`, and
`A + B = Finset.univ.filter fun z ↦ quadraticChar (ZMod p) z = 1`. -/
theorem sarkozyConjectureAt_iff_quadraticChar {p : ℕ} [Fact p.Prime] :
    SarkozyConjectureAt p ↔
      ∀ A B : Finset (ZMod p), 2 ≤ A.card → 2 ≤ B.card →
        A + B ≠ Finset.univ.filter fun z : ZMod p ↦ quadraticChar (ZMod p) z = 1 := by
  have heq :
      nonzeroSquaresFinset (ZMod p) =
        Finset.univ.filter fun z : ZMod p ↦ quadraticChar (ZMod p) z = 1 := by
    ext z
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using
      mem_nonzeroSquaresFinset_iff_quadraticChar_eq_one (F := ZMod p) (z := z)
  rw [sarkozyConjectureAt_iff, heq]

/-- **Sárközy's Conjecture** (open problem): for every prime `p > 3`, the finset
`nonzeroSquaresFinset (ZMod p)` of nonzero quadratic residues in `ZMod p` (equivalently, the
multiplicative subgroup `Z_{(p - 1) / 2}`) admits no nontrivial sumset decomposition `A + B` with
`2 ≤ A.card` and `2 ≤ B.card`. -/
def SarkozyConjecture : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 3 < p → SarkozyConjectureAt p

/-- Definitional unfolding of `FiniteField.SarkozyConjecture`. -/
lemma sarkozyConjecture_def :
    SarkozyConjecture = ∀ (p : ℕ) [Fact p.Prime], 3 < p → SarkozyConjectureAt p :=
  rfl

/-- Characterization of `FiniteField.SarkozyConjecture` via `Finset` sumsets over all primes
`p > 3`. -/
@[simp, grind =]
lemma sarkozyConjecture_iff :
    SarkozyConjecture ↔
      ∀ (p : ℕ) [Fact p.Prime], 3 < p →
        ∀ A B : Finset (ZMod p), 2 ≤ A.card → 2 ≤ B.card →
          A + B ≠ nonzeroSquaresFinset (ZMod p) := by
  simp only [sarkozyConjecture_def, sarkozyConjectureAt_iff]

/-- Characterization of `FiniteField.SarkozyConjecture` via roots-of-unity finsets
`Z_{(p - 1) / 2}(ZMod p)` over all primes `p > 3`. -/
theorem sarkozyConjecture_iff_rootsOfUnity :
    SarkozyConjecture ↔
      ∀ (p : ℕ) [Fact p.Prime], 3 < p →
        ¬ HasNontrivialSumsetDecomp (rootsOfUnityFinset (ZMod p) ((p - 1) / 2)) := by
  rw [sarkozyConjecture_def]
  refine forall₃_congr fun p _ hp ↦ ?_
  exact sarkozyConjectureAt_iff_rootsOfUnity (by omega)

/-- Trivial small-prime base case `p = 2`: `nonzeroSquaresFinset (ZMod 2) = {1}` has cardinality
`1 < 2`, so `SarkozyConjectureAt 2` holds unconditionally. -/
theorem sarkozyConjectureAt_two :
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    SarkozyConjectureAt 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  dsimp only
  rw [sarkozyConjectureAt_def]
  apply not_hasNontrivialSumsetDecomp_of_card_lt_two
  rw [card_nonzeroSquaresFinset_of_char_two (ZMod.ringChar_zmod_n 2)]
  simp

/-- Trivial small-prime base case `p = 3`: `nonzeroSquaresFinset (ZMod 3) = {1}` has cardinality
`1 < 2`, so `SarkozyConjectureAt 3` holds unconditionally. -/
theorem sarkozyConjectureAt_three :
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    SarkozyConjectureAt 3 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  dsimp only
  rw [sarkozyConjectureAt_def]
  apply not_hasNontrivialSumsetDecomp_of_card_lt_two
  have hchar : ringChar (ZMod 3) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; decide
  rw [card_nonzeroSquaresFinset_of_char_ne_two hchar]
  simp

/-- Unconditional base case `p = 5` of Sárközy's conjecture: in `ZMod 5`, `nonzeroSquaresFinset`
has cardinality `2`, while Cauchy–Davenport forces `3 ≤ (A + B).card` whenever `2 ≤ A.card` and
`2 ≤ B.card`. -/
theorem sarkozyConjectureAt_five :
    have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    SarkozyConjectureAt 5 := by
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  dsimp only
  rw [sarkozyConjectureAt_iff]
  intro A B hA hB hAB
  have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
  have hBne : B.Nonempty := Finset.card_pos.mp (by omega)
  have hcd := ZMod.cauchy_davenport Nat.prime_five hAne hBne
  have hchar : ringChar (ZMod 5) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; decide
  have hcard : (nonzeroSquaresFinset (ZMod 5)).card = 2 := by
    rw [card_nonzeroSquaresFinset_of_char_ne_two hchar]
    simp
  rw [hAB, hcard] at hcd
  omega

private lemma zmod_seven_cube_eq_one_iff (z : ZMod 7) :
    z ^ 3 = 1 ↔ z = 1 ∨ z = 2 ∨ z = 4 := by
  revert z
  decide

private lemma zmod_five_pow_four_eq_one_iff (z : ZMod 5) :
    (∃ y ∈ ({0, 2} : Finset (ZMod 5)), ∃ w ∈ ({1, 2} : Finset (ZMod 5)), y + w = z) ↔
      z ^ 4 = 1 := by
  revert z
  decide

private lemma zmod_seven_qr_no_ap {x y z : ZMod 7}
    (hx : x ∈ ({1, 2, 4} : Finset (ZMod 7)))
    (hy : y ∈ ({1, 2, 4} : Finset (ZMod 7)))
    (hz : z ∈ ({1, 2, 4} : Finset (ZMod 7)))
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    x + x ≠ y + z := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy hz
  rcases hx with rfl | rfl | rfl <;>
    rcases hy with rfl | rfl | rfl <;>
    rcases hz with rfl | rfl | rfl <;>
    first | exact (hxy rfl).elim | exact (hxz rfl).elim | exact (hyz rfl).elim | decide

private lemma zmod_seven_qr_sum_balance {s₁ s₂ s₃ s₄ : ZMod 7}
    (hs₁ : s₁ ∈ ({1, 2, 4} : Finset (ZMod 7)))
    (hs₂ : s₂ ∈ ({1, 2, 4} : Finset (ZMod 7)))
    (hs₃ : s₃ ∈ ({1, 2, 4} : Finset (ZMod 7)))
    (hs₄ : s₄ ∈ ({1, 2, 4} : Finset (ZMod 7)))
    (h12 : s₁ ≠ s₂) (h13 : s₁ ≠ s₃) (h42 : s₄ ≠ s₂) (h43 : s₄ ≠ s₃) :
    s₁ + s₄ ≠ s₂ + s₃ := by
  intro hbal
  by_cases h14 : s₁ = s₄
  · by_cases h23 : s₂ = s₃
    · rw [h14, h23] at hbal
      have hsub : (2 : ZMod 7) * (s₄ - s₃) = 0 := by linear_combination hbal
      have h2ne : (2 : ZMod 7) ≠ 0 := by decide
      have : Fact (Nat.Prime 7) := ⟨by decide⟩
      exact h43 (sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_left h2ne))
    · rw [← h14] at hbal
      exact zmod_seven_qr_no_ap hs₁ hs₂ hs₃ h12 h13 h23 hbal
  · have h23 : s₂ = s₃ := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hs₁ hs₂ hs₃ hs₄
      rcases hs₁ with rfl | rfl | rfl <;>
        rcases hs₄ with rfl | rfl | rfl <;>
        rcases hs₂ with rfl | rfl | rfl <;>
        rcases hs₃ with rfl | rfl | rfl <;>
        first
        | rfl
        | exact (h14 rfl).elim
        | exact (h12 rfl).elim
        | exact (h13 rfl).elim
        | exact (h42 rfl).elim
        | exact (h43 rfl).elim
    rw [h23] at hbal
    exact zmod_seven_qr_no_ap hs₃ hs₁ hs₄ h13.symm h43.symm h14 hbal.symm

/-- Unconditional base case `p = 7` of Sárközy's conjecture: in `ZMod 7`, the nonzero squares
coincide with `Z_3 = {1, 2, 4}` of cardinality `3`; Cauchy–Davenport forces `A.card = B.card = 2`
for any nontrivial decomposition, yielding a sum-balance relation `2 * x = y + z` among the three
distinct elements of `{1, 2, 4}`, which has no solution modulo `7`. -/
theorem sarkozyConjectureAt_seven :
    have : Fact (Nat.Prime 7) := ⟨by decide⟩
    SarkozyConjectureAt 7 := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  dsimp only
  rw [sarkozyConjectureAt_iff_rootsOfUnity (by decide), hasNontrivialSumsetDecomp_iff_finset]
  push Not
  intro A B hA hB hAB
  have hqr : rootsOfUnityFinset (ZMod 7) ((7 - 1) / 2) = ({1, 2, 4} : Finset (ZMod 7)) := by
    ext z
    simp only [mem_rootsOfUnityFinset_iff, Finset.mem_insert, Finset.mem_singleton]
    exact zmod_seven_cube_eq_one_iff z
  have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
  have hBne : B.Nonempty := Finset.card_pos.mp (by omega)
  have hcd := ZMod.cauchy_davenport (by decide : Nat.Prime 7) hAne hBne
  have hcard : (A + B).card = 3 := by
    rw [hAB]
    simpa using card_rootsOfUnityFinset_of_dvd (F := ZMod 7) (d := 3) (by simp)
  rw [hcard] at hcd
  have hA2 : A.card = 2 := by omega
  have hB2 : B.card = 2 := by omega
  rcases Finset.card_eq_two.mp hA2 with ⟨a₁, a₂, ha, rfl⟩
  rcases Finset.card_eq_two.mp hB2 with ⟨b₁, b₂, hb, rfl⟩
  have hmem : ∀ a ∈ ({a₁, a₂} : Finset (ZMod 7)), ∀ b ∈ ({b₁, b₂} : Finset (ZMod 7)),
      a + b ∈ ({1, 2, 4} : Finset (ZMod 7)) := fun a ha' b hb' ↦ by
    rw [← hqr, ← hAB]
    exact Finset.add_mem_add ha' hb'
  exact zmod_seven_qr_sum_balance
    (hmem a₁ (by simp) b₁ (by simp))
    (hmem a₁ (by simp) b₂ (by simp))
    (hmem a₂ (by simp) b₁ (by simp))
    (hmem a₂ (by simp) b₂ (by simp))
    (fun h ↦ hb (add_left_cancel h))
    (fun h ↦ ha (add_right_cancel h))
    (fun h ↦ ha (add_right_cancel h).symm)
    (fun h ↦ hb (add_left_cancel h).symm)
    (by ring)

/-- Sharpness witness on `ZMod 5`: the full group of units `Z_4(ZMod 5)` admits the explicit
nontrivial sumset decomposition `{0, 2} + {1, 2} = Z_4(ZMod 5)`, demonstrating why the
nonzero-square condition (exponent `d = (p - 1) / 2` for odd `p`) in Sárközy's conjecture cannot
be replaced by `d = p - 1`. -/
theorem hasNontrivialSumsetDecomp_zmod_five_units :
    have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    HasNontrivialSumsetDecomp (rootsOfUnityFinset (ZMod 5) 4) := by
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  dsimp only
  rw [hasNontrivialSumsetDecomp_iff_finset]
  have h02 : (0 : ZMod 5) ≠ 2 := fun h ↦ by cases h
  have h12 : (1 : ZMod 5) ≠ 2 := fun h ↦ by cases h
  refine ⟨{0, 2}, {1, 2}, by rw [Finset.card_pair h02], by rw [Finset.card_pair h12], ?_⟩
  ext z
  rw [Finset.mem_add, mem_rootsOfUnityFinset_iff]
  exact zmod_five_pow_four_eq_one_iff z

/-- Conditional standard Lean axioms consequence of `FiniteField.SarkozyConjecture`: assuming
  Sárközy's
conjecture, for every prime `p > 3` and all finite subsets `A, B ⊆ ZMod p` with `2 ≤ A.card` and
`2 ≤ B.card`, `(A : Set (ZMod p)) + (B : Set (ZMod p))` is not equal to the set of nonzero squares
in `ZMod p`. -/
theorem not_add_eq_nonzeroSquares_of_sarkozyConjecture (h : SarkozyConjecture)
    {p : ℕ} [Fact p.Prime] (hp : 3 < p) {A B : Finset (ZMod p)}
    (hA : 2 ≤ A.card) (hB : 2 ≤ B.card) :
    (A : Set (ZMod p)) + (B : Set (ZMod p)) ≠ {z : ZMod p | z ≠ 0 ∧ IsSquare z} :=
  sarkozyConjectureAt_iff_isSquare.mp (h p hp) A B hA hB

end SarkozyConjecture

end FiniteField
