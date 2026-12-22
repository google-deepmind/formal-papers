module

public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.InformationTheory.Hamming

/-!
# Deficient Multinomial Coefficients and Multi-Palette Vector Shells

This module develops deficient multinomial coefficients `PaperLib.Nat.deficientMultinomial`
(accounting for an implicit slack part $r - \sum_i k_i$ whenever $\sum_i k_i \le r$ and vanishing
otherwise) and multi-palette vector shells `PaperLib.Finset.multiPaletteVectors` over arbitrary
carriers with zero:

1. **Deficient multinomial coefficients (`PaperLib.Nat.deficientMultinomial`)**: defined as
   $\binom{r}{\sum_i k_i} \cdot \mathrm{multinomial}(\mathrm{univ}, k)$ when $\sum_i k_i \le r$ and
   $0$ otherwise. We establish exact positivity/vanishing characterizations, boundary evaluations at
   $k = 0$, $r = 0$, singletons `Pi.single`, and `[Unique ι]`, equivalence invariance, the bridge to
   `Nat.multinomial` on `Option ι`, factorial clearing and quotient formulas, the Pascal recurrence
   at $r + 1$, monotonicity in $r$, falling-factorial and power upper bounds, and the deficient
   multinomial expansion of $(c + \sum_i x_i)^r$ over arbitrary commutative semirings.
2. **Disjoint nonzero palettes and multi-palette vector shells
   (`PaperLib.Finset.IsDisjointNonzeroPalettes`, `PaperLib.Finset.multiPaletteVectors`)**: over any
   `[Zero α] [DecidableEq α]` (without requiring `[Fintype α]`),
   `PaperLib.Finset.multiPaletteVectors m L k` collects all vectors `v : m → α` whose entries lie
   in `{0} ∪ ⋃ i, L i` with exactly `k i` coordinates in `L i` for each `i`. Under
   `PaperLib.Finset.IsDisjointNonzeroPalettes L`, we prove the Hamming-weight identity
   `hammingNorm v = ∑ i, k i`, coordinate-equivariance, subset projection, single-coordinate
   splitting, pairwise disjointness across distinct multiplicity profiles, the exact cardinality
   formula `PaperLib.Nat.deficientMultinomial (Fintype.card m) k * ∏ i, (L i).card ^ k i`, and
   explicit `[Nontrivial]` positive and negative witnesses on `ℤ`.

All results are proved unconditionally under standard Lean axioms.

## Main definitions

- `PaperLib.Nat.deficientMultinomial`: deficient multinomial coefficient accounting for the
  implicit slack part `r - ∑ i, k i`.
- `PaperLib.Finset.IsDisjointNonzeroPalettes`: predicate asserting that a finite palette family
  omits `0` and is pairwise disjoint.
- `PaperLib.Finset.multiPaletteVectors`: finite shell of vectors over `{0} ∪ ⋃ i, L i` with
  prescribed palette entry counts.

## Main results

- `PaperLib.Nat.deficientMultinomial_def`, `PaperLib.Nat.deficientMultinomial_of_le`,
  `PaperLib.Nat.deficientMultinomial_of_gt`,
  `PaperLib.Nat.deficientMultinomial_eq_choose_mul_multinomial`,
  `PaperLib.Nat.deficientMultinomial_pos_of_le`, `PaperLib.Nat.deficientMultinomial_eq_zero_iff`,
  `PaperLib.Nat.deficientMultinomial_pos_iff`, `PaperLib.Nat.deficientMultinomial_zero_right`,
  `PaperLib.Nat.deficientMultinomial_zero_left`, `PaperLib.Nat.deficientMultinomial_single`,
  `PaperLib.Nat.deficientMultinomial_unique`, `PaperLib.Nat.deficientMultinomial_equiv`,
  `PaperLib.Nat.deficientMultinomial_mul_factorial`,
  `PaperLib.Nat.deficientMultinomial_eq_factorial_div`,
  `PaperLib.Nat.deficientMultinomial_eq_multinomial`, `PaperLib.Nat.deficientMultinomial_succ`,
  `PaperLib.Nat.deficientMultinomial_mono_left`,
  `PaperLib.Nat.deficientMultinomial_le_descFactorial`, `PaperLib.Nat.deficientMultinomial_le_pow`,
  `PaperLib.Nat.sum_deficientMultinomial_mul_prod_pow`,
  `PaperLib.Nat.sum_deficientMultinomial_mul_prod_pow_one`: deficient multinomial API and
  expansion.
- `PaperLib.Finset.isDisjointNonzeroPalettes_def`, `PaperLib.Finset.isDisjointNonzeroPalettes_iff`,
  `PaperLib.Finset.instDecidableIsDisjointNonzeroPalettes`,
  `PaperLib.Finset.IsDisjointNonzeroPalettes.zero_notMem`,
  `PaperLib.Finset.IsDisjointNonzeroPalettes.ne_zero_of_mem`,
  `PaperLib.Finset.IsDisjointNonzeroPalettes.disjoint`,
  `PaperLib.Finset.IsDisjointNonzeroPalettes.eq_of_mem_of_mem`,
  `PaperLib.Finset.IsDisjointNonzeroPalettes.comp_injective`: disjoint nonzero palette predicate
  API.
- `PaperLib.Finset.multiPaletteVectors_def`, `PaperLib.Finset.mem_multiPaletteVectors`,
  `PaperLib.Finset.multiPaletteVectors_zero`,
  `PaperLib.Finset.multiPaletteVectors_eq_empty_of_sum_gt`,
  `PaperLib.Finset.multiPaletteVectors_eq_empty_of_empty_palette`,
  `PaperLib.Finset.hammingNorm_eq_sum_of_mem_multiPaletteVectors`,
  `PaperLib.Finset.disjoint_multiPaletteVectors`, `PaperLib.Finset.multiPaletteVectors_equiv`,
  `PaperLib.Finset.card_multiPaletteVectors_congr`,
  `PaperLib.Finset.comp_subtype_mem_multiPaletteVectors`,
  `PaperLib.Finset.card_multiPaletteVectors_option`,
  `PaperLib.Finset.card_multiPaletteVectors_split_coord`,
  `PaperLib.Finset.card_multiPaletteVectors`,
  `PaperLib.Finset.exists_isDisjointNonzeroPalettes_and_not_int`: multi-palette vector shell API,
  exact cardinality, and nontrivial palette witnesses.

## References

- L. Comtet (1974), *Advanced Combinatorics*, Springer, `doi:10.1007/978-94-010-2196-8`.
- R. P. Stanley (2011), *Enumerative Combinatorics*, Cambridge University Press,
  `doi:10.1017/cbo9781139058520`.
- J. H. van Lint and R. M. Wilson (2001), *A Course in Combinatorics*, Cambridge University Press,
  `doi:10.1017/cbo9780511987045`.
- C. A. Charalambides (2018), *Enumerative Combinatorics*, Chapman and Hall/CRC,
  `doi:10.1201/9781315273112`.
- M. Aigner (1997), *Combinatorial Theory*, Springer, `doi:10.1007/978-3-642-59101-3`.
-/

public section

open scoped Nat
open Nat (multinomial multinomial_pos multinomial_single multinomial_singleton multinomial_spec)

namespace PaperLib

/-! ### Deficient multinomial coefficients -/

namespace Nat

section DeficientMultinomial

variable {ι : Type*} [Fintype ι]

/-- The deficient multinomial coefficient $\binom{r}{k_1, \dots, k_s, r - \sum_i k_i}$, defined as
`r.choose (∑ i, k i) * Nat.multinomial Finset.univ k` when `∑ i, k i ≤ r` and `0` otherwise. -/
@[expose] def deficientMultinomial (r : ℕ) (k : ι → ℕ) : ℕ :=
  if ∑ i, k i ≤ r then r.choose (∑ i, k i) * multinomial Finset.univ k else 0

/-- Definitional unfolding identity for `PaperLib.Nat.deficientMultinomial`. -/
theorem deficientMultinomial_def (r : ℕ) (k : ι → ℕ) :
    deficientMultinomial r k =
      if ∑ i, k i ≤ r then r.choose (∑ i, k i) * multinomial Finset.univ k else 0 :=
  rfl

/-- Evaluation of `PaperLib.Nat.deficientMultinomial` when `∑ i, k i ≤ r`. -/
theorem deficientMultinomial_of_le {r : ℕ} {k : ι → ℕ} (h : ∑ i, k i ≤ r) :
    deficientMultinomial r k = r.choose (∑ i, k i) * multinomial Finset.univ k := by
  simp [deficientMultinomial_def, h]

/-- Vanishing of `PaperLib.Nat.deficientMultinomial` when `r < ∑ i, k i`. -/
theorem deficientMultinomial_of_gt {r : ℕ} {k : ι → ℕ} (h : r < ∑ i, k i) :
    deficientMultinomial r k = 0 := by
  simp [deficientMultinomial_def, Nat.not_le.mpr h]

/-- Unconditional product representation of `PaperLib.Nat.deficientMultinomial` via `Nat.choose`
and `Nat.multinomial`. -/
theorem deficientMultinomial_eq_choose_mul_multinomial (r : ℕ) (k : ι → ℕ) :
    deficientMultinomial r k = r.choose (∑ i, k i) * multinomial Finset.univ k := by
  rcases le_or_gt (∑ i, k i) r with h | h
  · exact deficientMultinomial_of_le h
  · rw [deficientMultinomial_of_gt h, Nat.choose_eq_zero_of_lt h, Nat.zero_mul]

/-- Positivity of `PaperLib.Nat.deficientMultinomial` whenever `∑ i, k i ≤ r`. -/
theorem deficientMultinomial_pos_of_le {r : ℕ} {k : ι → ℕ} (h : ∑ i, k i ≤ r) :
    0 < deficientMultinomial r k := by
  rw [deficientMultinomial_of_le h]
  exact Nat.mul_pos (Nat.choose_pos h) (multinomial_pos _ _)

/-- `PaperLib.Nat.deficientMultinomial r k` vanishes if and only if `r < ∑ i, k i`. -/
theorem deficientMultinomial_eq_zero_iff {r : ℕ} {k : ι → ℕ} :
    deficientMultinomial r k = 0 ↔ r < ∑ i, k i :=
  ⟨fun h0 ↦ lt_of_not_ge fun hle ↦ (deficientMultinomial_pos_of_le hle).ne' h0,
    deficientMultinomial_of_gt⟩

/-- `PaperLib.Nat.deficientMultinomial r k` is strictly positive if and only if `∑ i, k i ≤ r`. -/
theorem deficientMultinomial_pos_iff {r : ℕ} {k : ι → ℕ} :
    0 < deficientMultinomial r k ↔ ∑ i, k i ≤ r :=
  ⟨fun hpos ↦ not_lt.mp fun hlt ↦ hpos.ne' (deficientMultinomial_of_gt hlt),
    deficientMultinomial_pos_of_le⟩

/-- At the zero multiplicity profile `k = 0`, `PaperLib.Nat.deficientMultinomial r 0 = 1`. -/
@[simp, grind =]
theorem deficientMultinomial_zero_right (r : ℕ) :
    deficientMultinomial r (0 : ι → ℕ) = 1 := by
  rw [deficientMultinomial_eq_choose_mul_multinomial]
  simp [multinomial]

/-- At top index `r = 0`, `PaperLib.Nat.deficientMultinomial 0 k` equals `1` if `∀ i, k i = 0` and
`0` otherwise. -/
@[simp, grind =]
theorem deficientMultinomial_zero_left (k : ι → ℕ) :
    deficientMultinomial 0 k = if ∀ i, k i = 0 then 1 else 0 := by
  split_ifs with hk
  · have hzero : k = 0 := funext hk
    rw [hzero, deficientMultinomial_zero_right]
  · have hpos : 0 < ∑ i, k i := by
      push Not at hk
      obtain ⟨i, hi⟩ := hk
      exact lt_of_lt_of_le (Nat.pos_of_ne_zero hi)
        (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i))
    exact deficientMultinomial_of_gt hpos

/-- Evaluation of `PaperLib.Nat.deficientMultinomial` at a single-coordinate profile `Pi.single i c`
yields the binomial coefficient `r.choose c`. -/
@[simp, grind =]
theorem deficientMultinomial_single [DecidableEq ι] (r : ℕ) (i : ι) (c : ℕ) :
    deficientMultinomial r (Pi.single i c) = r.choose c := by
  rw [deficientMultinomial_eq_choose_mul_multinomial, multinomial_single, mul_one,
    Finset.sum_pi_single']
  simp

/-- Over a `[Unique ι]` index type, `PaperLib.Nat.deficientMultinomial r k` reduces to
`r.choose (k default)`. -/
@[simp, grind =]
theorem deficientMultinomial_unique [Unique ι] (r : ℕ) (k : ι → ℕ) :
    deficientMultinomial r k = r.choose (k default) := by
  rw [deficientMultinomial_eq_choose_mul_multinomial, Fintype.sum_unique, Finset.univ_unique,
    multinomial_singleton, mul_one]

/-- Invariance of `PaperLib.Nat.deficientMultinomial` under reindexing along an equivalence
`ι ≃ κ`. -/
theorem deficientMultinomial_equiv {κ : Type*} [Fintype κ] (e : ι ≃ κ) (r : ℕ) (k : κ → ℕ) :
    deficientMultinomial r (k ∘ e) = deficientMultinomial r k := by
  rw [deficientMultinomial_eq_choose_mul_multinomial,
    deficientMultinomial_eq_choose_mul_multinomial, multinomial, multinomial]
  have hsum : ∑ i : ι, k (e i) = ∑ j : κ, k j := e.sum_comp k
  have hprod : ∏ i : ι, (k (e i))! = ∏ j : κ, (k j)! := e.prod_comp fun j ↦ (k j)!
  simp only [Function.comp_apply, hsum, hprod]

/-- Factorial clearing identity for `PaperLib.Nat.deficientMultinomial` when `∑ i, k i ≤ r`. -/
theorem deficientMultinomial_mul_factorial {r : ℕ} {k : ι → ℕ} (h : ∑ i, k i ≤ r) :
    deficientMultinomial r k * (r - ∑ i, k i)! * ∏ i, (k i)! = r ! := by
  rw [deficientMultinomial_of_le h]
  have hmult : (∏ i, (k i)!) * multinomial Finset.univ k = (∑ i, k i)! :=
    multinomial_spec Finset.univ k
  calc
    r.choose (∑ i, k i) * multinomial Finset.univ k * (r - ∑ i, k i)! * ∏ i, (k i)!
        = r.choose (∑ i, k i) * ((∏ i, (k i)!) * multinomial Finset.univ k) *
            (r - ∑ i, k i)! := by ring
    _ = r.choose (∑ i, k i) * (∑ i, k i)! * (r - ∑ i, k i)! := by rw [hmult]
    _ = r ! := Nat.choose_mul_factorial_mul_factorial h

/-- Factorial quotient formula for `PaperLib.Nat.deficientMultinomial` when `∑ i, k i ≤ r`. -/
theorem deficientMultinomial_eq_factorial_div {r : ℕ} {k : ι → ℕ} (h : ∑ i, k i ≤ r) :
    deficientMultinomial r k = r ! / ((r - ∑ i, k i)! * ∏ i, (k i)!) := by
  have hpos : 0 < (r - ∑ i, k i)! * ∏ i, (k i)! :=
    Nat.mul_pos (Nat.factorial_pos _) (Finset.prod_pos fun _ _ ↦ Nat.factorial_pos _)
  rw [← deficientMultinomial_mul_factorial h, mul_assoc, Nat.mul_div_cancel _ hpos]

/-- Bridge from `PaperLib.Nat.deficientMultinomial` to Mathlib's `Nat.multinomial` over `Option ι`
with the slack entry `r - ∑ i, k i` placed at `none`, valid whenever `∑ i, k i ≤ r`. -/
theorem deficientMultinomial_eq_multinomial {r : ℕ} {k : ι → ℕ} (h : ∑ i, k i ≤ r) :
    deficientMultinomial r k = multinomial Finset.univ (Option.elim' (r - ∑ i, k i) k) := by
  rw [deficientMultinomial_eq_factorial_div h, multinomial, Fintype.sum_option, Fintype.prod_option]
  simp only [Option.elim'_none, Option.elim'_some, Nat.sub_add_cancel h]

/-- Pascal recurrence for `PaperLib.Nat.deficientMultinomial` at `r + 1`. -/
theorem deficientMultinomial_succ [DecidableEq ι] (r : ℕ) (k : ι → ℕ) :
    deficientMultinomial (r + 1) k =
      deficientMultinomial r k +
        ∑ i ∈ Finset.univ.filter fun i ↦ 1 ≤ k i,
          deficientMultinomial r (Function.update k i (k i - 1)) := by
  have hsum_upd : ∀ i, 1 ≤ k i →
      ∑ j, Function.update k i (k i - 1) j = (∑ j, k j) - 1 := fun i hi ↦ by
    have h1 : ∑ j, Function.update k i (k i - 1) j + 1 = ∑ j, k j := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
        ← Finset.add_sum_erase _ k (Finset.mem_univ i), Function.update_self]
      have hrest : ∑ j ∈ Finset.univ.erase i, Function.update k i (k i - 1) j =
          ∑ j ∈ Finset.univ.erase i, k j :=
        Finset.sum_congr rfl fun j hj ↦ Function.update_of_ne (Finset.ne_of_mem_erase hj) _ _
      rw [hrest]
      omega
    omega
  rcases lt_or_ge (r + 1) (∑ j, k j) with hgt | hle
  · rw [deficientMultinomial_of_gt hgt, deficientMultinomial_of_gt (by omega)]
    symm
    rw [zero_add]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hki : 1 ≤ k i := (Finset.mem_filter.mp hi).2
    exact deficientMultinomial_of_gt (by rw [hsum_upd i hki]; omega)
  · set S := ∑ j, k j
    have hD_pos : 0 < (r + 1 - S)! * ∏ j, (k j)! :=
      Nat.mul_pos (Nat.factorial_pos _) (Finset.prod_pos fun _ _ ↦ Nat.factorial_pos _)
    refine Nat.eq_of_mul_eq_mul_right hD_pos ?_
    have hlhs : deficientMultinomial (r + 1) k * ((r + 1 - S)! * ∏ j, (k j)!) = (r + 1)! := by
      rw [← mul_assoc]
      exact deficientMultinomial_mul_factorial hle
    have hterm1 : deficientMultinomial r k * ((r + 1 - S)! * ∏ j, (k j)!) =
        (r + 1 - S) * r ! := by
      rcases eq_or_lt_of_le hle with hEq | hLt
      · rw [deficientMultinomial_of_gt (by omega), Nat.zero_mul,
          show r + 1 - S = 0 by omega, Nat.zero_mul]
      · have hle' : S ≤ r := by omega
        have hfac : (r + 1 - S)! = (r + 1 - S) * (r - S)! := by
          rw [show r + 1 - S = (r - S) + 1 by omega, Nat.factorial_succ]
        calc
          deficientMultinomial r k * ((r + 1 - S)! * ∏ j, (k j)!)
              = (r + 1 - S) * (deficientMultinomial r k * (r - S)! * ∏ j, (k j)!) := by
                rw [hfac]; ring
          _ = (r + 1 - S) * r ! := by rw [deficientMultinomial_mul_factorial hle']
    have hterm_i : ∀ i ∈ Finset.univ.filter fun i ↦ 1 ≤ k i,
        deficientMultinomial r (Function.update k i (k i - 1)) *
            ((r + 1 - S)! * ∏ j, (k j)!) = k i * r ! := fun i hi ↦ by
      have hki : 1 ≤ k i := (Finset.mem_filter.mp hi).2
      have hki_le : k i ≤ S :=
        Finset.single_le_sum (f := k) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
      have hs : ∑ j, Function.update k i (k i - 1) j = S - 1 := hsum_upd i hki
      have hle_i : ∑ j, Function.update k i (k i - 1) j ≤ r := by omega
      have hsub_i : r - ∑ j, Function.update k i (k i - 1) j = r + 1 - S := by
        rw [hs]; omega
      have hprod_i : ∏ j, (k j)! = k i * ∏ j, (Function.update k i (k i - 1) j)! := by
        rw [← Finset.mul_prod_erase _ (fun j ↦ (k j)!) (Finset.mem_univ i),
          ← Finset.mul_prod_erase _ (fun j ↦ (Function.update k i (k i - 1) j)!)
            (Finset.mem_univ i),
          Function.update_self]
        have hrest : ∏ j ∈ Finset.univ.erase i, (Function.update k i (k i - 1) j)! =
            ∏ j ∈ Finset.univ.erase i, (k j)! :=
          Finset.prod_congr rfl fun j hj ↦ by
            rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
        have hfac_i : (k i)! = k i * (k i - 1)! := by
          rw [show k i = (k i - 1) + 1 by omega, Nat.factorial_succ, Nat.add_sub_cancel]
        rw [hrest, hfac_i, mul_assoc]
      calc
        deficientMultinomial r (Function.update k i (k i - 1)) * ((r + 1 - S)! * ∏ j, (k j)!)
            = k i * (deficientMultinomial r (Function.update k i (k i - 1)) *
                (r - ∑ j, Function.update k i (k i - 1) j)! *
                ∏ j, (Function.update k i (k i - 1) j)!) := by
              rw [hsub_i, hprod_i]; ring
        _ = k i * r ! := by rw [deficientMultinomial_mul_factorial hle_i]
    have hsum_k : ∑ i ∈ Finset.univ.filter fun i ↦ 1 ≤ k i, k i = S := by
      calc
        ∑ i ∈ Finset.univ.filter fun i ↦ 1 ≤ k i, k i
            = ∑ i : ι, if 1 ≤ k i then k i else 0 := Finset.sum_filter _ _
        _ = ∑ i : ι, k i := Finset.sum_congr rfl fun i _ ↦ by
              split_ifs with h
              · rfl
              · omega
    rw [hlhs, add_mul, hterm1, Finset.sum_mul, Finset.sum_congr rfl hterm_i, ← Finset.sum_mul,
      hsum_k, ← add_mul, Nat.sub_add_cancel hle, Nat.factorial_succ]

/-- Monotonicity of `PaperLib.Nat.deficientMultinomial` in its top argument `r`. -/
theorem deficientMultinomial_mono_left {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) (k : ι → ℕ) :
    deficientMultinomial r₁ k ≤ deficientMultinomial r₂ k := by
  rw [deficientMultinomial_eq_choose_mul_multinomial,
    deficientMultinomial_eq_choose_mul_multinomial]
  exact Nat.mul_le_mul_right _ (Nat.choose_le_choose _ h)

/-- Upper bound for `PaperLib.Nat.deficientMultinomial` by the falling factorial
`r.descFactorial (∑ i, k i)`. -/
theorem deficientMultinomial_le_descFactorial (r : ℕ) (k : ι → ℕ) :
    deficientMultinomial r k ≤ r.descFactorial (∑ i, k i) := by
  rw [deficientMultinomial_eq_choose_mul_multinomial, Nat.descFactorial_eq_factorial_mul_choose,
    mul_comm]
  exact Nat.mul_le_mul_right _ (Nat.div_le_self _ _)

/-- Power upper bound `PaperLib.Nat.deficientMultinomial r k ≤ r ^ (∑ i, k i)`. -/
theorem deficientMultinomial_le_pow (r : ℕ) (k : ι → ℕ) :
    deficientMultinomial r k ≤ r ^ (∑ i, k i) :=
  (deficientMultinomial_le_descFactorial r k).trans (Nat.descFactorial_le_pow r _)

/-- Deficient multinomial expansion over any commutative semiring `R`:
summing `(PaperLib.Nat.deficientMultinomial r k : R) * c ^ (r - ∑ i, k i) * ∏ i, x i ^ k i`
over all multiplicity profiles `k : ι → ℕ` with `∀ i, k i ≤ r` equals `(c + ∑ i, x i) ^ r`. -/
theorem sum_deficientMultinomial_mul_prod_pow {R : Type*} [DecidableEq ι] [CommSemiring R]
    (r : ℕ) (c : R) (x : ι → R) :
    ∑ k ∈ Fintype.piFinset (fun _ : ι ↦ Finset.range (r + 1)),
        (deficientMultinomial r k : R) * c ^ (r - ∑ i, k i) * ∏ i, x i ^ k i =
      (c + ∑ i, x i) ^ r := by
  have hpow := Finset.sum_pow_eq_sum_piAntidiag (Finset.univ : Finset (Option ι))
    (Option.elim' c x) r
  rw [Fintype.sum_option, Option.elim'_none] at hpow
  simp only [Option.elim'_some] at hpow
  rw [hpow]
  have hfilt :
      ∑ k ∈ Fintype.piFinset (fun _ : ι ↦ Finset.range (r + 1)),
          (deficientMultinomial r k : R) * c ^ (r - ∑ i, k i) * ∏ i, x i ^ k i =
        ∑ k ∈ (Fintype.piFinset (fun _ : ι ↦ Finset.range (r + 1))).filter
            (fun k ↦ ∑ i, k i ≤ r),
          (deficientMultinomial r k : R) * c ^ (r - ∑ i, k i) * ∏ i, x i ^ k i := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun k hk_pi hk ↦ ?_
    have hgt : r < ∑ i, k i := by
      simp only [Finset.mem_filter, not_and, not_le] at hk
      exact hk hk_pi
    rw [deficientMultinomial_of_gt hgt, Nat.cast_zero, zero_mul, zero_mul]
  rw [hfilt]
  refine Finset.sum_nbij' (fun k ↦ Option.elim' (r - ∑ i, k i) k) (fun g i ↦ g (some i))
    ?_ ?_ (fun _ _ ↦ rfl) ?_ ?_
  · intro k hk
    have hle : ∑ i, k i ≤ r := (Finset.mem_filter.mp hk).2
    refine Finset.mem_piAntidiag.mpr ⟨?_, fun _ _ ↦ Finset.mem_univ _⟩
    rw [Fintype.sum_option]; simp [Nat.sub_add_cancel hle]
  · intro g hg
    have hsum : g none + ∑ i : ι, g (some i) = r := by
      simpa [Fintype.sum_option] using (Finset.mem_piAntidiag.mp hg).1
    refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_range.mpr ?_,
      by dsimp only; omega⟩
    have hle_i : g (some i) ≤ ∑ j : ι, g (some j) :=
      Finset.single_le_sum (f := fun j ↦ g (some j)) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    omega
  · intro g hg
    have hsum : g none + ∑ i : ι, g (some i) = r := by
      simpa [Fintype.sum_option] using (Finset.mem_piAntidiag.mp hg).1
    funext o; cases o with
    | none => simp only [Option.elim'_none]; omega
    | some _ => rfl
  · intro k hk
    rw [deficientMultinomial_eq_multinomial (Finset.mem_filter.mp hk).2, Fintype.prod_option]
    simp only [Option.elim'_none, Option.elim'_some, mul_assoc]

/-- Specialization of `PaperLib.Nat.sum_deficientMultinomial_mul_prod_pow` at `c = 1`:
summing `(PaperLib.Nat.deficientMultinomial r k : R) * ∏ i, x i ^ k i` over all `k` with
`∀ i, k i ≤ r` equals `(1 + ∑ i, x i) ^ r`. -/
theorem sum_deficientMultinomial_mul_prod_pow_one {R : Type*} [DecidableEq ι] [CommSemiring R]
    (r : ℕ) (x : ι → R) :
    ∑ k ∈ Fintype.piFinset (fun _ : ι ↦ Finset.range (r + 1)),
        (deficientMultinomial r k : R) * ∏ i, x i ^ k i =
      (1 + ∑ i, x i) ^ r := by
  simpa using sum_deficientMultinomial_mul_prod_pow r (1 : R) x

end DeficientMultinomial

end Nat

/-! ### Disjoint nonzero palettes and multi-palette vector shells -/

namespace Finset

section Palettes

variable {ι α : Type*} [Zero α]

/-- A family `L : ι → Finset α` consists of *disjoint nonzero palettes* if `0 ∉ L i` for every `i`
and the sets `L i` are pairwise disjoint. -/
@[expose] def IsDisjointNonzeroPalettes (L : ι → Finset α) : Prop :=
  (∀ i, (0 : α) ∉ L i) ∧ Pairwise fun i j ↦ Disjoint (L i) (L j)

/-- Definitional unfolding of `PaperLib.Finset.IsDisjointNonzeroPalettes`. -/
theorem isDisjointNonzeroPalettes_def (L : ι → Finset α) :
    IsDisjointNonzeroPalettes L =
      ((∀ i, (0 : α) ∉ L i) ∧ Pairwise fun i j ↦ Disjoint (L i) (L j)) :=
  rfl

/-- Logical characterization of `PaperLib.Finset.IsDisjointNonzeroPalettes`. -/
@[grind =]
theorem isDisjointNonzeroPalettes_iff {L : ι → Finset α} :
    IsDisjointNonzeroPalettes L ↔
      (∀ i, (0 : α) ∉ L i) ∧ Pairwise fun i j ↦ Disjoint (L i) (L j) :=
  Iff.rfl

/-- Decidability instance for `PaperLib.Finset.IsDisjointNonzeroPalettes` on finite index types.
-/
instance instDecidableIsDisjointNonzeroPalettes [Fintype ι] [DecidableEq ι]
    [DecidableEq α] (L : ι → Finset α) : Decidable (IsDisjointNonzeroPalettes L) :=
  decidable_of_iff ((∀ i, (0 : α) ∉ L i) ∧ ∀ i j, i ≠ j → Disjoint (L i) (L j)) Iff.rfl

namespace IsDisjointNonzeroPalettes

/-- Every palette in a disjoint nonzero palette family omits `0`. -/
theorem zero_notMem {L : ι → Finset α} (h : IsDisjointNonzeroPalettes L) (i : ι) :
    (0 : α) ∉ L i :=
  h.1 i

/-- Every element of a palette in a disjoint nonzero palette family is nonzero. -/
theorem ne_zero_of_mem {L : ι → Finset α} (h : IsDisjointNonzeroPalettes L) {i : ι} {x : α}
    (hx : x ∈ L i) : x ≠ 0 :=
  fun hx0 ↦ h.zero_notMem i (hx0 ▸ hx)

/-- Distinct palettes in a disjoint nonzero palette family are disjoint. -/
theorem disjoint {L : ι → Finset α} (h : IsDisjointNonzeroPalettes L) {i j : ι} (hij : i ≠ j) :
    Disjoint (L i) (L j) :=
  h.2 hij

/-- An element lying in both `L i` and `L j` of a disjoint nonzero palette family forces `i = j`. -/
theorem eq_of_mem_of_mem {L : ι → Finset α} (h : IsDisjointNonzeroPalettes L) {i j : ι} {x : α}
    (hi : x ∈ L i) (hj : x ∈ L j) : i = j := by
  by_contra hij
  exact Finset.disjoint_left.mp (h.disjoint hij) hi hj

/-- Pulling back a disjoint nonzero palette family along an injection preserves disjointness and
nonvanishing. -/
theorem comp_injective {κ : Type*} {L : ι → Finset α} (h : IsDisjointNonzeroPalettes L)
    {f : κ → ι} (hf : Function.Injective f) : IsDisjointNonzeroPalettes (L ∘ f) :=
  ⟨fun k ↦ h.zero_notMem (f k), fun _ _ hne ↦ h.disjoint (hf.ne hne)⟩

end IsDisjointNonzeroPalettes

end Palettes

section MultiPaletteVectors

/-- The finite set of vectors `v : m → α` whose coordinates all lie in `{0} ∪ ⋃ i, L i` and such
that for every `i : ι`, exactly `k i` coordinates of `v` belong to `L i`. Works over any type `α`
with `[Zero α] [DecidableEq α]` without assuming `[Fintype α]`. -/
@[expose] def multiPaletteVectors (m : Type*) [Fintype m] [DecidableEq m]
    {ι α : Type*} [Fintype ι] [Zero α] [DecidableEq α]
    (L : ι → Finset α) (k : ι → ℕ) : Finset (m → α) :=
  (Fintype.piFinset fun _ : m ↦ insert (0 : α) (Finset.univ.biUnion L)).filter fun v ↦
    ∀ i, (Finset.univ.filter fun a : m ↦ v a ∈ L i).card = k i

variable {m : Type*} [Fintype m] [DecidableEq m]
variable {ι α : Type*} [Fintype ι] [Zero α] [DecidableEq α]

/-- Definitional unfolding of `PaperLib.Finset.multiPaletteVectors`. -/
theorem multiPaletteVectors_def (L : ι → Finset α) (k : ι → ℕ) :
    multiPaletteVectors m L k =
      (Fintype.piFinset fun _ : m ↦ insert (0 : α) (Finset.univ.biUnion L)).filter fun v ↦
        ∀ i, (Finset.univ.filter fun a : m ↦ v a ∈ L i).card = k i :=
  rfl

/-- Membership characterization for `PaperLib.Finset.multiPaletteVectors`. -/
@[simp, grind =]
theorem mem_multiPaletteVectors {L : ι → Finset α} {k : ι → ℕ} {v : m → α} :
    v ∈ multiPaletteVectors m L k ↔
      (∀ a, v a = 0 ∨ ∃ i, v a ∈ L i) ∧
        ∀ i, (Finset.univ.filter fun a : m ↦ v a ∈ L i).card = k i := by
  simp [multiPaletteVectors_def, Fintype.mem_piFinset]

/-- At `k = 0`, if every palette `L i` omits `0`, then `multiPaletteVectors m L 0 = {0}`. -/
theorem multiPaletteVectors_zero {L : ι → Finset α} (h0 : ∀ i, (0 : α) ∉ L i) :
    multiPaletteVectors m L 0 = {0} := by
  ext v
  simp only [mem_multiPaletteVectors, Pi.zero_apply, Finset.card_eq_zero,
    Finset.filter_eq_empty_iff, Finset.mem_singleton]
  refine ⟨fun ⟨hmem, hnone⟩ ↦ funext fun a ↦ (hmem a).elim id fun ⟨i, hi⟩ ↦
    absurd hi (hnone i (Finset.mem_univ a)), ?_⟩
  rintro rfl
  exact ⟨fun _ ↦ Or.inl rfl, fun i _ _ ↦ h0 i⟩

/-- For any vector `v ∈ multiPaletteVectors m L k` over disjoint nonzero palettes `L`, its Hamming
weight `hammingNorm v` equals `∑ i, k i`. -/
theorem hammingNorm_eq_sum_of_mem_multiPaletteVectors {L : ι → Finset α}
    (hL : IsDisjointNonzeroPalettes L) {k : ι → ℕ} {v : m → α}
    (hv : v ∈ multiPaletteVectors m L k) : hammingNorm v = ∑ i, k i := by
  obtain ⟨hmem, hcard⟩ := mem_multiPaletteVectors.mp hv
  have hsupp : (Finset.univ.filter fun a : m ↦ v a ≠ 0) =
      Finset.univ.biUnion fun i : ι ↦ Finset.univ.filter fun a : m ↦ v a ∈ L i := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
    exact ⟨fun hne ↦ (hmem a).resolve_left hne, fun ⟨i, hi⟩ ↦ hL.ne_zero_of_mem hi⟩
  have hdisj : ((Finset.univ : Finset ι) : Set ι).PairwiseDisjoint
      fun i ↦ Finset.univ.filter fun a : m ↦ v a ∈ L i := fun i _ j _ hij ↦
    Finset.disjoint_filter.mpr fun _ _ hi hj ↦ hij (hL.eq_of_mem_of_mem hi hj)
  change (Finset.univ.filter fun a : m ↦ v a ≠ 0).card = ∑ i, k i
  rw [hsupp, Finset.card_biUnion hdisj]
  exact Finset.sum_congr rfl fun i _ ↦ hcard i

/-- Over disjoint nonzero palettes `L`, `multiPaletteVectors m L k` is empty whenever
`Fintype.card m < ∑ i, k i`. -/
theorem multiPaletteVectors_eq_empty_of_sum_gt {L : ι → Finset α}
    (hL : IsDisjointNonzeroPalettes L) {k : ι → ℕ} (hgt : Fintype.card m < ∑ i, k i) :
    multiPaletteVectors m L k = ∅ :=
  Finset.eq_empty_iff_forall_notMem.mpr fun v hv ↦ by
    have hle : hammingNorm v ≤ Fintype.card m := hammingNorm_le_card_fintype
    rw [hammingNorm_eq_sum_of_mem_multiPaletteVectors hL hv] at hle
    omega

/-- If some palette `L i` is empty while `1 ≤ k i`, then `multiPaletteVectors m L k = ∅`. -/
theorem multiPaletteVectors_eq_empty_of_empty_palette {L : ι → Finset α} {k : ι → ℕ}
    {i : ι} (hL : L i = ∅) (hk : 1 ≤ k i) : multiPaletteVectors m L k = ∅ :=
  Finset.eq_empty_iff_forall_notMem.mpr fun _ hv ↦ by
    have hc := (mem_multiPaletteVectors.mp hv).2 i
    simp only [hL, Finset.notMem_empty, Finset.filter_false, Finset.card_empty] at hc
    omega

/-- Shells `multiPaletteVectors m L k₁` and `multiPaletteVectors m L k₂` for distinct multiplicity
profiles `k₁ ≠ k₂` are disjoint. -/
theorem disjoint_multiPaletteVectors (L : ι → Finset α) {k₁ k₂ : ι → ℕ} (hne : k₁ ≠ k₂) :
    Disjoint (multiPaletteVectors m L k₁) (multiPaletteVectors m L k₂) :=
  Finset.disjoint_left.mpr fun _ hv₁ hv₂ ↦ hne <| funext fun i ↦
    ((mem_multiPaletteVectors.mp hv₁).2 i).symm.trans ((mem_multiPaletteVectors.mp hv₂).2 i)

omit [DecidableEq m] in
private lemma card_filter_comp_equiv {m' : Type*} [Fintype m'] (e : m ≃ m')
    (p : m' → Prop) [DecidablePred p] :
    (Finset.univ.filter fun a : m ↦ p (e a)).card = (Finset.univ.filter p).card :=
  Finset.card_nbij' (fun a ↦ e a) (fun a' ↦ e.symm a') (fun _ ha ↦ by simpa using ha)
    (fun _ ha' ↦ by simpa using ha') (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)

/-- Reindexing coordinates along `e : m ≃ m'` maps `multiPaletteVectors m L k` bijectively onto
`multiPaletteVectors m' L k`. -/
theorem multiPaletteVectors_equiv {m' : Type*} [Fintype m'] [DecidableEq m'] (e : m ≃ m')
    (L : ι → Finset α) (k : ι → ℕ) :
    (multiPaletteVectors m L k).map
        (Equiv.piCongrLeft' (fun _ ↦ α) e).toEmbedding =
      multiPaletteVectors m' L k := by
  ext v
  simp only [Finset.mem_map, Equiv.coe_toEmbedding, mem_multiPaletteVectors]
  constructor
  · rintro ⟨w, ⟨hw_mem, hw_card⟩, rfl⟩
    refine ⟨fun a' ↦ hw_mem (e.symm a'), fun i ↦ ?_⟩
    rw [← hw_card i]
    exact card_filter_comp_equiv e.symm (fun a ↦ w a ∈ L i)
  · rintro ⟨hv_mem, hv_card⟩
    refine ⟨v ∘ e, ⟨fun a ↦ hv_mem (e a), fun i ↦ ?_⟩, funext fun a' ↦ by simp⟩
    rw [← hv_card i]
    exact card_filter_comp_equiv e (fun a' ↦ v a' ∈ L i)

/-- Cardinality invariance of `PaperLib.Finset.multiPaletteVectors` under coordinate equivalence
`m ≃ m'`. -/
theorem card_multiPaletteVectors_congr {m' : Type*} [Fintype m'] [DecidableEq m'] (e : m ≃ m')
    (L : ι → Finset α) (k : ι → ℕ) :
    (multiPaletteVectors m L k).card = (multiPaletteVectors m' L k).card := by
  rw [← multiPaletteVectors_equiv e L k, Finset.card_map]

/-- Coordinate restriction: restricting `v ∈ multiPaletteVectors m L k` to any subset `I : Finset m`
yields a vector in `multiPaletteVectors I L k'` for the restricted multiplicity profile `k' ≤ k`. -/
theorem comp_subtype_mem_multiPaletteVectors {L : ι → Finset α} {k : ι → ℕ}
    {v : m → α} (hv : v ∈ multiPaletteVectors m L k) (I : Finset m) :
    ∃ k' : ι → ℕ, k' ≤ k ∧
      (v ∘ Subtype.val : I → α) ∈ multiPaletteVectors I L k' := by
  obtain ⟨hmem, hcard⟩ := mem_multiPaletteVectors.mp hv
  refine ⟨fun i ↦ (I.filter fun a ↦ v a ∈ L i).card, fun i ↦ ?_,
    mem_multiPaletteVectors.mpr ⟨fun a ↦ hmem a.val, fun i ↦ ?_⟩⟩
  · rw [← hcard i]
    exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ I))
  · refine Finset.card_nbij (fun a : I ↦ a.val)
      (fun a ha ↦ Finset.mem_filter.mpr ⟨a.property, (Finset.mem_filter.mp ha).2⟩)
      (fun _ _ _ _ hab ↦ Subtype.ext hab) fun a ha ↦ ?_
    obtain ⟨haI, hav⟩ := Finset.mem_filter.mp ha
    exact ⟨⟨a, haI⟩, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hav⟩), rfl⟩

/-- Single-coordinate splitting recurrence on `Option m`: decomposing `multiPaletteVectors`
according to whether `v none = 0` or `v none ∈ L i` (for some `i` with `1 ≤ k i`). -/
theorem card_multiPaletteVectors_option [DecidableEq ι] {L : ι → Finset α}
    (hL : IsDisjointNonzeroPalettes L) (k : ι → ℕ) :
    (multiPaletteVectors (Option m) L k).card =
      (multiPaletteVectors m L k).card +
        ∑ i ∈ Finset.univ.filter fun i ↦ 1 ≤ k i,
          (L i).card * (multiPaletteVectors m L (Function.update k i (k i - 1))).card := by
  let S₀ : Finset (Option m → α) :=
    (multiPaletteVectors (Option m) L k).filter fun v ↦ v none = 0
  let Si : ι → Finset (Option m → α) := fun i ↦
    (multiPaletteVectors (Option m) L k).filter fun v ↦ v none ∈ L i
  have hpart : multiPaletteVectors (Option m) L k =
      S₀ ∪ (Finset.univ.filter fun i ↦ 1 ≤ k i).biUnion Si := by
    ext v
    simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
      S₀, Si]
    refine ⟨fun hv ↦ ?_, fun h ↦ h.elim And.left fun ⟨_, _, hv, _⟩ ↦ hv⟩
    rcases (mem_multiPaletteVectors.mp hv).1 none with h0 | ⟨i, hi⟩
    · exact Or.inl ⟨hv, h0⟩
    · right
      refine ⟨i, ?_, hv, hi⟩
      have hpos : 0 < (Finset.univ.filter fun a : Option m ↦ v a ∈ L i).card :=
        Finset.card_pos.mpr ⟨none, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
      rwa [(mem_multiPaletteVectors.mp hv).2 i] at hpos
  have hdisj₀ : Disjoint S₀ ((Finset.univ.filter fun i ↦ 1 ≤ k i).biUnion Si) := by
    rw [Finset.disjoint_right]
    intro v hv
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, Si] at hv
    obtain ⟨i, _, _, hi⟩ := hv
    simp only [Finset.mem_filter, S₀, not_and]
    exact fun _ h0 ↦ hL.zero_notMem i (h0 ▸ hi)
  have hdisj_i : ((Finset.univ.filter fun i ↦ 1 ≤ k i) : Set ι).PairwiseDisjoint Si := by
    intro i _ j _ hij
    change Disjoint (Si i) (Si j)
    exact Finset.disjoint_left.mpr fun _ hvi hvj ↦
      hij (hL.eq_of_mem_of_mem (Finset.mem_filter.mp hvi).2 (Finset.mem_filter.mp hvj).2)
  have hopt_card : ∀ (v : Option m → α) (j : ι),
      (Finset.univ.filter fun a : Option m ↦ v a ∈ L j).card =
        (if v none ∈ L j then 1 else 0) +
          (Finset.univ.filter fun a : m ↦ v (some a) ∈ L j).card := fun _ _ ↦ by
    rw [Finset.card_filter, Fintype.sum_option, Finset.card_filter]
  have hopt_elim : ∀ (c : α) (w : m → α) (j : ι),
      (Finset.univ.filter fun a : Option m ↦ Option.elim' c w a ∈ L j).card =
        (if c ∈ L j then 1 else 0) +
          (Finset.univ.filter fun a : m ↦ w a ∈ L j).card := fun c w j ↦
    hopt_card (Option.elim' c w) j
  have hcard₀ : S₀.card = (multiPaletteVectors m L k).card := by
    refine Finset.card_nbij' (fun v a ↦ v (some a)) (fun w ↦ Option.elim' 0 w) ?_ ?_ ?_ ?_
    · intro v hv
      obtain ⟨hv_mem, hv0⟩ := Finset.mem_filter.mp hv
      obtain ⟨hvals, hcnt⟩ := mem_multiPaletteVectors.mp hv_mem
      refine mem_multiPaletteVectors.mpr ⟨fun a ↦ hvals (some a), fun i ↦ ?_⟩
      have hopt := hopt_card v i
      simp only [hv0, hL.zero_notMem i, ↓reduceIte, zero_add] at hopt
      exact hopt.symm.trans (hcnt i)
    · intro w hw
      obtain ⟨hvals, hcnt⟩ := mem_multiPaletteVectors.mp hw
      refine Finset.mem_filter.mpr ⟨mem_multiPaletteVectors.mpr ⟨?_, fun i ↦ ?_⟩, rfl⟩
      · rintro (_ | a); exacts [Or.inl rfl, hvals a]
      · rw [hopt_elim 0 w i, ite_eq_right (hL.zero_notMem i), zero_add]; exact hcnt i
    · intro v hv
      funext o; cases o with
      | none => exact (Finset.mem_filter.mp hv).2.symm
      | some _ => rfl
    · intro _ _; funext _; rfl
  have hcard_i : ∀ i ∈ Finset.univ.filter fun i ↦ 1 ≤ k i,
      (Si i).card = (L i).card *
        (multiPaletteVectors m L (Function.update k i (k i - 1))).card := fun i hi ↦ by
    have hki : 1 ≤ k i := (Finset.mem_filter.mp hi).2
    rw [← Finset.card_product]
    refine Finset.card_nbij' (fun v ↦ (v none, fun a ↦ v (some a)))
      (fun p ↦ Option.elim' p.1 p.2) ?_ ?_ ?_ ?_
    · intro v hv
      obtain ⟨hv_mem, hvn⟩ := Finset.mem_filter.mp hv
      obtain ⟨hvals, hcnt⟩ := mem_multiPaletteVectors.mp hv_mem
      refine Finset.mem_product.mpr ⟨hvn, mem_multiPaletteVectors.mpr ⟨fun a ↦ hvals (some a),
        fun j ↦ ?_⟩⟩
      have hopt := hopt_card v j
      have hcnt_j := hcnt j
      by_cases hji : j = i
      · subst hji; simp only [hvn, ↓reduceIte, Function.update_self] at hopt ⊢; omega
      · have hnot : v none ∉ L j := fun hmem ↦ hji (hL.eq_of_mem_of_mem hmem hvn)
        simp only [hnot, ↓reduceIte, zero_add, Function.update_of_ne hji] at hopt ⊢
        exact hopt.symm.trans hcnt_j
    · intro p hp
      obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
      obtain ⟨hvals, hcnt⟩ := mem_multiPaletteVectors.mp hp2
      refine Finset.mem_filter.mpr ⟨mem_multiPaletteVectors.mpr ⟨?_, fun j ↦ ?_⟩, hp1⟩
      · rintro (_ | a); exacts [Or.inr ⟨i, hp1⟩, hvals a]
      · rw [hopt_elim p.1 p.2 j, hcnt j]
        by_cases hji : j = i
        · subst hji; rw [ite_eq_left hp1, Function.update_self]; omega
        · have hnot : p.1 ∉ L j := fun hmem ↦ hji (hL.eq_of_mem_of_mem hmem hp1)
          rw [ite_eq_right hnot, zero_add, Function.update_of_ne hji]
    · intro _ _; funext o; cases o <;> rfl
    · intro _ _; ext <;> rfl
  rw [hpart, Finset.card_union_of_disjoint hdisj₀, Finset.card_biUnion hdisj_i, hcard₀]
  exact congrArg _ (Finset.sum_congr rfl hcard_i)

/-- Single-coordinate splitting recurrence at any designated coordinate `a₀ : m`. -/
theorem card_multiPaletteVectors_split_coord [DecidableEq ι] {L : ι → Finset α}
    (hL : IsDisjointNonzeroPalettes L) (k : ι → ℕ) (a₀ : m) :
    (multiPaletteVectors m L k).card =
      (multiPaletteVectors {a : m // a ≠ a₀} L k).card +
        ∑ i ∈ Finset.univ.filter fun i ↦ 1 ≤ k i,
          (L i).card *
            (multiPaletteVectors {a : m // a ≠ a₀} L (Function.update k i (k i - 1))).card := by
  rw [← card_multiPaletteVectors_congr (Equiv.optionSubtypeNe a₀) L k]
  exact card_multiPaletteVectors_option hL k

private theorem card_multiPaletteVectors_fin {L : ι → Finset α}
    (hL : IsDisjointNonzeroPalettes L) :
    ∀ (r : ℕ) (k : ι → ℕ),
      (multiPaletteVectors (Fin r) L k).card =
        Nat.deficientMultinomial r k * ∏ i, (L i).card ^ k i
  | 0, k => by
    rw [Nat.deficientMultinomial_zero_left]
    split_ifs with hk
    · have hk0 : k = 0 := funext hk
      subst hk0
      rw [multiPaletteVectors_zero hL.zero_notMem, Finset.card_singleton]; simp
    · push Not at hk
      obtain ⟨i, hi⟩ := hk
      have hgt : Fintype.card (Fin 0) < ∑ j, k j := by
        rw [Fintype.card_fin]
        exact lt_of_lt_of_le (Nat.pos_of_ne_zero hi)
          (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i))
      rw [multiPaletteVectors_eq_empty_of_sum_gt hL hgt, Finset.card_empty, Nat.zero_mul]
  | r + 1, k => by
    classical
    rw [card_multiPaletteVectors_congr (finSuccEquiv' (0 : Fin (r + 1))) L k,
      card_multiPaletteVectors_option hL k, card_multiPaletteVectors_fin hL r k]
    have hterm : ∀ i ∈ Finset.univ.filter fun i ↦ 1 ≤ k i,
        (L i).card * (multiPaletteVectors (Fin r) L (Function.update k i (k i - 1))).card =
          Nat.deficientMultinomial r (Function.update k i (k i - 1)) *
            ∏ j, (L j).card ^ k j := fun i hi ↦ by
      have hki : 1 ≤ k i := (Finset.mem_filter.mp hi).2
      rw [card_multiPaletteVectors_fin hL r (Function.update k i (k i - 1))]
      have hprod : (L i).card * ∏ j, (L j).card ^ Function.update k i (k i - 1) j =
          ∏ j, (L j).card ^ k j := by
        rw [← Finset.mul_prod_erase _ (fun j ↦ (L j).card ^ Function.update k i (k i - 1) j)
            (Finset.mem_univ i),
          ← Finset.mul_prod_erase _ (fun j ↦ (L j).card ^ k j) (Finset.mem_univ i),
          Function.update_self]
        have hrest :
            ∏ j ∈ Finset.univ.erase i, (L j).card ^ Function.update k i (k i - 1) j =
              ∏ j ∈ Finset.univ.erase i, (L j).card ^ k j :=
          Finset.prod_congr rfl fun j hj ↦ by
            rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
        rw [hrest, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel hki]
      rw [mul_left_comm, hprod]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, ← add_mul, Nat.deficientMultinomial_succ]

/-- Exact cardinality formula for `PaperLib.Finset.multiPaletteVectors`: for any disjoint nonzero
palette family `L : ι → Finset α` and multiplicity profile `k : ι → ℕ`, the number of vectors in
`multiPaletteVectors m L k` equals
`PaperLib.Nat.deficientMultinomial (Fintype.card m) k * ∏ i, (L i).card ^ k i`. -/
theorem card_multiPaletteVectors {L : ι → Finset α} (hL : IsDisjointNonzeroPalettes L)
    (k : ι → ℕ) :
    (multiPaletteVectors m L k).card =
      Nat.deficientMultinomial (Fintype.card m) k * ∏ i, (L i).card ^ k i := by
  classical
  rw [card_multiPaletteVectors_congr (Fintype.equivFin m) L k]
  exact card_multiPaletteVectors_fin hL (Fintype.card m) k

end MultiPaletteVectors

section Witnesses

/-- Nontrivial positive and negative witnesses for `PaperLib.Finset.IsDisjointNonzeroPalettes` over
`ℤ`: `![{1, 2}, {-1}]` is a disjoint nonzero palette family, whereas `![{0, 1}, {2}]` fails
nonvanishing and `![{1, 2}, {2, 3}]` fails pairwise disjointness. -/
theorem exists_isDisjointNonzeroPalettes_and_not_int :
    (∃ L : Fin 2 → Finset ℤ, IsDisjointNonzeroPalettes L) ∧
      (∃ L : Fin 2 → Finset ℤ, ¬ IsDisjointNonzeroPalettes L) ∧
      (∃ L : Fin 2 → Finset ℤ, (∀ i, (0 : ℤ) ∉ L i) ∧ ¬ IsDisjointNonzeroPalettes L) := by
  refine ⟨⟨![({1, 2} : Finset ℤ), ({-1} : Finset ℤ)], ?_⟩,
    ⟨![({0, 1} : Finset ℤ), ({2} : Finset ℤ)], ?_⟩,
    ⟨![({1, 2} : Finset ℤ), ({2, 3} : Finset ℤ)], ?_, ?_⟩⟩
  · decide
  · decide
  · decide
  · decide

private theorem card_multiPaletteVectors_int_witness :
    let L : Fin 2 → Finset ℤ := ![({1, 2} : Finset ℤ), ({-1} : Finset ℤ)]
    let k : Fin 2 → ℕ := ![1, 1]
    IsDisjointNonzeroPalettes L ∧
      (![1, -1, 0] : Fin 3 → ℤ) ∈ multiPaletteVectors (Fin 3) L k ∧
      (multiPaletteVectors (Fin 3) L k).card = 12 := by
  dsimp only
  have hL : IsDisjointNonzeroPalettes (![({1, 2} : Finset ℤ), ({-1} : Finset ℤ)]) := by decide
  refine ⟨hL, ?_, ?_⟩
  · rw [mem_multiPaletteVectors]
    decide
  · rw [card_multiPaletteVectors hL]
    decide

end Witnesses

end Finset

end PaperLib
