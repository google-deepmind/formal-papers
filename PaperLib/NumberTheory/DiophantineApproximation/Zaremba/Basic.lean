module

public import PaperLib.Algebra.ContinuedFractions.Folding
public import Mathlib.Data.Nat.Prime.Defs

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Zaremba's Conjecture, Small-Denominator Optimality, and Niederreiter's Prime-Power Bounds

Develops the standard Lean axioms continued-fraction infrastructure for Zaremba's 1972 conjecture on
bounded
partial quotients of reduced rational numbers `a / q`, establishes exact small-denominator
optimality refuting bounds `k ≤ 4` globally and `k ≤ 1` for primes, and proves Niederreiter's
1986 unconditional Zaremba bounds for all powers of `2`, `3`, and `5` via the van der
Poorten–Shallit folding invariant `GenContFract.IsFoldableTail`.

## Main declarations

- **Maximum partial quotient (`Rat`)**:
  `Rat.maxPartialQuotient`, `Rat.maxPartialQuotient_def`, `Rat.maxPartialQuotient_int`,
  `Rat.maxPartialQuotient_nat`, `Rat.maxPartialQuotient_zero`, `Rat.maxPartialQuotient_one`,
  `Rat.maxPartialQuotient_of_regularCF_eq`, `Rat.maxPartialQuotient_le_iff`,
  `Rat.le_maxPartialQuotient_of_mem_tail`, `Rat.maxPartialQuotient_eq_zero_iff`,
  `Rat.two_le_maxPartialQuotient_of_floor_ne`, `Rat.two_le_maxPartialQuotient_div`,
  `Rat.maxPartialQuotient_le_iff_of_partDens`, `Rat.maxPartialQuotient_le_of_isFoldableTail`,
  `Rat.maxPartialQuotient_one_div`, `Rat.maxPartialQuotient_sub_one_div`,
  `Rat.maxPartialQuotient_one_sub_le_succ`, `Rat.maxPartialQuotient_sub_div_le_succ`,
  `Rat.isFoldableTail_of_two_mul_lt`, `Rat.isFoldableTail_min_sub_of_coprime`,
  `Rat.eq_continuant_of_evalCF_eq_div`, `Rat.eq_fib_of_evalCF_ones`, `Nat.fib_ne_four`.
- **Canonical open conjectures & small-denominator optimality (`Nat`)**:
  `Nat.ZarembaConjectureAt`, `Nat.zarembaConjectureAt_def`, `Nat.ZarembaConjecture`,
  `Nat.zarembaConjecture_def`, `Nat.HensleyPrimeZarembaConjectureAt`,
  `Nat.hensleyPrimeZarembaConjectureAt_def`, `Nat.ZarembaConjectureAt.mono`,
  `Nat.ZarembaConjectureAt.zarembaConjecture`,
  `Nat.ZarembaConjectureAt.hensleyPrimeZarembaConjectureAt`,
  `Nat.three_le_maxPartialQuotient_of_coprime_four`,
  `Nat.three_le_maxPartialQuotient_of_coprime_nine`,
  `Nat.five_le_maxPartialQuotient_of_coprime_six`,
  `Nat.five_le_maxPartialQuotient_of_coprime_fiftyFour`,
  `Nat.not_zarembaConjectureAt_of_le_four`, `Nat.five_le_of_zarembaConjectureAt`,
  `Nat.not_hensleyPrimeZarembaConjectureAt_of_le_one`.
- **Niederreiter's prime-power Zaremba theorem (`Nat`)**:
  `Nat.exists_coprime_pow_isFoldableTail`,
  `Nat.exists_coprime_two_pow_maxPartialQuotient_le_three`,
  `Nat.exists_coprime_three_pow_maxPartialQuotient_le_three`,
  `Nat.exists_coprime_five_pow_maxPartialQuotient_le_four`.

## References

* Nikita Shulga, *Radical bound for Zaremba's conjecture*, arXiv:2310.09801 (2023) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

/-! ### 1. Maximum Partial Quotient of a Rational Number -/

namespace Rat

/-- Maximum partial denominator in the canonical Euclidean regular continued-fraction expansion
`GenContFract.regularCF q = ⌊q⌋ :: [a₁, …, aᵣ]` (`0` when `q ∈ ℤ`). -/
def maxPartialQuotient (q : ℚ) : ℕ :=
  (((GenContFract.regularCF q).tail).map Int.toNat).foldr max 0

/-- Defining formula for `Rat.maxPartialQuotient`. -/
theorem maxPartialQuotient_def (q : ℚ) :
    maxPartialQuotient q = (((GenContFract.regularCF q).tail).map Int.toNat).foldr max 0 :=
  rfl

/-- Every integer `(n : ℚ)` has `maxPartialQuotient` equal to `0`. -/
@[simp, grind =]
theorem maxPartialQuotient_int (n : ℤ) : maxPartialQuotient (n : ℚ) = 0 := by
  rw [maxPartialQuotient_def, GenContFract.regularCF_int]; rfl

/-- Every natural number `(n : ℚ)` has `maxPartialQuotient` equal to `0`. -/
@[simp, grind =]
theorem maxPartialQuotient_nat (n : ℕ) : maxPartialQuotient (n : ℚ) = 0 := by
  exact_mod_cast maxPartialQuotient_int n

/-- `0 : ℚ` has `maxPartialQuotient` equal to `0`. -/
@[simp, grind =]
theorem maxPartialQuotient_zero : maxPartialQuotient 0 = 0 := by
  simpa using maxPartialQuotient_int 0

/-- `1 : ℚ` has `maxPartialQuotient` equal to `0`. -/
@[simp, grind =]
theorem maxPartialQuotient_one : maxPartialQuotient 1 = 0 := by
  simpa using maxPartialQuotient_int 1

/-- Formula for `maxPartialQuotient q` given `GenContFract.regularCF q = a :: t`. -/
theorem maxPartialQuotient_of_regularCF_eq {q : ℚ} {a : ℤ} {t : List ℤ}
    (h : GenContFract.regularCF q = a :: t) :
    maxPartialQuotient q = (t.map Int.toNat).foldr max 0 := by
  rw [maxPartialQuotient_def, h, List.tail_cons]

private lemma foldr_max_zero_le_iff {l : List ℕ} {M : ℕ} :
    l.foldr max 0 ≤ M ↔ ∀ y ∈ l, y ≤ M := by
  induction l with
  | nil => simp
  | cons a t ih => simp [Nat.max_le, ih]

/-- `maxPartialQuotient q ≤ M` if and only if every tail partial quotient of
`GenContFract.regularCF q` is at most `M`. -/
@[grind =]
theorem maxPartialQuotient_le_iff {q : ℚ} {M : ℕ} :
    maxPartialQuotient q ≤ M ↔ ∀ x ∈ (GenContFract.regularCF q).tail, x ≤ (M : ℤ) := by
  rw [maxPartialQuotient_def, foldr_max_zero_le_iff]
  simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, Int.toNat_le]

/-- Every entry in `(GenContFract.regularCF q).tail` is bounded by `maxPartialQuotient q`. -/
theorem le_maxPartialQuotient_of_mem_tail {q : ℚ} {x : ℤ}
    (hx : x ∈ (GenContFract.regularCF q).tail) : x ≤ (maxPartialQuotient q : ℤ) :=
  maxPartialQuotient_le_iff.mp le_rfl x hx

/-- `maxPartialQuotient q = 0` if and only if `q` is an integer (`(⌊q⌋ : ℚ) = q`). -/
theorem maxPartialQuotient_eq_zero_iff {q : ℚ} :
    maxPartialQuotient q = 0 ↔ (⌊q⌋ : ℚ) = q := by
  rw [← Nat.le_zero, maxPartialQuotient_le_iff, ← GenContFract.regularCF_tail_eq_nil_iff]
  have hreg := (GenContFract.isRegularCF_def _).mp (GenContFract.isRegularCF_regularCF q)
  refine ⟨fun hle ↦ ?_, fun hnil ↦ by simp [hnil]⟩
  cases htail : (GenContFract.regularCF q).tail with
  | nil => rfl
  | cons a u =>
    have hpos := hreg.2.1 a (by simp [htail])
    have hnonpos := hle a (by simp [htail])
    omega

/-- Every non-integral rational `q` satisfies `2 ≤ maxPartialQuotient q`. -/
theorem two_le_maxPartialQuotient_of_floor_ne {q : ℚ} (hq : (⌊q⌋ : ℚ) ≠ q) :
    2 ≤ maxPartialQuotient q := by
  have hne : (GenContFract.regularCF q).tail ≠ [] :=
    mt GenContFract.regularCF_tail_eq_nil_iff.mp hq
  have hreg := (GenContFract.isRegularCF_def _).mp (GenContFract.isRegularCF_regularCF q)
  have hlast_ge : 2 ≤ (GenContFract.regularCF q).tail.getLast hne := hreg.2.2 hne
  have hlast_le : (GenContFract.regularCF q).tail.getLast hne ≤ (maxPartialQuotient q : ℤ) :=
    le_maxPartialQuotient_of_mem_tail (List.getLast_mem hne)
  omega

/-- Every proper positive fraction `a / q` (`1 ≤ a < q`) satisfies
`2 ≤ maxPartialQuotient (a / q)`. -/
theorem two_le_maxPartialQuotient_div {a q : ℕ} (ha : 1 ≤ a) (haq : a < q) :
    2 ≤ maxPartialQuotient ((a : ℚ) / q) :=
  two_le_maxPartialQuotient_of_floor_ne
    (mt GenContFract.regularCF_tail_eq_nil_iff.mpr (GenContFract.regularCF_div_tail_ne_nil ha haq))

/-- Exact representation-independent bridge between `Rat.maxPartialQuotient` and the partial
denominators `(GenContFract.of q).partDens` in `Mathlib`. -/
theorem maxPartialQuotient_le_iff_of_partDens {q : ℚ} {M : ℕ} :
    maxPartialQuotient q ≤ M ↔
      ∀ (k : ℕ) (b : ℚ), (GenContFract.of q).partDens.get? k = some b → b ≤ (M : ℚ) := by
  rw [maxPartialQuotient_le_iff]
  constructor
  · intro hM k b hk
    rw [GenContFract.of_partDens_get?_eq_regularCF_tail, Option.map_eq_some_iff] at hk
    obtain ⟨x, hx, rfl⟩ := hk
    exact_mod_cast hM x (List.mem_of_getElem? hx)
  · intro hM x hx
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
    have hget : (GenContFract.of q).partDens.get? k =
        some (((GenContFract.regularCF q).tail[k] : ℤ) : ℚ) := by
      rw [GenContFract.of_partDens_get?_eq_regularCF_tail, List.getElem?_eq_getElem hk]
      rfl
    exact_mod_cast hM k _ hget

/-- If `(GenContFract.regularCF q).tail` is `(E, M)`-foldable, then `maxPartialQuotient q ≤ M`. -/
theorem maxPartialQuotient_le_of_isFoldableTail {E M : ℕ} {q : ℚ}
    (h : GenContFract.IsFoldableTail E M (GenContFract.regularCF q).tail) :
    maxPartialQuotient q ≤ M := by
  rw [maxPartialQuotient_le_iff]
  have hdef := (GenContFract.isFoldableTail_def E M _).mp h
  exact fun x hx ↦ (hdef.2.1 x hx).2

/-- Exact maximum partial quotient of `1 / q` for `2 ≤ q`. -/
theorem maxPartialQuotient_one_div {q : ℕ} (hq : 2 ≤ q) :
    maxPartialQuotient ((1 : ℚ) / q) = q := by
  rw [maxPartialQuotient_of_regularCF_eq (GenContFract.regularCF_one_div hq)]
  simp

/-- Exact maximum partial quotient of `(q - 1) / q` for `3 ≤ q`. -/
theorem maxPartialQuotient_sub_one_div {q : ℕ} (hq : 3 ≤ q) :
    maxPartialQuotient (((q - 1 : ℕ) : ℚ) / q) = q - 1 := by
  rw [maxPartialQuotient_of_regularCF_eq (GenContFract.regularCF_sub_one_div hq)]
  simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil]
  omega

/-- Unit-interval complement bound: for `0 < r < 1` in `ℚ`,
`maxPartialQuotient (1 - r) ≤ maxPartialQuotient r + 1`. -/
theorem maxPartialQuotient_one_sub_le_succ {r : ℚ} (hr0 : 0 < r) (hr1 : r < 1) :
    maxPartialQuotient (1 - r) ≤ maxPartialQuotient r + 1 := by
  have hfl : ⌊r⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨hr0.le, hr1⟩
  have hne_fl : (⌊r⌋ : ℚ) ≠ r := by rw [hfl, Int.cast_zero]; exact hr0.ne
  have ht_ne : (GenContFract.regularCF r).tail ≠ [] :=
    mt GenContFract.regularCF_tail_eq_nil_iff.mp hne_fl
  have hrc : GenContFract.regularCF r = 0 :: (GenContFract.regularCF r).tail := by
    rw [GenContFract.regularCF_def, hfl]; simp [hr0.ne']
  have hreg : GenContFract.IsRegularCF (0 :: (GenContFract.regularCF r).tail) :=
    hrc ▸ GenContFract.isRegularCF_regularCF r
  obtain ⟨hpos, hlast⟩ := GenContFract.isRegularCF_cons_iff.mp hreg
  have hev : GenContFract.evalCF
      ((0 :: (GenContFract.regularCF r).tail).map (Int.cast : ℤ → ℚ)) = r :=
    hrc ▸ GenContFract.evalCF_regularCF r
  cases ht : (GenContFract.regularCF r).tail with
  | nil => exact absurd ht ht_ne
  | cons d rest =>
    have hd_pos : 1 ≤ d := hpos d (by simp [ht])
    have hrest_pos : ∀ x ∈ rest, 0 < x := fun x hx ↦ hpos x (by simp [ht, hx])
    rcases eq_or_lt_of_le hd_pos with rfl | hd2
    · cases hrest_eq : rest with
      | nil =>
        have h2 := hlast (by simp [ht, hrest_eq])
        simp [ht, hrest_eq] at h2
      | cons b u =>
        have hb : 1 ≤ b := hrest_pos b (by simp [hrest_eq])
        have hu : ∀ x ∈ u, 0 < x := fun x hx ↦ hrest_pos x (by simp [hrest_eq, hx])
        have hu_last : ∀ hu_ne : u ≠ [], 2 ≤ u.getLast hu_ne := fun hu_ne ↦ by
          have h2 := hlast (by simp [ht, hrest_eq])
          simpa [ht, hrest_eq, List.getLast_cons hu_ne] using h2
        have hcomp := GenContFract.regularCF_one_sub_evalCF hb hu hu_last
        rw [← hrest_eq, ← ht, hev] at hcomp
        rw [maxPartialQuotient_le_iff]
        intro x hx
        have htail1 : (GenContFract.regularCF (1 - r)).tail = (b + 1) :: u := by
          simpa using congrArg List.tail hcomp
        rw [htail1] at hx
        rcases List.mem_cons.mp hx with rfl | hxu
        · have hb_le := le_maxPartialQuotient_of_mem_tail (q := r)
            (by simp [ht, hrest_eq] : b ∈ (GenContFract.regularCF r).tail)
          omega
        · have hx_le := le_maxPartialQuotient_of_mem_tail (q := r)
            (by simp [ht, hrest_eq, hxu] : x ∈ (GenContFract.regularCF r).tail)
          omega
    · by_cases hhalf : rest = [] ∧ d = 2
      · obtain ⟨rfl, rfl⟩ := hhalf
        have hr_eq : r = 1 / 2 := by
          rw [← hev, ht]
          simp [GenContFract.evalCF_cons_cons, GenContFract.evalCF_singleton]
        have h1mr : 1 - r = r := by linarith
        rw [h1mr]
        exact Nat.le_succ _
      · have hreg' : GenContFract.IsRegularCF (0 :: 1 :: (d - 1) :: rest) := by
          rw [GenContFract.isRegularCF_cons_iff]
          refine ⟨fun x hx ↦ ?_, ?_⟩
          · simp only [List.mem_cons] at hx
            rcases hx with rfl | rfl | hxr
            · omega
            · omega
            · exact hrest_pos x hxr
          · cases rest with
            | nil =>
              intro _
              have hd3 : 3 ≤ d := by simp at hhalf; omega
              simp; omega
            | cons c v =>
              intro _
              have h2 := hlast (by simp [ht])
              simpa [ht] using h2
        have hev' : GenContFract.evalCF
            ((0 :: 1 :: (d - 1) :: rest).map (Int.cast : ℤ → ℚ)) = 1 - r := by
          have hadd := GenContFract.evalCF_zero_cons_add_one
            (hb := (by omega : 1 ≤ d - 1)) hrest_pos
          rw [sub_add_cancel, ← ht, hev] at hadd
          linarith
        have hrc' : GenContFract.regularCF (1 - r) = 0 :: 1 :: (d - 1) :: rest :=
          GenContFract.regularCF_eq_iff.mpr ⟨hreg', hev'⟩
        rw [maxPartialQuotient_le_iff]
        have hM2 : 2 ≤ maxPartialQuotient r := two_le_maxPartialQuotient_of_floor_ne hne_fl
        have hd_le : d ≤ (maxPartialQuotient r : ℤ) :=
          le_maxPartialQuotient_of_mem_tail (by simp [ht])
        intro x hx
        have htail1 : (GenContFract.regularCF (1 - r)).tail = 1 :: (d - 1) :: rest := by
          simpa using congrArg List.tail hrc'
        rw [htail1] at hx
        simp only [List.mem_cons] at hx
        rcases hx with rfl | rfl | hxr
        · omega
        · omega
        · have hx_le := le_maxPartialQuotient_of_mem_tail (q := r) (x := x) (by simp [ht, hxr])
          omega

/-- Complement bound on `(q - a) / q`: for `1 ≤ a < q`,
`maxPartialQuotient ((q - a) / q) ≤ maxPartialQuotient (a / q) + 1`. -/
theorem maxPartialQuotient_sub_div_le_succ {a q : ℕ} (ha : 1 ≤ a) (haq : a < q) :
    maxPartialQuotient (((q - a : ℕ) : ℚ) / q) ≤ maxPartialQuotient ((a : ℚ) / q) + 1 := by
  have hq0 : (0 : ℚ) < q := Nat.cast_pos.mpr (by omega)
  have ha0 : (0 : ℚ) < a := Nat.cast_pos.mpr (by omega)
  have heq : (((q - a : ℕ) : ℚ) / q) = 1 - (a : ℚ) / q := by
    rw [Nat.cast_sub haq.le]; field_simp
  rw [heq]
  exact maxPartialQuotient_one_sub_le_succ (div_pos ha0 hq0)
    ((div_lt_one hq0).mpr (by exact_mod_cast haq))

/-- Every reduced rational `a / q` with `2 ≤ a` and `2 * a < q` already has an `(M, M)`-foldable
regular continued-fraction tail for `M = maxPartialQuotient (a / q)`. -/
theorem isFoldableTail_of_two_mul_lt {a q : ℕ} (ha : 2 ≤ a) (haq : 2 * a < q)
    (hcop : a.Coprime q) :
    GenContFract.IsFoldableTail
      (maxPartialQuotient ((a : ℚ) / q)) (maxPartialQuotient ((a : ℚ) / q))
      (GenContFract.regularCF ((a : ℚ) / q)).tail := by
  set r : ℚ := (a : ℚ) / q
  set t := (GenContFract.regularCF r).tail
  set M := maxPartialQuotient r
  have ha1 : 1 ≤ a := by omega
  have halt : a < q := by omega
  have ht_ne : t ≠ [] := GenContFract.regularCF_div_tail_ne_nil ha1 halt
  have ht_ne1 : t.length ≠ 1 := by
    change (GenContFract.regularCF ((a : ℚ) / q)).tail.length ≠ 1
    rw [ne_eq, GenContFract.regularCF_div_tail_length_eq_one_iff ha1 halt hcop]; omega
  have ht_len2 : 2 ≤ t.length := by
    have hpos_len := List.length_pos_iff.mpr ht_ne; omega
  have hrc : GenContFract.regularCF r = 0 :: t := GenContFract.regularCF_div_eq_zero_cons ha1 halt
  have hreg : GenContFract.IsRegularCF (0 :: t) := hrc ▸ GenContFract.isRegularCF_regularCF r
  obtain ⟨hpos, hlast⟩ := GenContFract.isRegularCF_cons_iff.mp hreg
  have hhead2 : ∀ hne : t ≠ [], 2 ≤ t.head hne := by
    cases hteq : t with
    | nil => intro hne; exact absurd rfl hne
    | cons d u =>
      intro _
      simp only [List.head_cons]
      have hd1 : 1 ≤ d := hpos d (by simp [hteq])
      by_contra hlt2
      have hd_eq1 : d = 1 := by omega
      subst hd_eq1
      have hu_ne : u ≠ [] := by
        intro hunil; rw [hteq, hunil] at ht_len2; simp at ht_len2
      have hu_pos : ∀ x ∈ u, 0 < x := fun x hx ↦ hpos x (by simp [hteq, hx])
      have hy_gt1 : (1 : ℚ) < GenContFract.evalCF (u.map (Int.cast : ℤ → ℚ)) := by
        cases hueq : u with
        | nil => exact absurd hueq hu_ne
        | cons c v =>
          cases v with
          | nil =>
            have hc2 : 2 ≤ c := by simpa [hteq, hueq] using hlast ht_ne
            simpa using (by exact_mod_cast hc2 : (1 : ℚ) < c)
          | cons e w =>
            have hc1 : (1 : ℚ) ≤ c := by exact_mod_cast hu_pos c (by simp [hueq])
            have hew_pos : 0 < GenContFract.evalCF ((e :: w).map (Int.cast : ℤ → ℚ)) :=
              GenContFract.evalCF_pos_of_pos (List.cons_ne_nil e w)
                (fun x hx ↦ hu_pos x (by simp [hueq, hx]))
            simp only [List.map_cons, GenContFract.evalCF_cons_cons]
            rw [← List.map_cons]
            linarith [inv_pos.mpr hew_pos]
      have hev : GenContFract.evalCF ((0 :: 1 :: u).map (Int.cast : ℤ → ℚ)) = r := by
        rw [← hteq, ← hrc, GenContFract.evalCF_regularCF]
      set y := GenContFract.evalCF (u.map (Int.cast : ℤ → ℚ))
      have hy_inv_lt : y⁻¹ < 1 := (inv_lt_one₀ (by linarith)).mpr hy_gt1
      have hr_eq : r = (1 + y⁻¹)⁻¹ := by
        rw [← hev]
        cases hueq2 : u with
        | nil => exact absurd hueq2 hu_ne
        | cons c v =>
          dsimp [y]
          rw [hueq2]
          simp only [List.map_cons, GenContFract.evalCF_cons_cons, Int.cast_zero, Int.cast_one,
            zero_add]
      have hr_gt_half : (1 : ℚ) / 2 < r := by
        rw [hr_eq, one_div]
        exact inv_strictAnti₀ (by positivity) (by linarith)
      have hq_pos : (0 : ℚ) < q := Nat.cast_pos.mpr (by omega)
      have h2a_lt : r < (1 : ℚ) / 2 := by
        dsimp [r]
        rw [div_lt_div_iff₀ hq_pos two_pos]
        exact_mod_cast (by omega : a * 2 < 1 * q)
      linarith
  rw [GenContFract.isFoldableTail_def]
  refine ⟨ht_len2, fun x hx ↦ ⟨hpos x hx, le_maxPartialQuotient_of_mem_tail hx⟩, fun hne ↦ ?_⟩
  exact ⟨hhead2 hne, le_maxPartialQuotient_of_mem_tail (List.head_mem hne),
    hlast hne, le_maxPartialQuotient_of_mem_tail (List.getLast_mem hne)⟩

/-- **Unit-interval complement foldable upgrade**: if `2 ≤ a ≤ q - 2` and `a.Coprime q` with
`M = maxPartialQuotient (a / q)`, then `a' = min a (q - a)` satisfies `2 ≤ a'`, `2 * a' < q`,
`a'.Coprime q`, and `IsFoldableTail (M + 1) (M + 1) (regularCF (a' / q)).tail`. -/
theorem isFoldableTail_min_sub_of_coprime {a q : ℕ} (ha : 2 ≤ a) (haq : a ≤ q - 2)
    (hcop : a.Coprime q) :
    let a' := min a (q - a)
    let M := maxPartialQuotient ((a : ℚ) / q)
    2 ≤ a' ∧ 2 * a' < q ∧ a'.Coprime q ∧
      GenContFract.IsFoldableTail (M + 1) (M + 1)
        (GenContFract.regularCF ((a' : ℚ) / q)).tail := by
  dsimp only
  have hq4 : 4 ≤ q := by omega
  have h2a_ne : 2 * a ≠ q := by
    intro heq
    have hdvd : a ∣ q := ⟨2, by omega⟩
    have ha1 : a = 1 := Nat.eq_one_of_dvd_coprimes hcop dvd_rfl hdvd
    omega
  have ha'_ge2 : 2 ≤ min a (q - a) := le_min ha (by omega)
  have ha'_lt : 2 * min a (q - a) < q := by
    rcases le_or_gt a (q - a) with hle | hgt
    · rw [min_eq_left hle]; omega
    · rw [min_eq_right hgt.le]; omega
  have hcop_sub : (q - a).Coprime q := by
    obtain ⟨u, v, huv⟩ := hcop.isCoprime
    exact Nat.isCoprime_iff_coprime.mp (by
      rw [Nat.cast_sub (by omega)]
      exact ⟨-u, u + v, by linear_combination huv⟩)
  have ha'_cop : (min a (q - a)).Coprime q := by
    rcases le_or_gt a (q - a) with hle | hgt
    · rwa [min_eq_left hle]
    · rwa [min_eq_right hgt.le]
  have hM' : maxPartialQuotient (((min a (q - a) : ℕ) : ℚ) / q) ≤
      maxPartialQuotient ((a : ℚ) / q) + 1 := by
    rcases le_or_gt a (q - a) with hle | hgt
    · rw [min_eq_left hle]; exact Nat.le_succ _
    · rw [min_eq_right hgt.le]
      exact maxPartialQuotient_sub_div_le_succ (by omega) (by omega)
  refine ⟨ha'_ge2, ha'_lt, ha'_cop, ?_⟩
  exact (isFoldableTail_of_two_mul_lt ha'_ge2 ha'_lt ha'_cop).mono hM' hM'

/-- For ANY nonempty positive integer list `l` (including expansions with trailing `1`) evaluating
to a reduced fraction `a / q` in `(0, 1)`, `continuant (0 :: l) = a` and `continuant l = q`. -/
theorem eq_continuant_of_evalCF_eq_div {a q : ℕ} {l : List ℤ}
    (ha : 1 ≤ a) (haq : a < q) (hcop : a.Coprime q) (hl : l ≠ []) (hpos : ∀ x ∈ l, 0 < x)
    (hev : GenContFract.evalCF ((0 :: l).map (Int.cast : ℤ → ℚ)) = (a : ℚ) / q) :
    (a : ℤ) = GenContFract.continuant (0 :: l) ∧ (q : ℤ) = GenContFract.continuant l := by
  rw [GenContFract.evalCF_map_intCast_eq_continuant_div 0 hpos] at hev
  have hKl_pos : 0 < GenContFract.continuant l := GenContFract.continuant_pos hpos
  have hK0_pos : 0 < GenContFract.continuant (0 :: l) := by
    cases l with
    | nil => exact absurd rfl hl
    | cons b u =>
      rw [GenContFract.continuant_cons_cons, zero_mul, zero_add]
      exact GenContFract.continuant_pos (fun x hx ↦ hpos x (List.mem_cons_of_mem b hx))
  have hq0 : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hKl0 : ((GenContFract.continuant l : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hKl_pos.ne'
  have hcross : GenContFract.continuant (0 :: l) * (q : ℤ) =
      (a : ℤ) * GenContFract.continuant l := by
    exact_mod_cast (div_eq_div_iff hKl0 hq0).mp hev
  obtain ⟨u, v, huv⟩ := GenContFract.isCoprime_continuant_cons (0 : ℤ) l
  obtain ⟨u', v', hu'v'⟩ := hcop.isCoprime
  have hdvd1 : GenContFract.continuant (0 :: l) ∣ (a : ℤ) :=
    ⟨(a : ℤ) * u + v * (q : ℤ), by linear_combination -(a : ℤ) * huv - v * hcross⟩
  have hdvd2 : (a : ℤ) ∣ GenContFract.continuant (0 :: l) :=
    ⟨GenContFract.continuant (0 :: l) * u' + v' * GenContFract.continuant l, by
      linear_combination -GenContFract.continuant (0 :: l) * hu'v' + v' * hcross⟩
  have ha_eq : (a : ℤ) = GenContFract.continuant (0 :: l) :=
    (Int.dvd_antisymm hK0_pos.le (Int.natCast_nonneg a) hdvd1 hdvd2).symm
  refine ⟨ha_eq, ?_⟩
  exact mul_left_cancel₀ (Int.natCast_ne_zero.mpr (by omega : a ≠ 0)) (ha_eq ▸ hcross)

/-- **Fibonacci characterization of all-ones simple continued fractions**: if a reduced fraction
`a / q` (`1 ≤ a < q`, `a.Coprime q`) admits ANY positive simple continued fraction `[0; l]` with
all entries equal to `1` (allowing trailing `1`), then `q = Nat.fib (l.length + 1)`. -/
theorem eq_fib_of_evalCF_ones {a q : ℕ} {l : List ℤ}
    (ha : 1 ≤ a) (haq : a < q) (hcop : a.Coprime q) (hl : l ≠ [])
    (hones : ∀ x ∈ l, 1 ≤ x ∧ x ≤ 1)
    (hev : GenContFract.evalCF ((0 :: l).map (Int.cast : ℤ → ℚ)) = (a : ℚ) / q) :
    q = Nat.fib (l.length + 1) := by
  have hpos : ∀ x ∈ l, 0 < x := fun x hx ↦ (hones x hx).1
  have hq_cont := (eq_continuant_of_evalCF_eq_div ha haq hcop hl hpos hev).2
  have hl_rep : l = List.replicate l.length (1 : ℤ) :=
    List.eq_replicate_iff.mpr ⟨rfl, fun x hx ↦ le_antisymm (hones x hx).2 (hones x hx).1⟩
  rw [hl_rep, GenContFract.continuant_replicate_one] at hq_cont
  exact_mod_cast hq_cont

end Rat

namespace Nat

/-- `4` is never a Fibonacci number (`F₄ = 3 < 4 < 5 = F₅`). -/
theorem fib_ne_four (k : ℕ) : Nat.fib k ≠ 4 := by
  by_cases hk : k < 5
  · interval_cases k <;> decide
  · have h5 : 5 ≤ Nat.fib k := by
      have hm := Nat.fib_mono (by omega : 5 ≤ k)
      have hf5 : Nat.fib 5 = 5 := by decide
      omega
    omega

/-! ### 2. Canonical Open Conjectures and Small-Denominator Optimality -/

/-- **Zaremba's Conjecture at bound `k`** (Zaremba 1972): for every denominator `q ≥ 2`, there
exists a reduced numerator `1 ≤ a < q` with `gcd(a, q) = 1` whose regular continued fraction has
all partial quotients at most `k`. -/
def ZarembaConjectureAt (k : ℕ) : Prop :=
  ∀ q : ℕ, 2 ≤ q →
    ∃ a : ℕ, 1 ≤ a ∧ a < q ∧ a.Coprime q ∧ Rat.maxPartialQuotient ((a : ℚ) / q) ≤ k

/-- Defining characterization of `Nat.ZarembaConjectureAt`. -/
theorem zarembaConjectureAt_def (k : ℕ) :
    ZarembaConjectureAt k ↔
      ∀ q : ℕ, 2 ≤ q →
        ∃ a : ℕ, 1 ≤ a ∧ a < q ∧ a.Coprime q ∧ Rat.maxPartialQuotient ((a : ℚ) / q) ≤ k :=
  Iff.rfl

/-- **Global Zaremba Conjecture** (Zaremba 1972): there exists an absolute bound `k : ℕ` such that
`ZarembaConjectureAt k` holds for all denominators `q ≥ 2`. -/
def ZarembaConjecture : Prop :=
  ∃ k : ℕ, ZarembaConjectureAt k

/-- Defining characterization of `Nat.ZarembaConjecture`. -/
theorem zarembaConjecture_def : ZarembaConjecture ↔ ∃ k : ℕ, ZarembaConjectureAt k :=
  Iff.rfl

/-- **Hensley's Prime Zaremba Conjecture at bound `k`** (Hensley 1996): for all sufficiently large
primes `p`, there exists `1 ≤ a < p` with `gcd(a, p) = 1` and
`Rat.maxPartialQuotient (a / p) ≤ k` (conjectured for `k = 2`). -/
def HensleyPrimeZarembaConjectureAt (k : ℕ) : Prop :=
  ∃ Q₀ : ℕ, ∀ p : ℕ, p.Prime → Q₀ ≤ p →
    ∃ a : ℕ, 1 ≤ a ∧ a < p ∧ a.Coprime p ∧ Rat.maxPartialQuotient ((a : ℚ) / p) ≤ k

/-- Defining characterization of `Nat.HensleyPrimeZarembaConjectureAt`. -/
theorem hensleyPrimeZarembaConjectureAt_def (k : ℕ) :
    HensleyPrimeZarembaConjectureAt k ↔
      ∃ Q₀ : ℕ, ∀ p : ℕ, p.Prime → Q₀ ≤ p →
        ∃ a : ℕ, 1 ≤ a ∧ a < p ∧ a.Coprime p ∧ Rat.maxPartialQuotient ((a : ℚ) / p) ≤ k :=
  Iff.rfl

/-- Monotonicity of `ZarembaConjectureAt` in the partial-quotient bound. -/
theorem ZarembaConjectureAt.mono {k₁ k₂ : ℕ} (h : ZarembaConjectureAt k₁) (hk : k₁ ≤ k₂) :
    ZarembaConjectureAt k₂ :=
  fun q hq ↦ let ⟨a, ha1, haq, hcop, hM⟩ := h q hq; ⟨a, ha1, haq, hcop, hM.trans hk⟩

/-- Any concrete instance `ZarembaConjectureAt k` implies the global `ZarembaConjecture`. -/
theorem ZarembaConjectureAt.zarembaConjecture {k : ℕ} (h : ZarembaConjectureAt k) :
    ZarembaConjecture :=
  ⟨k, h⟩

/-- `ZarembaConjectureAt k` implies `HensleyPrimeZarembaConjectureAt k` with threshold `Q₀ = 2`. -/
theorem ZarembaConjectureAt.hensleyPrimeZarembaConjectureAt {k : ℕ} (h : ZarembaConjectureAt k) :
    HensleyPrimeZarembaConjectureAt k :=
  ⟨2, fun p hp _ ↦ h p hp.two_le⟩

private def checkRegularTail (l : List ℤ) : Bool :=
  l.all (fun x ↦ decide (0 < x)) &&
    match l.getLast? with
    | some z => decide (2 ≤ z)
    | none => true

private lemma isRegularCF_zero_cons_of_checkRegularTail {l : List ℤ}
    (hc : checkRegularTail l = true) : GenContFract.IsRegularCF (0 :: l) := by
  simp only [checkRegularTail, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hc
  rw [GenContFract.isRegularCF_cons_iff]
  refine ⟨hc.1, fun hne ↦ ?_⟩
  have hgl : l.getLast? = some (l.getLast hne) := List.getLast?_eq_some_getLast hne
  simpa [hgl] using hc.2

private lemma maxPartialQuotient_pair_of_lt_half {a q : ℕ} {d : ℤ} {rest : List ℤ}
    (haq : a < q) (hd : 2 ≤ d) (hne2 : ¬ (rest = [] ∧ d = 2))
    (hchk : checkRegularTail (d :: rest) = true)
    (hev : GenContFract.evalCF ((0 :: d :: rest).map (Int.cast : ℤ → ℚ)) = (a : ℚ) / q) :
    Rat.maxPartialQuotient ((a : ℚ) / q) = ((d :: rest).map Int.toNat).foldr max 0 ∧
      Rat.maxPartialQuotient (((q - a : ℕ) : ℚ) / q) =
        ((1 :: (d - 1) :: rest).map Int.toNat).foldr max 0 := by
  have hreg := isRegularCF_zero_cons_of_checkRegularTail hchk
  have hrc1 : GenContFract.regularCF ((a : ℚ) / q) = 0 :: d :: rest :=
    GenContFract.regularCF_eq_iff.mpr ⟨hreg, hev⟩
  obtain ⟨hpos, hlast⟩ := GenContFract.isRegularCF_cons_iff.mp hreg
  have hrest_pos : ∀ x ∈ rest, 0 < x := fun x hx ↦ hpos x (List.mem_cons_of_mem d hx)
  have hreg2 : GenContFract.IsRegularCF (0 :: 1 :: (d - 1) :: rest) := by
    rw [GenContFract.isRegularCF_cons_iff]
    refine ⟨fun x hx ↦ ?_, ?_⟩
    · simp only [List.mem_cons] at hx
      rcases hx with rfl | rfl | hxr
      · omega
      · omega
      · exact hrest_pos x hxr
    · cases rest with
      | nil =>
        intro _
        have hd3 : 3 ≤ d := by simp at hne2; omega
        simp; omega
      | cons c v =>
        intro _
        have h2 := hlast (List.cons_ne_nil d (c :: v))
        simpa using h2
  have hev2 : GenContFract.evalCF ((0 :: 1 :: (d - 1) :: rest).map (Int.cast : ℤ → ℚ)) =
      ((q - a : ℕ) : ℚ) / q := by
    have hadd := GenContFract.evalCF_zero_cons_add_one (hb := (by omega : 1 ≤ d - 1)) hrest_pos
    rw [sub_add_cancel, hev] at hadd
    have hq0 : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hsub : (((q - a : ℕ) : ℚ) / q) = 1 - (a : ℚ) / q := by
      rw [Nat.cast_sub haq.le]; field_simp
    linarith
  have hrc2 : GenContFract.regularCF (((q - a : ℕ) : ℚ) / q) = 0 :: 1 :: (d - 1) :: rest :=
    GenContFract.regularCF_eq_iff.mpr ⟨hreg2, hev2⟩
  exact ⟨Rat.maxPartialQuotient_of_regularCF_eq hrc1,
    Rat.maxPartialQuotient_of_regularCF_eq hrc2⟩

/-- At `q = 4`, every coprime numerator `1 ≤ a < 4` (`a ∈ {1, 3}`) has
`3 ≤ Rat.maxPartialQuotient (a / 4)`. -/
theorem three_le_maxPartialQuotient_of_coprime_four {a : ℕ} (ha : 1 ≤ a) (haq : a < 4)
    (hcop : a.Coprime 4) : 3 ≤ Rat.maxPartialQuotient ((a : ℚ) / 4) := by
  have hp := maxPartialQuotient_pair_of_lt_half (a := 1) (q := 4) (d := 4) (rest := [])
    (by omega) (by omega) (by simp) (by decide) (by simp)
  norm_num at hp
  interval_cases a
  · norm_num [hp.1]
  · exact absurd hcop (by decide)
  · norm_num [hp.2]

/-- At `q = 9`, every coprime numerator `1 ≤ a < 9` (`a ∈ {1, 2, 4, 5, 7, 8}`) has
`3 ≤ Rat.maxPartialQuotient (a / 9)` (attained by `7 / 9 = [0, 1, 3, 2]`). -/
theorem three_le_maxPartialQuotient_of_coprime_nine {a : ℕ} (ha : 1 ≤ a) (haq : a < 9)
    (hcop : a.Coprime 9) : 3 ≤ Rat.maxPartialQuotient ((a : ℚ) / 9) := by
  have h1 := maxPartialQuotient_pair_of_lt_half (a := 1) (q := 9) (d := 9) (rest := [])
    (by omega) (by omega) (by simp) (by decide) (by simp)
  have h2 := maxPartialQuotient_pair_of_lt_half (a := 2) (q := 9) (d := 4) (rest := [2])
    (by omega) (by omega) (by simp) (by decide)
    (by simp [GenContFract.evalCF_cons_cons, GenContFract.evalCF_singleton]; norm_num)
  have h4 := maxPartialQuotient_pair_of_lt_half (a := 4) (q := 9) (d := 2) (rest := [4])
    (by omega) (by omega) (by simp) (by decide)
    (by simp [GenContFract.evalCF_cons_cons, GenContFract.evalCF_singleton]; norm_num)
  norm_num at h1 h2 h4
  interval_cases a
  · norm_num [h1.1]
  · norm_num [h2.1]
  · exact absurd hcop (by decide)
  · norm_num [h4.1]
  · norm_num [h4.2]
  · exact absurd hcop (by decide)
  · norm_num [h2.2]
  · norm_num [h1.2]

/-- At `q = 6`, every coprime numerator `1 ≤ a < 6` (`a ∈ {1, 5}`) has
`5 ≤ Rat.maxPartialQuotient (a / 6)`. -/
theorem five_le_maxPartialQuotient_of_coprime_six {a : ℕ} (ha : 1 ≤ a) (haq : a < 6)
    (hcop : a.Coprime 6) : 5 ≤ Rat.maxPartialQuotient ((a : ℚ) / 6) := by
  have hp := maxPartialQuotient_pair_of_lt_half (a := 1) (q := 6) (d := 6) (rest := [])
    (by omega) (by omega) (by simp) (by decide) (by simp)
  norm_num at hp
  interval_cases a
  · norm_num [hp.1]
  · exact absurd hcop (by decide)
  · exact absurd hcop (by decide)
  · exact absurd hcop (by decide)
  · norm_num [hp.2]

private lemma maxPartialQuotient_fiftyFour_lt_half {b : ℕ} (hb : 1 ≤ b) (hb27 : b < 27)
    (hcop : b.Coprime 54) :
    5 ≤ Rat.maxPartialQuotient ((b : ℚ) / 54) ∧
      5 ≤ Rat.maxPartialQuotient (((54 - b : ℕ) : ℚ) / 54) := by
  have checkPair : ∀ {x : ℕ} {d : ℤ} {rest : List ℤ},
      x < 54 → 2 ≤ d → ¬ (rest = [] ∧ d = 2) → checkRegularTail (d :: rest) = true →
      GenContFract.evalCF ((0 :: d :: rest).map (Int.cast : ℤ → ℚ)) = (x : ℚ) / 54 →
      5 ≤ ((d :: rest).map Int.toNat).foldr max 0 →
      5 ≤ ((1 :: (d - 1) :: rest).map Int.toNat).foldr max 0 →
      5 ≤ Rat.maxPartialQuotient ((x : ℚ) / 54) ∧
        5 ≤ Rat.maxPartialQuotient (((54 - x : ℕ) : ℚ) / 54) := by
    intro x d rest hx hd hne hchk hev hle1 hle2
    obtain ⟨e1, e2⟩ := maxPartialQuotient_pair_of_lt_half hx hd hne hchk hev
    exact ⟨e1 ▸ hle1, e2 ▸ hle2⟩
  interval_cases b
  · exact checkPair (d := 54) (rest := []) (by omega) (by omega) (by simp) (by decide)
      (by simp) (by decide) (by decide)
  · exact absurd hcop (by decide)
  · exact absurd hcop (by decide)
  · exact absurd hcop (by decide)
  · exact checkPair (d := 10) (rest := [1, 4]) (by omega) (by omega) (by simp) (by decide)
      (by simp [GenContFract.evalCF_cons_cons, GenContFract.evalCF_singleton]; norm_num)
      (by decide) (by decide)
  · exact absurd hcop (by decide)
  · exact checkPair (d := 7) (rest := [1, 2, 2]) (by omega) (by omega) (by simp) (by decide)
      (by simp [GenContFract.evalCF_cons_cons, GenContFract.evalCF_singleton]; norm_num)
      (by decide) (by decide)
  · exact absurd hcop (by decide)
  · exact absurd hcop (by decide)
  · exact absurd hcop (by decide)
  · exact checkPair (d := 4) (rest := [1, 10]) (by omega) (by omega) (by simp) (by decide)
      (by simp [GenContFract.evalCF_cons_cons, GenContFract.evalCF_singleton]; norm_num)
      (by decide) (by decide)
  · exact absurd hcop (by decide)
  · exact checkPair (d := 4) (rest := [6, 2]) (by omega) (by omega) (by simp) (by decide)
      (by simp [GenContFract.evalCF_cons_cons, GenContFract.evalCF_singleton]; norm_num)
      (by decide) (by decide)
  · exact absurd hcop (by decide)
  · exact absurd hcop (by decide)
  · exact absurd hcop (by decide)
  · exact checkPair (d := 3) (rest := [5, 1, 2]) (by omega) (by omega) (by simp) (by decide)
      (by simp [GenContFract.evalCF_cons_cons, GenContFract.evalCF_singleton]; norm_num)
      (by decide) (by decide)
  · exact absurd hcop (by decide)
  · exact checkPair (d := 2) (rest := [1, 5, 3]) (by omega) (by omega) (by simp) (by decide)
      (by simp [GenContFract.evalCF_cons_cons, GenContFract.evalCF_singleton]; norm_num)
      (by decide) (by decide)
  · exact absurd hcop (by decide)
  · exact absurd hcop (by decide)
  · exact absurd hcop (by decide)
  · exact checkPair (d := 2) (rest := [2, 1, 7]) (by omega) (by omega) (by simp) (by decide)
      (by simp [GenContFract.evalCF_cons_cons, GenContFract.evalCF_singleton]; norm_num)
      (by decide) (by decide)
  · exact absurd hcop (by decide)
  · exact checkPair (d := 2) (rest := [6, 4]) (by omega) (by omega) (by simp) (by decide)
      (by simp [GenContFract.evalCF_cons_cons, GenContFract.evalCF_singleton]; norm_num)
      (by decide) (by decide)
  · exact absurd hcop (by decide)

/-- At `q = 54`, every coprime numerator `1 ≤ a < 54` satisfies
`5 ≤ Rat.maxPartialQuotient (a / 54)` (attained by `17 / 54 = [0, 3, 5, 1, 2]`, `19 / 54`,
`35 / 54`, and `37 / 54`). -/
theorem five_le_maxPartialQuotient_of_coprime_fiftyFour {a : ℕ} (ha : 1 ≤ a) (haq : a < 54)
    (hcop : a.Coprime 54) : 5 ≤ Rat.maxPartialQuotient ((a : ℚ) / 54) := by
  rcases lt_trichotomy a 27 with hlt | rfl | hgt
  · exact (maxPartialQuotient_fiftyFour_lt_half ha hlt hcop).1
  · exact absurd hcop (by decide)
  · have hcop' : (54 - a).Coprime 54 := by
      obtain ⟨u, v, huv⟩ := hcop.isCoprime
      exact Nat.isCoprime_iff_coprime.mp (by
        rw [Nat.cast_sub haq.le]
        exact ⟨-u, u + v, by linear_combination huv⟩)
    have h2 := (maxPartialQuotient_fiftyFour_lt_half (b := 54 - a) (by omega) (by omega) hcop').2
    have hsub : 54 - (54 - a) = a := by omega
    rwa [hsub] at h2

/-- **Optimality of `5` in Zaremba's Conjecture**: `ZarembaConjectureAt k` is false for every
`k ≤ 4` (witnessed at `q = 6` and at `q = 54`). -/
theorem not_zarembaConjectureAt_of_le_four {k : ℕ} (hk : k ≤ 4) : ¬ ZarembaConjectureAt k := by
  intro hZ
  obtain ⟨a, ha1, haq, hcop, hle⟩ := hZ 54 (by omega)
  simp only [Nat.cast_ofNat] at hle
  have h5 := five_le_maxPartialQuotient_of_coprime_fiftyFour ha1 haq hcop
  omega

/-- Every valid global Zaremba constant `k` must satisfy `5 ≤ k`. -/
theorem five_le_of_zarembaConjectureAt {k : ℕ} (h : ZarembaConjectureAt k) : 5 ≤ k := by
  by_contra hlt
  exact not_zarembaConjectureAt_of_le_four (by omega) h

/-- **Optimality of `2` in Hensley's Prime Zaremba Conjecture**:
`HensleyPrimeZarembaConjectureAt k` is false for `k ≤ 1`. -/
theorem not_hensleyPrimeZarembaConjectureAt_of_le_one {k : ℕ} (hk : k ≤ 1) :
    ¬ HensleyPrimeZarembaConjectureAt k := by
  rintro ⟨Q₀, hH⟩
  -- For any `Q₀`, Euclid's factorial construction `N! + 1` yields a prime `p ≥ Q₀`!
  set N := max Q₀ 2
  set M := N.factorial + 1
  have hM2 : 2 ≤ M := by
    have hf : 1 ≤ N.factorial := Nat.factorial_pos N
    omega
  set p := M.minFac
  have hp_prime : p.Prime := Nat.minFac_prime (by omega)
  have hp_ge : Q₀ ≤ p := by
    by_contra hlt
    have hpN : p ≤ N := by omega
    have hdvd_fac : p ∣ N.factorial := Nat.dvd_factorial hp_prime.pos hpN
    have hdvd_M : p ∣ M := Nat.minFac_dvd M
    have hdvd_1 : p ∣ 1 := (Nat.dvd_add_right hdvd_fac).mp hdvd_M
    exact hp_prime.not_dvd_one hdvd_1
  obtain ⟨a, ha1, haq, _, hle⟩ := hH p hp_prime hp_ge
  have h2 := Rat.two_le_maxPartialQuotient_div ha1 haq
  omega

/-! ### 3. Niederreiter's Prime-Power Zaremba Theorem (1986) -/

/-- **General Base-Power Folding Induction**: if `2 ≤ p`, `E + 1 ≤ M`, `p ≤ M + 1`, `1 ≤ n₀`, and
every exponent `k ∈ [n₀, 2 * n₀)` admits a coprime numerator `1 ≤ a < p ^ k` whose regular
continued-fraction tail is `(E, M)`-foldable, then EVERY `n ≥ n₀` admits a coprime numerator
`1 ≤ a < p ^ n` with `(E, M)`-foldable tail. -/
theorem exists_coprime_pow_isFoldableTail {p E M n₀ : ℕ}
    (hp : 2 ≤ p) (hEM : E + 1 ≤ M) (hpM : p ≤ M + 1) (hn₀ : 1 ≤ n₀)
    (hbase : ∀ k : ℕ, n₀ ≤ k → k < 2 * n₀ →
      ∃ a : ℕ, 1 ≤ a ∧ a < p ^ k ∧ a.Coprime (p ^ k) ∧
        GenContFract.IsFoldableTail E M (GenContFract.regularCF ((a : ℚ) / (p ^ k : ℕ))).tail)
    {n : ℕ} (hn : n₀ ≤ n) :
    ∃ a : ℕ, 1 ≤ a ∧ a < p ^ n ∧ a.Coprime (p ^ n) ∧
      GenContFract.IsFoldableTail E M (GenContFract.regularCF ((a : ℚ) / (p ^ n : ℕ))).tail := by
  induction n using Nat.strong_induction_on with
  | ind m ih =>
    by_cases hlt : m < 2 * n₀
    · exact hbase m hn hlt
    · set k := m / 2
      set r := m % 2
      have hk_ge : n₀ ≤ k := by omega
      have hk_lt : k < m := by omega
      obtain ⟨a₀, ha₀1, ha₀lt, hcop₀, hfold₀⟩ := ih k hk_lt hk_ge
      set b := p ^ r
      have hb_bounds : 1 ≤ b ∧ b ≤ M + 1 := by
        have hr01 : r = 0 ∨ r = 1 := by omega
        rcases hr01 with hr0 | hr1
        · simp [b, hr0]
        · simp [b, hr1]; omega
      obtain ⟨a', ha'1, ha'lt, hcop', hfold'⟩ :=
        GenContFract.exists_coprime_isFoldableTail_mul_sq ha₀1 ha₀lt hcop₀ hfold₀ hEM
          hb_bounds.1 hb_bounds.2
      have hpow_eq : b * (p ^ k) ^ 2 = p ^ m := by
        dsimp [b]
        rw [← pow_mul, ← pow_add]
        congr 1; omega
      rw [hpow_eq] at ha'lt hcop' hfold'
      exact ⟨a', ha'1, ha'lt, hcop', hfold'⟩

private def checkFoldable (E M : ℕ) (l : List ℤ) : Bool :=
  decide (2 ≤ l.length) && l.all (fun x ↦ decide (1 ≤ x ∧ x ≤ (M : ℤ))) &&
    match l.head?, l.getLast? with
    | some a, some z => decide (2 ≤ a ∧ a ≤ (E : ℤ) ∧ 2 ≤ z ∧ z ≤ (E : ℤ))
    | _, _ => false

private lemma isFoldableTail_of_checkFoldable {E M : ℕ} {l : List ℤ}
    (hc : checkFoldable E M l = true) : GenContFract.IsFoldableTail E M l := by
  simp only [checkFoldable, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hc
  rw [GenContFract.isFoldableTail_def]
  refine ⟨hc.1.1, hc.1.2, fun hne ↦ ?_⟩
  have hh : l.head? = some (l.head hne) := List.head?_eq_some_head hne
  have hg : l.getLast? = some (l.getLast hne) := List.getLast?_eq_some_getLast hne
  simpa [hh, hg] using hc.2

private lemma exists_coprime_isFoldableTail_seed {a q E M : ℕ} {l : List ℤ}
    (ha : 1 ≤ a) (haq : a < q) (hcop : a.Coprime q) (hchk : checkFoldable E M l = true)
    (hev : GenContFract.evalCF ((0 :: l).map (Int.cast : ℤ → ℚ)) = (a : ℚ) / q) :
    ∃ a' : ℕ, 1 ≤ a' ∧ a' < q ∧ a'.Coprime q ∧
      GenContFract.IsFoldableTail E M (GenContFract.regularCF ((a' : ℚ) / q)).tail := by
  have hfold := isFoldableTail_of_checkFoldable hchk
  have hrc : GenContFract.regularCF ((a : ℚ) / q) = 0 :: l :=
    GenContFract.regularCF_eq_iff.mpr ⟨hfold.isRegularCF_zero_cons, hev⟩
  exact ⟨a, ha, haq, hcop, by simpa [hrc] using hfold⟩

private lemma exists_coprime_maxPartialQuotient_le_seed {a q M : ℕ} {l : List ℤ}
    (ha : 1 ≤ a) (haq : a < q) (hcop : a.Coprime q) (hchk : checkRegularTail l = true)
    (hev : GenContFract.evalCF ((0 :: l).map (Int.cast : ℤ → ℚ)) = (a : ℚ) / q)
    (hle : (l.map Int.toNat).foldr max 0 ≤ M) :
    ∃ a' : ℕ, 1 ≤ a' ∧ a' < q ∧ a'.Coprime q ∧ Rat.maxPartialQuotient ((a' : ℚ) / q) ≤ M := by
  have hrc : GenContFract.regularCF ((a : ℚ) / q) = 0 :: l :=
    GenContFract.regularCF_eq_iff.mpr ⟨isRegularCF_zero_cons_of_checkRegularTail hchk, hev⟩
  exact ⟨a, ha, haq, hcop, by rwa [Rat.maxPartialQuotient_of_regularCF_eq hrc]⟩

private lemma two_pow_isFoldableTail_six_le {n : ℕ} (hn : 6 ≤ n) :
    ∃ a : ℕ, 1 ≤ a ∧ a < 2 ^ n ∧ a.Coprime (2 ^ n) ∧
      GenContFract.IsFoldableTail 2 3
        (GenContFract.regularCF ((a : ℚ) / (2 ^ n : ℕ))).tail := by
  have h3 : ∃ a : ℕ, 1 ≤ a ∧ a < 8 ∧ a.Coprime 8 ∧
      GenContFract.IsFoldableTail 2 3 (GenContFract.regularCF ((a : ℚ) / 8)).tail :=
    exists_coprime_isFoldableTail_seed (a := 3) (q := 8) (l := [2, 1, 2])
      (by omega) (by omega) (by decide) (by decide)
      (by simp [GenContFract.evalCF_cons_cons, GenContFract.evalCF_singleton]; norm_num)
  have h4 : ∃ a : ℕ, 1 ≤ a ∧ a < 16 ∧ a.Coprime 16 ∧
      GenContFract.IsFoldableTail 2 3 (GenContFract.regularCF ((a : ℚ) / 16)).tail :=
    exists_coprime_isFoldableTail_seed (a := 7) (q := 16) (l := [2, 3, 2])
      (by omega) (by omega) (by decide) (by decide)
      (by simp [GenContFract.evalCF_cons_cons, GenContFract.evalCF_singleton]; norm_num)
  refine exists_coprime_pow_isFoldableTail (p := 2) (E := 2) (M := 3) (n₀ := 6)
    (by omega) (by omega) (by omega) (by omega) (fun k hk6 hk12 ↦ ?_) hn
  obtain ⟨a₃, ha₃1, ha₃lt, hcop₃, hfold₃⟩ := h3
  obtain ⟨a₄, ha₄1, ha₄lt, hcop₄, hfold₄⟩ := h4
  interval_cases k
  · simpa using GenContFract.exists_coprime_isFoldableTail_mul_sq ha₃1 ha₃lt hcop₃
      (by simpa using hfold₃) (by omega) (b := 1) (by omega) (by omega)
  · simpa using GenContFract.exists_coprime_isFoldableTail_mul_sq ha₃1 ha₃lt hcop₃
      (by simpa using hfold₃) (by omega) (b := 2) (by omega) (by omega)
  · simpa using GenContFract.exists_coprime_isFoldableTail_mul_sq ha₄1 ha₄lt hcop₄
      (by simpa using hfold₄) (by omega) (b := 1) (by omega) (by omega)
  · simpa using GenContFract.exists_coprime_isFoldableTail_mul_sq ha₄1 ha₄lt hcop₄
      (by simpa using hfold₄) (by omega) (b := 2) (by omega) (by omega)
  · simpa using GenContFract.exists_coprime_isFoldableTail_mul_sq ha₄1 ha₄lt hcop₄
      (by simpa using hfold₄) (by omega) (b := 4) (by omega) (by omega)
  · simpa using exists_coprime_isFoldableTail_seed (a := 791) (q := 2048) (E := 2) (M := 3)
      (l := [2, 1, 1, 2, 3, 3, 1, 1, 2, 2]) (by omega) (by omega) (by decide) (by decide)
      (by simp [GenContFract.evalCF_cons_cons, GenContFract.evalCF_singleton]; norm_num)

/-- **Niederreiter's Dyadic Zaremba Theorem** (Niederreiter 1986): for every `n ≥ 1`, there exists
an odd numerator `1 ≤ a < 2 ^ n` with `Rat.maxPartialQuotient (a / 2 ^ n) ≤ 3` (sharp at
`2 ^ 2 = 4`). -/
theorem exists_coprime_two_pow_maxPartialQuotient_le_three {n : ℕ} (hn : 1 ≤ n) :
    ∃ a : ℕ, 1 ≤ a ∧ a < 2 ^ n ∧ a.Coprime (2 ^ n) ∧
      Rat.maxPartialQuotient ((a : ℚ) / (2 ^ n : ℕ)) ≤ 3 := by
  by_cases hn6 : 6 ≤ n
  · obtain ⟨a, ha1, halt, hcop, hfold⟩ := two_pow_isFoldableTail_six_le hn6
    exact ⟨a, ha1, halt, hcop, Rat.maxPartialQuotient_le_of_isFoldableTail hfold⟩
  · interval_cases n
    · simpa using exists_coprime_maxPartialQuotient_le_seed (a := 1) (q := 2) (M := 3)
        (l := [2]) (by omega) (by omega) (by decide) (by decide) (by simp) (by decide)
    · simpa using exists_coprime_maxPartialQuotient_le_seed (a := 3) (q := 4) (M := 3)
        (l := [1, 3]) (by omega) (by omega) (by decide) (by decide)
        (by simp [GenContFract.evalCF_cons_cons, GenContFract.evalCF_singleton]; norm_num)
        (by decide)
    · simpa using exists_coprime_maxPartialQuotient_le_seed (a := 3) (q := 8) (M := 3)
        (l := [2, 1, 2]) (by omega) (by omega) (by decide) (by decide)
        (by simp [GenContFract.evalCF_cons_cons, GenContFract.evalCF_singleton]; norm_num)
        (by decide)
    · simpa using exists_coprime_maxPartialQuotient_le_seed (a := 7) (q := 16) (M := 3)
        (l := [2, 3, 2]) (by omega) (by omega) (by decide) (by decide)
        (by simp [GenContFract.evalCF_cons_cons, GenContFract.evalCF_singleton]; norm_num)
        (by decide)
    · simpa using exists_coprime_maxPartialQuotient_le_seed (a := 25) (q := 32) (M := 3)
        (l := [1, 3, 1, 1, 3]) (by omega) (by omega) (by decide) (by decide)
        (by simp [GenContFract.evalCF_cons_cons, GenContFract.evalCF_singleton]; norm_num)
        (by decide)

private lemma three_pow_isFoldableTail_four_le {n : ℕ} (hn : 4 ≤ n) :
    ∃ a : ℕ, 1 ≤ a ∧ a < 3 ^ n ∧ a.Coprime (3 ^ n) ∧
      GenContFract.IsFoldableTail 2 3
        (GenContFract.regularCF ((a : ℚ) / (3 ^ n : ℕ))).tail := by
  refine exists_coprime_pow_isFoldableTail (p := 3) (E := 2) (M := 3) (n₀ := 4)
    (by omega) (by omega) (by omega) (by omega) (fun k hk4 hk8 ↦ ?_) hn
  interval_cases k
  · simpa using exists_coprime_isFoldableTail_seed (a := 31) (q := 81) (E := 2) (M := 3)
      (l := [2, 1, 1, 1, 1, 2, 2]) (by omega) (by omega) (by decide) (by decide)
      (by simp [GenContFract.evalCF_cons_cons, GenContFract.evalCF_singleton]; norm_num)
  · simpa using exists_coprime_isFoldableTail_seed (a := 92) (q := 243) (E := 2) (M := 3)
      (l := [2, 1, 1, 1, 3, 1, 2, 2]) (by omega) (by omega) (by decide) (by decide)
      (by simp [GenContFract.evalCF_cons_cons, GenContFract.evalCF_singleton]; norm_num)
  · simpa using exists_coprime_isFoldableTail_seed (a := 283) (q := 729) (E := 2) (M := 3)
      (l := [2, 1, 1, 2, 1, 3, 1, 3, 2]) (by omega) (by omega) (by decide) (by decide)
      (by simp [GenContFract.evalCF_cons_cons, GenContFract.evalCF_singleton]; norm_num)
  · simpa using exists_coprime_isFoldableTail_seed (a := 809) (q := 2187) (E := 2) (M := 3)
      (l := [2, 1, 2, 2, 1, 2, 3, 2, 1, 2]) (by omega) (by omega) (by decide) (by decide)
      (by simp [GenContFract.evalCF_cons_cons, GenContFract.evalCF_singleton]; norm_num)

/-- **Niederreiter's `3`-adic Zaremba Theorem** (Niederreiter 1986): for every `n ≥ 1`, there
exists `1 ≤ a < 3 ^ n` coprime to `3 ^ n` with `Rat.maxPartialQuotient (a / 3 ^ n) ≤ 3` (sharp at
`3 ^ 2 = 9`). -/
theorem exists_coprime_three_pow_maxPartialQuotient_le_three {n : ℕ} (hn : 1 ≤ n) :
    ∃ a : ℕ, 1 ≤ a ∧ a < 3 ^ n ∧ a.Coprime (3 ^ n) ∧
      Rat.maxPartialQuotient ((a : ℚ) / (3 ^ n : ℕ)) ≤ 3 := by
  by_cases hn4 : 4 ≤ n
  · obtain ⟨a, ha1, halt, hcop, hfold⟩ := three_pow_isFoldableTail_four_le hn4
    exact ⟨a, ha1, halt, hcop, Rat.maxPartialQuotient_le_of_isFoldableTail hfold⟩
  · interval_cases n
    · simpa using exists_coprime_maxPartialQuotient_le_seed (a := 1) (q := 3) (M := 3)
        (l := [3]) (by omega) (by omega) (by decide) (by decide) (by simp) (by decide)
    · simpa using exists_coprime_maxPartialQuotient_le_seed (a := 7) (q := 9) (M := 3)
        (l := [1, 3, 2]) (by omega) (by omega) (by decide) (by decide)
        (by simp [GenContFract.evalCF_cons_cons, GenContFract.evalCF_singleton]; norm_num)
        (by decide)
    · simpa using exists_coprime_maxPartialQuotient_le_seed (a := 8) (q := 27) (M := 3)
        (l := [3, 2, 1, 2]) (by omega) (by omega) (by decide) (by decide)
        (by simp [GenContFract.evalCF_cons_cons, GenContFract.evalCF_singleton]; norm_num)
        (by decide)

/-- **Niederreiter's `5`-adic Zaremba Theorem** (Niederreiter 1986): for every `n ≥ 1`, there
exists `1 ≤ a < 5 ^ n` coprime to `5 ^ n` with `Rat.maxPartialQuotient (a / 5 ^ n) ≤ 4`. -/
theorem exists_coprime_five_pow_maxPartialQuotient_le_four {n : ℕ} (hn : 1 ≤ n) :
    ∃ a : ℕ, 1 ≤ a ∧ a < 5 ^ n ∧ a.Coprime (5 ^ n) ∧
      Rat.maxPartialQuotient ((a : ℚ) / (5 ^ n : ℕ)) ≤ 4 := by
  have hfold : ∃ a : ℕ, 1 ≤ a ∧ a < 5 ^ n ∧ a.Coprime (5 ^ n) ∧
      GenContFract.IsFoldableTail 2 4 (GenContFract.regularCF ((a : ℚ) / (5 ^ n : ℕ))).tail := by
    refine exists_coprime_pow_isFoldableTail (p := 5) (E := 2) (M := 4) (n₀ := 1)
      (by omega) (by omega) (by omega) (by omega) (fun k hk1 hk2 ↦ ?_) hn
    interval_cases k
    simpa using exists_coprime_isFoldableTail_seed (a := 2) (q := 5) (E := 2) (M := 4)
      (l := [2, 2]) (by omega) (by omega) (by decide) (by decide)
      (by simp [GenContFract.evalCF_cons_cons, GenContFract.evalCF_singleton]; norm_num)
  obtain ⟨a, ha1, halt, hcop, hf⟩ := hfold
  exact ⟨a, ha1, halt, hcop, Rat.maxPartialQuotient_le_of_isFoldableTail hf⟩

end Nat
