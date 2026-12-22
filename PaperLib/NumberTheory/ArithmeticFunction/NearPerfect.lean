module

public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.OddAbundancy
public import Mathlib.Analysis.SpecificLimits.Basic

import Mathlib.Tactic.Positivity
import TauCeti.NumberTheory.ArithmeticFunction.Sigma.Basic

/-!
# Near-Perfect, Facile, Deficient-Perfect, and Hybrid Near-Perfect Numbers

Arithmetic theory of $k$-near-perfect, $2$-near-perfect, $k$-facile, $2$-deficient-perfect, and
hybrid $2$-near-perfect numbers built on Mathlib's `Nat.Perfect`, `Nat.Abundant`, `Nat.Deficient`,
`Nat.Pseudoperfect`, and `Nat.Weird`, reusing `TauCeti.NumberTheory.ArithmeticFunction.Sigma.Basic`
and `PaperLib.NumberTheory.ExplicitPrimeAbundancy.OddAbundancy`.

## Main declarations

- Near-perfect, facile, deficient-perfect, and hybrid predicates with `Decidable` instances:
  `IsKNearPerfectWith`, `IsKNearPerfect`, `IsTwoNearPerfectWith`, `IsTwoNearPerfect`,
  `IsKFacileWith`, `IsKFacile`, `IsTwoDeficientPerfectWith`, `IsTwoDeficientPerfect`,
  `IsHybridTwoNearPerfectWith`, `IsHybridTwoNearPerfect`.
- Bridges & open conjecture: `abundant_iff_two_mul_lt_sigma_one`,
  `weird_iff_abundant_and_forall_not_isKNearPerfect_of_sigma_lt`, `not_isKNearPerfect_seventy`,
  `WeirdNumbersEvenConjecture`.
- Prime-power abundancy, 2-adic LTE, and $2^k p^m$ equations: `sigma_one_div_le_prod_primeFactors`,
  `sigma_one_div_lt_prod_primeFactors`, `forall_primeFactors_eq_sigma_one_div_le_iff`,
  `sigma_one_odd_prime_pow_mul_div_lt_15_div_8`, `padicValNat_two_geom_sum_odd`,
  `IsTwoNearPerfectWith.two_pow_mul_odd_prime_pow_div_eq_rat`,
  `isTwoNearPerfectWith_two_pow_mul_odd_prime_pow_iff_equiv_int_eq`,
  `isTwoNearPerfectWith_two_pow_mul_odd_prime_pow_iff_equiv_eq`,
  `isTwoNearPerfectWith_two_pow_mul_odd_prime_pow_iff_ren_chen_eq`,
  `IsTwoNearPerfectWith.even_iff_even_of_odd`, `IsTwoNearPerfectWith.even_iff_odd_of_even`.
-/

@[expose] public section

namespace Nat

open Filter Finset
open scoped ArithmeticFunction.sigma Topology

section Predicates

/-- A natural number `n` is abundant if and only if `2 * n < σ 1 n`. -/
theorem abundant_iff_two_mul_lt_sigma_one {n : ℕ} : n.Abundant ↔ 2 * n < σ 1 n := by
  rw [ArithmeticFunction.sigma_one_apply, abundant_iff_sum_divisors]

/-- Equality of unordered pairs of natural numbers as `Finset ℕ`. -/
theorem pair_eq_pair_iff {a b c d : ℕ} :
    ({a, b} : Finset ℕ) = {c, d} ↔ (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.elim (fun ⟨h1, h2⟩ ↦ by rw [h1, h2])
    fun ⟨h1, h2⟩ ↦ by rw [h1, h2, pair_comm]⟩
  have ha : a ∈ ({c, d} : Finset ℕ) := h ▸ mem_insert_self a {b}
  have hb : b ∈ ({c, d} : Finset ℕ) := h ▸ mem_insert_of_mem (mem_singleton_self b)
  have hc : c ∈ ({a, b} : Finset ℕ) := h.symm ▸ mem_insert_self c {d}
  have hd : d ∈ ({a, b} : Finset ℕ) := h.symm ▸ mem_insert_of_mem (mem_singleton_self d)
  simp only [mem_insert, mem_singleton] at ha hb hc hd; omega

private theorem exists_subset_card_iff_fin_injective {k n : ℕ} {P : Finset ℕ → Prop} :
    (∃ S : Finset ℕ, 0 < n ∧ S ⊆ n.divisors ∧ S.card = k ∧ P S) ↔
      0 < n ∧ ∃ f : Fin k → ℕ, Function.Injective f ∧ (∀ i, f i ∈ n.divisors) ∧
        P (univ.image f) := by
  refine ⟨fun ⟨S, hpos, hsub, hcard, hP⟩ ↦ ⟨hpos, S.orderEmbOfFin hcard,
    (S.orderEmbOfFin hcard).injective, fun i ↦ hsub (orderEmbOfFin_mem S hcard i),
    by simpa using hP⟩, fun ⟨hpos, f, hfinj, hfd, hP⟩ ↦ ⟨univ.image f, hpos, fun d hd ↦
      let ⟨i, _, hi⟩ := mem_image.mp hd; hi ▸ hfd i,
      by rw [Finset.card_image_of_injective _ hfinj, Finset.card_univ, Fintype.card_fin], hP⟩⟩

variable {k n d₁ d₂ : ℕ} {S : Finset ℕ}

/-- `n` is `k`-near-perfect with witness `S`: `0 < n`, `S ⊆ n.divisors`, `|S| = k`,
`σ 1 n = 2 * n + ∑ d ∈ S, d`. -/
def IsKNearPerfectWith (k : ℕ) (S : Finset ℕ) (n : ℕ) : Prop :=
  0 < n ∧ S ⊆ n.divisors ∧ S.card = k ∧ σ 1 n = 2 * n + ∑ d ∈ S, d
deriving Decidable

theorem isKNearPerfectWith_def (k : ℕ) (S : Finset ℕ) (n : ℕ) : IsKNearPerfectWith k S n =
    (0 < n ∧ S ⊆ n.divisors ∧ S.card = k ∧ σ 1 n = 2 * n + ∑ d ∈ S, d) := rfl

@[simp, grind =] theorem isKNearPerfectWith_iff : IsKNearPerfectWith k S n ↔
    0 < n ∧ S ⊆ n.divisors ∧ S.card = k ∧ σ 1 n = 2 * n + ∑ d ∈ S, d := Iff.rfl

theorem IsKNearPerfectWith.pos (h : IsKNearPerfectWith k S n) : 0 < n := h.1

theorem IsKNearPerfectWith.subset_divisors (h : IsKNearPerfectWith k S n) : S ⊆ n.divisors := h.2.1

theorem IsKNearPerfectWith.card_eq (h : IsKNearPerfectWith k S n) : S.card = k := h.2.2.1

theorem IsKNearPerfectWith.sigma_one_eq (h : IsKNearPerfectWith k S n) :
    σ 1 n = 2 * n + ∑ d ∈ S, d := h.2.2.2

/-- Every `k`-near-perfect witness with `0 < k` certifies that `n` is abundant. -/
theorem IsKNearPerfectWith.abundant (hk : 0 < k) (h : IsKNearPerfectWith k S n) : n.Abundant := by
  rw [abundant_iff_two_mul_lt_sigma_one, h.sigma_one_eq]
  obtain ⟨d, hd⟩ := Finset.card_pos.mp (h.card_eq.symm ▸ hk)
  have := pos_of_mem_divisors (h.subset_divisors hd)
  have := single_le_sum (f := fun x ↦ x) (fun x _ ↦ Nat.zero_le x) hd; omega

/-- `n` is `k`-near-perfect if some `S ⊆ n.divisors` satisfies `IsKNearPerfectWith k S n`. -/
def IsKNearPerfect (k n : ℕ) : Prop := ∃ S : Finset ℕ, IsKNearPerfectWith k S n

theorem isKNearPerfect_def (k n : ℕ) : IsKNearPerfect k n = ∃ S, IsKNearPerfectWith k S n := rfl

@[simp, grind =] theorem isKNearPerfect_iff :
    IsKNearPerfect k n ↔ ∃ S, IsKNearPerfectWith k S n := Iff.rfl

theorem isKNearPerfect_iff_mem_powersetCard : IsKNearPerfect k n ↔
    0 < n ∧ ∃ S ∈ n.divisors.powersetCard k, σ 1 n = 2 * n + ∑ d ∈ S, d :=
  ⟨fun ⟨S, hp, hs, hc, hσ⟩ ↦ ⟨hp, S, mem_powersetCard.mpr ⟨hs, hc⟩, hσ⟩,
   fun ⟨hp, S, hS, hσ⟩ ↦ ⟨S, hp, (mem_powersetCard.mp hS).1, (mem_powersetCard.mp hS).2, hσ⟩⟩

/-- Computable decidability of `IsKNearPerfect` via `n.divisors.powersetCard k`. -/
instance instDecidableIsKNearPerfect (k n : ℕ) : Decidable (IsKNearPerfect k n) :=
  decidable_of_iff' _ isKNearPerfect_iff_mem_powersetCard

theorem IsKNearPerfect.pos (h : IsKNearPerfect k n) : 0 < n := let ⟨_, hS⟩ := h; hS.pos

/-- Every `k`-near-perfect number with `0 < k` is abundant. -/
theorem IsKNearPerfect.abundant (hk : 0 < k) (h : IsKNearPerfect k n) : n.Abundant :=
  let ⟨_, hS⟩ := h; hS.abundant hk

/-- Characterization of `IsKNearPerfect k n` via an injective `k`-tuple of divisors. -/
theorem isKNearPerfect_iff_exists_fin_injective : IsKNearPerfect k n ↔
    0 < n ∧ ∃ f : Fin k → ℕ, Function.Injective f ∧ (∀ i, f i ∈ n.divisors) ∧
      σ 1 n = 2 * n + ∑ i, f i := by
  simp only [isKNearPerfect_iff, isKNearPerfectWith_iff, exists_subset_card_iff_fin_injective]
  exact and_congr_right fun _ ↦ exists_congr fun f ↦ and_congr_right fun hfinj ↦
    and_congr_right fun _ ↦ by rw [sum_image fun a _ b _ hab ↦ hfinj hab]

/-- A natural number is `0`-near-perfect if and only if it is perfect. -/
theorem isKNearPerfect_zero_iff_perfect : IsKNearPerfect 0 n ↔ n.Perfect := by
  refine ⟨fun ⟨S, hpos, _, hcard, hσ⟩ ↦ ?_,
    fun hp ↦ ⟨∅, hp.2, empty_subset _, card_empty, by simpa using hp.sigma_one_eq_two_mul⟩⟩
  rw [Finset.card_eq_zero.mp hcard, sum_empty, add_zero, ArithmeticFunction.sigma_one_apply] at hσ
  exact (perfect_iff_sum_divisors_eq_two_mul hpos).mpr hσ

/-- `n` is `2`-near-perfect with witnesses `d₁ ≠ d₂ ∈ n.divisors`: `0 < n` and
`σ 1 n = 2 * n + d₁ + d₂`. -/
def IsTwoNearPerfectWith (d₁ d₂ n : ℕ) : Prop :=
  0 < n ∧ d₁ ∈ n.divisors ∧ d₂ ∈ n.divisors ∧ d₁ ≠ d₂ ∧ σ 1 n = 2 * n + d₁ + d₂
deriving Decidable

theorem isTwoNearPerfectWith_def (d₁ d₂ n : ℕ) : IsTwoNearPerfectWith d₁ d₂ n =
    (0 < n ∧ d₁ ∈ n.divisors ∧ d₂ ∈ n.divisors ∧ d₁ ≠ d₂ ∧ σ 1 n = 2 * n + d₁ + d₂) := rfl

@[simp, grind =] theorem isTwoNearPerfectWith_iff : IsTwoNearPerfectWith d₁ d₂ n ↔
    0 < n ∧ d₁ ∈ n.divisors ∧ d₂ ∈ n.divisors ∧ d₁ ≠ d₂ ∧ σ 1 n = 2 * n + d₁ + d₂ := Iff.rfl

theorem IsTwoNearPerfectWith.pos (h : IsTwoNearPerfectWith d₁ d₂ n) : 0 < n := h.1

theorem IsTwoNearPerfectWith.left_mem_divisors (h : IsTwoNearPerfectWith d₁ d₂ n) :
    d₁ ∈ n.divisors := h.2.1

theorem IsTwoNearPerfectWith.right_mem_divisors (h : IsTwoNearPerfectWith d₁ d₂ n) :
    d₂ ∈ n.divisors := h.2.2.1

theorem IsTwoNearPerfectWith.ne (h : IsTwoNearPerfectWith d₁ d₂ n) : d₁ ≠ d₂ := h.2.2.2.1

theorem IsTwoNearPerfectWith.sigma_one_eq (h : IsTwoNearPerfectWith d₁ d₂ n) :
    σ 1 n = 2 * n + d₁ + d₂ := h.2.2.2.2

/-- Symmetry of `IsTwoNearPerfectWith` in its two omitted divisors. -/
theorem IsTwoNearPerfectWith.symm (h : IsTwoNearPerfectWith d₁ d₂ n) :
    IsTwoNearPerfectWith d₂ d₁ n :=
  ⟨h.pos, h.right_mem_divisors, h.left_mem_divisors, h.ne.symm, by rw [h.sigma_one_eq]; omega⟩

theorem isTwoNearPerfectWith_iff_isKNearPerfectWith :
    IsTwoNearPerfectWith d₁ d₂ n ↔ IsKNearPerfectWith 2 {d₁, d₂} n := by
  refine ⟨fun ⟨hp, h1, h2, hne, hσ⟩ ↦ ⟨hp, insert_subset_iff.mpr ⟨h1, singleton_subset_iff.mpr h2⟩,
    card_pair hne, by rw [sum_pair hne]; omega⟩, fun ⟨hp, hsub, hc, hσ⟩ ↦ ?_⟩
  have hne : d₁ ≠ d₂ := fun e ↦ by subst e; simp at hc
  rw [sum_pair hne] at hσ; exact ⟨hp, hsub (by simp), hsub (by simp), hne, by omega⟩

/-- Every `2`-near-perfect witness certifies that `n` is abundant. -/
theorem IsTwoNearPerfectWith.abundant (h : IsTwoNearPerfectWith d₁ d₂ n) : n.Abundant :=
  (isTwoNearPerfectWith_iff_isKNearPerfectWith.mp h).abundant (by decide)

/-- `n` is `2`-near-perfect if some distinct divisors satisfy `IsTwoNearPerfectWith d₁ d₂ n`. -/
def IsTwoNearPerfect (n : ℕ) : Prop := ∃ d₁ d₂ : ℕ, IsTwoNearPerfectWith d₁ d₂ n

theorem isTwoNearPerfect_def (n : ℕ) :
    IsTwoNearPerfect n = ∃ d₁ d₂, IsTwoNearPerfectWith d₁ d₂ n := rfl

@[simp, grind =] theorem isTwoNearPerfect_iff :
    IsTwoNearPerfect n ↔ ∃ d₁ d₂, IsTwoNearPerfectWith d₁ d₂ n := Iff.rfl

theorem isTwoNearPerfect_iff_isKNearPerfect_two : IsTwoNearPerfect n ↔ IsKNearPerfect 2 n :=
  ⟨fun ⟨d₁, d₂, h⟩ ↦ ⟨{d₁, d₂}, isTwoNearPerfectWith_iff_isKNearPerfectWith.mp h⟩,
   fun ⟨_, h⟩ ↦ let ⟨d₁, d₂, _, heq⟩ := card_eq_two.mp h.card_eq
     ⟨d₁, d₂, isTwoNearPerfectWith_iff_isKNearPerfectWith.mpr (heq ▸ h)⟩⟩

theorem isTwoNearPerfect_iff_exists_lt :
    IsTwoNearPerfect n ↔ ∃ d₁ d₂, d₂ < d₁ ∧ IsTwoNearPerfectWith d₁ d₂ n :=
  ⟨fun ⟨d₁, d₂, h⟩ ↦ (lt_or_gt_of_ne h.ne).elim (fun hlt ↦ ⟨d₂, d₁, hlt, h.symm⟩)
     fun hgt ↦ ⟨d₁, d₂, hgt, h⟩, fun ⟨d₁, d₂, _, h⟩ ↦ ⟨d₁, d₂, h⟩⟩

/-- Computable decidability of `IsTwoNearPerfect`. -/
instance instDecidableIsTwoNearPerfect (n : ℕ) : Decidable (IsTwoNearPerfect n) :=
  decidable_of_iff' _ isTwoNearPerfect_iff_isKNearPerfect_two

theorem IsTwoNearPerfect.pos (h : IsTwoNearPerfect n) : 0 < n := let ⟨_, _, hw⟩ := h; hw.pos

/-- Every `2`-near-perfect number is abundant. -/
theorem IsTwoNearPerfect.abundant (h : IsTwoNearPerfect n) : n.Abundant :=
  let ⟨_, _, hw⟩ := h; hw.abundant

/-- `n` is `k`-facile with witness `S`: `0 < n`, `S ⊆ n.divisors`, `|S| = k`,
`σ 1 n = 2 * n + ∏ d ∈ S, d`. -/
def IsKFacileWith (k : ℕ) (S : Finset ℕ) (n : ℕ) : Prop :=
  0 < n ∧ S ⊆ n.divisors ∧ S.card = k ∧ σ 1 n = 2 * n + ∏ d ∈ S, d
deriving Decidable

theorem isKFacileWith_def (k : ℕ) (S : Finset ℕ) (n : ℕ) : IsKFacileWith k S n =
    (0 < n ∧ S ⊆ n.divisors ∧ S.card = k ∧ σ 1 n = 2 * n + ∏ d ∈ S, d) := rfl

@[simp, grind =] theorem isKFacileWith_iff : IsKFacileWith k S n ↔
    0 < n ∧ S ⊆ n.divisors ∧ S.card = k ∧ σ 1 n = 2 * n + ∏ d ∈ S, d := Iff.rfl

theorem IsKFacileWith.pos (h : IsKFacileWith k S n) : 0 < n := h.1

theorem IsKFacileWith.subset_divisors (h : IsKFacileWith k S n) : S ⊆ n.divisors := h.2.1

theorem IsKFacileWith.card_eq (h : IsKFacileWith k S n) : S.card = k := h.2.2.1

theorem IsKFacileWith.sigma_one_eq (h : IsKFacileWith k S n) :
    σ 1 n = 2 * n + ∏ d ∈ S, d := h.2.2.2

/-- Every `k`-facile witness certifies that `n` is abundant (including `k = 0`, since `∏ ∅ = 1`). -/
theorem IsKFacileWith.abundant (h : IsKFacileWith k S n) : n.Abundant := by
  rw [abundant_iff_two_mul_lt_sigma_one, h.sigma_one_eq]
  have := Finset.prod_pos fun d hd ↦ pos_of_mem_divisors (h.subset_divisors hd); omega

/-- `n` is `k`-facile if some `S ⊆ n.divisors` satisfies `IsKFacileWith k S n`. -/
def IsKFacile (k n : ℕ) : Prop := ∃ S : Finset ℕ, IsKFacileWith k S n

theorem isKFacile_def (k n : ℕ) : IsKFacile k n = ∃ S, IsKFacileWith k S n := rfl

@[simp, grind =] theorem isKFacile_iff : IsKFacile k n ↔ ∃ S, IsKFacileWith k S n := Iff.rfl

theorem isKFacile_iff_mem_powersetCard : IsKFacile k n ↔
    0 < n ∧ ∃ S ∈ n.divisors.powersetCard k, σ 1 n = 2 * n + ∏ d ∈ S, d :=
  ⟨fun ⟨S, hp, hs, hc, hσ⟩ ↦ ⟨hp, S, mem_powersetCard.mpr ⟨hs, hc⟩, hσ⟩,
   fun ⟨hp, S, hS, hσ⟩ ↦ ⟨S, hp, (mem_powersetCard.mp hS).1, (mem_powersetCard.mp hS).2, hσ⟩⟩

/-- Computable decidability of `IsKFacile`. -/
instance instDecidableIsKFacile (k n : ℕ) : Decidable (IsKFacile k n) :=
  decidable_of_iff' _ isKFacile_iff_mem_powersetCard

theorem IsKFacile.pos (h : IsKFacile k n) : 0 < n := let ⟨_, hS⟩ := h; hS.pos

/-- Every `k`-facile number is abundant. -/
theorem IsKFacile.abundant (h : IsKFacile k n) : n.Abundant := let ⟨_, hS⟩ := h; hS.abundant

/-- Characterization of `IsKFacile k n` via an injective `k`-tuple of divisors. -/
theorem isKFacile_iff_exists_fin_injective : IsKFacile k n ↔
    0 < n ∧ ∃ f : Fin k → ℕ, Function.Injective f ∧ (∀ i, f i ∈ n.divisors) ∧
      σ 1 n = 2 * n + ∏ i, f i := by
  simp only [isKFacile_iff, isKFacileWith_iff, exists_subset_card_iff_fin_injective]
  exact and_congr_right fun _ ↦ exists_congr fun f ↦ and_congr_right fun hfinj ↦
    and_congr_right fun _ ↦ by rw [prod_image fun a _ b _ hab ↦ hfinj hab]

/-- `n` is `2`-deficient-perfect with witnesses `d₁ ≠ d₂ ∈ n.divisors`: `0 < n` and
`σ 1 n + d₁ + d₂ = 2 * n`. -/
def IsTwoDeficientPerfectWith (d₁ d₂ n : ℕ) : Prop :=
  0 < n ∧ d₁ ∈ n.divisors ∧ d₂ ∈ n.divisors ∧ d₁ ≠ d₂ ∧ σ 1 n + d₁ + d₂ = 2 * n
deriving Decidable

theorem isTwoDeficientPerfectWith_def (d₁ d₂ n : ℕ) : IsTwoDeficientPerfectWith d₁ d₂ n =
    (0 < n ∧ d₁ ∈ n.divisors ∧ d₂ ∈ n.divisors ∧ d₁ ≠ d₂ ∧ σ 1 n + d₁ + d₂ = 2 * n) := rfl

@[simp, grind =] theorem isTwoDeficientPerfectWith_iff : IsTwoDeficientPerfectWith d₁ d₂ n ↔
    0 < n ∧ d₁ ∈ n.divisors ∧ d₂ ∈ n.divisors ∧ d₁ ≠ d₂ ∧ σ 1 n + d₁ + d₂ = 2 * n := Iff.rfl

theorem IsTwoDeficientPerfectWith.pos (h : IsTwoDeficientPerfectWith d₁ d₂ n) : 0 < n := h.1

theorem IsTwoDeficientPerfectWith.left_mem_divisors (h : IsTwoDeficientPerfectWith d₁ d₂ n) :
    d₁ ∈ n.divisors := h.2.1

theorem IsTwoDeficientPerfectWith.right_mem_divisors (h : IsTwoDeficientPerfectWith d₁ d₂ n) :
    d₂ ∈ n.divisors := h.2.2.1

theorem IsTwoDeficientPerfectWith.ne (h : IsTwoDeficientPerfectWith d₁ d₂ n) : d₁ ≠ d₂ := h.2.2.2.1

theorem IsTwoDeficientPerfectWith.sigma_one_add_eq (h : IsTwoDeficientPerfectWith d₁ d₂ n) :
    σ 1 n + d₁ + d₂ = 2 * n := h.2.2.2.2

/-- Symmetry of `IsTwoDeficientPerfectWith` in its two omitted divisors. -/
theorem IsTwoDeficientPerfectWith.symm (h : IsTwoDeficientPerfectWith d₁ d₂ n) :
    IsTwoDeficientPerfectWith d₂ d₁ n :=
  ⟨h.pos, h.right_mem_divisors, h.left_mem_divisors, h.ne.symm, by rw [← h.sigma_one_add_eq]; omega⟩

/-- Every `2`-deficient-perfect witness certifies that `n` is deficient. -/
theorem IsTwoDeficientPerfectWith.deficient (h : IsTwoDeficientPerfectWith d₁ d₂ n) :
    n.Deficient := by
  have := pos_of_mem_divisors h.left_mem_divisors; have := pos_of_mem_divisors h.right_mem_divisors
  rw [deficient_iff_sigma_one_lt_two_mul]; have := h.sigma_one_add_eq; omega

theorem isTwoDeficientPerfectWith_iff_intCast : IsTwoDeficientPerfectWith d₁ d₂ n ↔
    0 < n ∧ d₁ ∈ n.divisors ∧ d₂ ∈ n.divisors ∧ d₁ ≠ d₂ ∧
      (σ 1 n : ℤ) = 2 * (n : ℤ) - (d₁ : ℤ) - (d₂ : ℤ) :=
  ⟨fun ⟨hp, h1, h2, hn, hs⟩ ↦ ⟨hp, h1, h2, hn, by omega⟩,
   fun ⟨hp, h1, h2, hn, hs⟩ ↦ ⟨hp, h1, h2, hn, by omega⟩⟩

/-- `n` is `2`-deficient-perfect if some distinct divisors witness `IsTwoDeficientPerfectWith`. -/
def IsTwoDeficientPerfect (n : ℕ) : Prop := ∃ d₁ d₂ : ℕ, IsTwoDeficientPerfectWith d₁ d₂ n

theorem isTwoDeficientPerfect_def (n : ℕ) :
    IsTwoDeficientPerfect n = ∃ d₁ d₂, IsTwoDeficientPerfectWith d₁ d₂ n := rfl

@[simp, grind =] theorem isTwoDeficientPerfect_iff :
    IsTwoDeficientPerfect n ↔ ∃ d₁ d₂, IsTwoDeficientPerfectWith d₁ d₂ n := Iff.rfl

theorem IsTwoDeficientPerfect.pos (h : IsTwoDeficientPerfect n) : 0 < n := let ⟨_, _, w⟩ := h; w.pos

/-- Every `2`-deficient-perfect number is deficient. -/
theorem IsTwoDeficientPerfect.deficient (h : IsTwoDeficientPerfect n) : n.Deficient :=
  let ⟨_, _, hw⟩ := h; hw.deficient

theorem isTwoDeficientPerfect_iff_exists_intCast : IsTwoDeficientPerfect n ↔
    0 < n ∧ ∃ d₁ ∈ n.divisors, ∃ d₂ ∈ n.divisors, d₁ ≠ d₂ ∧
      (σ 1 n : ℤ) = 2 * (n : ℤ) - (d₁ : ℤ) - (d₂ : ℤ) :=
  ⟨fun ⟨d₁, d₂, hp, h1, h2, hn, hs⟩ ↦ ⟨hp, d₁, h1, d₂, h2, hn, by omega⟩,
   fun ⟨hp, d₁, h1, d₂, h2, hn, hs⟩ ↦ ⟨d₁, d₂, hp, h1, h2, hn, by omega⟩⟩

theorem isTwoDeficientPerfect_iff_exists_sub : IsTwoDeficientPerfect n ↔
    0 < n ∧ ∃ d₁ ∈ n.divisors, ∃ d₂ ∈ n.divisors, d₁ ≠ d₂ ∧ σ 1 n = 2 * n - d₁ - d₂ :=
  ⟨fun ⟨d₁, d₂, hp, h1, h2, hn, hs⟩ ↦ ⟨hp, d₁, h1, d₂, h2, hn, by omega⟩,
   fun ⟨hp, d₁, h1, d₂, h2, hn, hs⟩ ↦ ⟨d₁, d₂, hp, h1, h2, hn, by
     have := le_of_dvd hp (dvd_of_mem_divisors h1); have := le_of_dvd hp (dvd_of_mem_divisors h2)
     omega⟩⟩

/-- Computable decidability of `IsTwoDeficientPerfect`. -/
instance instDecidableIsTwoDeficientPerfect (n : ℕ) : Decidable (IsTwoDeficientPerfect n) :=
  decidable_of_iff' _ isTwoDeficientPerfect_iff_exists_sub

/-- `n` is hybrid `2`-near-perfect with witnesses `d₁ ≠ d₂ ∈ n.divisors`: `0 < n` and
`σ 1 n + d₂ = 2 * n + d₁`. -/
def IsHybridTwoNearPerfectWith (d₁ d₂ n : ℕ) : Prop :=
  0 < n ∧ d₁ ∈ n.divisors ∧ d₂ ∈ n.divisors ∧ d₁ ≠ d₂ ∧ σ 1 n + d₂ = 2 * n + d₁
deriving Decidable

theorem isHybridTwoNearPerfectWith_def (d₁ d₂ n : ℕ) : IsHybridTwoNearPerfectWith d₁ d₂ n =
    (0 < n ∧ d₁ ∈ n.divisors ∧ d₂ ∈ n.divisors ∧ d₁ ≠ d₂ ∧ σ 1 n + d₂ = 2 * n + d₁) := rfl

@[simp, grind =] theorem isHybridTwoNearPerfectWith_iff : IsHybridTwoNearPerfectWith d₁ d₂ n ↔
    0 < n ∧ d₁ ∈ n.divisors ∧ d₂ ∈ n.divisors ∧ d₁ ≠ d₂ ∧ σ 1 n + d₂ = 2 * n + d₁ := Iff.rfl

theorem IsHybridTwoNearPerfectWith.pos (h : IsHybridTwoNearPerfectWith d₁ d₂ n) : 0 < n := h.1

theorem IsHybridTwoNearPerfectWith.left_mem_divisors (h : IsHybridTwoNearPerfectWith d₁ d₂ n) :
    d₁ ∈ n.divisors := h.2.1

theorem IsHybridTwoNearPerfectWith.right_mem_divisors (h : IsHybridTwoNearPerfectWith d₁ d₂ n) :
    d₂ ∈ n.divisors := h.2.2.1

theorem IsHybridTwoNearPerfectWith.ne (h : IsHybridTwoNearPerfectWith d₁ d₂ n) : d₁ ≠ d₂ :=
  h.2.2.2.1

theorem IsHybridTwoNearPerfectWith.eq (h : IsHybridTwoNearPerfectWith d₁ d₂ n) :
    σ 1 n + d₂ = 2 * n + d₁ := h.2.2.2.2

theorem isHybridTwoNearPerfectWith_iff_intCast : IsHybridTwoNearPerfectWith d₁ d₂ n ↔
    0 < n ∧ d₁ ∈ n.divisors ∧ d₂ ∈ n.divisors ∧ d₁ ≠ d₂ ∧
      (σ 1 n : ℤ) = 2 * (n : ℤ) + (d₁ : ℤ) - (d₂ : ℤ) :=
  ⟨fun ⟨hp, h1, h2, hn, hs⟩ ↦ ⟨hp, h1, h2, hn, by omega⟩,
   fun ⟨hp, h1, h2, hn, hs⟩ ↦ ⟨hp, h1, h2, hn, by omega⟩⟩

/-- `n` is hybrid `2`-near-perfect if some distinct divisors witness it. -/
def IsHybridTwoNearPerfect (n : ℕ) : Prop := ∃ d₁ d₂ : ℕ, IsHybridTwoNearPerfectWith d₁ d₂ n

theorem isHybridTwoNearPerfect_def (n : ℕ) :
    IsHybridTwoNearPerfect n = ∃ d₁ d₂, IsHybridTwoNearPerfectWith d₁ d₂ n := rfl

@[simp, grind =] theorem isHybridTwoNearPerfect_iff :
    IsHybridTwoNearPerfect n ↔ ∃ d₁ d₂, IsHybridTwoNearPerfectWith d₁ d₂ n := Iff.rfl

theorem IsHybridTwoNearPerfect.pos (h : IsHybridTwoNearPerfect n) : 0 < n :=
  let ⟨_, _, hw⟩ := h; hw.pos

theorem isHybridTwoNearPerfect_iff_exists_intCast : IsHybridTwoNearPerfect n ↔
    0 < n ∧ ∃ d₁ ∈ n.divisors, ∃ d₂ ∈ n.divisors, d₁ ≠ d₂ ∧
      (σ 1 n : ℤ) = 2 * (n : ℤ) + (d₁ : ℤ) - (d₂ : ℤ) :=
  ⟨fun ⟨d₁, d₂, hp, h1, h2, hn, hs⟩ ↦ ⟨hp, d₁, h1, d₂, h2, hn, by omega⟩,
   fun ⟨hp, d₁, h1, d₂, h2, hn, hs⟩ ↦ ⟨d₁, d₂, hp, h1, h2, hn, by omega⟩⟩

/-- Computable decidability of `IsHybridTwoNearPerfect`. -/
instance instDecidableIsHybridTwoNearPerfect (n : ℕ) : Decidable (IsHybridTwoNearPerfect n) :=
  decidable_of_iff' _ isHybridTwoNearPerfect_iff_exists_intCast

end Predicates

section BridgesAndWitnesses

/-- An abundant number that is not `k`-near-perfect for any `k` is weird. -/
theorem weird_of_abundant_of_forall_not_isKNearPerfect {n : ℕ} (ha : n.Abundant)
    (h : ∀ k, ¬ IsKNearPerfect k n) : n.Weird := by
  refine ⟨ha, fun ⟨hpos, T, hTsub, hTsum⟩ ↦ ?_⟩
  have := Finset.sum_sdiff (f := fun x ↦ x) hTsub
  exact h _ ⟨n.properDivisors \ T, hpos, sdiff_subset.trans properDivisors_subset_divisors, rfl,
    by rw [ArithmeticFunction.sigma_one_apply, sum_divisors_eq_sum_properDivisors_add_self]; omega⟩

/-- Under `σ 1 n < 3 * n`, `n` is weird iff it is abundant and not `k`-near-perfect for any `k`. -/
theorem weird_iff_abundant_and_forall_not_isKNearPerfect_of_sigma_lt {n : ℕ}
    (hσ : σ 1 n < 3 * n) : n.Weird ↔ n.Abundant ∧ ∀ k, ¬ IsKNearPerfect k n := by
  refine ⟨fun hw ↦ ⟨hw.1, fun k ⟨S, hpos, hSsub, _, hS⟩ ↦ ?_⟩,
    fun ⟨ha, h⟩ ↦ weird_of_abundant_of_forall_not_isKNearPerfect ha h⟩
  have hn_notMem : n ∉ S := fun hnS ↦ by
    have := single_le_sum (f := fun x ↦ x) (fun x _ ↦ Nat.zero_le x) hnS; omega
  have hSprop : S ⊆ n.properDivisors := fun d hd ↦ mem_properDivisors.mpr
    ⟨dvd_of_mem_divisors (hSsub hd), lt_of_le_of_ne
      (le_of_dvd hpos (dvd_of_mem_divisors (hSsub hd))) fun e ↦ hn_notMem (e ▸ hd)⟩
  have := Finset.sum_sdiff (f := fun x ↦ x) hSprop
  refine hw.2 ⟨hpos, n.properDivisors \ S, sdiff_subset, ?_⟩
  rw [ArithmeticFunction.sigma_one_apply, sum_divisors_eq_sum_properDivisors_add_self] at hS; omega

/-- The smallest weird number `70` is not `k`-near-perfect for any `k : ℕ`. -/
theorem not_isKNearPerfect_seventy (k : ℕ) : ¬ IsKNearPerfect k 70 :=
  ((weird_iff_abundant_and_forall_not_isKNearPerfect_of_sigma_lt
    (by rw [ArithmeticFunction.sigma_one_apply]; decide)).mp weird_seventy).2 k

/-- No prime power `p ^ m` is `k`-near-perfect for `0 < k`. -/
theorem not_isKNearPerfect_prime_pow {p m k : ℕ} (hp : p.Prime) (hk : 0 < k) :
    ¬ IsKNearPerfect k (p ^ m) := fun h ↦ by
  have := abundant_iff_two_mul_lt_sigma_one.mp (h.abundant hk)
  have := deficient_iff_sigma_one_lt_two_mul.mp (hp.deficient_pow (m := m)); omega

/-- No prime power `p ^ m` is `2`-near-perfect. -/
theorem not_isTwoNearPerfect_prime_pow {p m : ℕ} (hp : p.Prime) : ¬ IsTwoNearPerfect (p ^ m) :=
  isTwoNearPerfect_iff_isKNearPerfect_two.not.mpr (not_isKNearPerfect_prime_pow hp (by decide))

/-- No power of `2` is `2`-near-perfect. -/
theorem not_isTwoNearPerfect_two_pow (k : ℕ) : ¬ IsTwoNearPerfect (2 ^ k) :=
  not_isTwoNearPerfect_prime_pow prime_two

private theorem sigma_one_six : σ 1 6 = 2 * 6 :=
  (show Nat.Perfect 6 by decide).sigma_one_eq_two_mul

/-- `12` is `2`-near-perfect with omitted divisors `1` and `3`. -/
theorem isTwoNearPerfectWith_one_three_twelve : IsTwoNearPerfectWith 1 3 12 := by
  rw [isTwoNearPerfectWith_iff, ArithmeticFunction.sigma_one_apply]; decide

/-- `12` is `2`-near-perfect. -/
theorem isTwoNearPerfect_twelve : IsTwoNearPerfect 12 :=
  ⟨1, 3, isTwoNearPerfectWith_one_three_twelve⟩

/-- `12` is `2`-facile with witness `{1, 4}`. -/
theorem isKFacileWith_two_twelve : IsKFacileWith 2 {1, 4} 12 := by
  rw [isKFacileWith_iff, ArithmeticFunction.sigma_one_apply]; decide

/-- `12` is `2`-facile. -/
theorem isKFacile_two_twelve : IsKFacile 2 12 := ⟨{1, 4}, isKFacileWith_two_twelve⟩

/-- `52` is `2`-deficient-perfect with omitted divisors `2` and `4`. -/
theorem isTwoDeficientPerfectWith_two_four_fifty_two : IsTwoDeficientPerfectWith 2 4 52 := by
  rw [isTwoDeficientPerfectWith_iff, ArithmeticFunction.sigma_one_apply]; decide

/-- `52` is `2`-deficient-perfect. -/
theorem isTwoDeficientPerfect_fifty_two : IsTwoDeficientPerfect 52 :=
  ⟨2, 4, isTwoDeficientPerfectWith_two_four_fifty_two⟩

/-- `2` is hybrid `2`-near-perfect with witnesses `1` and `2`. -/
theorem isHybridTwoNearPerfectWith_one_two_two : IsHybridTwoNearPerfectWith 1 2 2 := by
  rw [isHybridTwoNearPerfectWith_iff, ArithmeticFunction.sigma_one_apply]; decide

/-- `2` is hybrid `2`-near-perfect. -/
theorem isHybridTwoNearPerfect_two : IsHybridTwoNearPerfect 2 :=
  ⟨1, 2, isHybridTwoNearPerfectWith_one_two_two⟩

/-- `6` is `0`-near-perfect. -/
theorem isKNearPerfect_zero_six : IsKNearPerfect 0 6 :=
  isKNearPerfect_zero_iff_perfect.mpr (by decide)

/-- `0` is not `k`-near-perfect for any `k`. -/
theorem not_isKNearPerfect_zero (k : ℕ) : ¬ IsKNearPerfect k 0 := fun h ↦ lt_irrefl 0 h.pos

/-- `0` is not `2`-near-perfect. -/
theorem not_isTwoNearPerfect_zero : ¬ IsTwoNearPerfect 0 := fun h ↦ lt_irrefl 0 h.pos

/-- The perfect number `6` is not `2`-near-perfect. -/
theorem not_isTwoNearPerfect_six : ¬ IsTwoNearPerfect 6 := fun h ↦ by
  have := abundant_iff_two_mul_lt_sigma_one.mp h.abundant; have := sigma_one_six; omega

/-- The perfect number `6` is not `k`-facile for any `k`. -/
theorem not_isKFacile_six (k : ℕ) : ¬ IsKFacile k 6 := fun h ↦ by
  have := abundant_iff_two_mul_lt_sigma_one.mp h.abundant; have := sigma_one_six; omega

/-- The perfect number `6` is not `2`-deficient-perfect. -/
theorem not_isTwoDeficientPerfect_six : ¬ IsTwoDeficientPerfect 6 := fun h ↦ by
  have := deficient_iff_sigma_one_lt_two_mul.mp h.deficient; have := sigma_one_six; omega

/-- The perfect number `6` is not hybrid `2`-near-perfect. -/
theorem not_isHybridTwoNearPerfect_six : ¬ IsHybridTwoNearPerfect 6 := fun ⟨_, _, h⟩ ↦ by
  have := sigma_one_six; have := h.eq; have := h.ne; omega

/-- Non-vacuity and non-triviality witness for `IsKNearPerfect`. -/
theorem exists_isKNearPerfect_and_not : (∃ k n, IsKNearPerfect k n) ∧ ∃ k n, ¬ IsKNearPerfect k n :=
  ⟨⟨2, 12, isTwoNearPerfect_iff_isKNearPerfect_two.mp isTwoNearPerfect_twelve⟩,
    ⟨2, 70, not_isKNearPerfect_seventy 2⟩⟩

/-- Non-vacuity and non-triviality witness for `IsTwoNearPerfect`. -/
theorem exists_isTwoNearPerfect_and_not : (∃ n, IsTwoNearPerfect n) ∧ ∃ n, ¬ IsTwoNearPerfect n :=
  ⟨⟨12, isTwoNearPerfect_twelve⟩, ⟨6, not_isTwoNearPerfect_six⟩⟩

/-- Non-vacuity and non-triviality witness for `IsKFacile`. -/
theorem exists_isKFacile_and_not : (∃ k n, IsKFacile k n) ∧ ∃ k n, ¬ IsKFacile k n :=
  ⟨⟨2, 12, isKFacile_two_twelve⟩, ⟨2, 6, not_isKFacile_six 2⟩⟩

/-- Non-vacuity and non-triviality witness for `IsTwoDeficientPerfect`. -/
theorem exists_isTwoDeficientPerfect_and_not :
    (∃ n, IsTwoDeficientPerfect n) ∧ ∃ n, ¬ IsTwoDeficientPerfect n :=
  ⟨⟨52, isTwoDeficientPerfect_fifty_two⟩, ⟨6, not_isTwoDeficientPerfect_six⟩⟩

/-- Non-vacuity and non-triviality witness for `IsHybridTwoNearPerfect`. -/
theorem exists_isHybridTwoNearPerfect_and_not :
    (∃ n, IsHybridTwoNearPerfect n) ∧ ∃ n, ¬ IsHybridTwoNearPerfect n :=
  ⟨⟨2, isHybridTwoNearPerfect_two⟩, ⟨6, not_isHybridTwoNearPerfect_six⟩⟩

end BridgesAndWitnesses

section OpenConjecture

/-- Canonical open conjecture: every weird natural number is even. -/
def WeirdNumbersEvenConjecture : Prop := ∀ n : ℕ, n.Weird → Even n

/-- Definitional equality for `WeirdNumbersEvenConjecture`. -/
theorem weirdNumbersEvenConjecture_def :
    WeirdNumbersEvenConjecture = (∀ n : ℕ, n.Weird → Even n) := rfl

/-- Equivalence unfolding `WeirdNumbersEvenConjecture`. -/
theorem weirdNumbersEvenConjecture_iff :
    WeirdNumbersEvenConjecture ↔ ∀ n : ℕ, n.Weird → Even n := Iff.rfl

/-- Equivalent formulation of `WeirdNumbersEvenConjecture`: no odd weird number exists. -/
theorem weirdNumbersEvenConjecture_iff_not_exists_odd :
    WeirdNumbersEvenConjecture ↔ ¬ ∃ n : ℕ, Odd n ∧ n.Weird :=
  ⟨fun h ⟨n, hodd, hw⟩ ↦ Nat.not_even_iff_odd.mpr hodd (h n hw),
   fun h n hw ↦ by by_contra hne; exact h ⟨n, Nat.not_even_iff_odd.mp hne, hw⟩⟩

/-- Conditional on `WeirdNumbersEvenConjecture`, any abundant number that is not `k`-near-perfect
for every `k` is even. -/
theorem even_of_forall_not_isKNearPerfect_of_weirdNumbersEvenConjecture
    (hconj : WeirdNumbersEvenConjecture) {n : ℕ} (ha : n.Abundant)
    (h : ∀ k, ¬ IsKNearPerfect k n) : Even n :=
  hconj n (weird_of_abundant_of_forall_not_isKNearPerfect ha h)

end OpenConjecture

section PrimePowerAbundancy

private theorem prod_factorization_self {n : ℕ} (hn : n ≠ 0) :
    ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
  simpa [Finsupp.prod, support_factorization] using prod_factorization_pow_eq_self hn

/-- Rational closed form for `σ 1 (p ^ m)`. -/
theorem sigma_one_prime_pow_eq_div_rat {p : ℕ} (hp : p.Prime) (m : ℕ) :
    (σ 1 (p ^ m) : ℚ) = ((p : ℚ) ^ (m + 1) - 1) / ((p : ℚ) - 1) := by
  rw [ArithmeticFunction.sigma_one_apply_prime_pow hp, Nat.cast_sum]; simp only [Nat.cast_pow]
  exact geom_sum_eq (by exact_mod_cast hp.ne_one) (m + 1)

/-- Closed form `σ 1 (2 ^ k) = 2 ^ (k + 1) - 1`. -/
theorem sigma_one_two_pow_eq (k : ℕ) : σ 1 (2 ^ k) = 2 ^ (k + 1) - 1 := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [ArithmeticFunction.sigma_prime_pow_succ prime_two m, pow_one, ih, pow_succ']
    have : 1 ≤ 2 ^ (m + 1) := one_le_pow₀ (by decide); omega

/-- No power of `2` is `2`-deficient-perfect with any witness pair `(d₁, d₂)`. -/
theorem not_isTwoDeficientPerfectWith_two_pow {d₁ d₂ k : ℕ} :
    ¬ IsTwoDeficientPerfectWith d₁ d₂ (2 ^ k) := fun h ↦ by
  have := pos_of_mem_divisors h.left_mem_divisors; have := pos_of_mem_divisors h.right_mem_divisors
  have heq := h.sigma_one_add_eq; rw [sigma_one_two_pow_eq, pow_succ'] at heq
  have : 1 ≤ 2 * 2 ^ k := by have := one_le_pow₀ (a := 2) (n := k) (by decide); omega
  omega

/-- No power of `2` is `2`-deficient-perfect. -/
theorem not_isTwoDeficientPerfect_two_pow (k : ℕ) : ¬ IsTwoDeficientPerfect (2 ^ k) :=
  fun ⟨_, _, h⟩ ↦ not_isTwoDeficientPerfectWith_two_pow h

/-- Formula for `σ 1 (2 ^ k * p ^ m)` when `p` is an odd prime. -/
theorem sigma_one_two_pow_mul_odd_prime_pow {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (k m : ℕ) :
    σ 1 (2 ^ k * p ^ m) = (2 ^ (k + 1) - 1) * ∑ i ∈ range (m + 1), p ^ i := by
  have hcop : (2 ^ k).Coprime (p ^ m) := (prime_two.coprime_iff_not_dvd.mpr fun hd ↦
    hp2 ((prime_dvd_prime_iff_eq prime_two hp).mp hd).symm).pow k m
  rw [hcop.sigma_one_mul, sigma_one_two_pow_eq, ArithmeticFunction.sigma_one_apply_prime_pow hp]

/-- Multiplicative geometric-sum formula for `σ 1` on a product of distinct prime powers. -/
theorem sigma_one_prod_prime_pow_eq_prod_geom_sum {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    (f : ℕ → ℕ) : σ 1 (∏ p ∈ S, p ^ f p) = ∏ p ∈ S, ∑ i ∈ range (f p + 1), p ^ i := by
  rw [sigma_one_prod_prime_pow hS f]
  exact prod_congr rfl fun p hp ↦ ArithmeticFunction.sigma_one_apply_prime_pow (hS p hp)

/-- Multiplicative rational closed form for `σ 1` on a product of distinct prime powers. -/
theorem sigma_one_prod_prime_pow_eq_prod_div_rat {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    (f : ℕ → ℕ) :
    (σ 1 (∏ p ∈ S, p ^ f p) : ℚ) = ∏ p ∈ S, ((p : ℚ) ^ (f p + 1) - 1) / ((p : ℚ) - 1) := by
  rw [sigma_one_prod_prime_pow hS f, Nat.cast_prod]
  exact prod_congr rfl fun p hp ↦ sigma_one_prime_pow_eq_div_rat (hS p hp) (f p)

/-- Geometric-sum factorization of `σ 1 n` over `n.primeFactors` for nonzero `n`. -/
theorem sigma_one_eq_prod_primeFactors_geom_sum {n : ℕ} (hn : n ≠ 0) :
    σ 1 n = ∏ p ∈ n.primeFactors, ∑ i ∈ range (n.factorization p + 1), p ^ i := by
  conv_lhs => rw [← prod_factorization_self hn]
  exact sigma_one_prod_prime_pow_eq_prod_geom_sum (fun p hp ↦ prime_of_mem_primeFactors hp) _

/-- Strict rational upper bound on the abundancy index of a prime power `p ^ m`. -/
theorem sigma_one_prime_pow_div_lt_rat {p : ℕ} (hp : p.Prime) (m : ℕ) :
    (σ 1 (p ^ m) : ℚ) / (p ^ m : ℚ) < (p : ℚ) / ((p : ℚ) - 1) := by
  have hsub : (0 : ℚ) < (p : ℚ) - 1 := sub_pos.mpr (by exact_mod_cast hp.one_lt)
  rw [sigma_one_prime_pow_eq_div_rat hp m, div_div,
    div_lt_div_iff₀ (mul_pos hsub (pow_pos (by exact_mod_cast hp.pos) m)) hsub, _root_.pow_succ']
  nlinarith

/-- Strict real upper bound on the abundancy index of a prime power `p ^ m`. -/
theorem sigma_one_prime_pow_div_lt_real {p : ℕ} (hp : p.Prime) (m : ℕ) :
    (σ 1 (p ^ m) : ℝ) / (p ^ m : ℝ) < (p : ℝ) / ((p : ℝ) - 1) := by
  simpa only [Rat.cast_div, Rat.cast_natCast, Rat.cast_pow, Rat.cast_sub, Rat.cast_one] using
    (Rat.cast_lt (K := ℝ)).mpr (sigma_one_prime_pow_div_lt_rat hp m)

private theorem sigma_one_prime_pow_div_eq_real {p : ℕ} (hp : p.Prime) (m : ℕ) :
    (σ 1 (p ^ m) : ℝ) / (p ^ m : ℝ) = ((p : ℝ) - ((p : ℝ)⁻¹) ^ m) / ((p : ℝ) - 1) := by
  have hrat : (σ 1 (p ^ m) : ℝ) = ((p : ℝ) ^ (m + 1) - 1) / ((p : ℝ) - 1) := by
    simpa only [Rat.cast_div, Rat.cast_natCast, Rat.cast_pow, Rat.cast_sub, Rat.cast_one] using
      congr_arg ((↑) : ℚ → ℝ) (sigma_one_prime_pow_eq_div_rat hp m)
  rw [hrat, inv_pow]
  field_simp [Nat.cast_ne_zero.mpr hp.ne_zero, sub_ne_zero.mpr (Nat.cast_ne_one.mpr hp.ne_one)]
  ring

/-- As `m → ∞`, the abundancy index `σ 1 (p ^ m) / p ^ m` converges to `p / (p - 1)`. -/
theorem tendsto_sigma_one_prime_pow_div {p : ℕ} (hp : p.Prime) :
    Tendsto (fun m : ℕ ↦ (σ 1 (p ^ m) : ℝ) / (p ^ m : ℝ))
      atTop (𝓝 ((p : ℝ) / ((p : ℝ) - 1))) := by
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr (by linarith))
    (inv_lt_one_of_one_lt₀ hp1)
  simpa only [sub_zero, ← sigma_one_prime_pow_div_eq_real hp] using
    (tendsto_const_nhds (x := (p : ℝ)).sub hpow).div_const ((p : ℝ) - 1)

/-- The supremum of `σ 1 (p ^ m) / p ^ m` over `m ≥ 1` equals `p / (p - 1)`. -/
theorem sSup_image_Ici_one_sigma_one_prime_pow_div {p : ℕ} (hp : p.Prime) :
    sSup ((fun m : ℕ ↦ (σ 1 (p ^ m) : ℝ) / (p ^ m : ℝ)) '' Set.Ici 1) =
      (p : ℝ) / ((p : ℝ) - 1) := by
  have hle : ∀ y ∈ (fun m : ℕ ↦ (σ 1 (p ^ m) : ℝ) / (p ^ m : ℝ)) '' Set.Ici 1,
      y ≤ (p : ℝ) / ((p : ℝ) - 1) := by
    rintro _ ⟨m, -, rfl⟩; exact (sigma_one_prime_pow_div_lt_real hp m).le
  exact le_antisymm (csSup_le ⟨_, 1, Set.mem_Ici.mpr le_rfl, rfl⟩ hle)
    (le_of_tendsto (tendsto_sigma_one_prime_pow_div hp)
      (Filter.eventually_atTop.mpr ⟨1, fun m hm ↦ le_csSup ⟨_, hle⟩ ⟨m, hm, rfl⟩⟩))

/-- For every nonzero `n`, `σ 1 n / n ≤ ∏ p ∈ n.primeFactors, p / (p - 1)`. -/
theorem sigma_one_div_le_prod_primeFactors {n : ℕ} (hn : n ≠ 0) :
    (σ 1 n : ℝ) / (n : ℝ) ≤ ∏ p ∈ n.primeFactors, (p : ℝ) / ((p : ℝ) - 1) := by
  have hprimes : ∀ p ∈ n.primeFactors, p.Prime := fun p hp ↦ prime_of_mem_primeFactors hp
  rw [show (σ 1 n : ℝ) / (n : ℝ) = ∏ p ∈ n.primeFactors,
      (σ 1 (p ^ n.factorization p) : ℝ) / ((p ^ n.factorization p : ℕ) : ℝ) by
    conv_lhs => rw [← prod_factorization_self hn, sigma_one_prod_prime_pow hprimes]
    push_cast; rw [Finset.prod_div_distrib]]
  exact Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun p hp ↦ by
    simpa only [Nat.cast_pow] using (sigma_one_prime_pow_div_lt_real (hprimes p hp) _).le

/-- For every `n ≥ 2`, `σ 1 n / n < ∏ p ∈ n.primeFactors, p / (p - 1)`. -/
theorem sigma_one_div_lt_prod_primeFactors {n : ℕ} (hn : 2 ≤ n) :
    (σ 1 n : ℝ) / (n : ℝ) < ∏ p ∈ n.primeFactors, (p : ℝ) / ((p : ℝ) - 1) := by
  have hn0 : n ≠ 0 := by omega
  have hprimes : ∀ p ∈ n.primeFactors, p.Prime := fun p hp ↦ prime_of_mem_primeFactors hp
  rw [show (σ 1 n : ℝ) / (n : ℝ) = ∏ p ∈ n.primeFactors,
      (σ 1 (p ^ n.factorization p) : ℝ) / ((p ^ n.factorization p : ℕ) : ℝ) by
    conv_lhs => rw [← prod_factorization_self hn0, sigma_one_prod_prime_pow hprimes]
    push_cast; rw [Finset.prod_div_distrib]]
  obtain ⟨q, hq⟩ := (Nat.nonempty_primeFactors (n := n)).mpr (by omega)
  rw [← Finset.mul_prod_erase _ _ hq, ← Finset.mul_prod_erase _ _ hq]
  have hprod_le : ∏ p ∈ n.primeFactors.erase q,
      (σ 1 (p ^ n.factorization p) : ℝ) / ((p ^ n.factorization p : ℕ) : ℝ) ≤
      ∏ p ∈ n.primeFactors.erase q, (p : ℝ) / ((p : ℝ) - 1) :=
    Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun p hp ↦ by
      simpa only [Nat.cast_pow] using
        (sigma_one_prime_pow_div_lt_real (hprimes p (mem_of_mem_erase hp)) _).le
  have hprod_pos : (0 : ℝ) < ∏ p ∈ n.primeFactors.erase q, (p : ℝ) / ((p : ℝ) - 1) :=
    Finset.prod_pos fun p hp ↦ by
      have hp' := hprimes p (mem_of_mem_erase hp)
      exact _root_.div_pos (Nat.cast_pos.mpr hp'.pos) (sub_pos.mpr (Nat.one_lt_cast.mpr hp'.one_lt))
  have hq_lt : (σ 1 (q ^ n.factorization q) : ℝ) / ((q ^ n.factorization q : ℕ) : ℝ) <
      (q : ℝ) / ((q : ℝ) - 1) := by
    simpa only [Nat.cast_pow] using sigma_one_prime_pow_div_lt_real (hprimes q hq) _
  exact (mul_le_mul_of_nonneg_left hprod_le (by positivity)).trans_lt
    (mul_lt_mul_of_pos_right hq_lt hprod_pos)

/-- As `m → ∞`, the abundancy index of `∏ p ∈ S, p ^ m` converges to `∏ p ∈ S, p / (p - 1)`. -/
theorem tendsto_sigma_one_prod_pow_div {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    Tendsto (fun m : ℕ ↦ (σ 1 (∏ p ∈ S, p ^ m) : ℝ) / ((∏ p ∈ S, p ^ m : ℕ) : ℝ))
      atTop (𝓝 (∏ p ∈ S, (p : ℝ) / ((p : ℝ) - 1))) :=
  (show (fun m : ℕ ↦ (σ 1 (∏ p ∈ S, p ^ m) : ℝ) / ((∏ p ∈ S, p ^ m : ℕ) : ℝ)) =
      fun m : ℕ ↦ ∏ p ∈ S, (σ 1 (p ^ m) : ℝ) / (p ^ m : ℝ) by
    ext m; rw [sigma_one_prod_prime_pow hS (fun _ ↦ m)]; push_cast; rw [Finset.prod_div_distrib]) ▸
    tendsto_finsetProd S fun p hp ↦ tendsto_sigma_one_prime_pow_div (hS p hp)

/-- Sharpness: for any finite set of primes `S` and `C : ℝ`, `σ 1 n / n ≤ C` holds for all
nonzero `n` with `n.primeFactors = S` iff `∏ p ∈ S, p / (p - 1) ≤ C`. -/
theorem forall_primeFactors_eq_sigma_one_div_le_iff {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    {C : ℝ} : (∀ n : ℕ, n ≠ 0 → n.primeFactors = S → (σ 1 n : ℝ) / (n : ℝ) ≤ C) ↔
      ∏ p ∈ S, (p : ℝ) / ((p : ℝ) - 1) ≤ C := by
  refine ⟨fun h ↦ le_of_tendsto
    ((tendsto_sigma_one_prod_pow_div hS).comp (tendsto_add_atTop_nat 1))
    (Filter.Eventually.of_forall fun m ↦ ?_), fun hC n hn hpf ↦
      (hpf ▸ sigma_one_div_le_prod_primeFactors hn).trans hC⟩
  have hne : (∏ p ∈ S, p ^ (m + 1)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p hp ↦ pow_ne_zero _ (hS p hp).ne_zero
  refine h _ hne ?_
  rw [Finset.prod_pow, primeFactors_pow _ (succ_ne_zero m), primeFactors_prod hS]

/-- The function `x ↦ x / (x - 1)` is strictly antitone on `(1, ∞)`. -/
theorem strictAntiOn_div_sub_one : StrictAntiOn (fun x : ℝ ↦ x / (x - 1)) (Set.Ioi 1) := by
  intro x hx y hy hxy; simp only [Set.mem_Ioi] at hx hy
  rw [div_lt_div_iff₀ (sub_pos.mpr hy) (sub_pos.mpr hx)]; nlinarith

private theorem div_pred_le {p c : ℕ} (hp : p.Prime) (hc : 1 < c) (hcp : c ≤ p) :
    (p : ℝ) / ((p : ℝ) - 1) ≤ (c : ℝ) / ((c : ℝ) - 1) := by
  have hc1 : (1 : ℝ) < c := by exact_mod_cast hc
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  exact strictAntiOn_div_sub_one.antitoneOn (Set.mem_Ioi.mpr hc1) (Set.mem_Ioi.mpr hp1)
    (by exact_mod_cast hcp)

/-- For distinct odd primes `p` and `q`, `(p / (p - 1)) * (q / (q - 1)) ≤ 15 / 8`. -/
theorem mul_div_pred_le_15_div_8_of_odd_primes {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp2 : p ≠ 2) (hq2 : q ≠ 2) (hpq : p ≠ q) :
    ((p : ℝ) / ((p : ℝ) - 1)) * ((q : ℝ) / ((q : ℝ) - 1)) ≤ 15 / 8 := by
  have aux : ∀ {u v : ℕ}, u.Prime → v.Prime → u ≠ 2 → u < v →
      ((u : ℝ) / ((u : ℝ) - 1)) * ((v : ℝ) / ((v : ℝ) - 1)) ≤ 15 / 8 := by
    intro u v hu hv hu2 huv
    have hu3 : 3 ≤ u := by have := hu.two_le; omega
    have hv5 : 5 ≤ v := by have : v ≠ 4 := fun e ↦ absurd (e ▸ hv) (by decide); omega
    have hnn : (0 : ℝ) ≤ (v : ℝ) / ((v : ℝ) - 1) :=
      div_nonneg (Nat.cast_nonneg v) (sub_nonneg.mpr (by exact_mod_cast hv.one_lt.le))
    have := mul_le_mul (div_pred_le hu (by decide) hu3) (div_pred_le hv (by decide) hv5)
      hnn (by norm_num); norm_num at this ⊢; linarith
  exact (lt_or_gt_of_ne hpq).elim (aux hp hq hp2)
    fun hgt ↦ by rw [mul_comm]; exact aux hq hp hq2 hgt

/-- For any odd primes `p, q` and exponents `a, b`, the abundancy index of `p ^ a * q ^ b` is
strictly less than `15 / 8`. -/
theorem sigma_one_odd_prime_pow_mul_div_lt_15_div_8 {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp2 : p ≠ 2) (hq2 : q ≠ 2) (a b : ℕ) :
    (σ 1 (p ^ a * q ^ b) : ℝ) / ((p ^ a * q ^ b : ℕ) : ℝ) < 15 / 8 := by
  by_cases hpq : p = q
  · subst hpq; rw [← pow_add]
    have h1 : (σ 1 (p ^ (a + b)) : ℝ) / ((p ^ (a + b) : ℕ) : ℝ) < (p : ℝ) / ((p : ℝ) - 1) := by
      simpa only [Nat.cast_pow] using sigma_one_prime_pow_div_lt_real hp (a + b)
    have h2 := div_pred_le hp (by decide : 1 < 3) (by have := hp.two_le; omega)
    norm_num at h2; linarith
  · have hcop : (p ^ a).Coprime (q ^ b) :=
      (hp.coprime_iff_not_dvd.mpr fun hd ↦ hpq ((prime_dvd_prime_iff_eq hp hq).mp hd)).pow a b
    rw [show (σ 1 (p ^ a * q ^ b) : ℝ) / ((p ^ a * q ^ b : ℕ) : ℝ) =
      ((σ 1 (p ^ a) : ℝ) / (p ^ a : ℝ)) * ((σ 1 (q ^ b) : ℝ) / (q ^ b : ℝ)) by
      rw [hcop.sigma_one_mul]; push_cast; ring]
    have hq_pos : (0 : ℝ) < (q : ℝ) / ((q : ℝ) - 1) :=
      _root_.div_pos (by exact_mod_cast hq.pos) (sub_pos.mpr (by exact_mod_cast hq.one_lt))
    exact (mul_lt_mul_of_nonneg_of_pos (sigma_one_prime_pow_div_lt_real hp a)
      (sigma_one_prime_pow_div_lt_real hq b).le (by positivity) hq_pos).trans_le
      (mul_div_pred_le_15_div_8_of_odd_primes hp hq hp2 hq2 hpq)

/-- No product `p ^ a * q ^ b` of two odd prime powers is abundant. -/
theorem not_abundant_odd_prime_pow_mul {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp2 : p ≠ 2) (hq2 : q ≠ 2) (a b : ℕ) : ¬ (p ^ a * q ^ b).Abundant := fun ha ↦ by
  have : (2 : ℝ) * ((p ^ a * q ^ b : ℕ) : ℝ) < (σ 1 (p ^ a * q ^ b) : ℝ) := by
    exact_mod_cast abundant_iff_two_mul_lt_sigma_one.mp ha
  have hpos : (0 : ℝ) < ((p ^ a * q ^ b : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (mul_pos (pow_pos hp.pos a) (pow_pos hq.pos b))
  have := (div_lt_iff₀ hpos).mp (sigma_one_odd_prime_pow_mul_div_lt_15_div_8 hp hq hp2 hq2 a b)
  linarith

/-- No product `p ^ a * q ^ b` of two odd prime powers is `2`-near-perfect. -/
theorem not_isTwoNearPerfect_odd_prime_pow_mul {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp2 : p ≠ 2) (hq2 : q ≠ 2) (a b : ℕ) : ¬ IsTwoNearPerfect (p ^ a * q ^ b) :=
  fun h ↦ not_abundant_odd_prime_pow_mul hp hq hp2 hq2 a b h.abundant

/-- No odd natural number with exactly two distinct prime factors is abundant. -/
theorem not_abundant_of_odd_of_card_primeFactors_eq_two {n : ℕ} (hodd : Odd n)
    (hcard : n.primeFactors.card = 2) : ¬ n.Abundant := by
  have hn0 : n ≠ 0 := by rintro rfl; simp at hcard
  obtain ⟨p, q, hpq, hpf⟩ := card_eq_two.mp hcard
  have mem (r : ℕ) (hr : r ∈ ({p, q} : Finset ℕ)) : r.Prime ∧ r ≠ 2 :=
    ⟨prime_of_mem_primeFactors (hpf ▸ hr), fun h ↦ Nat.not_even_iff_odd.mpr hodd
      (even_iff_two_dvd.mpr (dvd_of_mem_primeFactors (h ▸ hpf ▸ hr)))⟩
  have ⟨hp, hp2⟩ := mem p (by simp); have ⟨hq, hq2⟩ := mem q (by simp)
  rw [show n = p ^ n.factorization p * q ^ n.factorization q by
    conv_lhs => rw [← prod_factorization_self hn0, hpf, prod_pair hpq]]
  exact not_abundant_odd_prime_pow_mul hp hq hp2 hq2 _ _

/-- No odd natural number with exactly two distinct prime factors is `2`-near-perfect. -/
theorem not_isTwoNearPerfect_of_odd_of_card_primeFactors_eq_two {n : ℕ} (hodd : Odd n)
    (hcard : n.primeFactors.card = 2) : ¬ IsTwoNearPerfect n :=
  fun h ↦ not_abundant_of_odd_of_card_primeFactors_eq_two hodd hcard h.abundant

/-- Every `2`-near-perfect number with exactly two distinct prime factors is even. -/
theorem even_of_isTwoNearPerfect_of_card_primeFactors_eq_two {n : ℕ} (hn : IsTwoNearPerfect n)
    (hcard : n.primeFactors.card = 2) : Even n := by
  by_contra hne
  exact not_isTwoNearPerfect_of_odd_of_card_primeFactors_eq_two
    (Nat.not_even_iff_odd.mp hne) hcard hn

/-- Every even natural number with exactly two distinct prime factors has the form `2 ^ k * p ^ m`
with `p` an odd prime and `1 ≤ k`, `1 ≤ m`. -/
theorem exists_two_pow_mul_odd_prime_pow_of_even {n : ℕ} (heven : Even n)
    (hcard : n.primeFactors.card = 2) :
    ∃ p k m : ℕ, p.Prime ∧ p ≠ 2 ∧ 1 ≤ k ∧ 1 ≤ m ∧ n = 2 ^ k * p ^ m := by
  have hn0 : n ≠ 0 := by rintro rfl; simp at hcard
  have h2mem : 2 ∈ n.primeFactors :=
    mem_primeFactors.mpr ⟨prime_two, even_iff_two_dvd.mp heven, hn0⟩
  obtain ⟨p, hp_eq⟩ := card_eq_one.mp (show (n.primeFactors.erase 2).card = 1 by
    rw [card_erase_of_mem h2mem, hcard])
  have hpf : n.primeFactors = {2, p} := by rw [← insert_erase h2mem, hp_eq]
  have hp2 : p ≠ 2 := fun h ↦ (mem_erase.mp (hp_eq ▸ mem_singleton_self p)).1 h
  have hpm : p ∈ n.primeFactors := hpf ▸ by simp
  refine ⟨p, n.factorization 2, n.factorization p, prime_of_mem_primeFactors hpm, hp2,
    Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (support_factorization n ▸ h2mem)),
    Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (support_factorization n ▸ hpm)), ?_⟩
  conv_lhs => rw [← prod_factorization_self hn0, hpf, prod_pair hp2.symm]

/-- Every `2`-near-perfect number with exactly two distinct prime factors has the form
`2 ^ k * p ^ m` with `p` an odd prime and `1 ≤ k`, `1 ≤ m`. -/
theorem exists_two_pow_mul_odd_prime_pow_of_isTwoNearPerfect {n : ℕ} (hn : IsTwoNearPerfect n)
    (hcard : n.primeFactors.card = 2) :
    ∃ p k m : ℕ, p.Prime ∧ p ≠ 2 ∧ 1 ≤ k ∧ 1 ≤ m ∧ n = 2 ^ k * p ^ m :=
  exists_two_pow_mul_odd_prime_pow_of_even
    (even_of_isTwoNearPerfect_of_card_primeFactors_eq_two hn hcard) hcard

end PrimePowerAbundancy

section PadicTwoGeomSum

private theorem geom_sum_mul_nat (p a b : ℕ) :
    ∑ i ∈ range (a * b), p ^ i = (∑ i ∈ range a, p ^ i) * ∑ j ∈ range b, (p ^ a) ^ j := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [mul_add_one, sum_range_add, ih, sum_range_succ, mul_add]; congr 1
    rw [show ∑ i ∈ range a, p ^ (a * b + i) = ∑ i ∈ range a, (p ^ a) ^ b * p ^ i from
      sum_congr rfl fun i _ ↦ by rw [pow_add, pow_mul], ← mul_sum, mul_comm]

private theorem geom_sum_odd_mod_two {b : ℕ} (hb : Odd b) (k : ℕ) :
    (∑ i ∈ range k, b ^ i) % 2 = k % 2 := by
  induction k with
  | zero => simp
  | succ k ih => rw [sum_range_succ, Nat.add_mod, ih, odd_iff.mp hb.pow]; omega

private theorem geom_sum_ne_zero_of_odd {p k : ℕ} (hp : Odd p) (hk : 0 < k) :
    (∑ i ∈ range k, p ^ i) ≠ 0 :=
  (Finset.sum_pos (fun i _ ↦ pow_pos (by obtain ⟨r, rfl⟩ := hp; omega) i)
    (nonempty_range_iff.mpr hk.ne')).ne'

private theorem multiplicity_two_sq_add_one {q : ℕ} (hq : Odd q) :
    multiplicity 2 (q ^ 2 + 1) = 1 := by
  obtain ⟨r, rfl⟩ := hq
  refine multiplicity_eq_of_dvd_of_not_dvd ⟨2 * r ^ 2 + 2 * r + 1, by ring⟩ fun ⟨c, hc⟩ ↦ ?_
  have : (2 * r + 1) ^ 2 + 1 = 4 * (r ^ 2 + r) + 2 := by ring
  omega

private theorem multiplicity_two_geom_sum_two_pow {p : ℕ} (hp : Odd p) (t : ℕ) :
    multiplicity 2 (∑ i ∈ range (2 ^ (t + 1)), p ^ i) = multiplicity 2 (p + 1) + t := by
  induction t with
  | zero => simp [show ∑ i ∈ range 2, p ^ i = p + 1 by simp [sum_range_succ, add_comm]]
  | succ t ih =>
    rw [show 2 ^ (t + 1 + 1) = 2 ^ (t + 1) * 2 by ring, geom_sum_mul_nat,
      show ∑ j ∈ range 2, (p ^ 2 ^ (t + 1)) ^ j = (p ^ 2 ^ t) ^ 2 + 1 by
        rw [sum_range_succ, sum_range_one, pow_zero, pow_one, add_comm]
        congr 1; rw [← pow_mul, mul_comm, pow_succ']]
    have hfin : FiniteMultiplicity 2
        ((∑ i ∈ range (2 ^ (t + 1)), p ^ i) * ((p ^ 2 ^ t) ^ 2 + 1)) :=
      Nat.finiteMultiplicity_iff.mpr ⟨by decide, Nat.pos_of_ne_zero (mul_ne_zero
        (geom_sum_ne_zero_of_odd hp (by positivity)) (succ_ne_zero _))⟩
    rw [multiplicity_mul prime_two.prime hfin, ih, multiplicity_two_sq_add_one hp.pow]; omega

/-- 2-adic lifting-the-exponent identity (additive form) for geometric sums of odd integers with
odd upper index: `v₂(∑ i ∈ range (m + 1), p ^ i) + 1 = v₂(m + 1) + v₂(p + 1)`. -/
theorem padicValNat_two_geom_sum_odd_add_one {p m : ℕ} (hp : Odd p) (hm : Odd m) :
    padicValNat 2 (∑ i ∈ range (m + 1), p ^ i) + 1 =
      padicValNat 2 (m + 1) + padicValNat 2 (p + 1) := by
  rw [Nat.padicValNat_def, Nat.padicValNat_def, Nat.padicValNat_def]
  set x := multiplicity 2 (m + 1); set y := (m + 1).divMaxPow 2
  have hm1_even : 2 ∣ m + 1 := by obtain ⟨r, rfl⟩ := hm; exact ⟨r + 1, by omega⟩
  have hx_pos : 1 ≤ x := by
    by_contra hx0
    exact (Nat.multiplicity_eq_zero_iff.mp (show multiplicity 2 (m + 1) = 0 by omega)).elim
      (by omega) fun h ↦ h.elim (by omega) fun hn ↦ hn hm1_even
  obtain ⟨t, ht⟩ : ∃ t, x = t + 1 := ⟨x - 1, by omega⟩
  have hy_odd : Odd y := Nat.not_even_iff_odd.mp fun he ↦
    not_dvd_divMaxPow (by decide) (succ_ne_zero m) (even_iff_two_dvd.mp he)
  have hS_odd : Odd (∑ j ∈ range y, (p ^ 2 ^ x) ^ j) := by
    rw [odd_iff, geom_sum_odd_mod_two hp.pow, odd_iff.mp hy_odd]
  have hb0 : (∑ j ∈ range y, (p ^ 2 ^ x) ^ j) ≠ 0 := fun h0 ↦ absurd (h0 ▸ hS_odd) (by decide)
  have hfin : FiniteMultiplicity 2
      ((∑ i ∈ range (2 ^ x), p ^ i) * ∑ j ∈ range y, (p ^ 2 ^ x) ^ j) :=
    Nat.finiteMultiplicity_iff.mpr ⟨by decide, Nat.pos_of_ne_zero
      (mul_ne_zero (geom_sum_ne_zero_of_odd hp (by positivity)) hb0)⟩
  have hv_y : multiplicity 2 (∑ j ∈ range y, (p ^ 2 ^ x) ^ j) = 0 :=
    Nat.multiplicity_eq_zero_iff.mpr <| Or.inr <| Or.inr fun hd ↦
      Nat.not_even_iff_odd.mpr hS_odd (even_iff_two_dvd.mpr hd)
  rw [show ∑ i ∈ range (m + 1), p ^ i =
    (∑ i ∈ range (2 ^ x), p ^ i) * ∑ j ∈ range y, (p ^ 2 ^ x) ^ j by
      rw [← pow_multiplicity_mul_divMaxPow 2 (m + 1), geom_sum_mul_nat],
    multiplicity_mul prime_two.prime hfin, hv_y, add_zero, ht,
    multiplicity_two_geom_sum_two_pow hp t]; omega

/-- 2-adic lifting-the-exponent identity for geometric sums of odd integers with odd upper index:
`v₂(∑ i ∈ range (m + 1), p ^ i) = v₂(m + 1) + v₂(p + 1) - 1`. -/
theorem padicValNat_two_geom_sum_odd {p m : ℕ} (hp : Odd p) (hm : Odd m) :
    padicValNat 2 (∑ i ∈ range (m + 1), p ^ i) =
      padicValNat 2 (m + 1) + padicValNat 2 (p + 1) - 1 := by
  have := padicValNat_two_geom_sum_odd_add_one hp hm; omega

end PadicTwoGeomSum

section TwoPowMulOddPrimePow

variable {p k m d₁ d₂ : ℕ}

/-- Characterization of the divisors of `2 ^ k * p ^ m` for any prime `p`. -/
theorem mem_divisors_two_pow_mul_prime_pow {d : ℕ} (hp : p.Prime) :
    d ∈ (2 ^ k * p ^ m).divisors ↔ ∃ a ≤ k, ∃ b ≤ m, d = 2 ^ a * p ^ b := by
  have hne : 2 ^ k * p ^ m ≠ 0 := mul_ne_zero (pow_ne_zero k (by decide)) (pow_ne_zero m hp.ne_zero)
  rw [mem_divisors]
  refine ⟨fun ⟨hdvd, _⟩ ↦ ?_, fun ⟨a, ha, b, hb, hd⟩ ↦
    ⟨hd ▸ mul_dvd_mul (pow_dvd_pow 2 ha) (pow_dvd_pow p hb), hne⟩⟩
  obtain ⟨u, v, hu, hv, rfl⟩ := Nat.dvd_mul.mp hdvd
  obtain ⟨a, ha, rfl⟩ := (Nat.dvd_prime_pow prime_two).mp hu
  obtain ⟨b, hb, rfl⟩ := (Nat.dvd_prime_pow hp).mp hv; exact ⟨a, ha, b, hb, rfl⟩

/-- Unique representation of `2 ^ a * p ^ b` for an odd prime `p`. -/
theorem two_pow_mul_odd_prime_pow_inj_iff (hp : p.Prime) (hp2 : p ≠ 2) {a₁ b₁ a₂ b₂ : ℕ} :
    2 ^ a₁ * p ^ b₁ = 2 ^ a₂ * p ^ b₂ ↔ a₁ = a₂ ∧ b₁ = b₂ := by
  refine ⟨fun h ↦ ?_, fun ⟨h1, h2⟩ ↦ by rw [h1, h2]⟩
  have hfac (q a b : ℕ) : (2 ^ a * p ^ b).factorization q =
      (Finsupp.single 2 a) q + (Finsupp.single p b) q := by
    rw [Nat.factorization_mul (pow_ne_zero a (by decide)) (pow_ne_zero b hp.ne_zero),
      add_apply, prime_two.factorization_pow, hp.factorization_pow]
  have h2 := congr_arg (fun x ↦ x.factorization 2) h
  have hp' := congr_arg (fun x ↦ x.factorization p) h
  simp only [hfac, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hp2.symm,
    Finsupp.single_eq_of_ne hp2, add_zero, zero_add] at h2 hp'
  exact ⟨h2, hp'⟩

/-- Left-exponent injectivity of `(a, b) ↦ 2 ^ a * p ^ b` for an odd prime `p`. -/
theorem two_pow_mul_odd_prime_pow_left_inj (hp : p.Prime) (hp2 : p ≠ 2) {a₁ a₂ b₁ b₂ : ℕ}
    (h : 2 ^ a₁ * p ^ b₁ = 2 ^ a₂ * p ^ b₂) : a₁ = a₂ :=
  ((two_pow_mul_odd_prime_pow_inj_iff hp hp2).mp h).1

/-- Right-exponent injectivity of `(a, b) ↦ 2 ^ a * p ^ b` for an odd prime `p`. -/
theorem two_pow_mul_odd_prime_pow_right_inj (hp : p.Prime) (hp2 : p ≠ 2) {a₁ a₂ b₁ b₂ : ℕ}
    (h : 2 ^ a₁ * p ^ b₁ = 2 ^ a₂ * p ^ b₂) : b₁ = b₂ :=
  ((two_pow_mul_odd_prime_pow_inj_iff hp hp2).mp h).2

/-- If `2 ^ k * p ^ m` is `2`-near-perfect, then `p ≠ 2`. -/
theorem IsTwoNearPerfect.ne_two_of_two_pow_mul_pow (h : IsTwoNearPerfect (2 ^ k * p ^ m)) :
    p ≠ 2 := by rintro rfl; rw [← pow_add] at h; exact not_isTwoNearPerfect_two_pow (k + m) h

/-- If `2 ^ k * p ^ m` is `2`-near-perfect with `p` prime, then `1 ≤ k`. -/
theorem IsTwoNearPerfect.one_le_two_exp (hp : p.Prime) (h : IsTwoNearPerfect (2 ^ k * p ^ m)) :
    1 ≤ k := by
  by_contra hk; rw [show k = 0 by omega, pow_zero, one_mul] at h
  exact not_isTwoNearPerfect_prime_pow hp h

/-- If `2 ^ k * p ^ m` is `2`-near-perfect, then `1 ≤ m`. -/
theorem IsTwoNearPerfect.one_le_prime_exp (h : IsTwoNearPerfect (2 ^ k * p ^ m)) : 1 ≤ m := by
  by_contra hm; rw [show m = 0 by omega, pow_zero, mul_one] at h
  exact not_isTwoNearPerfect_two_pow k h

/-- If `IsTwoNearPerfectWith d₁ d₂ (2 ^ k * p ^ m)` with `p` prime, then `1 ≤ k`. -/
theorem IsTwoNearPerfectWith.one_le_two_exp (hp : p.Prime)
    (h : IsTwoNearPerfectWith d₁ d₂ (2 ^ k * p ^ m)) : 1 ≤ k :=
  (show IsTwoNearPerfect (2 ^ k * p ^ m) from ⟨d₁, d₂, h⟩).one_le_two_exp hp

/-- If `IsTwoNearPerfectWith d₁ d₂ (2 ^ k * p ^ m)`, then `1 ≤ m`. -/
theorem IsTwoNearPerfectWith.one_le_prime_exp
    (h : IsTwoNearPerfectWith d₁ d₂ (2 ^ k * p ^ m)) : 1 ≤ m :=
  (show IsTwoNearPerfect (2 ^ k * p ^ m) from ⟨d₁, d₂, h⟩).one_le_prime_exp

/-- Basic divisor-sum equation for `IsTwoNearPerfectWith d₁ d₂ (2 ^ k * p ^ m)`. -/
theorem IsTwoNearPerfectWith.two_pow_mul_odd_prime_pow_basic_eq (hp : p.Prime) (hp2 : p ≠ 2)
    (h : IsTwoNearPerfectWith d₁ d₂ (2 ^ k * p ^ m)) :
    (2 ^ (k + 1) - 1) * ∑ i ∈ range (m + 1), p ^ i = 2 ^ (k + 1) * p ^ m + d₁ + d₂ := by
  have heq := h.sigma_one_eq; rw [sigma_one_two_pow_mul_odd_prime_pow hp hp2 k m] at heq
  have : 2 * (2 ^ k * p ^ m) = 2 ^ (k + 1) * p ^ m := by ring
  omega

/-- Equivalence between `IsTwoNearPerfectWith d₁ d₂ (2 ^ k * p ^ m)` and the basic geometric
divisor-sum equation. -/
theorem isTwoNearPerfectWith_two_pow_mul_odd_prime_pow_iff_basic_eq (hp : p.Prime) (hp2 : p ≠ 2) :
    IsTwoNearPerfectWith d₁ d₂ (2 ^ k * p ^ m) ↔
      d₁ ∈ (2 ^ k * p ^ m).divisors ∧ d₂ ∈ (2 ^ k * p ^ m).divisors ∧ d₁ ≠ d₂ ∧
        (2 ^ (k + 1) - 1) * ∑ i ∈ range (m + 1), p ^ i = 2 ^ (k + 1) * p ^ m + d₁ + d₂ := by
  have hpos : 0 < 2 ^ k * p ^ m := mul_pos (pow_pos (by decide) k) (pow_pos hp.pos m)
  rw [isTwoNearPerfectWith_iff, sigma_one_two_pow_mul_odd_prime_pow hp hp2 k m,
    show 2 * (2 ^ k * p ^ m) = 2 ^ (k + 1) * p ^ m by ring]; simp [hpos]

/-- Truncated geometric equation obtained by cancelling `2 ^ (k + 1) * p ^ m`. -/
theorem IsTwoNearPerfectWith.two_pow_mul_odd_prime_pow_pred_geom_eq (hp : p.Prime) (hp2 : p ≠ 2)
    (h : IsTwoNearPerfectWith d₁ d₂ (2 ^ k * p ^ m)) :
    (2 ^ (k + 1) - 1) * ∑ i ∈ range m, p ^ i = p ^ m + d₁ + d₂ := by
  have hbasic := h.two_pow_mul_odd_prime_pow_basic_eq hp hp2; rw [sum_range_succ, mul_add] at hbasic
  have : (2 ^ (k + 1) - 1) * p ^ m + p ^ m = 2 ^ (k + 1) * p ^ m := by
    rw [← add_one_mul, Nat.sub_add_cancel (one_le_pow₀ (by decide))]
  omega

/-- Rational quotient equation for `IsTwoNearPerfectWith d₁ d₂ (2 ^ k * p ^ m)`:
`((2 ^ (k + 1) - 1) * (p ^ m - 1)) / (p - 1) = p ^ m + d₁ + d₂`. -/
theorem IsTwoNearPerfectWith.two_pow_mul_odd_prime_pow_div_eq_rat (hp : p.Prime) (hp2 : p ≠ 2)
    (h : IsTwoNearPerfectWith d₁ d₂ (2 ^ k * p ^ m)) :
    (((2 : ℚ) ^ (k + 1) - 1) * ((p : ℚ) ^ m - 1)) / ((p : ℚ) - 1) =
      (p : ℚ) ^ m + (d₁ : ℚ) + (d₂ : ℚ) := by
  have hpred := h.two_pow_mul_odd_prime_pow_pred_geom_eq hp hp2
  rw [mul_div_assoc, ← geom_sum_eq (by exact_mod_cast hp.ne_one) m]
  have hcast : (((2 ^ (k + 1) - 1) * ∑ i ∈ range m, p ^ i : ℕ) : ℚ) =
      ((p ^ m + d₁ + d₂ : ℕ) : ℚ) := by exact_mod_cast hpred
  rw [Nat.cast_mul, Nat.cast_sub (one_le_pow₀ (by decide)), Nat.cast_pow, Nat.cast_ofNat,
    Nat.cast_one, Nat.cast_sum] at hcast
  simpa only [Nat.cast_pow, Nat.cast_add] using hcast

/-- Equivalent integer geometric-sum equation for `IsTwoNearPerfectWith d₁ d₂ (2 ^ k * p ^ m)`:
`(2 ^ (k + 1) - p) * ∑ i ∈ range m, p ^ i = 1 + d₁ + d₂`. -/
theorem IsTwoNearPerfectWith.two_pow_mul_odd_prime_pow_equiv_int_eq (hp : p.Prime) (hp2 : p ≠ 2)
    (h : IsTwoNearPerfectWith d₁ d₂ (2 ^ k * p ^ m)) :
    ((2 : ℤ) ^ (k + 1) - (p : ℤ)) * ∑ i ∈ range m, (p : ℤ) ^ i = 1 + (d₁ : ℤ) + (d₂ : ℤ) := by
  have hpred := h.two_pow_mul_odd_prime_pow_pred_geom_eq hp hp2
  have hpred_z : ((2 : ℤ) ^ (k + 1) - 1) * ∑ i ∈ range m, (p : ℤ) ^ i =
      (p : ℤ) ^ m + (d₁ : ℤ) + (d₂ : ℤ) := by
    zify [one_le_pow₀ (show 1 ≤ 2 by decide)] at hpred; exact hpred
  have hgeom : ((p : ℤ) - 1) * ∑ i ∈ range m, (p : ℤ) ^ i = (p : ℤ) ^ m - 1 := by
    rw [mul_comm]; exact geom_sum_mul (p : ℤ) m
  have : ((2 : ℤ) ^ (k + 1) - (p : ℤ)) * ∑ i ∈ range m, (p : ℤ) ^ i =
      ((2 : ℤ) ^ (k + 1) - 1) * ∑ i ∈ range m, (p : ℤ) ^ i -
        ((p : ℤ) - 1) * ∑ i ∈ range m, (p : ℤ) ^ i := by ring
  linarith

/-- Any `2`-near-perfect number `2 ^ k * p ^ m` (`p` odd prime) satisfies `p < 2 ^ (k + 1)`. -/
theorem IsTwoNearPerfectWith.prime_lt_two_pow_succ (hp : p.Prime) (hp2 : p ≠ 2)
    (h : IsTwoNearPerfectWith d₁ d₂ (2 ^ k * p ^ m)) : p < 2 ^ (k + 1) := by
  have hm : 1 ≤ m := h.one_le_prime_exp
  have hsum : (0 : ℤ) < ∑ i ∈ range m, (p : ℤ) ^ i :=
    Finset.sum_pos (fun i _ ↦ pow_pos (by exact_mod_cast hp.pos) i)
      (nonempty_range_iff.mpr (by omega))
  have heq := h.two_pow_mul_odd_prime_pow_equiv_int_eq hp hp2
  have hrhs : (0 : ℤ) < 1 + (d₁ : ℤ) + (d₂ : ℤ) := by positivity
  exact_mod_cast (show (p : ℤ) < (2 : ℤ) ^ (k + 1) by nlinarith)

/-- Natural-number geometric-sum equation for `IsTwoNearPerfectWith d₁ d₂ (2 ^ k * p ^ m)`:
`(2 ^ (k + 1) - p) * ∑ i ∈ range m, p ^ i = 1 + d₁ + d₂`. -/
theorem IsTwoNearPerfectWith.two_pow_mul_odd_prime_pow_equiv_eq (hp : p.Prime) (hp2 : p ≠ 2)
    (h : IsTwoNearPerfectWith d₁ d₂ (2 ^ k * p ^ m)) :
    (2 ^ (k + 1) - p) * ∑ i ∈ range m, p ^ i = 1 + d₁ + d₂ := by
  have heq := h.two_pow_mul_odd_prime_pow_equiv_int_eq hp hp2
  zify [(h.prime_lt_two_pow_succ hp hp2).le]; exact heq

/-- Equivalence between `IsTwoNearPerfectWith d₁ d₂ (2 ^ k * p ^ m)` and the integer equation
`(2 ^ (k + 1) - p) * ∑ i ∈ range m, p ^ i = 1 + d₁ + d₂`. -/
theorem isTwoNearPerfectWith_two_pow_mul_odd_prime_pow_iff_equiv_int_eq (hp : p.Prime)
    (hp2 : p ≠ 2) :
    IsTwoNearPerfectWith d₁ d₂ (2 ^ k * p ^ m) ↔
      d₁ ∈ (2 ^ k * p ^ m).divisors ∧ d₂ ∈ (2 ^ k * p ^ m).divisors ∧ d₁ ≠ d₂ ∧
        ((2 : ℤ) ^ (k + 1) - (p : ℤ)) * ∑ i ∈ range m, (p : ℤ) ^ i =
          1 + (d₁ : ℤ) + (d₂ : ℤ) := by
  refine ⟨fun h ↦ ⟨h.left_mem_divisors, h.right_mem_divisors, h.ne,
    h.two_pow_mul_odd_prime_pow_equiv_int_eq hp hp2⟩, fun ⟨hd₁, hd₂, hne, heq⟩ ↦ ?_⟩
  rw [isTwoNearPerfectWith_two_pow_mul_odd_prime_pow_iff_basic_eq hp hp2]
  refine ⟨hd₁, hd₂, hne, ?_⟩
  have hgeom : ((p : ℤ) - 1) * ∑ i ∈ range m, (p : ℤ) ^ i = (p : ℤ) ^ m - 1 := by
    rw [mul_comm]; exact geom_sum_mul (p : ℤ) m
  zify [one_le_pow₀ (show 1 ≤ 2 by decide)]
  rw [sum_range_succ]
  calc
    ((2 : ℤ) ^ (k + 1) - 1) * (∑ i ∈ range m, (p : ℤ) ^ i + (p : ℤ) ^ m) =
        ((2 : ℤ) ^ (k + 1) - (p : ℤ)) * ∑ i ∈ range m, (p : ℤ) ^ i +
          ((p : ℤ) - 1) * ∑ i ∈ range m, (p : ℤ) ^ i +
          ((2 : ℤ) ^ (k + 1) - 1) * (p : ℤ) ^ m := by ring
    _ = (1 + (d₁ : ℤ) + (d₂ : ℤ)) + ((p : ℤ) ^ m - 1) +
          ((2 : ℤ) ^ (k + 1) - 1) * (p : ℤ) ^ m := by rw [heq, hgeom]
    _ = (2 : ℤ) ^ (k + 1) * (p : ℤ) ^ m + (d₁ : ℤ) + (d₂ : ℤ) := by ring

/-- Equivalence between `IsTwoNearPerfectWith d₁ d₂ (2 ^ k * p ^ m)` and the natural-number
equation `(2 ^ (k + 1) - p) * ∑ i ∈ range m, p ^ i = 1 + d₁ + d₂`. -/
theorem isTwoNearPerfectWith_two_pow_mul_odd_prime_pow_iff_equiv_eq (hp : p.Prime) (hp2 : p ≠ 2) :
    IsTwoNearPerfectWith d₁ d₂ (2 ^ k * p ^ m) ↔
      d₁ ∈ (2 ^ k * p ^ m).divisors ∧ d₂ ∈ (2 ^ k * p ^ m).divisors ∧ d₁ ≠ d₂ ∧
        (2 ^ (k + 1) - p) * ∑ i ∈ range m, p ^ i = 1 + d₁ + d₂ := by
  refine ⟨fun h ↦ ⟨h.left_mem_divisors, h.right_mem_divisors, h.ne,
    h.two_pow_mul_odd_prime_pow_equiv_eq hp hp2⟩, fun ⟨hd₁, hd₂, hne, heq⟩ ↦ ?_⟩
  rw [isTwoNearPerfectWith_two_pow_mul_odd_prime_pow_iff_equiv_int_eq hp hp2]
  have hle : p ≤ 2 ^ (k + 1) := by
    by_contra hgt; rw [Nat.sub_eq_zero_of_le (by omega), zero_mul] at heq; omega
  refine ⟨hd₁, hd₂, hne, ?_⟩
  zify [hle] at heq; exact heq

/-- Integer Ren–Chen equation for `IsTwoNearPerfectWith d₁ d₂ (2 ^ k * p ^ m)`:
`(2 ^ (k + 1) - p) * p ^ m = (p - 1) * (d₁ + d₂) + 2 ^ (k + 1) - 1`. -/
theorem IsTwoNearPerfectWith.two_pow_mul_odd_prime_pow_ren_chen_int_eq (hp : p.Prime)
    (hp2 : p ≠ 2) (h : IsTwoNearPerfectWith d₁ d₂ (2 ^ k * p ^ m)) :
    ((2 : ℤ) ^ (k + 1) - (p : ℤ)) * (p : ℤ) ^ m =
      ((p : ℤ) - 1) * ((d₁ : ℤ) + (d₂ : ℤ)) + (2 : ℤ) ^ (k + 1) - 1 := by
  have heq := h.two_pow_mul_odd_prime_pow_equiv_int_eq hp hp2
  have hgeom : ((p : ℤ) - 1) * ∑ i ∈ range m, (p : ℤ) ^ i = (p : ℤ) ^ m - 1 := by
    rw [mul_comm]; exact geom_sum_mul (p : ℤ) m
  have hmul := congr_arg (((p : ℤ) - 1) * ·) heq
  have hcomm : ((p : ℤ) - 1) * (((2 : ℤ) ^ (k + 1) - (p : ℤ)) * ∑ i ∈ range m, (p : ℤ) ^ i) =
      ((2 : ℤ) ^ (k + 1) - (p : ℤ)) * (((p : ℤ) - 1) * ∑ i ∈ range m, (p : ℤ) ^ i) := by ring
  rw [hcomm, hgeom] at hmul
  linarith

/-- Natural-number Ren–Chen equation for `IsTwoNearPerfectWith d₁ d₂ (2 ^ k * p ^ m)`:
`(2 ^ (k + 1) - p) * p ^ m = (p - 1) * (d₁ + d₂) + (2 ^ (k + 1) - 1)`. -/
theorem IsTwoNearPerfectWith.two_pow_mul_odd_prime_pow_ren_chen_eq (hp : p.Prime)
    (hp2 : p ≠ 2) (h : IsTwoNearPerfectWith d₁ d₂ (2 ^ k * p ^ m)) :
    (2 ^ (k + 1) - p) * p ^ m = (p - 1) * (d₁ + d₂) + (2 ^ (k + 1) - 1) := by
  have heq := h.two_pow_mul_odd_prime_pow_ren_chen_int_eq hp hp2
  zify [(h.prime_lt_two_pow_succ hp hp2).le, hp.one_lt.le,
    one_le_pow₀ (show 1 ≤ 2 by decide)]
  linarith

/-- Equivalence between `IsTwoNearPerfectWith d₁ d₂ (2 ^ k * p ^ m)` and the natural-number
Ren–Chen equation `(2 ^ (k + 1) - p) * p ^ m = (p - 1) * (d₁ + d₂) + (2 ^ (k + 1) - 1)`. -/
theorem isTwoNearPerfectWith_two_pow_mul_odd_prime_pow_iff_ren_chen_eq (hp : p.Prime)
    (hp2 : p ≠ 2) :
    IsTwoNearPerfectWith d₁ d₂ (2 ^ k * p ^ m) ↔
      d₁ ∈ (2 ^ k * p ^ m).divisors ∧ d₂ ∈ (2 ^ k * p ^ m).divisors ∧ d₁ ≠ d₂ ∧
        (2 ^ (k + 1) - p) * p ^ m = (p - 1) * (d₁ + d₂) + (2 ^ (k + 1) - 1) := by
  refine ⟨fun h ↦ ⟨h.left_mem_divisors, h.right_mem_divisors, h.ne,
    h.two_pow_mul_odd_prime_pow_ren_chen_eq hp hp2⟩, fun ⟨hd₁, hd₂, hne, heq⟩ ↦ ?_⟩
  rw [isTwoNearPerfectWith_two_pow_mul_odd_prime_pow_iff_equiv_int_eq hp hp2]
  have h2 : 2 ≤ 2 ^ (k + 1) := by
    rw [pow_succ']; have := one_le_pow₀ (a := 2) (n := k) (by decide); omega
  have hle : p ≤ 2 ^ (k + 1) := by
    by_contra hgt; rw [Nat.sub_eq_zero_of_le (by omega), zero_mul] at heq; omega
  refine ⟨hd₁, hd₂, hne, ?_⟩
  have hgeom : ((p : ℤ) - 1) * ∑ i ∈ range m, (p : ℤ) ^ i = (p : ℤ) ^ m - 1 := by
    rw [mul_comm]; exact geom_sum_mul (p : ℤ) m
  have heqz : ((2 : ℤ) ^ (k + 1) - (p : ℤ)) * (p : ℤ) ^ m =
      ((p : ℤ) - 1) * ((d₁ : ℤ) + (d₂ : ℤ)) + (2 : ℤ) ^ (k + 1) - 1 := by
    zify [hle, hp.one_lt.le, show 1 ≤ 2 ^ (k + 1) by omega] at heq; linarith
  apply mul_left_cancel₀ (sub_ne_zero.mpr (by exact_mod_cast hp.ne_one) : ((p : ℤ) - 1) ≠ 0)
  calc
    ((p : ℤ) - 1) * (((2 : ℤ) ^ (k + 1) - (p : ℤ)) * ∑ i ∈ range m, (p : ℤ) ^ i) =
        ((2 : ℤ) ^ (k + 1) - (p : ℤ)) * (((p : ℤ) - 1) * ∑ i ∈ range m, (p : ℤ) ^ i) := by ring
    _ = ((2 : ℤ) ^ (k + 1) - (p : ℤ)) * ((p : ℤ) ^ m - 1) := by rw [hgeom]
    _ = ((p : ℤ) - 1) * (1 + (d₁ : ℤ) + (d₂ : ℤ)) := by linarith

private theorem two_pow_mul_odd_prime_pow_add_mod_two (hp : p.Prime) (hp2 : p ≠ 2)
    (h : IsTwoNearPerfectWith d₁ d₂ (2 ^ k * p ^ m)) : (d₁ + d₂) % 2 = (m + 1) % 2 := by
  have h2_even : (2 ^ (k + 1)) % 2 = 0 := by rw [pow_succ']; exact mul_mod_right 2 _
  have : 1 ≤ 2 ^ (k + 1) := one_le_pow₀ (by decide)
  have hmod := congr_arg (· % 2) (h.two_pow_mul_odd_prime_pow_basic_eq hp hp2)
  rw [Nat.mul_mod, show (2 ^ (k + 1) - 1) % 2 = 1 by omega,
    geom_sum_odd_mod_two (hp.odd_of_ne_two hp2) (m + 1), one_mul, Nat.mod_mod] at hmod
  have : (2 ^ (k + 1) * p ^ m) % 2 = 0 := by rw [Nat.mul_mod, h2_even, zero_mul, Nat.zero_mod]
  omega

/-- Parity law for odd exponent `m`: `d₁` and `d₂` have the same parity. -/
theorem IsTwoNearPerfectWith.even_iff_even_of_odd (hp : p.Prime) (hp2 : p ≠ 2) (hm : Odd m)
    (h : IsTwoNearPerfectWith d₁ d₂ (2 ^ k * p ^ m)) : Even d₁ ↔ Even d₂ := by
  have := two_pow_mul_odd_prime_pow_add_mod_two hp hp2 h
  rw [odd_iff] at hm; rw [even_iff, even_iff]; omega

/-- Parity law for odd exponent `m`: `d₁` is odd iff `d₂` is odd. -/
theorem IsTwoNearPerfectWith.odd_iff_odd_of_odd (hp : p.Prime) (hp2 : p ≠ 2) (hm : Odd m)
    (h : IsTwoNearPerfectWith d₁ d₂ (2 ^ k * p ^ m)) : Odd d₁ ↔ Odd d₂ := by
  rw [← Nat.not_even_iff_odd, ← Nat.not_even_iff_odd]
  exact not_congr (h.even_iff_even_of_odd hp hp2 hm)

/-- Parity law for odd exponent `m`: `d₁ % 2 = d₂ % 2`. -/
theorem IsTwoNearPerfectWith.mod_two_eq_of_odd (hp : p.Prime) (hp2 : p ≠ 2) (hm : Odd m)
    (h : IsTwoNearPerfectWith d₁ d₂ (2 ^ k * p ^ m)) : d₁ % 2 = d₂ % 2 := by
  have := two_pow_mul_odd_prime_pow_add_mod_two hp hp2 h; rw [odd_iff] at hm; omega

/-- Parity law for odd exponent `m`: `d₁ + d₂` is even. -/
theorem IsTwoNearPerfectWith.even_add_of_odd (hp : p.Prime) (hp2 : p ≠ 2) (hm : Odd m)
    (h : IsTwoNearPerfectWith d₁ d₂ (2 ^ k * p ^ m)) : Even (d₁ + d₂) := by
  have := two_pow_mul_odd_prime_pow_add_mod_two hp hp2 h
  rw [odd_iff] at hm; rw [even_iff]; omega

/-- Parity law for even exponent `m`: `d₁` and `d₂` have opposite parity. -/
theorem IsTwoNearPerfectWith.even_iff_odd_of_even (hp : p.Prime) (hp2 : p ≠ 2) (hm : Even m)
    (h : IsTwoNearPerfectWith d₁ d₂ (2 ^ k * p ^ m)) : Even d₁ ↔ Odd d₂ := by
  have := two_pow_mul_odd_prime_pow_add_mod_two hp hp2 h
  rw [even_iff] at hm; rw [even_iff, odd_iff]; omega

/-- Parity law for even exponent `m`: `d₁` is odd iff `d₂` is even. -/
theorem IsTwoNearPerfectWith.odd_iff_even_of_even (hp : p.Prime) (hp2 : p ≠ 2) (hm : Even m)
    (h : IsTwoNearPerfectWith d₁ d₂ (2 ^ k * p ^ m)) : Odd d₁ ↔ Even d₂ :=
  (h.symm.even_iff_odd_of_even hp hp2 hm).symm

/-- Parity law for even exponent `m`: `d₁ % 2 ≠ d₂ % 2`. -/
theorem IsTwoNearPerfectWith.mod_two_ne_of_even (hp : p.Prime) (hp2 : p ≠ 2) (hm : Even m)
    (h : IsTwoNearPerfectWith d₁ d₂ (2 ^ k * p ^ m)) : d₁ % 2 ≠ d₂ % 2 := by
  have := two_pow_mul_odd_prime_pow_add_mod_two hp hp2 h; rw [even_iff] at hm; omega

/-- Parity law for even exponent `m`: `d₁ + d₂` is odd. -/
theorem IsTwoNearPerfectWith.odd_add_of_even (hp : p.Prime) (hp2 : p ≠ 2) (hm : Even m)
    (h : IsTwoNearPerfectWith d₁ d₂ (2 ^ k * p ^ m)) : Odd (d₁ + d₂) := by
  have := two_pow_mul_odd_prime_pow_add_mod_two hp hp2 h
  rw [even_iff] at hm; rw [odd_iff]; omega

/-- Every prime `p` is coprime to `∑ i ∈ range (n + 1), p ^ i`. -/
theorem coprime_prime_geom_sum_succ {n : ℕ} (hp : p.Prime) :
    p.Coprime (∑ i ∈ range (n + 1), p ^ i) := by
  rw [← ArithmeticFunction.sigma_one_apply_prime_pow (i := n) hp]; exact hp.coprime_sigma_one_pow n

end TwoPowMulOddPrimePow

end Nat
