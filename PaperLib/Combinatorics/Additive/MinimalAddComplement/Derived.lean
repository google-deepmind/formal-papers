module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Algebra.Group.Submonoid.Operations
public import Mathlib.Order.Interval.Finset.Fin

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Group.Submonoid.BigOperators
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Nat.ModEq

/-!
# Brauer's Sequential Prefix-GCD Derived Bounds and Endpoint Bounds

This module defines Brauer's endpoint-product bounds (`Nat.brauerPosBound`,
`Nat.brauerFrobeniusBound`) and Brauer's sequential greatest-common-divisor derived bounds
(`Nat.brauerPosDerivedBound`, `Nat.brauerDerivedBound`) on finite tuples of natural numbers, and
proves by induction on the number of generators that every sufficiently large multiple of the
overall greatest common divisor admits a representation as a strictly positive or non-negative
integer linear combination of the generators, under standard Lean axioms.

Given a nonempty tuple `a : Fin (m + 1) → ℕ` with prefix greatest common divisors
`d_j = (Finset.Iic j).gcd a`, Brauer's positive derived bound is
`Nat.brauerPosDerivedBound a = ∑ j : Fin m, a j.succ * (d_{j.castSucc} / d_{j.succ})`,
and Brauer's derived Frobenius bound is
`Nat.brauerDerivedBound a = Nat.brauerPosDerivedBound a - ∑ i : Fin (m + 1), a i`.
For arbitrary (unordered, not necessarily coprime) positive integers `a : Fin (m + 1) → ℕ`,
every `n > Nat.brauerPosDerivedBound a` divisible by `Finset.univ.gcd a` can be written as
`∑ i, a i * x i = n` with `0 < x i` for all `i`
(`Nat.exists_pos_linear_combination_of_gt_brauerPosDerivedBound`), and every
`n > Nat.brauerDerivedBound a` divisible by `Finset.univ.gcd a` belongs to
`AddSubmonoid.closure (Set.range a)` (`Nat.mem_closure_of_gt_brauerDerivedBound`).

## Main declarations

- `Nat.brauerPosBound`, `Nat.brauerPosBound_def`, `Nat.brauerPosBound_add_first_add_last`:
  Brauer's positive linear combination bound `(∑ i : Fin k, a i.succ.castSucc) + a 0 * a_last`.
- `Nat.brauerFrobeniusBound`, `Nat.brauerFrobeniusBound_def`,
  `Nat.brauerFrobeniusBound_eq_mul_sub_sub`: Brauer's Frobenius bound
  `brauerPosBound a - ∑ i, a i = a 0 * a_last - a 0 - a_last`.
- `Nat.brauerPosDerivedBound`, `Nat.brauerPosDerivedBound_def`,
  `Nat.brauerPosDerivedBound_fin_one`: sequential prefix-gcd derived bound for strictly positive
  integer linear combinations.
- `Nat.brauerDerivedBound`, `Nat.brauerDerivedBound_def`, `Nat.brauerDerivedBound_fin_one`,
  `Nat.brauerDerivedBound_eq_sum_sub_first`: sequential prefix-gcd derived bound for non-negative
  integer linear combinations.
- `Nat.exists_pos_linear_combination_of_gt_brauerPosDerivedBound`: inductive representability
  above `Nat.brauerPosDerivedBound a` with strictly positive coefficients.
- `Nat.exists_pos_linear_combination_iff_mem_closure_range`: coefficient shift equivalence
  between strictly positive linear combinations and membership in
  `AddSubmonoid.closure (Set.range a)`.
- `Nat.mem_closure_of_gt_brauerDerivedBound`,
  `Nat.mem_closure_of_gt_brauerDerivedBound_of_gcd_eq_one`: inductive submonoid membership above
  `Nat.brauerDerivedBound a` and its coprime specialization.

## References

* Min Tang, Wenjing He, *On a problem of minimal additive complements for not eventually
  periodic $S$-difference sets*, arXiv:2607.27059 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Nat

/-! ### 1. Brauer's positive and Frobenius endpoint bounds on `Fin`-indexed tuples -/

/-- **Brauer's positive linear combination bound** for a tuple `a : Fin (k + 2) → ℕ` of at least two
natural numbers: the sum of the strictly interior entries plus the product of the first and last
entries, `(∑ i : Fin k, a i.succ.castSucc) + a 0 * a (Fin.last (k + 1))`. -/
def brauerPosBound {k : ℕ} (a : Fin (k + 2) → ℕ) : ℕ :=
  (∑ i : Fin k, a i.succ.castSucc) + a 0 * a (Fin.last (k + 1))

/-- Definitional unfolding of `Nat.brauerPosBound`. -/
theorem brauerPosBound_def {k : ℕ} (a : Fin (k + 2) → ℕ) :
    brauerPosBound a = (∑ i : Fin k, a i.succ.castSucc) + a 0 * a (Fin.last (k + 1)) :=
  rfl

private lemma sum_fin_add_two {k : ℕ} (a : Fin (k + 2) → ℕ) :
    ∑ i : Fin (k + 2), a i =
      a 0 + (∑ i : Fin k, a i.succ.castSucc) + a (Fin.last (k + 1)) := by
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ]
  rfl

/-- Adding the first and last entries to `Nat.brauerPosBound a` yields the full sum of `a` plus the
endpoint product `a 0 * a (Fin.last (k + 1))`. -/
theorem brauerPosBound_add_first_add_last {k : ℕ} (a : Fin (k + 2) → ℕ) :
    brauerPosBound a + a 0 + a (Fin.last (k + 1)) =
      (∑ i : Fin (k + 2), a i) + a 0 * a (Fin.last (k + 1)) := by
  rw [brauerPosBound_def, sum_fin_add_two]
  omega

/-- **Brauer's Frobenius bound** for non-negative integer linear combinations of a tuple
`a : Fin (k + 2) → ℕ`, obtained from `Nat.brauerPosBound a` by subtracting the full generator sum
`∑ i : Fin (k + 2), a i`. -/
def brauerFrobeniusBound {k : ℕ} (a : Fin (k + 2) → ℕ) : ℕ :=
  brauerPosBound a - ∑ i : Fin (k + 2), a i

/-- Definitional unfolding of `Nat.brauerFrobeniusBound`. -/
theorem brauerFrobeniusBound_def {k : ℕ} (a : Fin (k + 2) → ℕ) :
    brauerFrobeniusBound a = brauerPosBound a - ∑ i : Fin (k + 2), a i :=
  rfl

/-- The interior generator sum cancels identically from `Nat.brauerFrobeniusBound a`, leaving the
endpoint Sylvester expression `a 0 * a (Fin.last (k + 1)) - a 0 - a (Fin.last (k + 1))`. -/
theorem brauerFrobeniusBound_eq_mul_sub_sub {k : ℕ} (a : Fin (k + 2) → ℕ) :
    brauerFrobeniusBound a =
      a 0 * a (Fin.last (k + 1)) - a 0 - a (Fin.last (k + 1)) := by
  rw [brauerFrobeniusBound_def, brauerPosBound_def, sum_fin_add_two]
  omega

/-! ### 2. Sequential prefix-gcd derived bounds and inductive representability -/

/-- **Brauer's positive derived bound** for a nonempty tuple `a : Fin (m + 1) → ℕ`, defined from the
prefix greatest common divisors `d_j = (Finset.Iic j).gcd a` by
`∑ j : Fin m, a j.succ * (d_{j.castSucc} / d_{j.succ})`. -/
def brauerPosDerivedBound {m : ℕ} (a : Fin (m + 1) → ℕ) : ℕ :=
  ∑ j : Fin m, a j.succ * ((Finset.Iic j.castSucc).gcd a / (Finset.Iic j.succ).gcd a)

/-- Definitional unfolding of `Nat.brauerPosDerivedBound`. -/
theorem brauerPosDerivedBound_def {m : ℕ} (a : Fin (m + 1) → ℕ) :
    brauerPosDerivedBound a =
      ∑ j : Fin m, a j.succ * ((Finset.Iic j.castSucc).gcd a / (Finset.Iic j.succ).gcd a) :=
  rfl

/-- **Brauer's derived Frobenius bound** for non-negative integer linear combinations of a nonempty
tuple `a : Fin (m + 1) → ℕ`: `brauerPosDerivedBound a - ∑ i : Fin (m + 1), a i`. -/
def brauerDerivedBound {m : ℕ} (a : Fin (m + 1) → ℕ) : ℕ :=
  brauerPosDerivedBound a - ∑ i : Fin (m + 1), a i

/-- Definitional unfolding of `Nat.brauerDerivedBound`. -/
theorem brauerDerivedBound_def {m : ℕ} (a : Fin (m + 1) → ℕ) :
    brauerDerivedBound a = brauerPosDerivedBound a - ∑ i : Fin (m + 1), a i :=
  rfl

@[simp, grind =]
theorem brauerPosDerivedBound_fin_one (a : Fin 1 → ℕ) : brauerPosDerivedBound a = 0 := by
  simp [brauerPosDerivedBound_def]

@[simp, grind =]
theorem brauerDerivedBound_fin_one (a : Fin 1 → ℕ) : brauerDerivedBound a = 0 := by
  simp [brauerDerivedBound_def]

private lemma finset_gcd_map {α β : Type*} (s : Finset α) (f : α ↪ β) (g : β → ℕ) :
    (s.map f).gcd g = s.gcd (g ∘ f) := by
  apply Nat.dvd_antisymm
  · exact Finset.dvd_gcd fun x hx ↦ Finset.gcd_dvd (Finset.mem_map_of_mem f hx)
  · refine Finset.dvd_gcd fun y hy ↦ ?_
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hy
    exact Finset.gcd_dvd hx

private lemma gcd_Iic_zero {m : ℕ} (a : Fin (m + 1) → ℕ) :
    (Finset.Iic (0 : Fin (m + 1))).gcd a = a 0 := by
  have hbot : (0 : Fin (m + 1)) = ⊥ := rfl
  rw [hbot, Finset.Iic_bot, Finset.gcd_singleton]
  exact normalize_eq (a 0)

private lemma gcd_Iic_last {m : ℕ} (a : Fin (m + 1) → ℕ) :
    (Finset.Iic (Fin.last m)).gcd a = Finset.univ.gcd a := by
  have htop : Fin.last m = (⊤ : Fin (m + 1)) := rfl
  rw [htop, Finset.Iic_top]

private lemma gcd_Iic_castSucc {m : ℕ} (a : Fin (m + 2) → ℕ) (j : Fin (m + 1)) :
    (Finset.Iic j.castSucc).gcd a = (Finset.Iic j).gcd (a ∘ Fin.castSucc) := by
  have hmap : Finset.Iic j.castSucc =
      (Finset.Iic j).map ⟨Fin.castSucc, Fin.castSucc_injective (m + 1)⟩ := by
    ext x
    simp only [Finset.mem_Iic, Finset.mem_map, Function.Embedding.coeFn_mk]
    constructor
    · intro hx
      have hlt : x.val < m + 1 := Nat.lt_of_le_of_lt hx j.isLt
      refine ⟨⟨x.val, hlt⟩, ?_, ?_⟩
      · exact Fin.mk_le_mk.mpr hx
      · ext; rfl
    · rintro ⟨y, hy, rfl⟩
      exact Fin.castSucc_le_castSucc_iff.mpr hy
  rw [hmap, finset_gcd_map]
  rfl

private lemma gcd_Iic_dvd_of_le {m : ℕ} (a : Fin (m + 1) → ℕ) {i j : Fin (m + 1)} (hij : i ≤ j) :
    (Finset.Iic j).gcd a ∣ (Finset.Iic i).gcd a :=
  Finset.gcd_mono (Finset.Iic_subset_Iic.mpr hij)

private lemma gcd_Iic_pos {m : ℕ} {a : Fin (m + 1) → ℕ} (ha0 : 0 < a 0) (j : Fin (m + 1)) :
    0 < (Finset.Iic j).gcd a := by
  have hdvd : (Finset.Iic j).gcd a ∣ a 0 :=
    Finset.gcd_dvd (Finset.mem_Iic.mpr (Fin.zero_le j))
  exact Nat.pos_of_dvd_of_pos hdvd ha0

private lemma gcd_univ_snoc {m : ℕ} (a : Fin (m + 2) → ℕ) :
    Finset.univ.gcd a =
      Nat.gcd (Finset.univ.gcd (a ∘ Fin.castSucc)) (a (Fin.last (m + 1))) := by
  have huniv : (Finset.univ : Finset (Fin (m + 2))) =
      insert (Fin.last (m + 1))
        (Finset.univ.map ⟨Fin.castSucc, Fin.castSucc_injective (m + 1)⟩) := by
    ext x
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_map, Function.Embedding.coeFn_mk,
      true_iff]
    rcases Fin.eq_castSucc_or_eq_last x with ⟨y, rfl⟩ | rfl
    · exact Or.inr ⟨y, trivial, rfl⟩
    · exact Or.inl rfl
  rw [huniv, Finset.gcd_insert, finset_gcd_map]
  exact Nat.gcd_comm _ _

private lemma brauerPosDerivedBound_snoc_step {m : ℕ} (a : Fin (m + 2) → ℕ) :
    brauerPosDerivedBound a =
      brauerPosDerivedBound (a ∘ Fin.castSucc) +
        a (Fin.last (m + 1)) *
          (Finset.univ.gcd (a ∘ Fin.castSucc) / Finset.univ.gcd a) := by
  rw [brauerPosDerivedBound_def, Fin.sum_univ_castSucc, brauerPosDerivedBound_def]
  congr 1
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Fin.succ_castSucc]
    congr 2
    · exact gcd_Iic_castSucc a j.castSucc
    · exact gcd_Iic_castSucc a j.succ
  · have hlast_succ : (Fin.last m).succ = Fin.last (m + 1) := rfl
    rw [hlast_succ, gcd_Iic_castSucc a (Fin.last m), gcd_Iic_last, gcd_Iic_last]

private lemma sum_sub_eq_of_le :
    ∀ {r : ℕ} (f g : Fin r → ℕ), (∀ i, g i ≤ f i) →
      (∑ i : Fin r, f i) - (∑ i : Fin r, g i) = ∑ i : Fin r, (f i - g i)
  | 0, _, _, _ => by simp
  | r + 1, f, g, hle => by
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    have hprev := sum_sub_eq_of_le (f ∘ Fin.castSucc) (g ∘ Fin.castSucc) (fun i ↦ hle i.castSucc)
    change (∑ i : Fin r, f i.castSucc) - (∑ i : Fin r, g i.castSucc) =
      ∑ i : Fin r, (f i.castSucc - g i.castSucc) at hprev
    have hsum_le : ∑ i : Fin r, g i.castSucc ≤ ∑ i : Fin r, f i.castSucc :=
      Finset.sum_le_sum fun i _ ↦ hle i.castSucc
    have hlast := hle (Fin.last r)
    omega

/-- For a tuple of positive natural numbers, `Nat.brauerDerivedBound a` equals the classical
sum-minus-first-generator formula
`(∑ j : Fin m, a j.succ * (d_{j.castSucc} / d_{j.succ} - 1)) - a 0`. -/
theorem brauerDerivedBound_eq_sum_sub_first {m : ℕ} {a : Fin (m + 1) → ℕ}
    (hpos : ∀ i, 0 < a i) :
    brauerDerivedBound a =
      (∑ j : Fin m,
        a j.succ * ((Finset.Iic j.castSucc).gcd a / (Finset.Iic j.succ).gcd a - 1)) - a 0 := by
  rw [brauerDerivedBound_def, Fin.sum_univ_succ, Nat.add_comm (a 0), ← Nat.sub_sub,
    brauerPosDerivedBound_def]
  congr 1
  have hle : ∀ j : Fin m,
      a j.succ ≤ a j.succ * ((Finset.Iic j.castSucc).gcd a / (Finset.Iic j.succ).gcd a) := by
    intro j
    have hdvd : (Finset.Iic j.succ).gcd a ∣ (Finset.Iic j.castSucc).gcd a :=
      gcd_Iic_dvd_of_le a j.castSucc_le_succ
    have hq_pos : 0 < (Finset.Iic j.castSucc).gcd a / (Finset.Iic j.succ).gcd a :=
      Nat.div_pos (Nat.le_of_dvd (gcd_Iic_pos (hpos 0) j.castSucc) hdvd)
        (gcd_Iic_pos (hpos 0) j.succ)
    exact Nat.le_mul_of_pos_right _ hq_pos
  rw [sum_sub_eq_of_le _ _ hle]
  exact Finset.sum_congr rfl fun j _ ↦ (Nat.mul_sub_one _ _).symm

private lemma exists_pos_le_mul_mod_eq {q b r : ℕ} (hq : 0 < q) (hcop : Nat.Coprime q b) :
    ∃ y : ℕ, 0 < y ∧ y ≤ q ∧ (b * y) % q = r % q := by
  let f : Fin q → Fin q := fun t ↦ ⟨(b * (t.val + 1)) % q, Nat.mod_lt _ hq⟩
  have hinj : Function.Injective f := by
    intro t₁ t₂ hft
    have hmod : Nat.ModEq q (b * (t₁.val + 1)) (b * (t₂.val + 1)) :=
      congrArg Fin.val hft
    have hmod' : Nat.ModEq q (t₁.val + 1) (t₂.val + 1) :=
      hmod.cancel_left_of_coprime hcop
    have hmod'' : Nat.ModEq q t₁.val t₂.val :=
      Nat.ModEq.add_right_cancel' 1 hmod'
    ext
    rw [← Nat.mod_eq_of_lt t₁.isLt, ← Nat.mod_eq_of_lt t₂.isLt]
    exact hmod''
  have hsurj : Function.Surjective f := Finite.surjective_of_injective hinj
  obtain ⟨t, ht⟩ := hsurj ⟨r % q, Nat.mod_lt _ hq⟩
  exact ⟨t.val + 1, Nat.succ_pos _, t.isLt, congrArg Fin.val ht⟩

/-- **Brauer's positive derived bound lemma**: for any nonempty tuple `a : Fin (m + 1) → ℕ` of
positive natural numbers, every `n > Nat.brauerPosDerivedBound a` divisible by
`Finset.univ.gcd a` can be written as `∑ i, a i * x i = n` with strictly positive integer
coefficients `0 < x i`. -/
theorem exists_pos_linear_combination_of_gt_brauerPosDerivedBound {m : ℕ} {a : Fin (m + 1) → ℕ}
    (hpos : ∀ i, 0 < a i) {n : ℕ} (hdvd : Finset.univ.gcd a ∣ n)
    (hn : brauerPosDerivedBound a < n) :
    ∃ x : Fin (m + 1) → ℕ, (∀ i, 0 < x i) ∧ ∑ i : Fin (m + 1), a i * x i = n := by
  induction m generalizing n with
  | zero =>
    rw [brauerPosDerivedBound_fin_one] at hn
    have hgcd0 : Finset.univ.gcd a = a 0 := by
      rw [← gcd_Iic_last, show Fin.last 0 = (0 : Fin 1) from rfl, gcd_Iic_zero]
    rw [hgcd0] at hdvd
    obtain ⟨k, rfl⟩ := hdvd
    have hk : 0 < k := by
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp at hn
      · exact hk
    exact ⟨fun _ ↦ k, fun _ ↦ hk, by simp⟩
  | succ m ih =>
    let a' : Fin (m + 1) → ℕ := a ∘ Fin.castSucc
    let d : ℕ := Finset.univ.gcd a'
    let d' : ℕ := Finset.univ.gcd a
    have hd_pos : 0 < d := by
      rw [show d = (Finset.Iic (Fin.last m)).gcd a' from (gcd_Iic_last a').symm]
      exact gcd_Iic_pos (a := a') (hpos 0) (Fin.last m)
    have hd'_eq : d' = Nat.gcd d (a (Fin.last (m + 1))) := gcd_univ_snoc a
    have hd'_pos : 0 < d' := by
      rw [show d' = (Finset.Iic (Fin.last (m + 1))).gcd a from (gcd_Iic_last a).symm]
      exact gcd_Iic_pos (a := a) (hpos 0) (Fin.last (m + 1))
    have hd'_dvd_d : d' ∣ d := by
      rw [hd'_eq]
      exact Nat.gcd_dvd_left d (a (Fin.last (m + 1)))
    have hd'_dvd_last : d' ∣ a (Fin.last (m + 1)) := by
      rw [hd'_eq]
      exact Nat.gcd_dvd_right d (a (Fin.last (m + 1)))
    let q : ℕ := d / d'
    let b : ℕ := a (Fin.last (m + 1)) / d'
    have hq_pos : 0 < q := Nat.div_pos (Nat.le_of_dvd hd_pos hd'_dvd_d) hd'_pos
    have hd_mul : d' * q = d := Nat.mul_div_cancel' hd'_dvd_d
    have hlast_mul : d' * b = a (Fin.last (m + 1)) := Nat.mul_div_cancel' hd'_dvd_last
    have hcop : Nat.Coprime q b := by
      rw [Nat.coprime_iff_gcd_eq_one]
      apply Nat.dvd_antisymm _ (one_dvd _)
      rw [← Nat.mul_dvd_mul_iff_left hd'_pos, mul_one]
      have h1 : d' * Nat.gcd q b ∣ d := by
        rw [← hd_mul]
        exact Nat.mul_dvd_mul_left d' (Nat.gcd_dvd_left q b)
      have h2 : d' * Nat.gcd q b ∣ a (Fin.last (m + 1)) := by
        rw [← hlast_mul]
        exact Nat.mul_dvd_mul_left d' (Nat.gcd_dvd_right q b)
      have h12 : d' * Nat.gcd q b ∣ Nat.gcd d (a (Fin.last (m + 1))) := Nat.dvd_gcd h1 h2
      rwa [← hd'_eq] at h12
    obtain ⟨n', rfl⟩ := hdvd
    rw [brauerPosDerivedBound_snoc_step] at hn
    obtain ⟨y, hy_pos, hy_le, hymod⟩ := exists_pos_le_mul_mod_eq hq_pos hcop (r := n')
    have hmul_le : a (Fin.last (m + 1)) * y ≤ a (Fin.last (m + 1)) * q :=
      Nat.mul_le_mul_left _ hy_le
    have hsub_gt : brauerPosDerivedBound a' < d' * n' - a (Fin.last (m + 1)) * y := by
      change brauerPosDerivedBound a' + a (Fin.last (m + 1)) * q < d' * n' at hn
      omega
    have hby_le_n' : b * y ≤ n' := by
      have hlt : d' * (b * y) < d' * n' := by
        rw [← mul_assoc, hlast_mul]
        change brauerPosDerivedBound a' + a (Fin.last (m + 1)) * q < d' * n' at hn
        omega
      exact (Nat.lt_of_mul_lt_mul_left hlt).le
    have hq_dvd_diff : q ∣ n' - b * y := by
      have h1 := Nat.div_add_mod n' q
      have h2 := Nat.div_add_mod (b * y) q
      rw [hymod] at h2
      have hdiv_le : (b * y) / q ≤ n' / q := Nat.div_le_div_right hby_le_n'
      refine ⟨n' / q - (b * y) / q, ?_⟩
      rw [Nat.mul_sub_left_distrib]
      omega
    have hd_dvd_rem : d ∣ d' * n' - a (Fin.last (m + 1)) * y := by
      obtain ⟨c, hc⟩ := hq_dvd_diff
      refine ⟨c, ?_⟩
      calc d' * n' - a (Fin.last (m + 1)) * y
          = d' * n' - d' * (b * y) := by rw [← mul_assoc, hlast_mul]
        _ = d' * (n' - b * y) := (Nat.mul_sub_left_distrib d' n' (b * y)).symm
        _ = d' * (q * c) := by rw [hc]
        _ = d * c := by rw [← mul_assoc, hd_mul]
    obtain ⟨x', hx'_pos, hx'_sum⟩ := ih (fun i ↦ hpos i.castSucc) hd_dvd_rem hsub_gt
    refine ⟨Fin.snoc x' y, ?_, ?_⟩
    · intro i
      rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
      · simpa only [Fin.snoc_castSucc] using hx'_pos j
      · simpa only [Fin.snoc_last] using hy_pos
    · rw [Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
      rw [hx'_sum]
      change brauerPosDerivedBound a' + a (Fin.last (m + 1)) * q < d' * n' at hn
      exact Nat.sub_add_cancel (hmul_le.trans ((Nat.le_add_left _ _).trans hn.le))

/-- A natural number `n` is a strictly positive integer linear combination of `a : ι → ℕ`
(`∀ [Fintype ι]`) if and only if `∑ i, a i ≤ n` and `n - ∑ i, a i` belongs to
`AddSubmonoid.closure (Set.range a)`. -/
theorem exists_pos_linear_combination_iff_mem_closure_range {ι : Type*} [Fintype ι]
    (a : ι → ℕ) (n : ℕ) :
    (∃ x : ι → ℕ, (∀ i, 0 < x i) ∧ ∑ i, a i * x i = n) ↔
      (∑ i, a i ≤ n ∧ n - ∑ i, a i ∈ AddSubmonoid.closure (Set.range a)) := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hle : ∑ i, a i ≤ ∑ i, a i * x i :=
      Finset.sum_le_sum fun i _ ↦ Nat.le_mul_of_pos_right (a i) (hx i)
    refine ⟨hle, ?_⟩
    have hsub : (∑ i, a i * x i) - ∑ i, a i = ∑ i, a i * (x i - 1) := by
      have heq : ∑ i, a i * x i = (∑ i, a i * (x i - 1)) + ∑ i, a i := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hxi : x i - 1 + 1 = x i := Nat.sub_add_cancel (hx i)
        calc a i * x i = a i * (x i - 1 + 1) := by rw [hxi]
          _ = a i * (x i - 1) + a i := by rw [Nat.mul_add, mul_one]
      omega
    rw [hsub]
    refine sum_mem fun i _ ↦ ?_
    rw [mul_comm]
    exact nsmul_mem (AddSubmonoid.subset_closure (Set.mem_range_self i)) (x i - 1)
  · rintro ⟨hle, hmem⟩
    have hex : ∃ y : ι → ℕ, ∑ i, a i * y i = n - ∑ i, a i := by
      refine AddSubmonoid.closure_induction
        (motive := fun u _ ↦ ∃ y : ι → ℕ, ∑ i, a i * y i = u) ?_ ?_ ?_ hmem
      · rintro _ ⟨j, rfl⟩
        classical
        refine ⟨Pi.single j 1, ?_⟩
        rw [Fintype.sum_eq_single j]
        · simp
        · intro i hij
          simp [Pi.single_eq_of_ne hij]
      · exact ⟨0, by simp⟩
      · rintro u v _ _ ⟨y₁, rfl⟩ ⟨y₂, rfl⟩
        refine ⟨y₁ + y₂, ?_⟩
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by simp [Nat.mul_add]
    obtain ⟨y, hy⟩ := hex
    refine ⟨fun i ↦ y i + 1, fun _ ↦ Nat.succ_pos _, ?_⟩
    have hsum : ∑ i, a i * (y i + 1) = (∑ i, a i * y i) + ∑ i, a i := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [Nat.mul_add, mul_one]
    rw [hsum, hy, Nat.sub_add_cancel hle]

/-- **Brauer's derived Frobenius bound lemma**: for any nonempty tuple `a : Fin (m + 1) → ℕ` of
positive natural numbers, every `n > Nat.brauerDerivedBound a` divisible by `Finset.univ.gcd a`
belongs to `AddSubmonoid.closure (Set.range a)`. -/
theorem mem_closure_of_gt_brauerDerivedBound {m : ℕ} {a : Fin (m + 1) → ℕ}
    (hpos : ∀ i, 0 < a i) {n : ℕ} (hdvd : Finset.univ.gcd a ∣ n)
    (hn : brauerDerivedBound a < n) :
    n ∈ AddSubmonoid.closure (Set.range a) := by
  rw [brauerDerivedBound_def] at hn
  have hdvd_sum : Finset.univ.gcd a ∣ ∑ i : Fin (m + 1), a i :=
    Finset.dvd_sum fun i _ ↦ Finset.gcd_dvd (Finset.mem_univ i)
  rcases le_or_gt (∑ i : Fin (m + 1), a i) (brauerPosDerivedBound a) with hle | hgt
  · have hadd_gt : brauerPosDerivedBound a < n + ∑ i : Fin (m + 1), a i := by omega
    have hex := exists_pos_linear_combination_of_gt_brauerPosDerivedBound hpos
      (Nat.dvd_add hdvd hdvd_sum) hadd_gt
    have hcl := (exists_pos_linear_combination_iff_mem_closure_range a
      (n + ∑ i : Fin (m + 1), a i)).mp hex
    simpa only [Nat.add_sub_cancel] using hcl.2
  · have hd_pos : 0 < Finset.univ.gcd a := by
      rw [← gcd_Iic_last]
      exact gcd_Iic_pos (hpos 0) (Fin.last m)
    have hadd_gt : brauerPosDerivedBound a < Finset.univ.gcd a + ∑ i : Fin (m + 1), a i := by
      omega
    have hex := exists_pos_linear_combination_of_gt_brauerPosDerivedBound hpos
      (Nat.dvd_add (dvd_refl _) hdvd_sum) hadd_gt
    have hd_mem : Finset.univ.gcd a ∈ AddSubmonoid.closure (Set.range a) := by
      have hcl := (exists_pos_linear_combination_iff_mem_closure_range a
        (Finset.univ.gcd a + ∑ i : Fin (m + 1), a i)).mp hex
      simpa only [Nat.add_sub_cancel] using hcl.2
    obtain ⟨k, rfl⟩ := hdvd
    rw [mul_comm]
    exact nsmul_mem hd_mem k

/-- Coprime specialization of `Nat.mem_closure_of_gt_brauerDerivedBound`: when
`Finset.univ.gcd a = 1`, every `n > Nat.brauerDerivedBound a` belongs to
`AddSubmonoid.closure (Set.range a)`. -/
theorem mem_closure_of_gt_brauerDerivedBound_of_gcd_eq_one {m : ℕ} {a : Fin (m + 1) → ℕ}
    (hpos : ∀ i, 0 < a i) (hgcd : Finset.univ.gcd a = 1) {n : ℕ}
    (hn : brauerDerivedBound a < n) :
    n ∈ AddSubmonoid.closure (Set.range a) :=
  mem_closure_of_gt_brauerDerivedBound hpos (hgcd.symm ▸ one_dvd n) hn

end Nat
