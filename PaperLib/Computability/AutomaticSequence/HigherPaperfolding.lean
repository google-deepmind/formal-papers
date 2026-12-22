module

public import PaperLib.Computability.AutomaticSequence.RudinShapiro
public import PaperLib.Computability.AutomaticSequence.UniformMorphism
public import Mathlib.Data.Nat.Factorization.Defs

import Mathlib.Data.Nat.Factorization.Basic
import TauCeti.Computability.AutomaticSequence.Cobham

/-!
# Higher-Level Paperfolding Sequences and Coding Compression

This module develops coding compression for uniform morphisms and the family of $n$-th level
paperfolding sequences `TauCeti.higherPaperfolding n : ℕ → ℕ` in `namespace TauCeti`:

1. **General `k`-compression of a `d`-coding**: `TauCeti.UniformMorphism.compressCoding` lifts a
   `d`-coding `τ : α → Fin d → Δ` along a `k`-uniform morphism `φ : UniformMorphism k α` to a
   `(k * d)`-coding `α → Fin (k * d) → Δ`. When `2 ≤ k`, `1 ≤ d`, and `φ` is prolongable at
   `a₀`, applying `φ.compressCoding τ` to `φ.fixedPoint a₀` via `UniformMorphism.applyCoding`
   produces the exact same infinite sequence `ℕ → Δ` as applying `τ` to `φ.fixedPoint a₀`.
2. **$n$-th level paperfolding sequences**: for `n, i : ℕ`, `higherPaperfolding n 0 = 0` and for
   `i ≥ 1`, `higherPaperfolding n i = ((ordCompl[2] i % 2 ^ (n + 1)) - 1) / 2`, where
   `ordCompl[2] i` is the odd part of `i`. We establish the binary recurrences
   `higherPaperfolding n (2 * k) = higherPaperfolding n k` and
   `higherPaperfolding n (2 * k + 1) = k % 2 ^ n`, the range bound
   `higherPaperfolding n i < 2 ^ n`, the exact level-`1` bridge to `TauCeti.paperfolding`,
   `2`-automaticity for every level `n` (both `0`-indexed and `1`-indexed), non-eventual-periodicity
   and Cobham base dependence for every `1 ≤ n` (with level `0` as a constant sharpness witness).
3. **Explicit `2`-uniform morphisms**: the `4`-letter morphism `pf1Morphism` and its `1`-, `2`-,
   and `4`-compressions generating `higherPaperfolding 1 (i + 1)`, and the `12`-letter morphism
   `pf2Morphism` generating `higherPaperfolding 2 (i + 1)`.

## Main declarations

- `TauCeti.UniformMorphism.compressCoding`, `TauCeti.UniformMorphism.applyCoding`,
  `TauCeti.UniformMorphism.IsProlongable.applyCoding_compressCoding_fixedPoint`.
- `TauCeti.higherPaperfolding`, `TauCeti.higherPaperfolding_def`,
  `TauCeti.higherPaperfolding_zero`, `TauCeti.higherPaperfolding_two_mul`,
  `TauCeti.higherPaperfolding_two_mul_add_one`, `TauCeti.higherPaperfolding_lt_two_pow`,
  `TauCeti.higherPaperfolding_zero_level`, `TauCeti.higherPaperfolding_one_succ`,
  `TauCeti.higherPaperfolding_mod_two_succ`, `TauCeti.isAutomatic_higherPaperfolding`,
  `TauCeti.isAutomatic_higherPaperfolding_zero`,
  `TauCeti.not_eventually_periodic_higherPaperfolding`,
  `TauCeti.not_isAutomatic_higherPaperfolding_of_mulIndep`,
  `TauCeti.not_isAutomatic_higherPaperfolding_of_odd`.
- `TauCeti.pf1Morphism`, `TauCeti.pf1Coding`, `TauCeti.isProlongable_pf1Morphism`,
  `TauCeti.pf1Coding_fixedPoint_eq`, `TauCeti.pf1Coding2`, `TauCeti.pf1Coding4`.
- `TauCeti.pf2Morphism`, `TauCeti.pf2Coding`, `TauCeti.isProlongable_pf2Morphism`,
  `TauCeti.pf2Coding_fixedPoint_eq`.

## References

* Samuel Garrett, Steven Robertson, *Counterexamples to the $p(t)$-adic Littlewood Conjecture
  Over Small Finite Fields*, arXiv:2405.14454 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

universe u v

namespace TauCeti

namespace UniformMorphism

section CodingCompression

variable {k d : ℕ} {α : Type u} {Δ : Type v}

/-- The **`k`-compression** of a `d`-coding `τ : α → Fin d → Δ` along a `k`-uniform morphism
`φ : UniformMorphism k α`, producing a `(k * d)`-coding `α → Fin (k * d) → Δ` whose `(a, i)`
entry is the `(i % d)`-th entry of `τ` evaluated at `φ.block a ⟨i / d, …⟩`. -/
def compressCoding (φ : UniformMorphism k α) (τ : α → Fin d → Δ) (a : α)
    (i : Fin (k * d)) : Δ :=
  have hd : 0 < d := Nat.pos_of_ne_zero fun h0 ↦ by have hi := i.isLt; simp [h0] at hi
  τ (φ.block a ⟨(i : ℕ) / d, (Nat.div_lt_iff_lt_mul hd).2 i.isLt⟩)
    ⟨(i : ℕ) % d, Nat.mod_lt i hd⟩

/-- Definitional unfolding of `UniformMorphism.compressCoding`. -/
theorem compressCoding_def (φ : UniformMorphism k α) (τ : α → Fin d → Δ) :
    φ.compressCoding τ = fun a (i : Fin (k * d)) ↦
      have hd : 0 < d := Nat.pos_of_ne_zero fun h0 ↦ by have hi := i.isLt; simp [h0] at hi
      τ (φ.block a ⟨(i : ℕ) / d, (Nat.div_lt_iff_lt_mul hd).2 i.isLt⟩)
        ⟨(i : ℕ) % d, Nat.mod_lt i hd⟩ := (rfl)

/-- Component evaluation formula for `UniformMorphism.compressCoding` when `d ≠ 0`. -/
@[simp, grind =]
theorem compressCoding_apply [NeZero d] (φ : UniformMorphism k α) (τ : α → Fin d → Δ)
    (a : α) (i : Fin (k * d)) :
    φ.compressCoding τ a i =
      τ (φ.block a ⟨(i : ℕ) / d, (Nat.div_lt_iff_lt_mul (NeZero.pos d)).2 i.isLt⟩)
        ⟨(i : ℕ) % d, Nat.mod_lt i (NeZero.pos d)⟩ := (rfl)

/-- Applying a `d`-coding `τ : α → Fin d → Δ` (`d ≠ 0`) to a sequence `x : ℕ → α` yields the
sequence `ℕ → Δ` whose `m`-th term is the `(m % d)`-th entry of `τ (x (m / d))`. -/
def applyCoding [NeZero d] (τ : α → Fin d → Δ) (x : ℕ → α) (m : ℕ) : Δ :=
  τ (x (m / d)) ⟨m % d, Nat.mod_lt m (NeZero.pos d)⟩

/-- Definitional unfolding of `UniformMorphism.applyCoding`. -/
theorem applyCoding_def [NeZero d] (τ : α → Fin d → Δ) (x : ℕ → α) (m : ℕ) :
    applyCoding τ x m = τ (x (m / d)) ⟨m % d, Nat.mod_lt m (NeZero.pos d)⟩ := (rfl)

/-- Applying a `1`-coding `τ : α → Fin 1 → Δ` to `x : ℕ → α` evaluates `τ (x m) 0`. -/
@[simp, grind =]
theorem applyCoding_one (τ : α → Fin 1 → Δ) (x : ℕ → α) (m : ℕ) :
    applyCoding τ x m = τ (x m) 0 := by
  rw [applyCoding_def, Nat.div_one]
  congr 1
  ext
  exact Nat.mod_one m

/-- For `2 ≤ k`, `1 ≤ d`, and `φ` prolongable at `a₀`, applying the `k`-compression
`φ.compressCoding τ` to `φ.fixedPoint a₀` produces the exact same infinite sequence `ℕ → Δ` as
applying `τ` to `φ.fixedPoint a₀`. -/
theorem IsProlongable.applyCoding_compressCoding_fixedPoint [NeZero k] [NeZero d]
    {φ : UniformMorphism k α} {a₀ : α} (hk : 2 ≤ k) (hφ : φ.IsProlongable a₀)
    (τ : α → Fin d → Δ) (m : ℕ) :
    applyCoding (φ.compressCoding τ) (φ.fixedPoint a₀) m =
      applyCoding τ (φ.fixedPoint a₀) m := by
  have hd : 0 < d := NeZero.pos d
  have hkd : 0 < k * d := Nat.mul_pos (NeZero.pos k) hd
  let q : ℕ := m / (k * d)
  let r : ℕ := m % (k * d)
  have hr : r < k * d := Nat.mod_lt m hkd
  let q' : Fin k := ⟨r / d, (Nat.div_lt_iff_lt_mul hd).2 hr⟩
  let r' : Fin d := ⟨r % d, Nat.mod_lt r hd⟩
  have hdiv : m / d = k * q + q' := by
    have hm : k * d * q + r = m := Nat.div_add_mod m (k * d)
    have hq : (k * q + (q' : ℕ)) * d + (r' : ℕ) = m := by
      have hrm : d * (r / d) + r % d = r := Nat.div_add_mod r d
      calc
        (k * q + (q' : ℕ)) * d + (r' : ℕ)
            = k * d * q + (d * (r / d) + r % d) := by ring
        _ = k * d * q + r := by rw [hrm]
        _ = m := hm
    have hdiv_eq : ((k * q + (q' : ℕ)) * d + (r' : ℕ)) / d = k * q + q' := by
      rw [mul_comm (k * q + (q' : ℕ)) d, Nat.mul_add_div hd, Nat.div_eq_of_lt r'.isLt, add_zero]
    rw [← hq, hdiv_eq]
  have hmod : r % d = m % d := by
    have hm : k * d * q + r = m := Nat.div_add_mod m (k * d)
    calc
      r % d = (d * (k * q) + r) % d := (Nat.mul_add_mod d (k * q) r).symm
      _ = m % d := by rw [show d * (k * q) + r = k * d * q + r by ring, hm]
  rw [applyCoding_def, compressCoding_apply]
  change τ (φ.block (φ.fixedPoint a₀ q) q') r' = τ (φ.fixedPoint a₀ (m / d)) ⟨m % d, _⟩
  rw [← hφ.fixedPoint_mul_add hk q' q, hdiv]
  congr 1
  ext
  exact hmod

end CodingCompression

end UniformMorphism

section HigherPaperfoldingDefs

/-- The **`n`-th level paperfolding sequence** `higherPaperfolding n : ℕ → ℕ`: at `i = 0` it
returns `0`, and for `i ≥ 1` it is `((ordCompl[2] i % 2 ^ (n + 1)) - 1) / 2`, where
`ordCompl[2] i` is the odd part of `i`. -/
def higherPaperfolding (n i : ℕ) : ℕ :=
  if i = 0 then 0 else ((ordCompl[2] i % 2 ^ (n + 1)) - 1) / 2

/-- Definitional unfolding of `higherPaperfolding`. -/
theorem higherPaperfolding_def (n i : ℕ) :
    higherPaperfolding n i =
      if i = 0 then 0 else ((ordCompl[2] i % 2 ^ (n + 1)) - 1) / 2 := (rfl)

/-- At `i = 0`, `higherPaperfolding n 0 = 0`. -/
@[simp, grind =]
theorem higherPaperfolding_zero (n : ℕ) : higherPaperfolding n 0 = 0 := (rfl)

/-- Doubling the index preserves `higherPaperfolding n`:
`higherPaperfolding n (2 * k) = higherPaperfolding n k`. -/
@[simp, grind =]
theorem higherPaperfolding_two_mul (n k : ℕ) :
    higherPaperfolding n (2 * k) = higherPaperfolding n k := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · have h2k : 2 * k ≠ 0 := Nat.mul_ne_zero (by decide) hk
    have hord : ordCompl[2] (2 * k) = ordCompl[2] k := by
      simpa [pow_one] using Nat.ordCompl_self_pow_mul k 1 Nat.prime_two
    simp only [higherPaperfolding_def, h2k, hk, ↓reduceIte, hord]

/-- At odd indices `2 * k + 1`, `higherPaperfolding n (2 * k + 1) = k % 2 ^ n`. -/
@[simp, grind =]
theorem higherPaperfolding_two_mul_add_one (n k : ℕ) :
    higherPaperfolding n (2 * k + 1) = k % 2 ^ n := by
  have hodd_ne : 2 * k + 1 ≠ 0 := Nat.succ_ne_zero _
  have hnot_dvd : ¬ 2 ∣ 2 * k + 1 := by omega
  have hord : ordCompl[2] (2 * k + 1) = 2 * k + 1 :=
    (Nat.ordCompl_eq_self_iff_zero_or_not_dvd (2 * k + 1) Nat.prime_two).mpr (Or.inr hnot_dvd)
  have hpow_pos : 0 < 2 ^ n := Nat.two_pow_pos n
  have hmod : (2 * k + 1) % 2 ^ (n + 1) = 2 * (k % 2 ^ n) + 1 := by
    have hk_decomp : 2 ^ n * (k / 2 ^ n) + k % 2 ^ n = k := Nat.div_add_mod k (2 ^ n)
    have hlt : 2 * (k % 2 ^ n) + 1 < 2 ^ (n + 1) := by
      have h1 : k % 2 ^ n < 2 ^ n := Nat.mod_lt k hpow_pos
      rw [pow_succ']
      omega
    have hsplit : 2 * k + 1 = 2 ^ (n + 1) * (k / 2 ^ n) + (2 * (k % 2 ^ n) + 1) := by
      rw [pow_succ']
      calc
        2 * k + 1 = 2 * (2 ^ n * (k / 2 ^ n) + k % 2 ^ n) + 1 := by rw [hk_decomp]
        _ = 2 * 2 ^ n * (k / 2 ^ n) + (2 * (k % 2 ^ n) + 1) := by ring
    rw [hsplit, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
  simp only [higherPaperfolding_def, hodd_ne, ↓reduceIte, hord, hmod]
  omega

/-- Every value of `higherPaperfolding n` is strictly bounded by `2 ^ n`. -/
theorem higherPaperfolding_lt_two_pow (n i : ℕ) : higherPaperfolding n i < 2 ^ n := by
  rcases eq_or_ne i 0 with rfl | hi
  · simp
  · have hmod : ordCompl[2] i % 2 ^ (n + 1) < 2 ^ (n + 1) :=
      Nat.mod_lt _ (Nat.two_pow_pos (n + 1))
    simp only [higherPaperfolding_def, hi, ↓reduceIte]
    rw [pow_succ'] at hmod
    omega

/-- At level `0`, `higherPaperfolding 0` is identically `0`. -/
@[simp, grind =]
theorem higherPaperfolding_zero_level (i : ℕ) : higherPaperfolding 0 i = 0 := by
  have h := higherPaperfolding_lt_two_pow 0 i
  simpa using h

/-- Exact bridge to `TauCeti.paperfolding`: for every `i : ℕ`,
`higherPaperfolding 1 (i + 1) = if TauCeti.paperfolding i then 1 else 0`. -/
theorem higherPaperfolding_one_succ (i : ℕ) :
    higherPaperfolding 1 (i + 1) = if TauCeti.paperfolding i then 1 else 0 := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    rcases Nat.even_or_odd' i with ⟨k, rfl | rfl⟩
    · rw [higherPaperfolding_two_mul_add_one, pow_one, paperfolding_two_mul]
      rcases Nat.mod_two_eq_zero_or_one k with hk | hk <;> simp [hk]
    · have hlt : k < 2 * k + 1 := by omega
      rw [show 2 * k + 1 + 1 = 2 * (k + 1) by ring, higherPaperfolding_two_mul,
        paperfolding_two_mul_add_one]
      exact ih k hlt

/-- For every level `n ≥ 1`, reducing `higherPaperfolding n (i + 1)` modulo `2` recovers the
regular paperfolding sequence `TauCeti.paperfolding i`. -/
theorem higherPaperfolding_mod_two_succ {n : ℕ} (hn : 1 ≤ n) (i : ℕ) :
    higherPaperfolding n (i + 1) % 2 = if TauCeti.paperfolding i then 1 else 0 := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    rcases Nat.even_or_odd' i with ⟨k, rfl | rfl⟩
    · rw [higherPaperfolding_two_mul_add_one, paperfolding_two_mul]
      have hdvd : 2 ∣ 2 ^ n := dvd_pow_self 2 (by omega)
      have hmod2 : (k % 2 ^ n) % 2 = k % 2 := Nat.mod_mod_of_dvd k hdvd
      rw [hmod2]
      rcases Nat.mod_two_eq_zero_or_one k with hk | hk <;> simp [hk]
    · have hlt : k < 2 * k + 1 := by omega
      rw [show 2 * k + 1 + 1 = 2 * (k + 1) by ring, higherPaperfolding_two_mul,
        paperfolding_two_mul_add_one]
      exact ih k hlt

end HigherPaperfoldingDefs

section AutomaticityAndPeriodicity

/-- For every level `n : ℕ`, the `1`-indexed sequence `i ↦ higherPaperfolding n (i + 1)` has
finite `2`-kernel and is therefore `2`-automatic. -/
theorem isAutomatic_higherPaperfolding (n : ℕ) :
    IsAutomatic 2 fun i ↦ higherPaperfolding n (i + 1) := by
  let f : ℕ → ℕ := fun i ↦ higherPaperfolding n (i + 1)
  let g : ℕ → ℕ := fun i ↦ i % 2 ^ n
  have hg_auto : IsAutomatic 2 g :=
    isAutomatic_of_eventually_periodic (N := 0) (p := 2 ^ n) (Nat.two_pow_pos n)
      fun m _ ↦ Nat.add_mod_right m (2 ^ n)
  have hker_sub : kernel 2 f ⊆ insert f (kernel 2 g) := by
    refine kernel_subset_of_mem_of_forall (Set.mem_insert f _) ?_
    rintro b (rfl | hb) d hd
    · obtain rfl | rfl : d = 0 ∨ d = 1 := by omega
      · right
        have hstep : (fun i ↦ f (2 * i + 0)) = g := funext fun i ↦ by
          simp [f, g]
        rw [hstep]
        exact self_mem_kernel 2 g
      · left
        exact funext fun i ↦ by
          change higherPaperfolding n (2 * i + 1 + 1) = higherPaperfolding n (i + 1)
          rw [show 2 * i + 1 + 1 = 2 * (i + 1) by ring, higherPaperfolding_two_mul]
    · right
      exact kernel_subset hb (apply_mul_add_mem_kernel hd)
  exact isAutomatic_of_finite_kernel le_rfl ((hg_auto.finite_kernel.insert f).subset hker_sub)

/-- For every level `n : ℕ`, the `0`-indexed sequence `higherPaperfolding n` is `2`-automatic. -/
theorem isAutomatic_higherPaperfolding_zero (n : ℕ) :
    IsAutomatic 2 (higherPaperfolding n) := by
  let f : ℕ → ℕ := higherPaperfolding n
  let g : ℕ → ℕ := fun i ↦ i % 2 ^ n
  have hg_auto : IsAutomatic 2 g :=
    isAutomatic_of_eventually_periodic (N := 0) (p := 2 ^ n) (Nat.two_pow_pos n)
      fun m _ ↦ Nat.add_mod_right m (2 ^ n)
  have hker_sub : kernel 2 f ⊆ insert f (kernel 2 g) := by
    refine kernel_subset_of_mem_of_forall (Set.mem_insert f _) ?_
    rintro b (rfl | hb) d hd
    · obtain rfl | rfl : d = 0 ∨ d = 1 := by omega
      · left
        exact funext fun i ↦ by simp [f]
      · right
        have hstep : (fun i ↦ f (2 * i + 1)) = g := funext fun i ↦ by simp [f, g]
        rw [hstep]
        exact self_mem_kernel 2 g
    · right
      exact kernel_subset hb (apply_mul_add_mem_kernel hd)
  exact isAutomatic_of_finite_kernel le_rfl ((hg_auto.finite_kernel.insert f).subset hker_sub)

/-- For every level `1 ≤ n`, `higherPaperfolding n` is not eventually periodic. -/
theorem not_eventually_periodic_higherPaperfolding {n : ℕ} (hn : 1 ≤ n) :
    ¬ ∃ N p : ℕ, 0 < p ∧ ∀ i, N ≤ i → higherPaperfolding n (i + p) = higherPaperfolding n i := by
  rintro ⟨N, p, hp, hper⟩
  apply not_eventually_periodic_paperfolding
  refine ⟨N, p, hp, fun i _ ↦ ?_⟩
  have h1 := congrArg (· % 2) (hper (i + 1) (by omega))
  rw [show i + 1 + p = i + p + 1 by ring,
    higherPaperfolding_mod_two_succ hn (i + p), higherPaperfolding_mod_two_succ hn i] at h1
  by_cases hp1 : paperfolding (i + p) <;> by_cases hp2 : paperfolding i <;> simp [hp1, hp2] at h1 ⊢

/-- For every level `1 ≤ n`, the `1`-indexed sequence `i ↦ higherPaperfolding n (i + 1)` is not
eventually periodic. -/
theorem not_eventually_periodic_higherPaperfolding_succ {n : ℕ} (hn : 1 ≤ n) :
    ¬ ∃ N p : ℕ, 0 < p ∧
      ∀ i, N ≤ i → higherPaperfolding n (i + p + 1) = higherPaperfolding n (i + 1) := by
  rintro ⟨N, p, hp, hper⟩
  apply not_eventually_periodic_higherPaperfolding hn
  refine ⟨N + 1, p, hp, fun i hi ↦ ?_⟩
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  rw [show j + 1 + p = j + p + 1 by ring]
  exact hper j (by omega)

/-- By Cobham's theorem, for every `1 ≤ n` and every base `b ≥ 2` multiplicatively independent of
`2`, `i ↦ higherPaperfolding n (i + 1)` is not `b`-automatic. -/
theorem not_isAutomatic_higherPaperfolding_of_mulIndep {n b : ℕ} [NeZero b]
    (hn : 1 ≤ n) (hb : 2 ≤ b) (hind : ∀ m r, 0 < m → 0 < r → 2 ^ m ≠ b ^ r) :
    ¬ IsAutomatic b fun i ↦ higherPaperfolding n (i + 1) := fun hb_auto ↦
  not_eventually_periodic_higherPaperfolding_succ hn
    ((isAutomatic_higherPaperfolding n).exists_periodic_tail le_rfl hb hind hb_auto)

/-- In particular, for every `1 ≤ n` and every odd base `b ≥ 3`,
`i ↦ higherPaperfolding n (i + 1)` is not `b`-automatic. -/
theorem not_isAutomatic_higherPaperfolding_of_odd {n b : ℕ} [NeZero b]
    (hn : 1 ≤ n) (hb : 3 ≤ b) (hodd : Odd b) :
    ¬ IsAutomatic b fun i ↦ higherPaperfolding n (i + 1) :=
  not_isAutomatic_higherPaperfolding_of_mulIndep hn (Nat.le_of_succ_le hb) fun _ _ hm _ hpow ↦ by
    have heven : Even (2 ^ _) := even_two.pow_of_ne_zero hm.ne'
    rw [hpow] at heven
    exact (Nat.not_even_iff_odd.mpr hodd.pow) heven

/-- Sharpness witness for `1 ≤ n`: at level `0`, `higherPaperfolding 0` is identically `0` and
hence eventually periodic (and automatic in every nonzero base). -/
theorem eventually_periodic_higherPaperfolding_zero_level :
    ∃ N p : ℕ, 0 < p ∧ ∀ i, N ≤ i → higherPaperfolding 0 (i + p) = higherPaperfolding 0 i :=
  ⟨0, 1, one_pos, fun i _ ↦ by simp⟩

end AutomaticityAndPeriodicity

section ExplicitMorphisms

/-- The `4`-letter `2`-uniform morphism generating the first-level paperfolding sequence:
`0 ↦ 01`, `1 ↦ 21`, `2 ↦ 03`, `3 ↦ 23` (representing `A ↦ AB, B ↦ CB, C ↦ AD, D ↦ CD`). -/
def pf1Morphism : UniformMorphism 2 (Fin 4) where
  block a d :=
    match a, d with
    | 0, 0 => 0 | 0, 1 => 1
    | 1, 0 => 2 | 1, 1 => 1
    | 2, 0 => 0 | 2, 1 => 3
    | 3, 0 => 2 | 3, 1 => 3

/-- Definitional unfolding of `pf1Morphism`. -/
theorem pf1Morphism_block (a : Fin 4) (d : Fin 2) :
    pf1Morphism.block a d =
      match a, d with
      | 0, 0 => 0 | 0, 1 => 1
      | 1, 0 => 2 | 1, 1 => 1
      | 2, 0 => 0 | 2, 1 => 3
      | 3, 0 => 2 | 3, 1 => 3 := (rfl)

/-- The `1`-coding `Fin 4 → ℕ` sending `A, B ↦ 0` and `C, D ↦ 1`. -/
def pf1Coding : Fin 4 → ℕ
  | 0 => 0
  | 1 => 0
  | 2 => 1
  | 3 => 1

/-- Definitional values of `pf1Coding`. -/
@[simp, grind =]
theorem pf1Coding_apply (a : Fin 4) :
    pf1Coding a = match a with | 0 => 0 | 1 => 0 | 2 => 1 | 3 => 1 := (rfl)

/-- `pf1Morphism` is prolongable at `0` (`A`). -/
theorem isProlongable_pf1Morphism : pf1Morphism.IsProlongable 0 := by
  simp [pf1Morphism]

/-- Exact state formula for the fixed point of `pf1Morphism` starting at `0`:
`(pf1Morphism.fixedPoint 0 i : ℕ) = 2 * higherPaperfolding 1 (i + 1) + i % 2`. -/
theorem fixedPoint_pf1Morphism (i : ℕ) :
    (pf1Morphism.fixedPoint 0 i : ℕ) = 2 * higherPaperfolding 1 (i + 1) + i % 2 := by
  let y : ℕ → Fin 4 := fun n ↦
    ⟨2 * higherPaperfolding 1 (n + 1) + n % 2, by
      have hlt : higherPaperfolding 1 (n + 1) < 2 := by
        simpa using higherPaperfolding_lt_two_pow 1 (n + 1)
      omega⟩
  have hy_eq : y = pf1Morphism.fixedPoint 0 := by
    refine (isProlongable_pf1Morphism.eq_fixedPoint_iff le_rfl).mpr ⟨?_, fun n d ↦ ?_⟩
    · have h0 : higherPaperfolding 1 (0 + 1) = 0 := by
        simpa using higherPaperfolding_two_mul_add_one 1 0
      ext
      simp [y, h0]
    · have ha : higherPaperfolding 1 (n + 1) < 2 := by
        simpa using higherPaperfolding_lt_two_pow 1 (n + 1)
      have hb : n % 2 < 2 := Nat.mod_lt n (by decide)
      obtain rfl | rfl : d = 0 ∨ d = 1 := by omega
      · ext
        simp only [y, Fin.val_zero, add_zero, higherPaperfolding_two_mul_add_one, pow_one]
        have hm2 : (2 * n) % 2 = 0 := by omega
        rw [hm2, add_zero]
        rcases (show higherPaperfolding 1 (n + 1) = 0 ∨ higherPaperfolding 1 (n + 1) = 1 by
          omega) with h1 | h1 <;>
          rcases (show n % 2 = 0 ∨ n % 2 = 1 by omega) with h2 | h2 <;>
          simp [h1, h2, pf1Morphism_block]
      · ext
        simp only [y, Fin.val_one, show 2 * n + 1 + 1 = 2 * (n + 1) by ring,
          higherPaperfolding_two_mul]
        have hm2 : (2 * n + 1) % 2 = 1 := by omega
        rw [hm2]
        rcases (show higherPaperfolding 1 (n + 1) = 0 ∨ higherPaperfolding 1 (n + 1) = 1 by
          omega) with h1 | h1 <;>
          rcases (show n % 2 = 0 ∨ n % 2 = 1 by omega) with h2 | h2 <;>
          simp [h1, h2, pf1Morphism_block]
  exact (congrArg Fin.val (congrFun hy_eq i)).symm

/-- `pf1Coding` applied to the fixed point `pf1Morphism.fixedPoint 0` produces the first-level
paperfolding sequence `i ↦ higherPaperfolding 1 (i + 1)`. -/
theorem pf1Coding_fixedPoint_eq (i : ℕ) :
    pf1Coding (pf1Morphism.fixedPoint 0 i) = higherPaperfolding 1 (i + 1) := by
  have hfp := fixedPoint_pf1Morphism i
  have hlt : higherPaperfolding 1 (i + 1) < 2 := by
    simpa using higherPaperfolding_lt_two_pow 1 (i + 1)
  have hm2 : i % 2 < 2 := Nat.mod_lt i (by decide)
  rcases (show higherPaperfolding 1 (i + 1) = 0 ∨ higherPaperfolding 1 (i + 1) = 1 by
    omega) with h1 | h1 <;>
    rcases (show i % 2 = 0 ∨ i % 2 = 1 by omega) with h2 | h2
  · have hq : pf1Morphism.fixedPoint 0 i = 0 := Fin.ext (by omega)
    rw [hq, h1]; rfl
  · have hq : pf1Morphism.fixedPoint 0 i = 1 := Fin.ext (by omega)
    rw [hq, h1]; rfl
  · have hq : pf1Morphism.fixedPoint 0 i = 2 := Fin.ext (by omega)
    rw [hq, h1]; rfl
  · have hq : pf1Morphism.fixedPoint 0 i = 3 := Fin.ext (by omega)
    rw [hq, h1]; rfl

/-- The `2`-compression of `pf1Coding` along `pf1Morphism`, viewed as a `2`-coding
`Fin 4 → Fin 2 → ℕ`. -/
def pf1Coding2 : Fin 4 → Fin 2 → ℕ :=
  pf1Morphism.compressCoding (fun a (_ : Fin 1) ↦ pf1Coding a)

/-- Explicit block values of the `2`-compression `pf1Coding2`:
`A ↦ 00`, `B ↦ 10`, `C ↦ 01`, `D ↦ 11`. -/
theorem pf1Coding2_values :
    (pf1Coding2 0 0 = 0 ∧ pf1Coding2 0 1 = 0) ∧
    (pf1Coding2 1 0 = 1 ∧ pf1Coding2 1 1 = 0) ∧
    (pf1Coding2 2 0 = 0 ∧ pf1Coding2 2 1 = 1) ∧
    (pf1Coding2 3 0 = 1 ∧ pf1Coding2 3 1 = 1) := by
  simp [pf1Coding2, pf1Morphism, pf1Coding]

/-- The `4`-compression of `pf1Coding` along `pf1Morphism`, obtained by compressing `pf1Coding2`
once more to a `4`-coding `Fin 4 → Fin 4 → ℕ`. -/
def pf1Coding4 : Fin 4 → Fin 4 → ℕ :=
  pf1Morphism.compressCoding pf1Coding2

/-- Explicit block values of the `4`-compression `pf1Coding4`:
`A ↦ 0010`, `B ↦ 0110`, `C ↦ 0011`, `D ↦ 0111`. -/
theorem pf1Coding4_values :
    (pf1Coding4 0 0 = 0 ∧ pf1Coding4 0 1 = 0 ∧ pf1Coding4 0 2 = 1 ∧ pf1Coding4 0 3 = 0) ∧
    (pf1Coding4 1 0 = 0 ∧ pf1Coding4 1 1 = 1 ∧ pf1Coding4 1 2 = 1 ∧ pf1Coding4 1 3 = 0) ∧
    (pf1Coding4 2 0 = 0 ∧ pf1Coding4 2 1 = 0 ∧ pf1Coding4 2 2 = 1 ∧ pf1Coding4 2 3 = 1) ∧
    (pf1Coding4 3 0 = 0 ∧ pf1Coding4 3 1 = 1 ∧ pf1Coding4 3 2 = 1 ∧ pf1Coding4 3 3 = 1) := by
  simp [pf1Coding4, pf1Coding2, pf1Morphism, pf1Coding]

/-- Applying the `2`-compression `pf1Coding2` to `pf1Morphism.fixedPoint 0` produces
`i ↦ higherPaperfolding 1 (i + 1)`. -/
theorem applyCoding_pf1Coding2_fixedPoint (m : ℕ) :
    UniformMorphism.applyCoding pf1Coding2 (pf1Morphism.fixedPoint 0) m =
      higherPaperfolding 1 (m + 1) := by
  rw [pf1Coding2, isProlongable_pf1Morphism.applyCoding_compressCoding_fixedPoint le_rfl,
    UniformMorphism.applyCoding_one]
  exact pf1Coding_fixedPoint_eq m

/-- Applying the `4`-compression `pf1Coding4` to `pf1Morphism.fixedPoint 0` produces
`i ↦ higherPaperfolding 1 (i + 1)`. -/
theorem applyCoding_pf1Coding4_fixedPoint (m : ℕ) :
    UniformMorphism.applyCoding pf1Coding4 (pf1Morphism.fixedPoint 0) m =
      higherPaperfolding 1 (m + 1) := by
  rw [pf1Coding4, isProlongable_pf1Morphism.applyCoding_compressCoding_fixedPoint le_rfl]
  exact applyCoding_pf1Coding2_fixedPoint m

/-- The `12`-letter `2`-uniform morphism generating the second-level paperfolding sequence, with
letters `0..11` corresponding to `A..L`:
`A ↦ AB, B ↦ CD, C ↦ EF, D ↦ GD, E ↦ AH, F ↦ CI, G ↦ EJ, H ↦ CK, I ↦ GI, J ↦ CL, K ↦ GK,
L ↦ GL`. -/
def pf2Morphism : UniformMorphism 2 (Fin 12) where
  block a d :=
    match a, d with
    | 0, 0 => 0  | 0, 1 => 1
    | 1, 0 => 2  | 1, 1 => 3
    | 2, 0 => 4  | 2, 1 => 5
    | 3, 0 => 6  | 3, 1 => 3
    | 4, 0 => 0  | 4, 1 => 7
    | 5, 0 => 2  | 5, 1 => 8
    | 6, 0 => 4  | 6, 1 => 9
    | 7, 0 => 2  | 7, 1 => 10
    | 8, 0 => 6  | 8, 1 => 8
    | 9, 0 => 2  | 9, 1 => 11
    | 10, 0 => 6 | 10, 1 => 10
    | 11, 0 => 6 | 11, 1 => 11

/-- The `1`-coding `Fin 12 → ℕ` assigning `(0, 0, 1, 0, 2, 1, 3, 2, 1, 3, 2, 3)` to `A..L`. -/
def pf2Coding : Fin 12 → ℕ
  | 0 => 0  | 1 => 0  | 2 => 1  | 3 => 0
  | 4 => 2  | 5 => 1  | 6 => 3  | 7 => 2
  | 8 => 1  | 9 => 3  | 10 => 2 | 11 => 3

/-- Definitional evaluation of `pf2Coding`. -/
@[simp, grind =]
theorem pf2Coding_apply (a : Fin 12) :
    pf2Coding a =
      match a with
      | 0 => 0  | 1 => 0  | 2 => 1  | 3 => 0
      | 4 => 2  | 5 => 1  | 6 => 3  | 7 => 2
      | 8 => 1  | 9 => 3  | 10 => 2 | 11 => 3 := (rfl)

/-- `pf2Morphism` is prolongable at `0` (`A`). -/
theorem isProlongable_pf2Morphism : pf2Morphism.IsProlongable 0 := by
  simp [pf2Morphism]

private def pf2State (c r : ℕ) : Fin 12 :=
  match c, r with
  | 0, 0 => 0
  | 2, 0 => 4
  | 0, 1 => 1
  | 1, 1 => 5
  | 2, 1 => 7
  | 3, 1 => 9
  | 1, 2 => 2
  | 3, 2 => 6
  | 0, 3 => 3
  | 1, 3 => 8
  | 2, 3 => 10
  | 3, 3 => 11
  | _, _ => 0

private theorem pf2_parity_invariant (n : ℕ) :
    (n % 4 = 0 → higherPaperfolding 2 (n + 1) % 2 = 0) ∧
    (n % 4 = 2 → higherPaperfolding 2 (n + 1) % 2 = 1) := by
  have heq : ∀ m : ℕ, higherPaperfolding 2 (2 * m + 1) = m % 4 := fun m ↦ by simp
  constructor <;> intro hn
  · obtain ⟨m, rfl, hm2⟩ : ∃ m, n = 2 * m ∧ m % 2 = 0 := ⟨n / 2, by omega, by omega⟩
    rw [heq]
    omega
  · obtain ⟨m, rfl, hm2⟩ : ∃ m, n = 2 * m ∧ m % 2 = 1 := ⟨n / 2, by omega, by omega⟩
    rw [heq]
    omega

private theorem pf2State_step_zero {c r : ℕ} (hc : c < 4) (hr : r < 4)
    (h0 : r = 0 → c % 2 = 0) (h2 : r = 2 → c % 2 = 1) :
    pf2State r ((2 * r) % 4) = pf2Morphism.block (pf2State c r) 0 := by
  rcases c with _ | _ | _ | _ | c <;> rcases r with _ | _ | _ | _ | r <;>
    first | omega | (have := h0 rfl; omega) | (have := h2 rfl; omega) | decide

private theorem pf2State_step_one {c r : ℕ} (hc : c < 4) (hr : r < 4)
    (h0 : r = 0 → c % 2 = 0) (h2 : r = 2 → c % 2 = 1) :
    pf2State c ((2 * r + 1) % 4) = pf2Morphism.block (pf2State c r) 1 := by
  rcases c with _ | _ | _ | _ | c <;> rcases r with _ | _ | _ | _ | r <;>
    first | omega | (have := h0 rfl; omega) | (have := h2 rfl; omega) | decide

private theorem pf2Coding_pf2State {c r : ℕ} (hc : c < 4) (hr : r < 4)
    (h0 : r = 0 → c % 2 = 0) (h2 : r = 2 → c % 2 = 1) :
    pf2Coding (pf2State c r) = c := by
  rcases c with _ | _ | _ | _ | c <;> rcases r with _ | _ | _ | _ | r <;>
    first | omega | (have := h0 rfl; omega) | (have := h2 rfl; omega) | decide

/-- Exact correspondence between the `12`-letter `2`-morphism `pf2Morphism` and the second-level
paperfolding sequence: `pf2Coding (pf2Morphism.fixedPoint 0 i) = higherPaperfolding 2 (i + 1)`. -/
theorem pf2Coding_fixedPoint_eq (i : ℕ) :
    pf2Coding (pf2Morphism.fixedPoint 0 i) = higherPaperfolding 2 (i + 1) := by
  let y : ℕ → Fin 12 := fun n ↦ pf2State (higherPaperfolding 2 (n + 1)) (n % 4)
  have hy_eq : y = pf2Morphism.fixedPoint 0 := by
    refine (isProlongable_pf2Morphism.eq_fixedPoint_iff le_rfl).mpr ⟨?_, fun n d ↦ ?_⟩
    · have h0 : higherPaperfolding 2 (0 + 1) = 0 := by
        simpa using higherPaperfolding_two_mul_add_one 2 0
      simp [y, h0, pf2State]
    · have hc : higherPaperfolding 2 (n + 1) < 4 := by
        simpa using higherPaperfolding_lt_two_pow 2 (n + 1)
      have hr : n % 4 < 4 := Nat.mod_lt n (by decide)
      obtain ⟨h0, h2⟩ := pf2_parity_invariant n
      obtain rfl | rfl : d = 0 ∨ d = 1 := by omega
      · have hm4 : (2 * n) % 4 = (2 * (n % 4)) % 4 := by omega
        simp only [y, Fin.val_zero, add_zero, higherPaperfolding_two_mul_add_one,
          show 2 ^ 2 = 4 by decide, hm4]
        exact pf2State_step_zero hc hr h0 h2
      · have hm4 : (2 * n + 1) % 4 = (2 * (n % 4) + 1) % 4 := by omega
        simp only [y, Fin.val_one, show 2 * n + 1 + 1 = 2 * (n + 1) by ring,
          higherPaperfolding_two_mul, hm4]
        exact pf2State_step_one hc hr h0 h2
  have hc : higherPaperfolding 2 (i + 1) < 4 := by
    simpa using higherPaperfolding_lt_two_pow 2 (i + 1)
  have hr : i % 4 < 4 := Nat.mod_lt i (by decide)
  obtain ⟨h0, h2⟩ := pf2_parity_invariant i
  rw [← congrFun hy_eq i]
  exact pf2Coding_pf2State hc hr h0 h2

end ExplicitMorphisms

end TauCeti
