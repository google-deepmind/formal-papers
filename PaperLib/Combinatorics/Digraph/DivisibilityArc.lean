module

public import PaperLib.Combinatorics.Digraph.Basic
public import Mathlib.Data.PNat.Prime

/-!
# Divisibility-Arc Digraphs on Positive Integers

This module defines the divisibility-arc directed graph `ArithmeticFunction.arcDigraph g` on `ℕ+`
associated with an arithmetic function `g : ℕ → ℕ`, together with its out-neighborhoods
`ArithmeticFunction.arcOutSet`, in-neighborhoods `ArithmeticFunction.arcInSet`, monotonicity under
divisibility, cofinite-ray finiteness on `ℕ+`, prime-power characterizations on `ℕ+`, and concrete
witnesses.

## Main declarations

- `ArithmeticFunction.arcDigraph`, `ArithmeticFunction.arcDigraph_def`,
  `ArithmeticFunction.arcDigraph_adj`, `ArithmeticFunction.arcDigraph_adj_iff_nat`:
  the directed graph on `ℕ+` with an arc `n → u` whenever `∃ N : ℕ+, n ∣ N ∧ g N = u`.
- `ArithmeticFunction.arcOutSet`, `ArithmeticFunction.arcOutSet_def`,
  `ArithmeticFunction.mem_arcOutSet_iff`, `ArithmeticFunction.mem_arcOutSet_iff_adj`,
  `ArithmeticFunction.mem_arcOutSet_iff_nat`:
  the out-neighborhood of `n : ℕ+` in `arcDigraph g` and its characterizations.
- `ArithmeticFunction.arcInSet`, `ArithmeticFunction.arcInSet_def`,
  `ArithmeticFunction.mem_arcInSet_iff`, `ArithmeticFunction.mem_arcInSet_iff_mem_arcOutSet`:
  the in-neighborhood of `n : ℕ+` in `arcDigraph g` and its duality with `arcOutSet`.
- `ArithmeticFunction.arcDigraph_congr`, `ArithmeticFunction.arcOutSet_congr`,
  `ArithmeticFunction.arcOutSet_anti_of_dvd`, `ArithmeticFunction.mem_arcOutSet_of_dvd`,
  `ArithmeticFunction.self_apply_mem_arcOutSet`:
  congruence in `g` on positive integers, antitonicity under divisibility, and self-application.
- `ArithmeticFunction.compl_setOf_le_finite`, `ArithmeticFunction.setOf_le_eq_univ_iff`,
  `ArithmeticFunction.exists_pnat_prime_pow_iff_nat`,
  `ArithmeticFunction.exists_pnat_prime_pow_iff_eq_one_or_isPrimePow`:
  cofinite-ray finiteness and prime-power characterizations on `ℕ+`, with concrete witnesses
  `ArithmeticFunction.arcDigraph_succ_witness` and
  `ArithmeticFunction.exists_pnat_prime_pow_witness`.

## References

* Phakhinkon Napp Phunphayap, Passawan Noppakaew, Prapanpong Pongsriiam, *Directed graphs of
  integers with arcs determined by an arithmetic function*, arXiv:2303.13017 (2023) (source
  licensed under CC BY 4.0).
-/

public section

namespace ArithmeticFunction

/-! ### 1. Divisibility-Arc Digraphs and Neighborhoods -/

/-- The divisibility-arc directed graph on `ℕ+` induced by `g : ℕ → ℕ`, with a directed arc
`n → u` whenever there exists `N : ℕ+` such that `n ∣ N` and `g N = u`. -/
def arcDigraph (g : ℕ → ℕ) : Digraph ℕ+ where
  Adj n u := ∃ N : ℕ+, n ∣ N ∧ g N = (u : ℕ)

/-- Adjacency characterization for `ArithmeticFunction.arcDigraph`. -/
@[simp, grind =]
theorem arcDigraph_adj (g : ℕ → ℕ) (n u : ℕ+) :
    (arcDigraph g).Adj n u ↔ ∃ N : ℕ+, n ∣ N ∧ g N = (u : ℕ) :=
  Iff.rfl

/-- Definitional unfolding of `ArithmeticFunction.arcDigraph`. -/
theorem arcDigraph_def (g : ℕ → ℕ) :
    arcDigraph g = ⟨fun n u ↦ ∃ N : ℕ+, n ∣ N ∧ g N = (u : ℕ)⟩ := by
  ext n u
  exact arcDigraph_adj g n u

/-- Natural-number characterization of adjacency in `ArithmeticFunction.arcDigraph`. -/
theorem arcDigraph_adj_iff_nat (g : ℕ → ℕ) (n u : ℕ+) :
    (arcDigraph g).Adj n u ↔ ∃ N : ℕ, 0 < N ∧ (n : ℕ) ∣ N ∧ g N = (u : ℕ) := by
  rw [arcDigraph_adj]
  refine ⟨fun ⟨N, hnN, hgu⟩ ↦ ⟨N, N.pos, PNat.dvd_iff.mp hnN, hgu⟩, ?_⟩
  rintro ⟨N, hN, hnN, hgu⟩
  exact ⟨⟨N, hN⟩, PNat.dvd_iff.mpr hnN, hgu⟩

/-- The out-neighborhood of `n : ℕ+` in `ArithmeticFunction.arcDigraph g`. -/
def arcOutSet (g : ℕ → ℕ) (n : ℕ+) : Set ℕ+ :=
  (arcDigraph g).outNeighborSet n

/-- Membership characterization for `ArithmeticFunction.arcOutSet`. -/
@[simp, grind =]
theorem mem_arcOutSet_iff {g : ℕ → ℕ} {n u : ℕ+} :
    u ∈ arcOutSet g n ↔ ∃ N : ℕ+, n ∣ N ∧ g N = (u : ℕ) :=
  Iff.rfl

/-- Definitional unfolding of `ArithmeticFunction.arcOutSet`. -/
theorem arcOutSet_def (g : ℕ → ℕ) (n : ℕ+) :
    arcOutSet g n = (arcDigraph g).outNeighborSet n := by
  ext u
  simp only [mem_arcOutSet_iff, Digraph.mem_outNeighborSet_iff, arcDigraph_adj]

/-- Membership in `ArithmeticFunction.arcOutSet g n` in terms of `arcDigraph` adjacency. -/
theorem mem_arcOutSet_iff_adj {g : ℕ → ℕ} {n u : ℕ+} :
    u ∈ arcOutSet g n ↔ (arcDigraph g).Adj n u :=
  Iff.rfl

/-- Natural-number characterization of membership in `ArithmeticFunction.arcOutSet`. -/
theorem mem_arcOutSet_iff_nat {g : ℕ → ℕ} {n u : ℕ+} :
    u ∈ arcOutSet g n ↔ ∃ N : ℕ, 0 < N ∧ (n : ℕ) ∣ N ∧ g N = (u : ℕ) :=
  arcDigraph_adj_iff_nat g n u

/-- The in-neighborhood of `n : ℕ+` in `ArithmeticFunction.arcDigraph g`. -/
def arcInSet (g : ℕ → ℕ) (n : ℕ+) : Set ℕ+ :=
  (arcDigraph g).inNeighborSet n

/-- Membership characterization for `ArithmeticFunction.arcInSet`. -/
@[simp, grind =]
theorem mem_arcInSet_iff {g : ℕ → ℕ} {n u : ℕ+} :
    u ∈ arcInSet g n ↔ ∃ N : ℕ+, u ∣ N ∧ g N = (n : ℕ) :=
  Iff.rfl

/-- Definitional unfolding of `ArithmeticFunction.arcInSet`. -/
theorem arcInSet_def (g : ℕ → ℕ) (n : ℕ+) :
    arcInSet g n = (arcDigraph g).inNeighborSet n := by
  ext u
  simp only [mem_arcInSet_iff, Digraph.mem_inNeighborSet_iff, arcDigraph_adj]

/-- Membership in `ArithmeticFunction.arcInSet g n` in terms of `arcDigraph` adjacency. -/
theorem mem_arcInSet_iff_adj {g : ℕ → ℕ} {n u : ℕ+} :
    u ∈ arcInSet g n ↔ (arcDigraph g).Adj u n :=
  Iff.rfl

/-- Duality between `ArithmeticFunction.arcInSet` and `ArithmeticFunction.arcOutSet`. -/
theorem mem_arcInSet_iff_mem_arcOutSet {g : ℕ → ℕ} {n u : ℕ+} :
    u ∈ arcInSet g n ↔ n ∈ arcOutSet g u :=
  Iff.rfl

/-- Natural-number characterization of membership in `ArithmeticFunction.arcInSet`. -/
theorem mem_arcInSet_iff_nat {g : ℕ → ℕ} {n u : ℕ+} :
    u ∈ arcInSet g n ↔ ∃ N : ℕ, 0 < N ∧ (u : ℕ) ∣ N ∧ g N = (n : ℕ) :=
  arcDigraph_adj_iff_nat g u n

/-! ### 2. Congruence, Divisibility Antitonicity, and Self-Application -/

/-- Two functions `g₁, g₂ : ℕ → ℕ` that agree on all positive integers induce the same
divisibility-arc digraph. -/
theorem arcDigraph_congr {g₁ g₂ : ℕ → ℕ} (h : ∀ n : ℕ, 0 < n → g₁ n = g₂ n) :
    arcDigraph g₁ = arcDigraph g₂ := by
  ext n u
  simp only [arcDigraph_adj]
  refine exists_congr fun N ↦ and_congr_right fun _ ↦ ?_
  rw [h N N.pos]

/-- Two functions `g₁, g₂ : ℕ → ℕ` that agree on all `ℕ+` arguments induce the same
divisibility-arc digraph. -/
theorem arcDigraph_congr_pnat {g₁ g₂ : ℕ → ℕ} (h : ∀ N : ℕ+, g₁ N = g₂ N) :
    arcDigraph g₁ = arcDigraph g₂ :=
  arcDigraph_congr fun n hn ↦ h ⟨n, hn⟩

/-- Two functions `g₁, g₂ : ℕ → ℕ` that agree on all positive integers have identical
`arcOutSet`s at every `n : ℕ+`. -/
theorem arcOutSet_congr {g₁ g₂ : ℕ → ℕ} (h : ∀ k : ℕ, 0 < k → g₁ k = g₂ k) (n : ℕ+) :
    arcOutSet g₁ n = arcOutSet g₂ n := by
  rw [arcOutSet_def, arcDigraph_congr h, ← arcOutSet_def]

/-- Two functions `g₁, g₂ : ℕ → ℕ` that agree on all positive integers have identical
`arcInSet`s at every `n : ℕ+`. -/
theorem arcInSet_congr {g₁ g₂ : ℕ → ℕ} (h : ∀ k : ℕ, 0 < k → g₁ k = g₂ k) (n : ℕ+) :
    arcInSet g₁ n = arcInSet g₂ n := by
  rw [arcInSet_def, arcDigraph_congr h, ← arcInSet_def]

/-- `ArithmeticFunction.arcOutSet g` is antitone with respect to divisibility on `ℕ+`: if `m ∣ n`,
then `arcOutSet g n ⊆ arcOutSet g m`. -/
theorem arcOutSet_anti_of_dvd {g : ℕ → ℕ} {m n : ℕ+} (hmn : m ∣ n) :
    arcOutSet g n ⊆ arcOutSet g m := by
  rintro u ⟨N, hnN, hgu⟩
  exact ⟨N, dvd_trans hmn hnN, hgu⟩

/-- Elementwise divisibility transport for `ArithmeticFunction.arcOutSet`: if `m ∣ n` and
`u ∈ arcOutSet g n`, then `u ∈ arcOutSet g m`. -/
theorem mem_arcOutSet_of_dvd {g : ℕ → ℕ} {m n u : ℕ+} (hmn : m ∣ n)
    (hu : u ∈ arcOutSet g n) : u ∈ arcOutSet g m :=
  arcOutSet_anti_of_dvd hmn hu

/-- If `n ∣ N` and `g N = u`, then `u ∈ arcOutSet g n`. -/
theorem mem_arcOutSet_of_dvd_of_eq {g : ℕ → ℕ} {n N u : ℕ+} (hnN : n ∣ N)
    (hgu : g N = (u : ℕ)) : u ∈ arcOutSet g n :=
  ⟨N, hnN, hgu⟩

/-- If `n ∣ N` and `0 < g N`, then `⟨g N, hg⟩ ∈ arcOutSet g n`. -/
theorem mem_arcOutSet_of_dvd_of_pos {g : ℕ → ℕ} {n N : ℕ+} (hnN : n ∣ N)
    (hg : 0 < g N) : ⟨g N, hg⟩ ∈ arcOutSet g n :=
  ⟨N, hnN, rfl⟩

/-- Self-application membership in `ArithmeticFunction.arcOutSet`: whenever `0 < g n`, the
positive integer `⟨g n, hg⟩` belongs to `arcOutSet g n`. -/
theorem self_apply_mem_arcOutSet {g : ℕ → ℕ} {n : ℕ+} (hg : 0 < g n) :
    ⟨g n, hg⟩ ∈ arcOutSet g n :=
  ⟨n, dvd_rfl, rfl⟩

/-- If `g n = u`, then `u ∈ arcOutSet g n`. -/
theorem self_mem_arcOutSet_of_eq {g : ℕ → ℕ} {n u : ℕ+} (hgu : g n = (u : ℕ)) :
    u ∈ arcOutSet g n :=
  ⟨n, dvd_rfl, hgu⟩

/-! ### 3. Cofinite Rays and Prime Powers on `ℕ+` -/

/-- Every upper ray `{n : ℕ+ | a ≤ n}` has finite complement in `ℕ+`. -/
theorem compl_setOf_le_finite (a : ℕ+) : ({n : ℕ+ | a ≤ n}ᶜ).Finite := by
  have hsub : ({n : ℕ+ | a ≤ n}ᶜ) ⊆ ((↑) : ℕ+ → ℕ) ⁻¹' Set.Iio (a : ℕ) := by
    intro n hn
    change ¬ (a ≤ n) at hn
    exact (PNat.coe_lt_coe n a).2 (not_le.mp hn)
  exact ((Set.finite_Iio (a : ℕ)).preimage PNat.coe_injective.injOn).subset hsub

/-- The upper ray `{n : ℕ+ | a ≤ n}` equals `Set.univ` if and only if `a = 1`. -/
theorem setOf_le_eq_univ_iff (a : ℕ+) : {n : ℕ+ | a ≤ n} = Set.univ ↔ a = 1 := by
  refine ⟨fun h ↦ le_one_iff_eq_one.mp ?_, fun h ↦ ?_⟩
  · have h1 : (1 : ℕ+) ∈ {n : ℕ+ | a ≤ n} := h ▸ Set.mem_univ 1
    exact h1
  · subst h
    ext n
    simp

/-- Equivalence between `ℕ+` prime-power representations `p ^ k = n` (`k : ℕ`) and `ℕ`
prime-power representations `p ^ k = (n : ℕ)`. -/
theorem exists_pnat_prime_pow_iff_nat (n : ℕ+) :
    (∃ (p : ℕ+) (k : ℕ), p.Prime ∧ p ^ k = n) ↔
      ∃ (p k : ℕ), p.Prime ∧ p ^ k = (n : ℕ) := by
  refine ⟨fun ⟨p, k, hp, hpk⟩ ↦ ⟨p, k, hp, ?_⟩, fun ⟨p, k, hp, hpk⟩ ↦ ?_⟩
  · rw [← PNat.pow_coe, hpk]
  · let p' : ℕ+ := ⟨p, hp.pos⟩
    refine ⟨p', k, hp, PNat.coe_inj.mp ?_⟩
    rw [PNat.pow_coe]
    exact hpk

/-- A positive integer `n : ℕ+` is of the form `p ^ k` for some `p : ℕ+` prime and `k : ℕ` if
and only if `n = 1` or `IsPrimePow (n : ℕ)`. -/
theorem exists_pnat_prime_pow_iff_eq_one_or_isPrimePow (n : ℕ+) :
    (∃ (p : ℕ+) (k : ℕ), p.Prime ∧ p ^ k = n) ↔ n = 1 ∨ IsPrimePow (n : ℕ) := by
  rw [exists_pnat_prime_pow_iff_nat, isPrimePow_nat_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨p, _ | k, hp, hpk⟩
    · left
      rw [pow_zero] at hpk
      exact PNat.coe_inj.mp hpk.symm
    · exact .inr ⟨p, k + 1, hp, Nat.succ_pos k, hpk⟩
  · rintro (rfl | ⟨p, k, hp, _, hpk⟩)
    · exact ⟨2, 0, Nat.prime_two, rfl⟩
    · exact ⟨p, k, hp, hpk⟩

/-! ### 4. Concrete Non-Degenerate Witnesses -/

/-- Non-degenerate witness for `ArithmeticFunction.arcDigraph`, `ArithmeticFunction.arcOutSet`,
and `ArithmeticFunction.arcInSet` using `Nat.succ`: `2 → 5` (via `N = 4`), whereas `1` has no
incoming arc from `2`. -/
theorem arcDigraph_succ_witness :
    (arcDigraph Nat.succ).Adj 2 5 ∧
      (5 : ℕ+) ∈ arcOutSet Nat.succ 2 ∧
        (2 : ℕ+) ∈ arcInSet Nat.succ 5 ∧
          (1 : ℕ+) ∉ arcOutSet Nat.succ 2 := by
  have hadj : (arcDigraph Nat.succ).Adj 2 5 := ⟨4, ⟨2, rfl⟩, rfl⟩
  refine ⟨hadj, hadj, hadj, ?_⟩
  rintro ⟨N, _, hN⟩
  have hpos : 0 < (N : ℕ) := N.pos
  change (N : ℕ) + 1 = 1 at hN
  omega

/-- Non-degenerate witness for `ArithmeticFunction.exists_pnat_prime_pow_iff_eq_one_or_isPrimePow`:
`4 = 2 ^ 2` admits a prime-power representation, whereas `6` does not. -/
theorem exists_pnat_prime_pow_witness :
    (∃ (p : ℕ+) (k : ℕ), p.Prime ∧ p ^ k = (4 : ℕ+)) ∧
      ¬ ∃ (p : ℕ+) (k : ℕ), p.Prime ∧ p ^ k = (6 : ℕ+) := by
  refine ⟨⟨2, 2, PNat.prime_two, rfl⟩, ?_⟩
  rw [exists_pnat_prime_pow_iff_eq_one_or_isPrimePow]
  decide

end ArithmeticFunction

end
