module

public import PaperLib.Combinatorics.Enumerative.CylindricPartition.LatticePath
public import Mathlib.Data.Fin.VecNotation
public import TauCeti.Algebra.BigOperators.Finset.PartialSum

import Mathlib.Algebra.BigOperators.Fin

/-!
# $\nu$-Paths, $\nu$-Dyck Lattices, and Path Reversal

Given a lattice path $\nu = (\nu_0, \nu_1, \dots, \nu_n)$ from $(0,0)$ to $(m, n)$ where
$\nu_i \in \mathbb{N}$ records the number of East steps at height $i$ and $m = \sum_{i=0}^n \nu_i$,
a *$\nu$-path* is an East--North lattice path from $(0,0)$ to $(m, n)$ lying weakly above $\nu$.
This module builds the foundational path-combinatorial layer on top of
`PaperLib.CylindricPartition.LatticePath` and `TauCeti.prefixSum`:

- **$\nu$-Paths (`PaperLib.Combinatorics.NuPath`)**: models a $\nu$-path by its row step counts
  $\mu = (\mu_0, \dots, \mu_n)$ satisfying prefix dominance
  $\sum_{i \le j} \mu_i \le \sum_{i \le j} \nu_i$ (expressed via `TauCeti.prefixSum (j.1 + 1)`)
  and equal total East steps $\sum_i \mu_i = \sum_i \nu_i$, and establishes a canonical bijection
  `NuPath.equivLatticePath` with `PaperLib.CylindricPartition.LatticePath` instances from $(0,0)$ to
  $(m, n)$ whose vertices lie weakly left of $\nu$.
- **The $\nu$-Dyck lattice (`PaperLib.Combinatorics.NuDyck`)**: endows $\nu$-paths with the
  componentwise weakly-above partial order
  $\mu \le \mu' \iff \forall j,\, \sum_{i \le j} \mu'_i \le \sum_{i \le j} \mu_i$, proves that
  `NuDyck ν` is a finite bounded distributive lattice (`NuDyck.instDistribLattice`,
  `NuDyck.instBoundedOrder`), and characterizes covering relations `NuDyck.covBy_iff` as single
  $EN \to NE$ valley flips.
- **Path reversal involution (`PaperLib.Combinatorics.reverseNuPath`,
  `PaperLib.Combinatorics.NuPath.reverse`, `PaperLib.Combinatorics.NuDyck.reverseIso`)**: defines
  the reversed path $\overleftarrow{\mu}$ reading steps from $(m, n)$ back to $(0, 0)$ while
  swapping North and East steps, proves double reversal `reverseNuPath_reverseNuPath_apply` and
  `NuPath.reverseEquiv`, and constructs the bounded-lattice order isomorphism
  `NuDyck.reverseIso : NuDyck ν ≃o NuDyck (reverseNuPath ν)`.

## Main declarations

- `PaperLib.Combinatorics.NuPath`, `PaperLib.Combinatorics.NuPath.bottom`,
  `PaperLib.Combinatorics.NuPath.top`, `PaperLib.Combinatorics.NuPath.ofPrefixSum`,
  `PaperLib.Combinatorics.NuPath.toLatticePath`, `PaperLib.Combinatorics.NuPath.equivLatticePath`:
  $\nu$-paths and geometric equivalence with constrained `PaperLib.CylindricPartition.LatticePath`
  instances.
- `PaperLib.Combinatorics.NuDyck`, `PaperLib.Combinatorics.NuDyck.instLattice`,
  `PaperLib.Combinatorics.NuDyck.instDistribLattice`,
  `PaperLib.Combinatorics.NuDyck.instBoundedOrder`, `PaperLib.Combinatorics.NuDyck.valleyFlip`,
  `PaperLib.Combinatorics.NuDyck.covBy_iff`: the $\nu$-Dyck distributive lattice and valley-flip
  cover characterization.
- `PaperLib.Combinatorics.reverseRowCount`, `PaperLib.Combinatorics.reverseNuPath`,
  `PaperLib.Combinatorics.NuPath.reverse`, `PaperLib.Combinatorics.NuPath.reverseEquiv`,
  `PaperLib.Combinatorics.NuDyck.reverseIso`: path reversal involution and order isomorphism on
  `NuDyck`.

## References

- L.-F. Préville-Ratelle and X. Viennot, *The enumeration of generalized Tamari intervals*,
  Trans. Amer. Math. Soc. **369** (2017), no. 7, 5219–5239, doi:10.1090/tran/7004.
- W. Fang and L.-F. Préville-Ratelle, *The enumeration of generalized Tamari intervals*,
  European J. Combin. **61** (2017), 69–84, doi:10.1016/j.ejc.2016.10.003.
- M. Bousquet-Mélou, É. Fusy, and L.-F. Préville-Ratelle, *The number of intervals in the
  $m$-Tamari lattices*, Electron. J. Combin. **18** (2011), no. 2, Paper 31,
  doi:10.37236/2027.
* Cesar Ceballos, Clément Chenevière, *On linear intervals in the alt $ν$-Tamari lattices*,
  arXiv:2305.02250 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Combinatorics

open Finset

/-! ### Private Finite Prefix-Sum and Rank Helpers -/

section Helpers

private lemma prefixSum_succ_fin {n : ℕ} (v : Fin (n + 1) → ℕ) (k : Fin n) :
    TauCeti.prefixSum (k.val + 2) v = TauCeti.prefixSum (k.val + 1) v + v k.succ := by
  rw [TauCeti.prefixSum_succ (show k.val + 1 < n + 1 by omega)]
  rfl

private lemma prefixSum_le_sum {n : ℕ} (v : Fin (n + 1) → ℕ) (k : ℕ) :
    TauCeti.prefixSum k v ≤ ∑ i : Fin (n + 1), v i := by
  rw [← TauCeti.prefixSum_of_le (k := max k (n + 1)) (le_max_right _ _) v]
  exact TauCeti.monotone_prefixSum (fun _ ↦ Nat.zero_le _) (le_max_left _ _)

private lemma val_le_prefixSum {n : ℕ} (v : Fin (n + 1) → ℕ) (i : Fin (n + 1)) :
    v i ≤ TauCeti.prefixSum (i.val + 1) v := by
  rw [TauCeti.prefixSum_succ i.isLt]
  exact Nat.le_add_left _ _

private lemma prefixSum_fin_injective {n : ℕ} {u v : Fin (n + 1) → ℕ}
    (h : ∀ j : Fin (n + 1), TauCeti.prefixSum (j.val + 1) u = TauCeti.prefixSum (j.val + 1) v) :
    u = v := by
  apply TauCeti.eq_of_forall_prefixSum_eq
  intro k
  by_cases hk0 : k = 0
  · subst hk0; simp
  · by_cases hkn : k ≤ n + 1
    · let j : Fin (n + 1) := ⟨k - 1, by omega⟩
      have hjk : j.val + 1 = k := by dsimp [j]; omega
      simpa [hjk] using h j
    · rw [TauCeti.prefixSum_of_le (by omega), TauCeti.prefixSum_of_le (by omega),
        ← TauCeti.prefixSum_of_le (k := n + 1) le_rfl u,
        ← TauCeti.prefixSum_of_le (k := n + 1) le_rfl v]
      have hlast := h (Fin.last n)
      rwa [Fin.val_last] at hlast

private lemma card_filter_lt_nat {m r : ℕ} (hr : r ≤ m) :
    (Finset.univ.filter fun u : Fin m ↦ u.val < r).card = r := by
  have hid : (Finset.univ.filter fun u : Fin m ↦ u.val < r) =
      (Finset.range r).attachFin (fun _ ha ↦ lt_of_lt_of_le (Finset.mem_range.mp ha) hr) := by
    ext u; simp
  rw [hid, Finset.card_attachFin, Finset.card_range]

private lemma card_filter_le_nat {m r : ℕ} (hr : r < m) :
    (Finset.univ.filter fun u : Fin m ↦ u.val ≤ r).card = r + 1 := by
  have heq : (Finset.univ.filter fun u : Fin m ↦ u.val ≤ r) =
      Finset.univ.filter fun u : Fin m ↦ u.val < r + 1 := by
    ext u; simp only [mem_filter, mem_univ, true_and]; omega
  rw [heq, card_filter_lt_nat hr]

private lemma card_filter_Ico_nat {m a b : ℕ} (hb : b ≤ m) :
    (Finset.univ.filter fun u : Fin m ↦ a ≤ u.val ∧ u.val < b).card = b - a := by
  have hid : (Finset.univ.filter fun u : Fin m ↦ a ≤ u.val ∧ u.val < b) =
      (Finset.Ico a b).attachFin (fun _ ha ↦ lt_of_lt_of_le (Finset.mem_Ico.mp ha).2 hb) := by
    ext u; simp
  rw [hid, Finset.card_attachFin, Nat.card_Ico]

private lemma eq_of_card_filter_le_eq_of_monotone {m : ℕ} {α : Type*} [LinearOrder α]
    (f₁ f₂ : Fin m → α) (hf₁ : Monotone f₁) (hf₂ : Monotone f₂)
    (hc : ∀ y : α, (Finset.univ.filter fun u ↦ f₁ u ≤ y).card =
      (Finset.univ.filter fun u ↦ f₂ u ≤ y).card) (s : Fin m) : f₁ s = f₂ s := by
  have hiff : ∀ (f : Fin m → α), Monotone f →
      ∀ y, f s ≤ y ↔ s.val + 1 ≤ (Finset.univ.filter fun u ↦ f u ≤ y).card := by
    intro f hf y
    constructor
    · intro hfs
      have hsub : (Finset.univ.filter fun u : Fin m ↦ u.val ≤ s.val) ⊆
          Finset.univ.filter fun u ↦ f u ≤ y := by
        intro u hu; simp only [mem_filter, mem_univ, true_and] at hu ⊢; exact (hf hu).trans hfs
      have hcard := Finset.card_le_card hsub
      rw [card_filter_le_nat s.isLt] at hcard; exact hcard
    · intro hcs
      by_contra hlt
      have hgt : y < f s := lt_of_not_ge hlt
      have hsub : (Finset.univ.filter fun u ↦ f u ≤ y) ⊆
          Finset.univ.filter fun u : Fin m ↦ u.val < s.val := by
        intro u hu; simp only [mem_filter, mem_univ, true_and] at hu ⊢
        by_contra hge; exact absurd ((hf (Nat.le_of_not_lt hge)).trans hu) (not_le_of_gt hgt)
      have hcard := Finset.card_le_card hsub
      rw [card_filter_lt_nat (Nat.le_of_lt s.isLt)] at hcard; omega
  exact le_antisymm
    ((hiff f₁ hf₁ (f₂ s)).mpr ((hc (f₂ s)).symm ▸ (hiff f₂ hf₂ (f₂ s)).mp le_rfl))
    ((hiff f₂ hf₂ (f₁ s)).mpr ((hc (f₁ s)) ▸ (hiff f₁ hf₁ (f₁ s)).mp le_rfl))

private lemma card_lt_eq_of_monotone {n : ℕ} (S : Fin n → ℕ) (hS : Monotone S)
    {r : ℕ} (hr : r ≤ n) (x : ℕ) :
    (Finset.univ.filter fun u : Fin n ↦ S u < x).card = r ↔
      (∀ u : Fin n, u.val < r → S u < x) ∧ (∀ u : Fin n, r ≤ u.val → x ≤ S u) := by
  constructor
  · intro hc
    have hsplit : ∀ u : Fin n, S u < x ↔ u.val < r := by
      by_cases hfull : ∀ u : Fin n, u.val < r → S u < x
      · have hsub : (Finset.univ.filter fun u : Fin n ↦ u.val < r) ⊆
            (Finset.univ.filter fun u : Fin n ↦ S u < x) := fun u hu ↦ by
          simp only [mem_filter, mem_univ, true_and] at hu ⊢; exact hfull u hu
        have heq := Finset.eq_of_subset_of_card_le hsub (by rw [card_filter_lt_nat hr, hc])
        intro u; have hu := Finset.ext_iff.mp heq u
        simp only [mem_filter, mem_univ, true_and] at hu; exact hu.symm
      · push Not at hfull
        rcases hfull with ⟨u₀, hu₀_lt, hxu₀⟩
        have hsub : (Finset.univ.filter fun u : Fin n ↦ S u < x) ⊂
            (Finset.univ.filter fun u : Fin n ↦ u.val < r) := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun u hu ↦ ?_, fun heq ↦ ?_⟩
          · simp only [mem_filter, mem_univ, true_and] at hu ⊢
            by_contra hge
            have hmono := hS (show u₀ ≤ u from Nat.le_of_not_lt fun h ↦ hge (lt_trans h hu₀_lt))
            omega
          · have hmem : u₀ ∈ Finset.univ.filter fun u : Fin n ↦ u.val < r :=
              mem_filter.mpr ⟨mem_univ _, hu₀_lt⟩
            rw [← heq] at hmem; simp only [mem_filter, mem_univ, true_and] at hmem; omega
        have hlt := Finset.card_lt_card hsub
        rw [card_filter_lt_nat hr] at hlt; omega
    exact ⟨fun u hu ↦ (hsplit u).mpr hu, fun u hu ↦ by
      by_contra hlt; have := (hsplit u).mp (lt_of_not_ge hlt); omega⟩
  · rintro ⟨h₁, h₂⟩
    have heq : (Finset.univ.filter fun u : Fin n ↦ S u < x) =
        Finset.univ.filter fun u : Fin n ↦ u.val < r := by
      ext u; simp only [mem_filter, mem_univ, true_and]
      exact ⟨fun hu ↦ by by_contra hge; have := h₂ u (Nat.le_of_not_lt hge); omega, h₁ u⟩
    rw [heq, card_filter_lt_nat hr]

end Helpers

/-! ### $\nu$-Paths -/

section NuPathDef

/-- A $\nu$-path above `ν : Fin (n + 1) → ℕ`, represented by its row step counts
`μ = (μ₀, …, μₙ)` satisfying prefix dominance `∑ i ≤ j, μ i ≤ ∑ i ≤ j, ν i` and equal total
East steps `∑ i, μ i = ∑ i, ν i`. -/
@[ext]
structure NuPath {n : ℕ} (ν : Fin (n + 1) → ℕ) where
  /-- Number of East steps in each horizontal row `0, …, n`. -/
  rowSteps : Fin (n + 1) → ℕ
  /-- Weakly-above invariant: cumulative East steps up through row `j` are at most those of `ν`. -/
  prefixSum_le (j : Fin (n + 1)) :
    TauCeti.prefixSum (j.val + 1) rowSteps ≤ TauCeti.prefixSum (j.val + 1) ν
  /-- Same endpoint invariant: total East steps equal those of `ν`. -/
  sum_eq : ∑ i : Fin (n + 1), rowSteps i = ∑ i : Fin (n + 1), ν i
  deriving DecidableEq

namespace NuPath

/-- Total number of East steps of any $\nu$-path. -/
@[expose] def eastCount {n : ℕ} (ν : Fin (n + 1) → ℕ) : ℕ := ∑ i : Fin (n + 1), ν i

/-- Definitional expansion of `NuPath.eastCount`. -/
theorem eastCount_def {n : ℕ} (ν : Fin (n + 1) → ℕ) :
    eastCount ν = ∑ i : Fin (n + 1), ν i := rfl

/-- Total East steps of a `NuPath ν` equal `eastCount ν`. -/
@[simp, grind =] theorem sum_rowSteps {n : ℕ} {ν : Fin (n + 1) → ℕ} (μ : NuPath ν) :
    ∑ i : Fin (n + 1), μ.rowSteps i = eastCount ν := μ.sum_eq

/-- Weakly-above dominance holds for arbitrary prefix length `k : ℕ`. -/
theorem prefixSum_le_nat {n : ℕ} {ν : Fin (n + 1) → ℕ} (μ : NuPath ν) (k : ℕ) :
    TauCeti.prefixSum k μ.rowSteps ≤ TauCeti.prefixSum k ν := by
  by_cases hk0 : k = 0
  · subst hk0; simp
  · by_cases hkn : k ≤ n + 1
    · have hj := μ.prefixSum_le ⟨k - 1, by omega⟩
      have hsub : k - 1 + 1 = k := by omega
      rwa [hsub] at hj
    · rw [TauCeti.prefixSum_of_le (by omega), TauCeti.prefixSum_of_le (by omega), μ.sum_eq]

/-- Every prefix sum of `μ` is at most `eastCount ν`. -/
theorem prefixSum_le_eastCount {n : ℕ} {ν : Fin (n + 1) → ℕ} (μ : NuPath ν) (k : ℕ) :
    TauCeti.prefixSum k μ.rowSteps ≤ eastCount ν :=
  (prefixSum_le_sum μ.rowSteps k).trans_eq μ.sum_eq

/-- Every row count `μ.rowSteps i` is bounded by `eastCount ν`. -/
theorem rowSteps_le_eastCount {n : ℕ} {ν : Fin (n + 1) → ℕ} (μ : NuPath ν)
    (i : Fin (n + 1)) : μ.rowSteps i ≤ eastCount ν :=
  (val_le_prefixSum μ.rowSteps i).trans (μ.prefixSum_le_eastCount (i.val + 1))

/-- Two `NuPath`s with identical prefix sums up through every row `j` are equal. -/
theorem ext_of_prefixSum {n : ℕ} {ν : Fin (n + 1) → ℕ} {μ₁ μ₂ : NuPath ν}
    (h : ∀ j : Fin (n + 1),
      TauCeti.prefixSum (j.val + 1) μ₁.rowSteps = TauCeti.prefixSum (j.val + 1) μ₂.rowSteps) :
    μ₁ = μ₂ :=
  NuPath.ext (prefixSum_fin_injective h)

/-- The minimal $\nu$-path (identical to `ν` itself). -/
@[expose] def bottom {n : ℕ} (ν : Fin (n + 1) → ℕ) : NuPath ν where
  rowSteps := ν
  prefixSum_le _ := le_rfl
  sum_eq := rfl

/-- Row step vector of `bottom ν` is `ν`. -/
@[simp, grind =] theorem rowSteps_bottom {n : ℕ} (ν : Fin (n + 1) → ℕ) :
    (bottom ν).rowSteps = ν := rfl

/-- Prefix sums of `bottom ν` equal `TauCeti.prefixSum k ν`. -/
@[simp, grind =] theorem prefixSum_bottom {n : ℕ} (ν : Fin (n + 1) → ℕ) (k : ℕ) :
    TauCeti.prefixSum k (bottom ν).rowSteps = TauCeti.prefixSum k ν := rfl

theorem prefixSum_top_fn {n : ℕ} (ν : Fin (n + 1) → ℕ) (k : ℕ) :
    TauCeti.prefixSum k (fun i : Fin (n + 1) ↦ if i = Fin.last n then eastCount ν else 0) =
      if k ≤ n then 0 else eastCount ν := by
  rw [TauCeti.prefixSum_def]
  split_ifs with hk
  · refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hi_lt : i.val < k := (mem_filter.mp hi).2
    have hne : i ≠ Fin.last n := fun h ↦ by subst h; rw [Fin.val_last] at hi_lt; omega
    simp [hne]
  · have hfilt : (Finset.univ.filter fun i : Fin (n + 1) ↦ i.val < k) = Finset.univ := by
      ext i; simp only [mem_filter, mem_univ, true_and, iff_true]; have := i.isLt; omega
    rw [hfilt, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _)]

/-- The maximal $\nu$-path $1^\nu = N^n E^m$, placing all East steps on row `n`. -/
@[expose] def top {n : ℕ} (ν : Fin (n + 1) → ℕ) : NuPath ν where
  rowSteps i := if i = Fin.last n then eastCount ν else 0
  prefixSum_le j := by
    rw [prefixSum_top_fn]
    split_ifs with hj
    · exact Nat.zero_le _
    · have hjn : j.val = n := by have := j.isLt; omega
      rw [hjn, TauCeti.prefixSum_of_le le_rfl ν, eastCount_def]
  sum_eq := by simp [eastCount_def]

/-- Row step evaluation of `top ν`. -/
@[simp, grind =] theorem rowSteps_top {n : ℕ} (ν : Fin (n + 1) → ℕ) (i : Fin (n + 1)) :
    (top ν).rowSteps i = if i = Fin.last n then eastCount ν else 0 := rfl

/-- Prefix sums of `top ν` vanish up to `n` and equal `eastCount ν` above `n`. -/
@[simp, grind =] theorem prefixSum_top {n : ℕ} (ν : Fin (n + 1) → ℕ) (k : ℕ) :
    TauCeti.prefixSum k (top ν).rowSteps = if k ≤ n then 0 else eastCount ν :=
  prefixSum_top_fn ν k

/-- `NuPath ν` is canonically inhabited by `bottom ν`. -/
instance instInhabited {n : ℕ} (ν : Fin (n + 1) → ℕ) : Inhabited (NuPath ν) := ⟨bottom ν⟩

theorem prefixSum_diffSteps {n : ℕ} (f : ℕ → ℕ) (hf0 : f 0 = 0)
    (hf_mono : ∀ k ≤ n, f k ≤ f (k + 1)) {k : ℕ} (hk : k ≤ n + 1) :
    TauCeti.prefixSum k (fun i : Fin (n + 1) ↦ f (i.val + 1) - f i.val) = f k := by
  induction k with
  | zero => rw [TauCeti.prefixSum_zero, hf0]
  | succ k ih =>
    rw [TauCeti.prefixSum_succ hk, ih (Nat.le_of_lt hk)]
    have hle := hf_mono k (Nat.lt_succ_iff.mp hk)
    dsimp only
    omega

/-- Construct a `NuPath ν` from any monotone prefix-sum function `f : ℕ → ℕ` with `f 0 = 0`,
bounded by `TauCeti.prefixSum (j.1 + 1) ν`, and satisfying `f (n + 1) = ∑ i, ν i`. -/
@[expose] def ofPrefixSum {n : ℕ} (ν : Fin (n + 1) → ℕ) (f : ℕ → ℕ) (hf0 : f 0 = 0)
    (hf_mono : ∀ k ≤ n, f k ≤ f (k + 1))
    (hf_le : ∀ j : Fin (n + 1), f (j.val + 1) ≤ TauCeti.prefixSum (j.val + 1) ν)
    (hf_last : f (n + 1) = ∑ i : Fin (n + 1), ν i) : NuPath ν where
  rowSteps i := f (i.val + 1) - f i.val
  prefixSum_le j := by
    rw [prefixSum_diffSteps f hf0 hf_mono j.isLt]
    exact hf_le j
  sum_eq := by
    rw [← TauCeti.prefixSum_of_le (k := n + 1) le_rfl,
      prefixSum_diffSteps f hf0 hf_mono le_rfl, hf_last]

/-- Prefix sums of `ofPrefixSum ν f` recover `f k` for all `k ≤ n + 1`. -/
@[simp, grind =] theorem prefixSum_ofPrefixSum {n : ℕ} (ν : Fin (n + 1) → ℕ) (f : ℕ → ℕ)
    (hf0 : f 0 = 0) (hf_mono : ∀ k ≤ n, f k ≤ f (k + 1))
    (hf_le : ∀ j : Fin (n + 1), f (j.val + 1) ≤ TauCeti.prefixSum (j.val + 1) ν)
    (hf_last : f (n + 1) = ∑ i : Fin (n + 1), ν i) {k : ℕ} (hk : k ≤ n + 1) :
    TauCeti.prefixSum k (ofPrefixSum ν f hf0 hf_mono hf_le hf_last).rowSteps = f k :=
  prefixSum_diffSteps f hf0 hf_mono hk

/-- Computable `Fintype` instance on `NuPath ν` via bounded finite step sequences. -/
instance instFintype {n : ℕ} (ν : Fin (n + 1) → ℕ) : Fintype (NuPath ν) :=
  Fintype.ofEquiv
    { f : Fin (n + 1) → Fin (eastCount ν + 1) //
        (∀ j : Fin (n + 1),
          TauCeti.prefixSum (j.val + 1) (fun i ↦ (f i).val) ≤ TauCeti.prefixSum (j.val + 1) ν) ∧
        (∑ i, (f i).val = eastCount ν) }
    { toFun f := ⟨fun i ↦ (f.val i).val, f.property.1, f.property.2⟩
      invFun μ := ⟨fun i ↦ ⟨μ.rowSteps i, Nat.lt_succ_of_le (μ.rowSteps_le_eastCount i)⟩,
        μ.prefixSum_le, μ.sum_eq⟩
      left_inv _ := Subtype.ext (funext fun _ ↦ Fin.ext rfl)
      right_inv _ := NuPath.ext rfl }

end NuPath

end NuPathDef

/-! ### Equivalence with Constrained Lattice Paths -/

section LatticePathEquiv

/-- Step list placing `r i` East steps (`false`) at row `i` separated by `n` North steps
(`true`). -/
@[expose] def stepsOfRowList : List ℕ → List Bool
  | [] => []
  | [a] => List.replicate a false
  | a :: b :: t => List.replicate a false ++ true :: stepsOfRowList (b :: t)

/-- Definitional expansion of `stepsOfRowList`. -/
theorem stepsOfRowList_def (l : List ℕ) :
    stepsOfRowList l = match l with
      | [] => []
      | [a] => List.replicate a false
      | a :: b :: t => List.replicate a false ++ true :: stepsOfRowList (b :: t) := by
  cases l with | nil => rfl | cons _ t => cases t <;> rfl

@[simp, grind =] theorem stepsOfRowList_nil : stepsOfRowList [] = [] := rfl

@[simp, grind =] theorem stepsOfRowList_singleton (a : ℕ) :
    stepsOfRowList [a] = List.replicate a false := rfl

@[simp, grind =] theorem stepsOfRowList_cons_cons (a b : ℕ) (t : List ℕ) :
    stepsOfRowList (a :: b :: t) =
      List.replicate a false ++ true :: stepsOfRowList (b :: t) := rfl

theorem count_false_stepsOfRowList (l : List ℕ) :
    (stepsOfRowList l).count false = l.sum := by
  match l with
  | [] => simp
  | [a] => simp
  | a :: b :: t =>
    rw [stepsOfRowList_cons_cons, List.count_append, List.count_cons_of_ne (by decide),
      List.count_replicate]
    simp [count_false_stepsOfRowList (b :: t)]

theorem count_true_stepsOfRowList (l : List ℕ) (hl : l ≠ []) :
    (stepsOfRowList l).count true = l.length - 1 := by
  match l with
  | [] => exact (hl rfl).elim
  | [a] => simp [List.count_replicate]
  | a :: b :: t =>
    rw [stepsOfRowList_cons_cons, List.count_append, List.count_cons_self,
      List.count_replicate, count_true_stepsOfRowList (b :: t) (List.cons_ne_nil _ _)]
    simp only [beq_iff_eq, Bool.false_eq_true, ↓reduceIte, List.length_cons]
    omega

private lemma eastHeights_stepsOfRowList (y₀ : ℕ) (l : List ℕ) :
    PaperLib.CylindricPartition.eastHeights (y₀ : ℤ) (stepsOfRowList l) =
      (List.zipIdx l y₀).flatMap fun p ↦ List.replicate p.1 (p.2 : ℤ) := by
  match l with
  | [] => simp
  | [a] =>
    induction a with
    | zero => simp
    | succ a ih => simpa [List.replicate_succ] using ih
  | a :: b :: t =>
    have ha : ∀ k : ℕ, PaperLib.CylindricPartition.eastHeights (y₀ : ℤ)
        (List.replicate k false ++ true :: stepsOfRowList (b :: t)) =
        List.replicate k (y₀ : ℤ) ++
          PaperLib.CylindricPartition.eastHeights ((y₀ + 1 : ℕ) : ℤ) (stepsOfRowList (b :: t)) := by
      intro k; induction k with
      | zero => simp [Nat.cast_add]
      | succ k ihk => simp [List.replicate_succ, ihk]
    rw [stepsOfRowList_cons_cons, ha a, eastHeights_stepsOfRowList (y₀ + 1) (b :: t)]
    simp [List.zipIdx_cons]

/-- Canonical `PaperLib.CylindricPartition.LatticePath` from `(0, 0)` to `(eastCount ν, n)`
associated with a `NuPath ν`. -/
@[expose] def NuPath.toLatticePath {n : ℕ} {ν : Fin (n + 1) → ℕ} (μ : NuPath ν) :
    PaperLib.CylindricPartition.LatticePath (0, 0) ((NuPath.eastCount ν : ℤ), (n : ℤ)) :=
  ⟨stepsOfRowList (List.ofFn μ.rowSteps), by
    have hcf := count_false_stepsOfRowList (List.ofFn μ.rowSteps)
    have hct := count_true_stepsOfRowList (List.ofFn μ.rowSteps) (by simp)
    rw [List.sum_ofFn] at hcf
    rw [List.length_ofFn, Nat.add_sub_cancel] at hct
    ext <;> simp only [PaperLib.CylindricPartition.endPoint_def, zero_add, hcf, hct,
      μ.sum_rowSteps]⟩

/-- Definitional step list of `μ.toLatticePath`. -/
theorem NuPath.toLatticePath_steps {n : ℕ} {ν : Fin (n + 1) → ℕ} (μ : NuPath ν) :
    μ.toLatticePath.steps = stepsOfRowList (List.ofFn μ.rowSteps) := rfl

private lemma count_eq_of_flatMap_replicate (y₀ y : ℕ) (l : List ℕ) (hy : y₀ ≤ y) :
    ((List.zipIdx l y₀).flatMap fun p ↦ List.replicate p.1 (p.2 : ℤ)).count (y : ℤ) =
      if h : y - y₀ < l.length then l[y - y₀] else 0 := by
  induction l generalizing y₀ y with
  | nil => simp
  | cons a t ih =>
    rw [List.zipIdx_cons, List.flatMap_cons, List.count_append, List.count_replicate]
    by_cases h0 : y = y₀
    · subst h0
      have hz : ((List.zipIdx t (y + 1)).flatMap fun p ↦ List.replicate p.1 (p.2 : ℤ)).count
          (y : ℤ) = 0 := by
        rw [List.count_eq_zero]; intro hmem
        rcases List.mem_flatMap.mp hmem with ⟨⟨_, v⟩, huv, hrep⟩
        have := List.mem_zipIdx huv; have : (y : ℤ) = (v : ℤ) := List.eq_of_mem_replicate hrep
        omega
      simp [hz]
    · have hne : ¬ (y₀ : ℤ) = (y : ℤ) := by omega
      have ih1 := ih (y₀ + 1) y (by omega)
      have hsub : y - y₀ = (y - (y₀ + 1)) + 1 := by omega
      simp [hne, ih1, hsub]

/-- Number of East steps of `μ.toLatticePath` at height `i` equals `μ.rowSteps i`. -/
theorem NuPath.count_eastHeights_toLatticePath {n : ℕ} {ν : Fin (n + 1) → ℕ} (μ : NuPath ν)
    (i : Fin (n + 1)) :
    (PaperLib.CylindricPartition.eastHeights 0 μ.toLatticePath.steps).count (i.val : ℤ) =
      μ.rowSteps i := by
  rw [NuPath.toLatticePath_steps]
  have he := eastHeights_stepsOfRowList 0 (List.ofFn μ.rowSteps)
  simp only [Nat.cast_zero] at he
  rw [he, count_eq_of_flatMap_replicate 0 i.val (List.ofFn μ.rowSteps) (Nat.zero_le _)]
  simp only [Nat.sub_zero, List.length_ofFn, i.isLt, ↓reduceDIte, List.getElem_ofFn, Fin.eta]

theorem card_filter_eastHeight_eq {n : ℕ} {ν : Fin (n + 1) → ℕ}
    (P : PaperLib.CylindricPartition.LatticePath (0, 0) ((NuPath.eastCount ν : ℤ), (n : ℤ)))
    (i : Fin (n + 1)) :
    (Finset.univ.filter fun t : Fin (NuPath.eastCount ν) ↦ P.eastHeight t = (i.val : ℤ)).card =
      (PaperLib.CylindricPartition.eastHeights 0 P.steps).count (i.val : ℤ) := by
  have hlen : (PaperLib.CylindricPartition.eastHeights 0 P.steps).length = NuPath.eastCount ν := by
    rw [PaperLib.CylindricPartition.eastHeights_length]; have hcf :=
      P.count_false; dsimp only at hcf; omega
  have hcon : List.ofFn P.eastHeight = PaperLib.CylindricPartition.eastHeights 0 P.steps := by
    refine List.ext_getElem (by rw [List.length_ofFn, hlen]; dsimp only; omega) fun k hk1 _ ↦ ?_
    rw [List.getElem_ofFn, P.eastHeight_def]
  rw [← hcon, List.count_ofFn]; rfl

theorem card_filter_eastHeight_le {n : ℕ} {ν : Fin (n + 1) → ℕ}
    (P : PaperLib.CylindricPartition.LatticePath (0, 0) ((NuPath.eastCount ν : ℤ), (n : ℤ)))
    (j : Fin (n + 1)) :
    TauCeti.prefixSum (j.val + 1) (fun i : Fin (n + 1) ↦
      (Finset.univ.filter fun t : Fin (NuPath.eastCount ν) ↦
        P.eastHeight t = (i.val : ℤ)).card) =
      (Finset.univ.filter fun t : Fin (NuPath.eastCount ν) ↦ P.eastHeight t ≤
          (j.val : ℤ)).card := by
  rw [TauCeti.prefixSum_def]
  have hbi : (Finset.univ.filter fun t : Fin (NuPath.eastCount ν) ↦
      P.eastHeight t ≤ (j.val : ℤ)) =
      (Finset.univ.filter fun i : Fin (n + 1) ↦ i.val < j.val + 1).biUnion fun i ↦
        Finset.univ.filter fun t : Fin (NuPath.eastCount ν) ↦ P.eastHeight t = (i.val : ℤ) := by
    ext t; simp only [mem_filter, mem_univ, true_and, mem_biUnion]
    constructor
    · intro ht; have hb := P.eastHeight_bounds t; dsimp only at hb
      have hnat : (P.eastHeight t).toNat < n + 1 := by omega
      exact ⟨⟨(P.eastHeight t).toNat, hnat⟩, by dsimp only; omega, by dsimp only; omega⟩
    · rintro ⟨i, hij, hti⟩; omega
  rw [hbi, Finset.card_biUnion]
  intro a _ b _ hab
  exact Finset.disjoint_left.mpr fun t ha hb ↦ by
    simp only [mem_filter, mem_univ, true_and] at ha hb; exact hab (Fin.ext (by omega))

theorem sum_card_filter_eastHeight {n : ℕ} {ν : Fin (n + 1) → ℕ}
    (P : PaperLib.CylindricPartition.LatticePath (0, 0) ((NuPath.eastCount ν : ℤ), (n : ℤ))) :
    (∑ i : Fin (n + 1), (Finset.univ.filter fun t : Fin (NuPath.eastCount ν) ↦
      P.eastHeight t = (i.val : ℤ)).card) = NuPath.eastCount ν := by
  have h0 := card_filter_eastHeight_le P (Fin.last n)
  rw [Fin.val_last] at h0
  rw [← TauCeti.prefixSum_of_le (k := n + 1) le_rfl, h0]
  have hall : (Finset.univ.filter fun t : Fin (NuPath.eastCount ν) ↦
      P.eastHeight t ≤ (n : ℤ)) = Finset.univ := by
    ext t; simp only [mem_filter, mem_univ, true_and, iff_true]
    exact (P.eastHeight_bounds t).2
  rw [hall, Finset.card_univ, Fintype.card_fin]

theorem rightmost_vertex_in_row {n : ℕ} {ν : Fin (n + 1) → ℕ}
    (P : PaperLib.CylindricPartition.LatticePath (0, 0) ((NuPath.eastCount ν : ℤ), (n : ℤ)))
    (j : Fin (n + 1)) :
    let x := (Finset.univ.filter fun t : Fin (NuPath.eastCount ν) ↦
      P.eastHeight t ≤ (j.val : ℤ)).card
    ((x : ℤ), (j.val : ℤ)) ∈ P.vertices := by
  intro x
  rw [P.mem_vertices_iff]
  have hx_le : x ≤ NuPath.eastCount ν :=
    (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin _)
  refine ⟨Int.natCast_nonneg _, by omega, ?_, ?_⟩
  · simp only [P.yMin_def, sub_zero]
    split_ifs with h1 h2
    · have hidx_eq : (⟨((x : ℤ) - 1).toNat, by omega⟩ : Fin (NuPath.eastCount ν)) =
          ⟨x - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [hidx_eq]
      by_contra hgt; push Not at hgt
      have hsub : (Finset.univ.filter fun t : Fin (NuPath.eastCount ν) ↦
          P.eastHeight t ≤ (j.val : ℤ)) ⊆
          Finset.univ.filter fun t : Fin (NuPath.eastCount ν) ↦ t.val < x - 1 := by
        intro t ht; simp only [mem_filter, mem_univ, true_and] at ht ⊢
        by_contra hge
        have hmono := P.eastHeight_mono
          (show (⟨x - 1, by omega⟩ : Fin (NuPath.eastCount ν)) ≤ t from
            Fin.le_def.mpr (by dsimp only; omega))
        omega
      have hcard := Finset.card_le_card hsub
      rw [card_filter_lt_nat (by omega)] at hcard
      change x ≤ x - 1 at hcard; omega
    · omega
    · omega
  · simp only [P.yMax_def, sub_zero]
    split_ifs with h1 h2
    · have hidx_eq : (⟨(x : ℤ).toNat, by omega⟩ : Fin (NuPath.eastCount ν)) =
          ⟨x, by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [hidx_eq]
      by_contra hlt; push Not at hlt
      have hsub : Finset.univ.filter (fun t : Fin (NuPath.eastCount ν) ↦ t.val ≤ x) ⊆
          Finset.univ.filter fun t : Fin (NuPath.eastCount ν) ↦
            P.eastHeight t ≤ (j.val : ℤ) := by
        intro t ht; simp only [mem_filter, mem_univ, true_and] at ht ⊢
        exact (P.eastHeight_mono (show t ≤ ⟨x, by omega⟩ from ht)).trans (le_of_lt hlt)
      have hcard := Finset.card_le_card hsub
      rw [card_filter_le_nat (by omega)] at hcard
      change x + 1 ≤ x at hcard; omega
    · omega
    · omega

theorem vertex_fst_le_card_filter {n : ℕ} {ν : Fin (n + 1) → ℕ}
    (P : PaperLib.CylindricPartition.LatticePath (0, 0) ((NuPath.eastCount ν : ℤ), (n : ℤ)))
    {j : Fin (n + 1)} {x : ℤ} (hx : (x, (j.val : ℤ)) ∈ P.vertices) :
    x ≤ ((Finset.univ.filter fun t : Fin (NuPath.eastCount ν) ↦
      P.eastHeight t ≤ (j.val : ℤ)).card : ℤ) := by
  rcases P.mem_vertices_bounds hx with ⟨hx0, hxm, hymin, -⟩
  by_cases hxpos : 0 < x
  · have hymin' : P.yMin x = P.eastHeight ⟨(x - 1).toNat, by omega⟩ := by
      rw [P.yMin_def, dite_eq_left ⟨hxpos, hxm⟩]; congr 1; ext; simp
    have hle_j : P.eastHeight ⟨(x - 1).toNat, by omega⟩ ≤ (j.val : ℤ) := hymin' ▸ hymin
    have hsub : (Finset.univ.filter fun t : Fin (NuPath.eastCount ν) ↦ t.val ≤ (x - 1).toNat) ⊆
        Finset.univ.filter fun t : Fin (NuPath.eastCount ν) ↦ P.eastHeight t ≤ (j.val : ℤ) := by
      intro t ht; simp only [mem_filter, mem_univ, true_and] at ht ⊢
      exact (P.eastHeight_mono (show t ≤ ⟨(x - 1).toNat, by omega⟩ from ht)).trans hle_j
    have hcard := Finset.card_le_card hsub
    rw [card_filter_le_nat (by omega)] at hcard; omega
  · omega

/-- Canonical equivalence between `NuPath ν` and `PaperLib.CylindricPartition.LatticePath` paths
from `(0, 0)` to `(eastCount ν, n)` whose vertices lie weakly left of `ν`. -/
@[expose] def NuPath.equivLatticePath {n : ℕ} (ν : Fin (n + 1) → ℕ) :
    NuPath ν ≃
      { P : PaperLib.CylindricPartition.LatticePath (0, 0) ((NuPath.eastCount ν : ℤ), (n : ℤ)) //
          ∀ (j : Fin (n + 1)) (x : ℤ),
            (x, (j.val : ℤ)) ∈ P.vertices → x ≤ ((TauCeti.prefixSum (j.val + 1) ν : ℕ) : ℤ) } where
  toFun μ := ⟨μ.toLatticePath, fun j x hx ↦ by
    have hle := vertex_fst_le_card_filter μ.toLatticePath hx
    have hcard : (Finset.univ.filter fun t : Fin (NuPath.eastCount ν) ↦
        μ.toLatticePath.eastHeight t ≤ (j.val : ℤ)).card =
        TauCeti.prefixSum (j.val + 1) μ.rowSteps := by
      rw [← card_filter_eastHeight_le]
      congr 2; funext i; rw [card_filter_eastHeight_eq, μ.count_eastHeights_toLatticePath i]
    rw [hcard] at hle; exact hle.trans (Int.ofNat_le.mpr (μ.prefixSum_le j))⟩
  invFun P :=
    { rowSteps i :=
        (Finset.univ.filter fun t : Fin (NuPath.eastCount ν) ↦
          P.val.eastHeight t = (i.val : ℤ)).card
      prefixSum_le j := by
        rw [card_filter_eastHeight_le]
        exact Int.ofNat_le.mp (P.property j _ (rightmost_vertex_in_row P.val j))
      sum_eq := sum_card_filter_eastHeight P.val }
  left_inv μ := by
    ext i; dsimp only; rw [card_filter_eastHeight_eq, μ.count_eastHeights_toLatticePath i]
  right_inv P := by
    apply Subtype.ext
    apply (PaperLib.CylindricPartition.LatticePath.equivMonotone (A := (0, 0))
      (E := ((NuPath.eastCount ν : ℤ), (n : ℤ)))
      (Int.natCast_nonneg _) (Int.natCast_nonneg _)).injective
    apply Subtype.ext; funext t
    set μP : NuPath ν :=
      { rowSteps i := (Finset.univ.filter fun u : Fin (NuPath.eastCount ν) ↦
          P.val.eastHeight u = (i.val : ℤ)).card
        prefixSum_le j := by
          rw [card_filter_eastHeight_le]
          exact Int.ofNat_le.mp (P.property j _ (rightmost_vertex_in_row P.val j))
        sum_eq := sum_card_filter_eastHeight P.val }
    have hcount_eq : ∀ y : ℤ,
        (Finset.univ.filter fun u : Fin (NuPath.eastCount ν) ↦
          μP.toLatticePath.eastHeight u = y).card =
        (Finset.univ.filter fun u : Fin (NuPath.eastCount ν) ↦
          P.val.eastHeight u = y).card := by
      intro y; by_cases hy : 0 ≤ y ∧ y ≤ (n : ℤ)
      · let i : Fin (n + 1) := ⟨y.toNat, by omega⟩
        have hyi : (i.val : ℤ) = y := by simp [i]; omega
        rw [← hyi, card_filter_eastHeight_eq, μP.count_eastHeights_toLatticePath i]
      · have h0 : ∀ Q : PaperLib.CylindricPartition.LatticePath (0, 0) ((NuPath.eastCount ν : ℤ),
        (n : ℤ)),
            (Finset.univ.filter fun u : Fin (NuPath.eastCount ν) ↦ Q.eastHeight u = y) = ∅ := by
          intro Q; ext u; simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
          have := Q.eastHeight_bounds u; omega
        rw [h0 μP.toLatticePath, h0 P.val]
    have hle_count : ∀ y : ℤ,
        (Finset.univ.filter fun u : Fin (NuPath.eastCount ν) ↦
          μP.toLatticePath.eastHeight u ≤ y).card =
        (Finset.univ.filter fun u : Fin (NuPath.eastCount ν) ↦
          P.val.eastHeight u ≤ y).card := by
      intro y
      by_cases hy0 : y < 0
      · have hem : ∀ Q : PaperLib.CylindricPartition.LatticePath (0, 0) ((NuPath.eastCount ν : ℤ),
        (n : ℤ)),
            (Finset.univ.filter fun u : Fin (NuPath.eastCount ν) ↦ Q.eastHeight u ≤ y) = ∅ := by
          intro Q; ext u; simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
          have := Q.eastHeight_bounds u; omega
        rw [hem μP.toLatticePath, hem P.val]
      · by_cases hyn : (n : ℤ) ≤ y
        · have hall :
              ∀ Q : PaperLib.CylindricPartition.LatticePath (0, 0) ((NuPath.eastCount ν : ℤ),
                (n : ℤ)),
              (Finset.univ.filter fun u : Fin (NuPath.eastCount ν) ↦ Q.eastHeight u ≤ y) =
                Finset.univ := by
            intro Q; ext u; simp only [mem_filter, mem_univ, true_and, iff_true]
            have := Q.eastHeight_bounds u; omega
          rw [hall μP.toLatticePath, hall P.val]
        · let j : Fin (n + 1) := ⟨y.toNat, by omega⟩
          have hyj : (j.val : ℤ) = y := by dsimp [j]; omega
          rw [← hyj, ← card_filter_eastHeight_le, ← card_filter_eastHeight_le]
          congr 2; funext i; exact hcount_eq (i.val : ℤ)
    exact eq_of_card_filter_le_eq_of_monotone μP.toLatticePath.eastHeight P.val.eastHeight
      μP.toLatticePath.eastHeight_mono P.val.eastHeight_mono hle_count t

/-- Evaluation of `NuPath.equivLatticePath` on `μ`. -/
@[simp, grind =] theorem NuPath.equivLatticePath_apply {n : ℕ} (ν : Fin (n + 1) → ℕ)
    (μ : NuPath ν) : (NuPath.equivLatticePath ν μ).val = μ.toLatticePath := rfl

end LatticePathEquiv

/-! ### The $\nu$-Dyck Lattice -/

section NuDyckSec

/-- Order wrapper equipping `NuPath ν` with the $\nu$-Dyck lattice structure, where `x ≤ y`
means `y` lies weakly above `x`
(`∀ j, TauCeti.prefixSum (j.1 + 1) y ≤ TauCeti.prefixSum (j.1 + 1) x`). -/
@[ext]
structure NuDyck {n : ℕ} (ν : Fin (n + 1) → ℕ) where
  /-- Underlying $\nu$-path. -/
  path : NuPath ν
  deriving DecidableEq

namespace NuDyck

/-- Computable `Fintype` instance on `NuDyck ν`. -/
instance instFintype {n : ℕ} (ν : Fin (n + 1) → ℕ) : Fintype (NuDyck ν) :=
  Fintype.ofEquiv (NuPath ν) ⟨NuDyck.mk, NuDyck.path, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- `NuDyck ν` is inhabited by `NuPath.bottom ν`. -/
instance instInhabited {n : ℕ} (ν : Fin (n + 1) → ℕ) : Inhabited (NuDyck ν) :=
  ⟨⟨NuPath.bottom ν⟩⟩

/-- Order relation on `NuDyck ν`: `x ≤ y` means `y` lies weakly above `x`. -/
instance instLE {n : ℕ} (ν : Fin (n + 1) → ℕ) : LE (NuDyck ν) where
  le x y := ∀ j : Fin (n + 1),
    TauCeti.prefixSum (j.val + 1) y.path.rowSteps ≤ TauCeti.prefixSum (j.val + 1) x.path.rowSteps

/-- Characterization of the order relation on `NuDyck ν`. -/
theorem le_iff {n : ℕ} {ν : Fin (n + 1) → ℕ} {x y : NuDyck ν} :
    x ≤ y ↔ ∀ j : Fin (n + 1),
      TauCeti.prefixSum (j.val + 1) y.path.rowSteps ≤
          TauCeti.prefixSum (j.val + 1) x.path.rowSteps :=
  Iff.rfl

/-- Natural-number prefix sum characterization of the order relation on `NuDyck ν`. -/
theorem le_iff_nat {n : ℕ} {ν : Fin (n + 1) → ℕ} {x y : NuDyck ν} :
    x ≤ y ↔ ∀ k : ℕ,
      TauCeti.prefixSum k y.path.rowSteps ≤ TauCeti.prefixSum k x.path.rowSteps := by
  constructor
  · intro h k
    by_cases hk0 : k = 0
    · subst hk0; simp
    · by_cases hkn : k ≤ n + 1
      · have hj := h ⟨k - 1, by omega⟩
        have hsub : k - 1 + 1 = k := by omega
        rwa [hsub] at hj
      · rw [TauCeti.prefixSum_of_le (by omega), TauCeti.prefixSum_of_le (by omega),
          y.path.sum_eq, x.path.sum_eq]
  · intro h j; exact h (j.val + 1)

/-- Computable decidability of inequality on `NuDyck ν`. -/
instance instDecidableLE {n : ℕ} (ν : Fin (n + 1) → ℕ) : DecidableLE (NuDyck ν) :=
  fun _ _ ↦ Fintype.decidableForallFintype

/-- Partial order structure on `NuDyck ν`. -/
instance instPartialOrder {n : ℕ} (ν : Fin (n + 1) → ℕ) : PartialOrder (NuDyck ν) where
  le := (· ≤ ·)
  le_refl _ _ := le_rfl
  le_trans _ _ _ hxy hyz j := (hyz j).trans (hxy j)
  le_antisymm _ _ hxy hyx := NuDyck.ext (NuPath.ext_of_prefixSum fun j ↦
    le_antisymm (hyx j) (hxy j))

/-- Join $\nu$-path taking prefixwise minima of `x.path` and `y.path`. -/
@[expose] def supPath {n : ℕ} {ν : Fin (n + 1) → ℕ} (x y : NuDyck ν) : NuPath ν :=
  NuPath.ofPrefixSum ν
    (fun k ↦ min (TauCeti.prefixSum k x.path.rowSteps) (TauCeti.prefixSum k y.path.rowSteps))
    (by simp)
    (fun k _ ↦ le_min
      ((min_le_left _ _).trans
        (TauCeti.monotone_prefixSum (fun _ ↦ Nat.zero_le _) (Nat.le_succ k)))
      ((min_le_right _ _).trans
        (TauCeti.monotone_prefixSum (fun _ ↦ Nat.zero_le _) (Nat.le_succ k))))
    (fun j ↦ (min_le_left _ _).trans (x.path.prefixSum_le j))
    (by simp only [TauCeti.prefixSum_of_le le_rfl, x.path.sum_eq, y.path.sum_eq, min_self])

/-- Meet $\nu$-path taking prefixwise maxima of `x.path` and `y.path`. -/
@[expose] def infPath {n : ℕ} {ν : Fin (n + 1) → ℕ} (x y : NuDyck ν) : NuPath ν :=
  NuPath.ofPrefixSum ν
    (fun k ↦ max (TauCeti.prefixSum k x.path.rowSteps) (TauCeti.prefixSum k y.path.rowSteps))
    (by simp)
    (fun k _ ↦ max_le
      ((TauCeti.monotone_prefixSum (fun _ ↦ Nat.zero_le _) (Nat.le_succ k)).trans
        (le_max_left _ _))
      ((TauCeti.monotone_prefixSum (fun _ ↦ Nat.zero_le _) (Nat.le_succ k)).trans
        (le_max_right _ _)))
    (fun j ↦ max_le (x.path.prefixSum_le j) (y.path.prefixSum_le j))
    (by simp only [TauCeti.prefixSum_of_le le_rfl, x.path.sum_eq, y.path.sum_eq, max_self])

@[simp, grind =] theorem prefixSum_supPath {n : ℕ} {ν : Fin (n + 1) → ℕ} (x y : NuDyck ν)
    {k : ℕ} (hk : k ≤ n + 1) :
    TauCeti.prefixSum k (supPath x y).rowSteps =
      min (TauCeti.prefixSum k x.path.rowSteps) (TauCeti.prefixSum k y.path.rowSteps) :=
  NuPath.prefixSum_ofPrefixSum _ _ _ _ _ _ hk

@[simp, grind =] theorem prefixSum_infPath {n : ℕ} {ν : Fin (n + 1) → ℕ} (x y : NuDyck ν)
    {k : ℕ} (hk : k ≤ n + 1) :
    TauCeti.prefixSum k (infPath x y).rowSteps =
      max (TauCeti.prefixSum k x.path.rowSteps) (TauCeti.prefixSum k y.path.rowSteps) :=
  NuPath.prefixSum_ofPrefixSum _ _ _ _ _ _ hk

/-- Lattice structure on `NuDyck ν` with join taking prefixwise minima and meet taking prefixwise
maxima. -/
instance instLattice {n : ℕ} (ν : Fin (n + 1) → ℕ) : Lattice (NuDyck ν) where
  sup x y := ⟨supPath x y⟩
  le_sup_left x y j := by
    change TauCeti.prefixSum (j.val + 1) (supPath x y).rowSteps ≤
      TauCeti.prefixSum (j.val + 1) x.path.rowSteps
    rw [prefixSum_supPath x y j.isLt]; exact min_le_left _ _
  le_sup_right x y j := by
    change TauCeti.prefixSum (j.val + 1) (supPath x y).rowSteps ≤
      TauCeti.prefixSum (j.val + 1) y.path.rowSteps
    rw [prefixSum_supPath x y j.isLt]; exact min_le_right _ _
  sup_le x y z hxz hyz j := by
    change TauCeti.prefixSum (j.val + 1) z.path.rowSteps ≤
      TauCeti.prefixSum (j.val + 1) (supPath x y).rowSteps
    rw [prefixSum_supPath x y j.isLt]; exact le_min (hxz j) (hyz j)
  inf x y := ⟨infPath x y⟩
  inf_le_left x y j := by
    change TauCeti.prefixSum (j.val + 1) x.path.rowSteps ≤
      TauCeti.prefixSum (j.val + 1) (infPath x y).rowSteps
    rw [prefixSum_infPath x y j.isLt]; exact le_max_left _ _
  inf_le_right x y j := by
    change TauCeti.prefixSum (j.val + 1) y.path.rowSteps ≤
      TauCeti.prefixSum (j.val + 1) (infPath x y).rowSteps
    rw [prefixSum_infPath x y j.isLt]; exact le_max_right _ _
  le_inf x y z hxy hxz j := by
    change TauCeti.prefixSum (j.val + 1) (infPath y z).rowSteps ≤
      TauCeti.prefixSum (j.val + 1) x.path.rowSteps
    rw [prefixSum_infPath y z j.isLt]; exact max_le (hxy j) (hxz j)

/-- Prefix sums of joins in `NuDyck ν` are pointwise minima. -/
@[simp, grind =] theorem prefixSum_sup {n : ℕ} {ν : Fin (n + 1) → ℕ} (x y : NuDyck ν)
    {k : ℕ} (hk : k ≤ n + 1) :
    TauCeti.prefixSum k (x ⊔ y).path.rowSteps =
      min (TauCeti.prefixSum k x.path.rowSteps) (TauCeti.prefixSum k y.path.rowSteps) :=
  prefixSum_supPath x y hk

/-- Prefix sums of meets in `NuDyck ν` are pointwise maxima. -/
@[simp, grind =] theorem prefixSum_inf {n : ℕ} {ν : Fin (n + 1) → ℕ} (x y : NuDyck ν)
    {k : ℕ} (hk : k ≤ n + 1) :
    TauCeti.prefixSum k (x ⊓ y).path.rowSteps =
      max (TauCeti.prefixSum k x.path.rowSteps) (TauCeti.prefixSum k y.path.rowSteps) :=
  prefixSum_infPath x y hk

/-- Distributive lattice structure on `NuDyck ν`. -/
instance instDistribLattice {n : ℕ} (ν : Fin (n + 1) → ℕ) : DistribLattice (NuDyck ν) :=
  DistribLattice.ofInfSupLe fun x y z j ↦ by
    rw [prefixSum_sup _ _ j.isLt, prefixSum_inf _ _ j.isLt,
      prefixSum_inf _ _ j.isLt, prefixSum_inf _ _ j.isLt, prefixSum_sup _ _ j.isLt]
    omega

/-- Bounded order on `NuDyck ν` with bottom `NuPath.bottom ν` and top `NuPath.top ν`. -/
instance instBoundedOrder {n : ℕ} (ν : Fin (n + 1) → ℕ) : BoundedOrder (NuDyck ν) where
  bot := ⟨NuPath.bottom ν⟩
  bot_le x j := x.path.prefixSum_le j
  top := ⟨NuPath.top ν⟩
  le_top x j := by
    change TauCeti.prefixSum (j.val + 1) (NuPath.top ν).rowSteps ≤
      TauCeti.prefixSum (j.val + 1) x.path.rowSteps
    rw [NuPath.prefixSum_top]
    split_ifs with hj
    · exact Nat.zero_le _
    · have hj_last : j.val + 1 = n + 1 := by have := j.isLt; omega
      rw [hj_last, TauCeti.prefixSum_of_le le_rfl, x.path.sum_rowSteps]

/-- Evaluation of `(⊥ : NuDyck ν).path`. -/
@[simp, grind =] theorem path_bot {n : ℕ} (ν : Fin (n + 1) → ℕ) :
    (⊥ : NuDyck ν).path = NuPath.bottom ν := rfl

/-- Evaluation of `(⊤ : NuDyck ν).path`. -/
@[simp, grind =] theorem path_top {n : ℕ} (ν : Fin (n + 1) → ℕ) :
    (⊤ : NuDyck ν).path = NuPath.top ν := rfl

private lemma prefixSum_flipStepFn {n : ℕ} (r : Fin (n + 1) → ℕ) (k : Fin n)
    (hk : 1 ≤ r k.castSucc) (t : ℕ) :
    TauCeti.prefixSum t (fun i ↦ if i = k.castSucc then r k.castSucc - 1
        else if i = k.succ then r k.succ + 1 else r i) =
      if t = k.val + 1 then TauCeti.prefixSum (k.val + 1) r - 1 else TauCeti.prefixSum t r := by
  have hcast_ne_succ : k.castSucc ≠ k.succ := by simp [Fin.ext_iff]
  have hpos : 1 ≤ TauCeti.prefixSum (k.val + 1) r :=
    hk.trans (val_le_prefixSum r k.castSucc)
  have hfn : ∀ i : Fin (n + 1),
      ((if i = k.castSucc then r k.castSucc - 1 else if i = k.succ then r k.succ + 1 else r i :
          ℕ) : ℤ) =
        (r i : ℤ) + (if i = k.succ then (1 : ℤ) else 0) -
          (if i = k.castSucc then (1 : ℤ) else 0) := by
    intro i; by_cases h1 : i = k.castSucc
    · subst h1; simp only [↓reduceIte, hcast_ne_succ]; omega
    · by_cases h2 : i = k.succ
      · subst h2; simp only [h1, ↓reduceIte]; omega
      · simp only [h1, h2, ite_false]; omega
  set s : Finset (Fin (n + 1)) := Finset.univ.filter fun i : Fin (n + 1) ↦ i.val < t
  have hz : ((TauCeti.prefixSum t (fun i ↦ if i = k.castSucc then r k.castSucc - 1
        else if i = k.succ then r k.succ + 1 else r i) : ℕ) : ℤ) =
      ((TauCeti.prefixSum t r : ℕ) : ℤ) + (if k.succ ∈ s then (1 : ℤ) else 0) -
        (if k.castSucc ∈ s then (1 : ℤ) else 0) := by
    rw [TauCeti.prefixSum_def, TauCeti.prefixSum_def, Nat.cast_sum, Nat.cast_sum]
    simp only [hfn, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq']
    rfl
  have hk1 : k.succ ∈ s ↔ k.val + 1 < t := by simp [s]
  have hk2 : k.castSucc ∈ s ↔ k.val < t := by simp [s]
  by_cases htk : t = k.val + 1
  · subst htk
    have hnot : k.succ ∉ s := fun h ↦ by have := hk1.mp h; omega
    have hin : k.castSucc ∈ s := hk2.mpr (by omega)
    rw [ite_eq_right hnot, ite_eq_left hin] at hz
    rw [ite_eq_left rfl]
    omega
  · rw [ite_eq_right htk]
    by_cases hlt : t ≤ k.val
    · have hnot1 : k.succ ∉ s := fun h ↦ by have := hk1.mp h; omega
      have hnot2 : k.castSucc ∉ s := fun h ↦ by have := hk2.mp h; omega
      rw [ite_eq_right hnot1, ite_eq_right hnot2] at hz; omega
    · have hin1 : k.succ ∈ s := hk1.mpr (by omega)
      have hin2 : k.castSucc ∈ s := hk2.mpr (by omega)
      rw [ite_eq_left hin1, ite_eq_left hin2] at hz; omega

/-- Construct the $\nu$-path obtained from `μ` by flipping the valley $EN$ at row `k : Fin n`
(`1 ≤ μ.rowSteps k.castSucc`) into a peak $NE$. -/
@[expose] def valleyFlip {n : ℕ} {ν : Fin (n + 1) → ℕ} (μ : NuPath ν) (k : Fin n)
    (hk : 1 ≤ μ.rowSteps k.castSucc) : NuPath ν where
  rowSteps i :=
    if i = k.castSucc then μ.rowSteps k.castSucc - 1
    else if i = k.succ then μ.rowSteps k.succ + 1
    else μ.rowSteps i
  prefixSum_le j := by
    rw [prefixSum_flipStepFn μ.rowSteps k hk (j.val + 1)]
    split_ifs with h
    · have hjk : j = k.castSucc := Fin.ext (by rw [Fin.val_castSucc]; omega)
      subst hjk; exact (Nat.sub_le _ _).trans (μ.prefixSum_le k.castSucc)
    · exact μ.prefixSum_le j
  sum_eq := by
    have h1 := prefixSum_flipStepFn μ.rowSteps k hk (n + 1)
    have hne : n + 1 ≠ k.val + 1 := by omega
    rw [ite_eq_right hne, TauCeti.prefixSum_of_le le_rfl, TauCeti.prefixSum_of_le le_rfl] at h1
    rw [h1, μ.sum_eq]

/-- Evaluation of `valleyFlip μ k hk` at index `i`. -/
@[simp, grind =] theorem rowSteps_valleyFlip {n : ℕ} {ν : Fin (n + 1) → ℕ} (μ : NuPath ν)
    (k : Fin n) (hk : 1 ≤ μ.rowSteps k.castSucc) (i : Fin (n + 1)) :
    (valleyFlip μ k hk).rowSteps i =
      if i = k.castSucc then μ.rowSteps k.castSucc - 1
      else if i = k.succ then μ.rowSteps k.succ + 1
      else μ.rowSteps i := rfl

/-- Prefix sums of `valleyFlip μ k hk` decrease by `1` at `k.1 + 1` and agree elsewhere. -/
theorem prefixSum_valleyFlip {n : ℕ} {ν : Fin (n + 1) → ℕ} (μ : NuPath ν) (k : Fin n)
    (hk : 1 ≤ μ.rowSteps k.castSucc) (t : ℕ) :
    TauCeti.prefixSum t (valleyFlip μ k hk).rowSteps =
      if t = k.val + 1 then TauCeti.prefixSum (k.val + 1) μ.rowSteps - 1
      else TauCeti.prefixSum t μ.rowSteps :=
  prefixSum_flipStepFn μ.rowSteps k hk t

/-- Covering relations `x ⋖ y` in `NuDyck ν` are precisely single valley flips `EN → NE`. -/
theorem covBy_iff {n : ℕ} {ν : Fin (n + 1) → ℕ} {x y : NuDyck ν} :
    x ⋖ y ↔ ∃ (k : Fin n) (hk : 1 ≤ x.path.rowSteps k.castSucc),
      y.path = valleyFlip x.path k hk := by
  constructor
  · intro ⟨hxy, hcov⟩
    have hlt_ex : ∃ j : ℕ, ∃ _ : j < n + 1,
        TauCeti.prefixSum (j + 1) y.path.rowSteps <
          TauCeti.prefixSum (j + 1) x.path.rowSteps := by
      by_contra hnone; push Not at hnone
      exact hxy.ne (NuDyck.ext (NuPath.ext_of_prefixSum fun j ↦
        le_antisymm (hnone j.val j.isLt) (hxy.le j)))
    classical
    let j₀ : ℕ := Nat.find hlt_ex
    obtain ⟨hj₀_lt, hj₀_strict⟩ := Nat.find_spec hlt_ex
    change j₀ < n + 1 at hj₀_lt
    change TauCeti.prefixSum (j₀ + 1) y.path.rowSteps <
      TauCeti.prefixSum (j₀ + 1) x.path.rowSteps at hj₀_strict
    have hj₀_lt_n : j₀ < n := by
      by_contra hge
      have hj_eq : j₀ + 1 = n + 1 := by omega
      rw [hj_eq, TauCeti.prefixSum_of_le le_rfl, TauCeti.prefixSum_of_le le_rfl,
        y.path.sum_eq, x.path.sum_eq] at hj₀_strict
      omega
    let k : Fin n := ⟨j₀, hj₀_lt_n⟩
    have hk_pos : 1 ≤ x.path.rowSteps k.castSucc := by
      by_cases h0 : j₀ = 0
      · have heq1 : TauCeti.prefixSum 1 x.path.rowSteps = x.path.rowSteps 0 := by
          rw [TauCeti.prefixSum_succ (Nat.zero_lt_succ _), TauCeti.prefixSum_zero, zero_add,
            show (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)) = 0 from rfl]
        have heq2 : TauCeti.prefixSum 1 y.path.rowSteps = y.path.rowSteps 0 := by
          rw [TauCeti.prefixSum_succ (Nat.zero_lt_succ _), TauCeti.prefixSum_zero, zero_add,
            show (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)) = 0 from rfl]
        have hk0 : k.castSucc = 0 := Fin.ext h0
        rw [hk0]; rw [h0, zero_add] at hj₀_strict; omega
      · have hprev_not := Nat.find_min hlt_ex (show j₀ - 1 < j₀ by omega)
        push Not at hprev_not
        have hprev_eq : TauCeti.prefixSum j₀ x.path.rowSteps =
            TauCeti.prefixSum j₀ y.path.rowSteps := by
          have h1 := hprev_not (by omega)
          have h2 := hxy.le ⟨j₀ - 1, by omega⟩
          have hsub : j₀ - 1 + 1 = j₀ := by omega
          rw [hsub] at h1 h2; exact le_antisymm h1 h2
        have hps_x := TauCeti.prefixSum_succ hj₀_lt x.path.rowSteps
        have hps_y := TauCeti.prefixSum_succ hj₀_lt y.path.rowSteps
        have hks : (⟨j₀, hj₀_lt⟩ : Fin (n + 1)) = k.castSucc := Fin.ext rfl
        rw [hks] at hps_x
        omega
    let z : NuDyck ν := ⟨valleyFlip x.path k hk_pos⟩
    have hxz : x < z := by
      refine lt_of_le_of_ne (fun j ↦ ?_) (fun hxz ↦ ?_)
      · change TauCeti.prefixSum (j.val + 1) (valleyFlip x.path k hk_pos).rowSteps ≤
          TauCeti.prefixSum (j.val + 1) x.path.rowSteps
        rw [prefixSum_valleyFlip]
        split_ifs with hjk
        · have hj_eq : j.val + 1 = k.val + 1 := hjk
          rw [hj_eq]
          exact Nat.sub_le _ _
        · exact le_rfl
      · have heq := congrArg (fun u : NuDyck ν ↦ TauCeti.prefixSum (k.val + 1) u.path.rowSteps) hxz
        dsimp only [z] at heq
        rw [prefixSum_valleyFlip, ite_eq_left rfl] at heq
        have hpos : 1 ≤ TauCeti.prefixSum (k.val + 1) x.path.rowSteps :=
          hk_pos.trans (val_le_prefixSum x.path.rowSteps k.castSucc)
        omega
    have hzy : z ≤ y := fun j ↦ by
      change TauCeti.prefixSum (j.val + 1) y.path.rowSteps ≤
        TauCeti.prefixSum (j.val + 1) (valleyFlip x.path k hk_pos).rowSteps
      rw [prefixSum_valleyFlip]; split_ifs with hjk
      · have hj_eq : j.val + 1 = j₀ + 1 := hjk
        have hk_val : k.val = j₀ := rfl
        rw [hj_eq, hk_val]
        omega
      · exact hxy.le j
    rcases eq_or_lt_of_le hzy with hzy_eq | hlt
    · exact ⟨k, hk_pos, congrArg NuDyck.path hzy_eq.symm⟩
    · exact (hcov hxz hlt).elim
  · rintro ⟨k, hk, hy⟩
    refine ⟨lt_of_le_of_ne (fun j ↦ ?_) (fun hxy ↦ ?_), fun z hxz hzy ↦ ?_⟩
    · rw [hy, prefixSum_valleyFlip]
      split_ifs with hjk
      · have hj_eq : j.val + 1 = k.val + 1 := hjk
        rw [hj_eq]
        exact Nat.sub_le _ _
      · exact le_rfl
    · have h0 := congrArg (fun u : NuDyck ν ↦ TauCeti.prefixSum (k.val + 1) u.path.rowSteps) hxy
      rw [hy, prefixSum_valleyFlip, ite_eq_left rfl] at h0
      have hpos : 1 ≤ TauCeti.prefixSum (k.val + 1) x.path.rowSteps :=
        hk.trans (val_le_prefixSum x.path.rowSteps k.castSucc)
      omega
    · have heq_other : ∀ j ≠ k.castSucc,
          TauCeti.prefixSum (j.val + 1) z.path.rowSteps =
            TauCeti.prefixSum (j.val + 1) x.path.rowSteps := by
        intro j hj
        have h1 := hzy.le j
        have h2 := hxz.le j
        have hne : j.val + 1 ≠ k.val + 1 := fun h ↦ hj (Fin.ext (by rw [Fin.val_castSucc]; omega))
        rw [hy, prefixSum_valleyFlip, ite_eq_right hne] at h1
        omega
      have h1 := hzy.le k.castSucc
      have h2 := hxz.le k.castSucc
      rw [Fin.val_castSucc] at h1 h2
      rw [hy, prefixSum_valleyFlip, ite_eq_left rfl] at h1
      have hpos : 1 ≤ TauCeti.prefixSum (k.val + 1) x.path.rowSteps :=
        hk.trans (val_le_prefixSum x.path.rowSteps k.castSucc)
      rcases Nat.eq_or_lt_of_le h2 with htop | hbot
      · apply hxz.ne; exact NuDyck.ext (NuPath.ext_of_prefixSum fun j ↦ by
          by_cases hj : j = k.castSucc
          · subst hj; rw [Fin.val_castSucc]; exact htop.symm
          · exact (heq_other j hj).symm)
      · apply hzy.ne; exact NuDyck.ext (NuPath.ext_of_prefixSum fun j ↦ by
          by_cases hj : j = k.castSucc
          · subst hj; rw [Fin.val_castSucc, hy, prefixSum_valleyFlip, ite_eq_left rfl]; omega
          · rw [hy, prefixSum_valleyFlip]
            have hne : j.val + 1 ≠ k.val + 1 :=
                fun h ↦ hj (Fin.ext (by rw [Fin.val_castSucc]; omega))
            rw [ite_eq_right hne]; exact heq_other j hj)

end NuDyck

end NuDyckSec

/-! ### Path Reversal Involution -/

section ReverseSec

/-- Auxiliary row count of a reversed path with total East-step parameter `m`: entry `i` counts
North steps of `v` whose East prefix sum equals `m - i.1`. -/
@[expose] def reverseRowCount {n : ℕ} (v : Fin (n + 1) → ℕ) (m : ℕ) (i : Fin (m + 1)) : ℕ :=
  (Finset.univ.filter fun k : Fin n ↦ TauCeti.prefixSum (k.val + 1) v = m - i.val).card

/-- Definitional expansion of `reverseRowCount`. -/
theorem reverseRowCount_def {n : ℕ} (v : Fin (n + 1) → ℕ) (m : ℕ) :
    reverseRowCount v m = fun i ↦
      (Finset.univ.filter fun k : Fin n ↦ TauCeti.prefixSum (k.val + 1) v = m - i.val).card := rfl

/-- Evaluation of `reverseRowCount v m i`. -/
@[grind =] theorem reverseRowCount_apply {n : ℕ} (v : Fin (n + 1) → ℕ) (m : ℕ)
    (i : Fin (m + 1)) :
    reverseRowCount v m i =
      (Finset.univ.filter fun k : Fin n ↦ TauCeti.prefixSum (k.val + 1) v = m - i.val).card := rfl

private lemma reverseRowCount_congr_m {n : ℕ} (w : Fin (n + 1) → ℕ) {m₁ m₂ : ℕ} (hm : m₁ = m₂)
    {i₁ : Fin (m₁ + 1)} {i₂ : Fin (m₂ + 1)} (hi : i₁.val = i₂.val) :
    reverseRowCount w m₁ i₁ = reverseRowCount w m₂ i₂ := by
  subst hm; congr 1; exact Fin.ext hi

/-- Row step counts of the reversed path $\overleftarrow{v}$: entry `i` counts North steps of `v`
at column `(∑ r, v r) - i.1`. -/
@[expose] def reverseNuPath {n : ℕ} (v : Fin (n + 1) → ℕ)
    (i : Fin ((∑ r : Fin (n + 1), v r) + 1)) : ℕ :=
  reverseRowCount v (∑ r : Fin (n + 1), v r) i

/-- Definitional expansion of `reverseNuPath`. -/
theorem reverseNuPath_def {n : ℕ} (v : Fin (n + 1) → ℕ) :
    reverseNuPath v = reverseRowCount v (∑ r : Fin (n + 1), v r) := rfl

/-- Evaluation of `reverseNuPath v i`. -/
@[grind =] theorem reverseNuPath_apply {n : ℕ} (v : Fin (n + 1) → ℕ)
    (i : Fin ((∑ r : Fin (n + 1), v r) + 1)) :
    reverseNuPath v i =
      (Finset.univ.filter fun k : Fin n ↦
        TauCeti.prefixSum (k.val + 1) v = (∑ r, v r) - i.val).card := rfl

/-- Prefix sum formula for `reverseRowCount v m` whenever `∑ r, v r ≤ m`. -/
theorem prefixSum_reverseRowCount {n : ℕ} (v : Fin (n + 1) → ℕ) {m : ℕ}
    (hm : ∑ r : Fin (n + 1), v r ≤ m) (t : Fin (m + 1)) :
    TauCeti.prefixSum (t.val + 1) (reverseRowCount v m) = n -
      (Finset.univ.filter fun k : Fin n ↦ TauCeti.prefixSum (k.val + 1) v < m - t.val).card := by
  have hbi : (Finset.univ.filter fun i : Fin (m + 1) ↦ i.val < t.val + 1).biUnion
      (fun i ↦ Finset.univ.filter fun k : Fin n ↦ TauCeti.prefixSum (k.val + 1) v = m - i.val) =
      Finset.univ.filter fun k : Fin n ↦ m - t.val ≤ TauCeti.prefixSum (k.val + 1) v := by
    ext k; simp only [mem_biUnion, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨i, hi, hk⟩; omega
    · intro hk
      have hle_m : TauCeti.prefixSum (k.val + 1) v ≤ m := (prefixSum_le_sum v _).trans hm
      exact ⟨⟨m - TauCeti.prefixSum (k.val + 1) v, by omega⟩, by dsimp only; omega,
        by dsimp only; omega⟩
  have hdisj :
      ((Finset.univ.filter fun i : Fin (m + 1) ↦ i.val < t.val + 1) :
        Set (Fin (m + 1))).PairwiseDisjoint
      fun i ↦ Finset.univ.filter fun k : Fin n ↦ TauCeti.prefixSum (k.val + 1) v = m - i.val := by
    intro a _ b _ hab
    exact Finset.disjoint_left.mpr fun k ha hb ↦ by
      simp only [mem_filter, mem_univ, true_and] at ha hb; exact hab (Fin.ext (by omega))
  have hsum_card : TauCeti.prefixSum (t.val + 1) (reverseRowCount v m) =
      (Finset.univ.filter fun k : Fin n ↦ m - t.val ≤ TauCeti.prefixSum (k.val + 1) v).card := by
    rw [TauCeti.prefixSum_def, ← hbi, Finset.card_biUnion hdisj]
    exact Finset.sum_congr rfl fun _ _ ↦ rfl
  have hcomp : (Finset.univ.filter fun k : Fin n ↦ m - t.val ≤
      TauCeti.prefixSum (k.val + 1) v).card +
      (Finset.univ.filter fun k : Fin n ↦ TauCeti.prefixSum (k.val + 1) v < m - t.val).card =
          n := by
    rw [← Finset.card_union_of_disjoint, show
      (Finset.univ.filter fun k : Fin n ↦ m - t.val ≤ TauCeti.prefixSum (k.val + 1) v) ∪
      (Finset.univ.filter fun k : Fin n ↦ TauCeti.prefixSum (k.val + 1) v < m - t.val) =
          Finset.univ by
        ext k; simp only [mem_union, mem_filter, mem_univ, true_and, iff_true]; omega,
      Finset.card_univ, Fintype.card_fin]
    exact Finset.disjoint_left.mpr fun k ha hb ↦ by
      simp only [mem_filter, mem_univ, true_and] at ha hb; omega
  omega

/-- Prefix sum formula for `reverseNuPath v`. -/
theorem prefixSum_reverseNuPath {n : ℕ} (v : Fin (n + 1) → ℕ)
    (t : Fin ((∑ r : Fin (n + 1), v r) + 1)) :
    TauCeti.prefixSum (t.val + 1) (reverseNuPath v) = n -
      (Finset.univ.filter fun k : Fin n ↦
        TauCeti.prefixSum (k.val + 1) v < (∑ r, v r) - t.val).card :=
  prefixSum_reverseRowCount v le_rfl t

/-- Total sum of `reverseRowCount v m` equals `n` whenever `∑ r, v r ≤ m`. -/
theorem sum_reverseRowCount {n : ℕ} (v : Fin (n + 1) → ℕ) {m : ℕ}
    (hm : ∑ r : Fin (n + 1), v r ≤ m) :
    ∑ i : Fin (m + 1), reverseRowCount v m i = n := by
  have h := prefixSum_reverseRowCount v hm (Fin.last m)
  rw [Fin.val_last, TauCeti.prefixSum_of_le le_rfl] at h
  have h0 : (Finset.univ.filter fun k : Fin n ↦ TauCeti.prefixSum (k.val + 1) v < m - m) = ∅ := by
    ext k; simp
  rwa [h0, Finset.card_empty, Nat.sub_zero] at h

/-- Total sum of `reverseNuPath v` equals `n`. -/
theorem sum_reverseNuPath {n : ℕ} (v : Fin (n + 1) → ℕ) :
    ∑ i : Fin ((∑ r : Fin (n + 1), v r) + 1), reverseNuPath v i = n :=
  sum_reverseRowCount v le_rfl

/-- Double reversal of a step sequence `v` recovers `v` at matching index `r`. -/
theorem reverseRowCount_reverseRowCount_apply {n : ℕ} (v : Fin (n + 1) → ℕ) {m : ℕ}
    (hm : ∑ r : Fin (n + 1), v r = m) (r : Fin (n + 1)) :
    reverseRowCount (reverseRowCount v m) n ⟨r.val, r.isLt⟩ = v r := by
  rw [reverseRowCount_apply]
  have hr_le : r.val ≤ n := Nat.lt_succ_iff.mp r.isLt
  have hS_mono : Monotone (fun u : Fin n ↦ TauCeti.prefixSum (u.val + 1) v) :=
    fun _ _ hab ↦ TauCeti.monotone_prefixSum (fun _ ↦ Nat.zero_le _) (Nat.add_le_add_right hab 1)
  let a : ℕ := TauCeti.prefixSum r.val v
  let b : ℕ := TauCeti.prefixSum (r.val + 1) v
  have ha_le_b : a ≤ b :=
    TauCeti.monotone_prefixSum (fun _ ↦ Nat.zero_le _) (Nat.le_succ _)
  have hb_le_m : b ≤ m := hm ▸ prefixSum_le_sum v _
  have hba : b - a = v r := by
    dsimp only [a, b]
    rw [TauCeti.prefixSum_succ r.isLt v, Nat.add_sub_cancel_left]
  have hfilt : (Finset.univ.filter fun k : Fin m ↦
      TauCeti.prefixSum (k.val + 1) (reverseRowCount v m) = n - r.val) =
      Finset.univ.filter fun k : Fin m ↦ m - b ≤ k.val ∧ k.val < m - a := by
    ext k; simp only [mem_filter, mem_univ, true_and]
    rw [prefixSum_reverseRowCount v hm.le ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩]
    have hcard_le_n : (Finset.univ.filter fun u : Fin n ↦
        TauCeti.prefixSum (u.val + 1) v < m - k.val).card ≤ n :=
      (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin n)
    have hsub_iff : n - (Finset.univ.filter fun u : Fin n ↦
        TauCeti.prefixSum (u.val + 1) v < m - k.val).card = n - r.val ↔
        (Finset.univ.filter fun u : Fin n ↦
          TauCeti.prefixSum (u.val + 1) v < m - k.val).card = r.val := by omega
    dsimp only
    rw [hsub_iff, card_lt_eq_of_monotone (fun u : Fin n ↦ TauCeti.prefixSum (u.val + 1) v)
      hS_mono hr_le]
    constructor
    · rintro ⟨h1, h2⟩
      constructor
      · by_cases hrt : r.val < n
        · have hb2 := h2 ⟨r.val, hrt⟩ le_rfl
          have hreq : (⟨r.val, hrt⟩ : Fin n).val = r.val := rfl
          rw [hreq] at hb2
          dsimp only [b]; omega
        · have hbn : b = m := by
            dsimp only [b]; rw [show r.val + 1 = n + 1 by omega, TauCeti.prefixSum_of_le le_rfl, hm]
          omega
      · by_cases h0 : 0 < r.val
        · have ha1 := h1 ⟨r.val - 1, by omega⟩ (by dsimp only; omega)
          have hsub : r.val - 1 + 1 = r.val := by omega
          rw [hsub] at ha1; dsimp only [a]; omega
        · have ha0 : a = 0 := by
            dsimp only [a]; rw [show r.val = 0 by omega, TauCeti.prefixSum_zero]
          rw [ha0, Nat.sub_zero]; exact k.isLt
    · rintro ⟨hmb, hma⟩
      refine ⟨fun u hu ↦ ?_, fun u hu ↦ ?_⟩
      · have hle_a : TauCeti.prefixSum (u.val + 1) v ≤ a :=
          TauCeti.monotone_prefixSum (fun _ ↦ Nat.zero_le _) hu
        omega
      · have hle_b : b ≤ TauCeti.prefixSum (u.val + 1) v :=
          TauCeti.monotone_prefixSum (fun _ ↦ Nat.zero_le _) (Nat.add_le_add_right hu 1)
        omega
  rw [hfilt, card_filter_Ico_nat (Nat.sub_le m a)]
  omega

/-- Double reversal of a step sequence `v` recovers `v` at matching index `r`. -/
theorem reverseNuPath_reverseNuPath_apply {n : ℕ} (v : Fin (n + 1) → ℕ) (r : Fin (n + 1)) :
    reverseNuPath (reverseNuPath v) ⟨r.val, by rw [sum_reverseNuPath]; exact r.isLt⟩ = v r := by
  rw [reverseNuPath_def, reverseRowCount_congr_m (reverseNuPath v) (sum_reverseNuPath v) rfl]
  exact reverseRowCount_reverseRowCount_apply v rfl r

/-- Reversed $\nu$-path $\overleftarrow{\mu}$ in `NuPath (reverseNuPath ν)`. -/
@[expose] def NuPath.reverse {n : ℕ} {ν : Fin (n + 1) → ℕ} (μ : NuPath ν) :
    NuPath (reverseNuPath ν) where
  rowSteps := reverseRowCount μ.rowSteps (∑ r : Fin (n + 1), ν r)
  prefixSum_le t := by
    rw [reverseNuPath_def, prefixSum_reverseRowCount _ μ.sum_eq.le,
      prefixSum_reverseRowCount _ le_rfl]
    refine Nat.sub_le_sub_left (Finset.card_le_card fun k hk ↦ ?_) n
    simp only [mem_filter, mem_univ, true_and] at hk ⊢
    exact (μ.prefixSum_le k.castSucc).trans_lt hk
  sum_eq := (sum_reverseRowCount _ μ.sum_eq.le).trans (sum_reverseNuPath ν).symm

/-- Row step formula for `μ.reverse`. -/
@[grind =] theorem NuPath.rowSteps_reverse {n : ℕ} {ν : Fin (n + 1) → ℕ} (μ : NuPath ν)
    (i : Fin ((∑ r, ν r) + 1)) :
    μ.reverse.rowSteps i =
      (Finset.univ.filter fun k : Fin n ↦
        TauCeti.prefixSum (k.val + 1) μ.rowSteps = (∑ r, ν r) - i.val).card := rfl

/-- Prefix sums of `μ.reverse` in terms of `μ`. -/
theorem NuPath.prefixSum_reverse {n : ℕ} {ν : Fin (n + 1) → ℕ} (μ : NuPath ν)
    (t : Fin ((∑ r, ν r) + 1)) :
    TauCeti.prefixSum (t.val + 1) μ.reverse.rowSteps = n -
      (Finset.univ.filter fun k : Fin n ↦
        TauCeti.prefixSum (k.val + 1) μ.rowSteps < (∑ r, ν r) - t.val).card :=
  prefixSum_reverseRowCount μ.rowSteps μ.sum_eq.le t

/-- Double reversal of `μ : NuPath ν` recovers `μ` at index `r`. -/
theorem NuPath.reverse_reverse_apply {n : ℕ} {ν : Fin (n + 1) → ℕ} (μ : NuPath ν)
    (r : Fin (n + 1)) :
    μ.reverse.reverse.rowSteps ⟨r.val, by rw [sum_reverseNuPath]; exact r.isLt⟩ =
      μ.rowSteps r := by
  change reverseRowCount μ.reverse.rowSteps (∑ i, reverseNuPath ν i) _ = _
  rw [reverseRowCount_congr_m μ.reverse.rowSteps (sum_reverseNuPath ν) rfl]
  exact reverseRowCount_reverseRowCount_apply μ.rowSteps μ.sum_eq r

/-- Prefix-sum dominance for double-reversed row counts of a `NuPath (reverseNuPath ν)`. -/
theorem reverseRowCount_prefixSum_le {n : ℕ} (ν : Fin (n + 1) → ℕ)
    (μ' : NuPath (reverseNuPath ν)) (j : Fin (n + 1)) :
    TauCeti.prefixSum (j.val + 1) (reverseRowCount μ'.rowSteps n) ≤
      TauCeti.prefixSum (j.val + 1) ν := by
  have hm : ∑ r : Fin ((∑ k, ν k) + 1), μ'.rowSteps r ≤ n := by
    rw [μ'.sum_eq, sum_reverseNuPath]
  rw [prefixSum_reverseRowCount μ'.rowSteps hm j]
  have hps_le_m : TauCeti.prefixSum (j.val + 1) ν ≤ ∑ k : Fin (n + 1), ν k :=
    prefixSum_le_sum ν _
  have hcard_le_m : (Finset.univ.filter fun u : Fin (∑ k, ν k) ↦
      TauCeti.prefixSum (u.val + 1) μ'.rowSteps < n - j.val).card ≤ ∑ k, ν k :=
    (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin _)
  by_cases hjn : j.val < n
  · have hsub :
        (Finset.univ.filter fun u : Fin (∑ k, ν k) ↦
          u.val < (∑ k, ν k) - TauCeti.prefixSum (j.val + 1) ν) ⊆
        Finset.univ.filter fun u : Fin (∑ k, ν k) ↦
          TauCeti.prefixSum (u.val + 1) μ'.rowSteps < n - j.val := by
      intro u hu
      simp only [mem_filter, mem_univ, true_and] at hu ⊢
      have hle_rev : TauCeti.prefixSum (u.val + 1) μ'.rowSteps ≤
          n - (Finset.univ.filter fun r : Fin n ↦
            TauCeti.prefixSum (r.val + 1) ν < (∑ k, ν k) - u.val).card :=
        (μ'.prefixSum_le u.castSucc).trans_eq (prefixSum_reverseNuPath ν u.castSucc)
      have hcard_ge : j.val + 1 ≤ (Finset.univ.filter fun r : Fin n ↦
          TauCeti.prefixSum (r.val + 1) ν < (∑ k, ν k) - u.val).card := by
        have hsubr : (Finset.univ.filter fun r : Fin n ↦ r.val ≤ j.val) ⊆
            Finset.univ.filter fun r : Fin n ↦
              TauCeti.prefixSum (r.val + 1) ν < (∑ k, ν k) - u.val := by
          intro r hr; simp only [mem_filter, mem_univ, true_and] at hr ⊢
          have hr_le : TauCeti.prefixSum (r.val + 1) ν ≤ TauCeti.prefixSum (j.val + 1) ν :=
            TauCeti.monotone_prefixSum (fun _ ↦ Nat.zero_le _) (Nat.add_le_add_right hr 1)
          omega
        exact (card_filter_le_nat hjn).symm.trans_le (Finset.card_le_card hsubr)
      omega
    have hcard := (card_filter_lt_nat (Nat.sub_le (∑ k, ν k) _)).symm.trans_le
      (Finset.card_le_card hsub)
    omega
  · have hj_last : j.val + 1 = n + 1 := by have := j.isLt; omega
    rw [hj_last, TauCeti.prefixSum_of_le le_rfl ν]
    exact Nat.sub_le (∑ k, ν k) _

/-- Canonical reversal bijection `NuPath ν ≃ NuPath (reverseNuPath ν)`. -/
@[expose] def NuPath.reverseEquiv {n : ℕ} (ν : Fin (n + 1) → ℕ) :
    NuPath ν ≃ NuPath (reverseNuPath ν) where
  toFun := NuPath.reverse
  invFun μ' :=
    { rowSteps := reverseRowCount μ'.rowSteps n
      prefixSum_le := reverseRowCount_prefixSum_le ν μ'
      sum_eq := by
        have hm : ∑ r : Fin ((∑ k, ν k) + 1), μ'.rowSteps r ≤ n := by
          rw [μ'.sum_eq, sum_reverseNuPath]
        exact sum_reverseRowCount μ'.rowSteps hm }
  left_inv μ := by
    ext r
    exact reverseRowCount_reverseRowCount_apply μ.rowSteps μ.sum_eq r
  right_inv μ' := by
    ext r
    have hsum' : ∑ k : Fin ((∑ i, ν i) + 1), μ'.rowSteps k = n :=
      μ'.sum_eq.trans (sum_reverseNuPath ν)
    exact reverseRowCount_reverseRowCount_apply μ'.rowSteps hsum' r

@[simp, grind =] theorem NuPath.reverseEquiv_apply {n : ℕ} (ν : Fin (n + 1) → ℕ) (μ : NuPath ν) :
    NuPath.reverseEquiv ν μ = μ.reverse := rfl

/-- Reversing the minimal $\nu$-path `NuPath.bottom ν` yields `NuPath.bottom (reverseNuPath ν)`. -/
@[simp] theorem NuPath.reverse_bottom {n : ℕ} (ν : Fin (n + 1) → ℕ) :
    (NuPath.bottom ν).reverse = NuPath.bottom (reverseNuPath ν) := rfl

/-- Reversing the maximal $\nu$-path `NuPath.top ν` yields `NuPath.top (reverseNuPath ν)`. -/
@[simp] theorem NuPath.reverse_top {n : ℕ} (ν : Fin (n + 1) → ℕ) :
    (NuPath.top ν).reverse = NuPath.top (reverseNuPath ν) := by
  ext i
  rw [NuPath.rowSteps_reverse, NuPath.rowSteps_top]
  have hec : NuPath.eastCount (reverseNuPath ν) = n := by
    rw [NuPath.eastCount_def, sum_reverseNuPath]
  by_cases hi : i = Fin.last (∑ r, ν r)
  · subst hi
    rw [ite_eq_left rfl, Fin.val_last, Nat.sub_self, hec]
    have hall : (Finset.univ.filter fun k : Fin n ↦
        TauCeti.prefixSum (k.val + 1) (NuPath.top ν).rowSteps = 0) = Finset.univ := by
      ext k
      simp only [mem_filter, mem_univ, true_and, iff_true, NuPath.prefixSum_top]
      rw [ite_eq_left (by omega)]
    rw [hall, Finset.card_univ, Fintype.card_fin]
  · rw [ite_eq_right hi]
    have hne0 : (∑ r, ν r) - i.val ≠ 0 := by
      have hi_lt : i.val < ∑ r, ν r := by
        have := i.isLt
        have hne_val : i.val ≠ ∑ r, ν r := fun h ↦ hi (Fin.ext (by rw [Fin.val_last]; exact h))
        omega
      omega
    have hempty : (Finset.univ.filter fun k : Fin n ↦
        TauCeti.prefixSum (k.val + 1) (NuPath.top ν).rowSteps = (∑ r, ν r) - i.val) = ∅ := by
      ext k
      simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false, NuPath.prefixSum_top]
      rw [ite_eq_left (by omega)]
      exact hne0.symm
    rw [hempty, Finset.card_empty]

/-- Order isomorphism `NuDyck ν ≃o NuDyck (reverseNuPath ν)` given by path reversal. -/
@[expose] def NuDyck.reverseIso {n : ℕ} (ν : Fin (n + 1) → ℕ) :
    NuDyck ν ≃o NuDyck (reverseNuPath ν) where
  toFun x := ⟨x.path.reverse⟩
  invFun y := ⟨(NuPath.reverseEquiv ν).symm y.path⟩
  left_inv x := NuDyck.ext ((NuPath.reverseEquiv ν).left_inv x.path)
  right_inv y := NuDyck.ext ((NuPath.reverseEquiv ν).right_inv y.path)
  map_rel_iff' {x y} := by
    change (∀ t : Fin ((∑ r, ν r) + 1),
        TauCeti.prefixSum (t.val + 1) y.path.reverse.rowSteps ≤
          TauCeti.prefixSum (t.val + 1) x.path.reverse.rowSteps) ↔
      ∀ j : Fin (n + 1),
        TauCeti.prefixSum (j.val + 1) y.path.rowSteps ≤
          TauCeti.prefixSum (j.val + 1) x.path.rowSteps
    simp_rw [NuPath.prefixSum_reverse]
    have hcard_le_n : ∀ (μ : NuPath ν) (t : Fin ((∑ r, ν r) + 1)),
        (Finset.univ.filter fun k : Fin n ↦
          TauCeti.prefixSum (k.val + 1) μ.rowSteps < (∑ r, ν r) - t.val).card ≤ n :=
      fun _ _ ↦ (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin n)
    constructor
    · intro h j
      by_cases hjn : j.val < n
      · let r : Fin n := ⟨j.val, hjn⟩
        by_contra hlt; push Not at hlt
        let z : ℕ := TauCeti.prefixSum (r.val + 1) y.path.rowSteps
        have hz_le : z ≤ ∑ r, ν r := y.path.prefixSum_le_eastCount (r.val + 1)
        let t : Fin ((∑ r, ν r) + 1) := ⟨(∑ r, ν r) - z, by omega⟩
        have ht_val : (∑ r, ν r) - t.val = z := by dsimp only [t]; omega
        have ht := h t
        have hc1 := hcard_le_n y.path t
        have hc2 := hcard_le_n x.path t
        have hcle : (Finset.univ.filter fun k : Fin n ↦
            TauCeti.prefixSum (k.val + 1) x.path.rowSteps < z).card ≤
            (Finset.univ.filter fun k : Fin n ↦
              TauCeti.prefixSum (k.val + 1) y.path.rowSteps < z).card := by
          rw [← ht_val]; omega
        have hsub1 : (Finset.univ.filter fun k : Fin n ↦ k.val ≤ r.val) ⊆
            Finset.univ.filter fun k : Fin n ↦
              TauCeti.prefixSum (k.val + 1) x.path.rowSteps < z := by
          intro k hk; simp only [mem_filter, mem_univ, true_and] at hk ⊢
          exact (TauCeti.monotone_prefixSum (fun _ ↦ Nat.zero_le _)
            (Nat.add_le_add_right hk 1)).trans_lt hlt
        have hsub2 : (Finset.univ.filter fun k : Fin n ↦
            TauCeti.prefixSum (k.val + 1) y.path.rowSteps < z) ⊆
            Finset.univ.filter fun k : Fin n ↦ k.val < r.val := by
          intro k hk; simp only [mem_filter, mem_univ, true_and] at hk ⊢
          by_contra hge
          have hmono := TauCeti.monotone_prefixSum (fun _ ↦ Nat.zero_le _)
            (Nat.add_le_add_right (Nat.le_of_not_lt hge) 1) (x := y.path.rowSteps)
          have hrj : r.val = j.val := rfl
          rw [← hrj] at hlt
          dsimp only [z] at *
          omega
        have hc_ge := (card_filter_le_nat r.isLt).symm.trans_le (Finset.card_le_card hsub1)
        have hc_le := (Finset.card_le_card hsub2).trans_eq (card_filter_lt_nat r.isLt.le)
        omega
      · have hj_last : j.val + 1 = n + 1 := by have := j.isLt; omega
        rw [hj_last, TauCeti.prefixSum_of_le le_rfl, TauCeti.prefixSum_of_le le_rfl,
          y.path.sum_eq, x.path.sum_eq]
    · intro h t
      refine Nat.sub_le_sub_left (Finset.card_le_card fun k hk ↦ ?_) n
      simp only [mem_filter, mem_univ, true_and] at hk ⊢
      exact (h k.castSucc).trans_lt hk

@[simp, grind =] theorem NuDyck.reverseIso_apply {n : ℕ} (ν : Fin (n + 1) → ℕ) (x : NuDyck ν) :
    (NuDyck.reverseIso ν x).path = x.path.reverse := rfl

end ReverseSec

/-! ### Benchmark Witnesses on $\nu = ENEEN = (1, 2, 0)$ -/

section Benchmarks

/-- Benchmark path reversal identity: reversing `ν = ENEEN = (1, 2, 0)` yields
`ENNEN = (1, 0, 1, 0)`. -/
theorem reverseNuPath_eneen_benchmark :
    reverseNuPath ![1, 2, 0] = ![1, 0, 1, 0] := by
  ext i
  fin_cases i <;> (simp only [reverseNuPath_apply, TauCeti.prefixSum_def]; decide)

/-- Positive benchmark in `NuDyck ![1, 2, 0]`: flipping the valley at row `0` produces a
covering relation `⊥ ⋖ valleyFlip (⊥) 0`. -/
private theorem nuDyck_eneen_covBy_witness :
    (⊥ : NuDyck ![1, 2, 0]) ⋖ ⟨NuDyck.valleyFlip (NuPath.bottom ![1, 2, 0]) 0 (by
      rw [NuPath.rowSteps_bottom]; decide)⟩ :=
  NuDyck.covBy_iff.mpr ⟨0, by rw [NuDyck.path_bot, NuPath.rowSteps_bottom]; decide, rfl⟩

/-- Negative benchmark in `NuDyck ![1, 2, 0]`: `(0, 2, 1) ≤ (0, 0, 3)` is a genuine strict jump
by two valley flips and is therefore not a cover in `NuDyck ![1, 2, 0]`. -/
private theorem nuDyck_eneen_not_covBy_witness :
    let μ : NuDyck ![1, 2, 0] :=
      ⟨⟨![0, 2, 1],
        by intro j; fin_cases j <;> (rw [TauCeti.prefixSum_def, TauCeti.prefixSum_def]; decide),
        by decide⟩⟩
    ¬ (μ ⋖ (⊤ : NuDyck ![1, 2, 0])) := by
  intro μ hcov
  rcases NuDyck.covBy_iff.mp hcov with ⟨k, hk, htop⟩
  have hps := congrArg (fun p : NuPath ![1, 2, 0] ↦ TauCeti.prefixSum 2 p.rowSteps) htop
  rw [NuDyck.path_top, NuPath.prefixSum_top, ite_eq_left (by decide),
    NuDyck.prefixSum_valleyFlip] at hps
  have hmu : TauCeti.prefixSum 2 μ.path.rowSteps = 2 := by
    rw [TauCeti.prefixSum_def]; decide
  fin_cases k <;> (dsimp at hps; omega)

end Benchmarks

end PaperLib.Combinatorics
