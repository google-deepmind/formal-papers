module

public import PaperLib.Computability.QuantumQuery.AdaptiveLasVegas
public import PaperLib.Computability.QuantumQuery.Grover

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Expected-Time Unknown-Count Quantum Search (Boyer–Brassard–Høyer–Tapp)

This module formalizes the Boyer–Brassard–Høyer–Tapp (1998) zero-error Las Vegas adaptive quantum
search algorithm `bbhtSearchAlg` on any finite nonempty domain `D`: without knowing the number
$k = |\{d \in D \mid x(d) = \mathrm{true}\}| \ge 1$ of marked elements in advance, `bbhtSearchAlg`
outputs a genuinely marked element with probability $1$ using at most $400 \sqrt{|D| / k}$
expected oracle queries under standard Lean axioms. Combining `bbhtSearchAlg` with Markov
truncation (`AdaptiveQuantumAlg.toBoundedSingleAlgRel`) yields bounded-error single-measurement
quantum search on `extendQuery (stdBitQuery D) d`.

## Main declarations

- `QuantumQuery.bbhtWindow`: geometric BBHT Grover window schedule
  $\min(\lceil (6/5)^s \rceil, \lceil \sqrt{N} \rceil + 1)$ for stage $s \in \mathbb{N}$.
- `QuantumQuery.bbhtSearchAlg`: zero-error adaptive expected-time quantum search algorithm on
  `D → Bool` returning a marked coordinate `d : D`.
- `QuantumQuery.bbhtSearchAlg_spec`: whenever $k = |\{d \in D \mid x(d) = \mathrm{true}\}| \ge 1$,
  `bbhtSearchAlg` outputs a marked element with probability $1$ and makes at most
  $400 \sqrt{|D| / k}$ expected queries.
- `QuantumQuery.bbhtSearchAlg_unique_marked`, `QuantumQuery.bbhtSearchAlg_all_true`,
  `QuantumQuery.bbhtSingleSearch_exists`: specializations to a unique marked coordinate, all-true
  oracles ($O(1)$ expected queries independent of $|D|$), and bounded-error single-measurement
  compilation.

## References

* Nikhil S. Mande, Swagato Sanyal, Viktor Zamaraev, *Complexity of learning matchings and half
  graphs via edge queries*, arXiv:2507.03151 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace QuantumQuery

section BBHTExpectedSearch

/-- Geometric BBHT stage window size
$M_s = \min(\lceil (6/5)^s \rceil, \lceil \sqrt{N} \rceil + 1)$
for domain cardinality $N$ and stage index $s \in \mathbb{N}$. -/
noncomputable def bbhtWindow (N s : ℕ) : ℕ :=
  min ⌈(6 / 5 : ℝ) ^ s⌉₊ (⌈Real.sqrt (N : ℝ)⌉₊ + 1)

theorem bbhtWindow_def (N s : ℕ) :
    bbhtWindow N s = min ⌈(6 / 5 : ℝ) ^ s⌉₊ (⌈Real.sqrt (N : ℝ)⌉₊ + 1) := by rfl

@[simp, grind =]
theorem bbhtWindow_zero (N : ℕ) : bbhtWindow N 0 = 1 := by
  have h1 : ⌈(6 / 5 : ℝ) ^ (0 : ℕ)⌉₊ = 1 := by norm_num
  rw [bbhtWindow_def, h1]
  omega

private lemma one_le_bbhtWindow (N s : ℕ) : 1 ≤ bbhtWindow N s := by
  rw [bbhtWindow_def, le_min_iff]
  refine ⟨?_, by omega⟩
  have hpow : (1 : ℝ) ≤ (6 / 5 : ℝ) ^ s := one_le_pow₀ (by norm_num)
  exact_mod_cast hpow.trans (Nat.le_ceil _)

private lemma bbhtWindow_le_pow_clog {N : ℕ} (hN : 1 ≤ N) (s : ℕ) :
    bbhtWindow N s ≤ 2 ^ (Nat.clog 2 N + 1) := by
  have hsqrt_le : ⌈Real.sqrt (N : ℝ)⌉₊ ≤ N := by
    rw [Nat.ceil_le]
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    exact Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
  have hclog : N ≤ 2 ^ Nat.clog 2 N := Nat.le_pow_clog (by norm_num) N
  have h2pos : 1 ≤ 2 ^ Nat.clog 2 N := Nat.one_le_two_pow
  have hmin : bbhtWindow N s ≤ ⌈Real.sqrt (N : ℝ)⌉₊ + 1 := min_le_right _ _
  rw [pow_succ]
  omega

private lemma bbhtWindow_cast_le (N s : ℕ) :
    (bbhtWindow N s : ℝ) ≤ 2 * (6 / 5 : ℝ) ^ s := by
  have hmin : (bbhtWindow N s : ℝ) ≤ (⌈(6 / 5 : ℝ) ^ s⌉₊ : ℝ) := by
    exact_mod_cast min_le_left _ _
  have hceil : (⌈(6 / 5 : ℝ) ^ s⌉₊ : ℝ) < (6 / 5 : ℝ) ^ s + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have hpow : (1 : ℝ) ≤ (6 / 5 : ℝ) ^ s := one_le_pow₀ (by norm_num)
  linarith

private lemma card_le_bbhtWindow_sq_mul {N k s : ℕ} (hk : 1 ≤ k)
    (hs : Real.sqrt ((N : ℝ) / (k : ℝ)) ≤ (6 / 5 : ℝ) ^ s) :
    N ≤ bbhtWindow N s ^ 2 * k := by
  let R := Real.sqrt ((N : ℝ) / (k : ℝ))
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hR_le_sqrtN : R ≤ Real.sqrt (N : ℝ) :=
    Real.sqrt_le_sqrt (div_le_self (Nat.cast_nonneg N) hk1)
  have hR_le_left : R ≤ (⌈(6 / 5 : ℝ) ^ s⌉₊ : ℝ) := hs.trans (Nat.le_ceil _)
  have hR_le_right : R ≤ ((⌈Real.sqrt (N : ℝ)⌉₊ + 1 : ℕ) : ℝ) := by
    push_cast
    linarith [Nat.le_ceil (Real.sqrt (N : ℝ))]
  have hR_le_M : R ≤ (bbhtWindow N s : ℝ) := by
    rw [bbhtWindow_def, Nat.cast_min]
    exact le_min hR_le_left hR_le_right
  have hR0 : 0 ≤ R := Real.sqrt_nonneg _
  have hsq : R ^ 2 ≤ (bbhtWindow N s : ℝ) ^ 2 := by nlinarith
  have hRsq : R ^ 2 = (N : ℝ) / (k : ℝ) :=
    Real.sq_sqrt (div_nonneg (Nat.cast_nonneg N) (le_of_lt hk_pos))
  rw [hRsq, div_le_iff₀ hk_pos] at hsq
  exact_mod_cast hsq

private lemma bbhtStageExists (D : Type*) [Fintype D] [Nonempty D] (s : ℕ) :
    ∃ (A : QuantumAlgorithm D Bool (Option D)),
      A.query = extendQuery (stdBitQuery D) (1 + (Nat.clog 2 (Fintype.card D) + 1)) ∧
      A.numQueries = 4 * bbhtWindow (Fintype.card D) s - 2 ∧
      ∀ (x : D → Bool),
        let S_x : Finset D := Finset.univ.filter (fun d ↦ x d = true)
        A.prob x ({none} ∪ (some '' (↑S_x : Set D))) = 1 ∧
        (S_x.Nonempty → Fintype.card D ≤ bbhtWindow (Fintype.card D) s ^ 2 * S_x.card →
          (1 / 4 : ℝ) ≤ A.prob x (some '' (↑S_x : Set D))) := by
  classical
  let N := Fintype.card D
  let t := Nat.clog 2 N + 1
  let β : Bool → Fin (2 ^ 1) := fun b ↦ if b then 1 else 0
  let P : Fin (2 ^ 1) → Bool := fun y ↦ decide (y.val = 1)
  obtain ⟨A, hQ, hn, hspec⟩ := grover_single_hit_verified (ι := D) (R := Bool) 1 t β P ∅
    (one_le_bbhtWindow N s) (bbhtWindow_le_pow_clog Fintype.card_pos s)
  rw [bhmtQuery_eq_extendQuery_stdBitQuery D t] at hQ
  refine ⟨A, hQ, hn, fun x ↦ ?_⟩
  have hfilter : Finset.univ.filter (fun d : D ↦ decide (d ∉ (∅ : Finset D)) && P (β (x d))) =
      Finset.univ.filter (fun d : D ↦ x d = true) := by
    ext d; simp only [Finset.mem_filter, Finset.mem_univ, true_and, P, β]; cases x d <;> simp
  simpa only [hfilter] using hspec x

private noncomputable def bbhtStageAlg (D : Type*) [Fintype D] [Nonempty D] (s : ℕ) :
    QuantumAlgorithm D Bool (Option D) :=
  Classical.choose (bbhtStageExists D s)

private lemma bbhtStageAlg_query (D : Type*) [Fintype D] [Nonempty D] (s : ℕ) :
    (bbhtStageAlg D s).query =
      extendQuery (stdBitQuery D) (1 + (Nat.clog 2 (Fintype.card D) + 1)) :=
  (Classical.choose_spec (bbhtStageExists D s)).1

private lemma bbhtStageAlg_numQueries (D : Type*) [Fintype D] [Nonempty D] (s : ℕ) :
    (bbhtStageAlg D s).numQueries = 4 * bbhtWindow (Fintype.card D) s - 2 :=
  (Classical.choose_spec (bbhtStageExists D s)).2.1

private lemma bbhtStageAlg_spec (D : Type*) [Fintype D] [Nonempty D] (s : ℕ) (x : D → Bool) :
    let S_x : Finset D := Finset.univ.filter (fun d ↦ x d = true)
    (bbhtStageAlg D s).prob x ({none} ∪ (some '' (↑S_x : Set D))) = 1 ∧
    (S_x.Nonempty → Fintype.card D ≤ bbhtWindow (Fintype.card D) s ^ 2 * S_x.card →
      (1 / 4 : ℝ) ≤ (bbhtStageAlg D s).prob x (some '' (↑S_x : Set D))) :=
  (Classical.choose_spec (bbhtStageExists D s)).2.2 x

private noncomputable def bbhtPickTrue (D : Type*) [Fintype D] [Nonempty D]
    (v : Fin (Fintype.card D) → Bool) : D :=
  if h : ∃ j : Fin (Fintype.card D), v j = true then
    (Fintype.equivFin D).symm (Classical.choose h)
  else
    Classical.arbitrary D

private noncomputable def bbhtFallbackAlg (D : Type*) [Fintype D] [Nonempty D] :
    AdaptiveQuantumAlg D D :=
  (AdaptiveQuantumAlg.queryVec (Fintype.equivFin D).symm).map (bbhtPickTrue D)

private lemma bbhtFallbackAlg_expectedQueries (D : Type*) [Fintype D] [Nonempty D]
    (x : D → Bool) :
    (bbhtFallbackAlg D).expectedQueries x = (Fintype.card D : ℝ) := by
  dsimp only [bbhtFallbackAlg]
  rw [AdaptiveQuantumAlg.expectedQueries_map, AdaptiveQuantumAlg.expectedQueries_queryVec]

private lemma bbhtFallbackAlg_prob (D : Type*) [Fintype D] [Nonempty D] {x : D → Bool}
    (hne : (Finset.univ.filter (fun d ↦ x d = true)).Nonempty) :
    (bbhtFallbackAlg D).prob x {d : D | x d = true} = 1 := by
  dsimp only [bbhtFallbackAlg]
  rw [AdaptiveQuantumAlg.prob_map]
  apply le_antisymm (AdaptiveQuantumAlg.prob_le_one _ x _)
  let u : Fin (Fintype.card D) → D := (Fintype.equivFin D).symm
  have hmem : bbhtPickTrue D (fun j ↦ x (u j)) ∈ {d : D | x d = true} := by
    rcases hne with ⟨d₀, hd₀⟩
    have hd₀_true : x d₀ = true := (Finset.mem_filter.mp hd₀).2
    have hex : ∃ j : Fin (Fintype.card D), x (u j) = true :=
      ⟨Fintype.equivFin D d₀, by simpa [u] using hd₀_true⟩
    dsimp only [bbhtPickTrue, u]
    split_ifs with hex'
    · exact Classical.choose_spec hex'
    · exact absurd hex hex'
  have hsub : ({fun j ↦ x (u j)} : Set (Fin (Fintype.card D) → Bool)) ⊆
      bbhtPickTrue D ⁻¹' {d : D | x d = true} :=
    Set.singleton_subset_iff.mpr hmem
  exact (AdaptiveQuantumAlg.prob_queryVec u x).symm.trans_le
    (AdaptiveQuantumAlg.prob_mono _ x hsub)

private noncomputable def bbhtLoop (D : Type*) [Fintype D] [Nonempty D] :
    ℕ → ℕ → AdaptiveQuantumAlg D D
  | _, 0 => bbhtFallbackAlg D
  | s, rem + 1 =>
      AdaptiveQuantumAlg.stepFintype (1 + (Nat.clog 2 (Fintype.card D) + 1))
        (bbhtStageAlg D s) (bbhtStageAlg_query D s) fun o ↦
        match o with
        | some d => AdaptiveQuantumAlg.ret d
        | none => bbhtLoop D (s + 1) rem

/-- **Boyer–Brassard–Høyer–Tapp (BBHT) Zero-Error Expected-Time Quantum Search Algorithm** on a
finite nonempty domain `D`: runs `4 * Fintype.card D` geometric verified Grover stages followed by
an exact exhaustive fallback read if all stages return `none`. -/
noncomputable def bbhtSearchAlg {D : Type*} [Fintype D] [Nonempty D] :
    AdaptiveQuantumAlg D D :=
  bbhtLoop D 0 (4 * Fintype.card D)

private lemma bbhtSearchAlg_def (D : Type*) [Fintype D] [Nonempty D] :
    bbhtSearchAlg (D := D) = bbhtLoop D 0 (4 * Fintype.card D) := by rfl

private lemma sum_prob_some_finset {D : Type*}
    (A : QuantumAlgorithm D Bool (Option D)) (x : D → Bool) (S : Finset D) :
    ∑ d ∈ S, A.prob x {some d} = A.prob x (some '' (↑S : Set D)) := by
  classical
  induction S using Finset.cons_induction with
  | empty => simp
  | cons a T ha ih =>
    rw [Finset.sum_cons, Finset.coe_cons, Set.image_insert_eq, ← Set.singleton_union]
    have hdisj : Disjoint ({some a} : Set (Option D)) (some '' (↑T : Set D)) := by
      rw [Set.disjoint_singleton_left]
      rintro ⟨b, hb, hab⟩
      cases hab
      exact ha hb
    rw [A.prob_disjoint_add x hdisj, ih]

private lemma bbhtLoop_prob_eq_one (D : Type*) [Fintype D] [Nonempty D] {x : D → Bool}
    (hne : (Finset.univ.filter (fun d ↦ x d = true)).Nonempty) :
    ∀ (rem s : ℕ), (bbhtLoop D s rem).prob x {d : D | x d = true} = 1
  | 0, _ => bbhtFallbackAlg_prob D hne
  | rem + 1, s => by
    dsimp only [bbhtLoop]
    rw [AdaptiveQuantumAlg.prob_stepFintype, Fintype.sum_option,
      bbhtLoop_prob_eq_one D hne rem (s + 1), mul_one]
    let S_x : Finset D := Finset.univ.filter (fun d ↦ x d = true)
    have hsome : ∑ d : D, (bbhtStageAlg D s).prob x {some d} *
          (AdaptiveQuantumAlg.ret d).prob x {d' : D | x d' = true} =
        ∑ d ∈ S_x, (bbhtStageAlg D s).prob x {some d} := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      by_cases hd : x d = true
      · have hmem : d ∈ {d' : D | x d' = true} := hd
        simp [hd, AdaptiveQuantumAlg.prob_ret_of_mem x hmem]
      · have hmem : d ∉ {d' : D | x d' = true} := hd
        simp [hd, AdaptiveQuantumAlg.prob_ret_of_notMem x hmem]
    rw [hsome, sum_prob_some_finset]
    have hdisj : Disjoint ({none} : Set (Option D)) (some '' (↑S_x : Set D)) := by
      rw [Set.disjoint_singleton_left]
      rintro ⟨d, _, h⟩; cases h
    rw [← (bbhtStageAlg D s).prob_disjoint_add x hdisj]
    exact (bbhtStageAlg_spec D s x).1

private lemma bbhtLoop_expectedQueries_succ (D : Type*) [Fintype D] [Nonempty D]
    (s rem : ℕ) (x : D → Bool) :
    (bbhtLoop D s (rem + 1)).expectedQueries x =
      ((4 * bbhtWindow (Fintype.card D) s - 2 : ℕ) : ℝ) +
        (bbhtStageAlg D s).prob x {none} * (bbhtLoop D (s + 1) rem).expectedQueries x := by
  dsimp only [bbhtLoop]
  rw [AdaptiveQuantumAlg.expectedQueries_stepFintype, bbhtStageAlg_numQueries, Fintype.sum_option]
  simp

private lemma bbhtStage_cost_le (N s : ℕ) :
    ((4 * bbhtWindow N s - 2 : ℕ) : ℝ) ≤ 8 * (6 / 5 : ℝ) ^ s := by
  have hle : ((4 * bbhtWindow N s - 2 : ℕ) : ℝ) ≤ 4 * (bbhtWindow N s : ℝ) := by
    have hnat : 4 * bbhtWindow N s - 2 ≤ 4 * bbhtWindow N s := Nat.sub_le _ _
    exact_mod_cast hnat
  linarith [bbhtWindow_cast_le N s]

private lemma bbhtLoop_post_le (D : Type*) [Fintype D] [Nonempty D] {x : D → Bool}
    (hk : 1 ≤ (Finset.univ.filter (fun d ↦ x d = true)).card) :
    ∀ (rem s : ℕ),
      Real.sqrt ((Fintype.card D : ℝ) / ((Finset.univ.filter (fun d ↦ x d = true)).card : ℝ)) ≤
        (6 / 5 : ℝ) ^ s →
      (bbhtLoop D s rem).expectedQueries x ≤
        80 * (6 / 5 : ℝ) ^ s + (3 / 4 : ℝ) ^ rem * (Fintype.card D : ℝ)
  | 0, s, _ => by
    dsimp only [bbhtLoop]
    rw [bbhtFallbackAlg_expectedQueries, pow_zero, one_mul]
    have hpos : (0 : ℝ) ≤ 80 * (6 / 5 : ℝ) ^ s := by positivity
    linarith
  | rem + 1, s, hs => by
    let N := Fintype.card D
    let S_x := Finset.univ.filter (fun d ↦ x d = true)
    have hne : S_x.Nonempty := Finset.card_pos.mp hk
    have hMsq : N ≤ bbhtWindow N s ^ 2 * S_x.card := card_le_bbhtWindow_sq_mul hk hs
    have hspec := bbhtStageAlg_spec D s x
    have hhit : (1 / 4 : ℝ) ≤ (bbhtStageAlg D s).prob x (some '' (↑S_x : Set D)) :=
      hspec.2 hne hMsq
    have hdisj : Disjoint ({none} : Set (Option D)) (some '' (↑S_x : Set D)) := by
      rw [Set.disjoint_singleton_left]; rintro ⟨d, _, h⟩; cases h
    have hadd := (bbhtStageAlg D s).prob_disjoint_add x hdisj
    rw [hspec.1] at hadd
    have hq_le : (bbhtStageAlg D s).prob x {none} ≤ 3 / 4 := by linarith
    have hs_next :
        Real.sqrt ((N : ℝ) / (S_x.card : ℝ)) ≤ (6 / 5 : ℝ) ^ (s + 1) := by
      have hmul : (6 / 5 : ℝ) ^ s ≤ (6 / 5 : ℝ) ^ (s + 1) := by
        rw [pow_succ]; linarith [show (0 : ℝ) ≤ (6 / 5 : ℝ) ^ s by positivity]
      exact hs.trans hmul
    have ih := bbhtLoop_post_le D hk rem (s + 1) hs_next
    have hexp_nonneg := (bbhtLoop D (s + 1) rem).expectedQueries_nonneg x
    rw [bbhtLoop_expectedQueries_succ]
    calc ((4 * bbhtWindow N s - 2 : ℕ) : ℝ) +
          (bbhtStageAlg D s).prob x {none} * (bbhtLoop D (s + 1) rem).expectedQueries x
        ≤ 8 * (6 / 5 : ℝ) ^ s +
          (3 / 4 : ℝ) * (80 * (6 / 5 : ℝ) ^ (s + 1) + (3 / 4 : ℝ) ^ rem * (N : ℝ)) := by
          have hmul_le : (bbhtStageAlg D s).prob x {none} *
              (bbhtLoop D (s + 1) rem).expectedQueries x ≤
              (3 / 4 : ℝ) * (80 * (6 / 5 : ℝ) ^ (s + 1) + (3 / 4 : ℝ) ^ rem * (N : ℝ)) :=
            mul_le_mul hq_le ih hexp_nonneg (by norm_num)
          linarith [bbhtStage_cost_le N s]
      _ = 80 * (6 / 5 : ℝ) ^ s + (3 / 4 : ℝ) ^ (rem + 1) * (N : ℝ) := by
          rw [pow_succ, pow_succ]; ring

private lemma bbhtLoop_pre_le (D : Type*) [Fintype D] [Nonempty D] (x : D → Bool) :
    ∀ (t s rem : ℕ),
      (bbhtLoop D s (t + rem)).expectedQueries x ≤
        40 * ((6 / 5 : ℝ) ^ (s + t) - (6 / 5 : ℝ) ^ s) +
          (bbhtLoop D (s + t) rem).expectedQueries x
  | 0, s, rem => by simp
  | t + 1, s, rem => by
    have hadd : (t + 1) + rem = (t + rem) + 1 := by omega
    rw [hadd, bbhtLoop_expectedQueries_succ]
    have hq1 : (bbhtStageAlg D s).prob x {none} ≤ 1 := (bbhtStageAlg D s).prob_le_one x {none}
    have hexp0 := (bbhtLoop D (s + 1) (t + rem)).expectedQueries_nonneg x
    have h1 : (bbhtStageAlg D s).prob x {none} *
          (bbhtLoop D (s + 1) (t + rem)).expectedQueries x ≤
        (bbhtLoop D (s + 1) (t + rem)).expectedQueries x :=
      (mul_le_mul_of_nonneg_right hq1 hexp0).trans (one_mul _).le
    have ih := bbhtLoop_pre_le D x t (s + 1) rem
    have hs1 : (s + 1) + t = s + (t + 1) := by omega
    rw [hs1] at ih
    have hcost := bbhtStage_cost_le (Fintype.card D) s
    have hring : 8 * (6 / 5 : ℝ) ^ s +
          40 * ((6 / 5 : ℝ) ^ (s + (t + 1)) - (6 / 5 : ℝ) ^ (s + 1)) =
        40 * ((6 / 5 : ℝ) ^ (s + (t + 1)) - (6 / 5 : ℝ) ^ s) := by
      rw [pow_succ (6 / 5 : ℝ) s]; ring
    linarith

private lemma nat_le_six_fifths_pow_four (N : ℕ) : (N : ℝ) ≤ ((6 / 5 : ℝ) ^ 4) ^ N := by
  have h2 : (N : ℝ) ≤ (2 : ℝ) ^ N := by
    exact_mod_cast (Nat.lt_two_pow_self (n := N)).le
  have hpow : (2 : ℝ) ^ N ≤ ((6 / 5 : ℝ) ^ 4) ^ N :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) N
  exact h2.trans hpow

private lemma nine_sixteenths_pow_mul_le_one :
    ∀ n : ℕ, (9 / 16 : ℝ) ^ (n + 1) * ((n + 1 : ℕ) : ℝ) ≤ 1
  | 0 => by norm_num
  | 1 => by norm_num
  | n + 2 => by
    have ih := nine_sixteenths_pow_mul_le_one (n + 1)
    have hstep : ((n + 3 : ℕ) : ℝ) ≤ (3 / 2 : ℝ) * ((n + 2 : ℕ) : ℝ) := by
      push_cast; linarith
    have hp : (0 : ℝ) ≤ (9 / 16 : ℝ) ^ (n + 2) := by positivity
    calc (9 / 16 : ℝ) ^ (n + 3) * ((n + 3 : ℕ) : ℝ)
        = (9 / 16 : ℝ) * ((9 / 16 : ℝ) ^ (n + 2) * ((n + 3 : ℕ) : ℝ)) := by
            rw [pow_succ]; ring
      _ ≤ (9 / 16 : ℝ) * ((9 / 16 : ℝ) ^ (n + 2) * ((3 / 2 : ℝ) * ((n + 2 : ℕ) : ℝ))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hstep hp) (by norm_num)
      _ = (27 / 32 : ℝ) * ((9 / 16 : ℝ) ^ (n + 2) * ((n + 2 : ℕ) : ℝ)) := by ring
      _ ≤ (27 / 32 : ℝ) * 1 := mul_le_mul_of_nonneg_left ih (by norm_num)
      _ ≤ 1 := by norm_num

/-- **Boyer–Brassard–Høyer–Tapp (BBHT) Expected-Time Quantum Search Theorem**: for every finite
nonempty domain `D` and every boolean oracle `x : D → Bool` with
$k = |\{d \in D \mid x(d) = \mathrm{true}\}| \ge 1$, `bbhtSearchAlg` outputs a marked coordinate
with probability `1` and makes at most $400 \sqrt{|D| / k}$ expected queries. -/
theorem bbhtSearchAlg_spec {D : Type*} [Fintype D] [Nonempty D] {x : D → Bool}
    (hk : 1 ≤ (Finset.univ.filter (fun d ↦ x d = true)).card) :
    (bbhtSearchAlg (D := D)).prob x {d : D | x d = true} = 1 ∧
      (bbhtSearchAlg (D := D)).expectedQueries x ≤
        400 * Real.sqrt ((Fintype.card D : ℝ) /
          ((Finset.univ.filter (fun d ↦ x d = true)).card : ℝ)) := by
  classical
  let N := Fintype.card D
  let S_x := Finset.univ.filter (fun d ↦ x d = true)
  let k := S_x.card
  let R := Real.sqrt ((N : ℝ) / (k : ℝ))
  have hne : S_x.Nonempty := Finset.card_pos.mp hk
  refine ⟨bbhtLoop_prob_eq_one D hne (4 * N) 0, ?_⟩
  have hN1 : 1 ≤ N := Fintype.card_pos
  have hk_le_N : k ≤ N := by
    simpa [N, k, S_x] using (Finset.card_filter_le (Finset.univ : Finset D) (fun d ↦ x d = true))
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have h1_le_div : 1 ≤ (N : ℝ) / (k : ℝ) :=
    (one_le_div hk_pos).mpr (by exact_mod_cast hk_le_N)
  have h1_le_R : 1 ≤ R := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt h1_le_div
  have hR_le_2N : R ≤ (6 / 5 : ℝ) ^ (2 * N) := by
    have hdiv_le_N : (N : ℝ) / (k : ℝ) ≤ (N : ℝ) :=
      div_le_self (Nat.cast_nonneg N) (by exact_mod_cast hk)
    have hpow_eq : ((6 / 5 : ℝ) ^ 4) ^ N = ((6 / 5 : ℝ) ^ (2 * N)) ^ 2 := by
      rw [← pow_mul, ← pow_mul]; congr 1; ring
    have hsq : (N : ℝ) / (k : ℝ) ≤ ((6 / 5 : ℝ) ^ (2 * N)) ^ 2 :=
      hdiv_le_N.trans ((nat_le_six_fifths_pow_four N).trans_eq hpow_eq)
    exact Real.sqrt_le_iff.mpr ⟨by positivity, hsq⟩
  have hex : ∃ s : ℕ, R ≤ (6 / 5 : ℝ) ^ s := ⟨2 * N, hR_le_2N⟩
  let s₀ : ℕ := Nat.find hex
  have hs₀_spec : R ≤ (6 / 5 : ℝ) ^ s₀ := Nat.find_spec hex
  have hs₀_le_2N : s₀ ≤ 2 * N := Nat.find_min' hex hR_le_2N
  have hs₀_bound : (6 / 5 : ℝ) ^ s₀ ≤ (6 / 5 : ℝ) * R := by
    rcases Nat.eq_zero_or_pos s₀ with hs0 | hspos
    · rw [hs0, pow_zero]; linarith
    · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (ne_of_gt hspos)
      have hlt : ¬ (R ≤ (6 / 5 : ℝ) ^ m) := Nat.find_min hex (by omega)
      push Not at hlt
      rw [hm, pow_succ]
      linarith
  have hsplit : 4 * N = s₀ + (4 * N - s₀) := by omega
  rw [bbhtSearchAlg_def, show 4 * Fintype.card D = s₀ + (4 * N - s₀) from hsplit]
  have hpre := bbhtLoop_pre_le D x s₀ 0 (4 * N - s₀)
  simp only [Nat.zero_add, pow_zero] at hpre
  have hpost := bbhtLoop_post_le D hk (4 * N - s₀) s₀ hs₀_spec
  have htail : (3 / 4 : ℝ) ^ (4 * N - s₀) * (N : ℝ) ≤ R := by
    have hrem_ge : 2 * N ≤ 4 * N - s₀ := by omega
    have hpow_le : (3 / 4 : ℝ) ^ (4 * N - s₀) ≤ (3 / 4 : ℝ) ^ (2 * N) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hrem_ge
    have hpow_9_16 : (3 / 4 : ℝ) ^ (2 * N) = (9 / 16 : ℝ) ^ N := by
      rw [pow_mul]; norm_num
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (ne_of_gt hN1)
    have hN_bound : (9 / 16 : ℝ) ^ N * (N : ℝ) ≤ 1 := by
      rw [hn]; exact nine_sixteenths_pow_mul_le_one n
    calc (3 / 4 : ℝ) ^ (4 * N - s₀) * (N : ℝ)
        ≤ (3 / 4 : ℝ) ^ (2 * N) * (N : ℝ) :=
            mul_le_mul_of_nonneg_right hpow_le (Nat.cast_nonneg N)
      _ = (9 / 16 : ℝ) ^ N * (N : ℝ) := by rw [hpow_9_16]
      _ ≤ 1 := hN_bound
      _ ≤ R := h1_le_R
  linarith

/-! ### Benchmark Specializations and Single-Measurement Search Corollary -/

/-- Unique-marked-coordinate specialization: when `x` marks a single element `d₀ : D`,
`bbhtSearchAlg` outputs `d₀` with probability `1` in at most $400 \sqrt{|D|}$ expected queries. -/
theorem bbhtSearchAlg_unique_marked {D : Type*} [Fintype D] [Nonempty D] [DecidableEq D]
    (d₀ : D) :
    (bbhtSearchAlg (D := D)).prob (fun d ↦ decide (d = d₀)) {d₀} = 1 ∧
      (bbhtSearchAlg (D := D)).expectedQueries (fun d ↦ decide (d = d₀)) ≤
        400 * Real.sqrt (Fintype.card D : ℝ) := by
  let x : D → Bool := fun d ↦ decide (d = d₀)
  have hfilter : Finset.univ.filter (fun d ↦ x d = true) = {d₀} := by
    ext d; simp [x]
  have hcard : (Finset.univ.filter (fun d ↦ x d = true)).card = 1 := by
    rw [hfilter, Finset.card_singleton]
  have hset : {d : D | x d = true} = {d₀} := by
    ext d; simp [x]
  obtain ⟨hp, hexp⟩ := bbhtSearchAlg_spec (D := D) (x := x) (by rw [hcard])
  rw [hset] at hp
  rw [hcard, Nat.cast_one, div_one] at hexp
  exact ⟨hp, hexp⟩

/-- All-true benchmark: on the identically `true` oracle, `bbhtSearchAlg` terminates in at most
`400` expected queries regardless of the domain size `Fintype.card D`. -/
theorem bbhtSearchAlg_all_true (D : Type*) [Fintype D] [Nonempty D] :
    (bbhtSearchAlg (D := D)).expectedQueries (fun _ : D ↦ true) ≤ 400 := by
  have hfilter : Finset.univ.filter (fun _ : D ↦ (true : Bool) = true) = Finset.univ := by simp
  have hcard : (Finset.univ.filter (fun _ : D ↦ (true : Bool) = true)).card = Fintype.card D := by
    rw [hfilter, Finset.card_univ]
  obtain ⟨_, hexp⟩ := bbhtSearchAlg_spec (D := D) (x := fun _ ↦ true)
    (by rw [hcard]; exact Fintype.card_pos)
  have hN0 : (Fintype.card D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [hcard, div_self hN0, Real.sqrt_one, mul_one] at hexp
  exact hexp

/-- **Bounded-Error Single-Measurement BBHT Quantum Search**: for any threshold `1 ≤ k_min` and
error `0 < ε`, Markov truncation of `bbhtSearchAlg` produces a single-measurement
`QuantumAlgorithm D Bool D` on `extendQuery (stdBitQuery D) d` making at most
`⌊400 * √(|D| / k_min) / ε⌋₊` queries and finding a marked coordinate with probability `≥ 1 - ε`
whenever at least `k_min` coordinates are marked. -/
theorem bbhtSingleSearch_exists (D : Type*) [Fintype D] [Nonempty D]
    {k_min : ℕ} (hk_min : 1 ≤ k_min) {ε : ℝ} (hε : 0 < ε) :
    ∃ (d : ℕ) (A : QuantumAlgorithm D Bool D),
      A.query = extendQuery (stdBitQuery D) d ∧
      A.numQueries ≤ ⌊400 * Real.sqrt ((Fintype.card D : ℝ) / (k_min : ℝ)) / ε⌋₊ ∧
      ∀ (x : D → Bool),
        k_min ≤ (Finset.univ.filter (fun a ↦ x a = true)).card →
        1 - ε ≤ A.prob x {a : D | x a = true} := by
  let S : Set (D → Bool) :=
    {x | k_min ≤ (Finset.univ.filter (fun a ↦ x a = true)).card}
  let E : ℝ := 400 * Real.sqrt ((Fintype.card D : ℝ) / (k_min : ℝ))
  have hE : 0 ≤ E := by positivity
  obtain ⟨d, A, hQ, hn, hp⟩ := AdaptiveQuantumAlg.toBoundedSingleAlgRel
    (Classical.arbitrary D) (bbhtSearchAlg (D := D)) S (fun x a ↦ x a = true) hE hε
    (fun x hx ↦ (bbhtSearchAlg_spec (hk_min.trans hx)).1)
    (fun x hx ↦ by
      have hexp := (bbhtSearchAlg_spec (hk_min.trans hx)).2
      have hk_pos : (0 : ℝ) < (k_min : ℝ) := Nat.cast_pos.mpr hk_min
      have hdiv : (Fintype.card D : ℝ) /
            ((Finset.univ.filter (fun a ↦ x a = true)).card : ℝ) ≤
          (Fintype.card D : ℝ) / (k_min : ℝ) :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg _) hk_pos (by exact_mod_cast hx)
      exact hexp.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hdiv) (by norm_num)))
  exact ⟨d, A, hQ, hn, fun x hx ↦ hp x hx⟩

end BBHTExpectedSearch

end QuantumQuery

end
