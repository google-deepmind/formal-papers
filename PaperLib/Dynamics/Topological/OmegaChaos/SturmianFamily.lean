module

public import PaperLib.Dynamics.Topological.Embedding
public import PaperLib.Dynamics.Topological.Expansivity
public import PaperLib.Topology.Homeomorph.Conjugacy
public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.NumberTheory.Real.Irrational

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Real.Cardinality

/-!
# One-Sided Sturmian Sequences and Disjoint Minimal Orbit Closures

This module constructs one-sided binary Sturmian sequences `PaperLib.Dynamics.sturmianSeqOneSided`
on `ℕ → Fin 2` via discrete derivatives of floor functions
`⌊((n + 1 : ℕ) : ℝ) * α + θ⌋ - ⌊(n : ℝ) * α + θ⌋`, develops their block-sum telescoping bounds
and orbit-closure frequency bounds under `Dynamics.oneSidedShift`, proves disjointness of orbit
closures for distinct slopes, establishes non-periodicity and uncountability of
`Dynamics.discreteOmegaLimit` for irrational slopes in `(0, 1)`, and constructs an uncountable
family of non-periodic Sturmian sequences with uncountable ω-limit sets and pairwise disjoint
forward orbit closures, all proved under standard Lean axioms.

## Main definitions

- `PaperLib.Dynamics.sturmianSeqOneSided`: one-sided Sturmian binary sequences on `ℕ → Fin 2`.

## Main results

- `PaperLib.Dynamics.sturmianSeqOneSided_def`, `PaperLib.Dynamics.sturmianSeqOneSided_apply`:
  definitional and coordinatewise characterization of `PaperLib.Dynamics.sturmianSeqOneSided`.
- `PaperLib.Dynamics.intCast_val_sturmianSeqOneSided`,
  `PaperLib.Dynamics.sum_sturmianSeqOneSided_eq`,
  `PaperLib.Dynamics.abs_sum_sturmianSeqOneSided_sub_le`: block-sum telescoping identity and
  unit-deviation frequency bound.
- `PaperLib.Dynamics.abs_sum_sub_le_of_mem_closure_forwardOrbit_sturmianSeqOneSided`: uniform
  frequency bound across the forward orbit closure under `Dynamics.oneSidedShift`.
- `PaperLib.Dynamics.disjoint_closure_forwardOrbit_sturmianSeqOneSided`,
  `PaperLib.Dynamics.sturmianSeqOneSided_ne_of_ne`: disjointness of forward orbit closures and
  distinctness of Sturmian sequences for distinct slopes in `(0, 1)`.
- `PaperLib.Dynamics.sturmianSeqOneSided_not_mem_periodicPts`: non-periodicity for irrational
  slopes in `(0, 1)`.
- `PaperLib.Dynamics.exists_pos_fract_mul_near_zero_or_one`,
  `PaperLib.Dynamics.exists_ge_fract_mul_mem_Ioo`: Dirichlet pigeonhole lemma and cofinal density of
  irrational rotations in `[0, 1)`.
- `PaperLib.Dynamics.mem_discreteOmegaLimit_sturmianSeqOneSided`,
  `PaperLib.Dynamics.injOn_sturmianSeqOneSided_Ioo`,
  `PaperLib.Dynamics.not_countable_discreteOmegaLimit_sturmianSeqOneSided`: phase-orbit membership
  in `Dynamics.discreteOmegaLimit`, injectivity on `Set.Ioo 0 1`, and uncountability of the
  ω-limit set for irrational slopes in `(0, 1)`.
- `PaperLib.Dynamics.exists_uncountable_sturmian_disjoint_orbit_closures`,
  `PaperLib.Dynamics.sturmianSeqOneSided_sqrt_two_sub_one`: uncountable Sturmian family with
  pairwise disjoint forward orbit closures and concrete `[Nontrivial]` witness at `√2 - 1`.

## References

- M. Morse and G. A. Hedlund, *Symbolic Dynamics II. Sturmian Trajectories*, Amer. J. Math. **62**
  (1940), 1–42, `doi:10.2307/2371431`.
- M. Lothaire, *Algebraic Combinatorics on Words*, Encyclopedia of Mathematics and Its
  Applications, Cambridge University Press, 2002, `doi:10.1017/CBO9781107326019`,
  `ISBN 978-0-521-81220-7`.
- D. Lind and B. Marcus, *An Introduction to Symbolic Dynamics and Coding*, Cambridge University
  Press, 1995, `doi:10.1017/9781108899727`, `ISBN 978-1-108-89972-7`.
- M. Lampart and P. Oprocha, *Shift spaces, ω-chaos and specification property*, Topology Appl.
  **156** (2009), 2979–2985, `doi:10.1016/j.topol.2009.04.063`.
* Cordell Hammon, Jonathan Meddaugh, Jasmin Mohn, Brian Raines, *Specification and
  $\omega$-chaos in non-compact systems*, arXiv:2305.16168 (2023) (source licensed under CC BY
  4.0).
-/

public section

namespace PaperLib.Dynamics

open _root_.Dynamics

/-! ### 1. One-Sided Sturmian Sequence Definition -/

section Definitions

/-- The one-sided binary Sturmian sequence of slope `α : ℝ` and phase `θ : ℝ` on `ℕ → Fin 2`,
recording at index `n` whether `⌊((n + 1 : ℕ) : ℝ) * α + θ⌋ - ⌊(n : ℝ) * α + θ⌋ = 1`. -/
@[expose] noncomputable def sturmianSeqOneSided (α θ : ℝ) : ℕ → Fin 2 :=
  fun n ↦ if ⌊((n + 1 : ℕ) : ℝ) * α + θ⌋ - ⌊(n : ℝ) * α + θ⌋ = 1 then 1 else 0

/-- Definitional unfolding of `PaperLib.Dynamics.sturmianSeqOneSided`. -/
lemma sturmianSeqOneSided_def (α θ : ℝ) :
    sturmianSeqOneSided α θ =
      fun n ↦ if ⌊((n + 1 : ℕ) : ℝ) * α + θ⌋ - ⌊(n : ℝ) * α + θ⌋ = 1 then 1 else 0 := rfl

/-- Coordinatewise evaluation of `PaperLib.Dynamics.sturmianSeqOneSided`. -/
@[grind =]
lemma sturmianSeqOneSided_apply (α θ : ℝ) (n : ℕ) :
    sturmianSeqOneSided α θ n =
      if ⌊((n + 1 : ℕ) : ℝ) * α + θ⌋ - ⌊(n : ℝ) * α + θ⌋ = 1 then 1 else 0 := rfl

end Definitions

/-! ### 2. Block-Sum Telescoping, Orbit-Closure Bounds, Disjointness, and Aperiodicity -/

section FrequencyAndDisjointness

/-- For `α ∈ Set.Ioo (0 : ℝ) 1`, the `ℕ`-to-`ℤ` cast of `sturmianSeqOneSided α θ n` equals the
exact floor difference `⌊((n + 1 : ℕ) : ℝ) * α + θ⌋ - ⌊(n : ℝ) * α + θ⌋`. -/
theorem intCast_val_sturmianSeqOneSided {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (θ : ℝ) (n : ℕ) :
    ((sturmianSeqOneSided α θ n : ℕ) : ℤ) =
      ⌊((n + 1 : ℕ) : ℝ) * α + θ⌋ - ⌊(n : ℝ) * α + θ⌋ := by
  have hle : ⌊(n : ℝ) * α + θ⌋ ≤ ⌊((n + 1 : ℕ) : ℝ) * α + θ⌋ := by
    apply Int.floor_mono
    push_cast
    linarith [hα.1]
  have hlt : ⌊((n + 1 : ℕ) : ℝ) * α + θ⌋ < ⌊(n : ℝ) * α + θ⌋ + 2 := by
    rw [Int.floor_lt]
    push_cast
    have hlt1 := Int.lt_floor_add_one ((n : ℝ) * α + θ)
    linarith [hα.2]
  have hdiff : ⌊((n + 1 : ℕ) : ℝ) * α + θ⌋ - ⌊(n : ℝ) * α + θ⌋ = 0 ∨
      ⌊((n + 1 : ℕ) : ℝ) * α + θ⌋ - ⌊(n : ℝ) * α + θ⌋ = 1 := by
    omega
  rw [sturmianSeqOneSided_apply]
  rcases hdiff with h0 | h1
  · rw [h0]
    simp
  · rw [h1]
    simp

/-- Block-sum telescoping identity: for `α ∈ Set.Ioo (0 : ℝ) 1`, the sum of any `n` consecutive
entries starting at `m` equals `⌊((m + n : ℕ) : ℝ) * α + θ⌋ - ⌊(m : ℝ) * α + θ⌋`. -/
theorem sum_sturmianSeqOneSided_eq {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (θ : ℝ) (m n : ℕ) :
    ∑ k ∈ Finset.range n, ((sturmianSeqOneSided α θ (m + k) : ℕ) : ℝ) =
      ((⌊((m + n : ℕ) : ℝ) * α + θ⌋ - ⌊(m : ℝ) * α + θ⌋ : ℤ) : ℝ) := by
  have hterm : ∀ k : ℕ, ((sturmianSeqOneSided α θ (m + k) : ℕ) : ℝ) =
      (⌊((m + (k + 1) : ℕ) : ℝ) * α + θ⌋ : ℝ) - (⌊((m + k : ℕ) : ℝ) * α + θ⌋ : ℝ) := by
    intro k
    have hz := intCast_val_sturmianSeqOneSided hα θ (m + k)
    have hreal : (((sturmianSeqOneSided α θ (m + k) : ℕ) : ℤ) : ℝ) =
        ((⌊((m + k + 1 : ℕ) : ℝ) * α + θ⌋ - ⌊((m + k : ℕ) : ℝ) * α + θ⌋ : ℤ) : ℝ) := by
      exact_mod_cast hz
    rw [Int.cast_natCast] at hreal
    rw [hreal, Int.cast_sub, add_assoc]
  simp_rw [hterm]
  rw [Finset.sum_range_sub (fun k ↦ (⌊((m + k : ℕ) : ℝ) * α + θ⌋ : ℝ))]
  simp only [add_zero, Int.cast_sub]

/-- Unit-deviation block-sum frequency bound for `PaperLib.Dynamics.sturmianSeqOneSided`: for
`α ∈ Set.Ioo (0 : ℝ) 1` and all `m n : ℕ`,
`|(∑ k ∈ Finset.range n, ((sturmianSeqOneSided α θ (m + k) : ℕ) : ℝ)) - (n : ℝ) * α| ≤ 1`. -/
theorem abs_sum_sturmianSeqOneSided_sub_le {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (θ : ℝ)
    (m n : ℕ) :
    |(∑ k ∈ Finset.range n, ((sturmianSeqOneSided α θ (m + k) : ℕ) : ℝ)) - (n : ℝ) * α| ≤ 1 := by
  rw [sum_sturmianSeqOneSided_eq hα θ m n, Int.cast_sub]
  have h1 := Int.sub_one_lt_floor (((m + n : ℕ) : ℝ) * α + θ)
  have h2 := Int.floor_le (((m + n : ℕ) : ℝ) * α + θ)
  have h3 := Int.sub_one_lt_floor ((m : ℝ) * α + θ)
  have h4 := Int.floor_le ((m : ℝ) * α + θ)
  have hcast : ((m + n : ℕ) : ℝ) * α = (m : ℝ) * α + (n : ℝ) * α := by
    push_cast
    ring
  rw [abs_sub_le_iff]
  constructor <;> linarith

/-- Orbit-closure frequency bound: every point `x` in the closure of the forward shift orbit of
`sturmianSeqOneSided α θ` satisfies the uniform block-sum bound
`|(∑ k ∈ Finset.range n, ((x k : ℕ) : ℝ)) - (n : ℝ) * α| ≤ 1`. -/
theorem abs_sum_sub_le_of_mem_closure_forwardOrbit_sturmianSeqOneSided
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (θ : ℝ) {x : ℕ → Fin 2}
    (hx : x ∈ closure (forwardOrbit (oneSidedShift (A := Fin 2)) (sturmianSeqOneSided α θ)))
    (n : ℕ) :
    |(∑ k ∈ Finset.range n, ((x k : ℕ) : ℝ)) - (n : ℝ) * α| ≤ 1 := by
  let U : Set (ℕ → Fin 2) := ⋂ k ∈ Finset.range n, (fun y : ℕ → Fin 2 ↦ y k) ⁻¹' {x k}
  have hU_open : IsOpen U :=
    isOpen_biInter_finset fun k _ ↦ (isOpen_discrete _).preimage (continuous_apply k)
  have hxU : x ∈ U := by
    simp only [U, Set.mem_iInter, Finset.mem_range, Set.mem_preimage, Set.mem_singleton_iff,
      implies_true]
  obtain ⟨y, hyU, hyOrb⟩ := mem_closure_iff.mp hx U hU_open hxU
  rw [mem_forwardOrbit_iff] at hyOrb
  obtain ⟨m, rfl⟩ := hyOrb
  have hsum : ∑ k ∈ Finset.range n, ((x k : ℕ) : ℝ) =
      ∑ k ∈ Finset.range n, ((sturmianSeqOneSided α θ (m + k) : ℕ) : ℝ) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    simp only [U, Set.mem_iInter, Finset.mem_range, Set.mem_preimage, Set.mem_singleton_iff] at hyU
    have hyk := (hyU k (Finset.mem_range.mp hk)).symm
    rw [oneSidedShift_iterate_apply, add_comm k m] at hyk
    rw [hyk]
  rw [hsum]
  exact abs_sum_sturmianSeqOneSided_sub_le hα θ m n

/-- Distinct slopes `α₁ ≠ α₂` in `Set.Ioo (0 : ℝ) 1` produce disjoint forward orbit closures under
`Dynamics.oneSidedShift`. -/
theorem disjoint_closure_forwardOrbit_sturmianSeqOneSided
    {α₁ α₂ : ℝ} (hα₁ : α₁ ∈ Set.Ioo (0 : ℝ) 1) (hα₂ : α₂ ∈ Set.Ioo (0 : ℝ) 1) (hne : α₁ ≠ α₂)
    (θ₁ θ₂ : ℝ) :
    Disjoint (closure (forwardOrbit (oneSidedShift (A := Fin 2)) (sturmianSeqOneSided α₁ θ₁)))
      (closure (forwardOrbit (oneSidedShift (A := Fin 2)) (sturmianSeqOneSided α₂ θ₂))) := by
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  have hdiff_pos : 0 < |α₁ - α₂| := abs_pos.mpr (sub_ne_zero.mpr hne)
  obtain ⟨n, hn⟩ := exists_nat_gt (2 / |α₁ - α₂|)
  have hb₁ := abs_sum_sub_le_of_mem_closure_forwardOrbit_sturmianSeqOneSided hα₁ θ₁ hx₁ n
  have hb₂ := abs_sum_sub_le_of_mem_closure_forwardOrbit_sturmianSeqOneSided hα₂ θ₂ hx₂ n
  have htri : (n : ℝ) * |α₁ - α₂| ≤ 2 := by
    let S : ℝ := ∑ k ∈ Finset.range n, ((x k : ℕ) : ℝ)
    have hmul : (n : ℝ) * |α₁ - α₂| = |(n : ℝ) * α₁ - (n : ℝ) * α₂| := by
      rw [← mul_sub, abs_mul, Nat.abs_cast]
    rw [hmul]
    calc |(n : ℝ) * α₁ - (n : ℝ) * α₂|
        = |(S - (n : ℝ) * α₂) - (S - (n : ℝ) * α₁)| := by ring_nf
      _ ≤ |S - (n : ℝ) * α₂| + |S - (n : ℝ) * α₁| := abs_sub _ _
      _ ≤ 1 + 1 := add_le_add hb₂ hb₁
      _ = 2 := by norm_num
  have hgt : 2 < (n : ℝ) * |α₁ - α₂| := (div_lt_iff₀ hdiff_pos).mp hn
  linarith

/-- Distinct slopes `α₁ ≠ α₂` in `Set.Ioo (0 : ℝ) 1` produce distinct one-sided Sturmian
sequences for any phases `θ₁ θ₂ : ℝ`. -/
theorem sturmianSeqOneSided_ne_of_ne
    {α₁ α₂ : ℝ} (hα₁ : α₁ ∈ Set.Ioo (0 : ℝ) 1) (hα₂ : α₂ ∈ Set.Ioo (0 : ℝ) 1) (hne : α₁ ≠ α₂)
    (θ₁ θ₂ : ℝ) :
    sturmianSeqOneSided α₁ θ₁ ≠ sturmianSeqOneSided α₂ θ₂ := by
  intro heq
  have hdisj := disjoint_closure_forwardOrbit_sturmianSeqOneSided hα₁ hα₂ hne θ₁ θ₂
  have h1 : sturmianSeqOneSided α₁ θ₁ ∈
      closure (forwardOrbit (oneSidedShift (A := Fin 2)) (sturmianSeqOneSided α₁ θ₁)) :=
    subset_closure (mem_forwardOrbit_self _ _)
  have h2 : sturmianSeqOneSided α₂ θ₂ ∈
      closure (forwardOrbit (oneSidedShift (A := Fin 2)) (sturmianSeqOneSided α₂ θ₂)) :=
    subset_closure (mem_forwardOrbit_self _ _)
  exact Set.disjoint_left.mp hdisj h1 (heq ▸ h2)

/-- For an irrational slope `α ∈ Set.Ioo (0 : ℝ) 1`, `sturmianSeqOneSided α θ` is not a periodic
point of `Dynamics.oneSidedShift`. -/
theorem sturmianSeqOneSided_not_mem_periodicPts
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hα_irr : Irrational α) (θ : ℝ) :
    sturmianSeqOneSided α θ ∉ Function.periodicPts (oneSidedShift (A := Fin 2)) := by
  rintro ⟨p, hp, hper⟩
  rw [isPeriodicPt_oneSidedShift_iff_periodic] at hper
  let s := sturmianSeqOneSided α θ
  let q : ℕ := ∑ k ∈ Finset.range p, (s k : ℕ)
  have hsum_mul : ∀ j : ℕ, ∑ k ∈ Finset.range (j * p), ((s k : ℕ) : ℝ) = (j : ℝ) * (q : ℝ) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.succ_mul, Finset.sum_range_add, ih]
      have hshift : ∑ k ∈ Finset.range p, ((s (j * p + k) : ℕ) : ℝ) = (q : ℝ) := by
        have hper_mul : ∀ k : ℕ, s (j * p + k) = s k := fun k ↦ by
          rw [add_comm]
          simpa only [Nat.cast_id] using hper.nat_mul j k
        simp_rw [hper_mul]
        push_cast [q]
        rfl
      rw [hshift]
      push_cast
      ring
  have hmul_bound : ∀ j : ℕ, (j : ℝ) * |(q : ℝ) - (p : ℝ) * α| ≤ 1 := fun j ↦ by
    have hb := abs_sum_sturmianSeqOneSided_sub_le hα θ 0 (j * p)
    simp only [zero_add] at hb
    rw [hsum_mul j] at hb
    have hlin : (j : ℝ) * (q : ℝ) - ((j * p : ℕ) : ℝ) * α =
        (j : ℝ) * ((q : ℝ) - (p : ℝ) * α) := by
      push_cast
      ring
    rw [hlin, abs_mul, abs_of_nonneg (Nat.cast_nonneg j)] at hb
    exact hb
  have hzero : |(q : ℝ) - (p : ℝ) * α| = 0 := by
    by_contra hne
    have hpos : 0 < |(q : ℝ) - (p : ℝ) * α| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hne)
    obtain ⟨j, hj⟩ := exists_nat_gt (1 / |(q : ℝ) - (p : ℝ) * α|)
    have hj' : 1 < (j : ℝ) * |(q : ℝ) - (p : ℝ) * α| := (div_lt_iff₀ hpos).mp hj
    linarith [hmul_bound j]
  have hq_eq : (q : ℝ) = (p : ℝ) * α := sub_eq_zero.mp (abs_eq_zero.mp hzero)
  have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  have hrat : α = (((q : ℚ) / (p : ℚ) : ℚ) : ℝ) := by
    push_cast
    rw [eq_div_iff hp_ne, mul_comm]
    exact hq_eq.symm
  exact hα_irr ⟨(q : ℚ) / (p : ℚ), hrat.symm⟩

end FrequencyAndDisjointness

/-! ### 3. Uncountable Discrete Omega-Limit Sets -/

section OmegaLimitUncountable

private lemma fract_sub_fract_eq_fract_sub {x y : ℝ} :
    Int.fract (Int.fract x - Int.fract y) = Int.fract (x - y) := by
  rw [Int.fract_eq_fract]
  refine ⟨⌊y⌋ - ⌊x⌋, ?_⟩
  have hx := Int.self_sub_floor x
  have hy := Int.self_sub_floor y
  push_cast
  linarith

/-- Dirichlet pigeonhole lemma for irrational rotations: if `α : ℝ` is irrational and `ε > 0`,
there exists `m ≥ 1` with `0 < Int.fract (m * α)` such that either `Int.fract (m * α) < ε` or
`1 - ε < Int.fract (m * α)`. -/
theorem exists_pos_fract_mul_near_zero_or_one {α : ℝ} (hα_irr : Irrational α)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ m : ℕ, 0 < m ∧ 0 < Int.fract ((m : ℝ) * α) ∧
      (Int.fract ((m : ℝ) * α) < ε ∨ 1 - ε < Int.fract ((m : ℝ) * α)) := by
  obtain ⟨M, hM_gt⟩ := exists_nat_gt (1 / ε)
  have hM_pos_real : (0 : ℝ) < (M : ℝ) := lt_trans (div_pos one_pos hε) hM_gt
  have hinvM_lt : 1 / (M : ℝ) < ε := (div_lt_iff₀ hM_pos_real).mpr
    (by rw [mul_comm]; exact (div_lt_iff₀ hε).mp hM_gt)
  let g : Fin (M + 1) → Fin M := fun i ↦
    ⟨⌊(M : ℝ) * Int.fract ((i.val : ℝ) * α)⌋₊, by
      rw [Nat.floor_lt (mul_nonneg hM_pos_real.le (Int.fract_nonneg _))]
      calc (M : ℝ) * Int.fract ((i.val : ℝ) * α)
          < (M : ℝ) * 1 := mul_lt_mul_of_pos_left (Int.fract_lt_one _) hM_pos_real
        _ = (M : ℝ) := mul_one _⟩
  obtain ⟨i, j, hij, hge⟩ := Fintype.exists_ne_map_eq_of_card_lt g (by simp)
  wlog hlt_ij : i.val < j.val generalizing i j
  · exact this j i hij.symm hge.symm
      (lt_of_le_of_ne (not_lt.mp hlt_ij) (Fin.val_ne_of_ne hij.symm))
  let m : ℕ := j.val - i.val
  have hm_pos : 0 < m := Nat.sub_pos_of_lt hlt_ij
  let xi : ℝ := Int.fract ((i.val : ℝ) * α)
  let xj : ℝ := Int.fract ((j.val : ℝ) * α)
  have hfloor_eq : ⌊(M : ℝ) * xi⌋₊ = ⌊(M : ℝ) * xj⌋₊ := congrArg Fin.val hge
  let q : ℕ := ⌊(M : ℝ) * xi⌋₊
  have hqi_le : (q : ℝ) ≤ (M : ℝ) * xi :=
    Nat.floor_le (mul_nonneg hM_pos_real.le (Int.fract_nonneg _))
  have hqi_lt : (M : ℝ) * xi < (q : ℝ) + 1 := Nat.lt_floor_add_one _
  have hqj_le : (q : ℝ) ≤ (M : ℝ) * xj := by
    dsimp [q]
    rw [hfloor_eq]
    exact Nat.floor_le (mul_nonneg hM_pos_real.le (Int.fract_nonneg _))
  have hqj_lt : (M : ℝ) * xj < (q : ℝ) + 1 := by
    dsimp [q]
    rw [hfloor_eq]
    exact Nat.lt_floor_add_one _
  have hdiff_lt : |xj - xi| < ε := by
    have hM_abs : (M : ℝ) * |xj - xi| < 1 := by
      have heq : (M : ℝ) * |xj - xi| = |(M : ℝ) * xj - (M : ℝ) * xi| := by
        rw [← mul_sub, abs_mul, abs_of_nonneg hM_pos_real.le]
      rw [heq, abs_lt]
      constructor <;> linarith
    calc |xj - xi| < 1 / (M : ℝ) := (lt_div_iff₀ hM_pos_real).mpr (by rw [mul_comm]; exact hM_abs)
      _ < ε := hinvM_lt
  have hfr_m : Int.fract ((m : ℝ) * α) = Int.fract (xj - xi) := by
    have hm_real : (m : ℝ) * α = (j.val : ℝ) * α - (i.val : ℝ) * α := by
      have : (m : ℝ) = (j.val : ℝ) - (i.val : ℝ) := by
        dsimp [m]
        rw [Nat.cast_sub hlt_ij.le]
      rw [this, sub_mul]
    rw [hm_real, ← fract_sub_fract_eq_fract_sub]
  let r : ℝ := Int.fract ((m : ℝ) * α)
  have hr_ne0 : r ≠ 0 := by
    intro hr0
    have hdiv : (m : ℝ) * α = (⌊(m : ℝ) * α⌋ : ℝ) := by
      have := Int.self_sub_floor ((m : ℝ) * α)
      change r = (m : ℝ) * α - (⌊(m : ℝ) * α⌋ : ℝ) at this
      linarith
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
    have hrat : α = (((⌊(m : ℝ) * α⌋ : ℚ) / (m : ℚ) : ℚ) : ℝ) := by
      push_cast
      rw [eq_div_iff hm_ne, mul_comm]
      exact hdiv
    exact hα_irr ⟨(⌊(m : ℝ) * α⌋ : ℚ) / (m : ℚ), hrat.symm⟩
  refine ⟨m, hm_pos, lt_of_le_of_ne (Int.fract_nonneg _) (Ne.symm hr_ne0), ?_⟩
  by_cases hxi_le : xi ≤ xj
  · refine Or.inl ?_
    have hIco : xj - xi ∈ Set.Ico (0 : ℝ) 1 := by
      have hxj_lt1 : xj < 1 := Int.fract_lt_one _
      have hxi_nn : 0 ≤ xi := Int.fract_nonneg _
      exact ⟨sub_nonneg.mpr hxi_le, by linarith⟩
    have hr_eq : Int.fract ((m : ℝ) * α) = xj - xi := by
      rw [hfr_m]
      exact Int.fract_eq_self.mpr hIco
    rw [abs_of_nonneg (sub_nonneg.mpr hxi_le)] at hdiff_lt
    linarith
  · refine Or.inr ?_
    have hxj_lt : xj < xi := lt_of_not_ge hxi_le
    have h1_Ico : 1 + (xj - xi) ∈ Set.Ico (0 : ℝ) 1 := by
      have hxi_lt1 : xi < 1 := Int.fract_lt_one _
      have hxj_nn : 0 ≤ xj := Int.fract_nonneg _
      exact ⟨by linarith, by linarith⟩
    have hr_eq : Int.fract ((m : ℝ) * α) = 1 + (xj - xi) := by
      rw [hfr_m, ← Int.fract_one_add (xj - xi)]
      exact Int.fract_eq_self.mpr h1_Ico
    rw [abs_of_neg (sub_neg.mpr hxj_lt)] at hdiff_lt
    linarith

private lemma exists_ge_fract_mul_mem_Ioo_pos_step {α : ℝ} {m : ℕ}
    (hr_pos : 0 < Int.fract ((m : ℝ) * α)) {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1)
    (hr_lt : Int.fract ((m : ℝ) * α) < b - a) (N : ℕ) :
    ∃ n ≥ N, Int.fract ((n : ℝ) * α) ∈ Set.Ioo a b := by
  let r : ℝ := Int.fract ((m : ℝ) * α)
  let v : ℝ := Int.fract ((N : ℝ) * α)
  have hv_lt1 : v < 1 := Int.fract_lt_one _
  have hex_t : ∃ t : ℕ, a < v - 1 + (t : ℝ) * r := by
    obtain ⟨t, ht⟩ := exists_nat_gt ((a - (v - 1)) / r)
    exact ⟨t, by have := (div_lt_iff₀ hr_pos).mp ht; linarith⟩
  classical
  let t : ℕ := Nat.find hex_t
  have ht_spec : a < v - 1 + (t : ℝ) * r := Nat.find_spec hex_t
  have ht_ne0 : t ≠ 0 := by
    intro ht0
    have h0 := ht_spec
    rw [ht0, Nat.cast_zero, zero_mul, add_zero] at h0
    linarith
  have ht_min : v - 1 + ((t - 1 : ℕ) : ℝ) * r ≤ a :=
    not_lt.mp (Nat.find_min hex_t (Nat.sub_lt (Nat.pos_of_ne_zero ht_ne0) Nat.one_pos))
  have hupper : v - 1 + (t : ℝ) * r < b := by
    have hcast_t : (t : ℝ) = ((t - 1 : ℕ) : ℝ) + 1 := by
      exact_mod_cast (Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr ht_ne0)).symm
    rw [hcast_t]
    linarith
  refine ⟨N + t * m, Nat.le_add_right N (t * m), ?_⟩
  have hfr_val : Int.fract (((N + t * m : ℕ) : ℝ) * α) = v - 1 + (t : ℝ) * r := by
    have hfr_shift : Int.fract (((N + t * m : ℕ) : ℝ) * α) =
        Int.fract (v - 1 + (t : ℝ) * r) := by
      rw [Int.fract_eq_fract]
      refine ⟨⌊(N : ℝ) * α⌋ + (t : ℤ) * ⌊(m : ℝ) * α⌋ + 1, ?_⟩
      have hu_eq : (N : ℝ) * α - (⌊(N : ℝ) * α⌋ : ℝ) = v := Int.self_sub_floor _
      have hm_eq : (m : ℝ) * α - (⌊(m : ℝ) * α⌋ : ℝ) = r := Int.self_sub_floor _
      push_cast
      rw [← hu_eq, ← hm_eq]
      ring
    rw [hfr_shift]
    exact Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩
  rw [hfr_val]
  exact ⟨ht_spec, hupper⟩

private lemma exists_ge_fract_mul_mem_Ioo_neg_step {α : ℝ} {m : ℕ}
    (hr_lt1 : Int.fract ((m : ℝ) * α) < 1) {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1)
    (hr_gt : 1 - (b - a) < Int.fract ((m : ℝ) * α)) (N : ℕ) :
    ∃ n ≥ N, Int.fract ((n : ℝ) * α) ∈ Set.Ioo a b := by
  let r : ℝ := Int.fract ((m : ℝ) * α)
  let r' : ℝ := 1 - r
  have hr'_pos : 0 < r' := sub_pos.mpr hr_lt1
  let v : ℝ := Int.fract ((N : ℝ) * α)
  have hv_nn : 0 ≤ v := Int.fract_nonneg _
  have hex_t : ∃ t : ℕ, v + 1 - (t : ℝ) * r' < b := by
    obtain ⟨t, ht⟩ := exists_nat_gt ((v + 1 - b) / r')
    exact ⟨t, by have := (div_lt_iff₀ hr'_pos).mp ht; linarith⟩
  classical
  let t : ℕ := Nat.find hex_t
  have ht_spec : v + 1 - (t : ℝ) * r' < b := Nat.find_spec hex_t
  have ht_ne0 : t ≠ 0 := by
    intro ht0
    have h0 := ht_spec
    rw [ht0, Nat.cast_zero, zero_mul, sub_zero] at h0
    linarith
  have ht_min : b ≤ v + 1 - ((t - 1 : ℕ) : ℝ) * r' :=
    not_lt.mp (Nat.find_min hex_t (Nat.sub_lt (Nat.pos_of_ne_zero ht_ne0) Nat.one_pos))
  have hlower : a < v + 1 - (t : ℝ) * r' := by
    have hcast_t : (t : ℝ) = ((t - 1 : ℕ) : ℝ) + 1 := by
      exact_mod_cast (Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr ht_ne0)).symm
    rw [hcast_t]
    linarith
  refine ⟨N + t * m, Nat.le_add_right N (t * m), ?_⟩
  have hfr_val : Int.fract (((N + t * m : ℕ) : ℝ) * α) = v + 1 - (t : ℝ) * r' := by
    have hfr_shift : Int.fract (((N + t * m : ℕ) : ℝ) * α) =
        Int.fract (v + 1 - (t : ℝ) * r') := by
      rw [Int.fract_eq_fract]
      refine ⟨⌊(N : ℝ) * α⌋ + (t : ℤ) * ⌊(m : ℝ) * α⌋ + (t : ℤ) - 1, ?_⟩
      have hu_eq : (N : ℝ) * α - (⌊(N : ℝ) * α⌋ : ℝ) = v := Int.self_sub_floor _
      have hm_eq : (m : ℝ) * α - (⌊(m : ℝ) * α⌋ : ℝ) = r := Int.self_sub_floor _
      dsimp [r']
      push_cast
      rw [← hu_eq, ← hm_eq]
      ring
    rw [hfr_shift]
    exact Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩
  rw [hfr_val]
  exact ⟨hlower, ht_spec⟩

/-- Cofinal density of irrational rotations: for an irrational `α : ℝ`, any nonempty open
subinterval `Set.Ioo a b ⊆ [0, 1]`, and any `N : ℕ`, there exists `n ≥ N` with
`Int.fract (n * α) ∈ Set.Ioo a b`. -/
theorem exists_ge_fract_mul_mem_Ioo {α : ℝ} (hα_irr : Irrational α)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) (N : ℕ) :
    ∃ n ≥ N, Int.fract ((n : ℝ) * α) ∈ Set.Ioo a b := by
  obtain ⟨m, _, hr_pos, hr_small | hr_large⟩ :=
    exists_pos_fract_mul_near_zero_or_one hα_irr (sub_pos.mpr hab)
  · exact exists_ge_fract_mul_mem_Ioo_pos_step hr_pos ha hb hr_small N
  · exact exists_ge_fract_mul_mem_Ioo_neg_step (Int.fract_lt_one _) ha hb hr_large N

private lemma exists_prefix_agree_sturmianSeqOneSided
    {α : ℝ} (hα_irr : Irrational α) {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    (hθ_irr : ∀ (k : ℤ) (n : ℕ), (n : ℝ) * α + θ ≠ (k : ℝ)) (K N : ℕ) :
    ∃ m ≥ N, ∀ k < K, sturmianSeqOneSided α 0 (m + k) = sturmianSeqOneSided α θ k := by
  let gap : ℕ → ℝ := fun k ↦
    min (((k : ℝ) * α + θ) - (⌊(k : ℝ) * α + θ⌋ : ℝ))
      (((⌊(k : ℝ) * α + θ⌋ : ℝ) + 1) - ((k : ℝ) * α + θ))
  have hgap_pos : ∀ k : ℕ, 0 < gap k := fun k ↦ by
    have hne : (k : ℝ) * α + θ ≠ (⌊(k : ℝ) * α + θ⌋ : ℝ) := hθ_irr ⌊(k : ℝ) * α + θ⌋ k
    have hle : (⌊(k : ℝ) * α + θ⌋ : ℝ) ≤ (k : ℝ) * α + θ := Int.floor_le _
    have hlt : (k : ℝ) * α + θ < (⌊(k : ℝ) * α + θ⌋ : ℝ) + 1 := Int.lt_floor_add_one _
    exact lt_min (sub_pos.mpr (lt_of_le_of_ne hle (Ne.symm hne))) (sub_pos.mpr hlt)
  let F : Finset ℕ := Finset.range (K + 1)
  have hF_ne : F.Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos K)⟩
  obtain ⟨k₀, _, hk₀_min⟩ := F.exists_min_image gap hF_ne
  let δ : ℝ := min (gap k₀) (min θ (1 - θ))
  have hδ_pos : 0 < δ := lt_min (hgap_pos k₀) (lt_min hθ.1 (sub_pos.mpr hθ.2))
  have ha_nn : 0 ≤ θ - δ := by
    linarith [min_le_right (gap k₀) (min θ (1 - θ)), min_le_left θ (1 - θ)]
  have hb_le1 : θ + δ ≤ 1 := by
    linarith [min_le_right (gap k₀) (min θ (1 - θ)), min_le_right θ (1 - θ)]
  obtain ⟨m, hmN, hm_mem⟩ := exists_ge_fract_mul_mem_Ioo hα_irr ha_nn (by linarith) hb_le1 N
  refine ⟨m, hmN, fun k hk ↦ ?_⟩
  let r : ℝ := Int.fract ((m : ℝ) * α)
  have hfloor_shift : ∀ j ≤ K, ⌊((m + j : ℕ) : ℝ) * α + 0⌋ =
      ⌊(j : ℝ) * α + θ⌋ + ⌊(m : ℝ) * α⌋ := by
    intro j hj
    have hjF : j ∈ F := Finset.mem_range.mpr (Nat.lt_succ_of_le hj)
    have hδ_le : δ ≤ gap j := le_trans (min_le_left _ _) (hk₀_min j hjF)
    have hr_lo : θ - gap j < r := by linarith [hm_mem.1]
    have hr_hi : r < θ + gap j := by linarith [hm_mem.2]
    have hgap_le1 : gap j ≤ ((j : ℝ) * α + θ) - (⌊(j : ℝ) * α + θ⌋ : ℝ) := min_le_left _ _
    have hgap_le2 : gap j ≤ ((⌊(j : ℝ) * α + θ⌋ : ℝ) + 1) - ((j : ℝ) * α + θ) := min_le_right _ _
    have hgap_lo : (⌊(j : ℝ) * α + θ⌋ : ℝ) < (j : ℝ) * α + r := by
      linarith
    have hgap_hi : (j : ℝ) * α + r < (⌊(j : ℝ) * α + θ⌋ : ℝ) + 1 := by
      linarith
    have hfl_r : ⌊(j : ℝ) * α + r⌋ = ⌊(j : ℝ) * α + θ⌋ :=
      Int.floor_eq_iff.mpr ⟨hgap_lo.le, by exact_mod_cast hgap_hi⟩
    have hreal : ((m + j : ℕ) : ℝ) * α + 0 = ((j : ℝ) * α + r) + (⌊(m : ℝ) * α⌋ : ℝ) := by
      have hm_eq : (m : ℝ) * α - (⌊(m : ℝ) * α⌋ : ℝ) = r := Int.self_sub_floor ((m : ℝ) * α)
      push_cast
      linarith
    rw [hreal, Int.floor_add_intCast, hfl_r]
  have hk_le : k ≤ K := hk.le
  have hk1_le : k + 1 ≤ K := hk
  simp only [sturmianSeqOneSided_apply]
  have h1 := hfloor_shift k hk_le
  have h2 : ⌊((m + k + 1 : ℕ) : ℝ) * α + 0⌋ = ⌊((k + 1 : ℕ) : ℝ) * α + θ⌋ + ⌊(m : ℝ) * α⌋ := by
    rw [add_assoc m k 1]
    exact hfloor_shift (k + 1) hk1_le
  rw [h1, h2, add_sub_add_right_eq_sub]

/-- For an irrational slope `α : ℝ` and any phase `θ ∈ Set.Ioo (0 : ℝ) 1` avoiding `ℤ + ℕ · α`,
`sturmianSeqOneSided α θ` lies in the discrete ω-limit set of `sturmianSeqOneSided α 0` under
`Dynamics.oneSidedShift`. -/
theorem mem_discreteOmegaLimit_sturmianSeqOneSided
    {α : ℝ} (hα_irr : Irrational α) {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    (hθ_irr : ∀ (k : ℤ) (n : ℕ), (n : ℝ) * α + θ ≠ (k : ℝ)) :
    sturmianSeqOneSided α θ ∈
      discreteOmegaLimit (oneSidedShift (A := Fin 2)) (sturmianSeqOneSided α 0) := by
  simp_rw [mem_discreteOmegaLimit_iff_mapClusterPt, mapClusterPt_iff_frequently,
    Filter.frequently_atTop]
  intro U hU N
  obtain ⟨V, hVU, hVo, hxV⟩ := mem_nhds_iff.mp hU
  obtain ⟨I, u, hu, hIu⟩ := isOpen_pi_iff.mp hVo _ hxV
  let K : ℕ := I.sup id + 1
  obtain ⟨m, hmN, hm_eq⟩ := exists_prefix_agree_sturmianSeqOneSided hα_irr hθ hθ_irr K N
  refine ⟨m, hmN, hVU (hIu fun i hi ↦ ?_)⟩
  have hi_lt : i < K := Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)
  have hval : ((oneSidedShift (A := Fin 2))^[m] (sturmianSeqOneSided α 0)) i =
      sturmianSeqOneSided α θ i := by
    rw [oneSidedShift_iterate_apply, add_comm i m]
    exact hm_eq i hi_lt
  rw [hval]
  exact (hu i hi).2

/-- For an irrational slope `α ∈ Set.Ioo (0 : ℝ) 1`, the map `θ ↦ sturmianSeqOneSided α θ` is
injective on `Set.Ioo (0 : ℝ) 1`. -/
theorem injOn_sturmianSeqOneSided_Ioo
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hα_irr : Irrational α) :
    Set.InjOn (sturmianSeqOneSided α) (Set.Ioo (0 : ℝ) 1) := by
  intro θ₁ hθ₁ θ₂ hθ₂ hEq
  by_contra hne
  wlog hlt : θ₁ < θ₂ generalizing θ₁ θ₂
  · exact this hθ₂ hθ₁ hEq.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne))
  obtain ⟨k, _, hk⟩ := exists_ge_fract_mul_mem_Ioo hα_irr (sub_pos.mpr hθ₂.2).le
    (sub_lt_sub_left hlt 1) (by linarith [hθ₁.1]) 0
  let m : ℤ := ⌊(k : ℝ) * α⌋
  have hm_eq : (k : ℝ) * α = (m : ℝ) + Int.fract ((k : ℝ) * α) := (Int.floor_add_fract _).symm
  have hfl₁ : ⌊(k : ℝ) * α + θ₁⌋ = m := by
    rw [Int.floor_eq_iff]
    constructor
    · have := Int.fract_nonneg ((k : ℝ) * α)
      linarith [hθ₁.1]
    · have := hk.2
      linarith
  have hfl₂ : m + 1 ≤ ⌊(k : ℝ) * α + θ₂⌋ := by
    rw [Int.le_floor]
    push_cast
    have := hk.1
    linarith
  have h0₁ : ⌊(0 : ℕ) * α + θ₁⌋ = 0 := by
    simpa only [Nat.cast_zero, zero_mul, zero_add, Int.floor_eq_zero_iff] using
      Set.Ioo_subset_Ico_self hθ₁
  have h0₂ : ⌊(0 : ℕ) * α + θ₂⌋ = 0 := by
    simpa only [Nat.cast_zero, zero_mul, zero_add, Int.floor_eq_zero_iff] using
      Set.Ioo_subset_Ico_self hθ₂
  have hs₁ := sum_sturmianSeqOneSided_eq hα θ₁ 0 k
  have hs₂ := sum_sturmianSeqOneSided_eq hα θ₂ 0 k
  simp only [zero_add, h0₁, h0₂, sub_zero, hEq] at hs₁ hs₂
  have hfl_eq : (⌊(k : ℝ) * α + θ₁⌋ : ℝ) = (⌊(k : ℝ) * α + θ₂⌋ : ℝ) := by
    have : ((⌊((k : ℕ) : ℝ) * α + θ₁⌋ : ℤ) : ℝ) = ((⌊((k : ℕ) : ℝ) * α + θ₂⌋ : ℤ) : ℝ) :=
      hs₁.symm.trans hs₂
    exact this
  have hfl_int : ⌊(k : ℝ) * α + θ₁⌋ = ⌊(k : ℝ) * α + θ₂⌋ := Int.cast_injective hfl_eq
  omega

private lemma not_countable_Ioo_sdiff {T : Set ℝ} (hT : T.Countable) :
    ¬ (Set.Ioo (0 : ℝ) 1 \ T).Countable := by
  intro hcnt
  have hIoo_sub : Set.Ioo (0 : ℝ) 1 ⊆ (Set.Ioo (0 : ℝ) 1 \ T) ∪ T := fun x hx ↦ by
    by_cases hxT : x ∈ T
    · exact Or.inr hxT
    · exact Or.inl ⟨hx, hxT⟩
  have hIoo_cnt : (Set.Ioo (0 : ℝ) 1).Countable := (hcnt.union hT).mono hIoo_sub
  rw [Cardinal.Real.Ioo_countable_iff] at hIoo_cnt
  linarith

/-- For an irrational slope `α ∈ Set.Ioo (0 : ℝ) 1`, the discrete ω-limit set of
`sturmianSeqOneSided α 0` under `Dynamics.oneSidedShift` is uncountable. -/
theorem not_countable_discreteOmegaLimit_sturmianSeqOneSided
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hα_irr : Irrational α) :
    ¬ (discreteOmegaLimit (oneSidedShift (A := Fin 2)) (sturmianSeqOneSided α 0)).Countable := by
  intro hcnt
  let bad : Set ℝ := Set.range (fun p : ℤ × ℕ ↦ (p.1 : ℝ) - (p.2 : ℝ) * α)
  let good : Set ℝ := Set.Ioo (0 : ℝ) 1 \ bad
  have hmaps : Set.MapsTo (sturmianSeqOneSided α) good
      (discreteOmegaLimit (oneSidedShift (A := Fin 2)) (sturmianSeqOneSided α 0)) := by
    intro θ ⟨hθ_Ioo, hθ_nbad⟩
    refine mem_discreteOmegaLimit_sturmianSeqOneSided hα_irr hθ_Ioo fun k n hkn ↦ ?_
    apply hθ_nbad
    exact ⟨(k, n), by dsimp only; linarith⟩
  have hinj : Set.InjOn (sturmianSeqOneSided α) good :=
    (injOn_sturmianSeqOneSided_Ioo hα hα_irr).mono Set.sdiff_subset
  exact not_countable_Ioo_sdiff (Set.countable_range _) (hmaps.countable_of_injOn hinj hcnt)

end OmegaLimitUncountable

/-! ### 4. Uncountable Family with Disjoint Orbit Closures and `[Nontrivial]` Witness -/

section FamilyAndWitness

/-- Existence of an uncountable family `W ⊆ (ℕ → Fin 2)` of non-periodic sequences, each with an
uncountable discrete ω-limit set under `Dynamics.oneSidedShift`, whose forward orbit closures are
pairwise disjoint. -/
theorem exists_uncountable_sturmian_disjoint_orbit_closures :
    ∃ W : Set (ℕ → Fin 2), ¬ W.Countable ∧
      (∀ β ∈ W, β ∉ Function.periodicPts (oneSidedShift (A := Fin 2))) ∧
      (∀ β ∈ W, ¬ (discreteOmegaLimit (oneSidedShift (A := Fin 2)) β).Countable) ∧
      W.Pairwise fun β γ ↦
        Disjoint (closure (forwardOrbit (oneSidedShift (A := Fin 2)) β))
          (closure (forwardOrbit (oneSidedShift (A := Fin 2)) γ)) := by
  let S : Set ℝ := Set.Ioo (0 : ℝ) 1 \ Set.range ((↑) : ℚ → ℝ)
  let φ : ℝ → ℕ → Fin 2 := fun α ↦ sturmianSeqOneSided α 0
  have hS_unc : ¬ S.Countable := not_countable_Ioo_sdiff (Set.countable_range _)
  have hinj : Set.InjOn φ S := fun α₁ h₁ α₂ h₂ hEq ↦ by
    by_contra hne
    exact sturmianSeqOneSided_ne_of_ne h₁.1 h₂.1 hne 0 0 hEq
  refine ⟨φ '' S, fun hW_cnt ↦ hS_unc ?_, ?_, ?_, ?_⟩
  · exact (Set.mapsTo_image φ S).countable_of_injOn hinj hW_cnt
  · rintro _ ⟨α, hα, rfl⟩
    exact sturmianSeqOneSided_not_mem_periodicPts hα.1 hα.2 0
  · rintro _ ⟨α, hα, rfl⟩
    exact not_countable_discreteOmegaLimit_sturmianSeqOneSided hα.1 hα.2
  · rintro _ ⟨α₁, h₁, rfl⟩ _ ⟨α₂, h₂, rfl⟩ hne
    have hα_ne : α₁ ≠ α₂ := fun heq ↦ hne (by rw [heq])
    exact disjoint_closure_forwardOrbit_sturmianSeqOneSided h₁.1 h₂.1 hα_ne 0 0

/-- Concrete `[Nontrivial]` witness at slope `α = √2 - 1 ∈ (0, 1)`: `sturmianSeqOneSided α 0`
lies in the nontrivial space `ℕ → Fin 2`, takes distinct initial values `0` at `0` and `1` at
`2`, is non-periodic under `Dynamics.oneSidedShift`, and has an uncountable discrete ω-limit set.
-/
theorem sturmianSeqOneSided_sqrt_two_sub_one :
    let α : ℝ := Real.sqrt 2 - 1
    let β : ℕ → Fin 2 := sturmianSeqOneSided α 0
    Nontrivial (ℕ → Fin 2) ∧ α ∈ Set.Ioo (0 : ℝ) 1 ∧ Irrational α ∧
      β 0 = 0 ∧ β 2 = 1 ∧
      β ∉ Function.periodicPts (oneSidedShift (A := Fin 2)) ∧
      ¬ (discreteOmegaLimit (oneSidedShift (A := Fin 2)) β).Countable := by
  let α : ℝ := Real.sqrt 2 - 1
  have hsqrt_lo : (7 / 5 : ℝ) < Real.sqrt 2 := by
    rw [show (7 / 5 : ℝ) = Real.sqrt ((7 / 5 : ℝ) ^ 2) by rw [Real.sqrt_sq (by positivity)]]
    exact Real.sqrt_lt_sqrt (by positivity) (by norm_num)
  have hsqrt_hi : Real.sqrt 2 < (3 / 2 : ℝ) := by
    rw [show (3 / 2 : ℝ) = Real.sqrt ((3 / 2 : ℝ) ^ 2) by rw [Real.sqrt_sq (by positivity)]]
    exact Real.sqrt_lt_sqrt (by positivity) (by norm_num)
  have hα : α ∈ Set.Ioo (0 : ℝ) 1 := ⟨by dsimp [α]; linarith, by dsimp [α]; linarith⟩
  have hα_irr : Irrational α := by simpa [α] using irrational_sqrt_two.sub_natCast 1
  have hfl1 : ⌊α⌋ = 0 := by
    rw [Int.floor_eq_iff]
    norm_num
    exact ⟨hα.1.le, hα.2⟩
  have hfl2 : ⌊2 * α⌋ = 0 := by
    rw [Int.floor_eq_iff]
    norm_num
    dsimp [α]
    constructor <;> linarith
  have hfl3 : ⌊3 * α⌋ = 1 := by
    rw [Int.floor_eq_iff]
    norm_num
    dsimp [α]
    constructor <;> linarith
  have h0 : sturmianSeqOneSided α 0 0 = 0 := by
    simp [sturmianSeqOneSided_apply, hfl1]
  have h2 : sturmianSeqOneSided α 0 2 = 1 := by
    simp [sturmianSeqOneSided_apply, hfl2, hfl3]
  exact ⟨inferInstance, hα, hα_irr, h0, h2,
    sturmianSeqOneSided_not_mem_periodicPts hα hα_irr 0,
    not_countable_discreteOmegaLimit_sturmianSeqOneSided hα hα_irr⟩

end FamilyAndWitness

end PaperLib.Dynamics
