module

public import PaperLib.Analysis.SequenceSpace.StatisticalConvergence.Basic
public import Mathlib.Analysis.Normed.Module.Basic

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Statistical Boundedness, Normed-Space Operations, and Fridy–Kolk Completeness

This module develops density-one congruence and ordinary Cauchy bridges for statistical
convergence and statistical Cauchyness in pseudo-metric spaces, proves the Fridy–Kolk statistical
completeness theorem characterizing complete pseudo-metric spaces via statistically Cauchy
sequences, introduces statistical boundedness (`PaperLib.Filter.IsStatisticallyBounded`) and its
submodule structure (`PaperLib.Filter.statisticallyBoundedSubmodule`) in seminormed groups and
modules, establishes permanence of statistical convergence under normed-space operations and
continuous linear maps, and constructs separating witnesses (`PaperLib.Filter.squareIndicatorSeq`
and `PaperLib.Filter.dyadicOscillationSeq`), all under standard Lean axioms.

## Main definitions

* `PaperLib.Filter.IsStatisticallyBounded`, `PaperLib.Filter.statisticallyBoundedSubmodule`:
  statistical boundedness and the `𝕜`-submodule of statistically bounded sequences in `ℕ → E`.
* `PaperLib.Filter.dyadicOscillationSeq`: lacunary dyadic oscillation witness taking value `y` on
  odd-exponent dyadic blocks `[2 ^ (2 * m), 2 ^ (2 * m + 1))` and `0` elsewhere.

## Main results

* `PaperLib.Filter.IsStatisticallyConvergentTo.congr_density_one`,
  `PaperLib.Filter.IsStatisticallyCauchy.congr_density_one`,
  `PaperLib.Filter.isStatisticallyCauchy_of_cauchySeq`,
  `PaperLib.Filter.tendsto_of_cauchySeq_of_isStatisticallyConvergentTo`: density-`1` congruence
  and bridges between ordinary Cauchy sequences and statistical convergence.
* `PaperLib.Filter.IsStatisticallyCauchy.exists_isStatisticallyConvergentTo`,
  `PaperLib.Filter.isStatisticallyCauchy_iff_exists_isStatisticallyConvergentTo`,
  `PaperLib.Filter.completeSpace_iff_forall_isStatisticallyCauchy`: the Fridy–Kolk statistical
  completeness theorem and statistical characterization of metric completeness.
* `PaperLib.Filter.isStatisticallyBounded_iff_density_one_le`,
  `PaperLib.Filter.isStatisticallyBounded_iff_exists_norm_le_density_one`,
  `PaperLib.Filter.IsStatisticallyBounded.congr_density_one`,
  `PaperLib.Filter.isStatisticallyBounded_of_isBounded_range`,
  `PaperLib.Filter.isStatisticallyBounded_iff_exists_isBounded_eq_density_one`,
  `PaperLib.Filter.IsStatisticallyCauchy.isStatisticallyBounded`,
  `PaperLib.Filter.IsStatisticallyConvergentTo.isStatisticallyBounded`: statistical boundedness
  and its bounded-modification characterization.
* `PaperLib.Filter.IsStatisticallyConvergentTo.add`,
  `PaperLib.Filter.IsStatisticallyConvergentTo.neg`,
  `PaperLib.Filter.IsStatisticallyConvergentTo.sub`,
  `PaperLib.Filter.IsStatisticallyConvergentTo.norm`,
  `PaperLib.Filter.isStatisticallyConvergentTo_iff_sub_zero`,
  `PaperLib.Filter.IsStatisticallyConvergentTo.const_smul`,
  `PaperLib.Filter.IsStatisticallyConvergentTo.smul`,
  `PaperLib.Filter.IsStatisticallyConvergentTo.continuousLinearMap_comp`: normed-space algebraic
  and continuous-linear operations on statistical convergence.
* `PaperLib.Filter.isStatisticallyBounded_squareIndicatorSeq`,
  `PaperLib.Filter.not_isBounded_range_squareIndicatorSeq`,
  `PaperLib.Filter.isBounded_range_dyadicOscillationSeq`,
  `PaperLib.Filter.isStatisticallyBounded_dyadicOscillationSeq`,
  `PaperLib.Filter.not_isStatisticallyCauchy_dyadicOscillationSeq`,
  `PaperLib.Filter.not_exists_isStatisticallyConvergentTo_dyadicOscillationSeq`: concrete
  witnesses separating ordinary boundedness, statistical boundedness, and statistical Cauchyness.

## References

* J. A. Fridy, *On statistical convergence*, Analysis **5** (1985), no. 4, 301–313,
  `doi:10.1524/anly.1985.5.4.301`.
* I. J. Maddox, *Statistical convergence in a locally convex space*, Math. Proc. Cambridge
  Philos. Soc. **104** (1988), no. 1, 141–145, `doi:10.1017/s0305004100065312`.
* E. Kolk, *Matrix summability of statistically convergent sequences*, Analysis **13** (1993),
  no. 1–2, 77–84, `doi:10.1524/anly.1993.13.12.77`.
* J. A. Fridy and C. Orhan, *Lacunary statistical convergence*, Pacific J. Math. **160**
  (1993), no. 1, 43–51, `doi:10.2140/pjm.1993.160.43`.
* Erdal Bayram, Mehmet Küçükaslan, Mikail Et, Abdullah Aydın, *Introducing Statistical
  Operators: Boundedness, Continuity, and Compactness*, arXiv:2406.08560 (2024) (source licensed
  under CC0 1.0).
-/

public section

namespace PaperLib.Filter

open _root_.Filter Set
open _root_.ProbabilityTheory
open PaperLib.ProbabilityTheory
open scoped Topology

/-! ### Density-1 congruence and ordinary Cauchy bridges -/

section PseudoMetric

variable {X : Type*} [PseudoMetricSpace X]

/-- Statistical convergence is invariant under modifying a sequence outside a subset of asymptotic
natural density `1`. -/
theorem IsStatisticallyConvergentTo.congr_density_one {x y : ℕ → X} {a : X}
    (hx : IsStatisticallyConvergentTo x a)
    (hxy : HasAsymptoticDensity {k : ℕ | x k = y k} 1) :
    IsStatisticallyConvergentTo y a := by
  rw [isStatisticallyConvergentTo_iff] at hx ⊢
  intro ε hε
  refine HasAsymptoticDensity.mono_one (fun k hk ↦ ?_)
    (HasAsymptoticDensity.inter_one (hx ε hε) hxy)
  rcases hk with ⟨hkx, hkeq⟩
  rw [Set.mem_ofPred_eq] at hkx hkeq ⊢
  rwa [← hkeq]

/-- Statistical Cauchyness is invariant under modifying a sequence outside a subset of asymptotic
natural density `1`. -/
theorem IsStatisticallyCauchy.congr_density_one {x y : ℕ → X}
    (hx : IsStatisticallyCauchy x)
    (hxy : HasAsymptoticDensity {k : ℕ | x k = y k} 1) :
    IsStatisticallyCauchy y := by
  rw [isStatisticallyCauchy_iff] at hx ⊢
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := hx (ε / 2) (half_pos hε)
  have hS : HasAsymptoticDensity
      ({k : ℕ | dist (x k) (x N₀) < ε / 2} ∩ {k : ℕ | x k = y k}) 1 :=
    HasAsymptoticDensity.inter_one hN₀ hxy
  obtain ⟨N, hNdist, hNeq⟩ := (hS.infinite_of_pos one_pos).nonempty
  rw [Set.mem_ofPred_eq] at hNdist hNeq
  refine ⟨N, HasAsymptoticDensity.mono_one (fun k hk ↦ ?_) hS⟩
  rcases hk with ⟨hkdist, hkeq⟩
  rw [Set.mem_ofPred_eq] at hkdist hkeq ⊢
  rw [← hkeq, ← hNeq]
  calc dist (x k) (x N)
      ≤ dist (x k) (x N₀) + dist (x N₀) (x N) := dist_triangle _ _ _
    _ = dist (x k) (x N₀) + dist (x N) (x N₀) := by rw [dist_comm (x N₀) (x N)]
    _ < ε / 2 + ε / 2 := add_lt_add hkdist hNdist
    _ = ε := add_halves ε

/-- Every ordinarily Cauchy sequence in a pseudo-metric space is statistically Cauchy. -/
theorem isStatisticallyCauchy_of_cauchySeq {x : ℕ → X} (hx : CauchySeq x) :
    IsStatisticallyCauchy x := by
  rw [isStatisticallyCauchy_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hx ε hε
  refine ⟨N, ?_⟩
  have hzero : HasAsymptoticDensity {k : ℕ | ε ≤ dist (x k) (x N)} 0 := by
    refine ((Set.finite_Iio N).subset fun k hk ↦ ?_).hasAsymptoticDensity_zero
    rw [Set.mem_ofPred_eq] at hk
    rw [Set.mem_Iio]
    by_contra! hle
    exact not_lt_of_ge hk (hN k hle N le_rfl)
  have hcompl : ({k : ℕ | ε ≤ dist (x k) (x N)} : Set ℕ)ᶜ = {k : ℕ | dist (x k) (x N) < ε} := by
    ext k; simp [not_le]
  simpa only [hcompl, sub_zero] using hzero.compl

/-- Any ordinarily Cauchy sequence in a pseudo-metric space that converges statistically to `a`
also converges ordinarily to `a`. -/
theorem tendsto_of_cauchySeq_of_isStatisticallyConvergentTo {x : ℕ → X} {a : X}
    (hc : CauchySeq x) (hs : IsStatisticallyConvergentTo x a) :
    Tendsto x atTop (𝓝 a) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hc (ε / 2) (half_pos hε)
  have hS := isStatisticallyConvergentTo_iff.mp hs (ε / 2) (half_pos hε)
  obtain ⟨m, hmS, hmN⟩ := (hS.infinite_of_pos one_pos).exists_gt N
  rw [Set.mem_ofPred_eq] at hmS
  refine ⟨N, fun n hn ↦ ?_⟩
  calc dist (x n) a
      ≤ dist (x n) (x m) + dist (x m) a := dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add (hN n hn m hmN.le) hmS
    _ = ε := add_halves ε

end PseudoMetric

/-! ### Fridy–Kolk statistical completeness theorem -/

section FridyKolkCompleteness

/-- **Fridy–Kolk Statistical Completeness Theorem**: in a complete pseudo-metric space, every
statistically Cauchy sequence converges statistically to some point of `X`. -/
theorem IsStatisticallyCauchy.exists_isStatisticallyConvergentTo {X : Type*}
    [PseudoMetricSpace X] [CompleteSpace X] {x : ℕ → X} (hx : IsStatisticallyCauchy x) :
    ∃ a : X, IsStatisticallyConvergentTo x a := by
  have hex : ∀ m : ℕ, ∃ p : ℕ, HasAsymptoticDensity
      {k : ℕ | dist (x k) (x p) < (1 / 2 : ℝ) ^ (m + 1)} 1 :=
    fun m ↦ isStatisticallyCauchy_iff.mp hx ((1 / 2 : ℝ) ^ (m + 1)) (by positivity)
  choose p hp using hex
  let S : ℕ → Set ℕ := fun m ↦ {k : ℕ | dist (x k) (x (p m)) < (1 / 2 : ℝ) ^ (m + 1)}
  have hI : ∀ n : ℕ, HasAsymptoticDensity
      (⋂ m ∈ Finset.range (n + 1), S m) 1 :=
    fun n ↦ HasAsymptoticDensity.biInter_one (Finset.range (n + 1))
      fun m _ ↦ hp m
  have hInonempty : ∀ n : ℕ, (⋂ m ∈ Finset.range (n + 1), S m).Nonempty :=
    fun n ↦ ((hI n).infinite_of_pos one_pos).nonempty
  choose q hq using hInonempty
  have hq_mem : ∀ {m n : ℕ}, m ≤ n → dist (x (q n)) (x (p m)) < (1 / 2 : ℝ) ^ (m + 1) :=
    fun hmn ↦ Set.mem_iInter₂.mp (hq _) _ (Finset.mem_range.mpr (Nat.lt_succ_of_le hmn))
  have hpow_zero : Tendsto (fun N : ℕ ↦ (1 / 2 : ℝ) ^ N) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
  have hcauchy : CauchySeq (fun n ↦ x (q n)) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hpow_zero.eventually (gt_mem_nhds hε))
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    calc dist (x (q m)) (x (q n))
        ≤ dist (x (q m)) (x (p N)) + dist (x (p N)) (x (q n)) := dist_triangle _ _ _
      _ = dist (x (q m)) (x (p N)) + dist (x (q n)) (x (p N)) := by
          rw [dist_comm (x (p N)) (x (q n))]
      _ < (1 / 2 : ℝ) ^ (N + 1) + (1 / 2 : ℝ) ^ (N + 1) :=
          add_lt_add (hq_mem hm) (hq_mem hn)
      _ = (1 / 2 : ℝ) ^ N := by ring
      _ < ε := hN N le_rfl
  obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨a, isStatisticallyConvergentTo_iff.mpr fun ε hε ↦ ?_⟩
  obtain ⟨m, hm⟩ := eventually_atTop.mp (hpow_zero.eventually (gt_mem_nhds (half_pos hε)))
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp ha (ε / 2) (half_pos hε)
  let n : ℕ := max m N₁
  have hqn_pm : dist (x (q n)) (x (p m)) < (1 / 2 : ℝ) ^ (m + 1) := hq_mem (le_max_left m N₁)
  have hqn_a : dist (x (q n)) a < ε / 2 := hN₁ n (le_max_right m N₁)
  have hpow_lt : (1 / 2 : ℝ) ^ m < ε / 2 := hm m le_rfl
  refine HasAsymptoticDensity.mono_one (fun k hk ↦ ?_) (hp m)
  rw [Set.mem_ofPred_eq] at hk ⊢
  calc dist (x k) a
      ≤ dist (x k) (x (p m)) + dist (x (p m)) (x (q n)) + dist (x (q n)) a :=
        dist_triangle4 _ _ _ _
    _ = dist (x k) (x (p m)) + dist (x (q n)) (x (p m)) + dist (x (q n)) a := by
        rw [dist_comm (x (p m)) (x (q n))]
    _ < (1 / 2 : ℝ) ^ (m + 1) + (1 / 2 : ℝ) ^ (m + 1) + ε / 2 :=
        add_lt_add (add_lt_add hk hqn_pm) hqn_a
    _ = (1 / 2 : ℝ) ^ m + ε / 2 := by ring
    _ < ε := by linarith

/-- In a complete pseudo-metric space, a sequence is statistically Cauchy if and only if it is
statistically convergent to some point of `X`. -/
theorem isStatisticallyCauchy_iff_exists_isStatisticallyConvergentTo {X : Type*}
    [PseudoMetricSpace X] [CompleteSpace X] {x : ℕ → X} :
    IsStatisticallyCauchy x ↔ ∃ a : X, IsStatisticallyConvergentTo x a :=
  ⟨IsStatisticallyCauchy.exists_isStatisticallyConvergentTo,
    fun ⟨_, ha⟩ ↦ ha.isStatisticallyCauchy⟩

/-- A pseudo-metric space `X` is complete if and only if every statistically Cauchy sequence in `X`
converges statistically to some point of `X`. -/
theorem completeSpace_iff_forall_isStatisticallyCauchy (X : Type*) [PseudoMetricSpace X] :
    CompleteSpace X ↔ ∀ x : ℕ → X, IsStatisticallyCauchy x →
      ∃ a : X, IsStatisticallyConvergentTo x a := by
  refine ⟨fun hcomp x hx ↦ ?_, fun h ↦ Metric.complete_of_cauchySeq_tendsto fun x hx ↦ ?_⟩
  · exact @IsStatisticallyCauchy.exists_isStatisticallyConvergentTo X _ hcomp x hx
  · obtain ⟨a, ha⟩ := h x (isStatisticallyCauchy_of_cauchySeq hx)
    exact ⟨a, tendsto_of_cauchySeq_of_isStatisticallyConvergentTo hx ha⟩

end FridyKolkCompleteness

/-! ### Statistical boundedness -/

section StatisticallyBounded

variable {E : Type*} [SeminormedAddCommGroup E]

/-- A sequence `x : ℕ → E` in a seminormed abelian group is *statistically bounded* if there exists
`M > 0` such that `{k : ℕ | M < ‖x k‖}` has asymptotic natural density `0`. -/
@[expose] def IsStatisticallyBounded (x : ℕ → E) : Prop :=
  ∃ M > 0, HasAsymptoticDensity {k : ℕ | M < ‖x k‖} 0

/-- Definitional unfolding of `PaperLib.Filter.IsStatisticallyBounded`. -/
lemma isStatisticallyBounded_def (x : ℕ → E) :
    IsStatisticallyBounded x =
      (∃ M > 0, HasAsymptoticDensity {k : ℕ | M < ‖x k‖} 0) :=
  rfl

/-- Characterization of `PaperLib.Filter.IsStatisticallyBounded`. -/
@[grind =]
lemma isStatisticallyBounded_iff {x : ℕ → E} :
    IsStatisticallyBounded x ↔
      ∃ M > 0, HasAsymptoticDensity {k : ℕ | M < ‖x k‖} 0 :=
  Iff.rfl

/-- Complementary density-`1` characterization of statistical boundedness with a positive bound
`M > 0`. -/
theorem isStatisticallyBounded_iff_density_one_le {x : ℕ → E} :
    IsStatisticallyBounded x ↔
      ∃ M > 0, HasAsymptoticDensity {k : ℕ | ‖x k‖ ≤ M} 1 := by
  rw [isStatisticallyBounded_iff]
  refine exists_congr fun M ↦ and_congr_right fun _ ↦ ?_
  constructor
  · intro h0
    have hcompl : ({k : ℕ | M < ‖x k‖} : Set ℕ)ᶜ = {k : ℕ | ‖x k‖ ≤ M} := by
      ext k; simp [not_lt]
    simpa only [hcompl, sub_zero] using h0.compl
  · intro h1
    have hcompl : ({k : ℕ | ‖x k‖ ≤ M} : Set ℕ)ᶜ = {k : ℕ | M < ‖x k‖} := by
      ext k; simp [not_le]
    simpa only [hcompl, sub_self] using h1.compl

/-- Unconstrained-threshold characterization of statistical boundedness: `x` is statistically
bounded if and only if `{k : ℕ | ‖x k‖ ≤ M}` has asymptotic natural density `1` for some `M : ℝ`. -/
theorem isStatisticallyBounded_iff_exists_norm_le_density_one {x : ℕ → E} :
    IsStatisticallyBounded x ↔
      ∃ M : ℝ, HasAsymptoticDensity {k : ℕ | ‖x k‖ ≤ M} 1 := by
  rw [isStatisticallyBounded_iff_density_one_le]
  refine ⟨fun ⟨M, _, hM⟩ ↦ ⟨M, hM⟩, fun ⟨M, hM⟩ ↦ ?_⟩
  refine ⟨max M 1, lt_of_lt_of_le one_pos (le_max_right M 1),
    HasAsymptoticDensity.mono_one (fun k hk ↦ ?_) hM⟩
  rw [Set.mem_ofPred_eq] at hk ⊢
  exact hk.trans (le_max_left M 1)

/-- Statistical boundedness is invariant under modifying a sequence outside a subset of asymptotic
natural density `1`. -/
theorem IsStatisticallyBounded.congr_density_one {x y : ℕ → E}
    (hx : IsStatisticallyBounded x)
    (hxy : HasAsymptoticDensity {k : ℕ | x k = y k} 1) :
    IsStatisticallyBounded y := by
  rw [isStatisticallyBounded_iff_density_one_le] at hx ⊢
  obtain ⟨M, hMpos, hM⟩ := hx
  refine ⟨M, hMpos, HasAsymptoticDensity.mono_one (fun k hk ↦ ?_)
    (HasAsymptoticDensity.inter_one hM hxy)⟩
  rcases hk with ⟨hkx, hkeq⟩
  rw [Set.mem_ofPred_eq] at hkx hkeq ⊢
  rwa [← hkeq]

/-- Every sequence with bounded range in a seminormed abelian group is statistically bounded. -/
theorem isStatisticallyBounded_of_isBounded_range {x : ℕ → E}
    (hx : Bornology.IsBounded (Set.range x)) : IsStatisticallyBounded x := by
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hx
  rw [isStatisticallyBounded_iff_exists_norm_le_density_one]
  refine ⟨M, HasAsymptoticDensity.mono_one (fun k _ ↦ ?_) hasAsymptoticDensity_univ⟩
  exact hM (x k) ⟨k, rfl⟩

/-- Decomposition characterization of statistical boundedness: `x` is statistically bounded if and
only if it agrees on a set of asymptotic natural density `1` with a sequence of bounded range. -/
theorem isStatisticallyBounded_iff_exists_isBounded_eq_density_one {x : ℕ → E} :
    IsStatisticallyBounded x ↔
      ∃ y : ℕ → E, Bornology.IsBounded (Set.range y) ∧
        HasAsymptoticDensity {k : ℕ | x k = y k} 1 := by
  refine ⟨fun hx ↦ ?_, fun ⟨y, hy, hxy⟩ ↦ ?_⟩
  · classical
    obtain ⟨M, hMpos, hM⟩ := isStatisticallyBounded_iff_density_one_le.mp hx
    let y : ℕ → E := fun k ↦ if ‖x k‖ ≤ M then x k else 0
    refine ⟨y, isBounded_iff_forall_norm_le.mpr ⟨M, ?_⟩,
      HasAsymptoticDensity.mono_one (fun k hk ↦ ?_) hM⟩
    · rintro _ ⟨k, rfl⟩
      dsimp only [y]
      split_ifs with hk
      · exact hk
      · simp [hMpos.le]
    · rw [Set.mem_ofPred_eq] at hk ⊢
      simp [y, hk]
  · have hyx : HasAsymptoticDensity {k : ℕ | y k = x k} 1 := by
      simpa only [eq_comm] using hxy
    exact (isStatisticallyBounded_of_isBounded_range hy).congr_density_one hyx

/-- Every statistically Cauchy sequence in a seminormed abelian group is statistically bounded. -/
theorem IsStatisticallyCauchy.isStatisticallyBounded {x : ℕ → E}
    (hx : IsStatisticallyCauchy x) : IsStatisticallyBounded x := by
  obtain ⟨N, hN⟩ := isStatisticallyCauchy_iff.mp hx 1 one_pos
  rw [isStatisticallyBounded_iff_exists_norm_le_density_one]
  refine ⟨‖x N‖ + 1, HasAsymptoticDensity.mono_one (fun k hk ↦ ?_) hN⟩
  rw [Set.mem_ofPred_eq] at hk ⊢
  rw [dist_eq_norm] at hk
  have htri : ‖x k‖ ≤ ‖x k - x N‖ + ‖x N‖ := norm_le_norm_sub_add (x k) (x N)
  linarith

/-- Every statistically convergent sequence in a seminormed abelian group is statistically
bounded. -/
theorem IsStatisticallyConvergentTo.isStatisticallyBounded {x : ℕ → E} {a : E}
    (hx : IsStatisticallyConvergentTo x a) : IsStatisticallyBounded x :=
  hx.isStatisticallyCauchy.isStatisticallyBounded

/-- Every constant sequence in a seminormed abelian group is statistically bounded. -/
@[simp]
theorem isStatisticallyBounded_const (c : E) : IsStatisticallyBounded (fun _ : ℕ ↦ c) :=
  (isStatisticallyConvergentTo_const c).isStatisticallyBounded

/-- The zero sequence in a seminormed abelian group is statistically bounded. -/
@[simp]
theorem isStatisticallyBounded_zero : IsStatisticallyBounded (0 : ℕ → E) :=
  isStatisticallyBounded_const 0

/-- Statistical boundedness is closed under pointwise addition. -/
theorem IsStatisticallyBounded.add {x y : ℕ → E}
    (hx : IsStatisticallyBounded x) (hy : IsStatisticallyBounded y) :
    IsStatisticallyBounded (fun k ↦ x k + y k) := by
  rw [isStatisticallyBounded_iff_exists_norm_le_density_one] at hx hy ⊢
  obtain ⟨M₁, hM₁⟩ := hx
  obtain ⟨M₂, hM₂⟩ := hy
  refine ⟨M₁ + M₂, HasAsymptoticDensity.mono_one (fun k hk ↦ ?_)
    (HasAsymptoticDensity.inter_one hM₁ hM₂)⟩
  rcases hk with ⟨hk₁, hk₂⟩
  rw [Set.mem_ofPred_eq] at hk₁ hk₂ ⊢
  exact (norm_add_le (x k) (y k)).trans (add_le_add hk₁ hk₂)

/-- Statistical boundedness is closed under pointwise negation. -/
theorem IsStatisticallyBounded.neg {x : ℕ → E} (hx : IsStatisticallyBounded x) :
    IsStatisticallyBounded (fun k ↦ -x k) := by
  rw [isStatisticallyBounded_iff_exists_norm_le_density_one] at hx ⊢
  obtain ⟨M, hM⟩ := hx
  refine ⟨M, ?_⟩
  simpa only [norm_neg] using hM

/-- Statistical boundedness is closed under pointwise subtraction. -/
theorem IsStatisticallyBounded.sub {x y : ℕ → E}
    (hx : IsStatisticallyBounded x) (hy : IsStatisticallyBounded y) :
    IsStatisticallyBounded (fun k ↦ x k - y k) := by
  simpa only [sub_eq_add_neg] using hx.add hy.neg

end StatisticallyBounded

section StatisticallyBoundedModule

/-- Statistical boundedness is closed under bounded scalar multiplication by a constant scalar. -/
theorem IsStatisticallyBounded.const_smul {𝕜 E : Type*} [SeminormedRing 𝕜]
    [SeminormedAddCommGroup E] [Module 𝕜 E] [IsBoundedSMul 𝕜 E] {x : ℕ → E}
    (hx : IsStatisticallyBounded x) (c : 𝕜) :
    IsStatisticallyBounded (fun k ↦ c • x k) := by
  rw [isStatisticallyBounded_iff_exists_norm_le_density_one] at hx ⊢
  obtain ⟨M, hM⟩ := hx
  refine ⟨‖c‖ * M, HasAsymptoticDensity.mono_one (fun k hk ↦ ?_) hM⟩
  rw [Set.mem_ofPred_eq] at hk ⊢
  exact (norm_smul_le c (x k)).trans (mul_le_mul_of_nonneg_left hk (norm_nonneg c))

/-- The `𝕜`-submodule of statistically bounded sequences in `ℕ → E`. -/
@[expose] def statisticallyBoundedSubmodule (𝕜 E : Type*) [SeminormedRing 𝕜]
    [SeminormedAddCommGroup E] [Module 𝕜 E] [IsBoundedSMul 𝕜 E] : Submodule 𝕜 (ℕ → E) where
  carrier := {x : ℕ → E | IsStatisticallyBounded x}
  zero_mem' := isStatisticallyBounded_zero
  add_mem' hx hy := hx.add hy
  smul_mem' c _ hx := hx.const_smul c

@[simp, grind =]
theorem mem_statisticallyBoundedSubmodule_iff {𝕜 E : Type*} [SeminormedRing 𝕜]
    [SeminormedAddCommGroup E] [Module 𝕜 E] [IsBoundedSMul 𝕜 E] {x : ℕ → E} :
    x ∈ statisticallyBoundedSubmodule 𝕜 E ↔ IsStatisticallyBounded x :=
  Iff.rfl

end StatisticallyBoundedModule

/-! ### Normed-space operations on statistical convergence -/

section NormedOperations

private lemma comp_isStatisticallyConvergentTo {X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] (f : X → Y) {x : ℕ → X} {a : X}
    (hf : ContinuousAt f a) (hx : IsStatisticallyConvergentTo x a) :
    IsStatisticallyConvergentTo (fun k ↦ f (x k)) (f a) := by
  rw [isStatisticallyConvergentTo_iff] at hx ⊢
  intro ε hε
  obtain ⟨δ, hδ, hmap⟩ := Metric.continuousAt_iff.mp hf ε hε
  exact HasAsymptoticDensity.mono_one (fun _ hk ↦ hmap hk) (hx δ hδ)

section GroupAndNorm

variable {E : Type*} [SeminormedAddCommGroup E]

/-- Pointwise addition preserves statistical convergence in any seminormed abelian group. -/
theorem IsStatisticallyConvergentTo.add {x y : ℕ → E} {a b : E}
    (hx : IsStatisticallyConvergentTo x a) (hy : IsStatisticallyConvergentTo y b) :
    IsStatisticallyConvergentTo (fun k ↦ x k + y k) (a + b) := by
  rw [isStatisticallyConvergentTo_iff] at hx hy ⊢
  intro ε hε
  have hS := HasAsymptoticDensity.inter_one
    (hx (ε / 2) (half_pos hε)) (hy (ε / 2) (half_pos hε))
  refine HasAsymptoticDensity.mono_one (fun k hk ↦ ?_) hS
  rcases hk with ⟨hkx, hky⟩
  rw [Set.mem_ofPred_eq] at hkx hky ⊢
  calc dist (x k + y k) (a + b)
      ≤ dist (x k) a + dist (y k) b := dist_add_add_le (x k) (y k) a b
    _ < ε / 2 + ε / 2 := add_lt_add hkx hky
    _ = ε := add_halves ε

/-- Pointwise negation preserves statistical convergence in any seminormed abelian group. -/
theorem IsStatisticallyConvergentTo.neg {x : ℕ → E} {a : E}
    (hx : IsStatisticallyConvergentTo x a) :
    IsStatisticallyConvergentTo (fun k ↦ -x k) (-a) :=
  comp_isStatisticallyConvergentTo (fun u : E ↦ -u) continuous_neg.continuousAt hx

/-- Pointwise subtraction preserves statistical convergence in any seminormed abelian group. -/
theorem IsStatisticallyConvergentTo.sub {x y : ℕ → E} {a b : E}
    (hx : IsStatisticallyConvergentTo x a) (hy : IsStatisticallyConvergentTo y b) :
    IsStatisticallyConvergentTo (fun k ↦ x k - y k) (a - b) := by
  simpa only [sub_eq_add_neg] using hx.add hy.neg

/-- Taking norms preserves statistical convergence in any seminormed abelian group. -/
theorem IsStatisticallyConvergentTo.norm {x : ℕ → E} {a : E}
    (hx : IsStatisticallyConvergentTo x a) :
    IsStatisticallyConvergentTo (fun k ↦ ‖x k‖) ‖a‖ :=
  comp_isStatisticallyConvergentTo (fun u : E ↦ ‖u‖) continuous_norm.continuousAt hx

/-- A sequence `x` in a seminormed abelian group statistically converges to `a` if and only if
`fun k ↦ x k - a` statistically converges to `0`. -/
theorem isStatisticallyConvergentTo_iff_sub_zero {x : ℕ → E} {a : E} :
    IsStatisticallyConvergentTo x a ↔ IsStatisticallyConvergentTo (fun k ↦ x k - a) 0 := by
  simp only [isStatisticallyConvergentTo_iff, dist_eq_norm, sub_zero]

end GroupAndNorm

/-- Constant bounded scalar multiplication preserves statistical convergence. -/
theorem IsStatisticallyConvergentTo.const_smul {𝕜 E : Type*} [SeminormedRing 𝕜]
    [SeminormedAddCommGroup E] [Module 𝕜 E] [IsBoundedSMul 𝕜 E] {x : ℕ → E} {a : E}
    (hx : IsStatisticallyConvergentTo x a) (c : 𝕜) :
    IsStatisticallyConvergentTo (fun k ↦ c • x k) (c • a) :=
  comp_isStatisticallyConvergentTo (fun u : E ↦ c • u) (continuous_const_smul c).continuousAt hx

/-- Joint scalar multiplication preserves statistical convergence in any seminormed space over a
normed field. -/
theorem IsStatisticallyConvergentTo.smul {𝕜 E : Type*} [NormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] {c : ℕ → 𝕜} {x : ℕ → E} {c₀ : 𝕜} {x₀ : E}
    (hc : IsStatisticallyConvergentTo c c₀) (hx : IsStatisticallyConvergentTo x x₀) :
    IsStatisticallyConvergentTo (fun k ↦ c k • x k) (c₀ • x₀) := by
  obtain ⟨M, hMpos, hM⟩ := isStatisticallyBounded_iff_density_one_le.mp hx.isStatisticallyBounded
  rw [isStatisticallyConvergentTo_iff] at hc hx ⊢
  intro ε hε
  have hCpos : 0 < ‖c₀‖ + 1 := by positivity
  have h1 := hc (ε / (2 * M)) (by positivity)
  have h2 := hx (ε / (2 * (‖c₀‖ + 1))) (by positivity)
  have hS := HasAsymptoticDensity.inter_one (HasAsymptoticDensity.inter_one hM h1) h2
  refine HasAsymptoticDensity.mono_one (fun k hk ↦ ?_) hS
  rcases hk with ⟨⟨hkM, hkc⟩, hkx⟩
  rw [Set.mem_ofPred_eq] at hkM hkc hkx ⊢
  rw [dist_eq_norm] at hkc hkx ⊢
  have hdecomp : c k • x k - c₀ • x₀ = (c k - c₀) • x k + c₀ • (x k - x₀) := by
    rw [sub_smul, smul_sub, sub_add_sub_cancel]
  have hterm1 : ‖(c k - c₀) • x k‖ < ε / 2 := by
    calc ‖(c k - c₀) • x k‖
        ≤ ‖c k - c₀‖ * ‖x k‖ := norm_smul_le _ _
      _ ≤ ‖c k - c₀‖ * M := mul_le_mul_of_nonneg_left hkM (norm_nonneg _)
      _ < (ε / (2 * M)) * M := mul_lt_mul_of_pos_right hkc hMpos
      _ = ε / 2 := by field_simp
  have hterm2 : ‖c₀ • (x k - x₀)‖ < ε / 2 := by
    calc ‖c₀ • (x k - x₀)‖
        ≤ ‖c₀‖ * ‖x k - x₀‖ := norm_smul_le _ _
      _ ≤ (‖c₀‖ + 1) * ‖x k - x₀‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ < (‖c₀‖ + 1) * (ε / (2 * (‖c₀‖ + 1))) := mul_lt_mul_of_pos_left hkx hCpos
      _ = ε / 2 := by field_simp
  rw [hdecomp]
  calc ‖(c k - c₀) • x k + c₀ • (x k - x₀)‖
      ≤ ‖(c k - c₀) • x k‖ + ‖c₀ • (x k - x₀)‖ := norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add hterm1 hterm2
    _ = ε := add_halves ε

/-- Composition on the left with a continuous linear map preserves statistical convergence. -/
theorem IsStatisticallyConvergentTo.continuousLinearMap_comp {𝕜 E F : Type*} [Semiring 𝕜]
    [SeminormedAddCommGroup E] [SeminormedAddCommGroup F] [Module 𝕜 E] [Module 𝕜 F]
    (T : E →L[𝕜] F) {x : ℕ → E} {a : E} (hx : IsStatisticallyConvergentTo x a) :
    IsStatisticallyConvergentTo (T ∘ x) (T a) :=
  comp_isStatisticallyConvergentTo T T.continuous.continuousAt hx

end NormedOperations

/-! ### Concrete separating witnesses -/

section SeparatingWitnesses

/-- `PaperLib.Filter.squareIndicatorSeq` is statistically bounded in `ℝ`. -/
theorem isStatisticallyBounded_squareIndicatorSeq :
    IsStatisticallyBounded squareIndicatorSeq :=
  isStatisticallyConvergentTo_squareIndicatorSeq_zero.isStatisticallyBounded

/-- `PaperLib.Filter.squareIndicatorSeq` does not have bounded range in `ℝ`, separating
statistical boundedness from ordinary boundedness. -/
theorem not_isBounded_range_squareIndicatorSeq :
    ¬ Bornology.IsBounded (Set.range squareIndicatorSeq) := by
  intro hb
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hb
  obtain ⟨m, hm⟩ := exists_nat_gt (max C 1)
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := (le_max_right C 1).trans hm.le
  have hmsq : (m : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
  have hle : ‖squareIndicatorSeq (m ^ 2)‖ ≤ C := hC _ ⟨m ^ 2, rfl⟩
  rw [squareIndicatorSeq_sq, Real.norm_of_nonneg (by positivity)] at hle
  linarith [le_max_left C 1]

/-- Lacunary dyadic oscillation sequence taking value `y` on the odd-exponent dyadic blocks
`[2 ^ (2 * m), 2 ^ (2 * m + 1))` and `0` elsewhere. -/
@[expose] noncomputable def dyadicOscillationSeq {E : Type*} [Zero E] (y : E) (k : ℕ) : E := by
  classical exact if ∃ m : ℕ, 2 ^ (2 * m) ≤ k ∧ k < 2 ^ (2 * m + 1) then y else 0

/-- Definitional unfolding of `PaperLib.Filter.dyadicOscillationSeq`. -/
lemma dyadicOscillationSeq_def {E : Type*} [Zero E] (y : E) (k : ℕ) :
    dyadicOscillationSeq y k =
      by classical exact if ∃ m : ℕ, 2 ^ (2 * m) ≤ k ∧ k < 2 ^ (2 * m + 1) then y else 0 :=
  rfl

@[simp, grind =]
theorem dyadicOscillationSeq_zero_left {E : Type*} [Zero E] (k : ℕ) :
    dyadicOscillationSeq (0 : E) k = 0 := by
  rw [dyadicOscillationSeq_def]
  split_ifs <;> rfl

@[simp, grind =]
theorem dyadicOscillationSeq_zero_right {E : Type*} [Zero E] (y : E) :
    dyadicOscillationSeq y 0 = 0 := by
  rw [dyadicOscillationSeq_def]
  split_ifs with h
  · obtain ⟨m, hm, _⟩ := h
    exact absurd hm (not_le_of_gt (Nat.two_pow_pos (2 * m)))
  · rfl

private def dyadicOddSet : Set ℕ :=
  {k : ℕ | ∃ m : ℕ, 2 ^ (2 * m) ≤ k ∧ k < 2 ^ (2 * m + 1)}

private lemma not_hasAsymptoticDensity_dyadicOddSet_zero :
    ¬ HasAsymptoticDensity dyadicOddSet 0 := by
  classical
  intro h0
  have hmono : StrictMono (fun m : ℕ ↦ 2 ^ (2 * m + 1)) :=
    fun _ _ hab ↦ Nat.pow_lt_pow_right (by omega) (by omega)
  have hlim := (hasAsymptoticDensity_iff.mp h0).comp hmono.tendsto_atTop
  have hge : ∀ m : ℕ, (1 / 2 : ℝ) ≤
      natInitialDensity dyadicOddSet (2 ^ (2 * m + 1)) := fun m ↦ by
    have hsub : Finset.Ico (2 ^ (2 * m)) (2 ^ (2 * m + 1)) ⊆
        (Finset.range (2 ^ (2 * m + 1))).filter (· ∈ dyadicOddSet) := fun k hk ↦ by
      rw [Finset.mem_Ico] at hk
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk.2, ⟨m, hk.1, hk.2⟩⟩
    have hcard : 2 ^ (2 * m) ≤
        natInitialCount dyadicOddSet (2 ^ (2 * m + 1)) := by
      rw [natInitialCount_eq_card_filter]
      have hc := Finset.card_le_card hsub
      rw [Nat.card_Ico, show 2 ^ (2 * m + 1) - 2 ^ (2 * m) = 2 ^ (2 * m) by
        rw [pow_succ]; omega] at hc
      exact hc
    have hpos : (0 : ℝ) < ((2 ^ (2 * m + 1) : ℕ) : ℝ) := by positivity
    rw [natInitialDensity_def, le_div_iff₀ hpos]
    have hcast1 : ((2 ^ (2 * m) : ℕ) : ℝ) ≤
        (natInitialCount dyadicOddSet (2 ^ (2 * m + 1)) : ℝ) :=
      Nat.cast_le.mpr hcard
    have hcast2 : ((2 ^ (2 * m + 1) : ℕ) : ℝ) = 2 * ((2 ^ (2 * m) : ℕ) : ℝ) := by
      exact_mod_cast (by rw [pow_succ]; ring : 2 ^ (2 * m + 1) = 2 * 2 ^ (2 * m))
    linarith
  have hle0 : (1 / 2 : ℝ) ≤ 0 := ge_of_tendsto' hlim hge
  linarith

private lemma not_hasAsymptoticDensity_dyadicOddSet_compl_zero :
    ¬ HasAsymptoticDensity dyadicOddSetᶜ 0 := by
  classical
  intro h0
  have hmono : StrictMono (fun m : ℕ ↦ 2 ^ (2 * m + 2)) :=
    fun _ _ hab ↦ Nat.pow_lt_pow_right (by omega) (by omega)
  have hlim := (hasAsymptoticDensity_iff.mp h0).comp hmono.tendsto_atTop
  have hge : ∀ m : ℕ, (1 / 2 : ℝ) ≤
      natInitialDensity dyadicOddSetᶜ (2 ^ (2 * m + 2)) := fun m ↦ by
    have hsub : Finset.Ico (2 ^ (2 * m + 1)) (2 ^ (2 * m + 2)) ⊆
        (Finset.range (2 ^ (2 * m + 2))).filter (· ∈ dyadicOddSetᶜ) := fun k hk ↦ by
      rw [Finset.mem_Ico] at hk
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk.2, fun ⟨j, hj1, hj2⟩ ↦ ?_⟩
      rcases le_or_gt j m with hjm | hmj
      · have hpow : 2 ^ (2 * j + 1) ≤ 2 ^ (2 * m + 1) :=
          Nat.pow_le_pow_right (by omega) (by omega)
        omega
      · have hpow : 2 ^ (2 * m + 2) ≤ 2 ^ (2 * j) :=
          Nat.pow_le_pow_right (by omega) (by omega)
        omega
    have hcard : 2 ^ (2 * m + 1) ≤
        natInitialCount dyadicOddSetᶜ (2 ^ (2 * m + 2)) := by
      rw [natInitialCount_eq_card_filter]
      have hc := Finset.card_le_card hsub
      rw [Nat.card_Ico, show 2 ^ (2 * m + 2) - 2 ^ (2 * m + 1) = 2 ^ (2 * m + 1) by
        rw [show 2 * m + 2 = (2 * m + 1) + 1 by omega, pow_succ]; omega] at hc
      exact hc
    have hpos : (0 : ℝ) < ((2 ^ (2 * m + 2) : ℕ) : ℝ) := by positivity
    rw [natInitialDensity_def, le_div_iff₀ hpos]
    have hcast1 : ((2 ^ (2 * m + 1) : ℕ) : ℝ) ≤
        (natInitialCount dyadicOddSetᶜ (2 ^ (2 * m + 2)) : ℝ) :=
      Nat.cast_le.mpr hcard
    have hcast2 : ((2 ^ (2 * m + 2) : ℕ) : ℝ) = 2 * ((2 ^ (2 * m + 1) : ℕ) : ℝ) := by
      exact_mod_cast (by
        rw [show 2 * m + 2 = (2 * m + 1) + 1 by omega, pow_succ]
        ring : 2 ^ (2 * m + 2) = 2 * 2 ^ (2 * m + 1))
    linarith
  have hle0 : (1 / 2 : ℝ) ≤ 0 := ge_of_tendsto' hlim hge
  linarith

/-- For every `y` in a seminormed abelian group, `PaperLib.Filter.dyadicOscillationSeq y` has
bounded range. -/
theorem isBounded_range_dyadicOscillationSeq {E : Type*} [SeminormedAddCommGroup E] (y : E) :
    Bornology.IsBounded (Set.range (dyadicOscillationSeq y)) := by
  refine isBounded_iff_forall_norm_le.mpr ⟨‖y‖, ?_⟩
  rintro _ ⟨k, rfl⟩
  rw [dyadicOscillationSeq_def]
  split_ifs
  · exact le_rfl
  · simp

/-- For every `y` in a seminormed abelian group, `PaperLib.Filter.dyadicOscillationSeq y` is
statistically bounded. -/
theorem isStatisticallyBounded_dyadicOscillationSeq {E : Type*} [SeminormedAddCommGroup E]
    (y : E) : IsStatisticallyBounded (dyadicOscillationSeq y) :=
  isStatisticallyBounded_of_isBounded_range (isBounded_range_dyadicOscillationSeq y)

/-- For any nonzero `y` in a normed abelian group, `PaperLib.Filter.dyadicOscillationSeq y` is
not statistically Cauchy, separating statistical boundedness (and ordinary boundedness) from
statistical Cauchyness. -/
theorem not_isStatisticallyCauchy_dyadicOscillationSeq {E : Type*} [NormedAddCommGroup E]
    {y : E} (hy : y ≠ 0) : ¬ IsStatisticallyCauchy (dyadicOscillationSeq y) := by
  classical
  intro hx
  have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
  obtain ⟨N, hN⟩ := isStatisticallyCauchy_iff.mp hx (‖y‖ / 2) (half_pos hy_pos)
  by_cases hNO : N ∈ dyadicOddSet
  · have hxN : dyadicOscillationSeq y N = y := by
      rw [dyadicOscillationSeq_def, ite_eq_left_iff]
      exact fun hnot ↦ absurd hNO hnot
    have hsub : {k : ℕ | dist (dyadicOscillationSeq y k) (dyadicOscillationSeq y N) < ‖y‖ / 2} ⊆
        dyadicOddSet := fun k hk ↦ by
      rw [Set.mem_ofPred_eq, hxN] at hk
      by_contra hkO
      have hxk : dyadicOscillationSeq y k = 0 := by
        rw [dyadicOscillationSeq_def, ite_eq_right_iff]
        exact fun hmem ↦ absurd hmem hkO
      rw [hxk, dist_zero_left] at hk
      linarith
    have hO1 := HasAsymptoticDensity.mono_one hsub hN
    exact not_hasAsymptoticDensity_dyadicOddSet_compl_zero
      (by simpa only [sub_self] using hO1.compl)
  · have hxN : dyadicOscillationSeq y N = 0 := by
      rw [dyadicOscillationSeq_def, ite_eq_right_iff]
      exact fun hmem ↦ absurd hmem hNO
    have hsub : {k : ℕ | dist (dyadicOscillationSeq y k) (dyadicOscillationSeq y N) < ‖y‖ / 2} ⊆
        dyadicOddSetᶜ := fun k hk hkO ↦ by
      rw [Set.mem_ofPred_eq, hxN] at hk
      have hxk : dyadicOscillationSeq y k = y := by
        rw [dyadicOscillationSeq_def, ite_eq_left_iff]
        exact fun hnot ↦ absurd hkO hnot
      rw [hxk, dist_zero_right] at hk
      linarith
    have hOc1 := HasAsymptoticDensity.mono_one hsub hN
    exact not_hasAsymptoticDensity_dyadicOddSet_zero
      (by simpa only [compl_compl, sub_self] using hOc1.compl)

/-- For any nonzero `y` in a normed abelian group, `PaperLib.Filter.dyadicOscillationSeq y` does
not converge statistically to any element `z : E`. -/
theorem not_exists_isStatisticallyConvergentTo_dyadicOscillationSeq {E : Type*}
    [NormedAddCommGroup E] {y : E} (hy : y ≠ 0) :
    ¬ ∃ z : E, IsStatisticallyConvergentTo (dyadicOscillationSeq y) z :=
  fun ⟨_, hz⟩ ↦ not_isStatisticallyCauchy_dyadicOscillationSeq hy hz.isStatisticallyCauchy

end SeparatingWitnesses

end PaperLib.Filter
