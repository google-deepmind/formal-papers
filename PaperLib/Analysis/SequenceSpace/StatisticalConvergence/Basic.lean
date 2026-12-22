module

public import PaperLib.Dynamics.LinearDynamics.UpperDensity.Basic
public import PaperLib.Probability.Exchangeability.AsymptoticDensity

import PaperLib.Combinatorics.Additive.ProgressionDensity
import PaperLib.NumberTheory.LSeries.LambertSeries.Basic
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Classical 1D Statistical Convergence, Fast–Fridy Decomposition, and Beatty Exact-Density Sets

This module develops classical one-dimensional statistical convergence and statistical Cauchyness
in pseudo-metric and metric spaces, establishes the Fast–Fridy diagonalization and
convergence-decomposition theorem, constructs the unbounded square-spike witness separating
statistical convergence from ordinary convergence, and proves exact prefix counts, exact
asymptotic natural densities, and disjoint splitting for Beatty/Sturmian sets, all under standard
Lean axioms.

## Main definitions

* `PaperLib.Filter.IsStatisticallyConvergentTo`, `PaperLib.Filter.IsStatisticallyCauchy`:
  statistical convergence and statistical Cauchyness of sequences in pseudo-metric spaces via
  asymptotic natural density `1`.
* `PaperLib.Filter.squareIndicatorSeq`: unbounded real witness taking value `k` on squares and `0`
  elsewhere.
* `PaperLib.ProbabilityTheory.beattySet`: Beatty/Sturmian jump set
  `{m : ℕ | 1 ≤ m ∧ ⌊m * p⌋ > ⌊(m - 1) * p⌋}` for slope `p : ℝ`.

## Main results

* `PaperLib.ProbabilityTheory.HasAsymptoticDensity.mono_one`,
  `PaperLib.ProbabilityTheory.HasAsymptoticDensity.inter_one`,
  `PaperLib.ProbabilityTheory.HasAsymptoticDensity.biInter_one`: monotonicity and
  finite-intersection permanence of asymptotic natural density `1`.
* `PaperLib.Filter.isStatisticallyConvergentTo_iff_tendsto_prefixCardIcc`,
  `PaperLib.Filter.isStatisticallyConvergentTo_iff_compl_zero`,
  `PaperLib.Filter.isStatisticallyConvergentTo_iff_compl_lt_zero`,
  `PaperLib.Filter.isStatisticallyConvergentTo_iff_tendsto_card_filter_Icc_lt`,
  `PaperLib.Filter.isStatisticallyCauchy_iff_pos`,
  `PaperLib.Filter.isStatisticallyConvergentTo_const`,
  `PaperLib.Filter.Tendsto.isStatisticallyConvergentTo`,
  `PaperLib.Filter.IsStatisticallyConvergentTo.dist_eq_zero`,
  `PaperLib.Filter.IsStatisticallyConvergentTo.unique`,
  `PaperLib.Filter.IsStatisticallyConvergentTo.isStatisticallyCauchy`: core 1D statistical
  convergence API.
* `PaperLib.Filter.IsStatisticallyConvergentTo.exists_density_one_tendsto`,
  `PaperLib.Filter.isStatisticallyConvergentTo_iff_exists_density_one_tendsto`,
  `PaperLib.Filter.IsStatisticallyConvergentTo.exists_tendsto_eq_density_one`,
  `PaperLib.Filter.exists_tendsto_eq_density_one_imp`,
  `PaperLib.Filter.isStatisticallyConvergentTo_iff_exists_tendsto_eq_density_one`: the Fast–Fridy
  diagonalization and decomposition theorem.
* `PaperLib.Filter.isStatisticallyConvergentTo_squareIndicatorSeq_zero`,
  `PaperLib.Filter.not_tendsto_squareIndicatorSeq`,
  `PaperLib.Filter.not_exists_tendsto_squareIndicatorSeq`: concrete real witness converging
  statistically to `0` without converging ordinarily.
* `PaperLib.ProbabilityTheory.prefixCardIcc_beattySet`,
  `PaperLib.ProbabilityTheory.hasAsymptoticDensity_beattySet`,
  `PaperLib.ProbabilityTheory.beattySet_subset_mul_two`,
  `PaperLib.ProbabilityTheory.hasAsymptoticDensity_beattyDiff`,
  `PaperLib.ProbabilityTheory.disjoint_beattySet_beattyDiff`: exact prefix counts, exact
  densities, and disjoint splitting of Beatty/Sturmian difference sets.

## References

* H. Fast, *Sur la convergence statistique*, Colloq. Math. **2** (1951), 241–244,
  `doi:10.4064/cm-2-3-4-241-244`.
* J. A. Fridy, *On statistical convergence*, Analysis **5** (1985), no. 4, 301–313,
  `doi:10.1524/anly.1985.5.4.301`.
* R. C. Buck, *Generalized asymptotic density*, Amer. J. Math. **75** (1953), no. 2, 335–346,
  `doi:10.2307/2372456`.
* H. I. Miller, *A measure theoretical subsequence characterization of statistical convergence*,
  Trans. Amer. Math. Soc. **347** (1995), no. 5, 1811–1819,
  `doi:10.1090/s0002-9947-1995-1260176-6`.
* Rasoul Abazari, *Statistical convergence in g-metric spaces*, arXiv:2103.05527 (2021) (source
  licensed under CC BY 4.0).
-/

public section

namespace PaperLib.ProbabilityTheory

open _root_.ProbabilityTheory Filter Set

/-! ### Asymptotic density `1` permanence -/

/-- Monotonicity of asymptotic natural density `1`: any superset `B ⊇ A` of a density-`1` set
`A ⊆ ℕ` also has asymptotic natural density `1`. -/
theorem HasAsymptoticDensity.mono_one {A B : Set ℕ} (hsub : A ⊆ B)
    (hA : HasAsymptoticDensity A 1) : HasAsymptoticDensity B 1 := by
  have hAc : HasAsymptoticDensity Aᶜ 0 := by simpa only [sub_self] using hA.compl
  have hBc : HasAsymptoticDensity Bᶜ 0 :=
    PaperLib.ProbabilityTheory.HasAsymptoticDensity.mono_zero (Set.compl_subset_compl.mpr hsub) hAc
  simpa only [compl_compl, sub_zero] using hBc.compl

/-- Finite intersection permanence: if `A, B ⊆ ℕ` both have asymptotic natural density `1`, then
`A ∩ B` also has asymptotic natural density `1`. -/
theorem HasAsymptoticDensity.inter_one {A B : Set ℕ} (hA : HasAsymptoticDensity A 1)
    (hB : HasAsymptoticDensity B 1) : HasAsymptoticDensity (A ∩ B) 1 := by
  have hAc : HasAsymptoticDensity Aᶜ 0 := by simpa only [sub_self] using hA.compl
  have hBc : HasAsymptoticDensity Bᶜ 0 := by simpa only [sub_self] using hB.compl
  have hU : HasAsymptoticDensity (A ∩ B)ᶜ 0 := by
    rw [Set.compl_inter]
    exact PaperLib.ProbabilityTheory.HasAsymptoticDensity.union_zero hAc hBc
  simpa only [compl_compl, sub_zero] using hU.compl

/-- Finite indexed intersection permanence: a finite intersection of sets of asymptotic natural
density `1` has asymptotic natural density `1`. -/
theorem HasAsymptoticDensity.biInter_one {ι : Type*} (s : Finset ι) {B : ι → Set ℕ}
    (h : ∀ i ∈ s, HasAsymptoticDensity (B i) 1) :
    HasAsymptoticDensity (⋂ i ∈ s, B i) 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasAsymptoticDensity_univ
  | insert a s ha ih =>
    have hcons : (⋂ i ∈ insert a s, B i) = B a ∩ ⋂ i ∈ s, B i := by ext k; simp
    rw [hcons]
    exact HasAsymptoticDensity.inter_one (h a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

end PaperLib.ProbabilityTheory

namespace PaperLib.Filter

open _root_.Filter Set
open _root_.ProbabilityTheory
open PaperLib.ProbabilityTheory
open scoped Topology symmDiff

/-! ### 1D Statistical Convergence and Statistical Cauchyness -/

section PseudoMetric

variable {X : Type*} [PseudoMetricSpace X]

/-- A sequence `x : ℕ → X` in a pseudo-metric space is *statistically convergent* to `a : X` if
for every `ε > 0`, the set `{k : ℕ | dist (x k) a < ε}` has asymptotic natural density `1`. -/
@[expose] def IsStatisticallyConvergentTo (x : ℕ → X) (a : X) : Prop :=
  ∀ ε > 0, HasAsymptoticDensity {k : ℕ | dist (x k) a < ε} 1

/-- Definitional unfolding of `PaperLib.Filter.IsStatisticallyConvergentTo`. -/
lemma isStatisticallyConvergentTo_def (x : ℕ → X) (a : X) :
    IsStatisticallyConvergentTo x a =
      ∀ ε > 0, HasAsymptoticDensity {k : ℕ | dist (x k) a < ε} 1 :=
  rfl

/-- Characterization of `PaperLib.Filter.IsStatisticallyConvergentTo`. -/
@[grind =]
lemma isStatisticallyConvergentTo_iff {x : ℕ → X} {a : X} :
    IsStatisticallyConvergentTo x a ↔
      ∀ ε > 0, HasAsymptoticDensity {k : ℕ | dist (x k) a < ε} 1 :=
  Iff.rfl

/-- A sequence `x : ℕ → X` in a pseudo-metric space is *statistically Cauchy* if for every
`ε > 0`, there exists an anchor index `N : ℕ` such that `{k : ℕ | dist (x k) (x N) < ε}` has
asymptotic natural density `1`. -/
@[expose] def IsStatisticallyCauchy (x : ℕ → X) : Prop :=
  ∀ ε > 0, ∃ N : ℕ, HasAsymptoticDensity {k : ℕ | dist (x k) (x N) < ε} 1

/-- Definitional unfolding of `PaperLib.Filter.IsStatisticallyCauchy`. -/
lemma isStatisticallyCauchy_def (x : ℕ → X) :
    IsStatisticallyCauchy x =
      ∀ ε > 0, ∃ N : ℕ, HasAsymptoticDensity {k : ℕ | dist (x k) (x N) < ε} 1 :=
  rfl

/-- Characterization of `PaperLib.Filter.IsStatisticallyCauchy`. -/
@[grind =]
lemma isStatisticallyCauchy_iff {x : ℕ → X} :
    IsStatisticallyCauchy x ↔
      ∀ ε > 0, ∃ N : ℕ, HasAsymptoticDensity {k : ℕ | dist (x k) (x N) < ε} 1 :=
  Iff.rfl

/-- Characterization of statistical convergence via one-based prefix ratios
`Dynamics.prefixCardIcc`. -/
theorem isStatisticallyConvergentTo_iff_tendsto_prefixCardIcc {x : ℕ → X} {a : X} :
    IsStatisticallyConvergentTo x a ↔
      ∀ ε > 0, Tendsto
        (fun N : ℕ ↦ (Dynamics.prefixCardIcc {k : ℕ | dist (x k) a < ε} N : ℝ) / (N : ℝ))
        atTop (𝓝 1) := by
  simp only [isStatisticallyConvergentTo_iff, hasAsymptoticDensity_iff_tendsto_prefixCardIcc]

/-- Complementary zero-density characterization of statistical convergence: `x` statistically
converges to `a` if and only if `{k : ℕ | ε ≤ dist (x k) a}` has asymptotic natural density `0`
for every `ε > 0`. -/
theorem isStatisticallyConvergentTo_iff_compl_zero {x : ℕ → X} {a : X} :
    IsStatisticallyConvergentTo x a ↔
      ∀ ε > 0, HasAsymptoticDensity {k : ℕ | ε ≤ dist (x k) a} 0 := by
  rw [isStatisticallyConvergentTo_iff]
  refine forall₂_congr fun ε _ ↦ ?_
  have hcompl : ({k : ℕ | dist (x k) a < ε} : Set ℕ)ᶜ = {k : ℕ | ε ≤ dist (x k) a} := by
    ext k; simp [not_lt]
  constructor
  · intro h
    simpa only [hcompl, sub_self] using h.compl
  · intro h
    have hc := h.compl
    have hcompl2 : ({k : ℕ | ε ≤ dist (x k) a} : Set ℕ)ᶜ = {k : ℕ | dist (x k) a < ε} := by
      ext k; simp [not_le]
    simpa only [hcompl2, sub_zero] using hc

/-- Strict-threshold zero-density characterization of statistical convergence: `x` statistically
converges to `a` if and only if `{k : ℕ | ε < dist (x k) a}` has asymptotic natural density `0`
for every `ε > 0`. -/
theorem isStatisticallyConvergentTo_iff_compl_lt_zero {x : ℕ → X} {a : X} :
    IsStatisticallyConvergentTo x a ↔
      ∀ ε > 0, HasAsymptoticDensity {k : ℕ | ε < dist (x k) a} 0 := by
  rw [isStatisticallyConvergentTo_iff_compl_zero]
  refine ⟨fun h ε hε ↦ HasAsymptoticDensity.mono_zero (fun k hk ↦ ?_) (h ε hε),
    fun h ε hε ↦ HasAsymptoticDensity.mono_zero (fun k hk ↦ ?_) (h (ε / 2) (half_pos hε))⟩
  · rw [Set.mem_ofPred_eq] at hk ⊢
    exact le_of_lt hk
  · rw [Set.mem_ofPred_eq] at hk ⊢
    linarith

/-- One-based finite-interval characterization of statistical convergence: `x` statistically
converges to `a` if and only if
`((Finset.Icc 1 n).filter (fun k ↦ ε < dist (x k) a)).card / n → 0` as `n → ∞` for every
`ε > 0`. -/
theorem isStatisticallyConvergentTo_iff_tendsto_card_filter_Icc_lt {x : ℕ → X} {a : X} :
    IsStatisticallyConvergentTo x a ↔
      ∀ ε > 0, Tendsto (fun n : ℕ ↦
        (((Finset.Icc 1 n).filter (fun k ↦ ε < dist (x k) a)).card : ℝ) / (n : ℝ))
        atTop (𝓝 0) := by
  rw [isStatisticallyConvergentTo_iff_compl_lt_zero]
  refine forall₂_congr fun ε _ ↦ ?_
  rw [hasAsymptoticDensity_iff_tendsto_prefixCardIcc]
  refine tendsto_congr fun n ↦ ?_
  congr 2
  exact Dynamics.prefixCardIcc_eq_card_filter {k : ℕ | ε < dist (x k) a} n

/-- Positive-index characterization of `PaperLib.Filter.IsStatisticallyCauchy`: an anchor index `N`
with `1 ≤ N` can always be chosen. -/
theorem isStatisticallyCauchy_iff_pos {x : ℕ → X} :
    IsStatisticallyCauchy x ↔
      ∀ ε > 0, ∃ N : ℕ, 1 ≤ N ∧
        HasAsymptoticDensity {k : ℕ | dist (x k) (x N) < ε} 1 := by
  refine ⟨fun hx ε hε ↦ ?_, fun hx ε hε ↦ let ⟨N, _, hN⟩ := hx ε hε; ⟨N, hN⟩⟩
  obtain ⟨N₀, hN₀⟩ := hx (ε / 2) (half_pos hε)
  obtain ⟨N, hmem, hN_pos⟩ := (hN₀.infinite_of_pos one_pos).exists_gt 0
  refine ⟨N, hN_pos, HasAsymptoticDensity.mono_one (fun k hk ↦ ?_) hN₀⟩
  rw [Set.mem_ofPred_eq] at hk hmem ⊢
  calc dist (x k) (x N)
      ≤ dist (x k) (x N₀) + dist (x N₀) (x N) := dist_triangle _ _ _
    _ = dist (x k) (x N₀) + dist (x N) (x N₀) := by rw [dist_comm (x N₀) (x N)]
    _ < ε / 2 + ε / 2 := add_lt_add hk hmem
    _ = ε := add_halves ε

/-- Every constant sequence `k ↦ a` is statistically convergent to `a`. -/
@[simp]
theorem isStatisticallyConvergentTo_const (a : X) :
    IsStatisticallyConvergentTo (fun _ : ℕ ↦ a) a := by
  intro ε hε
  simpa only [dist_self, hε, Set.ofPred_true] using hasAsymptoticDensity_univ

/-- Ordinary convergence implies statistical convergence in any pseudo-metric space. -/
theorem Tendsto.isStatisticallyConvergentTo {x : ℕ → X} {a : X}
    (hx : Tendsto x atTop (𝓝 a)) : IsStatisticallyConvergentTo x a := by
  rw [isStatisticallyConvergentTo_iff_compl_zero]
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hx ε hε)
  refine ((Set.finite_Iio N).subset fun k hk ↦ ?_).hasAsymptoticDensity_zero
  rw [Set.mem_ofPred_eq] at hk
  rw [Set.mem_Iio]
  by_contra! hle
  exact not_lt_of_ge hk (hN k hle)

/-- Any two statistical limits `a, b` of the same sequence in a pseudo-metric space satisfy
`dist a b = 0`. -/
theorem IsStatisticallyConvergentTo.dist_eq_zero {x : ℕ → X} {a b : X}
    (ha : IsStatisticallyConvergentTo x a) (hb : IsStatisticallyConvergentTo x b) :
    dist a b = 0 := by
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) dist_nonneg
  have hinter : HasAsymptoticDensity
      ({k : ℕ | dist (x k) a < ε / 2} ∩ {k : ℕ | dist (x k) b < ε / 2}) 1 :=
    HasAsymptoticDensity.inter_one (ha (ε / 2) (half_pos hε)) (hb (ε / 2) (half_pos hε))
  obtain ⟨k, hka, hkb⟩ := (hinter.infinite_of_pos one_pos).nonempty
  rw [Set.mem_ofPred_eq] at hka hkb
  have hle : dist a b < ε := by
    calc dist a b
        ≤ dist a (x k) + dist (x k) b := dist_triangle _ _ _
      _ = dist (x k) a + dist (x k) b := by rw [dist_comm a (x k)]
      _ < ε / 2 + ε / 2 := add_lt_add hka hkb
      _ = ε := add_halves ε
  linarith

/-- Statistical convergence implies statistical Cauchyness in any pseudo-metric space. -/
theorem IsStatisticallyConvergentTo.isStatisticallyCauchy {x : ℕ → X} {a : X}
    (hx : IsStatisticallyConvergentTo x a) : IsStatisticallyCauchy x := by
  intro ε hε
  have hS := hx (ε / 2) (half_pos hε)
  obtain ⟨N, hN⟩ := (hS.infinite_of_pos one_pos).nonempty
  refine ⟨N, HasAsymptoticDensity.mono_one (fun k hk ↦ ?_) hS⟩
  rw [Set.mem_ofPred_eq] at hk hN ⊢
  calc dist (x k) (x N)
      ≤ dist (x k) a + dist a (x N) := dist_triangle _ _ _
    _ = dist (x k) a + dist (x N) a := by rw [dist_comm a (x N)]
    _ < ε / 2 + ε / 2 := add_lt_add hk hN
    _ = ε := add_halves ε

/-! ### Fast–Fridy diagonalization and decomposition -/

private lemma exists_mem_Ico_of_strictMono {v : ℕ → ℕ} (hv : StrictMono v) :
    ∀ {n : ℕ}, v 0 ≤ n → ∃ j : ℕ, v j ≤ n ∧ n < v (j + 1) := by
  intro n hn
  induction n with
  | zero =>
    have hv0 : v 0 = 0 := Nat.le_zero.mp hn
    exact ⟨0, hn, lt_of_eq_of_lt hv0.symm (hv (Nat.zero_lt_succ 0))⟩
  | succ n ih =>
    rcases eq_or_lt_of_le hn with heq | hlt
    · exact ⟨0, heq.le, lt_of_eq_of_lt heq.symm (hv (Nat.zero_lt_succ 0))⟩
    · obtain ⟨j, hj1, hj2⟩ := ih (Nat.lt_succ_iff.mp hlt)
      rcases lt_or_ge (n + 1) (v (j + 1)) with hlt' | hge'
      · exact ⟨j, le_trans hj1 (Nat.le_succ n), hlt'⟩
      · have heq : v (j + 1) = n + 1 := le_antisymm hge' hj2
        exact ⟨j + 1, hge', lt_of_eq_of_lt heq.symm (hv (Nat.lt_succ_self (j + 1)))⟩

/-- **Fast–Fridy Diagonalization**: if `x : ℕ → X` statistically converges to `a : X`, there
exists a subset `A : Set ℕ` of asymptotic natural density `1` along which `x k` converges to `a`
(`∀ ε > 0, ∃ M : ℕ, ∀ k ∈ A, M ≤ k → dist (x k) a < ε`). -/
theorem IsStatisticallyConvergentTo.exists_density_one_tendsto {x : ℕ → X} {a : X}
    (hx : IsStatisticallyConvergentTo x a) :
    ∃ A : Set ℕ, HasAsymptoticDensity A 1 ∧
      ∀ ε > 0, ∃ M : ℕ, ∀ k ∈ A, M ≤ k → dist (x k) a < ε := by
  let E : ℕ → Set ℕ := fun j ↦ {k : ℕ | 1 / ((j : ℝ) + 1) ≤ dist (x k) a}
  have hE_mono : ∀ {i j : ℕ}, i ≤ j → E i ⊆ E j := fun {i j} hij k hk ↦ by
    rw [Set.mem_ofPred_eq] at hk ⊢
    have hle : 1 / ((j : ℝ) + 1) ≤ 1 / ((i : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by gcongr)
    exact hle.trans hk
  have hE_zero : ∀ j : ℕ, HasAsymptoticDensity (E j) 0 :=
    fun j ↦ (isStatisticallyConvergentTo_iff_compl_zero.mp hx) (1 / ((j : ℝ) + 1)) (by positivity)
  have hex : ∀ j : ℕ, ∃ N₀ : ℕ,
      ∀ n ≥ N₀, natInitialDensity (E j) n < 1 / ((j : ℝ) + 1) := fun j ↦ by
    have ht := Metric.tendsto_nhds.mp (hasAsymptoticDensity_iff.mp (hE_zero j))
      (1 / ((j : ℝ) + 1)) (by positivity)
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp ht
    exact ⟨N₀, fun n hn ↦ by
      simpa [Real.dist_eq, abs_of_nonneg (natInitialDensity_nonneg _ _)]
        using hN₀ n hn⟩
  choose N₀ hN₀ using hex
  let v : ℕ → ℕ := fun j ↦
    Nat.rec (motive := fun _ ↦ ℕ) (N₀ 0) (fun m prev ↦ max (prev + 1) (N₀ (m + 1))) j
  have hv_strict : StrictMono v := strictMono_nat_of_lt_succ fun m ↦ by
    change v m < max (v m + 1) (N₀ (m + 1))
    exact Nat.lt_of_lt_of_le (Nat.lt_succ_self (v m)) (le_max_left _ _)
  have hv_ge : ∀ j : ℕ, N₀ j ≤ v j := fun j ↦ by
    cases j with
    | zero => exact le_rfl
    | succ m => exact le_max_right _ _
  have hv_bound : ∀ j n : ℕ, v j ≤ n →
      natInitialDensity (E j) n < 1 / ((j : ℝ) + 1) :=
    fun j n hn ↦ hN₀ j n ((hv_ge j).trans hn)
  let A : Set ℕ := Set.Iio (v 0) ∪ ⋃ j : ℕ, (Set.Ico (v j) (v (j + 1)) \ E j)
  refine ⟨A, ?_, ?_⟩
  · classical
    have hAc : HasAsymptoticDensity Aᶜ 0 := by
      rw [hasAsymptoticDensity_iff, Metric.tendsto_nhds]
      intro ε hε
      obtain ⟨J, hJ⟩ := exists_nat_one_div_lt hε
      rw [eventually_atTop]
      refine ⟨v J, fun n hn ↦ ?_⟩
      obtain ⟨j, hvjn, hnvj1⟩ :=
        exists_mem_Ico_of_strictMono hv_strict ((hv_strict.monotone (Nat.zero_le J)).trans hn)
      have hJj : J ≤ j :=
        Nat.lt_succ_iff.mp (hv_strict.lt_iff_lt.mp (lt_of_le_of_lt hn hnvj1))
      have hsub : Aᶜ ∩ Set.Iio n ⊆ E j ∩ Set.Iio n := fun k ⟨hkAc, hkn⟩ ↦ by
        refine ⟨?_, hkn⟩
        have hkv0 : v 0 ≤ k := not_lt.mp fun hlt ↦ hkAc (Or.inl hlt)
        obtain ⟨m, hvmk, hkvm1⟩ := exists_mem_Ico_of_strictMono hv_strict hkv0
        have hkmE : k ∈ E m := by
          by_contra hnot
          exact hkAc (Or.inr (Set.mem_iUnion.mpr ⟨m, ⟨hvmk, hkvm1⟩, hnot⟩))
        have hmj : m ≤ j := by
          have hvlt : v m < v (j + 1) := lt_trans (lt_of_le_of_lt hvmk hkn) hnvj1
          exact Nat.lt_succ_iff.mp (hv_strict.lt_iff_lt.mp hvlt)
        exact hE_mono hmj hkmE
      have hcard_le : natInitialCount Aᶜ n ≤ natInitialCount (E j) n := by
        rw [natInitialCount_def, natInitialCount_def]
        refine Finset.sum_le_sum fun k hk ↦ ?_
        rcases Classical.em (k ∈ Aᶜ) with hkA | hkA
        · have hkE : k ∈ E j := (hsub ⟨hkA, Finset.mem_range.mp hk⟩).1
          rw [Set.indicator_of_mem hkA, Set.indicator_of_mem hkE]
        · rw [Set.indicator_of_notMem hkA]
          exact Nat.zero_le _
      have hdens_le : natInitialDensity Aᶜ n ≤ natInitialDensity (E j) n :=
        div_le_div_of_nonneg_right (Nat.cast_le.mpr hcard_le) (Nat.cast_nonneg n)
      have hjJ_inv : 1 / ((j : ℝ) + 1) ≤ 1 / ((J : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by gcongr)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (natInitialDensity_nonneg _ _)]
      exact hdens_le.trans_lt ((hv_bound j n hvjn).trans (hjJ_inv.trans_lt hJ))
    simpa only [compl_compl, sub_zero] using hAc.compl
  · intro ε hε
    obtain ⟨J, hJ⟩ := exists_nat_one_div_lt hε
    refine ⟨v J, fun k hkA hkge ↦ ?_⟩
    rcases hkA with hlt | hmem
    · have hv0k : v 0 ≤ k := (hv_strict.monotone (Nat.zero_le J)).trans hkge
      exact absurd hlt (not_lt_of_ge hv0k)
    · obtain ⟨j, ⟨_, hkv⟩, hkEj⟩ := Set.mem_iUnion.mp hmem
      have hJj : J ≤ j :=
        Nat.lt_succ_iff.mp (hv_strict.lt_iff_lt.mp (lt_of_le_of_lt hkge hkv))
      rw [Set.mem_ofPred_eq, not_le] at hkEj
      have hjJ_inv : 1 / ((j : ℝ) + 1) ≤ 1 / ((J : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by gcongr)
      exact hkEj.trans (hjJ_inv.trans_lt hJ)

/-- Fast–Fridy equivalence (diagonal restriction): `x` statistically converges to `a` if and only
if there exists a density-`1` set `A ⊆ ℕ` along which `x k` converges to `a`. -/
theorem isStatisticallyConvergentTo_iff_exists_density_one_tendsto {x : ℕ → X} {a : X} :
    IsStatisticallyConvergentTo x a ↔
      ∃ A : Set ℕ, HasAsymptoticDensity A 1 ∧
        ∀ ε > 0, ∃ M : ℕ, ∀ k ∈ A, M ≤ k → dist (x k) a < ε := by
  refine ⟨IsStatisticallyConvergentTo.exists_density_one_tendsto, ?_⟩
  rintro ⟨A, hA, hlim⟩ ε hε
  obtain ⟨M, hM⟩ := hlim ε hε
  have hsub : A \ Set.Iio M ⊆ {k : ℕ | dist (x k) a < ε} := fun k ⟨hkA, hkM⟩ ↦
    hM k hkA (not_lt.mp hkM)
  have hfin : (A ∆ (A \ Set.Iio M)).Finite := by
    refine (Set.finite_Iio M).subset fun k hk ↦ ?_
    rcases hk with ⟨hkA, hnot⟩ | ⟨⟨hkA, _⟩, hnot⟩
    · by_contra hlt; exact hnot ⟨hkA, hlt⟩
    · exact absurd hkA hnot
  exact HasAsymptoticDensity.mono_one hsub (hA.congr_symmDiff hfin)

/-- **Fast–Fridy Decomposition**: if `x : ℕ → X` statistically converges to `a : X`, there exists
an ordinarily convergent sequence `y : ℕ → X` with `Tendsto y atTop (𝓝 a)` such that
`{k : ℕ | x k = y k}` has asymptotic natural density `1`. -/
theorem IsStatisticallyConvergentTo.exists_tendsto_eq_density_one {x : ℕ → X} {a : X}
    (hx : IsStatisticallyConvergentTo x a) :
    ∃ y : ℕ → X, Tendsto y atTop (𝓝 a) ∧
      HasAsymptoticDensity {k : ℕ | x k = y k} 1 := by
  classical
  obtain ⟨A, hA, hlim⟩ := hx.exists_density_one_tendsto
  refine ⟨fun k ↦ if k ∈ A then x k else a, Metric.tendsto_nhds.mpr fun ε hε ↦ ?_, ?_⟩
  · obtain ⟨M, hM⟩ := hlim ε hε
    refine eventually_atTop.mpr ⟨M, fun k hk ↦ ?_⟩
    by_cases hkA : k ∈ A
    · simpa [hkA] using hM k hkA hk
    · simp [hkA, hε]
  · refine HasAsymptoticDensity.mono_one (fun k hkA ↦ ?_) hA
    simp [hkA]

/-- Converse to Fast–Fridy decomposition: if `x` agrees on a density-`1` set with a sequence `y`
converging ordinarily to `a`, then `x` statistically converges to `a`. -/
theorem exists_tendsto_eq_density_one_imp {x : ℕ → X} {a : X}
    (h : ∃ y : ℕ → X, Tendsto y atTop (𝓝 a) ∧
      HasAsymptoticDensity {k : ℕ | x k = y k} 1) :
    IsStatisticallyConvergentTo x a := by
  obtain ⟨y, hy, hxy⟩ := h
  intro ε hε
  obtain ⟨M, hM⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hy ε hε)
  have hsub : ({k : ℕ | x k = y k} \ Set.Iio M) ⊆ {k : ℕ | dist (x k) a < ε} :=
    fun k ⟨hkeq, hkM⟩ ↦ by
      rw [Set.mem_ofPred_eq] at hkeq ⊢
      rw [hkeq]
      exact hM k (not_lt.mp hkM)
  have hfin : ({k : ℕ | x k = y k} ∆ ({k : ℕ | x k = y k} \ Set.Iio M)).Finite := by
    refine (Set.finite_Iio M).subset fun k hk ↦ ?_
    rcases hk with ⟨h1, h2⟩ | ⟨⟨h1, _⟩, h2⟩
    · by_contra hlt; exact h2 ⟨h1, hlt⟩
    · exact absurd h1 h2
  exact HasAsymptoticDensity.mono_one hsub (hxy.congr_symmDiff hfin)

/-- Complete Fast–Fridy decomposition characterization of statistical convergence. -/
theorem isStatisticallyConvergentTo_iff_exists_tendsto_eq_density_one {x : ℕ → X} {a : X} :
    IsStatisticallyConvergentTo x a ↔
      ∃ y : ℕ → X, Tendsto y atTop (𝓝 a) ∧
        HasAsymptoticDensity {k : ℕ | x k = y k} 1 :=
  ⟨IsStatisticallyConvergentTo.exists_tendsto_eq_density_one, exists_tendsto_eq_density_one_imp⟩

end PseudoMetric

section Metric

variable {X : Type*} [MetricSpace X]

/-- Uniqueness of the statistical limit in any metric space. -/
theorem IsStatisticallyConvergentTo.unique {x : ℕ → X} {a b : X}
    (ha : IsStatisticallyConvergentTo x a) (hb : IsStatisticallyConvergentTo x b) : a = b :=
  _root_.dist_eq_zero.mp (ha.dist_eq_zero hb)

end Metric

/-! ### Unbounded square-spike witness -/

section SquareIndicatorWitness

/-- The real sequence equal to `k` when `k` is a square and `0` otherwise, separating
statistical convergence from ordinary convergence. -/
@[expose] noncomputable def squareIndicatorSeq (k : ℕ) : ℝ := by
  classical exact if ∃ m : ℕ, k = m ^ 2 then (k : ℝ) else 0

/-- Definitional unfolding of `PaperLib.Filter.squareIndicatorSeq`. -/
lemma squareIndicatorSeq_def (k : ℕ) :
    squareIndicatorSeq k = by classical exact if ∃ m : ℕ, k = m ^ 2 then (k : ℝ) else 0 :=
  rfl

/-- Evaluation of `PaperLib.Filter.squareIndicatorSeq` on squares. -/
@[simp, grind =]
theorem squareIndicatorSeq_sq (m : ℕ) : squareIndicatorSeq (m ^ 2) = (m : ℝ) ^ 2 := by
  rw [squareIndicatorSeq_def]
  split_ifs with h
  · push_cast; rfl
  · exact absurd ⟨m, rfl⟩ h

/-- Evaluation of `PaperLib.Filter.squareIndicatorSeq` on non-squares. -/
theorem squareIndicatorSeq_of_not_sq {k : ℕ} (hk : ¬ ∃ m : ℕ, k = m ^ 2) :
    squareIndicatorSeq k = 0 := by
  classical
  rw [squareIndicatorSeq_def, ite_eq_right_iff]
  exact fun h ↦ absurd h hk

/-- `PaperLib.Filter.squareIndicatorSeq` is statistically convergent to `0`. -/
theorem isStatisticallyConvergentTo_squareIndicatorSeq_zero :
    IsStatisticallyConvergentTo squareIndicatorSeq 0 := by
  rw [isStatisticallyConvergentTo_iff_compl_zero]
  intro ε hε
  refine HasAsymptoticDensity.mono_zero (fun k hk ↦ ?_) hasAsymptoticDensity_posSq
  rw [Set.mem_ofPred_eq] at hk ⊢
  have hne : squareIndicatorSeq k ≠ 0 := fun hzero ↦ by
    rw [hzero, dist_self] at hk
    exact not_lt_of_ge hk hε
  rw [squareIndicatorSeq_def] at hne
  split_ifs at hne with hex
  · obtain ⟨m, rfl⟩ := hex
    have hm0 : m ≠ 0 := fun h ↦ by subst h; simp at hne
    exact ⟨m, Nat.one_le_iff_ne_zero.mpr hm0, rfl⟩
  · exact absurd rfl hne

/-- `PaperLib.Filter.squareIndicatorSeq` does not converge ordinarily to any real number `a`. -/
theorem not_tendsto_squareIndicatorSeq (a : ℝ) :
    ¬ Tendsto squareIndicatorSeq atTop (𝓝 a) := by
  intro ht
  obtain ⟨N, hN⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp ht 1 one_pos)
  let m : ℕ := max N (Nat.ceil (|a| + 1))
  have hm_ge1 : 1 ≤ m :=
    le_trans (Nat.one_le_cast.mp (le_trans (by linarith [abs_nonneg a]) (Nat.le_ceil _)))
      (le_max_right _ _)
  have hm_le_sq : m ≤ m ^ 2 := by nlinarith
  have hdist := hN (m ^ 2) (le_trans (le_max_left _ _) hm_le_sq)
  rw [squareIndicatorSeq_sq, Real.dist_eq, abs_lt] at hdist
  have hma : |a| + 1 ≤ (m : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast le_max_right N _)
  have hmsq : (m : ℝ) ≤ (m : ℝ) ^ 2 := by exact_mod_cast hm_le_sq
  linarith [le_abs_self a]

/-- `PaperLib.Filter.squareIndicatorSeq` admits no ordinary limit in `ℝ`. -/
theorem not_exists_tendsto_squareIndicatorSeq :
    ¬ ∃ a : ℝ, Tendsto squareIndicatorSeq atTop (𝓝 a) :=
  fun ⟨a, ha⟩ ↦ not_tendsto_squareIndicatorSeq a ha

end SquareIndicatorWitness

end PaperLib.Filter

namespace PaperLib.ProbabilityTheory

open _root_.ProbabilityTheory _root_.Filter
open scoped Topology

/-! ### Beatty / Sturmian exact-density sets -/

/-- The Beatty/Sturmian difference set `{m : ℕ | 1 ≤ m ∧ ⌊m * p⌋ > ⌊(m - 1) * p⌋}` for `p : ℝ`. -/
@[expose] noncomputable def beattySet (p : ℝ) : Set ℕ :=
  {m : ℕ | 1 ≤ m ∧ Nat.floor ((m : ℝ) * p) > Nat.floor (((m - 1 : ℕ) : ℝ) * p)}

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.beattySet`. -/
lemma beattySet_def (p : ℝ) :
    beattySet p =
      {m : ℕ | 1 ≤ m ∧ Nat.floor ((m : ℝ) * p) > Nat.floor (((m - 1 : ℕ) : ℝ) * p)} :=
  rfl

/-- Membership characterization for `PaperLib.ProbabilityTheory.beattySet`. -/
@[simp, grind =]
lemma mem_beattySet_iff {p : ℝ} {m : ℕ} :
    m ∈ beattySet p ↔ 1 ≤ m ∧ Nat.floor ((m : ℝ) * p) > Nat.floor (((m - 1 : ℕ) : ℝ) * p) :=
  Iff.rfl

/-- At `p = 0`, `PaperLib.ProbabilityTheory.beattySet 0` is empty. -/
@[simp, grind =]
lemma beattySet_zero : beattySet 0 = ∅ := by
  ext m
  simp

/-- `0` never belongs to `PaperLib.ProbabilityTheory.beattySet p`. -/
lemma zero_notMem_beattySet (p : ℝ) : 0 ∉ beattySet p := by
  simp

private lemma natFloor_beatty_step_bounds {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {m : ℕ}
    (hm : 1 ≤ m) :
    Nat.floor (((m - 1 : ℕ) : ℝ) * p) ≤ Nat.floor ((m : ℝ) * p) ∧
      Nat.floor ((m : ℝ) * p) ≤ Nat.floor (((m - 1 : ℕ) : ℝ) * p) + 1 := by
  have hle_mul : ((m - 1 : ℕ) : ℝ) * p ≤ (m : ℝ) * p :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le m 1) hp0
  have hmono : Nat.floor (((m - 1 : ℕ) : ℝ) * p) ≤ Nat.floor ((m : ℝ) * p) :=
    Nat.floor_mono hle_mul
  have hcast_eq : (m : ℝ) * p = ((m - 1 : ℕ) : ℝ) * p + p := by
    have hm1 : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by exact_mod_cast Nat.sub_add_cancel hm
    rw [← hm1, add_mul, one_mul]
  have hlt_add2 : (m : ℝ) * p < ((Nat.floor (((m - 1 : ℕ) : ℝ) * p) + 2 : ℕ) : ℝ) := by
    have hlt1 := Nat.lt_floor_add_one (((m - 1 : ℕ) : ℝ) * p)
    push_cast
    linarith
  have hlt2 : Nat.floor ((m : ℝ) * p) < Nat.floor (((m - 1 : ℕ) : ℝ) * p) + 2 :=
    (Nat.floor_lt (mul_nonneg (Nat.cast_nonneg m) hp0)).mpr hlt_add2
  exact ⟨hmono, Nat.lt_succ_iff.mp hlt2⟩

private lemma natFloor_beatty_step_mem {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {m : ℕ}
    (hmem : m ∈ beattySet p) :
    Nat.floor ((m : ℝ) * p) = Nat.floor (((m - 1 : ℕ) : ℝ) * p) + 1 := by
  rw [mem_beattySet_iff] at hmem
  have hb := natFloor_beatty_step_bounds hp0 hp1 hmem.1
  omega

private lemma natFloor_beatty_step_notMem {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {m : ℕ}
    (hm : 1 ≤ m) (hnot : m ∉ beattySet p) :
    Nat.floor ((m : ℝ) * p) = Nat.floor (((m - 1 : ℕ) : ℝ) * p) := by
  rw [mem_beattySet_iff] at hnot
  have hb := natFloor_beatty_step_bounds hp0 hp1 hm
  have hle : Nat.floor ((m : ℝ) * p) ≤ Nat.floor (((m - 1 : ℕ) : ℝ) * p) :=
    not_lt.mp fun hgt ↦ hnot ⟨hm, hgt⟩
  omega

/-- Exact one-based prefix count of `PaperLib.ProbabilityTheory.beattySet p`: for `0 ≤ p ≤ 1`,
`Dynamics.prefixCardIcc (beattySet p) n = ⌊n * p⌋`. -/
theorem prefixCardIcc_beattySet {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n : ℕ) :
    Dynamics.prefixCardIcc (beattySet p) n = Nat.floor ((n : ℝ) * p) := by
  classical
  induction n with
  | zero => simp
  | succ n ih =>
    have hIcc : Set.Icc 1 (n + 1) = insert (n + 1) (Set.Icc 1 n) := by
      ext k; simp only [Set.mem_Icc, Set.mem_insert_iff]; omega
    have hnot : n + 1 ∉ beattySet p ∩ Set.Icc 1 n := by
      simp only [Set.mem_inter_iff, Set.mem_Icc, not_and]; omega
    rw [Dynamics.prefixCardIcc_def, hIcc]
    by_cases hmem : n + 1 ∈ beattySet p
    · have hinter : beattySet p ∩ insert (n + 1) (Set.Icc 1 n) =
          insert (n + 1) (beattySet p ∩ Set.Icc 1 n) := by
        ext k
        simp only [Set.mem_inter_iff, Set.mem_insert_iff]
        exact ⟨fun ⟨hk1, hk2⟩ ↦ hk2.elim Or.inl fun hI ↦ Or.inr ⟨hk1, hI⟩,
          fun hk ↦ hk.elim (fun heq ↦ ⟨heq ▸ hmem, Or.inl heq⟩)
            fun ⟨hk1, hI⟩ ↦ ⟨hk1, Or.inr hI⟩⟩
      rw [hinter, Set.ncard_insert_of_notMem hnot ((Set.finite_Icc 1 n).subset
        Set.inter_subset_right), ← Dynamics.prefixCardIcc_def, ih]
      exact (natFloor_beatty_step_mem hp0 hp1 hmem).symm
    · have hinter : beattySet p ∩ insert (n + 1) (Set.Icc 1 n) =
          beattySet p ∩ Set.Icc 1 n := by
        ext k; simp only [Set.mem_inter_iff, Set.mem_insert_iff]
        exact ⟨fun ⟨hk1, hk2⟩ ↦ ⟨hk1, hk2.elim (fun heq ↦ absurd (heq ▸ hk1) hmem) id⟩,
          fun ⟨hk1, hk2⟩ ↦ ⟨hk1, Or.inr hk2⟩⟩
      rw [hinter, ← Dynamics.prefixCardIcc_def, ih]
      exact (natFloor_beatty_step_notMem hp0 hp1 (Nat.succ_pos n) hmem).symm

/-- For every `p ∈ [0, 1]`, `PaperLib.ProbabilityTheory.beattySet p` has exact asymptotic natural
density `p`. -/
theorem hasAsymptoticDensity_beattySet {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    HasAsymptoticDensity (beattySet p) p := by
  rw [hasAsymptoticDensity_iff_tendsto_prefixCardIcc]
  have hcongr : (fun N : ℕ ↦ (Dynamics.prefixCardIcc (beattySet p) N : ℝ) / (N : ℝ)) =
      (fun N : ℕ ↦ (Nat.floor ((N : ℝ) * p) : ℝ) / (N : ℝ)) := by
    ext N; rw [prefixCardIcc_beattySet hp0 hp1 N]
  rw [hcongr]
  have hlo : Tendsto (fun N : ℕ ↦ p - 1 / (N : ℝ)) atTop (𝓝 p) := by
    simpa using tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with N hN
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hsub : p - 1 / (N : ℝ) = ((N : ℝ) * p - 1) / (N : ℝ) := by field_simp
    rw [hsub]
    exact div_le_div_of_nonneg_right (Nat.sub_one_lt_floor ((N : ℝ) * p)).le hNpos.le
  · filter_upwards [eventually_gt_atTop 0] with N hN
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    rw [div_le_iff₀ hNpos, mul_comm p (N : ℝ)]
    exact Nat.floor_le (mul_nonneg hNpos.le hp0)

/-- Inclusion of Beatty sets under doubling the slope: for `0 ≤ p` and `2 * p ≤ 1`,
`beattySet p ⊆ beattySet (2 * p)`. -/
theorem beattySet_subset_mul_two {p : ℝ} (hp0 : 0 ≤ p) (hp1 : 2 * p ≤ 1) :
    beattySet p ⊆ beattySet (2 * p) := by
  intro m hm
  have hm1 : 1 ≤ m := (mem_beattySet_iff.mp hm).1
  rw [mem_beattySet_iff]
  refine ⟨hm1, ?_⟩
  have hp_le1 : p ≤ 1 := by linarith
  have hstep := natFloor_beatty_step_mem hp0 hp_le1 hm
  set k : ℕ := Nat.floor (((m - 1 : ℕ) : ℝ) * p)
  have hlt1 : ((m - 1 : ℕ) : ℝ) * (2 * p) < ((2 * (k + 1) : ℕ) : ℝ) := by
    have hlt := Nat.lt_floor_add_one (((m - 1 : ℕ) : ℝ) * p)
    push_cast
    linarith
  have hle1 : Nat.floor (((m - 1 : ℕ) : ℝ) * (2 * p)) < 2 * (k + 1) :=
    (Nat.floor_lt (mul_nonneg (Nat.cast_nonneg (m - 1)) (by linarith))).mpr hlt1
  have hle2 : ((2 * (k + 1) : ℕ) : ℝ) ≤ (m : ℝ) * (2 * p) := by
    have hfl : ((Nat.floor ((m : ℝ) * p) : ℕ) : ℝ) ≤ (m : ℝ) * p :=
      Nat.floor_le (mul_nonneg (Nat.cast_nonneg m) hp0)
    rw [hstep] at hfl
    push_cast at hfl ⊢
    linarith
  exact lt_of_lt_of_le hle1 (Nat.le_floor hle2)

/-- For `0 ≤ p` with `2 * p ≤ 1`, the Beatty difference set `beattySet (2 * p) \ beattySet p`
is disjoint from `beattySet p` and has exact asymptotic natural density `p`. -/
theorem hasAsymptoticDensity_beattyDiff {p : ℝ} (hp0 : 0 ≤ p) (hp1 : 2 * p ≤ 1) :
    HasAsymptoticDensity (beattySet (2 * p) \ beattySet p) p := by
  have hdisj : Disjoint (beattySet p) (beattySet (2 * p) \ beattySet p) :=
    disjoint_sdiff_self_right
  have hunion : beattySet p ∪ (beattySet (2 * p) \ beattySet p) = beattySet (2 * p) :=
    Set.union_sdiff_cancel (beattySet_subset_mul_two hp0 hp1)
  have hfun : natInitialDensity (beattySet (2 * p) \ beattySet p) =
      fun n ↦ natInitialDensity (beattySet (2 * p)) n - natInitialDensity (beattySet p) n := by
    ext n
    have hadd := natInitialDensity_union_disjoint hdisj n
    rw [hunion] at hadd
    linarith
  rw [hasAsymptoticDensity_iff, hfun]
  have h2p := (hasAsymptoticDensity_iff.mp (hasAsymptoticDensity_beattySet (by linarith) hp1))
  have hp := (hasAsymptoticDensity_iff.mp (hasAsymptoticDensity_beattySet hp0 (by linarith)))
  simpa only [two_mul, add_sub_cancel_right] using h2p.sub hp

/-- Disjointness of `beattySet p` and `beattySet (2 * p) \ beattySet p`. -/
theorem disjoint_beattySet_beattyDiff (p : ℝ) :
    Disjoint (beattySet p) (beattySet (2 * p) \ beattySet p) :=
  disjoint_sdiff_self_right

end PaperLib.ProbabilityTheory
