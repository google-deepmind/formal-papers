module

public import Mathlib.Basic.Real.Basic
public import PaperLib.MeasureTheory.Measure.SignedRieszMarkov
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.Topology.ContinuousMap.Compact

import PaperLib.Optimization.Minimax.SionMinimax
import TauCeti.MeasureTheory.Integral.RieszMarkovKakutani.Compact
import Mathlib.Topology.UrysohnsLemma

/-!
# Weak*-Compact Radon Probability States and One-Step Minimax Duality

This module develops the weak*-compact convex state space of Radon probability functionals
supported on a subset of a compact topological action space, establishes its Riesz--Markov--Kakutani
representations as regular Borel probability measures and nonnegative Radon signed measures, and
proves the attained one-step Sion minimax swap against the finitely-supported probability simplex in
$\ell^1(Y)$ used in sequential online minimax regret analysis.

## Main declarations

- `ProbabilityTheory.radonProbStates`, `ProbabilityTheory.evalState`,
  `ProbabilityTheory.isCompact_radonProbStates`,
  `ProbabilityTheory.exists_regular_probMeasure_of_mem_radonProbStates`,
  `ProbabilityTheory.signedRieszMarkovEquiv_of_mem_radonProbStates`: weak*-compact convex set of
  Radon probability states supported on $S \subseteq A$, Dirac evaluation states, and
  Riesz--Markov--Kakutani representations as regular Borel probability measures charging $S^c$ with
  mass zero whenever $S$ is closed.
- `ProbabilityTheory.finSuppProbSet`,
  `ProbabilityTheory.tsum_mul_eq_finset_sum_of_mem_finSuppProbSet`,
  `ProbabilityTheory.finset_sum_eq_one_of_mem_finSuppProbSet`,
  `ProbabilityTheory.abs_tsum_mul_le_of_mem_finSuppProbSet`,
  `ProbabilityTheory.exists_radonProbState_oneStep_minimax`: finitely-supported probability simplex
  in $\ell^1(Y)$ and the attained one-step Sion minimax swap between weak*-compact Radon
  probability states on $S$ and finitely-supported distributions on $Y$.
- `ProbabilityTheory.exists_nontrivial_radonProbState_oneStep_minimax_witness`: concrete
  non-degenerate binary matching-pennies witness on `Bool` where randomization strictly improves
  worst-case payoff from $1$ to at most $0$.

All results hold under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source correspondence

- Section:
  - `ProbabilityTheory.radonProbStates`,
    `ProbabilityTheory.evalState`, `ProbabilityTheory.isCompact_radonProbStates`,
    `ProbabilityTheory.exists_regular_probMeasure_of_mem_radonProbStates`,
    `ProbabilityTheory.signedRieszMarkovEquiv_of_mem_radonProbStates`.
  - `ProbabilityTheory.finSuppProbSet`,
    `ProbabilityTheory.tsum_mul_eq_finset_sum_of_mem_finSuppProbSet`,
    `ProbabilityTheory.finset_sum_eq_one_of_mem_finSuppProbSet`,
    `ProbabilityTheory.abs_tsum_mul_le_of_mem_finSuppProbSet`,
    `ProbabilityTheory.exists_radonProbState_oneStep_minimax`.
  -
    `ProbabilityTheory.exists_nontrivial_radonProbState_oneStep_minimax_witness`.

## References

* Karthik Sridharan, Seung Won Wilson Yoo, *Online Learning with Unknown Constraints*,
  arXiv:2403.04033 (2024) (source licensed under CC BY 4.0).
-/

public section

open scoped BigOperators ENNReal Topology
open MeasureTheory Set

namespace ProbabilityTheory

private lemma abs_sInf_le_of_bdd {s : Set ℝ} {C : ℝ}
    (hne : s.Nonempty) (hbdd : ∀ r ∈ s, |r| ≤ C) : |sInf s| ≤ C := by
  rcases hne with ⟨r₀, hr₀⟩
  have hlow : BddBelow s := ⟨-C, fun r hr ↦ (abs_le.mp (hbdd r hr)).1⟩
  refine abs_le.mpr ⟨le_csInf ⟨r₀, hr₀⟩ fun r hr ↦ (abs_le.mp (hbdd r hr)).1,
    (csInf_le hlow hr₀).trans (abs_le.mp (hbdd r₀ hr₀)).2⟩

/-! ### Weak*-compact Radon probability states on closed subsets -/

section RadonProbStates

section BasicStates

variable {A : Type*} [TopologicalSpace A]

/-- Radon probability states supported on a subset $S \subseteq A$, modeled as unital continuous
linear functionals in `WeakDual ℝ C(A, ℝ)` that are nonnegative on every continuous function
nonnegative on $S$. -/
def radonProbStates (S : Set A) : Set (WeakDual ℝ C(A, ℝ)) :=
  {φ | φ 1 = 1 ∧ ∀ f : C(A, ℝ), (∀ a ∈ S, 0 ≤ f a) → 0 ≤ φ f}

/-- Definitional equality for `ProbabilityTheory.radonProbStates`. -/
theorem radonProbStates_def (S : Set A) :
    radonProbStates S =
      {φ | φ 1 = 1 ∧ ∀ f : C(A, ℝ), (∀ a ∈ S, 0 ≤ f a) → 0 ≤ φ f} := by
  rfl

/-- Membership characterization for `ProbabilityTheory.radonProbStates`. -/
@[simp, grind =]
theorem mem_radonProbStates_iff {S : Set A} {φ : WeakDual ℝ C(A, ℝ)} :
    φ ∈ radonProbStates S ↔ φ 1 = 1 ∧ ∀ f : C(A, ℝ), (∀ a ∈ S, 0 ≤ f a) → 0 ≤ φ f :=
  Iff.rfl

/-- Every Radon probability state is positive on globally nonnegative continuous functions. -/
theorem radonProbStates_nonneg {S : Set A} {φ : WeakDual ℝ C(A, ℝ)}
    (hφ : φ ∈ radonProbStates S) {f : C(A, ℝ)} (hf : 0 ≤ f) : 0 ≤ φ f :=
  hφ.2 f fun a _ ↦ hf a

/-- Monotonicity of a Radon probability state with respect to pointwise inequalities on $S$. -/
theorem radonProbStates_mono_on {S : Set A} {φ : WeakDual ℝ C(A, ℝ)}
    (hφ : φ ∈ radonProbStates S) {f g : C(A, ℝ)} (hfg : ∀ a ∈ S, f a ≤ g a) :
    φ f ≤ φ g := by
  have hsub : 0 ≤ φ (g - f) := hφ.2 (g - f) fun a ha ↦ sub_nonneg.mpr (hfg a ha)
  rw [map_sub] at hsub; linarith

/-- Two continuous functions agreeing on $S$ have equal expectation under any state in
`radonProbStates S`. -/
theorem radonProbStates_congr_on {S : Set A} {φ : WeakDual ℝ C(A, ℝ)}
    (hφ : φ ∈ radonProbStates S) {f g : C(A, ℝ)} (hfg : ∀ a ∈ S, f a = g a) :
    φ f = φ g :=
  le_antisymm (radonProbStates_mono_on hφ fun a ha ↦ (hfg a ha).le)
    (radonProbStates_mono_on hφ fun a ha ↦ (hfg a ha).ge)

/-- Dirac evaluation functional $f \mapsto f(a)$ in `WeakDual ℝ C(A, ℝ)`. -/
noncomputable def evalState (a : A) : WeakDual ℝ C(A, ℝ) :=
  StrongDual.toWeakDual (ContinuousMap.evalCLM ℝ a)

/-- Definitional equality for `ProbabilityTheory.evalState`. -/
theorem evalState_def (a : A) :
    evalState a = StrongDual.toWeakDual (ContinuousMap.evalCLM ℝ a) := by
  rfl

/-- Evaluation of `ProbabilityTheory.evalState` on a continuous function. -/
@[simp, grind =]
theorem evalState_apply (a : A) (f : C(A, ℝ)) : evalState a f = f a := by
  rfl

/-- Dirac evaluation at $a \in S$ belongs to `radonProbStates S`. -/
theorem evalState_mem_radonProbStates {S : Set A} {a : A} (ha : a ∈ S) :
    evalState a ∈ radonProbStates S :=
  ⟨rfl, fun _ hf ↦ hf a ha⟩

/-- `radonProbStates S` is nonempty whenever $S$ is nonempty. -/
theorem nonempty_radonProbStates {S : Set A} (hS : S.Nonempty) :
    (radonProbStates S).Nonempty :=
  let ⟨a, ha⟩ := hS
  ⟨evalState a, evalState_mem_radonProbStates ha⟩

/-- `radonProbStates S` is a convex subset of `WeakDual ℝ C(A, ℝ)`. -/
theorem convex_radonProbStates (S : Set A) : Convex ℝ (radonProbStates S) := by
  intro φ₁ hφ₁ φ₂ hφ₂ c₁ c₂ hc₁ hc₂ hsum
  refine ⟨?_, fun f hf ↦ ?_⟩
  · change c₁ * φ₁ 1 + c₂ * φ₂ 1 = 1; rw [hφ₁.1, hφ₂.1]; linarith
  · change 0 ≤ c₁ * φ₁ f + c₂ * φ₂ f
    exact add_nonneg (mul_nonneg hc₁ (hφ₁.2 f hf)) (mul_nonneg hc₂ (hφ₂.2 f hf))

/-- `radonProbStates S` is closed in the weak* topology on `WeakDual ℝ C(A, ℝ)`. -/
theorem isClosed_radonProbStates (S : Set A) : IsClosed (radonProbStates S) := by
  have heq : radonProbStates S =
      ((fun φ : WeakDual ℝ C(A, ℝ) ↦ φ 1) ⁻¹' {1}) ∩
        ⋂ (f : C(A, ℝ)) (_ : ∀ a ∈ S, 0 ≤ f a),
          (fun φ : WeakDual ℝ C(A, ℝ) ↦ φ f) ⁻¹' Set.Ici 0 := by
    ext φ; simp [radonProbStates_def]
  rw [heq]
  exact (isClosed_singleton.preimage (WeakDual.continuous_eval continuous_id (1 : C(A, ℝ)))).inter
    (isClosed_iInter fun f ↦ isClosed_iInter fun _ ↦
      isClosed_Ici.preimage (WeakDual.continuous_eval continuous_id f))

end BasicStates

section CompactStates

variable {A : Type*} [TopologicalSpace A] [CompactSpace A]

/-- Every state in `radonProbStates S` has operator norm at most $1$: $|\varphi(f)| \le \|f\|$. -/
theorem abs_apply_le_norm_of_mem_radonProbStates {S : Set A} {φ : WeakDual ℝ C(A, ℝ)}
    (hφ : φ ∈ radonProbStates S) (f : C(A, ℝ)) : |φ f| ≤ ‖f‖ := by
  have hle : φ f ≤ ‖f‖ := by
    have h0 : 0 ≤ φ (‖f‖ • (1 : C(A, ℝ)) - f) :=
      radonProbStates_nonneg hφ fun a ↦ by
        change 0 ≤ ‖f‖ * 1 - f a
        rw [mul_one, sub_nonneg]
        exact (le_abs_self (f a)).trans (ContinuousMap.norm_coe_le_norm f a)
    rw [map_sub, map_smul, hφ.1, smul_eq_mul, mul_one] at h0; linarith
  have hge : -‖f‖ ≤ φ f := by
    have h0 : 0 ≤ φ (‖f‖ • (1 : C(A, ℝ)) + f) :=
      radonProbStates_nonneg hφ fun a ↦ by
        change 0 ≤ ‖f‖ * 1 + f a
        have habs : |f a| ≤ ‖f‖ := ContinuousMap.norm_coe_le_norm f a
        linarith [neg_abs_le (f a)]
    rw [map_add, map_smul, hφ.1, smul_eq_mul, mul_one] at h0; linarith
  exact abs_le.mpr ⟨hge, hle⟩

/-- `radonProbStates S` lies in the weak* closed unit ball of `StrongDual ℝ C(A, ℝ)`. -/
theorem radonProbStates_subset_closedBall (S : Set A) :
    radonProbStates S ⊆ WeakDual.toStrongDual ⁻¹' Metric.closedBall 0 1 := by
  intro φ hφ
  rw [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ ?_
  rw [one_mul, Real.norm_eq_abs]
  exact abs_apply_le_norm_of_mem_radonProbStates hφ f

/-- **Banach--Alaoglu compactness**: `radonProbStates S` is weak*-compact in
`WeakDual ℝ C(A, ℝ)`. -/
theorem isCompact_radonProbStates (S : Set A) : IsCompact (radonProbStates S) :=
  (WeakDual.isCompact_closedBall (𝕜 := ℝ) (E := C(A, ℝ)) 0 1).of_isClosed_subset
    (isClosed_radonProbStates S) (radonProbStates_subset_closedBall S)

/-- **Riesz--Markov--Kakutani representation on closed subsets**: on any compact Hausdorff Borel
space $A$, every state $\varphi \in \mathrm{radonProbStates}(S)$ is represented by a regular Borel
probability measure $\mu$ on $A$; moreover, if $S$ is closed then $\mu(S^c) = 0$. -/
theorem exists_regular_probMeasure_of_mem_radonProbStates
    [T2Space A] [MeasurableSpace A] [BorelSpace A]
    {S : Set A} {φ : WeakDual ℝ C(A, ℝ)} (hφ : φ ∈ radonProbStates S) :
    ∃ μ : Measure A, IsProbabilityMeasure μ ∧ μ.Regular ∧
      (∀ f : C(A, ℝ), ∫ a, f a ∂μ = φ f) ∧ (IsClosed S → μ Sᶜ = 0) := by
  have hL1 : 0 < φ.toStrongDual.toLinearMap 1 := by
    change 0 < φ 1; rw [hφ.1]; exact zero_lt_one
  obtain ⟨μ, hprob, hreg, hint⟩ :=
    LinearMap.exists_isProbabilityMeasure_integral_eq_div φ.toStrongDual.toLinearMap hL1
      fun f hf ↦ radonProbStates_nonneg hφ hf
  have hint' : ∀ f : C(A, ℝ), ∫ a, f a ∂μ = φ f := fun f ↦ by
    have h := hint f; change ∫ a, f a ∂μ = φ f / φ 1 at h; rw [hφ.1, div_one] at h; exact h
  refine ⟨μ, hprob, hreg, hint', fun hS ↦ ?_⟩
  rw [hS.isOpen_compl.measure_eq_iSup_isCompact μ]
  refine le_antisymm (iSup_le fun K ↦ iSup_le fun hKS ↦ iSup_le fun hK ↦ ?_) zero_le
  obtain ⟨f, hfS, hfK, hf01⟩ :=
    exists_continuous_zero_one_of_isClosed hS hK.isClosed
      (Set.subset_compl_iff_disjoint_left.mp hKS)
  have hφf : φ f = 0 := by simpa using radonProbStates_congr_on hφ (g := 0) fun a ha ↦ hfS ha
  have hf_int : Integrable (fun a ↦ f a) μ :=
    f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hind_int : Integrable (K.indicator fun _ : A ↦ (1 : ℝ)) μ :=
    (integrable_const (1 : ℝ)).indicator hK.isClosed.measurableSet
  have hreal_le : μ.real K ≤ 0 := by
    calc μ.real K = ∫ a, K.indicator (fun _ : A ↦ (1 : ℝ)) a ∂μ := by
          rw [integral_indicator_const _ hK.isClosed.measurableSet, smul_eq_mul, mul_one]
      _ ≤ ∫ a, f a ∂μ := integral_mono hind_int hf_int fun a ↦ by
          by_cases ha : a ∈ K
          · simp [Set.indicator_of_mem ha, hfK ha]
          · simp [Set.indicator_of_notMem ha, (hf01 a).1]
      _ = 0 := by rw [hint' f, hφf]
  have hreal_eq : μ.real K = 0 := le_antisymm hreal_le ENNReal.toReal_nonneg
  exact ((ENNReal.toReal_eq_zero_iff _).mp hreal_eq |>.resolve_right (measure_ne_top μ K)).le

/-- **Signed Riesz--Markov--Kakutani bridge on compact metric spaces**: under
`MeasureTheory.signedRieszMarkovEquiv`, every state $\varphi \in \mathrm{radonProbStates}(S)$
corresponds to a nonnegative `RadonSignedMeasure` whose positive Jordan part is a regular Borel
probability measure integrating every $f \in C(K, \mathbb{R})$ to $\varphi(f)$ and assigning
measure zero to $S^c$ whenever $S$ is closed. -/
theorem signedRieszMarkovEquiv_of_mem_radonProbStates
    {K : Type*} [MetricSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
    {S : Set K} {φ : WeakDual ℝ C(K, ℝ)} (hφ : φ ∈ radonProbStates S) :
    0 ≤ MeasureTheory.signedRieszMarkovEquiv φ.toStrongDual ∧
    let ρ := (MeasureTheory.signedRieszMarkovEquiv
      φ.toStrongDual).toSignedMeasure.toJordanDecomposition.posPart
    IsProbabilityMeasure ρ ∧ ρ.Regular ∧
      (∀ f : C(K, ℝ), ∫ a, f a ∂ρ = φ f) ∧ (IsClosed S → ρ Sᶜ = 0) := by
  dsimp only
  obtain ⟨ρ₀, hprob, hreg, hint, hcompl⟩ :=
    exists_regular_probMeasure_of_mem_radonProbStates hφ
  have hnonneg : 0 ≤ MeasureTheory.signedRieszMarkovEquiv φ.toStrongDual :=
    (MeasureTheory.signedRieszMarkovEquiv_nonneg_iff φ.toStrongDual).mpr fun f hf ↦
      radonProbStates_nonneg hφ hf
  have hsymm :
      MeasureTheory.signedRieszMarkovEquiv.symm (RadonSignedMeasure.ofMeasure ρ₀) =
        φ.toStrongDual := by
    ext f; rw [MeasureTheory.signedRieszMarkovEquiv_symm_ofMeasure, hint f]; rfl
  have heq : MeasureTheory.signedRieszMarkovEquiv φ.toStrongDual =
      RadonSignedMeasure.ofMeasure ρ₀ := by
    rw [← hsymm, (MeasureTheory.signedRieszMarkovEquiv (K := K)).apply_symm_apply]
  have hjd : (MeasureTheory.signedRieszMarkovEquiv
      φ.toStrongDual).toSignedMeasure.toJordanDecomposition.posPart = ρ₀ := by
    rw [heq, RadonSignedMeasure.ofMeasure_def,
      RadonSignedMeasure.toSignedMeasure_ofSignedMeasure]
    have hdec : ρ₀.toSignedMeasure.toJordanDecomposition =
        ⟨ρ₀, 0, Measure.MutuallySingular.zero_right⟩ :=
      SignedMeasure.toJordanDecomposition_eq (by simp [JordanDecomposition.toSignedMeasure])
    rw [hdec]
  rw [hjd]
  exact ⟨hnonneg, hprob, hreg, hint, hcompl⟩

end CompactStates

end RadonProbStates

/-! ### Finitely-supported probability simplex and one-step Sion minimax lemma -/

section OneStepMinimax

/-- The finitely-supported probability simplex inside $\ell^1(Y)$. -/
def finSuppProbSet (Y : Type*) : Set (lp (fun _ : Y ↦ ℝ) 1) :=
  {q | (q : Y → ℝ).support.Finite ∧ (∀ y : Y, 0 ≤ q y) ∧ ∑' y : Y, q y = 1}

/-- Definitional equality for `ProbabilityTheory.finSuppProbSet`. -/
theorem finSuppProbSet_def (Y : Type*) :
    finSuppProbSet Y =
      {q : lp (fun _ : Y ↦ ℝ) 1 |
        (q : Y → ℝ).support.Finite ∧ (∀ y : Y, 0 ≤ q y) ∧ ∑' y : Y, q y = 1} := by
  rfl

/-- Membership characterization for `ProbabilityTheory.finSuppProbSet`. -/
@[simp, grind =]
theorem mem_finSuppProbSet_iff {Y : Type*} {q : lp (fun _ : Y ↦ ℝ) 1} :
    q ∈ finSuppProbSet Y ↔
      (q : Y → ℝ).support.Finite ∧ (∀ y : Y, 0 ≤ q y) ∧ ∑' y : Y, q y = 1 :=
  Iff.rfl

/-- Point mass `lp.single 1 y 1` belongs to `finSuppProbSet Y`. -/
theorem single_mem_finSuppProbSet {Y : Type*} [DecidableEq Y] (y : Y) :
    lp.single (E := fun _ : Y ↦ ℝ) 1 y (1 : ℝ) ∈ finSuppProbSet Y := by
  have hsupp : (lp.single (E := fun _ : Y ↦ ℝ) 1 y (1 : ℝ) : Y → ℝ).support ⊆ {y} := by
    intro y' hy'
    simp only [Function.mem_support, Set.mem_singleton_iff] at hy' ⊢
    by_contra hne
    exact hy' (lp.single_apply_ne _ _ _ hne)
  refine ⟨(Set.finite_singleton y).subset hsupp, fun y' ↦ ?_, ?_⟩
  · by_cases hy' : y' = y
    · subst hy'; rw [lp.single_apply_self]; norm_num
    · rw [lp.single_apply_ne _ _ _ hy']
  · rw [tsum_eq_single y (fun y' hne ↦ lp.single_apply_ne _ _ _ hne), lp.single_apply_self]

/-- `finSuppProbSet Y` is nonempty whenever $Y$ is nonempty. -/
theorem nonempty_finSuppProbSet {Y : Type*} [Nonempty Y] :
    (finSuppProbSet Y).Nonempty := by
  classical
  obtain ⟨y⟩ := ‹Nonempty Y›
  exact ⟨lp.single 1 y 1, single_mem_finSuppProbSet y⟩

private lemma lp_linear_comb_apply {Y : Type*} (q₁ q₂ : lp (fun _ : Y ↦ ℝ) 1)
    (c₁ c₂ : ℝ) (y : Y) :
    (c₁ • q₁ + c₂ • q₂ : lp (fun _ : Y ↦ ℝ) 1) y = c₁ * q₁ y + c₂ * q₂ y := by
  rw [FunLike.coe_add, FunLike.coe_smul, FunLike.coe_smul]; rfl

/-- `finSuppProbSet Y` is convex in $\ell^1(Y)$. -/
theorem convex_finSuppProbSet (Y : Type*) : Convex ℝ (finSuppProbSet Y) := by
  intro q₁ hq₁ q₂ hq₂ c₁ c₂ hc₁ hc₂ hsum
  have hfin : (↑(c₁ • q₁ + c₂ • q₂) : Y → ℝ).support.Finite := by
    refine (hq₁.1.union hq₂.1).subset fun y hy ↦ ?_
    simp only [Function.mem_support, Set.mem_union] at hy ⊢
    by_contra hnot; push Not at hnot
    rw [lp_linear_comb_apply, hnot.1, hnot.2] at hy; simp at hy
  have hnonneg : ∀ y : Y, 0 ≤ (c₁ • q₁ + c₂ • q₂ : lp (fun _ : Y ↦ ℝ) 1) y := fun y ↦ by
    rw [lp_linear_comb_apply]
    exact add_nonneg (mul_nonneg hc₁ (hq₁.2.1 y)) (mul_nonneg hc₂ (hq₂.2.1 y))
  have hs₁ : Summable fun y ↦ q₁ y :=
    summable_of_ne_finset_zero (s := hq₁.1.toFinset) fun y hy ↦ by
      simpa [Set.Finite.mem_toFinset] using hy
  have hs₂ : Summable fun y ↦ q₂ y :=
    summable_of_ne_finset_zero (s := hq₂.1.toFinset) fun y hy ↦ by
      simpa [Set.Finite.mem_toFinset] using hy
  have htsum : ∑' y : Y, (c₁ • q₁ + c₂ • q₂ : lp (fun _ : Y ↦ ℝ) 1) y = 1 := by
    have hfun : (fun y : Y ↦ (c₁ • q₁ + c₂ • q₂ : lp (fun _ : Y ↦ ℝ) 1) y) =
        fun y ↦ c₁ * q₁ y + c₂ * q₂ y := funext (lp_linear_comb_apply q₁ q₂ c₁ c₂)
    rw [hfun, (hs₁.mul_left c₁).tsum_add (hs₂.mul_left c₂), tsum_mul_left, tsum_mul_left,
      hq₁.2.2, hq₂.2.2]
    linarith
  exact ⟨hfin, hnonneg, htsum⟩

private lemma lp_norm_eq_tsum_abs {Y : Type*} (q : lp (fun _ : Y ↦ ℝ) 1) :
    ‖q‖ = ∑' y : Y, |q y| := by
  simpa [Real.norm_eq_abs] using
    lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal) q

private lemma lp_summable_abs {Y : Type*} (q : lp (fun _ : Y ↦ ℝ) 1) :
    Summable fun y : Y ↦ |q y| := by
  simpa [Real.norm_eq_abs] using
    (lp.memℓp q).summable (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)

private lemma lp_summable_mul_of_bdd {Y : Type*} (q : lp (fun _ : Y ↦ ℝ) 1)
    {h : Y → ℝ} {M : ℝ} (hM : ∀ y, |h y| ≤ M) :
    Summable fun y : Y ↦ q y * h y := by
  refine Summable.of_norm_bounded ((lp_summable_abs q).mul_right (max M 0)) fun y ↦ ?_
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_left ((hM y).trans (le_max_left M 0)) (abs_nonneg _)

private lemma continuous_lp_tsum_mul_of_bdd {Y : Type*} {h : Y → ℝ} {M : ℝ}
    (hM : ∀ y, |h y| ≤ M) :
    Continuous fun q : lp (fun _ : Y ↦ ℝ) 1 ↦ ∑' y : Y, q y * h y := by
  let L : lp (fun _ : Y ↦ ℝ) 1 →ₗ[ℝ] ℝ :=
    { toFun := fun q ↦ ∑' y : Y, q y * h y
      map_add' := fun q₁ q₂ ↦ by
        have hfun : (fun y ↦ (q₁ + q₂ : lp (fun _ : Y ↦ ℝ) 1) y * h y) =
            fun y ↦ q₁ y * h y + q₂ y * h y := by
          ext y; rw [FunLike.coe_add]; exact add_mul (q₁ y) (q₂ y) (h y)
        rw [hfun]
        exact (lp_summable_mul_of_bdd q₁ hM).tsum_add (lp_summable_mul_of_bdd q₂ hM)
      map_smul' := fun c q ↦ by
        have hfun : (fun y ↦ (c • q : lp (fun _ : Y ↦ ℝ) 1) y * h y) =
            fun y ↦ c * (q y * h y) := by
          ext y; rw [FunLike.coe_smul]; exact mul_assoc c (q y) (h y)
        rw [hfun, RingHom.id_apply, smul_eq_mul, tsum_mul_left] }
  let Lc := L.mkContinuous (max M 0) fun q ↦ by
    change |∑' y : Y, q y * h y| ≤ max M 0 * ‖q‖
    calc |∑' y : Y, q y * h y|
        ≤ ∑' y : Y, |q y * h y| := by
          simpa [Real.norm_eq_abs] using
            norm_tsum_le_tsum_norm (lp_summable_mul_of_bdd q hM).norm
      _ ≤ ∑' y : Y, |q y| * max M 0 :=
          Summable.tsum_le_tsum (fun y ↦ by
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left ((hM y).trans (le_max_left M 0))
              (abs_nonneg _))
            (lp_summable_mul_of_bdd q hM).abs ((lp_summable_abs q).mul_right _)
      _ = (∑' y : Y, |q y|) * max M 0 := tsum_mul_right
      _ = max M 0 * ‖q‖ := by rw [lp_norm_eq_tsum_abs, mul_comm]
  exact Lc.continuous

private lemma concaveOn_lp_tsum_mul_of_bdd {Y : Type*} {h : Y → ℝ} {M : ℝ}
    (hM : ∀ y, |h y| ≤ M) :
    ConcaveOn ℝ (finSuppProbSet Y)
      fun q : lp (fun _ : Y ↦ ℝ) 1 ↦ ∑' y : Y, q y * h y := by
  refine ⟨convex_finSuppProbSet Y, fun q₁ _ q₂ _ c₁ c₂ _ _ _ ↦ ?_⟩
  dsimp only [smul_eq_mul]
  have hfun : (fun y ↦ (c₁ • q₁ + c₂ • q₂ : lp (fun _ : Y ↦ ℝ) 1) y * h y) =
      fun y ↦ c₁ * (q₁ y * h y) + c₂ * (q₂ y * h y) := by
    ext y; rw [lp_linear_comb_apply]; ring
  rw [hfun,
    ((lp_summable_mul_of_bdd q₁ hM).mul_left c₁).tsum_add
      ((lp_summable_mul_of_bdd q₂ hM).mul_left c₂),
    tsum_mul_left, tsum_mul_left]

/-- For $q \in \mathrm{finSuppProbSet}(Y)$, the infinite series $\sum_{y \in Y} q(y)\,h(y)$
reduces to the finite sum over the support of $q$. -/
theorem tsum_mul_eq_finset_sum_of_mem_finSuppProbSet {Y : Type*}
    {q : lp (fun _ : Y ↦ ℝ) 1} (hq : q ∈ finSuppProbSet Y) (h : Y → ℝ) :
    ∑' y : Y, q y * h y = ∑ y ∈ (mem_finSuppProbSet_iff.mp hq).1.toFinset, q y * h y :=
  tsum_eq_sum fun y hy ↦ by
    have hq0 : q y = 0 := by simpa [Set.Finite.mem_toFinset] using hy
    rw [hq0, zero_mul]

/-- The finite sum of $q$ over its support equals $1$ for every $q \in \mathrm{finSuppProbSet}(Y)$.
-/
theorem finset_sum_eq_one_of_mem_finSuppProbSet {Y : Type*}
    {q : lp (fun _ : Y ↦ ℝ) 1} (hq : q ∈ finSuppProbSet Y) :
    ∑ y ∈ (mem_finSuppProbSet_iff.mp hq).1.toFinset, q y = 1 :=
  (tsum_eq_sum fun y hy ↦ by simpa [Set.Finite.mem_toFinset] using hy).symm.trans hq.2.2

/-- Uniform expectation bound $|\sum_{y \in Y} q(y)\,h(y)| \le M$ for $q \in
\mathrm{finSuppProbSet}(Y)$ and $|h| \le M$. -/
theorem abs_tsum_mul_le_of_mem_finSuppProbSet {Y : Type*} {q : lp (fun _ : Y ↦ ℝ) 1}
    (hq : q ∈ finSuppProbSet Y) {h : Y → ℝ} {M : ℝ} (hM : ∀ y, |h y| ≤ M) :
    |∑' y : Y, q y * h y| ≤ M := by
  set s := (mem_finSuppProbSet_iff.mp hq).1.toFinset
  rw [tsum_mul_eq_finset_sum_of_mem_finSuppProbSet hq]
  calc |∑ y ∈ s, q y * h y|
      ≤ ∑ y ∈ s, |q y * h y| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ y ∈ s, q y * M := Finset.sum_le_sum fun y _ ↦ by
        rw [abs_mul, abs_of_nonneg (hq.2.1 y)]
        exact mul_le_mul_of_nonneg_left (hM y) (hq.2.1 y)
    _ = (∑ y ∈ s, q y) * M := by rw [Finset.sum_mul]
    _ = M := by rw [finset_sum_eq_one_of_mem_finSuppProbSet hq, one_mul]

/-- **One-step Sion minimax lemma**: for a nonempty subset $S$ of a compact topological space $A$,
a bounded payoff $g : A \to Y \to \mathbb{R}$ continuous in $A$, and a bounded continuation
$\psi : Y \to \mathbb{R}$, there exists an attained Radon probability state
$\varphi^* \in \mathrm{radonProbStates}(S)$ whose worst-case value over $y \in Y$ is bounded by
the swapped maximin value over finitely-supported distributions $q \in
\mathrm{finSuppProbSet}(Y)$. -/
theorem exists_radonProbState_oneStep_minimax
    {A Y : Type*} [TopologicalSpace A] [CompactSpace A]
    {S : Set A} (hS : S.Nonempty)
    {g : A → Y → ℝ} (hg_cont : ∀ y, Continuous fun a ↦ g a y)
    {Mg : ℝ} (hg_bdd : ∀ a y, |g a y| ≤ Mg)
    {ψ : Y → ℝ} {Mψ : ℝ} (hψ_bdd : ∀ y, |ψ y| ≤ Mψ) :
    ∃ φ ∈ radonProbStates S, ∀ y : Y,
      φ ⟨fun a ↦ g a y, hg_cont y⟩ + ψ y ≤
        sSup {r : ℝ | ∃ q ∈ finSuppProbSet Y,
          r = sInf {v : ℝ | ∃ a ∈ S, v = ∑' y', q y' * (g a y' + ψ y')}} := by
  classical
  let gC : Y → C(A, ℝ) := fun y ↦ ⟨fun a ↦ g a y, hg_cont y⟩
  let L : WeakDual ℝ C(A, ℝ) → lp (fun _ : Y ↦ ℝ) 1 → ℝ :=
    fun φ q ↦ ∑' y : Y, q y * (φ (gC y) + ψ y)
  have hL_lsc : ∀ q ∈ finSuppProbSet Y,
      LowerSemicontinuousOn (fun φ ↦ L φ q) (radonProbStates S) := fun q hq ↦ by
    set s := (mem_finSuppProbSet_iff.mp hq).1.toFinset
    have heq : (fun φ ↦ L φ q) =
        fun φ ↦ ∑ y ∈ s, q y * (φ (gC y) + ψ y) :=
      funext fun φ ↦ tsum_mul_eq_finset_sum_of_mem_finSuppProbSet hq _
    rw [heq]
    have hcont : Continuous fun φ : WeakDual ℝ C(A, ℝ) ↦
        ∑ y ∈ s, q y * (φ (gC y) + ψ y) := by
      refine Finset.induction_on s (by simpa using continuous_const) ?_
      intro y t hy ht
      have hterm : Continuous fun φ : WeakDual ℝ C(A, ℝ) ↦
          q y * (φ (gC y) + ψ y) :=
        continuous_const.mul ((WeakDual.continuous_eval continuous_id (gC y)).add continuous_const)
      have hadd : (fun φ : WeakDual ℝ C(A, ℝ) ↦ ∑ x ∈ insert y t, q x * (φ (gC x) + ψ x)) =
          fun φ ↦ q y * (φ (gC y) + ψ y) + ∑ x ∈ t, q x * (φ (gC x) + ψ x) := by
        ext φ; exact Finset.sum_insert hy
      rw [hadd]
      exact hterm.add ht
    exact hcont.continuousOn.lowerSemicontinuousOn
  have hL_qconv : ∀ q ∈ finSuppProbSet Y,
      QuasiconvexOn ℝ (radonProbStates S) (fun φ ↦ L φ q) := fun q hq ↦ by
    refine ConvexOn.quasiconvexOn
      ⟨convex_radonProbStates S, fun φ₁ _ φ₂ _ c₁ c₂ _ _ hsum ↦ ?_⟩
    dsimp only [L]
    rw [tsum_mul_eq_finset_sum_of_mem_finSuppProbSet hq,
      tsum_mul_eq_finset_sum_of_mem_finSuppProbSet hq,
      tsum_mul_eq_finset_sum_of_mem_finSuppProbSet hq,
      smul_eq_mul, smul_eq_mul, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine le_of_eq (Finset.sum_congr rfl fun y _ ↦ ?_)
    have heval : (c₁ • φ₁ + c₂ • φ₂) (gC y) = c₁ * φ₁ (gC y) + c₂ * φ₂ (gC y) := rfl
    rw [heval]
    have hψ : ψ y = c₁ * ψ y + c₂ * ψ y := by
      calc ψ y = (c₁ + c₂) * ψ y := by rw [hsum, one_mul]
        _ = c₁ * ψ y + c₂ * ψ y := add_mul c₁ c₂ (ψ y)
    conv_lhs => rw [hψ]
    ring
  have hbdd_φ : ∀ φ ∈ radonProbStates S, ∀ y : Y,
      |φ (gC y) + ψ y| ≤ max Mg 0 + max Mψ 0 := fun φ hφ y ↦ by
    have hg_norm : ‖gC y‖ ≤ max Mg 0 :=
      (ContinuousMap.norm_le (gC y) (le_max_right Mg 0)).mpr fun a ↦ by
        rw [Real.norm_eq_abs]; exact (hg_bdd a y).trans (le_max_left Mg 0)
    exact (abs_add_le _ _).trans (add_le_add
      ((abs_apply_le_norm_of_mem_radonProbStates hφ (gC y)).trans hg_norm)
      ((hψ_bdd y).trans (le_max_left Mψ 0)))
  obtain ⟨φStar, hφStar, hminimax⟩ :=
    Optimization.exists_iSup_eq_iSup_iInf_of_quasiconvexOn_quasiconcaveOn
      (nonempty_radonProbStates hS) (convex_radonProbStates S) (isCompact_radonProbStates S)
      hL_lsc hL_qconv
      (fun φ hφ ↦
        (continuous_lp_tsum_mul_of_bdd (hbdd_φ φ hφ)).continuousOn.upperSemicontinuousOn)
      (fun φ hφ ↦ (concaveOn_lp_tsum_mul_of_bdd (hbdd_φ φ hφ)).quasiconcaveOn)
  refine ⟨φStar, hφStar, fun y ↦ ?_⟩
  let V : ℝ := sSup {r : ℝ | ∃ q ∈ finSuppProbSet Y,
    r = sInf {v : ℝ | ∃ a ∈ S, v = ∑' y', q y' * (g a y' + ψ y')}}
  have hV_bdd : BddAbove {r : ℝ | ∃ q ∈ finSuppProbSet Y,
      r = sInf {v : ℝ | ∃ a ∈ S, v = ∑' y', q y' * (g a y' + ψ y')}} := by
    refine ⟨max Mg 0 + max Mψ 0, ?_⟩
    rintro r ⟨q, hq, rfl⟩
    rcases hS with ⟨a₀, ha₀⟩
    have habs :
        |sInf {v : ℝ | ∃ a ∈ S, v = ∑' y', q y' * (g a y' + ψ y')}| ≤
          max Mg 0 + max Mψ 0 :=
      abs_sInf_le_of_bdd ⟨_, a₀, ha₀, rfl⟩ fun v ⟨a, _, hv⟩ ↦ hv ▸
        abs_tsum_mul_le_of_mem_finSuppProbSet hq fun y' ↦ (abs_add_le _ _).trans
          (add_le_add ((hg_bdd a y').trans (le_max_left _ _))
            ((hψ_bdd y').trans (le_max_left _ _)))
    exact (abs_le.mp habs).2
  have hstep1 : ((φStar (gC y) + ψ y : ℝ) : EReal) ≤
      ⨆ q ∈ finSuppProbSet Y, (L φStar q : EReal) := by
    have hsingle : L φStar (lp.single 1 y 1) = φStar (gC y) + ψ y := by
      dsimp only [L]
      rw [tsum_eq_single y (fun y' hne ↦ by rw [lp.single_apply_ne _ _ _ hne, zero_mul]),
        lp.single_apply_self, one_mul]
    rw [← hsingle]
    exact le_iSup₂_of_le (lp.single 1 y 1) (single_mem_finSuppProbSet y) le_rfl
  have hstep2 : (⨆ q ∈ finSuppProbSet Y, ⨅ φ ∈ radonProbStates S, (L φ q : EReal)) ≤
      (V : EReal) := by
    refine iSup₂_le fun q hq ↦ ?_
    refine le_trans ?_ (EReal.coe_le_coe_iff.mpr (le_csSup hV_bdd ⟨q, hq, rfl⟩))
    set c : EReal := ⨅ φ ∈ radonProbStates S, (L φ q : EReal)
    have hc_le_a : ∀ a ∈ S, c ≤ ((∑' y', q y' * (g a y' + ψ y') : ℝ) : EReal) := fun a ha ↦
      iInf₂_le (evalState a) (evalState_mem_radonProbStates ha)
    rcases hS with ⟨a₀, ha₀⟩
    have hc_ne_top : c ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top _) (hc_le_a a₀ ha₀)
    have hc_ne_bot : c ≠ ⊥ := ne_bot_of_le_ne_bot (EReal.coe_ne_bot _)
      (le_iInf₂ fun φ hφ ↦ EReal.coe_le_coe_iff.mpr
        (abs_le.mp (abs_tsum_mul_le_of_mem_finSuppProbSet hq (hbdd_φ φ hφ))).1)
    rw [← EReal.coe_toReal hc_ne_top hc_ne_bot, EReal.coe_le_coe_iff]
    refine le_csInf ⟨_, a₀, ha₀, rfl⟩ fun v ⟨a, ha, hv⟩ ↦ ?_
    have hle := hc_le_a a ha
    rw [← hv, ← EReal.coe_toReal hc_ne_top hc_ne_bot, EReal.coe_le_coe_iff] at hle
    exact hle
  exact EReal.coe_le_coe_iff.mp ((hstep1.trans_eq hminimax).trans hstep2)

end OneStepMinimax

/-! ### Non-degenerate intended-domain witness -/

section Witness

/-- Concrete non-degenerate witness for one-step Radon-state minimax duality on `Bool`: for the
binary matching-pennies payoff $g(a, y) = 1$ if $a = y$ and $-1$ otherwise, every pure evaluation
state $\delta_a$ suffers worst-case payoff $1$, whereas `exists_radonProbState_oneStep_minimax`
produces a mixed Radon probability state $\varphi^* \in \mathrm{radonProbStates}(\mathrm{univ})$
(and a representing regular Borel probability measure $\mu$ on `Bool`) achieving worst-case payoff
at most $0$. -/
theorem exists_nontrivial_radonProbState_oneStep_minimax_witness :
    let g : Bool → Bool → ℝ := fun a y ↦ if a = y then 1 else -1
    (∀ a : Bool, ∃ y : Bool,
      evalState a ⟨fun a' ↦ g a' y, continuous_of_discreteTopology⟩ = 1) ∧
    ∃ φ ∈ radonProbStates (Set.univ : Set Bool),
      (∀ y : Bool, φ ⟨fun a ↦ g a y, continuous_of_discreteTopology⟩ ≤ 0) ∧
      ∃ μ : Measure Bool, IsProbabilityMeasure μ ∧ μ.Regular ∧
        ∀ y : Bool, ∫ a, g a y ∂μ ≤ 0 := by
  dsimp only
  let g : Bool → Bool → ℝ := fun a y ↦ if a = y then 1 else -1
  have hpure : ∀ a : Bool, ∃ y : Bool,
      evalState a ⟨fun a' ↦ g a' y, continuous_of_discreteTopology⟩ = 1 :=
    fun a ↦ ⟨a, by simp [g]⟩
  have hg_bdd : ∀ a y : Bool, |g a y| ≤ 1 := fun a y ↦ by
    dsimp only [g]; split_ifs <;> norm_num
  obtain ⟨φ, hφ, hmin⟩ :=
    exists_radonProbState_oneStep_minimax (S := (Set.univ : Set Bool)) Set.univ_nonempty
      (g := g) (fun _ ↦ continuous_of_discreteTopology) hg_bdd
      (ψ := fun _ ↦ 0) (Mψ := 0) (fun _ ↦ by simp)
  have hsup_le : sSup {r : ℝ | ∃ q ∈ finSuppProbSet Bool,
      r = sInf {v : ℝ | ∃ a ∈ (Set.univ : Set Bool),
        v = ∑' y', q y' * (g a y' + 0)}} ≤ 0 := by
    rcases nonempty_finSuppProbSet (Y := Bool) with ⟨q₀, hq₀⟩
    refine csSup_le ⟨_, q₀, hq₀, rfl⟩ ?_
    rintro r ⟨q, hq, rfl⟩
    have hlow : BddBelow {v : ℝ | ∃ a ∈ (Set.univ : Set Bool),
        v = ∑' y', q y' * (g a y' + 0)} :=
      ⟨-1, fun v ⟨a, _, hv⟩ ↦ hv ▸ (abs_le.mp
        (abs_tsum_mul_le_of_mem_finSuppProbSet hq fun y' ↦ by
          simpa using hg_bdd a y')).1⟩
    have htrue := csInf_le hlow ⟨true, trivial, rfl⟩
    have hfalse := csInf_le hlow ⟨false, trivial, rfl⟩
    have hsum_zero :
        (∑' y' : Bool, q y' * (g true y' + 0)) +
          (∑' y' : Bool, q y' * (g false y' + 0)) = 0 := by
      rw [tsum_fintype, tsum_fintype, Fintype.sum_bool, Fintype.sum_bool]
      dsimp only [g]
      simp only [↓reduceIte, Bool.true_eq_false, Bool.false_eq_true, add_zero]
      ring
    linarith
  have hφ_le : ∀ y : Bool, φ ⟨fun a ↦ g a y, continuous_of_discreteTopology⟩ ≤ 0 := fun y ↦ by
    have hy := (hmin y).trans hsup_le
    linarith
  obtain ⟨μ, hprob, hreg, hint, _⟩ := exists_regular_probMeasure_of_mem_radonProbStates hφ
  refine ⟨hpure, φ, hφ, hφ_le, μ, hprob, hreg, fun y ↦ ?_⟩
  have heq := hint ⟨fun a ↦ g a y, continuous_of_discreteTopology⟩
  exact heq.le.trans (hφ_le y)

end Witness

end ProbabilityTheory
