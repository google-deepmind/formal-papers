module

public import PaperLib.Topology.Coarse.AssouadNagataProduct
public import PaperLib.Topology.FixedPoint.ComparisonFunction
public import PaperLib.Topology.FixedPoint.WeakContraction

import PaperLib.Topology.FixedPoint.Maia
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Uniformly Discrete Completeness, $\alpha$–$\psi$ Contractions, and Common Fixed Points

This module develops four reusable fixed-point and metric-topology components on top of
`PaperLib.Topology.Coarse.AssouadNagataProduct`,
`PaperLib.Topology.FixedPoint.ComparisonFunction`, and
`PaperLib.Topology.FixedPoint.WeakContraction`:

1. **Uniformly discrete completeness and stabilization**: equivalence of
   `Metric.IsUniformlyDiscreteSpace` with strict separation, automatic uniform discreteness of
   finite metric spaces, discrete topology, eventual constancy of Cauchy and convergent sequences,
   and completeness of uniformly discrete metric spaces and their subsets.
2. **Samet–Vetro–Vetro $\Psi$-class and $\alpha$–$\psi$ admissible contractions**: the control class
   `IsSametPsi`, bridge to `IsCComparisonFunction` and `IsComparisonFunction`, admissibility
   `IsAlphaAdmissible`, `IsAlphaPsiContraction`, Samet–Vetro–Vetro fixed-point theorems under
   continuity, sequential $\alpha$-regularity, or uniform discreteness, and separation witnesses.
3. **Dass–Gupta rational contractions**: `IsDassGuptaContraction`, unique fixed points on complete
   nonempty metric spaces (without continuity) and on uniformly discrete spaces, plus a
   discontinuous non-Banach witness.
4. **Jungck common fixed-point theorems**: Jungck's 1976 common fixed-point theorem for commuting
   maps with continuous $f$ on complete metric spaces, and its uniformly discrete /
   `Function.WeaklyCompatible` strengthening without completeness or continuity.

## Main declarations

- `Metric.isUniformlyDiscreteSpace_iff_lt`, `Metric.isUniformlyDiscreteSpace_iff_lt_imp_eq`,
  `Metric.isUniformlyDiscreteSpace_of_finite`, `Metric.IsUniformlyDiscreteSpace.discreteTopology`,
  `Metric.IsUniformlyDiscreteSpace.eventually_eq_of_cauchySeq`,
  `Metric.IsUniformlyDiscreteSpace.eventually_eq_of_tendsto`,
  `Metric.IsUniformlyDiscreteSpace.completeSpace`, `Metric.IsUniformlyDiscreteSpace.isComplete`.
- `IsSametPsi`, `IsSametPsi.isCComparisonFunction`, `IsSametPsi.isComparisonFunction`,
  `IsSametPsi.continuousWithinAt_zero`, `IsAlphaAdmissible`, `IsAlphaPsiContraction`,
  `IsAlphaPsiContraction.cauchySeq_iterate`,
  `IsAlphaPsiContraction.exists_isFixedPt_of_continuous`,
  `IsAlphaPsiContraction.exists_isFixedPt_of_seq_alpha`,
  `IsAlphaPsiContraction.exists_isFixedPt_of_isUniformlyDiscreteSpace`.
- `IsDassGuptaContraction`, `IsDassGuptaContraction.cauchySeq_iterate`,
  `IsDassGuptaContraction.existsUnique_fixedPt`, `IsDassGuptaContraction.fixedPoint`,
  `IsDassGuptaContraction.existsUnique_fixedPt_of_isUniformlyDiscreteSpace`,
  `dassGuptaDiscontinuousMap`.
- `jungck_existsUnique_commonFixedPt`,
  `jungck_existsUnique_commonFixedPt_of_isUniformlyDiscreteSpace`.

## References

* Laurence Boxer, *Remarks on Fixed Point Assertions in Digital Topology, 8*, arXiv:2401.10203
  (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

section UniformlyDiscreteCompleteness

open Filter Set
open scoped Topology

namespace Metric

/-- A pseudometric space is uniformly discrete if and only if there exists $\varepsilon > 0$ such
that $\varepsilon < d(x, y)$ for all distinct $x, y$. -/
theorem isUniformlyDiscreteSpace_iff_lt {X : Type*} [PseudoMetricSpace X] :
    IsUniformlyDiscreteSpace X ↔ ∃ ε > 0, ∀ x y : X, x ≠ y → ε < dist x y := by
  rw [isUniformlyDiscreteSpace_iff]
  refine ⟨fun ⟨δ, hδ, h⟩ ↦ ⟨δ / 2, half_pos hδ, fun x y hxy ↦ lt_of_lt_of_le (half_lt_self hδ)
    (h x y hxy)⟩, fun ⟨ε, hε, h⟩ ↦ ⟨ε, hε, fun x y hxy ↦ (h x y hxy).le⟩⟩

/-- A metric space is uniformly discrete if and only if there exists $\varepsilon > 0$ such that
$d(x, y) < \varepsilon$ implies $x = y$. -/
theorem isUniformlyDiscreteSpace_iff_lt_imp_eq {X : Type*} [MetricSpace X] :
    IsUniformlyDiscreteSpace X ↔ ∃ ε > 0, ∀ x y : X, dist x y < ε → x = y := by
  rw [isUniformlyDiscreteSpace_iff]
  constructor
  · rintro ⟨δ, hδ, h⟩
    exact ⟨δ, hδ, fun x y hlt ↦ by_contra fun hne ↦ (h x y hne).not_gt hlt⟩
  · rintro ⟨ε, hε, h⟩
    refine ⟨ε, hε, fun x y hxy ↦ ?_⟩
    by_contra hlt
    exact hxy (h x y (not_le.mp hlt))

/-- Every finite metric space is uniformly discrete. -/
theorem isUniformlyDiscreteSpace_of_finite (X : Type*) [MetricSpace X] [Finite X] :
    IsUniformlyDiscreteSpace X := by
  classical
  cases isEmpty_or_nonempty X with
  | inl _ => exact isUniformlyDiscreteSpace_iff.mpr ⟨1, zero_lt_one, fun x ↦ isEmptyElim x⟩
  | inr _ =>
    let _ : Fintype X := Fintype.ofFinite X
    let offDiag : Finset (X × X) := Finset.univ.filter fun p : X × X ↦ p.1 ≠ p.2
    cases offDiag.eq_empty_or_nonempty with
    | inl hemp =>
      refine isUniformlyDiscreteSpace_iff.mpr ⟨1, zero_lt_one, fun x y hne ↦ ?_⟩
      have hmem : (x, y) ∈ offDiag := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
      rw [hemp] at hmem
      exact absurd hmem (Finset.notMem_empty _)
    | inr hne =>
      let δ : ℝ := offDiag.inf' hne fun p ↦ dist p.1 p.2
      have hδ : 0 < δ := (Finset.lt_inf'_iff hne).mpr fun p hp ↦
        dist_pos.mpr (Finset.mem_filter.mp hp).2
      refine isUniformlyDiscreteSpace_iff.mpr ⟨δ, hδ, fun x y hxy ↦ ?_⟩
      exact Finset.inf'_le (fun p : X × X ↦ dist p.1 p.2)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ (x, y), hxy⟩)

/-- Every uniformly discrete metric space has discrete topology. -/
theorem IsUniformlyDiscreteSpace.discreteTopology {X : Type*} [MetricSpace X]
    (hX : IsUniformlyDiscreteSpace X) : DiscreteTopology X := by
  obtain ⟨ε, hε, hlt⟩ := isUniformlyDiscreteSpace_iff_lt_imp_eq.mp hX
  refine discreteTopology_iff_isOpen_singleton.mpr fun x ↦ ?_
  have heq : ({x} : Set X) = Metric.ball x ε := by
    ext y
    simp only [mem_singleton_iff, Metric.mem_ball]
    exact ⟨fun hy ↦ hy ▸ by simpa using hε, fun hy ↦ hlt y x hy⟩
  rw [heq]
  exact Metric.isOpen_ball

/-- Every Cauchy sequence in a uniformly discrete metric space is eventually constant. -/
theorem IsUniformlyDiscreteSpace.eventually_eq_of_cauchySeq {X : Type*} [MetricSpace X]
    (hX : IsUniformlyDiscreteSpace X) {x : ℕ → X} (hx : CauchySeq x) :
    ∃ N : ℕ, ∀ n ≥ N, x n = x N := by
  obtain ⟨ε, hε, hlt⟩ := isUniformlyDiscreteSpace_iff_lt_imp_eq.mp hX
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hx ε hε
  exact ⟨N, fun n hn ↦ hlt (x n) (x N) (hN n hn N le_rfl)⟩

/-- Every convergent sequence in a uniformly discrete metric space is eventually equal to its limit.
-/
theorem IsUniformlyDiscreteSpace.eventually_eq_of_tendsto {X : Type*} [MetricSpace X]
    (hX : IsUniformlyDiscreteSpace X) {x : ℕ → X} {l : X} (hx : Tendsto x atTop (𝓝 l)) :
    ∃ N : ℕ, ∀ n ≥ N, x n = l := by
  obtain ⟨ε, hε, hlt⟩ := isUniformlyDiscreteSpace_iff_lt_imp_eq.mp hX
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hx ε hε
  exact ⟨N, fun n hn ↦ hlt (x n) l (hN n hn)⟩

/-- Every uniformly discrete metric space is complete. -/
theorem IsUniformlyDiscreteSpace.completeSpace {X : Type*} [MetricSpace X]
    (hX : IsUniformlyDiscreteSpace X) : CompleteSpace X := by
  refine Metric.complete_of_cauchySeq_tendsto fun x hx ↦ ?_
  obtain ⟨N, hN⟩ := hX.eventually_eq_of_cauchySeq hx
  refine ⟨x N, tendsto_atTop_of_eventually_const fun n hn ↦ hN n hn⟩

/-- Every subset of a uniformly discrete metric space is complete. -/
theorem IsUniformlyDiscreteSpace.isComplete {X : Type*} [MetricSpace X]
    (hX : IsUniformlyDiscreteSpace X) (s : Set X) : IsComplete s :=
  completeSpace_coe_iff_isComplete.mp (hX.subtype s).completeSpace

end Metric

end UniformlyDiscreteCompleteness

section SametPsiClass

open Set Filter
open scoped Topology

variable {ψ : ℝ → ℝ}

/-- A function $\psi : \mathbb{R} \to \mathbb{R}$ belongs to the *Samet–Vetro–Vetro class $\Psi$*
(`IsSametPsi ψ`) if it maps $[0, \infty)$ into $[0, \infty)$, is nondecreasing on $[0, \infty)$, and
there exist $k_0 \in \mathbb{N}$, $a \in (0, 1)$, and a summable nonnegative sequence
$(\nu_k)_{k \ge 0}$ such that $\psi^{[k+1]}(t) \le a \psi^{[k]}(t) + \nu_k$ for all $k \ge k_0$
and $t \ge 0$. -/
def IsSametPsi (ψ : ℝ → ℝ) : Prop :=
  MapsTo ψ (Ici 0) (Ici 0) ∧ MonotoneOn ψ (Ici 0) ∧
    ∃ (k₀ : ℕ) (a : ℝ) (ν : ℕ → ℝ), 0 < a ∧ a < 1 ∧ (∀ k, 0 ≤ ν k) ∧ Summable ν ∧
      ∀ k ≥ k₀, ∀ t ≥ 0, (ψ^[k + 1]) t ≤ a * (ψ^[k]) t + ν k

/-- Unfolding identity for `IsSametPsi ψ`. -/
lemma isSametPsi_def (ψ : ℝ → ℝ) :
    IsSametPsi ψ = (MapsTo ψ (Ici 0) (Ici 0) ∧ MonotoneOn ψ (Ici 0) ∧
      ∃ (k₀ : ℕ) (a : ℝ) (ν : ℕ → ℝ), 0 < a ∧ a < 1 ∧ (∀ k, 0 ≤ ν k) ∧ Summable ν ∧
        ∀ k ≥ k₀, ∀ t ≥ 0, (ψ^[k + 1]) t ≤ a * (ψ^[k]) t + ν k) :=
  rfl

/-- Unfolding characterization of `IsSametPsi ψ`. -/
@[grind =]
lemma isSametPsi_iff : IsSametPsi ψ ↔
    MapsTo ψ (Ici 0) (Ici 0) ∧ MonotoneOn ψ (Ici 0) ∧
      ∃ (k₀ : ℕ) (a : ℝ) (ν : ℕ → ℝ), 0 < a ∧ a < 1 ∧ (∀ k, 0 ≤ ν k) ∧ Summable ν ∧
        ∀ k ≥ k₀, ∀ t ≥ 0, (ψ^[k + 1]) t ≤ a * (ψ^[k]) t + ν k :=
  Iff.rfl

/-- Every Samet–Vetro–Vetro function maps $[0, \infty)$ into $[0, \infty)$. -/
lemma IsSametPsi.mapsTo (hψ : IsSametPsi ψ) : MapsTo ψ (Ici 0) (Ici 0) :=
  hψ.1

/-- Every Samet–Vetro–Vetro function is nondecreasing on $[0, \infty)$. -/
lemma IsSametPsi.monotoneOn (hψ : IsSametPsi ψ) : MonotoneOn ψ (Ici 0) :=
  hψ.2.1

/-- Every Samet–Vetro–Vetro function is nonnegative on $[0, \infty)$. -/
lemma IsSametPsi.apply_nonneg (hψ : IsSametPsi ψ) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ ψ t :=
  hψ.1 ht

/-- Every iterate of a Samet–Vetro–Vetro function is nonnegative on $[0, \infty)$. -/
lemma IsSametPsi.iterate_nonneg (hψ : IsSametPsi ψ) (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ (ψ^[n]) t :=
  (hψ.1.iterate n) ht

private lemma monotoneOn_iterate_nonneg {φ : ℝ → ℝ} (hmaps : MapsTo φ (Ici 0) (Ici 0))
    (hmono : MonotoneOn φ (Ici 0)) (n : ℕ) : MonotoneOn (φ^[n]) (Ici 0) := by
  induction n with
  | zero => exact monotoneOn_id
  | succ k ih =>
    intro x hx y hy hxy
    simp only [Function.iterate_succ_apply']
    exact hmono (hmaps.iterate k hx) (hmaps.iterate k hy) (ih hx hy hxy)

/-- Every iterate of a Samet–Vetro–Vetro function is nondecreasing on $[0, \infty)$. -/
theorem IsSametPsi.monotoneOn_iterate (hψ : IsSametPsi ψ) (n : ℕ) :
    MonotoneOn (ψ^[n]) (Ici 0) :=
  monotoneOn_iterate_nonneg hψ.1 hψ.2.1 n

private lemma eqOn_iterate_nonneg {φ₁ φ₂ : ℝ → ℝ} (hmaps : MapsTo φ₁ (Ici 0) (Ici 0))
    (heq : EqOn φ₁ φ₂ (Ici 0)) (n : ℕ) : EqOn (φ₁^[n]) (φ₂^[n]) (Ici 0) := by
  induction n with
  | zero => intro _ _; rfl
  | succ k ih =>
    intro x hx
    simp only [Function.iterate_succ_apply', ← ih hx]
    exact heq (hmaps.iterate k hx)

/-- Congruence of `IsSametPsi` under pointwise agreement on $[0, \infty)$. -/
theorem IsSametPsi.congr {ψ₁ ψ₂ : ℝ → ℝ} (hψ : IsSametPsi ψ₁) (heq : EqOn ψ₁ ψ₂ (Ici 0)) :
    IsSametPsi ψ₂ := by
  obtain ⟨hmaps, hmono, k₀, a, ν, ha0, ha1, hν, hsum, hbound⟩ := hψ
  refine ⟨hmaps.congr heq, hmono.congr heq, k₀, a, ν, ha0, ha1, hν, hsum, fun k hk t ht ↦ ?_⟩
  rw [← eqOn_iterate_nonneg hmaps heq (k + 1) ht, ← eqOn_iterate_nonneg hmaps heq k ht]
  exact hbound k hk t ht

/-- Two real functions agreeing on $[0, \infty)$ satisfy `IsSametPsi` simultaneously. -/
theorem isSametPsi_congr {ψ₁ ψ₂ : ℝ → ℝ} (heq : EqOn ψ₁ ψ₂ (Ici 0)) :
    IsSametPsi ψ₁ ↔ IsSametPsi ψ₂ :=
  ⟨fun h ↦ h.congr heq, fun h ↦ h.congr heq.symm⟩

/-- Every Samet–Vetro–Vetro function $\psi \in \Psi$ is a Berinde $(c)$-comparison function. -/
theorem IsSametPsi.isCComparisonFunction (hψ : IsSametPsi ψ) : IsCComparisonFunction ψ := by
  obtain ⟨hmaps, hmono, k₀, a, ν, _, ha1, hν, hsum, hbound⟩ := hψ
  rw [isCComparisonFunction_iff]
  refine ⟨hmaps, hmono, fun t ht ↦ ?_⟩
  exact summable_of_eventually_le_mul_add (fun k ↦ (hmaps.iterate k) ht) hν hsum ha1
    fun k hk ↦ hbound k hk t ht

/-- Every Samet–Vetro–Vetro function $\psi \in \Psi$ is a Matkowski–Rus comparison function. -/
theorem IsSametPsi.isComparisonFunction (hψ : IsSametPsi ψ) : IsComparisonFunction ψ :=
  hψ.isCComparisonFunction.isComparisonFunction

/-- Every Samet–Vetro–Vetro function vanishes at $0$. -/
theorem IsSametPsi.map_zero (hψ : IsSametPsi ψ) : ψ 0 = 0 :=
  hψ.isComparisonFunction.map_zero

/-- Every iterate of a Samet–Vetro–Vetro function vanishes at $0$. -/
theorem IsSametPsi.iterate_zero (hψ : IsSametPsi ψ) (n : ℕ) : (ψ^[n]) 0 = 0 :=
  hψ.isComparisonFunction.iterate_zero n

/-- For every $\psi \in \Psi$ and $t \ge 0$, the iterates $\psi^{[n]}(t)$ converge to $0$. -/
theorem IsSametPsi.tendsto_iterate (hψ : IsSametPsi ψ) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun n ↦ (ψ^[n]) t) atTop (𝓝 0) :=
  hψ.isComparisonFunction.tendsto_iterate_of_nonneg ht

/-- Every Samet–Vetro–Vetro function satisfies $\psi(t) < t$ for all $t > 0$. -/
theorem IsSametPsi.apply_lt_self (hψ : IsSametPsi ψ) {t : ℝ} (ht : 0 < t) : ψ t < t :=
  hψ.isComparisonFunction.apply_lt_self ht

/-- Every Samet–Vetro–Vetro function satisfies $\psi(t) \le t$ for all $t \ge 0$. -/
theorem IsSametPsi.apply_le_self (hψ : IsSametPsi ψ) {t : ℝ} (ht : 0 ≤ t) : ψ t ≤ t :=
  hψ.isComparisonFunction.apply_le_self ht

/-- Every Samet–Vetro–Vetro function is continuous at $0$ within $[0, \infty)$. -/
theorem IsSametPsi.continuousWithinAt_zero (hψ : IsSametPsi ψ) :
    ContinuousWithinAt ψ (Ici 0) 0 := by
  rw [ContinuousWithinAt, hψ.map_zero]
  exact hψ.isComparisonFunction.tendsto_nhdsWithin_zero

/-- The iterate series $\sum_{n=0}^\infty \psi^{[n]}(t)$ converges for every $t \ge 0$. -/
theorem IsSametPsi.summable_iterate (hψ : IsSametPsi ψ) {t : ℝ} (ht : 0 ≤ t) :
    Summable (fun n ↦ (ψ^[n]) t) :=
  hψ.isCComparisonFunction.summable_iterate ht

/-- The shifted iterate series $\sum_{n=0}^\infty \psi^{[n+1]}(t)$ converges for every $t \ge 0$.
-/
theorem IsSametPsi.summable_iterate_succ (hψ : IsSametPsi ψ) {t : ℝ} (ht : 0 ≤ t) :
    Summable (fun n ↦ (ψ^[n + 1]) t) :=
  (summable_nat_add_iff 1).mpr (hψ.summable_iterate ht)

/-- For every $c \in [0, 1)$, the linear map $t \mapsto c t$ belongs to the Samet–Vetro–Vetro
class $\Psi$. -/
theorem isSametPsi_const_mul {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) :
    IsSametPsi (fun t ↦ c * t) := by
  refine ⟨fun t (ht : 0 ≤ t) ↦ mul_nonneg hc0 ht, (monotone_id.const_mul hc0).monotoneOn (Ici 0),
    0, max c (1 / 2), fun _ ↦ 0, by positivity, max_lt hc1 (by norm_num), fun _ ↦ le_rfl,
    summable_zero, fun k _ t ht ↦ ?_⟩
  simp only [const_mul_iterate, pow_succ', mul_assoc, add_zero]
  exact mul_le_mul_of_nonneg_right (le_max_left _ _) (mul_nonneg (pow_nonneg hc0 k) ht)

/-- The identity map on $\mathbb{R}$ does not belong to `IsSametPsi`. -/
theorem not_isSametPsi_id : ¬ IsSametPsi id := fun h ↦
  not_isComparisonFunction_id h.isComparisonFunction

/-- The rational comparison function `ratComparison` ($t \mapsto t / (t + 1)$) does not belong to
`IsSametPsi`. -/
theorem not_isSametPsi_ratComparison : ¬ IsSametPsi ratComparison := fun h ↦
  not_isCComparisonFunction_ratComparison h.isCComparisonFunction

/-- Non-vacuity witness: there exists a function satisfying `IsSametPsi`. -/
theorem exists_isSametPsi : ∃ ψ : ℝ → ℝ, IsSametPsi ψ :=
  ⟨fun t ↦ (1 / 2 : ℝ) * t, isSametPsi_const_mul (by norm_num) (by norm_num)⟩

/-- Non-tautology witness: there exists a Matkowski–Rus comparison function failing `IsSametPsi`.
-/
theorem exists_not_isSametPsi : ∃ ψ : ℝ → ℝ, ¬ IsSametPsi ψ :=
  ⟨ratComparison, not_isSametPsi_ratComparison⟩

end SametPsiClass

section AlphaPsiContractions

open Set Filter Function
open scoped Topology

/-- A self-mapping $T : X \to X$ is *$\alpha$-admissible* with respect to $\alpha : X \times X \to
\mathbb{R}$ if $1 \le \alpha(x, y)$ implies $1 \le \alpha(Tx, Ty)$ for all $x, y \in X$. -/
def IsAlphaAdmissible {X : Type*} (α : X → X → ℝ) (T : X → X) : Prop :=
  ∀ x y : X, 1 ≤ α x y → 1 ≤ α (T x) (T y)

/-- Unfolding identity for `IsAlphaAdmissible α T`. -/
lemma isAlphaAdmissible_def {X : Type*} (α : X → X → ℝ) (T : X → X) :
    IsAlphaAdmissible α T = (∀ x y : X, 1 ≤ α x y → 1 ≤ α (T x) (T y)) :=
  rfl

/-- Unfolding characterization of `IsAlphaAdmissible α T`. -/
@[grind =]
lemma isAlphaAdmissible_iff {X : Type*} {α : X → X → ℝ} {T : X → X} :
    IsAlphaAdmissible α T ↔ ∀ x y : X, 1 ≤ α x y → 1 ≤ α (T x) (T y) :=
  Iff.rfl

/-- Every $\alpha$-admissible map preserves $1 \le \alpha(T^{[n]} x, T^{[n]} y)$ along all iterates
$n \in \mathbb{N}$. -/
theorem IsAlphaAdmissible.iterate {X : Type*} {α : X → X → ℝ} {T : X → X}
    (h : IsAlphaAdmissible α T) {x y : X} (hxy : 1 ≤ α x y) (n : ℕ) :
    1 ≤ α (T^[n] x) (T^[n] y) := by
  induction n with
  | zero => simpa using hxy
  | succ k ih =>
    simp only [iterate_succ_apply']
    exact h _ _ ih

/-- Every self-map is $\alpha$-admissible for the constant weight $\alpha \equiv 1$. -/
@[simp]
theorem isAlphaAdmissible_const_one {X : Type*} (T : X → X) :
    IsAlphaAdmissible (fun _ _ : X ↦ (1 : ℝ)) T :=
  fun _ _ _ ↦ le_rfl

/-- The identity map is $\alpha$-admissible for any weight $\alpha$. -/
@[simp]
theorem isAlphaAdmissible_id {X : Type*} (α : X → X → ℝ) : IsAlphaAdmissible α id :=
  fun _ _ h ↦ h

/-- A self-mapping $T : X \to X$ on a pseudometric space is an *$\alpha$–$\psi$ contractive map*
if $\alpha : X \times X \to [0, \infty)$, $\psi \in \Psi$ (`IsSametPsi ψ`), and
$\alpha(x, y) d(Tx, Ty) \le \psi(d(x, y))$ for all $x, y \in X$. -/
def IsAlphaPsiContraction {X : Type*} [PseudoMetricSpace X] (α : X → X → ℝ) (ψ : ℝ → ℝ)
    (T : X → X) : Prop :=
  (∀ x y : X, 0 ≤ α x y) ∧ IsSametPsi ψ ∧ ∀ x y : X, α x y * dist (T x) (T y) ≤ ψ (dist x y)

/-- Unfolding identity for `IsAlphaPsiContraction α ψ T`. -/
lemma isAlphaPsiContraction_def {X : Type*} [PseudoMetricSpace X] (α : X → X → ℝ) (ψ : ℝ → ℝ)
    (T : X → X) :
    IsAlphaPsiContraction α ψ T =
      ((∀ x y : X, 0 ≤ α x y) ∧ IsSametPsi ψ ∧
        ∀ x y : X, α x y * dist (T x) (T y) ≤ ψ (dist x y)) :=
  rfl

/-- Unfolding characterization of `IsAlphaPsiContraction α ψ T`. -/
@[grind =]
lemma isAlphaPsiContraction_iff {X : Type*} [PseudoMetricSpace X] {α : X → X → ℝ} {ψ : ℝ → ℝ}
    {T : X → X} :
    IsAlphaPsiContraction α ψ T ↔
      (∀ x y : X, 0 ≤ α x y) ∧ IsSametPsi ψ ∧
        ∀ x y : X, α x y * dist (T x) (T y) ≤ ψ (dist x y) :=
  Iff.rfl

/-- The weight $\alpha$ of an $\alpha$–$\psi$ contraction is nonnegative everywhere. -/
lemma IsAlphaPsiContraction.alpha_nonneg {X : Type*} [PseudoMetricSpace X] {α : X → X → ℝ}
    {ψ : ℝ → ℝ} {T : X → X} (h : IsAlphaPsiContraction α ψ T) (x y : X) : 0 ≤ α x y :=
  h.1 x y

/-- The control function $\psi$ of an $\alpha$–$\psi$ contraction belongs to `IsSametPsi`. -/
lemma IsAlphaPsiContraction.isSametPsi {X : Type*} [PseudoMetricSpace X] {α : X → X → ℝ}
    {ψ : ℝ → ℝ} {T : X → X} (h : IsAlphaPsiContraction α ψ T) : IsSametPsi ψ :=
  h.2.1

/-- Contraction inequality $\alpha(x, y) d(Tx, Ty) \le \psi(d(x, y))$. -/
lemma IsAlphaPsiContraction.dist_le {X : Type*} [PseudoMetricSpace X] {α : X → X → ℝ}
    {ψ : ℝ → ℝ} {T : X → X} (h : IsAlphaPsiContraction α ψ T) (x y : X) :
    α x y * dist (T x) (T y) ≤ ψ (dist x y) :=
  h.2.2 x y

/-- Along an $\alpha$-admissible orbit starting from $x_0$ with $1 \le \alpha(x_0, T x_0)$, step
distances satisfy $d(T^{[n]} x_0, T^{[n+1]} x_0) \le \psi^{[n]}(d(x_0, T x_0))$. -/
theorem IsAlphaPsiContraction.dist_iterate_succ_le {X : Type*} [PseudoMetricSpace X]
    {α : X → X → ℝ} {ψ : ℝ → ℝ} {T : X → X} (h : IsAlphaPsiContraction α ψ T)
    (hadm : IsAlphaAdmissible α T) {x₀ : X} (hx₀ : 1 ≤ α x₀ (T x₀)) (n : ℕ) :
    dist (T^[n] x₀) (T^[n + 1] x₀) ≤ (ψ^[n]) (dist x₀ (T x₀)) := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hα : 1 ≤ α (T^[k] x₀) (T^[k + 1] x₀) := by
      rw [iterate_succ_apply]
      exact hadm.iterate hx₀ k
    have hstep : dist (T^[k + 1] x₀) (T^[k + 2] x₀) ≤ ψ (dist (T^[k] x₀) (T^[k + 1] x₀)) := by
      calc dist (T^[k + 1] x₀) (T^[k + 2] x₀)
          ≤ α (T^[k] x₀) (T^[k + 1] x₀) * dist (T (T^[k] x₀)) (T (T^[k + 1] x₀)) := by
            simpa only [iterate_succ_apply'] using le_mul_of_one_le_left dist_nonneg hα
        _ ≤ ψ (dist (T^[k] x₀) (T^[k + 1] x₀)) := h.dist_le _ _
    rw [iterate_succ_apply' ψ k _]
    exact hstep.trans (h.isSametPsi.monotoneOn dist_nonneg
      (h.isSametPsi.iterate_nonneg k dist_nonneg) ih)

/-- Every $\alpha$-admissible Picard orbit starting at $x_0$ with $1 \le \alpha(x_0, T x_0)$ is a
Cauchy sequence. -/
theorem IsAlphaPsiContraction.cauchySeq_iterate {X : Type*} [PseudoMetricSpace X]
    {α : X → X → ℝ} {ψ : ℝ → ℝ} {T : X → X} (h : IsAlphaPsiContraction α ψ T)
    (hadm : IsAlphaAdmissible α T) {x₀ : X} (hx₀ : 1 ≤ α x₀ (T x₀)) :
    CauchySeq (fun n ↦ T^[n] x₀) :=
  cauchySeq_of_dist_le_of_summable (fun n ↦ (ψ^[n]) (dist x₀ (T x₀)))
    (fun n ↦ h.dist_iterate_succ_le hadm hx₀ n) (h.isSametPsi.summable_iterate dist_nonneg)

/-- **Samet–Vetro–Vetro Fixed-Point Theorem (continuous case, 2012)**: on a complete metric space,
every continuous $\alpha$-admissible $\alpha$–$\psi$ contraction admitting $x_0$ with
$1 \le \alpha(x_0, T x_0)$ has a fixed point. -/
theorem IsAlphaPsiContraction.exists_isFixedPt_of_continuous {X : Type*} [MetricSpace X]
    [CompleteSpace X] {α : X → X → ℝ} {ψ : ℝ → ℝ} {T : X → X}
    (h : IsAlphaPsiContraction α ψ T) (hadm : IsAlphaAdmissible α T) {x₀ : X}
    (hx₀ : 1 ≤ α x₀ (T x₀)) (hcont : Continuous T) : ∃ u : X, IsFixedPt T u := by
  obtain ⟨u, hu⟩ := cauchySeq_tendsto_of_complete (h.cauchySeq_iterate hadm hx₀)
  exact ⟨u, isFixedPt_of_tendsto_iterate hu hcont.continuousAt⟩

/-- **Samet–Vetro–Vetro Fixed-Point Theorem (sequential $\alpha$-regularity case, 2012)**: on a
complete metric space, if $T$ is an $\alpha$-admissible $\alpha$–$\psi$ contraction admitting $x_0$
with $1 \le \alpha(x_0, T x_0)$, and $\alpha$ satisfies sequential regularity along convergent
chains $1 \le \alpha(x_n, x_{n+1})$ with $x_n \to u$, then $T$ has a fixed point. -/
theorem IsAlphaPsiContraction.exists_isFixedPt_of_seq_alpha {X : Type*} [MetricSpace X]
    [CompleteSpace X] {α : X → X → ℝ} {ψ : ℝ → ℝ} {T : X → X}
    (h : IsAlphaPsiContraction α ψ T) (hadm : IsAlphaAdmissible α T) {x₀ : X}
    (hx₀ : 1 ≤ α x₀ (T x₀))
    (hreg : ∀ (x : ℕ → X) (u : X),
      (∀ n, 1 ≤ α (x n) (x (n + 1))) → Tendsto x atTop (𝓝 u) →
        ∀ᶠ n in atTop, 1 ≤ α (x n) u) :
    ∃ u : X, IsFixedPt T u := by
  obtain ⟨u, hu⟩ := cauchySeq_tendsto_of_complete (h.cauchySeq_iterate hadm hx₀)
  have hchain : ∀ n : ℕ, 1 ≤ α (T^[n] x₀) (T^[n + 1] x₀) := fun n ↦ by
    rw [iterate_succ_apply]
    exact hadm.iterate hx₀ n
  have hev := hreg (fun n ↦ T^[n] x₀) u hchain hu
  have hbound : ∀ᶠ n in atTop, dist u (T u) ≤ dist u (T^[n + 1] x₀) + ψ (dist (T^[n] x₀) u) := by
    filter_upwards [hev] with n hn
    have htri : dist u (T u) ≤ dist u (T^[n + 1] x₀) + dist (T^[n + 1] x₀) (T u) :=
      dist_triangle _ _ _
    have hcontr : dist (T^[n + 1] x₀) (T u) ≤ ψ (dist (T^[n] x₀) u) := by
      calc dist (T^[n + 1] x₀) (T u)
          ≤ α (T^[n] x₀) u * dist (T (T^[n] x₀)) (T u) := by
            simpa only [iterate_succ_apply'] using le_mul_of_one_le_left dist_nonneg hn
        _ ≤ ψ (dist (T^[n] x₀) u) := h.dist_le _ _
    linarith
  have hdist0 : Tendsto (fun n ↦ dist (T^[n] x₀) u) atTop (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.mp hu
  have hdist1 : Tendsto (fun n ↦ dist u (T^[n + 1] x₀)) atTop (𝓝 0) := by
    have hs := (tendsto_add_atTop_iff_nat 1).mpr hdist0
    simpa only [dist_comm] using hs
  have hψ0 : Tendsto (fun n ↦ ψ (dist (T^[n] x₀) u)) atTop (𝓝 0) := by
    have hct := h.isSametPsi.continuousWithinAt_zero
    rw [ContinuousWithinAt, h.isSametPsi.map_zero] at hct
    exact hct.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hdist0
      (Eventually.of_forall fun _ ↦ dist_nonneg))
  have hrhs : Tendsto (fun n ↦ dist u (T^[n + 1] x₀) + ψ (dist (T^[n] x₀) u)) atTop (𝓝 0) := by
    simpa only [add_zero] using hdist1.add hψ0
  exact ⟨u, (dist_le_zero.mp (le_of_tendsto_of_tendsto tendsto_const_nhds hrhs hbound)).symm⟩

/-- **Samet–Vetro–Vetro Fixed-Point Theorem on Uniformly Discrete Metric Spaces**: on any
uniformly discrete metric space (without assuming completeness, continuity of $T$, or sequential
$\alpha$-regularity), every $\alpha$-admissible $\alpha$–$\psi$ contraction admitting $x_0$ with
$1 \le \alpha(x_0, T x_0)$ has a fixed point (realized along the Picard orbit of $x_0$). -/
theorem IsAlphaPsiContraction.exists_isFixedPt_of_isUniformlyDiscreteSpace {X : Type*}
    [MetricSpace X] (hX : Metric.IsUniformlyDiscreteSpace X) {α : X → X → ℝ} {ψ : ℝ → ℝ}
    {T : X → X} (h : IsAlphaPsiContraction α ψ T) (hadm : IsAlphaAdmissible α T) {x₀ : X}
    (hx₀ : 1 ≤ α x₀ (T x₀)) : ∃ u : X, IsFixedPt T u := by
  obtain ⟨N, hN⟩ := h.cauchySeq_iterate hadm hx₀ |> hX.eventually_eq_of_cauchySeq
  refine ⟨T^[N] x₀, ?_⟩
  change T (T^[N] x₀) = T^[N] x₀
  rw [← iterate_succ_apply' T N x₀]
  exact hN (N + 1) (Nat.le_succ N)

end AlphaPsiContractions

section DassGuptaContractions

open Filter Function
open scoped Topology NNReal

/-- A self-mapping $T : X \to X$ on a pseudometric space is a *Dass–Gupta rational contraction*
with coefficients $a, b \ge 0$, $a + b < 1$, if
$$d(Tx, Ty) \le \frac{a \, d(y, Ty) [1 + d(x, Tx)]}{1 + d(x, y)} + b \, d(x, y)$$
for all $x, y \in X$. -/
def IsDassGuptaContraction {X : Type*} [PseudoMetricSpace X] (a b : ℝ) (T : X → X) : Prop :=
  0 ≤ a ∧ 0 ≤ b ∧ a + b < 1 ∧
    ∀ x y : X, dist (T x) (T y) ≤
      a * dist y (T y) * (1 + dist x (T x)) / (1 + dist x y) + b * dist x y

/-- Unfolding identity for `IsDassGuptaContraction a b T`. -/
lemma isDassGuptaContraction_def {X : Type*} [PseudoMetricSpace X] (a b : ℝ) (T : X → X) :
    IsDassGuptaContraction a b T =
      (0 ≤ a ∧ 0 ≤ b ∧ a + b < 1 ∧
        ∀ x y : X, dist (T x) (T y) ≤
          a * dist y (T y) * (1 + dist x (T x)) / (1 + dist x y) + b * dist x y) :=
  rfl

/-- Unfolding characterization of `IsDassGuptaContraction a b T`. -/
@[grind =]
lemma isDassGuptaContraction_iff {X : Type*} [PseudoMetricSpace X] {a b : ℝ} {T : X → X} :
    IsDassGuptaContraction a b T ↔
      0 ≤ a ∧ 0 ≤ b ∧ a + b < 1 ∧
        ∀ x y : X, dist (T x) (T y) ≤
          a * dist y (T y) * (1 + dist x (T x)) / (1 + dist x y) + b * dist x y :=
  Iff.rfl

namespace IsDassGuptaContraction

/-- Every Banach $b$-contraction ($0 \le b < 1$) is a Dass–Gupta rational contraction with
$(a, b) = (0, b)$. -/
theorem of_dist_le_mul {X : Type*} [PseudoMetricSpace X] {b : ℝ} {T : X → X}
    (hb0 : 0 ≤ b) (hb1 : b < 1) (hT : ∀ x y : X, dist (T x) (T y) ≤ b * dist x y) :
    IsDassGuptaContraction 0 b T := by
  refine ⟨le_rfl, hb0, by linarith, fun x y ↦ ?_⟩
  simpa using hT x y

/-- Every Banach `ContractingWith` self-map on a metric space is a Dass–Gupta rational contraction.
-/
theorem _root_.ContractingWith.isDassGuptaContraction {X : Type*} [MetricSpace X] {K : ℝ≥0}
    {T : X → X} (hT : ContractingWith K T) : IsDassGuptaContraction 0 (K : ℝ) T :=
  IsDassGuptaContraction.of_dist_le_mul K.coe_nonneg (NNReal.coe_lt_one.mpr hT.1) hT.dist_le_mul

/-- One-step contraction inequality $d(Tx, T(Tx)) \le \frac{b}{1 - a} d(x, Tx)$ for a Dass–Gupta
rational contraction. -/
theorem step_dist_le {X : Type*} [PseudoMetricSpace X] {a b : ℝ} {T : X → X}
    (h : IsDassGuptaContraction a b T) (x : X) :
    dist (T x) (T (T x)) ≤ b / (1 - a) * dist x (T x) := by
  obtain ⟨ha0, hb0, hab, hdist⟩ := h
  have h1a : 0 < 1 - a := by linarith
  have hden : 0 < 1 + dist x (T x) := by linarith [dist_nonneg (x := x) (y := T x)]
  have hx := hdist x (T x)
  have hsimp : a * dist (T x) (T (T x)) * (1 + dist x (T x)) / (1 + dist x (T x)) =
      a * dist (T x) (T (T x)) := by
    rw [mul_div_cancel_right₀ _ hden.ne']
  rw [hsimp] at hx
  rw [div_mul_eq_mul_div, le_div_iff₀ h1a]
  linarith

/-- Every Picard orbit of a Dass–Gupta rational contraction on a pseudometric space is a Cauchy
sequence. -/
theorem cauchySeq_iterate {X : Type*} [PseudoMetricSpace X] {a b : ℝ} {T : X → X}
    (h : IsDassGuptaContraction a b T) (x₀ : X) : CauchySeq (fun n ↦ T^[n] x₀) := by
  have ha0 : 0 ≤ a := h.1
  have hb0 : 0 ≤ b := h.2.1
  have hab : a + b < 1 := h.2.2.1
  have h1a : 0 < 1 - a := by linarith
  have hr0 : 0 ≤ b / (1 - a) := div_nonneg hb0 h1a.le
  have hr1 : b / (1 - a) < 1 := (div_lt_one h1a).mpr (by linarith)
  exact cauchySeq_of_step_decay hr0 hr1 (fun _ ↦ le_rfl) fun k ↦ by
    simpa only [iterate_succ_apply'] using h.step_dist_le (T^[k] x₀)

variable {X : Type*} [MetricSpace X] {a b : ℝ} {T : X → X}

/-- A Dass–Gupta rational contraction on a metric space has at most one fixed point. -/
theorem eq_of_isFixedPt (h : IsDassGuptaContraction a b T) {p q : X} (hp : IsFixedPt T p)
    (hq : IsFixedPt T q) : p = q := by
  obtain ⟨ha0, hb0, hab, hdist⟩ := h
  have hle : dist p q ≤ b * dist p q := by
    have hpq := hdist p q
    rw [hp.eq, hq.eq, dist_self, mul_zero, zero_mul, zero_div, zero_add] at hpq
    exact hpq
  exact dist_le_zero.mp (by nlinarith [dist_nonneg (x := p) (y := q)])

/-- Any limit of a Picard orbit of a Dass–Gupta rational contraction on a metric space is a fixed
point of $T$, without requiring continuity of $T$. -/
theorem isFixedPt_of_tendsto_iterate (h : IsDassGuptaContraction a b T) {x₀ p : X}
    (hp : Tendsto (fun n ↦ T^[n] x₀) atTop (𝓝 p)) : IsFixedPt T p := by
  obtain ⟨ha0, hb0, hab, hdist⟩ := h
  have hbound : ∀ n : ℕ, dist (T^[n + 1] x₀) (T p) ≤
      a * dist p (T p) * (1 + dist (T^[n] x₀) (T^[n + 1] x₀)) / (1 + dist (T^[n] x₀) p) +
        b * dist (T^[n] x₀) p := fun n ↦ by
    simpa only [iterate_succ_apply'] using hdist (T^[n] x₀) p
  have hdist0 : Tendsto (fun n ↦ dist (T^[n] x₀) p) atTop (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.mp hp
  have hdist1 : Tendsto (fun n ↦ dist (T^[n + 1] x₀) p) atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat 1).mpr hdist0
  have hstep0 : Tendsto (fun n ↦ dist (T^[n] x₀) (T^[n + 1] x₀)) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ dist_triangle_right _ _ _)
      (by simpa only [add_zero] using hdist0.add hdist1)
  have hlhs : Tendsto (fun n ↦ dist (T^[n + 1] x₀) (T p)) atTop (𝓝 (dist p (T p))) :=
    ((tendsto_add_atTop_iff_nat 1).mpr hp).dist tendsto_const_nhds
  have hrhs : Tendsto
      (fun n ↦ a * dist p (T p) * (1 + dist (T^[n] x₀) (T^[n + 1] x₀)) / (1 + dist (T^[n] x₀) p) +
        b * dist (T^[n] x₀) p) atTop (𝓝 (a * dist p (T p))) := by
    have hnum : Tendsto
        (fun n ↦ a * dist p (T p) * (1 + dist (T^[n] x₀) (T^[n + 1] x₀))) atTop
        (𝓝 (a * dist p (T p) * (1 + 0))) :=
      tendsto_const_nhds.mul (tendsto_const_nhds.add hstep0)
    have hden : Tendsto (fun n ↦ 1 + dist (T^[n] x₀) p) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add hdist0
    have hdiv : Tendsto
        (fun n ↦ a * dist p (T p) * (1 + dist (T^[n] x₀) (T^[n + 1] x₀)) /
          (1 + dist (T^[n] x₀) p)) atTop (𝓝 (a * dist p (T p) * (1 + 0) / (1 + 0))) :=
      hnum.div hden (by norm_num)
    have hmul : Tendsto (fun n ↦ b * dist (T^[n] x₀) p) atTop (𝓝 (b * 0)) :=
      tendsto_const_nhds.mul hdist0
    simpa only [add_zero, mul_one, div_one, mul_zero] using hdiv.add hmul
  have hle : dist p (T p) ≤ a * dist p (T p) := le_of_tendsto_of_tendsto' hlhs hrhs hbound
  exact (dist_le_zero.mp (by nlinarith [dist_nonneg (x := p) (y := T p)])).symm

/-- **Dass–Gupta Fixed-Point Theorem (1975)**: every Dass–Gupta rational contraction on a nonempty
complete metric space admits a unique fixed point, without requiring continuity of $T$. -/
theorem existsUnique_fixedPt [CompleteSpace X] [Nonempty X]
    (h : IsDassGuptaContraction a b T) : ∃! p : X, IsFixedPt T p := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨p, hp⟩ := cauchySeq_tendsto_of_complete (h.cauchySeq_iterate x₀)
  exact ⟨p, h.isFixedPt_of_tendsto_iterate hp, fun q hq ↦ h.eq_of_isFixedPt hq
    (h.isFixedPt_of_tendsto_iterate hp)⟩

/-- Distinguished unique fixed point of a Dass–Gupta rational contraction on a nonempty complete
metric space. -/
noncomputable def fixedPoint [CompleteSpace X] [Nonempty X] (h : IsDassGuptaContraction a b T) :
    X :=
  h.existsUnique_fixedPt.choose

/-- Unfolding identity for `IsDassGuptaContraction.fixedPoint`. -/
lemma fixedPoint_def [CompleteSpace X] [Nonempty X] (h : IsDassGuptaContraction a b T) :
    h.fixedPoint = h.existsUnique_fixedPt.choose :=
  rfl

/-- `IsDassGuptaContraction.fixedPoint` is a fixed point of $T$. -/
theorem isFixedPt_fixedPoint [CompleteSpace X] [Nonempty X] (h : IsDassGuptaContraction a b T) :
    IsFixedPt T h.fixedPoint :=
  h.existsUnique_fixedPt.choose_spec.1

/-- Uniqueness characterization of `IsDassGuptaContraction.fixedPoint`. -/
theorem eq_fixedPoint_of_isFixedPt [CompleteSpace X] [Nonempty X]
    (h : IsDassGuptaContraction a b T) {q : X} (hq : IsFixedPt T q) : q = h.fixedPoint :=
  h.existsUnique_fixedPt.choose_spec.2 q hq

/-- Every Picard orbit of a Dass–Gupta rational contraction on a nonempty complete metric space
converges to `IsDassGuptaContraction.fixedPoint`. -/
theorem tendsto_iterate [CompleteSpace X] [Nonempty X] (h : IsDassGuptaContraction a b T)
    (x₀ : X) : Tendsto (fun n ↦ T^[n] x₀) atTop (𝓝 h.fixedPoint) := by
  obtain ⟨p, hp⟩ := cauchySeq_tendsto_of_complete (h.cauchySeq_iterate x₀)
  rwa [h.eq_fixedPoint_of_isFixedPt (h.isFixedPt_of_tendsto_iterate hp)] at hp

/-- **Dass–Gupta Fixed-Point Theorem on Uniformly Discrete Spaces**: on any nonempty uniformly
discrete metric space (without assuming completeness or continuity), every Dass–Gupta rational
contraction admits a unique fixed point. -/
theorem existsUnique_fixedPt_of_isUniformlyDiscreteSpace [Nonempty X]
    (hX : Metric.IsUniformlyDiscreteSpace X) (h : IsDassGuptaContraction a b T) :
    ∃! p : X, IsFixedPt T p :=
  @existsUnique_fixedPt X _ a b T hX.completeSpace ‹Nonempty X› h

end IsDassGuptaContraction

/-- Discontinuous Dass–Gupta rational contraction $T : \mathbb{R} \to \mathbb{R}$ defined by
$T(x) = 0$ for $x \le 2$ and $T(x) = 1/2$ for $x > 2$. -/
noncomputable def dassGuptaDiscontinuousMap (x : ℝ) : ℝ := if x ≤ 2 then 0 else 1 / 2

/-- Unfolding identity for `dassGuptaDiscontinuousMap`. -/
lemma dassGuptaDiscontinuousMap_def :
    dassGuptaDiscontinuousMap = fun x : ℝ ↦ if x ≤ 2 then 0 else 1 / 2 :=
  rfl

/-- Evaluation of `dassGuptaDiscontinuousMap` for $x \le 2$. -/
@[simp, grind =]
lemma dassGuptaDiscontinuousMap_of_le {x : ℝ} (hx : x ≤ 2) :
    dassGuptaDiscontinuousMap x = 0 := by
  simp [dassGuptaDiscontinuousMap, hx]

/-- Evaluation of `dassGuptaDiscontinuousMap` for $2 < x$. -/
@[simp, grind =]
lemma dassGuptaDiscontinuousMap_of_gt {x : ℝ} (hx : 2 < x) :
    dassGuptaDiscontinuousMap x = 1 / 2 := by
  simp [dassGuptaDiscontinuousMap, not_le.mpr hx]

private lemma dassGuptaDiscontinuousMap_ineq_lt_gt {x y : ℝ} (hy : 2 < y) :
    (1 / 2 : ℝ) ≤ (1 / 3) * |y - 1 / 2| * (1 + |x|) / (1 + |x - y|) + (1 / 2) * |x - y| := by
  have hden : 0 < 1 + |x - y| := by positivity
  by_cases hx1 : x ≤ 1
  · have hxy : 1 < |x - y| := by
      rw [abs_of_neg (by linarith)]
      linarith
    have hfirst : 0 ≤ (1 / 3 : ℝ) * |y - 1 / 2| * (1 + |x|) / (1 + |x - y|) := by positivity
    linarith
  · have hxgt : 1 < x := not_le.mp hx1
    by_cases hgap : 1 ≤ |x - y|
    · have hfirst : 0 ≤ (1 / 3 : ℝ) * |y - 1 / 2| * (1 + |x|) / (1 + |x - y|) := by positivity
      linarith
    · have hgap' : |x - y| < 1 := not_le.mp hgap
      have hy_val : |y - 1 / 2| = y - 1 / 2 := abs_of_pos (by linarith)
      have hx_val : |x| = x := abs_of_pos (by linarith)
      have hratio : 1 < (1 + |x|) / (1 + |x - y|) := by
        rw [one_lt_div hden, hx_val]
        linarith
      have hterm1 : (1 / 2 : ℝ) < (1 / 3) * |y - 1 / 2| * (1 + |x|) / (1 + |x - y|) := by
        have hy_ge : (3 / 2 : ℝ) < |y - 1 / 2| := by rw [hy_val]; linarith
        have hmul_pos : 0 < (1 / 3 : ℝ) * |y - 1 / 2| := by positivity
        calc (1 / 2 : ℝ) = (1 / 3) * (3 / 2) * 1 := by ring
          _ < (1 / 3) * |y - 1 / 2| * 1 := by linarith
          _ < (1 / 3) * |y - 1 / 2| * ((1 + |x|) / (1 + |x - y|)) :=
              mul_lt_mul_of_pos_left hratio hmul_pos
          _ = (1 / 3) * |y - 1 / 2| * (1 + |x|) / (1 + |x - y|) := by ring
      have hterm2 : 0 ≤ (1 / 2 : ℝ) * |x - y| := by positivity
      linarith

private lemma dassGuptaDiscontinuousMap_ineq_gt_le {x y : ℝ} (hx : 2 < x) (hy : y ≤ 2) :
    (1 / 2 : ℝ) ≤ (1 / 3) * |y| * (1 + |x - 1 / 2|) / (1 + |x - y|) + (1 / 2) * |x - y| := by
  have hden : 0 < 1 + |x - y| := by positivity
  by_cases hy1 : y ≤ 1
  · have hxy : 1 < |x - y| := by
      rw [abs_of_pos (by linarith)]
      linarith
    have hfirst : 0 ≤ (1 / 3 : ℝ) * |y| * (1 + |x - 1 / 2|) / (1 + |x - y|) := by positivity
    linarith
  · have hygt : 1 < y := not_le.mp hy1
    have hratio : 1 < (1 + |x - 1 / 2|) / (1 + |x - y|) := by
      rw [one_lt_div hden, abs_of_pos (by linarith), abs_of_pos (by linarith)]
      linarith
    have hy_val : |y| = y := abs_of_pos (by linarith)
    by_cases hy32 : y ≤ 3 / 2
    · have hxy : 1 / 2 < |x - y| := by
        rw [abs_of_pos (by linarith)]
        linarith
      have hterm1 : (1 / 3 : ℝ) < (1 / 3) * |y| * (1 + |x - 1 / 2|) / (1 + |x - y|) := by
        have hy_pos : (1 : ℝ) < |y| := by rw [hy_val]; exact hygt
        calc (1 / 3 : ℝ) < (1 / 3) * |y| * 1 := by linarith
          _ < (1 / 3) * |y| * ((1 + |x - 1 / 2|) / (1 + |x - y|)) :=
              mul_lt_mul_of_pos_left hratio (by positivity)
          _ = (1 / 3) * |y| * (1 + |x - 1 / 2|) / (1 + |x - y|) := by ring
      linarith
    · have hy_gt32 : 3 / 2 < y := not_le.mp hy32
      have hterm1 : (1 / 2 : ℝ) < (1 / 3) * |y| * (1 + |x - 1 / 2|) / (1 + |x - y|) := by
        have hy_gt : (3 / 2 : ℝ) < |y| := by rw [hy_val]; exact hy_gt32
        calc (1 / 2 : ℝ) < (1 / 3) * |y| * 1 := by linarith
          _ < (1 / 3) * |y| * ((1 + |x - 1 / 2|) / (1 + |x - y|)) :=
              mul_lt_mul_of_pos_left hratio (by positivity)
          _ = (1 / 3) * |y| * (1 + |x - 1 / 2|) / (1 + |x - y|) := by ring
      have hterm2 : 0 ≤ (1 / 2 : ℝ) * |x - y| := by positivity
      linarith

/-- `dassGuptaDiscontinuousMap` is a Dass–Gupta rational contraction on $\mathbb{R}$ with
parameters $(a, b) = (1/3, 1/2)$. -/
theorem isDassGuptaContraction_dassGuptaDiscontinuousMap :
    IsDassGuptaContraction (1 / 3) (1 / 2) dassGuptaDiscontinuousMap := by
  refine ⟨by norm_num, by norm_num, by norm_num, fun x y ↦ ?_⟩
  by_cases hx : x ≤ 2 <;> by_cases hy : y ≤ 2
  · simp only [Real.dist_eq, dassGuptaDiscontinuousMap_of_le hx,
      dassGuptaDiscontinuousMap_of_le hy, sub_self, abs_zero]
    positivity
  · have hy' : 2 < y := not_le.mp hy
    simp only [Real.dist_eq, dassGuptaDiscontinuousMap_of_le hx,
      dassGuptaDiscontinuousMap_of_gt hy', zero_sub, abs_neg,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), sub_zero]
    exact dassGuptaDiscontinuousMap_ineq_lt_gt hy'
  · have hx' : 2 < x := not_le.mp hx
    simp only [Real.dist_eq, dassGuptaDiscontinuousMap_of_gt hx',
      dassGuptaDiscontinuousMap_of_le hy, sub_zero,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    exact dassGuptaDiscontinuousMap_ineq_gt_le hx' hy
  · have hx' : 2 < x := not_le.mp hx
    have hy' : 2 < y := not_le.mp hy
    simp only [Real.dist_eq, dassGuptaDiscontinuousMap_of_gt hx',
      dassGuptaDiscontinuousMap_of_gt hy', sub_self, abs_zero]
    positivity

/-- `dassGuptaDiscontinuousMap` is discontinuous on $\mathbb{R}$ (and hence not a Banach
contraction). -/
theorem not_continuous_dassGuptaDiscontinuousMap :
    ¬ Continuous dassGuptaDiscontinuousMap := by
  intro hcont
  have hseq : Tendsto (fun n : ℕ ↦ (2 : ℝ) + 1 / ((n : ℝ) + 1)) atTop (𝓝 2) := by
    simpa using (tendsto_const_nhds (x := (2 : ℝ))).add tendsto_one_div_add_atTop_nhds_zero_nat
  have hlim : Tendsto (fun n : ℕ ↦ dassGuptaDiscontinuousMap ((2 : ℝ) + 1 / ((n : ℝ) + 1)))
      atTop (𝓝 (dassGuptaDiscontinuousMap 2)) :=
    (hcont.tendsto 2).comp hseq
  have hval : (fun n : ℕ ↦ dassGuptaDiscontinuousMap ((2 : ℝ) + 1 / ((n : ℝ) + 1))) =
      fun _ ↦ (1 / 2 : ℝ) := funext fun n ↦ by
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    rw [dassGuptaDiscontinuousMap_of_gt (by linarith)]
  rw [hval, dassGuptaDiscontinuousMap_of_le le_rfl] at hlim
  have heq := tendsto_nhds_unique hlim tendsto_const_nhds
  norm_num at heq

/-- The identity map on $\mathbb{R}$ is not a Dass–Gupta rational contraction for any parameters
$a, b$. -/
theorem not_isDassGuptaContraction_id (a b : ℝ) :
    ¬ IsDassGuptaContraction a b (id : ℝ → ℝ) := by
  rintro ⟨_, _, hab, hdist⟩
  have h1 := hdist 0 1
  simp only [id_eq, dist_self, mul_zero, zero_mul, zero_div, zero_add, Real.dist_eq,
    zero_sub, abs_neg, abs_one, mul_one] at h1
  linarith

end DassGuptaContractions

section JungckCommonFixedPoint

open Filter Set
open scoped Topology

/-- **Jungck's Common Fixed-Point Theorem (1976)**: on a nonempty complete metric space $(K, d)$,
if $f, g : K \to K$ commute, $f$ is continuous, $g(K) \subseteq f(K)$, and there exists
$\alpha \in [0, 1)$ such that $d(gx, gy) \le \alpha \, d(fx, fy)$ for all $x, y \in K$, then
$f$ and $g$ admit a unique common fixed point in $K$. -/
theorem jungck_existsUnique_commonFixedPt {K : Type*} [MetricSpace K] [Nonempty K]
    [CompleteSpace K] {f g : K → K} {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hf : Continuous f)
    (hcomm : Function.Commute g f) (hrange : Set.range g ⊆ Set.range f)
    (hcontr : ∀ x y : K, dist (g x) (g y) ≤ α * dist (f x) (f y)) :
    ∃! z : K, g z = z ∧ f z = z := by
  classical
  obtain ⟨x₀⟩ := ‹Nonempty K›
  have hlift : ∀ x : K, ∃ y : K, f y = g x := fun x ↦ hrange ⟨x, rfl⟩
  choose lift hlift_eq using hlift
  let x : ℕ → K := Nat.rec x₀ (fun _ prev ↦ lift prev)
  have hx_succ : ∀ n : ℕ, f (x (n + 1)) = g (x n) := fun n ↦ hlift_eq (x n)
  let y : ℕ → K := fun n ↦ f (x n)
  have hy_step : ∀ n : ℕ, dist (y (n + 1)) (y (n + 2)) ≤ α * dist (y n) (y (n + 1)) := fun n ↦ by
    calc dist (y (n + 1)) (y (n + 2))
        = dist (g (x n)) (g (x (n + 1))) := by simp only [y, hx_succ]
      _ ≤ α * dist (f (x n)) (f (x (n + 1))) := hcontr (x n) (x (n + 1))
      _ = α * dist (y n) (y (n + 1)) := rfl
  have hy_cauchy : CauchySeq y := cauchySeq_of_step_decay hα0 hα1 (fun _ ↦ le_rfl) hy_step
  obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete hy_cauchy
  have hgx_tend : Tendsto (fun n ↦ g (x n)) atTop (𝓝 z) := by
    have heq : (fun n ↦ g (x n)) = fun n ↦ y (n + 1) := funext fun n ↦ (hx_succ n).symm
    exact heq ▸ (tendsto_add_atTop_iff_nat 1).mpr hz
  have hfgx_tend : Tendsto (fun n ↦ f (g (x n))) atTop (𝓝 (f z)) :=
    (hf.tendsto z).comp hgx_tend
  have hgf_tend : Tendsto (fun n ↦ g (f (x n))) atTop (𝓝 (f z)) := by
    simpa only [Function.comp_def, hcomm (x _)] using hfgx_tend
  have hfz_tend : Tendsto (fun n ↦ f (y n)) atTop (𝓝 (f z)) := (hf.tendsto z).comp hz
  have hgz_tend : Tendsto (fun n ↦ g (y n)) atTop (𝓝 (g z)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ hcontr (y n) z) ?_
    have hd : Tendsto (fun n ↦ dist (f (y n)) (f z)) atTop (𝓝 0) :=
      tendsto_iff_dist_tendsto_zero.mp hfz_tend
    simpa only [mul_zero] using hd.const_mul α
  have hgf_eq : g z = f z := tendsto_nhds_unique hgz_tend hgf_tend
  have hggz : g (g z) = g z := by
    have hcomm_gz : f (g z) = g (f z) := (hcomm z).symm
    have hle : dist (g (g z)) (g z) ≤ α * dist (g (g z)) (g z) := by
      calc dist (g (g z)) (g z)
          ≤ α * dist (f (g z)) (f z) := hcontr (g z) z
        _ = α * dist (g (f z)) (g z) := by rw [hcomm_gz, hgf_eq]
        _ = α * dist (g (g z)) (g z) := by rw [hgf_eq]
    exact dist_le_zero.mp (by nlinarith [dist_nonneg (x := g (g z)) (y := g z)])
  have hfgz : f (g z) = g z := (hcomm z).symm.trans (hgf_eq ▸ hggz)
  refine ⟨g z, ⟨hggz, hfgz⟩, fun w ⟨hgw, hfw⟩ ↦ ?_⟩
  have hle : dist w (g z) ≤ α * dist w (g z) := by
    calc dist w (g z)
        = dist (g w) (g (g z)) := by rw [hgw, hggz]
      _ ≤ α * dist (f w) (f (g z)) := hcontr w (g z)
      _ = α * dist w (g z) := by rw [hfw, hfgz]
  exact dist_le_zero.mp (by nlinarith [dist_nonneg (x := w) (y := g z)])

/-- **Uniformly Discrete Weakly-Compatible Jungck Theorem**: on a nonempty uniformly discrete
metric space $(K, d)$, if $f, g : K \to K$ are weakly compatible (`Function.WeaklyCompatible`),
$g(K) \subseteq f(K)$, and $d(gx, gy) \le \alpha \, d(fx, fy)$ for some $\alpha < 1$, then $f$ and
$g$ admit a unique common fixed point in $K$ — with no completeness or continuity hypothesis. -/
theorem jungck_existsUnique_commonFixedPt_of_isUniformlyDiscreteSpace {K : Type*} [MetricSpace K]
    [Nonempty K] (hK : Metric.IsUniformlyDiscreteSpace K) {f g : K → K} {α : ℝ}
    (hα1 : α < 1) (hcompat : Function.WeaklyCompatible g f) (hrange : Set.range g ⊆ Set.range f)
    (hcontr : ∀ x y : K, dist (g x) (g y) ≤ α * dist (f x) (f y)) :
    ∃! z : K, g z = z ∧ f z = z := by
  have hwc : IsWeaklyContractiveWrt g f := by
    rw [isWeaklyContractiveWrt_iff]
    refine ⟨fun t ↦ (1 - α) * t, isWeakContractionFun_const_mul (sub_pos.mpr hα1), fun x y ↦ ?_⟩
    linarith [hcontr x y, dist_nonneg (x := f x) (y := f y)]
  exact hwc.existsUnique_commonFixedPt hcompat hrange (hK.isComplete (Set.range f))

/-- Nontrivial non-identity witness for Jungck's common fixed-point theorem on $\mathbb{R}$. -/
theorem exists_nontrivial_jungck_commonFixedPt :
    ∃! z : ℝ, (fun x : ℝ ↦ x / 3) z = z ∧ (fun x : ℝ ↦ 2 * x) z = z :=
  jungck_existsUnique_commonFixedPt (K := ℝ) (f := fun x ↦ 2 * x) (g := fun x ↦ x / 3)
    (α := 1 / 6) (by norm_num) (by norm_num) (by fun_prop)
    (fun x ↦ by dsimp; ring)
    (by rintro y ⟨w, rfl⟩; exact ⟨w / 6, by ring⟩)
    fun x y ↦ by
      simp only [Real.dist_eq]
      rw [show x / 3 - y / 3 = (2 * x - 2 * y) / 6 by ring, abs_div,
        show |(6 : ℝ)| = 6 by norm_num]
      linarith

end JungckCommonFixedPoint

