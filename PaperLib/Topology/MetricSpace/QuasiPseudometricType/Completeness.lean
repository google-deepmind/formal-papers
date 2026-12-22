module

public import PaperLib.Topology.MetricSpace.QuasiPseudometricType.Basic
public import PaperLib.Topology.BMetricSpace.InducedTopology

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Convergence, Chain-Infimal Envelopes, Cauchy Criteria, Topology, and Completeness

This module develops sequential convergence, directional continuity, bicompleteness, the
chain-infimal quasi-pseudometric envelope, weighted and geometric Cauchy criteria, and induced
ball-topology separation and completeness transfer for quasi-pseudometric type spaces $(X, D)$:

1. **Convergence, sequential continuity, and bicompleteness (`PaperLib.QuasiUniformity.DConverges`,
   `PaperLib.QuasiUniformity.IsDSequentiallyContinuous`, `PaperLib.QuasiUniformity.IsBicomplete`)**:
   forward, backward (`QuasiUniformity.dualPremetric`), and bidirectional
   (`Metric.symmetrizeDist`) sequential convergence, bridges to `BMetric.ConvergesTo`,
   `BMetric.IsComplete`, and `dist`, and sequential continuity under duality and symmetrization.
2. **Chain-infimal envelope (`PaperLib.QuasiUniformity.chainInfDist`)**: the infimum
   $\tilde{D}(x, y) = \inf_{\mathbf{z}} \mathrm{chainSum}\;D\;x\;\mathbf{z}\;y$, two-sided
   bi-Lipschitz equivalence $\frac{1}{K} D \le \tilde{D} \le D$, genuine quasi-pseudometric,
   $T_0$-separation, weak-metric, symmetry, and metric-distance upgrades, small-ball equivalence,
   topology equality, and invariance of convergence, Cauchyness, and completeness.
3. **Weighted chain bounds and Cauchy criteria**: uniform chain-sum bound, iterated exponential
   chain bounds, weighted step-sum Cauchy criterion, unconditional geometric step-contraction
   Cauchy criteria for all $\gamma \in [0, 1)$, uniqueness of $D^s$-limits under $T_0$-separation,
   and adjacent-step vanishing along weak Cauchy sequences.
4. **Induced topology, separation, and completeness transfer**: ball neighborhoods, sequential
   characterizations of convergence, closedness, and Hausdorffness in `Metric.weakMetricTopology D`,
   $T_0$ separation of $\tau_D$ and Hausdorff metrizability of $\tau_{D^s}$, and topology and
   completeness transfer under quasi-symmetry $D(y, x) \le C\,D(x, y)$.
5. **Witnesses**: separating `Bool` and `Fin 3` witnesses for $T_0$ vs. $T_1$/$T_2$ separation,
   bicompleteness of `Metric.asymmetricLinearWeakMetric`, and a $K = 2$, $\gamma = 3/4$ geometric
   step-contraction Cauchy witness on $\mathbb{R}$.

## Main definitions

- `PaperLib.QuasiUniformity.DConverges`: forward sequential convergence $\lim_n D(x, u_n) = 0$.
- `PaperLib.QuasiUniformity.IsDSequentiallyContinuous`: sequential continuity for $(D_1, D_2)$.
- `PaperLib.QuasiUniformity.IsBicomplete`: completeness with respect to `Metric.symmetrizeDist D`.
- `PaperLib.QuasiUniformity.chainInfDist`: chain-infimal quasi-pseudometric envelope $\tilde{D}$.
- `PaperLib.QuasiUniformity.twoScaleStepDist`: $K = 2$ two-scale step metric type on $\mathbb{R}$.

## Main results

- `PaperLib.QuasiUniformity.isBicomplete_iff_bMetric_isComplete`: equivalence with `BMetric`.
- `PaperLib.QuasiUniformity.IsQuasiPseudometricType.isQuasiPseudometric_chainInfDist`,
  `PaperLib.QuasiUniformity.IsT0QuasiPseudometricType.isT0QuasiPseudometricType_one_chainInfDist`,
  `PaperLib.QuasiUniformity.IsQuasiPseudometricType.isWeakMetric_chainInfDist`,
  `PaperLib.Metric.IsMetricType.isMetricDist_chainInfDist`,
  `PaperLib.QuasiUniformity.chainInfDist_symm`,
  `PaperLib.QuasiUniformity.IsQuasiPseudometricType.weakMetricTopology_eq_chainInfDist`.
- `PaperLib.QuasiUniformity.IsQuasiPseudometricType.dist_le_mul_sum`,
  `PaperLib.QuasiUniformity.IsQuasiPseudometricType.dist_le_weighted_chain_sum`,
  `PaperLib.QuasiUniformity.IsQuasiPseudometricType.dist_le_sum_pow_succ_mul`,
  `PaperLib.QuasiUniformity.IsQuasiPseudometricType.dist_le_div_mul_sum_weights`,
  `PaperLib.QuasiUniformity.IsQuasiPseudometricType.isWeakCauchy_of_summable_weights`,
  `PaperLib.QuasiUniformity.IsQuasiPseudometricType.isWeakCauchy_of_step_le_mul`,
  `PaperLib.QuasiUniformity.IsQuasiPseudometricType.isWeakCauchy_dualPremetric_of_step_le_mul`,
  `PaperLib.QuasiUniformity.IsQuasiPseudometricType.isWeakCauchy_symmetrizeDist_of_step_le_mul`,
  `PaperLib.QuasiUniformity.IsT0QuasiPseudometricType.dConverges_symmetrizeDist_unique`,
  `PaperLib.QuasiUniformity.IsQuasiPseudometricType.isWeakCauchy_symmetrizeDist_of_dConverges`,
  `PaperLib.QuasiUniformity.IsQuasiPseudometricType.tendsto_succ_of_isWeakCauchy`.
- `PaperLib.QuasiUniformity.IsQuasiPseudometricType.forwardOpenBall_mem_nhds_weakMetricTopology`,
  `PaperLib.QuasiUniformity.IsQuasiPseudometricType.tendsto_weakMetricTopology_iff`,
  `PaperLib.QuasiUniformity.IsQuasiPseudometricType.isClosed_weakMetricTopology_iff_seq`,
  `PaperLib.QuasiUniformity.IsQuasiPseudometricType.t2Space_weakMetricTopology_iff`,
  `PaperLib.QuasiUniformity.IsT0QuasiPseudometricType.t0Space_weakMetricTopology`,
  `PaperLib.QuasiUniformity.IsT0QuasiPseudometricType.t2Space_weakMetricTopology_symmetrizeDist`,
  and metrizability and quasi-symmetric topology/completeness transfer for $T_0$-quasi-pseudometric
  type spaces.

## References

- M. A. Khamsi, *Remarks on Cone Metric Spaces and Fixed Point Theorems of Contractive Mappings*,
  Fixed Point Theory Appl. (2010), `doi:10.1155/2010/315398`.
- M. Jovanović, Z. Kadelburg, and S. Radenović, *Common Fixed Point Results in Metric-Type
  Spaces*, Fixed Point Theory Appl. (2010), `doi:10.1155/2010/978121`.
- E. F. Kazeem, C. A. Agyingi, and Y. U. Gaba, *On Quasi-Pseudometric Type Spaces*, Chinese J.
  Math. (2014), `doi:10.1155/2014/198685`.
- I. L. Reilly, P. V. Subrahmanyam, and M. K. Vamanamurthy, *Cauchy sequences in
  quasi-pseudo-metric spaces*, Monatsh. Math. (1982), `doi:10.1007/bf01301400`.
- P. Fletcher and W. F. Lindgren, *Quasi-Uniform Spaces*, Marcel Dekker, New York, 1982,
  `ISBN:978-0-8247-1839-8`.
- W. Kirk and N. Shahzad, *Fixed Point Theory in Distance Spaces*, Springer International
  Publishing, 2014, `doi:10.1007/978-3-319-10927-5`, `ISBN:978-3-319-10926-8`.
* Yaé Ulrich Gaba, *$(C_\alpha,C_\beta)$-admissible functions in quasi-pseudometric type
  spaces*, arXiv:1505.04050 (2015) (source licensed under CC BY 3.0).
-/

public section

open Filter Set
open scoped Topology
open QuasiUniformity

namespace PaperLib

namespace QuasiUniformity

/-! ### Convergence, Sequential Continuity, and Bicompleteness -/

section ConvergenceAndBicompleteness

variable {X Y Z : Type*}

/-- Forward sequential convergence of $u : \mathbb{N} \to X$ to $x \in X$ with respect to
$D : X \to X \to \mathbb{R}$, meaning $\lim_{n \to \infty} D(x, u_n) = 0$. -/
@[expose]
def DConverges (D : X → X → ℝ) (u : ℕ → X) (x : X) : Prop :=
  Filter.Tendsto (fun n ↦ D x (u n)) Filter.atTop (nhds 0)

/-- Definitional unfolding of `PaperLib.QuasiUniformity.DConverges`. -/
lemma dConverges_def (D : X → X → ℝ) (u : ℕ → X) (x : X) :
    DConverges D u x = Filter.Tendsto (fun n ↦ D x (u n)) Filter.atTop (nhds 0) := rfl

/-- Unfolding characterization of `PaperLib.QuasiUniformity.DConverges`. -/
@[simp, grind =]
lemma dConverges_iff {D : X → X → ℝ} {u : ℕ → X} {x : X} :
    DConverges D u x ↔ Filter.Tendsto (fun n ↦ D x (u n)) Filter.atTop (nhds 0) := Iff.rfl

/-- $\varepsilon$-$N$ characterization of `PaperLib.QuasiUniformity.DConverges` for any premetric
$D$. -/
theorem IsPremetric.dConverges_iff_eps {D : X → X → ℝ} (hD : IsPremetric D) {u : ℕ → X} {x : X} :
    DConverges D u x ↔ ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, D x (u n) < ε := by
  rw [dConverges_iff, _root_.Metric.tendsto_atTop]
  refine ⟨fun h ε hε ↦ ?_, fun h ε hε ↦ ?_⟩
  · obtain ⟨N, hN⟩ := h ε hε
    refine ⟨N, fun n hn ↦ ?_⟩
    have hdist := hN n hn
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (hD.nonneg x (u n))] at hdist
  · obtain ⟨N, hN⟩ := h ε hε
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hD.nonneg x (u n))]
    exact hN n hn

/-- Every constant sequence forward-converges to its value for any premetric $D$. -/
theorem IsPremetric.dConverges_const {D : X → X → ℝ} (hD : IsPremetric D) (x : X) :
    DConverges D (fun _ ↦ x) x := by
  rw [dConverges_iff]
  simp [hD.self x]

/-- Shifting indices preserves `PaperLib.QuasiUniformity.DConverges`. -/
theorem DConverges.shift {D : X → X → ℝ} {u : ℕ → X} {x : X} (hu : DConverges D u x) (k : ℕ) :
    DConverges D (fun n ↦ u (n + k)) x :=
  hu.comp (tendsto_add_atTop_nat k)

/-- Every subsequence along a map tending to $\infty$ preserves
`PaperLib.QuasiUniformity.DConverges`. -/
theorem DConverges.subseq {D : X → X → ℝ} {u : ℕ → X} {x : X} (hu : DConverges D u x)
    {φ : ℕ → ℕ} (hφ : Filter.Tendsto φ Filter.atTop Filter.atTop) :
    DConverges D (u ∘ φ) x :=
  hu.comp hφ

/-- Forward convergence with respect to `QuasiUniformity.dualPremetric D` means backward
convergence $\lim_{n \to \infty} D(u_n, x) = 0$. -/
theorem dConverges_dualPremetric_iff {D : X → X → ℝ} {u : ℕ → X} {x : X} :
    DConverges (dualPremetric D) u x ↔
      Filter.Tendsto (fun n ↦ D (u n) x) Filter.atTop (nhds 0) := by
  simp only [dConverges_iff, dualPremetric_apply]

/-- Bidirectional convergence $D^s(x, u_n) \to 0$ holds if and only if both forward and backward
convergence hold for any premetric $D$. -/
theorem IsPremetric.dConverges_symmetrizeDist_iff {D : X → X → ℝ} (hD : IsPremetric D)
    {u : ℕ → X} {x : X} :
    DConverges (_root_.Metric.symmetrizeDist D) u x ↔
      DConverges D u x ∧ DConverges (dualPremetric D) u x := by
  simpa only [dConverges_iff, dualPremetric_apply] using
    _root_.Metric.tendsto_symmetrizeDist_zero_iff hD

/-- Bidirectional convergence `DConverges (Metric.symmetrizeDist D) u x` coincides with
`BMetric.ConvergesTo (Metric.symmetrizeDist D) u x`. -/
theorem dConverges_symmetrizeDist_iff_bMetric {D : X → X → ℝ} {u : ℕ → X} {x : X} :
    DConverges (_root_.Metric.symmetrizeDist D) u x ↔
      BMetric.ConvergesTo (_root_.Metric.symmetrizeDist D) u x := by
  rw [dConverges_iff, BMetric.convergesTo_iff]
  simp only [_root_.Metric.symmetrizeDist_comm D x]

/-- Forward weak-Cauchyness of `Metric.symmetrizeDist D` coincides with
`BMetric.IsCauchySeq (Metric.symmetrizeDist D)`. -/
theorem isWeakCauchy_symmetrizeDist_iff_bMetric {D : X → X → ℝ} {u : ℕ → X} :
    _root_.Metric.IsWeakCauchy (_root_.Metric.symmetrizeDist D) u ↔
      BMetric.IsCauchySeq (_root_.Metric.symmetrizeDist D) u := by
  rw [_root_.Metric.isWeakCauchy_iff, BMetric.isCauchySeq_iff]
  refine ⟨fun h ε hε ↦ ?_, fun h ε hε ↦ ?_⟩
  · obtain ⟨N, hN⟩ := h ε hε
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    rcases le_total m n with hmn | hnm
    · exact hN hm hmn
    · rw [_root_.Metric.symmetrizeDist_comm]
      exact hN hn hnm
  · obtain ⟨N, hN⟩ := h ε hε
    exact ⟨N, fun m n hm hmn ↦ hN m hm n (hm.trans hmn)⟩

/-- On any pseudometric space $X$, `PaperLib.QuasiUniformity.DConverges dist` agrees with
topological convergence `Filter.Tendsto u Filter.atTop (nhds x)`. -/
theorem dConverges_dist_iff [PseudoMetricSpace X] {u : ℕ → X} {x : X} :
    DConverges (dist : X → X → ℝ) u x ↔ Filter.Tendsto u Filter.atTop (nhds x) := by
  have hcomm : (fun n ↦ dist x (u n)) = fun n ↦ dist (u n) x :=
    funext fun n ↦ dist_comm x (u n)
  rw [dConverges_iff, hcomm, ← tendsto_iff_dist_tendsto_zero]

/-- A map $f : X \to Y$ is *sequentially continuous* from $(X, D_1)$ to $(Y, D_2)$ if it sends
every $D_1$-forward-convergent sequence $u_n \to x$ to a $D_2$-forward-convergent sequence
$f(u_n) \to f(x)$. -/
@[expose]
def IsDSequentiallyContinuous (D₁ : X → X → ℝ) (D₂ : Y → Y → ℝ) (f : X → Y) : Prop :=
  ∀ ⦃u : ℕ → X⦄ ⦃x : X⦄, DConverges D₁ u x → DConverges D₂ (f ∘ u) (f x)

/-- Definitional unfolding of `PaperLib.QuasiUniformity.IsDSequentiallyContinuous`. -/
lemma isDSequentiallyContinuous_def (D₁ : X → X → ℝ) (D₂ : Y → Y → ℝ) (f : X → Y) :
    IsDSequentiallyContinuous D₁ D₂ f =
      (∀ ⦃u : ℕ → X⦄ ⦃x : X⦄, DConverges D₁ u x → DConverges D₂ (f ∘ u) (f x)) := rfl

/-- Unfolding characterization of `PaperLib.QuasiUniformity.IsDSequentiallyContinuous`. -/
@[grind =]
lemma isDSequentiallyContinuous_iff {D₁ : X → X → ℝ} {D₂ : Y → Y → ℝ} {f : X → Y} :
    IsDSequentiallyContinuous D₁ D₂ f ↔
      ∀ ⦃u : ℕ → X⦄ ⦃x : X⦄, DConverges D₁ u x → DConverges D₂ (f ∘ u) (f x) := Iff.rfl

/-- The identity map is sequentially continuous for any distance function $D$. -/
theorem IsDSequentiallyContinuous.id (D : X → X → ℝ) : IsDSequentiallyContinuous D D id :=
  fun _ _ h ↦ h

/-- Sequential continuity is closed under function composition. -/
theorem IsDSequentiallyContinuous.comp {D₁ : X → X → ℝ} {D₂ : Y → Y → ℝ} {D₃ : Z → Z → ℝ}
    {g : Y → Z} {f : X → Y} (hg : IsDSequentiallyContinuous D₂ D₃ g)
    (hf : IsDSequentiallyContinuous D₁ D₂ f) : IsDSequentiallyContinuous D₁ D₃ (g ∘ f) :=
  fun _ _ hu ↦ hg (hf hu)

/-- Characterization of sequential continuity for dual functions `dualPremetric D₁` and
`dualPremetric D₂` in terms of backward convergence. -/
theorem isDSequentiallyContinuous_dualPremetric_iff {D₁ : X → X → ℝ} {D₂ : Y → Y → ℝ} {f : X → Y} :
    IsDSequentiallyContinuous (dualPremetric D₁) (dualPremetric D₂) f ↔
      ∀ ⦃u : ℕ → X⦄ ⦃x : X⦄,
        Filter.Tendsto (fun n ↦ D₁ (u n) x) Filter.atTop (nhds 0) →
        Filter.Tendsto (fun n ↦ D₂ (f (u n)) (f x)) Filter.atTop (nhds 0) := by
  simp only [isDSequentiallyContinuous_iff, dConverges_dualPremetric_iff, Function.comp_apply]

/-- A map that is sequentially continuous for both $(D_1, D_2)$ and $(D_1^*, D_2^*)$ is
sequentially continuous for the symmetrizations $(D_1^s, D_2^s)$. -/
theorem isDSequentiallyContinuous_symmetrizeDist_of_both {D₁ : X → X → ℝ} {D₂ : Y → Y → ℝ}
    (hD₁ : IsPremetric D₁) (hD₂ : IsPremetric D₂) {f : X → Y}
    (hf : IsDSequentiallyContinuous D₁ D₂ f)
    (hf_dual : IsDSequentiallyContinuous (dualPremetric D₁) (dualPremetric D₂) f) :
    IsDSequentiallyContinuous (_root_.Metric.symmetrizeDist D₁)
      (_root_.Metric.symmetrizeDist D₂) f := by
  intro u x hu
  obtain ⟨h1, h2⟩ := (IsPremetric.dConverges_symmetrizeDist_iff hD₁).mp hu
  exact (IsPremetric.dConverges_symmetrizeDist_iff hD₂).mpr ⟨hf h1, hf_dual h2⟩

/-- A binary distance function $D : X \to X \to \mathbb{R}$ is *bicomplete* ($D^s$-complete) if
every $D^s$-Cauchy sequence $D^s$-converges to some point of $X$. -/
@[expose]
def IsBicomplete (D : X → X → ℝ) : Prop :=
  _root_.Metric.IsWeakComplete (_root_.Metric.symmetrizeDist D)

/-- Definitional unfolding of `PaperLib.QuasiUniformity.IsBicomplete`. -/
lemma isBicomplete_def (D : X → X → ℝ) :
    IsBicomplete D = _root_.Metric.IsWeakComplete (_root_.Metric.symmetrizeDist D) := rfl

/-- Unfolding characterization of `PaperLib.QuasiUniformity.IsBicomplete`. -/
@[simp, grind =]
lemma isBicomplete_iff {D : X → X → ℝ} :
    IsBicomplete D ↔ _root_.Metric.IsWeakComplete (_root_.Metric.symmetrizeDist D) := Iff.rfl

/-- Bicompleteness of $D$ coincides with `BMetric.IsComplete (Metric.symmetrizeDist D)`. -/
theorem isBicomplete_iff_bMetric_isComplete {D : X → X → ℝ} :
    IsBicomplete D ↔ BMetric.IsComplete (_root_.Metric.symmetrizeDist D) := by
  rw [isBicomplete_iff, _root_.Metric.isWeakComplete_iff, BMetric.isComplete_iff]
  refine ⟨fun h u hu ↦ ?_, fun h u hu ↦ ?_⟩
  · obtain ⟨x, hx⟩ := h u (isWeakCauchy_symmetrizeDist_iff_bMetric.mpr hu)
    exact ⟨x, dConverges_symmetrizeDist_iff_bMetric.mp hx⟩
  · obtain ⟨x, hx⟩ := h u (isWeakCauchy_symmetrizeDist_iff_bMetric.mp hu)
    exact ⟨x, dConverges_symmetrizeDist_iff_bMetric.mpr hx⟩

/-- Duality preserves bicompleteness: `IsBicomplete (dualPremetric D) ↔ IsBicomplete D`. -/
theorem isBicomplete_dualPremetric_iff {D : X → X → ℝ} :
    IsBicomplete (dualPremetric D) ↔ IsBicomplete D := by
  rw [isBicomplete_iff, _root_.Metric.symmetrizeDist_dualPremetric, isBicomplete_iff]

/-- On any pseudometric space $X$, `IsBicomplete dist` is equivalent to `CompleteSpace X`. -/
theorem isBicomplete_dist_iff_completeSpace [PseudoMetricSpace X] :
    IsBicomplete (dist : X → X → ℝ) ↔ CompleteSpace X := by
  rw [isBicomplete_iff, _root_.Metric.symmetrizeDist_dist]
  exact _root_.Metric.isWeakComplete_dist_iff_completeSpace

end ConvergenceAndBicompleteness

/-! ### Chain-Infimal Envelope `chainInfDist` -/

section ChainInfDist

variable {X : Type*}

/-- The *chain-infimal envelope*
$\tilde{D}(x, y) = \inf \{S_D(x; \mathbf{z}; y) \mid \mathbf{z} \in \mathrm{List}\;X\}$
associated with a binary function $D : X \to X \to \mathbb{R}$. -/
@[expose]
noncomputable def chainInfDist (D : X → X → ℝ) (x y : X) : ℝ :=
  sInf (Set.range fun zs : List X ↦ chainSum D x zs y)

/-- Definitional unfolding of `PaperLib.QuasiUniformity.chainInfDist`. -/
lemma chainInfDist_def (D : X → X → ℝ) (x y : X) :
    chainInfDist D x y = sInf (Set.range fun zs : List X ↦ chainSum D x zs y) := rfl

/-- The range of chain sums from $x$ to $y$ in a quasi-pseudometric type space is bounded below
by $0$. -/
theorem IsQuasiPseudometricType.bddBelow_range_chainSum {K : ℝ} {D : X → X → ℝ}
    (hD : IsQuasiPseudometricType K D) (x y : X) :
    BddBelow (Set.range fun zs : List X ↦ chainSum D x zs y) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨zs, rfl⟩
  exact chainSum_nonneg hD.nonneg x zs y

/-- Nonnegativity of `PaperLib.QuasiUniformity.chainInfDist` in any quasi-pseudometric type
space. -/
theorem IsQuasiPseudometricType.chainInfDist_nonneg {K : ℝ} {D : X → X → ℝ}
    (hD : IsQuasiPseudometricType K D) (x y : X) : 0 ≤ chainInfDist D x y :=
  le_csInf (Set.range_nonempty _) fun _ ⟨zs, hEq⟩ ↦ hEq ▸ chainSum_nonneg hD.nonneg x zs y

/-- Upper bi-Lipschitz bound $\tilde{D}(x, y) \le D(x, y)$ from the empty chain. -/
theorem IsQuasiPseudometricType.chainInfDist_le {K : ℝ} {D : X → X → ℝ}
    (hD : IsQuasiPseudometricType K D) (x y : X) : chainInfDist D x y ≤ D x y :=
  csInf_le (hD.bddBelow_range_chainSum x y) ⟨[], chainSum_nil D x y⟩

/-- Lower bi-Lipschitz bound $\frac{1}{K} D(x, y) \le \tilde{D}(x, y)$ in any quasi-pseudometric
type space. -/
theorem IsQuasiPseudometricType.div_le_chainInfDist {K : ℝ} {D : X → X → ℝ}
    (hD : IsQuasiPseudometricType K D) (x y : X) : D x y / K ≤ chainInfDist D x y :=
  le_csInf (Set.range_nonempty _) fun _ ⟨zs, hEq⟩ ↦
    hEq ▸ (div_le_iff₀' hD.pos).mpr (hD.chain_le x y zs)

/-- Multiplicative lower comparison $D(x, y) \le K \cdot \tilde{D}(x, y)$. -/
theorem IsQuasiPseudometricType.le_mul_chainInfDist {K : ℝ} {D : X → X → ℝ}
    (hD : IsQuasiPseudometricType K D) (x y : X) : D x y ≤ K * chainInfDist D x y :=
  (div_le_iff₀' hD.pos).mp (hD.div_le_chainInfDist x y)

/-- Vanishing of `PaperLib.QuasiUniformity.chainInfDist` on the diagonal in any quasi-pseudometric
type space. -/
theorem IsQuasiPseudometricType.chainInfDist_self {K : ℝ} {D : X → X → ℝ}
    (hD : IsQuasiPseudometricType K D) (x : X) : chainInfDist D x x = 0 :=
  le_antisymm ((hD.chainInfDist_le x x).trans_eq (hD.self x)) (hD.chainInfDist_nonneg x x)

/-- The chain-infimal envelope $\tilde{D}$ of any quasi-pseudometric type $D$ is a genuine
`QuasiUniformity.IsQuasiPseudometric`. -/
theorem IsQuasiPseudometricType.isQuasiPseudometric_chainInfDist {K : ℝ} {D : X → X → ℝ}
    (hD : IsQuasiPseudometricType K D) : IsQuasiPseudometric (chainInfDist D) := by
  refine ⟨isPremetric_iff.mpr ⟨hD.chainInfDist_nonneg, hD.chainInfDist_self⟩, fun x y z ↦ ?_⟩
  have hstep : ∀ zs₁ zs₂ : List X,
      chainInfDist D x z ≤ chainSum D x zs₁ y + chainSum D y zs₂ z := fun zs₁ zs₂ ↦ by
    rw [← chainSum_append]
    exact csInf_le (hD.bddBelow_range_chainSum x z) ⟨zs₁ ++ y :: zs₂, rfl⟩
  have h1 : ∀ zs₁ : List X, chainInfDist D x z - chainSum D x zs₁ y ≤ chainInfDist D y z :=
    fun zs₁ ↦ le_csInf (Set.range_nonempty _) fun _ ⟨zs₂, hEq⟩ ↦
      hEq ▸ by linarith [hstep zs₁ zs₂]
  have h2 : chainInfDist D x z - chainInfDist D y z ≤ chainInfDist D x y :=
    le_csInf (Set.range_nonempty _) fun _ ⟨zs₁, hEq⟩ ↦
      hEq ▸ by linarith [h1 zs₁]
  linarith

/-- Reversing intermediate chains identifies `chainInfDist (dualPremetric D) x y` with
`chainInfDist D y x`. -/
theorem chainInfDist_dualPremetric (D : X → X → ℝ) (x y : X) :
    chainInfDist (dualPremetric D) x y = chainInfDist D y x := by
  rw [chainInfDist_def, chainInfDist_def]
  congr 1
  ext r
  simp only [Set.mem_range]
  refine ⟨fun ⟨zs, hzs⟩ ↦ ⟨zs.reverse, ?_⟩, fun ⟨zs, hzs⟩ ↦ ⟨zs.reverse, ?_⟩⟩
  · rw [← chainSum_dualPremetric_reverse, hzs]
  · rw [chainSum_dualPremetric_reverse, List.reverse_reverse, hzs]

/-- Symmetry of `PaperLib.QuasiUniformity.chainInfDist` whenever the underlying binary function $D$
is symmetric. -/
theorem chainInfDist_symm {D : X → X → ℝ} (hsymm : ∀ a b : X, D a b = D b a) (x y : X) :
    chainInfDist D x y = chainInfDist D y x := by
  have hdual : dualPremetric D = D := funext fun a ↦ funext fun b ↦ hsymm b a
  rw [← chainInfDist_dualPremetric D y x, hdual]

end ChainInfDist

end QuasiUniformity

namespace Metric

variable {X : Type*}

/-- Symmetry of `PaperLib.QuasiUniformity.chainInfDist` for any
`PaperLib.Metric.IsMetricType`. -/
theorem IsMetricType.chainInfDist_symm {K : ℝ} {d : X → X → ℝ}
    (hd : IsMetricType K d) (x y : X) :
    QuasiUniformity.chainInfDist d x y = QuasiUniformity.chainInfDist d y x :=
  QuasiUniformity.chainInfDist_symm hd.symm x y

end Metric

namespace QuasiUniformity

section ChainInfDist

variable {X : Type*}

/-- The chain-infimal envelope $\tilde{D}$ of a $T_0$-quasi-pseudometric type is a
$T_0$-quasi-pseudometric type with constant $K = 1$. -/
theorem IsT0QuasiPseudometricType.isT0QuasiPseudometricType_one_chainInfDist {K : ℝ}
    {D : X → X → ℝ} (hD : IsT0QuasiPseudometricType K D) :
    IsT0QuasiPseudometricType 1 (chainInfDist D) := by
  refine isT0QuasiPseudometricType_iff.mpr
    ⟨isQuasiPseudometricType_one_iff.mpr
      hD.isQuasiPseudometricType.isQuasiPseudometric_chainInfDist, fun x y hxy hyx ↦ ?_⟩
  have h1 : D x y = 0 := le_antisymm
    (by simpa only [hxy, mul_zero] using hD.isQuasiPseudometricType.le_mul_chainInfDist x y)
    (hD.nonneg x y)
  have h2 : D y x = 0 := le_antisymm
    (by simpa only [hyx, mul_zero] using hD.isQuasiPseudometricType.le_mul_chainInfDist y x)
    (hD.nonneg y x)
  exact hD.eq_of_eq_zero h1 h2

/-- Under one-sided point separation $D(x, y) = 0 \implies x = y$, `chainInfDist D` is a
`Metric.IsWeakMetric`. -/
theorem IsQuasiPseudometricType.isWeakMetric_chainInfDist {K : ℝ} {D : X → X → ℝ}
    (hD : IsQuasiPseudometricType K D) (hsep : ∀ ⦃x y : X⦄, D x y = 0 → x = y) :
    _root_.Metric.IsWeakMetric (chainInfDist D) := by
  refine _root_.Metric.isWeakMetric_iff.mpr ⟨hD.isQuasiPseudometric_chainInfDist, fun x y hxy ↦ ?_⟩
  exact hsep (le_antisymm
    (by simpa only [hxy, mul_zero] using hD.le_mul_chainInfDist x y) (hD.nonneg x y))

/-- For any $T_0$-quasi-pseudometric type $D$, the chain-infimal envelope of its symmetrization
$D^s$ is a `Metric.IsWeakMetric`. -/
theorem IsT0QuasiPseudometricType.isWeakMetric_chainInfDist_symmetrizeDist {K : ℝ}
    {D : X → X → ℝ} (hD : IsT0QuasiPseudometricType K D) :
    _root_.Metric.IsWeakMetric (chainInfDist (_root_.Metric.symmetrizeDist D)) :=
  hD.isQuasiPseudometricType.symmetrizeDist.isWeakMetric_chainInfDist fun _ _ h0 ↦
    hD.isMetricType_symmetrizeDist.eq_of_eq_zero h0

end ChainInfDist

end QuasiUniformity

namespace Metric

variable {X : Type*}

/-- The chain-infimal envelope $\tilde{d}$ of any `PaperLib.Metric.IsMetricType` $d$ is a genuine
`QuasiUniformity.IsMetricDist`. -/
theorem IsMetricType.isMetricDist_chainInfDist {K : ℝ} {d : X → X → ℝ}
    (hd : IsMetricType K d) : IsMetricDist (QuasiUniformity.chainInfDist d) := by
  refine isMetricDist_iff.mpr
    ⟨isPseudometric_iff.mpr ⟨hd.isQuasiPseudometricType.isQuasiPseudometric_chainInfDist,
      hd.chainInfDist_symm⟩, fun x y hxy ↦ ?_⟩
  exact hd.eq_of_eq_zero (le_antisymm
    (by simpa only [hxy, mul_zero] using hd.isQuasiPseudometricType.le_mul_chainInfDist x y)
    (hd.nonneg x y))

end Metric

namespace QuasiUniformity

section ChainInfDist

variable {X : Type*}

/-- Forward convergence for `chainInfDist D` coincides with forward convergence for $D$. -/
theorem IsQuasiPseudometricType.dConverges_chainInfDist_iff {K : ℝ} {D : X → X → ℝ}
    (hD : IsQuasiPseudometricType K D) {u : ℕ → X} {x : X} :
    DConverges (chainInfDist D) u x ↔ DConverges D u x := by
  rw [dConverges_iff, dConverges_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [mul_zero] using h.const_mul K) (fun n ↦ hD.nonneg x (u n))
      (fun n ↦ hD.le_mul_chainInfDist x (u n))
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
      (fun n ↦ hD.chainInfDist_nonneg x (u n)) (fun n ↦ hD.chainInfDist_le x (u n))

/-- Backward convergence for `chainInfDist D` coincides with backward convergence for $D$. -/
theorem IsQuasiPseudometricType.dConverges_dualPremetric_chainInfDist_iff {K : ℝ} {D : X → X → ℝ}
    (hD : IsQuasiPseudometricType K D) {u : ℕ → X} {x : X} :
    DConverges (_root_.QuasiUniformity.dualPremetric (chainInfDist D)) u x ↔
      DConverges (_root_.QuasiUniformity.dualPremetric D) u x := by
  rw [dConverges_dualPremetric_iff, dConverges_dualPremetric_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [mul_zero] using h.const_mul K) (fun n ↦ hD.nonneg (u n) x)
      (fun n ↦ hD.le_mul_chainInfDist (u n) x)
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
      (fun n ↦ hD.chainInfDist_nonneg (u n) x) (fun n ↦ hD.chainInfDist_le (u n) x)

/-- Bidirectional convergence for $(\tilde{D})^s$ coincides with bidirectional convergence for
$D^s$. -/
theorem IsQuasiPseudometricType.dConverges_symmetrizeDist_chainInfDist_iff {K : ℝ}
    {D : X → X → ℝ} (hD : IsQuasiPseudometricType K D) {u : ℕ → X} {x : X} :
    DConverges (_root_.Metric.symmetrizeDist (chainInfDist D)) u x ↔
      DConverges (_root_.Metric.symmetrizeDist D) u x := by
  rw [IsPremetric.dConverges_symmetrizeDist_iff hD.isQuasiPseudometric_chainInfDist.isPremetric,
    IsPremetric.dConverges_symmetrizeDist_iff hD.isPremetric, hD.dConverges_chainInfDist_iff,
    hD.dConverges_dualPremetric_chainInfDist_iff]

/-- Forward weak-Cauchyness for `chainInfDist D` coincides with forward weak-Cauchyness for $D$.
-/
theorem IsQuasiPseudometricType.isWeakCauchy_chainInfDist_iff {K : ℝ} {D : X → X → ℝ}
    (hD : IsQuasiPseudometricType K D) {u : ℕ → X} :
    _root_.Metric.IsWeakCauchy (chainInfDist D) u ↔ _root_.Metric.IsWeakCauchy D u := by
  refine ⟨fun h ↦ h.of_le_mul hD.chainInfDist_nonneg hD.le_mul_chainInfDist,
    fun h ↦ h.of_le_mul (C := 1) hD.nonneg fun x y ↦ ?_⟩
  simpa only [one_mul] using hD.chainInfDist_le x y

/-- Bidirectional weak-Cauchyness for $(\tilde{D})^s$ coincides with bidirectional
weak-Cauchyness for $D^s$. -/
theorem IsQuasiPseudometricType.isWeakCauchy_symmetrizeDist_chainInfDist_iff {K : ℝ}
    {D : X → X → ℝ} (hD : IsQuasiPseudometricType K D) {u : ℕ → X} :
    _root_.Metric.IsWeakCauchy (_root_.Metric.symmetrizeDist (chainInfDist D)) u ↔
      _root_.Metric.IsWeakCauchy (_root_.Metric.symmetrizeDist D) u := by
  rw [_root_.Metric.isWeakCauchy_symmetrizeDist_iff, _root_.Metric.isWeakCauchy_symmetrizeDist_iff,
    hD.isWeakCauchy_chainInfDist_iff]
  have hdual : ∀ v : ℕ → X,
      _root_.Metric.IsWeakCauchy (_root_.QuasiUniformity.dualPremetric (chainInfDist D)) v ↔
        _root_.Metric.IsWeakCauchy (_root_.QuasiUniformity.dualPremetric D) v := fun v ↦ by
    refine ⟨fun h ↦ h.of_le_mul (C := K) (fun a b ↦ hD.chainInfDist_nonneg b a) (fun a b ↦ ?_),
      fun h ↦ h.of_le_mul (C := 1) (fun a b ↦ hD.nonneg b a) (fun a b ↦ ?_)⟩
    · simpa only [dualPremetric_apply] using hD.le_mul_chainInfDist b a
    · simpa only [one_mul, dualPremetric_apply] using hD.chainInfDist_le b a
  rw [hdual u]

/-- Forward weak completeness of `chainInfDist D` coincides with forward weak completeness of
$D$. -/
theorem IsQuasiPseudometricType.isWeakComplete_chainInfDist_iff {K : ℝ} {D : X → X → ℝ}
    (hD : IsQuasiPseudometricType K D) :
    _root_.Metric.IsWeakComplete (chainInfDist D) ↔ _root_.Metric.IsWeakComplete D := by
  rw [_root_.Metric.isWeakComplete_iff, _root_.Metric.isWeakComplete_iff]
  refine ⟨fun h u hu ↦ ?_, fun h u hu ↦ ?_⟩
  · obtain ⟨x, hx⟩ := h u (hD.isWeakCauchy_chainInfDist_iff.mpr hu)
    exact ⟨x, hD.dConverges_chainInfDist_iff.mp (dConverges_iff.mpr hx)⟩
  · obtain ⟨x, hx⟩ := h u (hD.isWeakCauchy_chainInfDist_iff.mp hu)
    exact ⟨x, hD.dConverges_chainInfDist_iff.mpr (dConverges_iff.mpr hx)⟩

/-- Bicompleteness of `chainInfDist D` coincides with bicompleteness of $D$. -/
theorem IsQuasiPseudometricType.isBicomplete_chainInfDist_iff {K : ℝ} {D : X → X → ℝ}
    (hD : IsQuasiPseudometricType K D) :
    IsBicomplete (chainInfDist D) ↔ IsBicomplete D := by
  rw [isBicomplete_iff, isBicomplete_iff, _root_.Metric.isWeakComplete_iff,
    _root_.Metric.isWeakComplete_iff]
  refine ⟨fun h u hu ↦ ?_, fun h u hu ↦ ?_⟩
  · obtain ⟨x, hx⟩ := h u (hD.isWeakCauchy_symmetrizeDist_chainInfDist_iff.mpr hu)
    exact ⟨x, hD.dConverges_symmetrizeDist_chainInfDist_iff.mp (dConverges_iff.mpr hx)⟩
  · obtain ⟨x, hx⟩ := h u (hD.isWeakCauchy_symmetrizeDist_chainInfDist_iff.mp hu)
    exact ⟨x, hD.dConverges_symmetrizeDist_chainInfDist_iff.mpr (dConverges_iff.mpr hx)⟩

/-- Forward ball inclusion $B^+_{\tilde{D}}(x, r / K) \subseteq B^+_D(x, r)$. -/
theorem IsQuasiPseudometricType.forwardOpenBall_chainInfDist_subset {K : ℝ} {D : X → X → ℝ}
    (hD : IsQuasiPseudometricType K D) (x : X) (r : ℝ) :
    forwardOpenBall (chainInfDist D) x (r / K) ⊆ forwardOpenBall D x r := fun y hy ↦ by
  rw [mem_forwardOpenBall] at hy ⊢
  exact (hD.le_mul_chainInfDist x y).trans_lt ((lt_div_iff₀' hD.pos).mp hy)

/-- Forward ball inclusion $B^+_D(x, r) \subseteq B^+_{\tilde{D}}(x, r)$. -/
theorem IsQuasiPseudometricType.forwardOpenBall_subset_chainInfDist {K : ℝ} {D : X → X → ℝ}
    (hD : IsQuasiPseudometricType K D) (x : X) (r : ℝ) :
    forwardOpenBall D x r ⊆ forwardOpenBall (chainInfDist D) x r := fun y hy ↦ by
  rw [mem_forwardOpenBall] at hy ⊢
  exact (hD.chainInfDist_le x y).trans_lt hy

/-- A quasi-pseudometric type $D$ and its chain-infimal envelope `chainInfDist D` have
equivalent small forward balls. -/
theorem IsQuasiPseudometricType.haveEquivalentSmallBalls_chainInfDist {K : ℝ} {D : X → X → ℝ}
    (hD : IsQuasiPseudometricType K D) :
    _root_.Metric.HaveEquivalentSmallBalls D (chainInfDist D) :=
  _root_.Metric.haveEquivalentSmallBalls_of_mul_bounds (C₁ := K) (C₂ := 1) hD.le_mul_chainInfDist
    (fun x y ↦ by simpa only [one_mul] using hD.chainInfDist_le x y)
    hD.nonneg hD.chainInfDist_nonneg

/-- A quasi-pseudometric type $D$ and its chain-infimal envelope `chainInfDist D` induce
identical forward-ball topologies. -/
theorem IsQuasiPseudometricType.weakMetricTopology_eq_chainInfDist {K : ℝ} {D : X → X → ℝ}
    (hD : IsQuasiPseudometricType K D) :
    _root_.Metric.weakMetricTopology D = _root_.Metric.weakMetricTopology (chainInfDist D) :=
  _root_.Metric.weakMetricTopology_eq_of_haveEquivalentSmallBalls
    hD.haveEquivalentSmallBalls_chainInfDist

end ChainInfDist

/-! ### Weighted Chain Bounds and Cauchy Criteria -/

section WeightedChainAndCauchy

variable {X : Type*}

private lemma exists_chainSum_eq_sum_range (D : X → X → ℝ) :
    ∀ (m : ℕ) (y : ℕ → X),
      ∃ zs : List X, chainSum D (y 0) zs (y (m + 1)) =
        ∑ i ∈ Finset.range (m + 1), D (y i) (y (i + 1))
  | 0, y => ⟨[], by simp⟩
  | m + 1, y => by
      obtain ⟨zs, hzs⟩ := exists_chainSum_eq_sum_range D m (fun k ↦ y (k + 1))
      refine ⟨y 1 :: zs, ?_⟩
      rw [chainSum_cons, hzs,
        Finset.sum_range_succ' (fun i ↦ D (y i) (y (i + 1))) (m + 1), add_comm]

/-- Uniform chain bound: for every sequence $x : \mathbb{N} \to X$ and $n \in \mathbb{N}$ in a
quasi-pseudometric type space $(X, D)$ with constant $K$,
$D(x_0, x_n) \le K \sum_{i = 0}^{n - 1} D(x_i, x_{i + 1})$. -/
theorem IsQuasiPseudometricType.dist_le_mul_sum {K : ℝ} {D : X → X → ℝ}
    (hD : IsQuasiPseudometricType K D) (x : ℕ → X) :
    ∀ n : ℕ, D (x 0) (x n) ≤ K * ∑ i ∈ Finset.range n, D (x i) (x (i + 1))
  | 0 => by simp [hD.self (x 0)]
  | m + 1 => by
      obtain ⟨zs, hzs⟩ := exists_chainSum_eq_sum_range D m x
      simpa only [hzs] using hD.chain_le (x 0) (x (m + 1)) zs

private lemma dist_le_weighted_chain_sum_succ {K : ℝ} {D : X → X → ℝ}
    (hD : IsQuasiPseudometricType K D) :
    ∀ (m : ℕ) (x : ℕ → X),
      D (x 0) (x (m + 1)) ≤
        (∑ i ∈ Finset.range m, K ^ (i + 1) * D (x i) (x (i + 1))) +
          K ^ m * D (x m) (x (m + 1))
  | 0, x => by simp
  | m + 1, x => by
      have ih := dist_le_weighted_chain_sum_succ hD m (fun k ↦ x (k + 1))
      calc
        D (x 0) (x (m + 2)) ≤ K * (D (x 0) (x 1) + D (x 1) (x (m + 2))) :=
          hD.triangle (x 0) (x (m + 2)) (x 1)
        _ ≤ K * (D (x 0) (x 1) +
              ((∑ i ∈ Finset.range m, K ^ (i + 1) * D (x (i + 1)) (x (i + 2))) +
                K ^ m * D (x (m + 1)) (x (m + 2)))) := by
            refine mul_le_mul_of_nonneg_left ?_ hD.pos.le
            linarith
        _ = (K ^ 1 * D (x 0) (x 1) +
              ∑ i ∈ Finset.range m, K ^ (i + 2) * D (x (i + 1)) (x (i + 2))) +
              K ^ (m + 1) * D (x (m + 1)) (x (m + 2)) := by
            rw [mul_add, mul_add, pow_one, Finset.mul_sum]
            have hsum :
                (∑ i ∈ Finset.range m, K * (K ^ (i + 1) * D (x (i + 1)) (x (i + 2)))) =
                  ∑ i ∈ Finset.range m, K ^ (i + 2) * D (x (i + 1)) (x (i + 2)) :=
              Finset.sum_congr rfl fun i _ ↦ by ring
            rw [hsum]
            ring
        _ = (∑ i ∈ Finset.range (m + 1), K ^ (i + 1) * D (x i) (x (i + 1))) +
              K ^ (m + 1) * D (x (m + 1)) (x (m + 2)) := by
            rw [Finset.sum_range_succ']
            ring

/-- Iterated weighted triangle inequality for $1 \le n$:
$D(x_0, x_n) \le \sum_{i = 0}^{n - 2} K^{i + 1} D(x_i, x_{i + 1}) + K^{n - 1} D(x_{n - 1}, x_n)$.
-/
theorem IsQuasiPseudometricType.dist_le_weighted_chain_sum {K : ℝ} {D : X → X → ℝ}
    (hD : IsQuasiPseudometricType K D) (x : ℕ → X) {n : ℕ} (hn : 1 ≤ n) :
    D (x 0) (x n) ≤
      (∑ i ∈ Finset.range (n - 1), K ^ (i + 1) * D (x i) (x (i + 1))) +
        K ^ (n - 1) * D (x (n - 1)) (x n) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  simpa only [Nat.add_comm 1 m, Nat.add_sub_cancel] using dist_le_weighted_chain_sum_succ hD m x

/-- Iterated power-weighted chain bound:
$D(x_0, x_n) \le \sum_{i = 0}^{n - 1} K^{i + 1} D(x_i, x_{i + 1})$. -/
theorem IsQuasiPseudometricType.dist_le_sum_pow_succ_mul {K : ℝ} {D : X → X → ℝ}
    (hD : IsQuasiPseudometricType K D) (x : ℕ → X) (n : ℕ) :
    D (x 0) (x n) ≤ ∑ i ∈ Finset.range n, K ^ (i + 1) * D (x i) (x (i + 1)) := by
  rcases lt_or_ge K 1 with hK | hK
  · rw [hD.eq_zero_of_lt_one hK]
    exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (pow_nonneg hD.pos.le _) (hD.nonneg _ _)
  · calc
      D (x 0) (x n) ≤ K * ∑ i ∈ Finset.range n, D (x i) (x (i + 1)) := hD.dist_le_mul_sum x n
      _ = ∑ i ∈ Finset.range n, K * D (x i) (x (i + 1)) := Finset.mul_sum _ _ _
      _ ≤ ∑ i ∈ Finset.range n, K ^ (i + 1) * D (x i) (x (i + 1)) := by
          refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right ?_ (hD.nonneg _ _)
          simpa only [pow_one] using pow_le_pow_right₀ hK (Nat.succ_pos i)

/-- Weighted step-sum bound: if $w_i \ge c > 0$ for all $i$ and $m \le n$, then
$D(x_m, x_n) \le \frac{K}{c} \sum_{i = m}^{n - 1} w_i D(x_i, x_{i + 1})$. -/
theorem IsQuasiPseudometricType.dist_le_div_mul_sum_weights {K : ℝ} {D : X → X → ℝ}
    (hD : IsQuasiPseudometricType K D) {x : ℕ → X} {w : ℕ → ℝ} {c : ℝ}
    {m n : ℕ} (hmn : m ≤ n) (hw : ∀ i : ℕ, c ≤ w i) (hc : 0 < c) :
    D (x m) (x n) ≤ (K / c) * ∑ i ∈ Finset.Ico m n, w i * D (x i) (x (i + 1)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  have hchain := hD.dist_le_mul_sum (fun j ↦ x (m + j)) k
  simp only [Nat.add_zero] at hchain
  have hchain' : D (x m) (x (m + k)) ≤
      K * ∑ i ∈ Finset.Ico m (m + k), D (x i) (x (i + 1)) := by
    have hsum_eq : (∑ j ∈ Finset.range k, D (x (m + j)) (x (m + (j + 1)))) =
        ∑ i ∈ Finset.Ico m (m + k), D (x i) (x (i + 1)) := by
      rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Nat.add_assoc]
    rwa [hsum_eq] at hchain
  have hweight : K * (∑ i ∈ Finset.Ico m (m + k), D (x i) (x (i + 1))) ≤
      (K / c) * ∑ i ∈ Finset.Ico m (m + k), w i * D (x i) (x (i + 1)) := by
    have hinner : c * ∑ i ∈ Finset.Ico m (m + k), D (x i) (x (i + 1)) ≤
        ∑ i ∈ Finset.Ico m (m + k), w i * D (x i) (x (i + 1)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_right (hw i) (hD.nonneg (x i) (x (i + 1)))
    have hmul := mul_le_mul_of_nonneg_left hinner (div_pos hD.pos hc).le
    have hkc : (K / c) * (c * ∑ i ∈ Finset.Ico m (m + k), D (x i) (x (i + 1))) =
        K * ∑ i ∈ Finset.Ico m (m + k), D (x i) (x (i + 1)) := by
      have hcne : c ≠ 0 := hc.ne'
      field_simp [hcne]
    linarith
  exact hchain'.trans hweight

/-- Weighted step-sum Cauchy criterion: if $w_n \ge c > 0$ and
$\sum_{n = 0}^{\infty} w_n D(x_n, x_{n + 1}) < \infty$, then $(x_n)$ is forward weak-Cauchy. -/
theorem IsQuasiPseudometricType.isWeakCauchy_of_summable_weights {K : ℝ} {D : X → X → ℝ}
    (hD : IsQuasiPseudometricType K D) {x : ℕ → X} {w : ℕ → ℝ} {c : ℝ}
    (hc : 0 < c) (hw : ∀ i : ℕ, c ≤ w i)
    (hsumm : Summable fun n : ℕ ↦ w n * D (x n) (x (n + 1))) :
    _root_.Metric.IsWeakCauchy D x := by
  intro ε hε
  have hδ : 0 < ε * c / K := div_pos (mul_pos hε hc) hD.pos
  have hcauchy : CauchySeq (fun n ↦ ∑ i ∈ Finset.range n, w i * D (x i) (x (i + 1))) :=
    hsumm.hasSum.tendsto_sum_nat.cauchySeq
  obtain ⟨N, hN⟩ := _root_.Metric.cauchySeq_iff.mp hcauchy (ε * c / K) hδ
  refine ⟨N, fun m n hm hmn ↦ ?_⟩
  have hdist := hN n (hm.trans hmn) m hm
  rw [Real.dist_eq, ← Finset.sum_Ico_eq_sub _ hmn] at hdist
  have hterm_nn : ∀ i : ℕ, 0 ≤ w i * D (x i) (x (i + 1)) := fun i ↦
    mul_nonneg (hc.le.trans (hw i)) (hD.nonneg (x i) (x (i + 1)))
  have hsum_nn : 0 ≤ ∑ i ∈ Finset.Ico m n, w i * D (x i) (x (i + 1)) :=
    Finset.sum_nonneg fun i _ ↦ hterm_nn i
  rw [abs_of_nonneg hsum_nn] at hdist
  have hle := hD.dist_le_div_mul_sum_weights (x := x) hmn hw hc
  have hmul := mul_lt_mul_of_pos_left hdist (div_pos hD.pos hc)
  have heq : (K / c) * (ε * c / K) = ε := by
    have hKne : K ≠ 0 := hD.pos.ne'
    have hcne : c ≠ 0 := hc.ne'
    field_simp [hKne, hcne]
  linarith

/-- Symmetrized weighted step-sum Cauchy criterion: if $w_n \ge c > 0$ and
$\sum_{n = 0}^{\infty} w_n D^s(x_n, x_{n + 1}) < \infty$, then $(x_n)$ is $D^s$-Cauchy. -/
theorem IsQuasiPseudometricType.isWeakCauchy_symmetrizeDist_of_summable_weights {K : ℝ}
    {D : X → X → ℝ} (hD : IsQuasiPseudometricType K D) {x : ℕ → X} {w : ℕ → ℝ} {c : ℝ}
    (hc : 0 < c) (hw : ∀ i : ℕ, c ≤ w i)
    (hsumm : Summable fun n : ℕ ↦ w n * _root_.Metric.symmetrizeDist D (x n) (x (n + 1))) :
    _root_.Metric.IsWeakCauchy (_root_.Metric.symmetrizeDist D) x :=
  hD.symmetrizeDist.isWeakCauchy_of_summable_weights hc hw hsumm

private lemma step_le_pow_mul {f : ℕ → ℝ} {γ : ℝ} (hγ0 : 0 ≤ γ)
    (hratio : ∀ n : ℕ, f (n + 1) ≤ γ * f n) : ∀ n : ℕ, f n ≤ γ ^ n * f 0
  | 0 => by simp
  | n + 1 => by
      have ih := step_le_pow_mul hγ0 hratio n
      calc
        f (n + 1) ≤ γ * f n := hratio n
        _ ≤ γ * (γ ^ n * f 0) := mul_le_mul_of_nonneg_left ih hγ0
        _ = γ ^ (n + 1) * f 0 := by ring

/-- Geometric step-contraction Cauchy criterion: for *every* $\gamma \in [0, 1)$, any sequence
$(x_n)$ satisfying $D(x_{n + 1}, x_{n + 2}) \le \gamma\,D(x_n, x_{n + 1})$ for all $n$ is
forward weak-Cauchy. -/
theorem IsQuasiPseudometricType.isWeakCauchy_of_step_le_mul {K : ℝ} {D : X → X → ℝ}
    (hD : IsQuasiPseudometricType K D) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {x : ℕ → X}
    (hratio : ∀ n : ℕ, D (x (n + 1)) (x (n + 2)) ≤ γ * D (x n) (x (n + 1))) :
    _root_.Metric.IsWeakCauchy D x := by
  have hstep : ∀ n : ℕ, D (x n) (x (n + 1)) ≤ γ ^ n * D (x 0) (x 1) :=
    step_le_pow_mul hγ0 hratio
  have hsumm : Summable fun n : ℕ ↦ (1 : ℝ) * D (x n) (x (n + 1)) :=
    Summable.of_nonneg_of_le (fun n ↦ by simpa only [one_mul] using hD.nonneg (x n) (x (n + 1)))
      (fun n ↦ by simpa only [one_mul] using hstep n)
      ((summable_geometric_of_lt_one hγ0 hγ1).mul_right (D (x 0) (x 1)))
  exact hD.isWeakCauchy_of_summable_weights zero_lt_one (fun _ ↦ le_rfl) hsumm

/-- Dual geometric step-contraction Cauchy criterion: for *every* $\gamma \in [0, 1)$, if
$D(x_{n + 2}, x_{n + 1}) \le \gamma\,D(x_{n + 1}, x_n)$ for all $n$, then $(x_n)$ is forward
weak-Cauchy for `dualPremetric D` (i.e., backward Cauchy for $D$). -/
theorem IsQuasiPseudometricType.isWeakCauchy_dualPremetric_of_step_le_mul {K : ℝ} {D : X → X → ℝ}
    (hD : IsQuasiPseudometricType K D) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {x : ℕ → X}
    (hratio : ∀ n : ℕ, D (x (n + 2)) (x (n + 1)) ≤ γ * D (x (n + 1)) (x n)) :
    _root_.Metric.IsWeakCauchy (_root_.QuasiUniformity.dualPremetric D) x :=
  hD.dualPremetric.isWeakCauchy_of_step_le_mul hγ0 hγ1 fun n ↦ by
    simpa only [dualPremetric_apply] using hratio n

/-- Symmetzed geometric step-contraction Cauchy criterion: for *every* $\gamma \in [0, 1)$, if
$D^s(x_{n + 1}, x_{n + 2}) \le \gamma\,D^s(x_n, x_{n + 1})$ for all $n$, then $(x_n)$ is
$D^s$-Cauchy. -/
theorem IsQuasiPseudometricType.isWeakCauchy_symmetrizeDist_of_step_le_mul {K : ℝ}
    {D : X → X → ℝ} (hD : IsQuasiPseudometricType K D) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {x : ℕ → X}
    (hratio : ∀ n : ℕ, _root_.Metric.symmetrizeDist D (x (n + 1)) (x (n + 2)) ≤
      γ * _root_.Metric.symmetrizeDist D (x n) (x (n + 1))) :
    _root_.Metric.IsWeakCauchy (_root_.Metric.symmetrizeDist D) x :=
  hD.symmetrizeDist.isWeakCauchy_of_step_le_mul hγ0 hγ1 hratio

/-- Bidirectional geometric step-contraction Cauchy criterion from separate forward and backward
contractions. -/
theorem IsQuasiPseudometricType.isWeakCauchy_symmetrizeDist_of_both_step_le_mul {K : ℝ}
    {D : X → X → ℝ} (hD : IsQuasiPseudometricType K D) {γ₁ γ₂ : ℝ}
    (hγ₁0 : 0 ≤ γ₁) (hγ₁1 : γ₁ < 1) (hγ₂0 : 0 ≤ γ₂) (hγ₂1 : γ₂ < 1) {x : ℕ → X}
    (hfwd : ∀ n : ℕ, D (x (n + 1)) (x (n + 2)) ≤ γ₁ * D (x n) (x (n + 1)))
    (hbwd : ∀ n : ℕ, D (x (n + 2)) (x (n + 1)) ≤ γ₂ * D (x (n + 1)) (x n)) :
    _root_.Metric.IsWeakCauchy (_root_.Metric.symmetrizeDist D) x :=
  _root_.Metric.isWeakCauchy_symmetrizeDist_iff.mpr
    ⟨hD.isWeakCauchy_of_step_le_mul hγ₁0 hγ₁1 hfwd,
     hD.isWeakCauchy_dualPremetric_of_step_le_mul hγ₂0 hγ₂1 hbwd⟩

/-- Uniqueness of $D^s$-limits in any $T_0$-quasi-pseudometric type space. -/
theorem IsT0QuasiPseudometricType.dConverges_symmetrizeDist_unique {K : ℝ} {D : X → X → ℝ}
    (hD : IsT0QuasiPseudometricType K D) {u : ℕ → X} {a b : X}
    (ha : DConverges (_root_.Metric.symmetrizeDist D) u a)
    (hb : DConverges (_root_.Metric.symmetrizeDist D) u b) : a = b :=
  hD.isBMetric_max_one_symmetrizeDist.convergesTo_unique
    (dConverges_symmetrizeDist_iff_bMetric.mp ha)
    (dConverges_symmetrizeDist_iff_bMetric.mp hb)

/-- Every $D^s$-convergent sequence in a quasi-pseudometric type space is $D^s$-Cauchy. -/
theorem IsQuasiPseudometricType.isWeakCauchy_symmetrizeDist_of_dConverges {K : ℝ} {D : X → X → ℝ}
    (hD : IsQuasiPseudometricType K D) {u : ℕ → X} {a : X}
    (ha : DConverges (_root_.Metric.symmetrizeDist D) u a) :
    _root_.Metric.IsWeakCauchy (_root_.Metric.symmetrizeDist D) u := by
  intro ε hε
  have hδ : 0 < ε / (2 * K) := div_pos hε (mul_pos (by norm_num) hD.pos)
  obtain ⟨N, hN⟩ := ((IsPremetric.dConverges_iff_eps hD.symmetrizeDist.isPremetric).mp ha) _ hδ
  refine ⟨N, fun m n hm hmn ↦ ?_⟩
  have h1 : _root_.Metric.symmetrizeDist D (u m) a < ε / (2 * K) := by
    rw [_root_.Metric.symmetrizeDist_comm]
    exact hN m hm
  have h2 : _root_.Metric.symmetrizeDist D a (u n) < ε / (2 * K) := hN n (hm.trans hmn)
  have htri := hD.symmetrizeDist.triangle (u m) (u n) a
  have hmul :
      K * (_root_.Metric.symmetrizeDist D (u m) a + _root_.Metric.symmetrizeDist D a (u n)) <
        K * (2 * (ε / (2 * K))) :=
    mul_lt_mul_of_pos_left (by linarith) hD.pos
  have heq : K * (2 * (ε / (2 * K))) = ε := by
    have hKne : K ≠ 0 := hD.pos.ne'
    field_simp [hKne]
  linarith

/-- Adjacent distances $D(u_n, u_{n + 1})$ converge to $0$ along any forward weak-Cauchy
sequence in a premetric space. -/
theorem IsPremetric.tendsto_succ_of_isWeakCauchy {D : X → X → ℝ} (hD : IsPremetric D)
    {u : ℕ → X} (hu : _root_.Metric.IsWeakCauchy D u) :
    Filter.Tendsto (fun n ↦ D (u n) (u (n + 1))) Filter.atTop (nhds 0) := by
  rw [_root_.Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := (_root_.Metric.isWeakCauchy_iff.mp hu) ε hε
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hD.nonneg (u n) (u (n + 1)))]
  exact hN hn (Nat.le_succ n)

/-- Adjacent distances $D(u_n, u_{n + 1})$ converge to $0$ along any forward weak-Cauchy
sequence in a quasi-pseudometric type space. -/
theorem IsQuasiPseudometricType.tendsto_succ_of_isWeakCauchy {K : ℝ} {D : X → X → ℝ}
    (hD : IsQuasiPseudometricType K D) {u : ℕ → X} (hu : _root_.Metric.IsWeakCauchy D u) :
    Filter.Tendsto (fun n ↦ D (u n) (u (n + 1))) Filter.atTop (nhds 0) :=
  IsPremetric.tendsto_succ_of_isWeakCauchy hD.isPremetric hu

end WeightedChainAndCauchy

/-! ### Induced Topology, $T_0$ Separation, Hausdorffness, and Completeness Transfer -/

section TopologyAndSeparation

variable {X : Type*}

/-- Every forward open ball $B^+_D(x, r)$ ($r > 0$) in a quasi-pseudometric type space is a
neighborhood of $x$ in `Metric.weakMetricTopology D`. -/
theorem IsQuasiPseudometricType.forwardOpenBall_mem_nhds_weakMetricTopology {K : ℝ}
    {D : X → X → ℝ} (hD : IsQuasiPseudometricType K D) (x : X) {r : ℝ} (hr : 0 < r) :
    forwardOpenBall D x r ∈ @nhds X (_root_.Metric.weakMetricTopology D) x := by
  rw [hD.weakMetricTopology_eq_chainInfDist,
    _root_.Metric.mem_nhds_weakMetricTopology_iff hD.isQuasiPseudometric_chainInfDist]
  exact ⟨r / K, div_pos hr hD.pos, hD.forwardOpenBall_chainInfDist_subset x r⟩

/-- Neighborhood characterization in `Metric.weakMetricTopology D` for a quasi-pseudometric type
$D$. -/
theorem IsQuasiPseudometricType.mem_nhds_weakMetricTopology_iff {K : ℝ} {D : X → X → ℝ}
    (hD : IsQuasiPseudometricType K D) {x : X} {N : Set X} :
    N ∈ @nhds X (_root_.Metric.weakMetricTopology D) x ↔
      ∃ r > 0, forwardOpenBall D x r ⊆ N := by
  constructor
  · intro hN
    obtain ⟨U, hUN, hUopen, hxU⟩ :=
      (@mem_nhds_iff X (_root_.Metric.weakMetricTopology D) x N).mp hN
    obtain ⟨r, hr, hrU⟩ := (_root_.Metric.isOpen_weakMetricTopology_iff.mp hUopen) x hxU
    exact ⟨r, hr, hrU.trans hUN⟩
  · rintro ⟨r, hr, hrN⟩
    exact Filter.mem_of_superset (hD.forwardOpenBall_mem_nhds_weakMetricTopology x hr) hrN

/-- Filter convergence in `Metric.weakMetricTopology D` coincides with $D(x, f(a)) \to 0$ for
any quasi-pseudometric type $D$. -/
theorem IsQuasiPseudometricType.tendsto_nhds_weakMetricTopology_iff {α : Type*} {K : ℝ}
    {D : X → X → ℝ} (hD : IsQuasiPseudometricType K D) {l : Filter α} {f : α → X} {x : X} :
    Filter.Tendsto f l (@nhds X (_root_.Metric.weakMetricTopology D) x) ↔
      Filter.Tendsto (fun a ↦ D x (f a)) l (nhds 0) := by
  rw [hD.weakMetricTopology_eq_chainInfDist,
    _root_.Metric.tendsto_nhds_weakMetricTopology_iff hD.isQuasiPseudometric_chainInfDist]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [mul_zero] using h.const_mul K) (fun a ↦ hD.nonneg x (f a))
      (fun a ↦ hD.le_mul_chainInfDist x (f a))
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
      (fun a ↦ hD.chainInfDist_nonneg x (f a)) (fun a ↦ hD.chainInfDist_le x (f a))

/-- Sequential convergence in `Metric.weakMetricTopology D` coincides with
`PaperLib.QuasiUniformity.DConverges D u x`. -/
theorem IsQuasiPseudometricType.tendsto_weakMetricTopology_iff {K : ℝ} {D : X → X → ℝ}
    (hD : IsQuasiPseudometricType K D) {u : ℕ → X} {x : X} :
    Filter.Tendsto u Filter.atTop (@nhds X (_root_.Metric.weakMetricTopology D) x) ↔
      DConverges D u x := by
  simpa only [dConverges_iff] using
    hD.tendsto_nhds_weakMetricTopology_iff (l := Filter.atTop) (f := u) (x := x)

/-- A subset $A \subseteq X$ is closed in `Metric.weakMetricTopology D` if and only if it is
sequentially closed with respect to `PaperLib.QuasiUniformity.DConverges D`. -/
theorem IsQuasiPseudometricType.isClosed_weakMetricTopology_iff_seq {K : ℝ} {D : X → X → ℝ}
    (hD : IsQuasiPseudometricType K D) {A : Set X} :
    @IsClosed X (_root_.Metric.weakMetricTopology D) A ↔
      ∀ (u : ℕ → X) (x : X), (∀ n : ℕ, u n ∈ A) → DConverges D u x → x ∈ A := by
  rw [← @isOpen_compl_iff X A (_root_.Metric.weakMetricTopology D),
    _root_.Metric.isOpen_weakMetricTopology_iff]
  constructor
  · intro hopen u x hu hx
    by_contra hxA
    obtain ⟨r, hr, hsub⟩ := hopen x hxA
    obtain ⟨N, hN⟩ := ((IsPremetric.dConverges_iff_eps hD.isPremetric).mp hx) r hr
    exact hsub (mem_forwardOpenBall.mpr (hN N le_rfl)) (hu N)
  · intro hseq x hxA
    by_contra hno
    push Not at hno
    have hex : ∀ n : ℕ, ∃ y ∈ A, D x y < 1 / ((n : ℝ) + 1) := fun n ↦ by
      obtain ⟨y, hyB, hycompl⟩ := Set.not_subset.mp (hno (1 / ((n : ℝ) + 1)) (by positivity))
      rw [Set.mem_compl_iff, not_not] at hycompl
      exact ⟨y, hycompl, mem_forwardOpenBall.mp hyB⟩
    choose u huA huD using hex
    have hconv : DConverges D u x := by
      refine (IsPremetric.dConverges_iff_eps hD.isPremetric).mpr fun ε hε ↦ ?_
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
      refine ⟨N, fun n hn ↦ (huD n).trans_le ?_⟩
      exact (one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast Nat.add_le_add_right hn 1)).trans hN.le
    exact hxA (hseq u x huA hconv)

/-- A quasi-pseudometric type topology `Metric.weakMetricTopology D` is Hausdorff (`T2Space`) if
and only if `PaperLib.QuasiUniformity.DConverges D` limits are unique. -/
theorem IsQuasiPseudometricType.t2Space_weakMetricTopology_iff {K : ℝ} {D : X → X → ℝ}
    (hD : IsQuasiPseudometricType K D) :
    @T2Space X (_root_.Metric.weakMetricTopology D) ↔
      ∀ (u : ℕ → X) (a b : X), DConverges D u a → DConverges D u b → a = b := by
  let : TopologicalSpace X := _root_.Metric.weakMetricTopology D
  constructor
  · intro ht2 u a b ha hb
    exact tendsto_nhds_unique
      (hD.tendsto_weakMetricTopology_iff.mpr ha) (hD.tendsto_weakMetricTopology_iff.mpr hb)
  · intro huniq
    refine t2Space_iff_disjoint_nhds.mpr fun a b hab ↦ ?_
    by_contra hnot
    have hex : ∀ n : ℕ, ∃ y : X,
        y ∈ forwardOpenBall D a (1 / ((n : ℝ) + 1)) ∩
          forwardOpenBall D b (1 / ((n : ℝ) + 1)) := fun n ↦ by
      have ha_mem := hD.forwardOpenBall_mem_nhds_weakMetricTopology a
        (show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity)
      have hb_mem := hD.forwardOpenBall_mem_nhds_weakMetricTopology b
        (show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity)
      by_contra hempty
      rw [not_exists] at hempty
      apply hnot
      exact Filter.disjoint_iff.mpr ⟨forwardOpenBall D a (1 / ((n : ℝ) + 1)), ha_mem,
        forwardOpenBall D b (1 / ((n : ℝ) + 1)), hb_mem,
        Set.disjoint_iff_inter_eq_empty.mpr (Set.eq_empty_iff_forall_notMem.mpr hempty)⟩
    choose u hu using hex
    have hconv_of : ∀ c : X, (∀ n : ℕ, D c (u n) < 1 / ((n : ℝ) + 1)) →
        DConverges D u c := fun c hc ↦
      (IsPremetric.dConverges_iff_eps hD.isPremetric).mpr fun ε hε ↦ by
        obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
        refine ⟨N, fun n hn ↦ (hc n).trans_le ?_⟩
        exact (one_div_le_one_div_of_le (by positivity)
          (by exact_mod_cast Nat.add_le_add_right hn 1)).trans hN.le
    exact hab (huniq u a b
      (hconv_of a fun n ↦ mem_forwardOpenBall.mp (hu n).1)
      (hconv_of b fun n ↦ mem_forwardOpenBall.mp (hu n).2))

/-- For any $T_0$-quasi-pseudometric type $D$, the induced topology `Metric.weakMetricTopology D`
is $T_0$. -/
theorem IsT0QuasiPseudometricType.t0Space_weakMetricTopology {K : ℝ} {D : X → X → ℝ}
    (hD : IsT0QuasiPseudometricType K D) :
    @T0Space X (_root_.Metric.weakMetricTopology D) := by
  let : TopologicalSpace X := _root_.Metric.weakMetricTopology D
  refine (t0Space_iff_inseparable X).mpr fun x y hxy ↦ ?_
  have hle0 : ∀ a b : X, Inseparable a b → D a b = 0 := fun a b hab ↦ by
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (hD.nonneg a b)
    have hmem : forwardOpenBall D a ε ∈ nhds b := by
      rw [← hab.nhds_eq]
      exact hD.isQuasiPseudometricType.forwardOpenBall_mem_nhds_weakMetricTopology a hε
    exact (mem_forwardOpenBall.mp (mem_of_mem_nhds hmem)).le.trans (by linarith)
  exact hD.eq_of_eq_zero (hle0 x y hxy) (hle0 y x hxy.symm)

/-- For any $T_0$-quasi-pseudometric type $D$, the symmetrized topology
`Metric.weakMetricTopology (Metric.symmetrizeDist D)` is Hausdorff (`T2Space`). -/
theorem IsT0QuasiPseudometricType.t2Space_weakMetricTopology_symmetrizeDist {K : ℝ}
    {D : X → X → ℝ} (hD : IsT0QuasiPseudometricType K D) :
    @T2Space X (_root_.Metric.weakMetricTopology (_root_.Metric.symmetrizeDist D)) :=
  hD.isQuasiPseudometricType.symmetrizeDist.t2Space_weakMetricTopology_iff.mpr
    fun _ _ _ ha hb ↦ hD.dConverges_symmetrizeDist_unique ha hb

/-- For any $T_0$-quasi-pseudometric type $D$, the symmetrized topology
`Metric.weakMetricTopology (Metric.symmetrizeDist D)` coincides with the metric topology induced
by `Metric.symmetrizeMetricSpace hD.isWeakMetric_chainInfDist_symmetrizeDist`. -/
theorem IsT0QuasiPseudometricType.weakMetricTopology_symmetrizeDist_eq_metric
    {K : ℝ} {D : X → X → ℝ} (hD : IsT0QuasiPseudometricType K D) :
    _root_.Metric.weakMetricTopology (_root_.Metric.symmetrizeDist D) =
      (_root_.Metric.symmetrizeMetricSpace
        hD.isWeakMetric_chainInfDist_symmetrizeDist).toUniformSpace.toTopologicalSpace := by
  let m : MetricSpace X :=
    _root_.Metric.symmetrizeMetricSpace hD.isWeakMetric_chainInfDist_symmetrizeDist
  have hdist : @dist X m.toDist = chainInfDist (_root_.Metric.symmetrizeDist D) := by
    ext x y
    rw [_root_.Metric.dist_symmetrizeMetricSpace, _root_.Metric.symmetrizeDist_apply,
      hD.isMetricType_symmetrizeDist.chainInfDist_symm x y, max_self]
  calc
    _root_.Metric.weakMetricTopology (_root_.Metric.symmetrizeDist D)
      = _root_.Metric.weakMetricTopology (chainInfDist (_root_.Metric.symmetrizeDist D)) :=
        hD.isQuasiPseudometricType.symmetrizeDist.weakMetricTopology_eq_chainInfDist
    _ = _root_.Metric.weakMetricTopology (@dist X m.toDist) := by rw [hdist]
    _ = m.toUniformSpace.toTopologicalSpace :=
      @_root_.Metric.weakMetricTopology_dist X m.toPseudoMetricSpace

/-- For any $T_0$-quasi-pseudometric type $D$, the symmetrized topology
`Metric.weakMetricTopology (Metric.symmetrizeDist D)` is metrizable. -/
theorem IsT0QuasiPseudometricType.metrizableSpace_weakMetricTopology_symmetrizeDist {K : ℝ}
    {D : X → X → ℝ} (hD : IsT0QuasiPseudometricType K D) :
    @TopologicalSpace.MetrizableSpace X
      (_root_.Metric.weakMetricTopology (_root_.Metric.symmetrizeDist D)) := by
  let : MetricSpace X :=
    _root_.Metric.symmetrizeMetricSpace hD.isWeakMetric_chainInfDist_symmetrizeDist
  rw [hD.weakMetricTopology_symmetrizeDist_eq_metric]
  infer_instance

end TopologyAndSeparation

end QuasiUniformity

namespace Metric

variable {X : Type*}

/-- For any `PaperLib.Metric.IsMetricType` $d$, `Metric.weakMetricTopology d` is Hausdorff
(`T2Space`). -/
theorem IsMetricType.t2Space_weakMetricTopology {K : ℝ} {d : X → X → ℝ}
    (hd : IsMetricType K d) : @T2Space X (_root_.Metric.weakMetricTopology d) := by
  have hsymm : _root_.Metric.symmetrizeDist d = d := by
    ext x y
    rw [_root_.Metric.symmetrizeDist_apply, hd.symm x y, max_self]
  have ht2 := hd.isT0QuasiPseudometricType.t2Space_weakMetricTopology_symmetrizeDist
  rwa [hsymm] at ht2

/-- For any `PaperLib.Metric.IsMetricType` $d$, `Metric.weakMetricTopology d` is metrizable. -/
theorem IsMetricType.metrizableSpace_weakMetricTopology {K : ℝ} {d : X → X → ℝ}
    (hd : IsMetricType K d) :
    @TopologicalSpace.MetrizableSpace X (_root_.Metric.weakMetricTopology d) := by
  have hsymm : _root_.Metric.symmetrizeDist d = d := by
    ext x y
    rw [_root_.Metric.symmetrizeDist_apply, hd.symm x y, max_self]
  have hmet := hd.isT0QuasiPseudometricType.metrizableSpace_weakMetricTopology_symmetrizeDist
  rwa [hsymm] at hmet

end Metric

namespace QuasiUniformity

section TopologyAndSeparation

variable {X : Type*}

/-- Under a quasi-symmetry bound $D(y, x) \le C\,D(x, y)$ on a quasi-pseudometric type space,
`Metric.weakMetricTopology (Metric.symmetrizeDist D) = Metric.weakMetricTopology D`. -/
theorem IsQuasiPseudometricType.weakMetricTopology_symmetrizeDist_eq_of_dual_le_mul {K C : ℝ}
    {D : X → X → ℝ} (hD : IsQuasiPseudometricType K D) (hsymm : ∀ x y : X, D y x ≤ C * D x y) :
    _root_.Metric.weakMetricTopology (_root_.Metric.symmetrizeDist D) =
      _root_.Metric.weakMetricTopology D := by
  refine _root_.Metric.weakMetricTopology_symmetrizeDist_eq ?_
  refine _root_.Metric.haveEquivalentSmallBalls_of_mul_bounds (C₁ := C) (C₂ := C)
    (fun x y ↦ by rw [dualPremetric_apply]; exact hsymm y x)
    (fun x y ↦ by rw [dualPremetric_apply]; exact hsymm x y)
    hD.nonneg (fun x y ↦ by rw [dualPremetric_apply]; exact hD.nonneg y x)

/-- Under a quasi-symmetry bound $D(y, x) \le C\,D(x, y)$ on a $T_0$-quasi-pseudometric type
space, `Metric.weakMetricTopology (Metric.symmetrizeDist D) = Metric.weakMetricTopology D`. -/
theorem IsT0QuasiPseudometricType.weakMetricTopology_symmetrizeDist_eq_of_dual_le_mul {K C : ℝ}
    {D : X → X → ℝ} (hD : IsT0QuasiPseudometricType K D)
    (hsymm : ∀ x y : X, D y x ≤ C * D x y) :
    _root_.Metric.weakMetricTopology (_root_.Metric.symmetrizeDist D) =
      _root_.Metric.weakMetricTopology D :=
  hD.isQuasiPseudometricType.weakMetricTopology_symmetrizeDist_eq_of_dual_le_mul hsymm

/-- Under a quasi-symmetry bound $D(y, x) \le C\,D(x, y)$ on a quasi-pseudometric type space,
forward weak completeness of $D$ is equivalent to bicompleteness of $D$. -/
theorem IsQuasiPseudometricType.isWeakComplete_iff_isBicomplete_of_dual_le_mul {K C : ℝ}
    {D : X → X → ℝ} (hD : IsQuasiPseudometricType K D) (hsymm : ∀ x y : X, D y x ≤ C * D x y) :
    _root_.Metric.IsWeakComplete D ↔ IsBicomplete D := by
  have h1 : ∀ x y : X, D x y ≤ 1 * _root_.Metric.symmetrizeDist D x y := fun x y ↦ by
    simpa only [one_mul] using _root_.Metric.le_symmetrizeDist_left D x y
  have h2 : ∀ x y : X, _root_.Metric.symmetrizeDist D x y ≤ max C 1 * D x y := fun x y ↦ by
    rw [_root_.Metric.symmetrizeDist_apply]
    exact max_le (le_mul_of_one_le_left (hD.nonneg x y) (le_max_right C 1))
      ((hsymm x y).trans (mul_le_mul_of_nonneg_right (le_max_left C 1) (hD.nonneg x y)))
  have hconv : ∀ (u : ℕ → X) (x : X),
      DConverges D u x ↔ DConverges (_root_.Metric.symmetrizeDist D) u x := fun u x ↦ by
    rw [dConverges_iff, dConverges_iff]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa only [mul_zero] using h.const_mul (max C 1))
        (fun n ↦ hD.symmetrizeDist.nonneg x (u n)) (fun n ↦ h2 x (u n))
    · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa only [one_mul] using h)
        (fun n ↦ hD.nonneg x (u n)) (fun n ↦ by simpa only [one_mul] using h1 x (u n))
  have hcauchy : ∀ u : ℕ → X,
      _root_.Metric.IsWeakCauchy D u ↔
        _root_.Metric.IsWeakCauchy (_root_.Metric.symmetrizeDist D) u := fun u ↦
    ⟨fun hu ↦ hu.of_le_mul hD.nonneg h2, fun hu ↦ hu.of_le_mul hD.symmetrizeDist.nonneg h1⟩
  rw [isBicomplete_iff, _root_.Metric.isWeakComplete_iff, _root_.Metric.isWeakComplete_iff]
  refine ⟨fun h u hu ↦ ?_, fun h u hu ↦ ?_⟩
  · obtain ⟨x, hx⟩ := h u ((hcauchy u).mpr hu)
    exact ⟨x, (hconv u x).mp (dConverges_iff.mpr hx)⟩
  · obtain ⟨x, hx⟩ := h u ((hcauchy u).mp hu)
    exact ⟨x, (hconv u x).mpr (dConverges_iff.mpr hx)⟩

/-- Under a quasi-symmetry bound $D(y, x) \le C\,D(x, y)$ on a $T_0$-quasi-pseudometric type
space, forward weak completeness of $D$ is equivalent to bicompleteness of $D$. -/
theorem IsT0QuasiPseudometricType.isWeakComplete_iff_isBicomplete_of_dual_le_mul {K C : ℝ}
    {D : X → X → ℝ} (hD : IsT0QuasiPseudometricType K D)
    (hsymm : ∀ x y : X, D y x ≤ C * D x y) :
    _root_.Metric.IsWeakComplete D ↔ IsBicomplete D :=
  hD.isQuasiPseudometricType.isWeakComplete_iff_isBicomplete_of_dual_le_mul hsymm

/-- Bicompleteness of a $T_0$-quasi-pseudometric type $D$ is equivalent to `CompleteSpace` of
the metric space induced by `chainInfDist (Metric.symmetrizeDist D)`. -/
theorem IsT0QuasiPseudometricType.isBicomplete_iff_completeSpace_chainInfDist {K : ℝ}
    {D : X → X → ℝ} (hD : IsT0QuasiPseudometricType K D) :
    IsBicomplete D ↔
      @CompleteSpace X
        (_root_.Metric.symmetrizeMetricSpace
          hD.isWeakMetric_chainInfDist_symmetrizeDist).toUniformSpace := by
  let m : MetricSpace X :=
    _root_.Metric.symmetrizeMetricSpace hD.isWeakMetric_chainInfDist_symmetrizeDist
  have hdist : @dist X m.toDist = chainInfDist (_root_.Metric.symmetrizeDist D) := by
    ext x y
    rw [_root_.Metric.dist_symmetrizeMetricSpace, _root_.Metric.symmetrizeDist_apply,
      hD.isMetricType_symmetrizeDist.chainInfDist_symm x y, max_self]
  have heq : _root_.Metric.IsWeakComplete (@dist X m.toDist) ↔
      _root_.Metric.IsWeakComplete (chainInfDist (_root_.Metric.symmetrizeDist D)) := by
    rw [hdist]
  exact isBicomplete_iff.trans
    (hD.isQuasiPseudometricType.symmetrizeDist.isWeakComplete_chainInfDist_iff.symm.trans
      (heq.symm.trans
        (@_root_.Metric.isWeakComplete_dist_iff_completeSpace X m.toPseudoMetricSpace)))

end TopologyAndSeparation

end QuasiUniformity

namespace Metric

variable {X : Type*}

/-- Forward weak completeness of any `PaperLib.Metric.IsMetricType` $d$ is equivalent to
`CompleteSpace` of the metric space induced by its chain-infimal envelope
`PaperLib.QuasiUniformity.chainInfDist d`. -/
theorem IsMetricType.isWeakComplete_iff_completeSpace_chainInfDist {K : ℝ}
    {d : X → X → ℝ} (hd : IsMetricType K d) :
    _root_.Metric.IsWeakComplete d ↔
      @CompleteSpace X
        (_root_.Metric.symmetrizeMetricSpace
          (hd.isQuasiPseudometricType.isWeakMetric_chainInfDist fun _ _ ↦
            hd.eq_of_eq_zero)).toUniformSpace := by
  let m : MetricSpace X :=
    _root_.Metric.symmetrizeMetricSpace
      (hd.isQuasiPseudometricType.isWeakMetric_chainInfDist fun _ _ ↦ hd.eq_of_eq_zero)
  have hdist : @dist X m.toDist = QuasiUniformity.chainInfDist d := by
    ext x y
    rw [_root_.Metric.dist_symmetrizeMetricSpace, _root_.Metric.symmetrizeDist_apply,
      hd.chainInfDist_symm x y, max_self]
  have heq : _root_.Metric.IsWeakComplete (@dist X m.toDist) ↔
      _root_.Metric.IsWeakComplete (QuasiUniformity.chainInfDist d) := by
    rw [hdist]
  exact hd.isQuasiPseudometricType.isWeakComplete_chainInfDist_iff.symm.trans
    (heq.symm.trans (@_root_.Metric.isWeakComplete_dist_iff_completeSpace X m.toPseudoMetricSpace))

end Metric

namespace QuasiUniformity

/-! ### Positive and Separating Witnesses -/

section Witnesses

private def boolAsymDist (x y : Bool) : ℝ :=
  if x = true ∧ y = false then 1 else 0

private lemma boolAsymDist_nonneg (x y : Bool) : 0 ≤ boolAsymDist x y := by
  dsimp [boolAsymDist]
  split_ifs <;> norm_num

private lemma boolAsymDist_self (x : Bool) : boolAsymDist x x = 0 := by
  cases x <;> simp [boolAsymDist]

private lemma one_le_chainSum_boolAsymDist :
    ∀ zs : List Bool, 1 ≤ chainSum boolAsymDist true zs false
  | [] => by simp [boolAsymDist]
  | z :: zs => by
      rw [chainSum_cons]
      cases z
      · have h1 : boolAsymDist true false = 1 := by simp [boolAsymDist]
        linarith [chainSum_nonneg boolAsymDist_nonneg false zs false]
      · have ih := one_le_chainSum_boolAsymDist zs
        linarith [boolAsymDist_nonneg true true]

private lemma isQuasiPseudometricType_one_boolAsymDist :
    IsQuasiPseudometricType 1 boolAsymDist :=
  isQuasiPseudometricType_iff.mpr
    ⟨zero_lt_one, isPremetric_iff.mpr ⟨boolAsymDist_nonneg, boolAsymDist_self⟩, fun x y zs ↦ by
      cases x <;> cases y
      · simpa [boolAsymDist] using chainSum_nonneg boolAsymDist_nonneg false zs false
      · simpa [boolAsymDist] using chainSum_nonneg boolAsymDist_nonneg false zs true
      · simpa [boolAsymDist, one_mul] using one_le_chainSum_boolAsymDist zs
      · simpa [boolAsymDist] using chainSum_nonneg boolAsymDist_nonneg true zs true⟩

private lemma isT0QuasiPseudometricType_one_boolAsymDist :
    IsT0QuasiPseudometricType 1 boolAsymDist :=
  isT0QuasiPseudometricType_iff.mpr ⟨isQuasiPseudometricType_one_boolAsymDist,
    fun x y hxy hyx ↦ by cases x <;> cases y <;> simp_all [boolAsymDist]⟩

/-- Separating witness showing why one-sided separation is strictly needed for
`Metric.IsWeakMetric (chainInfDist D)` and Hausdorffness: on `Bool`, the $T_0$-quasi-pseudometric
type with $D(\mathrm{false}, \mathrm{true}) = 0$, $D(\mathrm{true}, \mathrm{false}) = 1$ has
`chainInfDist D false true = 0` (refuting `Metric.IsWeakMetric (chainInfDist D)`) and fails
`T2Space` in `Metric.weakMetricTopology D`, while satisfying `T0Space`. -/
theorem exists_isT0QuasiPseudometricType_not_isWeakMetric_chainInfDist :
    ∃ D : Bool → Bool → ℝ, IsT0QuasiPseudometricType 1 D ∧
      ¬ _root_.Metric.IsWeakMetric (chainInfDist D) ∧
      @T0Space Bool (_root_.Metric.weakMetricTopology D) ∧
      ¬ @T2Space Bool (_root_.Metric.weakMetricTopology D) := by
  refine ⟨boolAsymDist, isT0QuasiPseudometricType_one_boolAsymDist, ?_,
    isT0QuasiPseudometricType_one_boolAsymDist.t0Space_weakMetricTopology, ?_⟩
  · intro hweak
    have h0 : chainInfDist boolAsymDist false true = 0 :=
      le_antisymm ((isQuasiPseudometricType_one_boolAsymDist.chainInfDist_le false true).trans_eq
        (by simp [boolAsymDist]))
        (isQuasiPseudometricType_one_boolAsymDist.chainInfDist_nonneg false true)
    exact Bool.false_ne_true (hweak.eq_of_eq_zero h0)
  · rw [isQuasiPseudometricType_one_boolAsymDist.t2Space_weakMetricTopology_iff]
    push Not
    refine ⟨fun _ ↦ true, false, true, ?_,
      IsPremetric.dConverges_const isQuasiPseudometricType_one_boolAsymDist.isPremetric true,
      Bool.false_ne_true⟩
    rw [dConverges_iff]
    simp [boolAsymDist]

/-- Negative $T_0$-separation witness: on `Bool`, the zero quasi-pseudometric type fails `T0Space`
in `Metric.weakMetricTopology`. -/
theorem not_t0Space_weakMetricTopology_zero_bool :
    ¬ @T0Space Bool (_root_.Metric.weakMetricTopology (fun _ _ : Bool ↦ (0 : ℝ))) := by
  intro ht0
  let : TopologicalSpace Bool := _root_.Metric.weakMetricTopology (fun _ _ : Bool ↦ (0 : ℝ))
  have hopen : ∀ s : Set Bool, IsOpen s → s = ∅ ∨ s = Set.univ := fun s hs ↦ by
    by_cases hne : s.Nonempty
    · right
      obtain ⟨x, hx⟩ := hne
      obtain ⟨r, hr, hsub⟩ := (_root_.Metric.isOpen_weakMetricTopology_iff.mp hs) x hx
      refine Set.eq_univ_iff_forall.mpr fun y ↦ hsub ?_
      simpa only [mem_forwardOpenBall] using hr
    · left
      exact Set.not_nonempty_iff_eq_empty.mp hne
  have hinsep : Inseparable false true :=
    inseparable_iff_forall_isOpen.mpr fun s hs ↦ by
      rcases hopen s hs with rfl | rfl <;> simp
  exact Bool.false_ne_true (hinsep.eq)

/-- Positive finite witness: `PaperLib.QuasiUniformity.threePointAsymDist` induces a $T_0$
topology on `Fin 3`, and its symmetrization induces a Hausdorff metrizable topology. -/
theorem t0Space_and_t2Space_symmetrizeDist_threePointAsymDist :
    @T0Space (Fin 3) (_root_.Metric.weakMetricTopology threePointAsymDist) ∧
      @T2Space (Fin 3)
        (_root_.Metric.weakMetricTopology (_root_.Metric.symmetrizeDist threePointAsymDist)) ∧
      @TopologicalSpace.MetrizableSpace (Fin 3)
        (_root_.Metric.weakMetricTopology (_root_.Metric.symmetrizeDist threePointAsymDist)) :=
  ⟨isT0QuasiPseudometricType_two_threePointAsymDist.t0Space_weakMetricTopology,
   isT0QuasiPseudometricType_two_threePointAsymDist.t2Space_weakMetricTopology_symmetrizeDist,
   IsT0QuasiPseudometricType.metrizableSpace_weakMetricTopology_symmetrizeDist
     isT0QuasiPseudometricType_two_threePointAsymDist⟩

/-- Positive bicompleteness witness: `Metric.asymmetricLinearWeakMetric` on $\mathbb{R}$ is
bicomplete. -/
theorem isBicomplete_asymmetricLinearWeakMetric :
    IsBicomplete _root_.Metric.asymmetricLinearWeakMetric := by
  have hiff :=
    IsT0QuasiPseudometricType.isWeakComplete_iff_isBicomplete_of_dual_le_mul
      isT0QuasiPseudometricType_one_asymmetricLinearWeakMetric (C := 2) fun x y ↦ by
        simp only [_root_.Metric.asymmetricLinearWeakMetric_apply]
        have h1 : 0 ≤ max (x - y) 0 := le_max_right _ _
        linarith
  exact hiff.mp _root_.Metric.isWeakComplete_asymmetricLinearWeakMetric

/-- Two-scale step metric type on $\mathbb{R}$ equal to $|x - y|$ on unit-or-smaller steps and
$2 |x - y|$ on larger steps, furnishing a $K = 2$ metric type failing $K = 1$. -/
@[expose]
noncomputable def twoScaleStepDist (x y : ℝ) : ℝ :=
  if dist x y ≤ 1 then dist x y else 2 * dist x y

/-- Definitional unfolding of `PaperLib.QuasiUniformity.twoScaleStepDist`. -/
lemma twoScaleStepDist_def (x y : ℝ) :
    twoScaleStepDist x y = if dist x y ≤ 1 then dist x y else 2 * dist x y := rfl

/-- `PaperLib.QuasiUniformity.twoScaleStepDist` is a `PaperLib.Metric.IsMetricType` on
$\mathbb{R}$ with constant $K = 2$. -/
theorem isMetricType_two_twoScaleStepDist : PaperLib.Metric.IsMetricType 2 twoScaleStepDist := by
  refine PaperLib.Metric.isMetricType_iff_axioms.mpr ⟨by norm_num, fun x y ↦ ?_, fun x y ↦ ?_,
    fun x y ↦ ?_, fun x y zs ↦ ?_⟩
  · rw [twoScaleStepDist_def]
    split_ifs <;> positivity
  · rw [twoScaleStepDist_def]
    split_ifs <;> simp [dist_eq_zero]
  · simp only [twoScaleStepDist_def, dist_comm]
  · have hle : ∀ a b : ℝ, dist a b ≤ twoScaleStepDist a b := fun a b ↦ by
      rw [twoScaleStepDist_def]
      split_ifs
      · exact le_rfl
      · linarith [dist_nonneg (x := a) (y := b)]
    have hupper : twoScaleStepDist x y ≤ 2 * dist x y := by
      rw [twoScaleStepDist_def]
      split_ifs
      · linarith [dist_nonneg (x := x) (y := y)]
      · exact le_rfl
    have hchain_dist : dist x y ≤ chainSum dist x zs y := by
      simpa only [one_mul] using
        (isQuasiPseudometricType_dist (X := ℝ)).chain_le x y zs
    exact hupper.trans ((mul_le_mul_of_nonneg_left hchain_dist (by norm_num)).trans
      (mul_le_mul_of_nonneg_left (chainSum_le_of_le hle x zs y) (by norm_num)))

/-- `PaperLib.QuasiUniformity.twoScaleStepDist` fails the $K = 1$ quasi-pseudometric type
inequality on the chain $0 \to 1 \to 2$. -/
theorem not_isQuasiPseudometricType_one_twoScaleStepDist :
    ¬ IsQuasiPseudometricType 1 twoScaleStepDist := by
  intro h
  have htri := h.triangle 0 2 1
  simp only [twoScaleStepDist_def, Real.dist_eq] at htri
  norm_num at htri

/-- Geometric contraction Cauchy witness with $K = 2$ and contraction ratio $\gamma = 3/4$
(where $K \gamma = 3/2 > 1$): the sequence $x_n = (3/4)^n$ is weak-Cauchy for
`PaperLib.QuasiUniformity.twoScaleStepDist` on $\mathbb{R}$. -/
theorem isWeakCauchy_twoScaleStepDist_geom_seq :
    _root_.Metric.IsWeakCauchy twoScaleStepDist (fun n : ℕ ↦ (3 / 4 : ℝ) ^ n) := by
  refine isMetricType_two_twoScaleStepDist.isQuasiPseudometricType.isWeakCauchy_of_step_le_mul
    (γ := 3 / 4) (by norm_num) (by norm_num) fun n ↦ ?_
  have hdist : ∀ k : ℕ, dist ((3 / 4 : ℝ) ^ k) ((3 / 4 : ℝ) ^ (k + 1)) =
      (1 / 4 : ℝ) * (3 / 4 : ℝ) ^ k := fun k ↦ by
    rw [Real.dist_eq, show (3 / 4 : ℝ) ^ k - (3 / 4 : ℝ) ^ (k + 1) =
      (1 / 4 : ℝ) * (3 / 4 : ℝ) ^ k by ring, abs_of_nonneg (by positivity)]
  have hle1 : ∀ k : ℕ, dist ((3 / 4 : ℝ) ^ k) ((3 / 4 : ℝ) ^ (k + 1)) ≤ 1 := fun k ↦ by
    rw [hdist k]
    have hpow : (3 / 4 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith
  have hval : ∀ k : ℕ, twoScaleStepDist ((3 / 4 : ℝ) ^ k) ((3 / 4 : ℝ) ^ (k + 1)) =
      (1 / 4 : ℝ) * (3 / 4 : ℝ) ^ k := fun k ↦ by
    rw [twoScaleStepDist_def]
    split_ifs with h
    · exact hdist k
    · exfalso; exact h (hle1 k)
  rw [hval n, hval (n + 1)]
  ring_nf
  exact le_rfl

end Witnesses

end QuasiUniformity

end PaperLib
