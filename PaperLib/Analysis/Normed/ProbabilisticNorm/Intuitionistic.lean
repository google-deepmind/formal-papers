module

public import PaperLib.Analysis.Normed.ProbabilisticNorm.Topology

/-!
# Intuitionistic Fuzzy Normed Spaces

This module develops the theory of intuitionistic fuzzy normed spaces in the sense of
Saadati–Park, building on continuous triangular norms, continuous triangular conorms, and
Šerstnev probabilistic normed spaces:

1. **Continuous triangular conorms** (`PaperLib.SNorm.IsContinuous`): joint continuity on `[0, 1]²`,
   continuity classifications for the canonical Gödel, product, Łukasiewicz, and drastic
   s-norms, and uniform neighborhood control near `0`.
2. **Saadati–Park intuitionistic fuzzy normed spaces**
   (`PaperLib.ProbabilisticNorm.IsIntuitionisticFuzzyNorm`): axiomatic class pairing a membership
   functional `μ : X → ℝ → ℝ` and a non-membership functional `ν : X → ℝ → ℝ` under a continuous
   t-norm `T` and continuous s-norm `S` on a real vector space, together with elementary calculus
   on `(0, ∞)` (boundedness, parity, difference symmetry, monotonicity of `μ`, antitonicity of
   `ν`, joint threshold triangle inequalities, norm-pair monotonicity, and zero-extension to a
   Šerstnev probabilistic norm `PaperLib.ProbabilisticNorm.zeroExtend`).
3. **Canonical normed realizations and examples** (`PaperLib.ProbabilisticNorm.normFuzzyNonmem`):
   the standard normed non-membership functional `‖x‖ / (t + ‖x‖)` for `t > 0` (`1` for `t ≤ 0`),
   realizing an intuitionistic fuzzy normed space under `(TNorm.product, SNorm.lukasiewicz)` and
   `(TNorm.godel, SNorm.godel)`, with examples on `ℝ`, `EuclideanSpace ℝ (Fin 2)`, and
   `lp (fun _ : ℕ ↦ ℝ) 2`, plus impossibility under `SNorm.drastic`.
4. **IFNS balls and induced topology** (`PaperLib.ProbabilisticNorm.ifnsBall`,
   `PaperLib.ProbabilisticNorm.ifnsClosedBall`, `PaperLib.ProbabilisticNorm.ifnsTopology`): open
   and closed intuitionistic fuzzy balls, openness of balls, neighborhood filter characterization,
   Hausdorff separation (`T2Space`), first-countability (`FirstCountableTopology`), topological
   vector space structure (`ContinuousAdd`, `ContinuousSMul`), filter convergence and
   double-sequence closure characterizations, and agreement with the norm topology.

## Main declarations

- `PaperLib.SNorm.IsContinuous`, `PaperLib.SNorm.isContinuous_iff`,
  `PaperLib.SNorm.isContinuous_godel`, `PaperLib.SNorm.isContinuous_product`,
  `PaperLib.SNorm.isContinuous_lukasiewicz`, `PaperLib.SNorm.not_isContinuous_drastic`,
  `PaperLib.SNorm.IsContinuous.exists_unitInterval_gt_mul_right`,
  `PaperLib.SNorm.IsContinuous.exists_Ioo_gt_add`,
  `PaperLib.SNorm.IsContinuous.exists_unitInterval_gt_self`.
- `PaperLib.ProbabilisticNorm.IsIntuitionisticFuzzyNorm`,
  `PaperLib.ProbabilisticNorm.isIntuitionisticFuzzyNorm_iff`,
  `PaperLib.ProbabilisticNorm.IsIntuitionisticFuzzyNorm.mu_monotone_pos`,
  `PaperLib.ProbabilisticNorm.IsIntuitionisticFuzzyNorm.nu_antitone_pos`,
  `PaperLib.ProbabilisticNorm.IsIntuitionisticFuzzyNorm.triangle_lt`,
  `PaperLib.ProbabilisticNorm.IsIntuitionisticFuzzyNorm.mono_tNorm_sNorm`,
  `PaperLib.ProbabilisticNorm.zeroExtend`,
  `PaperLib.ProbabilisticNorm.IsIntuitionisticFuzzyNorm.isProbabilisticNorm_zeroExtend`.
- `PaperLib.ProbabilisticNorm.normFuzzyNonmem`,
  `PaperLib.ProbabilisticNorm.instIsIntuitionisticFuzzyNormProductLukasiewicz`,
  `PaperLib.ProbabilisticNorm.isIntuitionisticFuzzyNorm_normProbNorm_godel`,
  `PaperLib.ProbabilisticNorm.not_isIntuitionisticFuzzyNorm_drastic`.
- `PaperLib.ProbabilisticNorm.ifnsBall`, `PaperLib.ProbabilisticNorm.ifnsClosedBall`,
  `PaperLib.ProbabilisticNorm.ifnsTopology`, `PaperLib.ProbabilisticNorm.isOpen_ifnsBall`,
  `PaperLib.ProbabilisticNorm.isOpen_ifnsTopology_iff`,
  `PaperLib.ProbabilisticNorm.mem_nhds_ifnsTopology_iff`,
  `PaperLib.ProbabilisticNorm.t2Space_ifnsTopology`,
  `PaperLib.ProbabilisticNorm.firstCountableTopology_ifnsTopology`,
  `PaperLib.ProbabilisticNorm.continuousAdd_ifnsTopology`,
  `PaperLib.ProbabilisticNorm.continuousSMul_ifnsTopology`,
  `PaperLib.ProbabilisticNorm.tendsto_ifnsTopology_iff`,
  `PaperLib.ProbabilisticNorm.isClosed_iff_doubleSeq_tendsto_ifns`,
  `PaperLib.ProbabilisticNorm.ifnsTopology_normProbNorm_eq`.

## References

* Rahul Mondal, Nesar Hossain, *Rough ideal convergence of double sequences in intuitionistic
  fuzzy normed spaces*, arXiv:2303.13970 (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter Topology
open scoped unitInterval

namespace PaperLib.SNorm

open _root_.SNorm

/-! ### Continuous Triangular Conorms -/

/-- A triangular conorm $S$ on $[0, 1]$ is continuous if $(x, y) \mapsto S(x, y)$ is jointly
continuous on $[0, 1] \times [0, 1]$. -/
def IsContinuous (S : SNorm) : Prop :=
  Continuous (fun p : unitInterval × unitInterval ↦ S p.1 p.2)

/-- Definitional characterization of `PaperLib.SNorm.IsContinuous`. -/
@[simp, grind =]
lemma isContinuous_iff (S : SNorm) :
    IsContinuous S ↔ Continuous (fun p : unitInterval × unitInterval ↦ S p.1 p.2) := by
  dsimp [IsContinuous]
  exact Iff.rfl

/-- The Gödel (maximum) s-norm is continuous on $[0, 1]^2$. -/
lemma isContinuous_godel : IsContinuous godel :=
  continuous_godel

/-- The product (probabilistic sum) s-norm is continuous on $[0, 1]^2$. -/
lemma isContinuous_product : IsContinuous product :=
  continuous_product

/-- The Łukasiewicz s-norm is continuous on $[0, 1]^2$. -/
lemma isContinuous_lukasiewicz : IsContinuous lukasiewicz :=
  continuous_lukasiewicz

private lemma drastic_halfUnitInterval_ne_threeQuarters (z : unitInterval) :
    drastic z halfUnitInterval ≠ threeQuartersUnitInterval := by
  classical
  intro h
  have hval : (drastic z halfUnitInterval : ℝ) = (threeQuartersUnitInterval : ℝ) :=
    congrArg Subtype.val h
  rw [drastic_apply] at hval
  split_ifs at hval with hmin
  · rcases unitInterval.min_eq_zero_iff.mp hmin with rfl | hhalf
    · rw [max_eq_right unitInterval.nonneg', coe_halfUnitInterval,
        coe_threeQuartersUnitInterval] at hval
      norm_num at hval
    · exact halfUnitInterval_ne_zero hhalf
  · rw [Set.Icc.coe_one, coe_threeQuartersUnitInterval] at hval
    norm_num at hval

/-- The drastic s-norm is not continuous on $[0, 1]^2$. -/
theorem not_isContinuous_drastic : ¬ IsContinuous drastic := by
  intro hcont
  have hslice : Continuous (fun z : unitInterval ↦ drastic z halfUnitInterval) :=
    hcont.comp (continuous_id.prodMk continuous_const)
  have hivt : Set.Icc (drastic 0 halfUnitInterval) (drastic 1 halfUnitInterval) ⊆
      (fun z : unitInterval ↦ drastic z halfUnitInterval) '' Set.Icc 0 1 :=
    intermediate_value_Icc unitInterval.nonneg' hslice.continuousOn
  have hmem : threeQuartersUnitInterval ∈
      Set.Icc (drastic 0 halfUnitInterval) (drastic 1 halfUnitInterval) := by
    rw [drastic.zero_left, drastic.one_left]
    refine ⟨?_, unitInterval.le_one'⟩
    rw [← Subtype.coe_le_coe, coe_halfUnitInterval, coe_threeQuartersUnitInterval]
    norm_num
  rcases hivt hmem with ⟨z, -, hz⟩
  exact drastic_halfUnitInterval_ne_threeQuarters z hz

/-- Continuity of $S$ at $(a, 0)$ yields, for every $a < c$, a nontrivial element $u \in (0, 1)$
satisfying $S(a, u) < c$. -/
theorem IsContinuous.exists_unitInterval_gt_mul_right {S : SNorm} (hS : IsContinuous S)
    (a : unitInterval) {c : ℝ} (hc : (a : ℝ) < c) :
    ∃ u : unitInterval, 0 < u ∧ u < 1 ∧ (S a u : ℝ) < c := by
  let g : unitInterval → ℝ := fun u ↦ (S a u : ℝ)
  have hg : Continuous g :=
    continuous_subtypeVal.comp (hS.comp (continuous_const.prodMk continuous_id))
  have hg0 : g 0 = (a : ℝ) := by simp [g]
  have hnhds : g ⁻¹' Set.Iio c ∈ 𝓝 (0 : unitInterval) :=
    hg.continuousAt.preimage_mem_nhds (by simpa [hg0] using IsOpen.mem_nhds isOpen_Iio hc)
  rcases Metric.mem_nhds_iff.mp hnhds with ⟨δ, hδ, hball⟩
  set ε : ℝ := min (δ / 2) (1 / 2)
  have hε_pos : 0 < ε := lt_min (half_pos hδ) (by norm_num)
  have hε_le_half : ε ≤ 1 / 2 := min_le_right _ _
  have hε_lt_δ : ε < δ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)
  let u : unitInterval := ⟨ε, by linarith, by linarith⟩
  have hu_pos : 0 < u := by
    rw [← Subtype.coe_lt_coe, Set.Icc.coe_zero]
    exact hε_pos
  have hu_lt_one : u < 1 := by
    rw [← Subtype.coe_lt_coe, Set.Icc.coe_one]
    change ε < 1
    linarith
  have hu_dist : dist u (0 : unitInterval) < δ := by
    change |ε - 0| < δ
    simpa [abs_of_pos hε_pos] using hε_lt_δ
  exact ⟨u, hu_pos, hu_lt_one, hball hu_dist⟩

/-- Continuity of $S$ at $(0, 0)$ yields, for every $\lambda \in (0, 1)$, a threshold
$s \in (0, 1)$ such that $x < s$ and $y < s$ imply $S(x, y) < \lambda$. -/
theorem IsContinuous.exists_Ioo_gt_add {S : SNorm} (hS : IsContinuous S)
    {lam : ℝ} (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ s ∈ Set.Ioo (0 : ℝ) 1,
      ∀ x y : unitInterval, (x : ℝ) < s → (y : ℝ) < s → (S x y : ℝ) < lam := by
  let f : unitInterval × unitInterval → ℝ := fun p ↦ (S p.1 p.2 : ℝ)
  have hf : Continuous f := continuous_subtypeVal.comp hS
  have hf0 : f (0, 0) = 0 := by simp [f]
  have hlt0 : f (0, 0) < lam := by
    rw [hf0]
    exact hlam.1
  have hnhds : f ⁻¹' Set.Iio lam ∈ 𝓝 ((0 : unitInterval), (0 : unitInterval)) :=
    hf.continuousAt.preimage_mem_nhds (IsOpen.mem_nhds isOpen_Iio hlt0)
  rw [nhds_prod_eq] at hnhds
  rcases Filter.mem_prod_iff.mp hnhds with ⟨U, hU, V, hV, hUV⟩
  rcases Metric.mem_nhds_iff.mp (Filter.inter_mem hU hV) with ⟨δ, hδ, hball⟩
  set s : ℝ := min (δ / 2) (1 / 2)
  have hs_pos : 0 < s := lt_min (half_pos hδ) (by norm_num)
  have hs_lt_one : s < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hs_lt_δ : s < δ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)
  refine ⟨s, ⟨hs_pos, hs_lt_one⟩, fun x y hx hy ↦ ?_⟩
  have hx_ball : x ∈ Metric.ball (0 : unitInterval) δ := by
    rw [Metric.mem_ball]
    change |(x : ℝ) - 0| < δ
    rw [sub_zero, abs_of_nonneg x.property.1]
    exact hx.trans hs_lt_δ
  have hy_ball : y ∈ Metric.ball (0 : unitInterval) δ := by
    rw [Metric.mem_ball]
    change |(y : ℝ) - 0| < δ
    rw [sub_zero, abs_of_nonneg y.property.1]
    exact hy.trans hs_lt_δ
  exact hUV (Set.mk_mem_prod (hball hx_ball).1 (hball hy_ball).2)

/-- Continuity of $S$ at $(0, 0)$ yields, for every $\lambda \in (0, 1)$, an element
$u \in (0, 1)$ satisfying $S(u, u) < \lambda$. -/
theorem IsContinuous.exists_unitInterval_gt_self {S : SNorm} (hS : IsContinuous S)
    {lam : ℝ} (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ u : unitInterval, 0 < u ∧ u < 1 ∧ (S u u : ℝ) < lam := by
  rcases hS.exists_Ioo_gt_add hlam with ⟨s, hs, hbound⟩
  have hs_half_pos : 0 < s / 2 := half_pos hs.1
  have hs_half_lt : s / 2 < 1 := by linarith [hs.1, hs.2]
  let u : unitInterval := ⟨s / 2, hs_half_pos.le, hs_half_lt.le⟩
  have hu_pos : 0 < u := by
    rw [← Subtype.coe_lt_coe, Set.Icc.coe_zero]
    exact hs_half_pos
  have hu_lt_one : u < 1 := by
    rw [← Subtype.coe_lt_coe, Set.Icc.coe_one]
    exact hs_half_lt
  have hsu : (u : ℝ) < s := by
    change s / 2 < s
    linarith [hs.1]
  exact ⟨u, hu_pos, hu_lt_one, hbound u u hsu hsu⟩

end PaperLib.SNorm

namespace PaperLib.ProbabilisticNorm

/-! ### Saadati–Park Intuitionistic Fuzzy Normed Spaces -/

/-- A real vector space $X$ equipped with membership and non-membership functionals
$\mu, \nu : X \to \mathbb{R} \to \mathbb{R}$, a continuous triangular norm $T$, and a continuous
triangular conorm $S$ forms a Saadati–Park intuitionistic fuzzy normed space if for all $x, y \in X$
and $s, t > 0$: $\mu(x, t) + \nu(x, t) \le 1$, $\mu(x, t) \in (0, 1]$, $\nu(x, t) \in [0, 1)$,
$\mu(x, t) = 1 \iff x = 0 \iff \nu(x, t) = 0$, $\mu(\alpha x, t) = \mu(x, t / |\alpha|)$ and
$\nu(\alpha x, t) = \nu(x, t / |\alpha|)$ for $\alpha \neq 0$,
$T(\mu(x, t), \mu(y, s)) \le \mu(x + y, t + s)$,
$\nu(x + y, s + t) \le S(\nu(x, t), \nu(y, s))$, $\mu(x, \cdot)$ and $\nu(x, \cdot)$ are
continuous on $(0, \infty)$, $\mu(x, t) \to 1$ and $\nu(x, t) \to 0$ as $t \to +\infty$, and
for $x \neq 0$, $\mu(x, t) \to 0$ and $\nu(x, t) \to 1$ as $t \to 0^+$. -/
class IsIntuitionisticFuzzyNorm {X : Type*} [AddCommGroup X] [Module ℝ X]
    (μ ν : X → ℝ → ℝ) (T : TNorm) (S : SNorm) : Prop where
  /-- The underlying triangular norm `T` is jointly continuous on `[0, 1]²`. -/
  continuous_tNorm : PaperLib.TNorm.IsContinuous T
  /-- The underlying triangular conorm `S` is jointly continuous on `[0, 1]²`. -/
  continuous_sNorm : PaperLib.SNorm.IsContinuous S
  /-- Compatibility bound $\mu(x, t) + \nu(x, t) \le 1$ for $t > 0$. -/
  mu_add_nu_le_one : ∀ (x : X) {t : ℝ}, 0 < t → μ x t + ν x t ≤ 1
  /-- Strict positivity $\mu(x, t) > 0$ for $t > 0$. -/
  mu_pos : ∀ (x : X) {t : ℝ}, 0 < t → 0 < μ x t
  /-- Upper bound $\mu(x, t) \le 1$ for $t > 0$. -/
  mu_le_one : ∀ (x : X) {t : ℝ}, 0 < t → μ x t ≤ 1
  /-- Nondegeneracy $\mu(x, t) = 1 \iff x = 0$ for $t > 0$. -/
  mu_eq_one_iff : ∀ (x : X) {t : ℝ}, 0 < t → (μ x t = 1 ↔ x = 0)
  /-- Scalar homogeneity $\mu(\alpha x, t) = \mu(x, t / |\alpha|)$ for $\alpha \neq 0$, $t > 0$. -/
  mu_smul : ∀ (α : ℝ), α ≠ 0 → ∀ (x : X) {t : ℝ}, 0 < t → μ (α • x) t = μ x (t / |α|)
  /-- Triangular inequality for $\mu$ with respect to $T$ for $s, t > 0$. -/
  mu_triangle : ∀ (x y : X) {s t : ℝ} (hs : 0 < s) (ht : 0 < t),
    (T ⟨μ x t, (mu_pos x ht).le, mu_le_one x ht⟩
      ⟨μ y s, (mu_pos y hs).le, mu_le_one y hs⟩ : ℝ) ≤ μ (x + y) (t + s)
  /-- Continuity of $t \mapsto \mu(x, t)$ on $(0, \infty)$. -/
  mu_continuousOn : ∀ x : X, ContinuousOn (μ x) (Set.Ioi 0)
  /-- Asymptotic limit $\lim_{t \to +\infty} \mu(x, t) = 1$. -/
  mu_tendsto_atTop : ∀ x : X, Filter.Tendsto (μ x) Filter.atTop (𝓝 1)
  /-- Asymptotic limit $\lim_{t \to 0^+} \mu(x, t) = 0$ for nonzero $x$. -/
  mu_tendsto_nhdsWithin_zero : ∀ x : X, x ≠ 0 → Filter.Tendsto (μ x) (𝓝[>] 0) (𝓝 0)
  /-- Nonnegativity $\nu(x, t) \ge 0$ for $t > 0$. -/
  nu_nonneg : ∀ (x : X) {t : ℝ}, 0 < t → 0 ≤ ν x t
  /-- Strict upper bound $\nu(x, t) < 1$ for $t > 0$. -/
  nu_lt_one : ∀ (x : X) {t : ℝ}, 0 < t → ν x t < 1
  /-- Nondegeneracy $\nu(x, t) = 0 \iff x = 0$ for $t > 0$. -/
  nu_eq_zero_iff : ∀ (x : X) {t : ℝ}, 0 < t → (ν x t = 0 ↔ x = 0)
  /-- Scalar homogeneity $\nu(\alpha x, t) = \nu(x, t / |\alpha|)$ for $\alpha \neq 0$, $t > 0$. -/
  nu_smul : ∀ (α : ℝ), α ≠ 0 → ∀ (x : X) {t : ℝ}, 0 < t → ν (α • x) t = ν x (t / |α|)
  /-- Triangular inequality for $\nu$ with respect to $S$ for $s, t > 0$. -/
  nu_triangle : ∀ (x y : X) {s t : ℝ} (hs : 0 < s) (ht : 0 < t),
    ν (x + y) (s + t) ≤ (S ⟨ν x t, nu_nonneg x ht, (nu_lt_one x ht).le⟩
      ⟨ν y s, nu_nonneg y hs, (nu_lt_one y hs).le⟩ : ℝ)
  /-- Continuity of $t \mapsto \nu(x, t)$ on $(0, \infty)$. -/
  nu_continuousOn : ∀ x : X, ContinuousOn (ν x) (Set.Ioi 0)
  /-- Asymptotic limit $\lim_{t \to +\infty} \nu(x, t) = 0$. -/
  nu_tendsto_atTop : ∀ x : X, Filter.Tendsto (ν x) Filter.atTop (𝓝 0)
  /-- Asymptotic limit $\lim_{t \to 0^+} \nu(x, t) = 1$ for nonzero $x$. -/
  nu_tendsto_nhdsWithin_zero : ∀ x : X, x ≠ 0 → Filter.Tendsto (ν x) (𝓝[>] 0) (𝓝 1)

/-- Definitional characterization of `IsIntuitionisticFuzzyNorm`. -/
theorem isIntuitionisticFuzzyNorm_iff {X : Type*} [AddCommGroup X] [Module ℝ X]
    (μ ν : X → ℝ → ℝ) (T : TNorm) (S : SNorm) :
    IsIntuitionisticFuzzyNorm μ ν T S ↔
      PaperLib.TNorm.IsContinuous T ∧
      PaperLib.SNorm.IsContinuous S ∧
      (∀ (x : X) {t : ℝ}, 0 < t → μ x t + ν x t ≤ 1) ∧
      (∀ (x : X) {t : ℝ}, 0 < t → 0 < μ x t) ∧
      (∀ (x : X) {t : ℝ}, 0 < t → μ x t ≤ 1) ∧
      (∀ (x : X) {t : ℝ}, 0 < t → (μ x t = 1 ↔ x = 0)) ∧
      (∀ (α : ℝ), α ≠ 0 → ∀ (x : X) {t : ℝ}, 0 < t → μ (α • x) t = μ x (t / |α|)) ∧
      (∀ (x y : X) {s t : ℝ}, 0 < s → 0 < t →
        ∀ (hx : μ x t ∈ Set.Icc (0 : ℝ) 1) (hy : μ y s ∈ Set.Icc (0 : ℝ) 1),
          (T ⟨μ x t, hx⟩ ⟨μ y s, hy⟩ : ℝ) ≤ μ (x + y) (t + s)) ∧
      (∀ x : X, ContinuousOn (μ x) (Set.Ioi 0)) ∧
      (∀ x : X, Filter.Tendsto (μ x) Filter.atTop (𝓝 1)) ∧
      (∀ x : X, x ≠ 0 → Filter.Tendsto (μ x) (𝓝[>] 0) (𝓝 0)) ∧
      (∀ (x : X) {t : ℝ}, 0 < t → 0 ≤ ν x t) ∧
      (∀ (x : X) {t : ℝ}, 0 < t → ν x t < 1) ∧
      (∀ (x : X) {t : ℝ}, 0 < t → (ν x t = 0 ↔ x = 0)) ∧
      (∀ (α : ℝ), α ≠ 0 → ∀ (x : X) {t : ℝ}, 0 < t → ν (α • x) t = ν x (t / |α|)) ∧
      (∀ (x y : X) {s t : ℝ}, 0 < s → 0 < t →
        ∀ (hx : ν x t ∈ Set.Icc (0 : ℝ) 1) (hy : ν y s ∈ Set.Icc (0 : ℝ) 1),
          ν (x + y) (s + t) ≤ (S ⟨ν x t, hx⟩ ⟨ν y s, hy⟩ : ℝ)) ∧
      (∀ x : X, ContinuousOn (ν x) (Set.Ioi 0)) ∧
      (∀ x : X, Filter.Tendsto (ν x) Filter.atTop (𝓝 0)) ∧
      (∀ x : X, x ≠ 0 → Filter.Tendsto (ν x) (𝓝[>] 0) (𝓝 1)) := by
  refine ⟨fun h ↦ ⟨h.continuous_tNorm, h.continuous_sNorm, h.mu_add_nu_le_one, h.mu_pos,
    h.mu_le_one, h.mu_eq_one_iff, h.mu_smul, fun x y {s t} hs ht _ _ ↦ h.mu_triangle x y hs ht,
    h.mu_continuousOn, h.mu_tendsto_atTop, h.mu_tendsto_nhdsWithin_zero, h.nu_nonneg,
    h.nu_lt_one, h.nu_eq_zero_iff, h.nu_smul, fun x y {s t} hs ht _ _ ↦ h.nu_triangle x y hs ht,
    h.nu_continuousOn, h.nu_tendsto_atTop, h.nu_tendsto_nhdsWithin_zero⟩, ?_⟩
  rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩
  exact ⟨h1, h2, h3, h4, h5, h6, h7,
    fun x y {s t} hs ht ↦ h8 x y hs ht ⟨(h4 x ht).le, h5 x ht⟩ ⟨(h4 y hs).le, h5 y hs⟩,
    h9, h10, h11, h12, h13, h14, h15,
    fun x y {s t} hs ht ↦ h16 x y hs ht ⟨h12 x ht, (h13 x ht).le⟩ ⟨h12 y hs, (h13 y hs).le⟩,
    h17, h18, h19⟩

namespace IsIntuitionisticFuzzyNorm

section Calculus

variable {X : Type*} [AddCommGroup X] [Module ℝ X] {μ ν : X → ℝ → ℝ} {T : TNorm} {S : SNorm}

/-- Nonnegativity $\mu(x, t) \ge 0$ for $t > 0$. -/
theorem mu_nonneg (h : IsIntuitionisticFuzzyNorm μ ν T S) (x : X) {t : ℝ} (ht : 0 < t) :
    0 ≤ μ x t :=
  (h.mu_pos x ht).le

/-- Membership $\mu(x, t) \in [0, 1]$ for $t > 0$. -/
theorem mu_mem_Icc (h : IsIntuitionisticFuzzyNorm μ ν T S) (x : X) {t : ℝ} (ht : 0 < t) :
    μ x t ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨h.mu_nonneg x ht, h.mu_le_one x ht⟩

/-- Upper bound $\nu(x, t) \le 1$ for $t > 0$. -/
theorem nu_le_one (h : IsIntuitionisticFuzzyNorm μ ν T S) (x : X) {t : ℝ} (ht : 0 < t) :
    ν x t ≤ 1 :=
  (h.nu_lt_one x ht).le

/-- Membership $\nu(x, t) \in [0, 1]$ for $t > 0$. -/
theorem nu_mem_Icc (h : IsIntuitionisticFuzzyNorm μ ν T S) (x : X) {t : ℝ} (ht : 0 < t) :
    ν x t ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨h.nu_nonneg x ht, h.nu_le_one x ht⟩

/-- The membership value $\mu(x, t)$ for $t > 0$ viewed in `unitInterval`. -/
def muUnitVal (h : IsIntuitionisticFuzzyNorm μ ν T S) (x : X) {t : ℝ} (ht : 0 < t) :
    unitInterval :=
  ⟨μ x t, h.mu_mem_Icc x ht⟩

/-- Real coercion of `muUnitVal` agrees with function evaluation. -/
@[simp, grind =]
lemma coe_muUnitVal (h : IsIntuitionisticFuzzyNorm μ ν T S) (x : X) {t : ℝ} (ht : 0 < t) :
    (h.muUnitVal x ht : ℝ) = μ x t := by
  dsimp [muUnitVal]

/-- The non-membership value $\nu(x, t)$ for $t > 0$ viewed in `unitInterval`. -/
def nuUnitVal (h : IsIntuitionisticFuzzyNorm μ ν T S) (x : X) {t : ℝ} (ht : 0 < t) :
    unitInterval :=
  ⟨ν x t, h.nu_mem_Icc x ht⟩

/-- Real coercion of `nuUnitVal` agrees with function evaluation. -/
@[simp, grind =]
lemma coe_nuUnitVal (h : IsIntuitionisticFuzzyNorm μ ν T S) (x : X) {t : ℝ} (ht : 0 < t) :
    (h.nuUnitVal x ht : ℝ) = ν x t := by
  dsimp [nuUnitVal]

/-- Triangle inequality for $\mu$ stated directly in terms of `muUnitVal` with additive order
$t + s$. -/
theorem mu_triangle_unitVal (h : IsIntuitionisticFuzzyNorm μ ν T S) (x y : X)
    {t s : ℝ} (ht : 0 < t) (hs : 0 < s) :
    (T (h.muUnitVal x ht) (h.muUnitVal y hs) : ℝ) ≤ μ (x + y) (t + s) :=
  h.mu_triangle x y hs ht

/-- Triangle inequality for $\nu$ stated directly in terms of `nuUnitVal` with additive order
$t + s$. -/
theorem nu_triangle_unitVal (h : IsIntuitionisticFuzzyNorm μ ν T S) (x y : X)
    {t s : ℝ} (ht : 0 < t) (hs : 0 < s) :
    ν (x + y) (t + s) ≤ (S (h.nuUnitVal x ht) (h.nuUnitVal y hs) : ℝ) := by
  rw [add_comm t s]
  exact h.nu_triangle x y hs ht

/-- At `x = 0`, $\mu(0, t) = 1$ for every $t > 0$. -/
theorem mu_zero_apply_pos (h : IsIntuitionisticFuzzyNorm μ ν T S) {t : ℝ} (ht : 0 < t) :
    μ 0 t = 1 :=
  (h.mu_eq_one_iff 0 ht).mpr rfl

/-- At `x = 0`, $\nu(0, t) = 0$ for every $t > 0$. -/
theorem nu_zero_apply_pos (h : IsIntuitionisticFuzzyNorm μ ν T S) {t : ℝ} (ht : 0 < t) :
    ν 0 t = 0 :=
  (h.nu_eq_zero_iff 0 ht).mpr rfl

/-- Negation invariance for $\mu$: $\mu(-x, t) = \mu(x, t)$ for $t > 0$. -/
theorem mu_neg_apply (h : IsIntuitionisticFuzzyNorm μ ν T S) (x : X) {t : ℝ} (ht : 0 < t) :
    μ (-x) t = μ x t := by
  have hneg : (-x : X) = (-1 : ℝ) • x := by simp
  rw [hneg, h.mu_smul (-1) (by norm_num) x ht]
  norm_num

/-- Negation invariance for $\nu$: $\nu(-x, t) = \nu(x, t)$ for $t > 0$. -/
theorem nu_neg_apply (h : IsIntuitionisticFuzzyNorm μ ν T S) (x : X) {t : ℝ} (ht : 0 < t) :
    ν (-x) t = ν x t := by
  have hneg : (-x : X) = (-1 : ℝ) • x := by simp
  rw [hneg, h.nu_smul (-1) (by norm_num) x ht]
  norm_num

/-- Symmetry of differences for $\mu$: $\mu(x - y, t) = \mu(y - x, t)$ for $t > 0$. -/
theorem mu_sub_comm (h : IsIntuitionisticFuzzyNorm μ ν T S) (x y : X) {t : ℝ} (ht : 0 < t) :
    μ (x - y) t = μ (y - x) t := by
  rw [← neg_sub y x, h.mu_neg_apply (y - x) ht]

/-- Symmetry of differences for $\nu$: $\nu(x - y, t) = \nu(y - x, t)$ for $t > 0$. -/
theorem nu_sub_comm (h : IsIntuitionisticFuzzyNorm μ ν T S) (x y : X) {t : ℝ} (ht : 0 < t) :
    ν (x - y) t = ν (y - x) t := by
  rw [← neg_sub y x, h.nu_neg_apply (y - x) ht]

/-- Monotonicity of $\mu(x, \cdot)$ on $(0, \infty)$:
$0 < s \le t \implies \mu(x, s) \le \mu(x, t)$. -/
theorem mu_monotone_pos (h : IsIntuitionisticFuzzyNorm μ ν T S) (x : X) {s t : ℝ}
    (hs : 0 < s) (hst : s ≤ t) : μ x s ≤ μ x t := by
  rcases eq_or_lt_of_le hst with rfl | hlt
  · exact le_rfl
  · have hdiff : 0 < t - s := sub_pos.mpr hlt
    have htri := h.mu_triangle_unitVal x 0 hs hdiff
    have hzero : h.muUnitVal 0 hdiff = 1 := Subtype.ext (h.mu_zero_apply_pos hdiff)
    rw [hzero, T.one_right, h.coe_muUnitVal, add_zero x,
      add_sub_cancel s t] at htri
    exact htri

/-- Antitonicity of $\nu(x, \cdot)$ on $(0, \infty)$:
$0 < s \le t \implies \nu(x, t) \le \nu(x, s)$. -/
theorem nu_antitone_pos (h : IsIntuitionisticFuzzyNorm μ ν T S) (x : X) {s t : ℝ}
    (hs : 0 < s) (hst : s ≤ t) : ν x t ≤ ν x s := by
  rcases eq_or_lt_of_le hst with rfl | hlt
  · exact le_rfl
  · have hdiff : 0 < t - s := sub_pos.mpr hlt
    have htri := h.nu_triangle_unitVal x 0 hs hdiff
    have hzero : h.nuUnitVal 0 hdiff = 0 := Subtype.ext (h.nu_zero_apply_pos hdiff)
    rw [hzero, S.zero_right, h.coe_nuUnitVal, add_zero x,
      add_sub_cancel s t] at htri
    exact htri

/-- Every nonzero vector `x ≠ 0` satisfies `μ x t < 1` for every `t > 0`. -/
theorem mu_lt_one_of_ne_zero (h : IsIntuitionisticFuzzyNorm μ ν T S)
    {x : X} (hx : x ≠ 0) {t : ℝ} (ht : 0 < t) : μ x t < 1 :=
  lt_of_le_of_ne (h.mu_le_one x ht) (mt (h.mu_eq_one_iff x ht).mp hx)

/-- Every nonzero vector `x ≠ 0` satisfies `0 < ν x t` for every `t > 0`. -/
theorem nu_pos_of_ne_zero (h : IsIntuitionisticFuzzyNorm μ ν T S)
    {x : X} (hx : x ≠ 0) {t : ℝ} (ht : 0 < t) : 0 < ν x t :=
  lt_of_le_of_ne (h.nu_nonneg x ht) (Ne.symm (mt (h.nu_eq_zero_iff x ht).mp hx))

/-- Every nonzero vector `x ≠ 0` satisfies `μ x t < 1` at some `t > 0`. -/
theorem exists_mu_lt_one_of_ne_zero (h : IsIntuitionisticFuzzyNorm μ ν T S)
    {x : X} (hx : x ≠ 0) : ∃ t > 0, μ x t < 1 :=
  ⟨1, one_pos, h.mu_lt_one_of_ne_zero hx one_pos⟩

/-- Every nonzero vector `x ≠ 0` satisfies `0 < ν x t` at some `t > 0`. -/
theorem exists_nu_pos_of_ne_zero (h : IsIntuitionisticFuzzyNorm μ ν T S)
    {x : X} (hx : x ≠ 0) : ∃ t > 0, 0 < ν x t :=
  ⟨1, one_pos, h.nu_pos_of_ne_zero hx one_pos⟩

/-- Joint threshold form of the triangle inequalities: for every $\lambda \in (0, 1)$, there exists
$s \in (0, 1)$ controlling both $\mu(x + y, t + r)$ and $\nu(x + y, t + r)$ for $t, r > 0$. -/
theorem triangle_lt (h : IsIntuitionisticFuzzyNorm μ ν T S)
    {lam : ℝ} (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ s ∈ Set.Ioo (0 : ℝ) 1,
      ∀ (x y : X) {t r : ℝ}, 0 < t → 0 < r →
        (1 - s < μ x t → 1 - s < μ y r → 1 - lam < μ (x + y) (t + r)) ∧
        (ν x t < s → ν y r < s → ν (x + y) (t + r) < lam) := by
  rcases h.continuous_tNorm.exists_Ioo_lt_one_sub hlam with ⟨s₁, hs₁, hT⟩
  rcases h.continuous_sNorm.exists_Ioo_gt_add hlam with ⟨s₂, hs₂, hS⟩
  set s : ℝ := min s₁ s₂
  have hs_pos : 0 < s := lt_min hs₁.1 hs₂.1
  have hs_lt_one : s < 1 := (min_le_left _ _).trans_lt hs₁.2
  refine ⟨s, ⟨hs_pos, hs_lt_one⟩, fun x y {t r} ht hr ↦ ⟨fun hx hy ↦ ?_, fun hx hy ↦ ?_⟩⟩
  · have hx₁ : 1 - s₁ < (h.muUnitVal x ht : ℝ) := by
      rw [h.coe_muUnitVal]
      have : s ≤ s₁ := min_le_left _ _
      linarith
    have hy₁ : 1 - s₁ < (h.muUnitVal y hr : ℝ) := by
      rw [h.coe_muUnitVal]
      have : s ≤ s₁ := min_le_left _ _
      linarith
    exact (hT _ _ hx₁ hy₁).trans_le (h.mu_triangle_unitVal x y ht hr)
  · have hx₂ : (h.nuUnitVal x ht : ℝ) < s₂ := hx.trans_le (min_le_right _ _)
    have hy₂ : (h.nuUnitVal y hr : ℝ) < s₂ := hy.trans_le (min_le_right _ _)
    exact (h.nu_triangle_unitVal x y ht hr).trans_lt (hS _ _ hx₂ hy₂)

/-- Monotonicity in the triangular norm and conorm pair: if $T' \le T$ is continuous and
$S \le S'$ is continuous, any `(T, S)`-IFNS is also a `(T', S')`-IFNS. -/
theorem mono_tNorm_sNorm {T' : TNorm} {S' : SNorm}
    (hleT : T' ≤ T) (hT' : PaperLib.TNorm.IsContinuous T') (hleS : S ≤ S')
    (hS' : PaperLib.SNorm.IsContinuous S')
    (h : IsIntuitionisticFuzzyNorm μ ν T S) : IsIntuitionisticFuzzyNorm μ ν T' S' where
  continuous_tNorm := hT'
  continuous_sNorm := hS'
  mu_add_nu_le_one := h.mu_add_nu_le_one
  mu_pos := h.mu_pos
  mu_le_one := h.mu_le_one
  mu_eq_one_iff := h.mu_eq_one_iff
  mu_smul := h.mu_smul
  mu_triangle := fun x y {_s _t} hs ht ↦
    (Subtype.coe_le_coe.mpr (hleT (h.muUnitVal x ht) (h.muUnitVal y hs))).trans
      (h.mu_triangle x y hs ht)
  mu_continuousOn := h.mu_continuousOn
  mu_tendsto_atTop := h.mu_tendsto_atTop
  mu_tendsto_nhdsWithin_zero := h.mu_tendsto_nhdsWithin_zero
  nu_nonneg := h.nu_nonneg
  nu_lt_one := h.nu_lt_one
  nu_eq_zero_iff := h.nu_eq_zero_iff
  nu_smul := h.nu_smul
  nu_triangle := fun x y {_s _t} hs ht ↦
    (h.nu_triangle x y hs ht).trans
      (Subtype.coe_le_coe.mpr (hleS (h.nuUnitVal x ht) (h.nuUnitVal y hs)))
  nu_continuousOn := h.nu_continuousOn
  nu_tendsto_atTop := h.nu_tendsto_atTop
  nu_tendsto_nhdsWithin_zero := h.nu_tendsto_nhdsWithin_zero

end Calculus

end IsIntuitionisticFuzzyNorm

/-! ### Bridge to Šerstnev Probabilistic Normed Spaces -/

/-- Zero-extension of a functional $\mu : X \to \mathbb{R} \to \mathbb{R}$ from $(0, \infty)$ to
all of $\mathbb{R}$, setting `zeroExtend μ x t = 0` for `t ≤ 0` and `μ x t` for `t > 0`. -/
noncomputable def zeroExtend {X : Type*} (μ : X → ℝ → ℝ) (x : X) (t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else μ x t

/-- Definitional unfolding of `zeroExtend`. -/
theorem zeroExtend_def {X : Type*} (μ : X → ℝ → ℝ) (x : X) (t : ℝ) :
    zeroExtend μ x t = if t ≤ 0 then 0 else μ x t := by
  dsimp [zeroExtend]

/-- Pointwise evaluation formula for `zeroExtend`. -/
@[simp, grind =]
lemma zeroExtend_apply {X : Type*} (μ : X → ℝ → ℝ) (x : X) (t : ℝ) :
    zeroExtend μ x t = if t ≤ 0 then 0 else μ x t := by
  dsimp [zeroExtend]

/-- For `t ≤ 0`, `zeroExtend μ x t` equals `0`. -/
theorem zeroExtend_of_nonpos {X : Type*} (μ : X → ℝ → ℝ) (x : X) {t : ℝ} (ht : t ≤ 0) :
    zeroExtend μ x t = 0 := by
  simp [ht]

/-- For `0 < t`, `zeroExtend μ x t` equals `μ x t`. -/
theorem zeroExtend_of_pos {X : Type*} (μ : X → ℝ → ℝ) (x : X) {t : ℝ} (ht : 0 < t) :
    zeroExtend μ x t = μ x t := by
  simp [not_le.mpr ht]

namespace IsIntuitionisticFuzzyNorm

variable {X : Type*} [AddCommGroup X] [Module ℝ X] {μ ν : X → ℝ → ℝ} {T : TNorm} {S : SNorm}

/-- For every $x \in X$, `zeroExtend μ x` is a distance distribution function. -/
theorem isProbDistFun_zeroExtend (h : IsIntuitionisticFuzzyNorm μ ν T S) (x : X) :
    IsProbDistFun (zeroExtend μ x) where
  monotone a b hab := by
    simp only [zeroExtend_apply]
    split_ifs with ha hb hb
    · exact le_rfl
    · exact h.mu_nonneg x (lt_of_not_ge hb)
    · linarith
    · exact h.mu_monotone_pos x (lt_of_not_ge ha) hab
  continuousWithinAt_Iic t := by
    by_cases ht : t ≤ 0
    · refine ContinuousWithinAt.congr (continuousWithinAt_const (b := (0 : ℝ))) ?_ ?_
      · intro s hs
        exact zeroExtend_of_nonpos μ x (le_trans hs ht)
      · exact zeroExtend_of_nonpos μ x ht
    · have ht_pos : 0 < t := lt_of_not_ge ht
      have hcont : ContinuousAt (μ x) t :=
        (h.mu_continuousOn x t ht_pos).continuousAt (IsOpen.mem_nhds isOpen_Ioi ht_pos)
      have hcont_ext : ContinuousAt (zeroExtend μ x) t := by
        refine hcont.congr ?_
        filter_upwards [IsOpen.mem_nhds isOpen_Ioi ht_pos] with s hs
        exact (zeroExtend_of_pos μ x hs).symm
      exact hcont_ext.continuousWithinAt
  tendsto_atBot := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_le_atBot (0 : ℝ)] with t ht
    exact (zeroExtend_of_nonpos μ x ht).symm
  tendsto_atTop := by
    refine (h.mu_tendsto_atTop x).congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with t ht
    exact (zeroExtend_of_pos μ x ht).symm

/-- The zero-extension of the membership functional $\mu$ of any Saadati–Park intuitionistic
fuzzy normed space forms a Šerstnev probabilistic norm under the same triangular norm $T$. -/
theorem isProbabilisticNorm_zeroExtend (h : IsIntuitionisticFuzzyNorm μ ν T S) :
    IsProbabilisticNorm (zeroExtend μ) T where
  distFun := h.isProbDistFun_zeroExtend
  continuous_tNorm := h.continuous_tNorm
  map_zero_param x := zeroExtend_of_nonpos μ x le_rfl
  forall_pos_eq_one_iff x := by
    refine ⟨fun hall ↦ ?_, fun hx t ht ↦ ?_⟩
    · have h1 : μ x 1 = 1 := by
        have h0 := hall 1 one_pos
        rwa [zeroExtend_of_pos μ x one_pos] at h0
      exact (h.mu_eq_one_iff x one_pos).mp h1
    · rw [zeroExtend_of_pos μ x ht]
      exact (h.mu_eq_one_iff x ht).mpr hx
  smul_apply α hα x {t} ht := by
    have hdiv_pos : 0 < t / |α| := div_pos ht (abs_pos.mpr hα)
    rw [zeroExtend_of_pos μ (α • x) ht, zeroExtend_of_pos μ x hdiv_pos]
    exact h.mu_smul α hα x ht
  triangle x y {s t} hs ht := by
    by_cases hs0 : s = 0
    · subst hs0
      have hy0 : ((h.isProbDistFun_zeroExtend y).unitVal 0) = 0 :=
        Subtype.ext (zeroExtend_of_nonpos μ y le_rfl)
      rw [hy0, T.zero_right]
      exact (h.isProbDistFun_zeroExtend (x + y)).nonneg (0 + t)
    · by_cases ht0 : t = 0
      · subst ht0
        have hx0 : ((h.isProbDistFun_zeroExtend x).unitVal 0) = 0 :=
          Subtype.ext (zeroExtend_of_nonpos μ x le_rfl)
        rw [hx0, T.zero_left]
        exact (h.isProbDistFun_zeroExtend (x + y)).nonneg (s + 0)
      · have hs_pos : 0 < s := lt_of_le_of_ne hs (Ne.symm hs0)
        have ht_pos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
        have hst_pos : 0 < s + t := add_pos hs_pos ht_pos
        have hx_unit : (h.isProbDistFun_zeroExtend x).unitVal t = h.muUnitVal x ht_pos :=
          Subtype.ext (zeroExtend_of_pos μ x ht_pos)
        have hy_unit : (h.isProbDistFun_zeroExtend y).unitVal s = h.muUnitVal y hs_pos :=
          Subtype.ext (zeroExtend_of_pos μ y hs_pos)
        rw [hx_unit, hy_unit, zeroExtend_of_pos μ (x + y) hst_pos, add_comm s t]
        exact h.mu_triangle_unitVal x y ht_pos hs_pos

end IsIntuitionisticFuzzyNorm

/-! ### Canonical Normed Realizations and Examples -/

/-- The canonical non-membership functional induced by a seminormed group `X`, given by
`‖x‖ / (t + ‖x‖)` for `t > 0` and `1` for `t ≤ 0`. -/
noncomputable def normFuzzyNonmem (X : Type*) [SeminormedAddCommGroup X] (x : X) (t : ℝ) : ℝ :=
  if t ≤ 0 then 1 else ‖x‖ / (t + ‖x‖)

/-- Definitional unfolding of `normFuzzyNonmem`. -/
theorem normFuzzyNonmem_def (X : Type*) [SeminormedAddCommGroup X] (x : X) (t : ℝ) :
    normFuzzyNonmem X x t = if t ≤ 0 then 1 else ‖x‖ / (t + ‖x‖) := by
  dsimp [normFuzzyNonmem]

/-- Pointwise evaluation formula for `normFuzzyNonmem`. -/
@[simp, grind =]
lemma normFuzzyNonmem_apply (X : Type*) [SeminormedAddCommGroup X] (x : X) (t : ℝ) :
    normFuzzyNonmem X x t = if t ≤ 0 then 1 else ‖x‖ / (t + ‖x‖) := by
  dsimp [normFuzzyNonmem]

/-- For `t ≤ 0`, `normFuzzyNonmem X x t` equals `1`. -/
theorem normFuzzyNonmem_of_nonpos {X : Type*} [SeminormedAddCommGroup X] (x : X) {t : ℝ}
    (ht : t ≤ 0) : normFuzzyNonmem X x t = 1 := by
  simp [ht]

/-- For `0 < t`, `normFuzzyNonmem X x t` equals `‖x‖ / (t + ‖x‖)`. -/
theorem normFuzzyNonmem_of_pos {X : Type*} [SeminormedAddCommGroup X] (x : X) {t : ℝ}
    (ht : 0 < t) : normFuzzyNonmem X x t = ‖x‖ / (t + ‖x‖) := by
  simp [not_le.mpr ht]

/-- Strict threshold characterization for `normFuzzyNonmem`: for `t > 0` and `lam < 1`,
`normFuzzyNonmem X x t < lam` holds if and only if `‖x‖ < lam * t / (1 - lam)`. -/
theorem normFuzzyNonmem_lt_iff {X : Type*} [SeminormedAddCommGroup X] {x : X}
    {lam t : ℝ} (ht : 0 < t) (hlam : lam < 1) :
    normFuzzyNonmem X x t < lam ↔ ‖x‖ < lam * t / (1 - lam) := by
  rw [normFuzzyNonmem_of_pos x ht]
  have hden1 : 0 < t + ‖x‖ := add_pos_of_pos_of_nonneg ht (norm_nonneg x)
  have hden2 : 0 < 1 - lam := sub_pos.mpr hlam
  rw [div_lt_iff₀ hden1, lt_div_iff₀' hden2]
  constructor <;> intro h <;> nlinarith

/-- Non-strict lower threshold characterization for `normFuzzyNonmem`: for `t > 0` and `lam < 1`,
`lam ≤ normFuzzyNonmem X x t` holds if and only if `lam * t / (1 - lam) ≤ ‖x‖`. -/
theorem le_normFuzzyNonmem_iff {X : Type*} [SeminormedAddCommGroup X] {x : X}
    {lam t : ℝ} (ht : 0 < t) (hlam : lam < 1) :
    lam ≤ normFuzzyNonmem X x t ↔ lam * t / (1 - lam) ≤ ‖x‖ := by
  rw [← not_lt, normFuzzyNonmem_lt_iff ht hlam, not_lt]

/-- Non-strict upper threshold characterization for `normFuzzyNonmem`: for `t > 0` and `lam < 1`,
`normFuzzyNonmem X x t ≤ lam` holds if and only if `‖x‖ ≤ lam * t / (1 - lam)`. -/
theorem normFuzzyNonmem_le_iff {X : Type*} [SeminormedAddCommGroup X] {x : X}
    {lam t : ℝ} (ht : 0 < t) (hlam : lam < 1) :
    normFuzzyNonmem X x t ≤ lam ↔ ‖x‖ ≤ lam * t / (1 - lam) := by
  rw [normFuzzyNonmem_of_pos x ht]
  have hden1 : 0 < t + ‖x‖ := add_pos_of_pos_of_nonneg ht (norm_nonneg x)
  have hden2 : 0 < 1 - lam := sub_pos.mpr hlam
  rw [div_le_iff₀ hden1, le_div_iff₀' hden2]
  constructor <;> intro h <;> nlinarith

/-- Partition-of-unity identity `normProbNorm X x t + normFuzzyNonmem X x t = 1` for `t > 0`. -/
theorem normProbNorm_add_normFuzzyNonmem_of_pos {X : Type*} [SeminormedAddCommGroup X]
    (x : X) {t : ℝ} (ht : 0 < t) :
    normProbNorm X x t + normFuzzyNonmem X x t = 1 := by
  rw [normProbNorm_of_pos x ht, normFuzzyNonmem_of_pos x ht]
  have hne : t + ‖x‖ ≠ 0 := (add_pos_of_pos_of_nonneg ht (norm_nonneg x)).ne'
  field_simp [hne]

private lemma normFuzzyNonmem_triangle_godel {X : Type*} [SeminormedAddCommGroup X]
    (x y : X) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    normFuzzyNonmem X (x + y) (s + t) ≤
      max (normFuzzyNonmem X x t) (normFuzzyNonmem X y s) := by
  have hst : 0 < s + t := add_pos hs ht
  rw [normFuzzyNonmem_of_pos (x + y) hst]
  set m : ℝ := max (normFuzzyNonmem X x t) (normFuzzyNonmem X y s)
  have hx_le : ‖x‖ / (t + ‖x‖) ≤ m :=
    (normFuzzyNonmem_of_pos x ht).symm.trans_le (le_max_left _ _)
  have hy_le : ‖y‖ / (s + ‖y‖) ≤ m :=
    (normFuzzyNonmem_of_pos y hs).symm.trans_le (le_max_right _ _)
  have hx_le_one : ‖x‖ / (t + ‖x‖) ≤ 1 := by
    rw [div_le_one (add_pos_of_pos_of_nonneg ht (norm_nonneg x))]
    linarith
  have hy_le_one : ‖y‖ / (s + ‖y‖) ≤ 1 := by
    rw [div_le_one (add_pos_of_pos_of_nonneg hs (norm_nonneg y))]
    linarith
  have hm_le_one : m ≤ 1 := max_le
    (by rw [normFuzzyNonmem_of_pos x ht]; exact hx_le_one)
    (by rw [normFuzzyNonmem_of_pos y hs]; exact hy_le_one)
  have hx_mul : ‖x‖ ≤ m * (t + ‖x‖) :=
    (div_le_iff₀ (add_pos_of_pos_of_nonneg ht (norm_nonneg x))).mp hx_le
  have hy_mul : ‖y‖ ≤ m * (s + ‖y‖) :=
    (div_le_iff₀ (add_pos_of_pos_of_nonneg hs (norm_nonneg y))).mp hy_le
  have hxy_mul : (1 - m) * ‖x + y‖ ≤ (1 - m) * (‖x‖ + ‖y‖) :=
    mul_le_mul_of_nonneg_left (norm_add_le x y) (sub_nonneg.mpr hm_le_one)
  rw [div_le_iff₀ (add_pos_of_pos_of_nonneg hst (norm_nonneg (x + y)))]
  linarith

/-- Any real normed vector space `X` equipped with `(normProbNorm X, normFuzzyNonmem X)` forms a
Saadati–Park intuitionistic fuzzy normed space under `(TNorm.godel, SNorm.godel)`. -/
theorem isIntuitionisticFuzzyNorm_normProbNorm_godel (X : Type*)
    [NormedAddCommGroup X] [NormedSpace ℝ X] :
    IsIntuitionisticFuzzyNorm (normProbNorm X) (normFuzzyNonmem X) TNorm.godel SNorm.godel := by
  have hpns := instIsProbabilisticNormNormProbNormGodel X
  refine {
    continuous_tNorm := PaperLib.TNorm.isContinuous_godel
    continuous_sNorm := PaperLib.SNorm.isContinuous_godel
    mu_add_nu_le_one := fun x {t} ht ↦ (normProbNorm_add_normFuzzyNonmem_of_pos x ht).le
    mu_pos := fun x {t} ht ↦ by
      rw [normProbNorm_of_pos x ht]
      exact div_pos ht (add_pos_of_pos_of_nonneg ht (norm_nonneg x))
    mu_le_one := fun x t _ ↦ hpns.le_one x t
    mu_eq_one_iff := fun x {t} ht ↦ by
      refine ⟨fun h ↦ ?_, fun hx ↦ hx ▸ hpns.zero_apply_pos ht⟩
      rw [normProbNorm_of_pos x ht, div_eq_one_iff_eq
        (add_pos_of_pos_of_nonneg ht (norm_nonneg x)).ne'] at h
      exact norm_eq_zero.mp (by linarith)
    mu_smul := fun α hα x {t} ht ↦ hpns.smul_apply α hα x ht
    mu_triangle := fun x y {s t} hs ht ↦ by
      have htri := hpns.triangle x y hs.le ht.le
      rw [add_comm s t] at htri
      simpa [TNorm.coe_godel] using htri
    mu_continuousOn := fun x t ht ↦ by
      have hne : t + ‖x‖ ≠ 0 := (add_pos_of_pos_of_nonneg ht (norm_nonneg x)).ne'
      have hcont : ContinuousAt (fun r : ℝ ↦ r / (r + ‖x‖)) t :=
        continuousAt_id.div (continuousAt_id.add continuousAt_const) hne
      refine (hcont.continuousWithinAt).congr_of_eventuallyEq ?_ (normProbNorm_of_pos x ht)
      filter_upwards [nhdsWithin_le_nhds (IsOpen.mem_nhds isOpen_Ioi ht)] with r hr
      exact normProbNorm_of_pos x hr
    mu_tendsto_atTop := fun x ↦ hpns.tendsto_atTop x
    mu_tendsto_nhdsWithin_zero := fun x hx ↦ by
      have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
      have hcont : ContinuousAt (fun r : ℝ ↦ r / (r + ‖x‖)) 0 :=
        continuousAt_id.div (continuousAt_id.add continuousAt_const) (by linarith)
      have hlim : Filter.Tendsto (fun r : ℝ ↦ r / (r + ‖x‖)) (𝓝[>] 0) (𝓝 (0 / (0 + ‖x‖))) :=
        hcont.continuousWithinAt
      rw [zero_div] at hlim
      refine hlim.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with r hr
      exact (normProbNorm_of_pos x hr).symm
    nu_nonneg := fun x {t} ht ↦ by
      rw [normFuzzyNonmem_of_pos x ht]
      exact div_nonneg (norm_nonneg x) (add_pos_of_pos_of_nonneg ht (norm_nonneg x)).le
    nu_lt_one := fun x {t} ht ↦ by
      rw [normFuzzyNonmem_of_pos x ht, div_lt_one (add_pos_of_pos_of_nonneg ht (norm_nonneg x))]
      linarith
    nu_eq_zero_iff := fun x {t} ht ↦ by
      have hne : t + ‖x‖ ≠ 0 := (add_pos_of_pos_of_nonneg ht (norm_nonneg x)).ne'
      rw [normFuzzyNonmem_of_pos x ht, div_eq_zero_iff, norm_eq_zero]
      exact ⟨fun h ↦ h.resolve_right hne, Or.inl⟩
    nu_smul := fun α hα x {t} ht ↦ by
      have hα_pos : 0 < |α| := abs_pos.mpr hα
      have hdiv_pos : 0 < t / |α| := div_pos ht hα_pos
      rw [normFuzzyNonmem_of_pos (α • x) ht, normFuzzyNonmem_of_pos x hdiv_pos,
        norm_smul, Real.norm_eq_abs]
      field_simp [hα_pos.ne']
    nu_triangle := fun x y {s t} hs ht ↦ by
      simpa [SNorm.coe_godel] using normFuzzyNonmem_triangle_godel x y hs ht
    nu_continuousOn := fun x t ht ↦ by
      have hne : t + ‖x‖ ≠ 0 := (add_pos_of_pos_of_nonneg ht (norm_nonneg x)).ne'
      have hcont : ContinuousAt (fun r : ℝ ↦ ‖x‖ / (r + ‖x‖)) t :=
        continuousAt_const.div (continuousAt_id.add continuousAt_const) hne
      refine (hcont.continuousWithinAt).congr_of_eventuallyEq ?_ (normFuzzyNonmem_of_pos x ht)
      filter_upwards [nhdsWithin_le_nhds (IsOpen.mem_nhds isOpen_Ioi ht)] with r hr
      exact normFuzzyNonmem_of_pos x hr
    nu_tendsto_atTop := fun x ↦ by
      have hlim : Filter.Tendsto (fun r : ℝ ↦ ‖x‖ / (r + ‖x‖)) Filter.atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (Filter.tendsto_atTop_add_const_right Filter.atTop ‖x‖ Filter.tendsto_id)
      refine hlim.congr' ?_
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with r hr
      exact (normFuzzyNonmem_of_pos x hr).symm
    nu_tendsto_nhdsWithin_zero := fun x hx ↦ by
      have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
      have hcont : ContinuousAt (fun r : ℝ ↦ ‖x‖ / (r + ‖x‖)) 0 :=
        continuousAt_const.div (continuousAt_id.add continuousAt_const) (by linarith)
      have hlim : Filter.Tendsto (fun r : ℝ ↦ ‖x‖ / (r + ‖x‖)) (𝓝[>] 0) (𝓝 (‖x‖ / (0 + ‖x‖))) :=
        hcont.continuousWithinAt
      rw [zero_add, div_self hnorm_pos.ne'] at hlim
      refine hlim.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with r hr
      exact (normFuzzyNonmem_of_pos x hr).symm
  }

/-- Canonical Saadati–Park intuitionistic fuzzy normed space instance on any real normed vector
space `X` with `(normProbNorm X, normFuzzyNonmem X)` under `(TNorm.product, SNorm.lukasiewicz)`. -/
instance instIsIntuitionisticFuzzyNormProductLukasiewicz (X : Type*)
    [NormedAddCommGroup X] [NormedSpace ℝ X] :
    IsIntuitionisticFuzzyNorm (normProbNorm X) (normFuzzyNonmem X)
      TNorm.product SNorm.lukasiewicz :=
  (isIntuitionisticFuzzyNorm_normProbNorm_godel X).mono_tNorm_sNorm
    TNorm.product_le_godel PaperLib.TNorm.isContinuous_product
    (SNorm.godel_le SNorm.lukasiewicz) PaperLib.SNorm.isContinuous_lukasiewicz

/-- On `ℝ`, `(normProbNorm ℝ, normFuzzyNonmem ℝ)` forms a
`(TNorm.product, SNorm.lukasiewicz)`-IFNS. -/
theorem isIntuitionisticFuzzyNorm_normProbNorm_real :
    IsIntuitionisticFuzzyNorm (normProbNorm ℝ) (normFuzzyNonmem ℝ)
      TNorm.product SNorm.lukasiewicz :=
  inferInstance

/-- On `EuclideanSpace ℝ (Fin 2)`, `(normProbNorm, normFuzzyNonmem)` forms a
`(TNorm.product, SNorm.lukasiewicz)`-IFNS. -/
theorem isIntuitionisticFuzzyNorm_normProbNorm_euclideanTwo :
    IsIntuitionisticFuzzyNorm (normProbNorm (EuclideanSpace ℝ (Fin 2)))
      (normFuzzyNonmem (EuclideanSpace ℝ (Fin 2))) TNorm.product SNorm.lukasiewicz :=
  inferInstance

/-- On `lp (fun _ : ℕ ↦ ℝ) 2`, `(normProbNorm, normFuzzyNonmem)` forms a
`(TNorm.product, SNorm.lukasiewicz)`-IFNS. -/
theorem isIntuitionisticFuzzyNorm_normProbNorm_lpTwo :
    IsIntuitionisticFuzzyNorm (normProbNorm (lp (fun _ : ℕ ↦ ℝ) 2))
      (normFuzzyNonmem (lp (fun _ : ℕ ↦ ℝ) 2)) TNorm.product SNorm.lukasiewicz :=
  inferInstance

/-- No functionals can form an IFNS under the discontinuous drastic s-norm. -/
theorem not_isIntuitionisticFuzzyNorm_drastic {X : Type*} [AddCommGroup X] [Module ℝ X]
    (μ ν : X → ℝ → ℝ) (T : TNorm) : ¬ IsIntuitionisticFuzzyNorm μ ν T SNorm.drastic :=
  fun h ↦ PaperLib.SNorm.not_isContinuous_drastic h.continuous_sNorm

/-- No functionals can form an IFNS under the discontinuous drastic t-norm. -/
theorem not_isIntuitionisticFuzzyNorm_tNorm_drastic {X : Type*} [AddCommGroup X] [Module ℝ X]
    (μ ν : X → ℝ → ℝ) (S : SNorm) : ¬ IsIntuitionisticFuzzyNorm μ ν TNorm.drastic S :=
  fun h ↦ PaperLib.TNorm.not_isContinuous_drastic h.continuous_tNorm

/-- The identically zero pair fails `IsIntuitionisticFuzzyNorm`. -/
theorem not_isIntuitionisticFuzzyNorm_const_zero {X : Type*} [AddCommGroup X] [Module ℝ X]
    (T : TNorm) (S : SNorm) :
    ¬ IsIntuitionisticFuzzyNorm (fun (_ : X) (_ : ℝ) ↦ (0 : ℝ)) (fun (_ : X) (_ : ℝ) ↦ (0 : ℝ))
      T S := by
  intro h
  have h01 : (0 : ℝ) = 1 := tendsto_nhds_unique tendsto_const_nhds (h.mu_tendsto_atTop 0)
  norm_num at h01

/-! ### IFNS Open and Closed Balls and Induced Topology -/

section Balls

/-- The intuitionistic fuzzy open ball around `x` with threshold `lam` and radius `r`:
`{y | 1 - lam < μ (y - x) r ∧ ν (y - x) r < lam}`. -/
def ifnsBall {X : Type*} [Sub X] (μ ν : X → ℝ → ℝ) (x : X) (lam r : ℝ) : Set X :=
  {y | 1 - lam < μ (y - x) r ∧ ν (y - x) r < lam}

/-- The intuitionistic fuzzy closed ball around `x` with threshold `lam` and radius `r`:
`{y | 1 - lam ≤ μ (y - x) r ∧ ν (y - x) r ≤ lam}`. -/
def ifnsClosedBall {X : Type*} [Sub X] (μ ν : X → ℝ → ℝ) (x : X) (lam r : ℝ) : Set X :=
  {y | 1 - lam ≤ μ (y - x) r ∧ ν (y - x) r ≤ lam}

/-- Definitional unfolding of `ifnsBall`. -/
theorem ifnsBall_def {X : Type*} [Sub X] (μ ν : X → ℝ → ℝ) (x : X) (lam r : ℝ) :
    ifnsBall μ ν x lam r = {y | 1 - lam < μ (y - x) r ∧ ν (y - x) r < lam} := by
  dsimp [ifnsBall]

/-- Definitional unfolding of `ifnsClosedBall`. -/
theorem ifnsClosedBall_def {X : Type*} [Sub X] (μ ν : X → ℝ → ℝ) (x : X) (lam r : ℝ) :
    ifnsClosedBall μ ν x lam r = {y | 1 - lam ≤ μ (y - x) r ∧ ν (y - x) r ≤ lam} := by
  dsimp [ifnsClosedBall]

/-- Membership characterization for `ifnsBall`. -/
@[simp, grind =]
lemma mem_ifnsBall_iff {X : Type*} [Sub X] (μ ν : X → ℝ → ℝ) (x y : X) (lam r : ℝ) :
    y ∈ ifnsBall μ ν x lam r ↔ 1 - lam < μ (y - x) r ∧ ν (y - x) r < lam := by
  dsimp [ifnsBall]
  exact Iff.rfl

/-- Membership characterization for `ifnsClosedBall`. -/
@[simp, grind =]
lemma mem_ifnsClosedBall_iff {X : Type*} [Sub X] (μ ν : X → ℝ → ℝ) (x y : X) (lam r : ℝ) :
    y ∈ ifnsClosedBall μ ν x lam r ↔ 1 - lam ≤ μ (y - x) r ∧ ν (y - x) r ≤ lam := by
  dsimp [ifnsClosedBall]
  exact Iff.rfl

/-- Every intuitionistic fuzzy open ball is contained in the corresponding closed ball. -/
theorem ifnsBall_subset_ifnsClosedBall {X : Type*} [Sub X] (μ ν : X → ℝ → ℝ)
    (x : X) (lam r : ℝ) :
    ifnsBall μ ν x lam r ⊆ ifnsClosedBall μ ν x lam r :=
  fun _ hy ↦ ⟨hy.1.le, hy.2.le⟩

/-- Monotonicity of `ifnsBall` in the threshold `lam`. -/
theorem ifnsBall_subset_ifnsBall_of_le_lam {X : Type*} [Sub X] (μ ν : X → ℝ → ℝ) (x : X)
    {lam₁ lam₂ : ℝ} (hlam : lam₁ ≤ lam₂) (r : ℝ) :
    ifnsBall μ ν x lam₁ r ⊆ ifnsBall μ ν x lam₂ r := fun y hy ↦ by
  rw [mem_ifnsBall_iff] at hy ⊢
  exact ⟨by linarith [hy.1], hy.2.trans_le hlam⟩

/-- Monotonicity of `ifnsClosedBall` in the threshold `lam`. -/
theorem ifnsClosedBall_subset_ifnsClosedBall_of_le_lam {X : Type*} [Sub X] (μ ν : X → ℝ → ℝ)
    (x : X) {lam₁ lam₂ : ℝ} (hlam : lam₁ ≤ lam₂) (r : ℝ) :
    ifnsClosedBall μ ν x lam₁ r ⊆ ifnsClosedBall μ ν x lam₂ r := fun y hy ↦ by
  rw [mem_ifnsClosedBall_iff] at hy ⊢
  exact ⟨by linarith [hy.1], hy.2.trans hlam⟩

/-- For `r > 0` and `lam < 1`, `ifnsBall` for `(normProbNorm X, normFuzzyNonmem X)` coincides
with `pnsBall (normProbNorm X)`. -/
theorem ifnsBall_normProbNorm_eq_pnsBall {X : Type*} [SeminormedAddCommGroup X]
    (x : X) {lam r : ℝ} (hr : 0 < r) (hlam : lam < 1) :
    ifnsBall (normProbNorm X) (normFuzzyNonmem X) x lam r = pnsBall (normProbNorm X) x lam r := by
  ext y
  rw [mem_ifnsBall_iff, mem_pnsBall_iff, one_sub_lt_normProbNorm_iff hr hlam,
    normFuzzyNonmem_lt_iff hr hlam]
  exact and_self_iff

/-- For `r > 0` and `lam < 1`, `ifnsClosedBall` for `(normProbNorm X, normFuzzyNonmem X)`
coincides with `pnsClosedBall (normProbNorm X)`. -/
theorem ifnsClosedBall_normProbNorm_eq_pnsClosedBall {X : Type*} [SeminormedAddCommGroup X]
    (x : X) {lam r : ℝ} (hr : 0 < r) (hlam : lam < 1) :
    ifnsClosedBall (normProbNorm X) (normFuzzyNonmem X) x lam r =
      pnsClosedBall (normProbNorm X) x lam r := by
  ext y
  rw [mem_ifnsClosedBall_iff, mem_pnsClosedBall_iff, one_sub_le_normProbNorm_iff hr hlam,
    normFuzzyNonmem_le_iff hr hlam]
  exact and_self_iff

end Balls

section BallProperties

variable {X : Type*} [AddCommGroup X] [Module ℝ X] {μ ν : X → ℝ → ℝ} {T : TNorm} {S : SNorm}

/-- Center membership in an intuitionistic fuzzy open ball for `lam > 0` and `r > 0`. -/
theorem mem_ifnsBall_self (h : IsIntuitionisticFuzzyNorm μ ν T S) (x : X) {lam r : ℝ}
    (hlam : 0 < lam) (hr : 0 < r) : x ∈ ifnsBall μ ν x lam r := by
  rw [mem_ifnsBall_iff, sub_self, h.mu_zero_apply_pos hr, h.nu_zero_apply_pos hr]
  exact ⟨by linarith, hlam⟩

/-- Center membership in an intuitionistic fuzzy closed ball for `lam ≥ 0` and `r > 0`. -/
theorem mem_ifnsClosedBall_self (h : IsIntuitionisticFuzzyNorm μ ν T S) (x : X) {lam r : ℝ}
    (hlam : 0 ≤ lam) (hr : 0 < r) : x ∈ ifnsClosedBall μ ν x lam r := by
  rw [mem_ifnsClosedBall_iff, sub_self, h.mu_zero_apply_pos hr, h.nu_zero_apply_pos hr]
  exact ⟨by linarith, hlam⟩

/-- Symmetry of membership in `ifnsBall` for `r > 0`. -/
theorem mem_ifnsBall_comm (h : IsIntuitionisticFuzzyNorm μ ν T S) (x y : X) (lam : ℝ)
    {r : ℝ} (hr : 0 < r) :
    y ∈ ifnsBall μ ν x lam r ↔ x ∈ ifnsBall μ ν y lam r := by
  simp only [mem_ifnsBall_iff, h.mu_sub_comm y x hr, h.nu_sub_comm y x hr]

/-- Symmetry of membership in `ifnsClosedBall` for `r > 0`. -/
theorem mem_ifnsClosedBall_comm (h : IsIntuitionisticFuzzyNorm μ ν T S) (x y : X) (lam : ℝ)
    {r : ℝ} (hr : 0 < r) :
    y ∈ ifnsClosedBall μ ν x lam r ↔ x ∈ ifnsClosedBall μ ν y lam r := by
  simp only [mem_ifnsClosedBall_iff, h.mu_sub_comm y x hr, h.nu_sub_comm y x hr]

/-- Monotonicity of `ifnsBall` in the radius `r` (`0 < r₁ ≤ r₂`). -/
theorem ifnsBall_subset_ifnsBall_of_le_r (h : IsIntuitionisticFuzzyNorm μ ν T S) (x : X)
    (lam : ℝ) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr : r₁ ≤ r₂) :
    ifnsBall μ ν x lam r₁ ⊆ ifnsBall μ ν x lam r₂ :=
  fun y hy ↦ ⟨lt_of_lt_of_le hy.1 (h.mu_monotone_pos (y - x) hr₁ hr),
    lt_of_le_of_lt (h.nu_antitone_pos (y - x) hr₁ hr) hy.2⟩

/-- Joint monotonicity of `ifnsBall` in `lam` and `r` (`0 < r₁ ≤ r₂`). -/
theorem ifnsBall_subset_ifnsBall (h : IsIntuitionisticFuzzyNorm μ ν T S) (x : X)
    {lam₁ lam₂ r₁ r₂ : ℝ} (hlam : lam₁ ≤ lam₂) (hr₁ : 0 < r₁) (hr : r₁ ≤ r₂) :
    ifnsBall μ ν x lam₁ r₁ ⊆ ifnsBall μ ν x lam₂ r₂ :=
  (ifnsBall_subset_ifnsBall_of_le_lam μ ν x hlam r₁).trans
    (ifnsBall_subset_ifnsBall_of_le_r h x lam₂ hr₁ hr)

/-- Monotonicity of `ifnsClosedBall` in the radius `r` (`0 < r₁ ≤ r₂`). -/
theorem ifnsClosedBall_subset_ifnsClosedBall_of_le_r (h : IsIntuitionisticFuzzyNorm μ ν T S)
    (x : X) (lam : ℝ) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr : r₁ ≤ r₂) :
    ifnsClosedBall μ ν x lam r₁ ⊆ ifnsClosedBall μ ν x lam r₂ :=
  fun y hy ↦ ⟨le_trans hy.1 (h.mu_monotone_pos (y - x) hr₁ hr),
    le_trans (h.nu_antitone_pos (y - x) hr₁ hr) hy.2⟩

/-- Joint monotonicity of `ifnsClosedBall` in `lam` and `r` (`0 < r₁ ≤ r₂`). -/
theorem ifnsClosedBall_subset_ifnsClosedBall (h : IsIntuitionisticFuzzyNorm μ ν T S) (x : X)
    {lam₁ lam₂ r₁ r₂ : ℝ} (hlam : lam₁ ≤ lam₂) (hr₁ : 0 < r₁) (hr : r₁ ≤ r₂) :
    ifnsClosedBall μ ν x lam₁ r₁ ⊆ ifnsClosedBall μ ν x lam₂ r₂ :=
  (ifnsClosedBall_subset_ifnsClosedBall_of_le_lam μ ν x hlam r₁).trans
    (ifnsClosedBall_subset_ifnsClosedBall_of_le_r h x lam₂ hr₁ hr)

end BallProperties

/-- The topology on `X` induced by an intuitionistic fuzzy norm pair `(μ, ν)`, generated by
subsets `U` containing an open ball `ifnsBall μ ν x lam r` (`r > 0`, `lam ∈ (0, 1)`) around each
point `x ∈ U`. -/
@[instance_reducible]
def ifnsTopology {X : Type*} [Sub X] (μ ν : X → ℝ → ℝ) : TopologicalSpace X :=
  TopologicalSpace.generateFrom
    {U : Set X | ∀ x ∈ U, ∃ r > 0, ∃ lam ∈ Set.Ioo (0 : ℝ) 1, ifnsBall μ ν x lam r ⊆ U}

/-- Definitional unfolding of `ifnsTopology`. -/
theorem ifnsTopology_def {X : Type*} [Sub X] (μ ν : X → ℝ → ℝ) :
    ifnsTopology μ ν = TopologicalSpace.generateFrom
      {U : Set X | ∀ x ∈ U, ∃ r > 0, ∃ lam ∈ Set.Ioo (0 : ℝ) 1, ifnsBall μ ν x lam r ⊆ U} := by
  dsimp [ifnsTopology]

section TopologyProperties

variable {X : Type*} [AddCommGroup X] [Module ℝ X] {μ ν : X → ℝ → ℝ} {T : TNorm} {S : SNorm}

private lemma ifnsBall_mem_openSpec (h : IsIntuitionisticFuzzyNorm μ ν T S) (x : X) (lam : ℝ)
    {r : ℝ} (hr : 0 < r) :
    ifnsBall μ ν x lam r ∈
      {U : Set X | ∀ y ∈ U, ∃ r' > 0, ∃ lam' ∈ Set.Ioo (0 : ℝ) 1, ifnsBall μ ν y lam' r' ⊆ U} := by
  intro y hy
  have hmu_cont : ContinuousAt (μ (y - x)) r :=
    (h.mu_continuousOn (y - x) r hr).continuousAt (IsOpen.mem_nhds isOpen_Ioi hr)
  have hnu_cont : ContinuousAt (ν (y - x)) r :=
    (h.nu_continuousOn (y - x) r hr).continuousAt (IsOpen.mem_nhds isOpen_Ioi hr)
  have hnhds : (μ (y - x)) ⁻¹' Set.Ioi (1 - lam) ∩ (ν (y - x)) ⁻¹' Set.Iio lam ∈ 𝓝 r :=
    Filter.inter_mem
      (hmu_cont.preimage_mem_nhds (IsOpen.mem_nhds isOpen_Ioi hy.1))
      (hnu_cont.preimage_mem_nhds (IsOpen.mem_nhds isOpen_Iio hy.2))
  rcases Metric.mem_nhds_iff.mp hnhds with ⟨δ, hδ, hball⟩
  set r₂ : ℝ := min (r / 2) (δ / 2)
  set r₁ : ℝ := r - r₂
  have hr₂_pos : 0 < r₂ := lt_min (half_pos hr) (half_pos hδ)
  have hr₂_lt_r : r₂ < r := (min_le_left _ _).trans_lt (half_lt_self hr)
  have hr₁_pos : 0 < r₁ := sub_pos.mpr hr₂_lt_r
  have hr₁_mem : r₁ ∈ Metric.ball r δ := by
    rw [Metric.mem_ball, Real.dist_eq, abs_sub_comm,
      abs_of_pos (by dsimp only [r₁]; linarith : 0 < r - r₁)]
    have hsub : r - r₁ = r₂ := by ring
    rw [hsub]
    exact (min_le_right _ _).trans_lt (half_lt_self hδ)
  have hr₁_bounds := hball hr₁_mem
  let a : unitInterval := h.muUnitVal (y - x) hr₁_pos
  let b : unitInterval := h.nuUnitVal (y - x) hr₁_pos
  rcases h.continuous_tNorm.exists_unitInterval_lt_mul_right a hr₁_bounds.1 with
    ⟨u₁, hu₁_pos, hu₁_lt, hTa⟩
  rcases h.continuous_sNorm.exists_unitInterval_gt_mul_right b hr₁_bounds.2 with
    ⟨u₂, hu₂_pos, hu₂_lt, hSb⟩
  set lam' : ℝ := min (1 - (u₁ : ℝ)) (u₂ : ℝ)
  have hu₁_coe_pos : 0 < (u₁ : ℝ) := by
    simpa [Set.Icc.coe_zero] using Subtype.coe_lt_coe.mpr hu₁_pos
  have hu₁_coe_lt : (u₁ : ℝ) < 1 := by
    simpa [Set.Icc.coe_one] using Subtype.coe_lt_coe.mpr hu₁_lt
  have hu₂_coe_pos : 0 < (u₂ : ℝ) := by
    simpa [Set.Icc.coe_zero] using Subtype.coe_lt_coe.mpr hu₂_pos
  have hu₂_coe_lt : (u₂ : ℝ) < 1 := by
    simpa [Set.Icc.coe_one] using Subtype.coe_lt_coe.mpr hu₂_lt
  have hlam'_pos : 0 < lam' := lt_min (by linarith) hu₂_coe_pos
  have hlam'_lt : lam' < 1 := (min_le_right _ _).trans_lt hu₂_coe_lt
  refine ⟨r₂, hr₂_pos, lam', ⟨hlam'_pos, hlam'_lt⟩, fun z hz ↦ ?_⟩
  have hvec : (y - x) + (z - y) = z - x := by abel
  have hrad : r₁ + r₂ = r := by ring
  refine ⟨?_, ?_⟩
  · have hlam'_le1 : lam' ≤ 1 - (u₁ : ℝ) := min_le_left _ _
    have hu₁_le : u₁ ≤ h.muUnitVal (z - y) hr₂_pos := by
      rw [← Subtype.coe_le_coe, h.coe_muUnitVal]
      linarith [hz.1]
    have hmono : (T a u₁ : ℝ) ≤ (T a (h.muUnitVal (z - y) hr₂_pos) : ℝ) :=
      Subtype.coe_le_coe.mpr (T.mono_right a hu₁_le)
    have htri := h.mu_triangle_unitVal (y - x) (z - y) hr₁_pos hr₂_pos
    rw [hvec, hrad] at htri
    exact hTa.trans_le (hmono.trans htri)
  · have hlam'_le2 : lam' ≤ (u₂ : ℝ) := min_le_right _ _
    have hu₂_le : h.nuUnitVal (z - y) hr₂_pos ≤ u₂ := by
      rw [← Subtype.coe_le_coe, h.coe_nuUnitVal]
      exact (hz.2.trans_le hlam'_le2).le
    have hmono : (S b (h.nuUnitVal (z - y) hr₂_pos) : ℝ) ≤ (S b u₂ : ℝ) :=
      Subtype.coe_le_coe.mpr (S.mono_right b hu₂_le)
    have htri := h.nu_triangle_unitVal (y - x) (z - y) hr₁_pos hr₂_pos
    rw [hvec, hrad] at htri
    exact lt_of_le_of_lt (le_trans htri hmono) hSb

/-- Every intuitionistic fuzzy open ball `ifnsBall μ ν x lam r` with `r > 0` is open in
`ifnsTopology μ ν`. -/
theorem isOpen_ifnsBall (h : IsIntuitionisticFuzzyNorm μ ν T S) (x : X) (lam : ℝ)
    {r : ℝ} (hr : 0 < r) :
    @IsOpen X (ifnsTopology μ ν) (ifnsBall μ ν x lam r) :=
  TopologicalSpace.isOpen_generateFrom_of_mem (ifnsBall_mem_openSpec h x lam hr)

/-- Characterization of open sets in `ifnsTopology μ ν`. -/
theorem isOpen_ifnsTopology_iff (h : IsIntuitionisticFuzzyNorm μ ν T S) {U : Set X} :
    @IsOpen X (ifnsTopology μ ν) U ↔
      ∀ x ∈ U, ∃ r > 0, ∃ lam ∈ Set.Ioo (0 : ℝ) 1, ifnsBall μ ν x lam r ⊆ U := by
  refine ⟨fun hU ↦ ?_, fun hU ↦ ?_⟩
  · induction hU with
  | basic s hs => exact hs
  | univ =>
    intro x _
    exact ⟨1, one_pos, 1 / 2, ⟨by norm_num, by norm_num⟩, Set.subset_univ _⟩
  | inter s t _ _ ihs iht =>
    intro x ⟨hxs, hxt⟩
    rcases ihs x hxs with ⟨r₁, hr₁, l₁, hl₁, hs₁⟩
    rcases iht x hxt with ⟨r₂, hr₂, l₂, hl₂, ht₂⟩
    have hrmin : 0 < min r₁ r₂ := lt_min hr₁ hr₂
    refine ⟨min r₁ r₂, hrmin, min l₁ l₂,
      ⟨lt_min hl₁.1 hl₂.1, min_lt_iff.mpr (Or.inl hl₁.2)⟩, Set.subset_inter ?_ ?_⟩
    · exact (ifnsBall_subset_ifnsBall h x (min_le_left _ _) hrmin (min_le_left _ _)).trans hs₁
    · exact (ifnsBall_subset_ifnsBall h x (min_le_right _ _) hrmin (min_le_right _ _)).trans ht₂
  | sUnion S _ ih =>
    intro x ⟨s, hsS, hxs⟩
    rcases ih s hsS x hxs with ⟨r, hr, lam, hlam, hsub⟩
    exact ⟨r, hr, lam, hlam, hsub.trans (Set.subset_sUnion_of_mem hsS)⟩
  · rw [ifnsTopology_def]
    exact TopologicalSpace.isOpen_generateFrom_of_mem hU

/-- Neighborhood characterization in `ifnsTopology μ ν`: a set `U` belongs to `𝓝 x` iff it
contains some intuitionistic fuzzy ball `ifnsBall μ ν x lam r` with `r > 0` and `lam ∈ (0, 1)`. -/
theorem mem_nhds_ifnsTopology_iff (h : IsIntuitionisticFuzzyNorm μ ν T S) {x : X} {U : Set X} :
    U ∈ @nhds X (ifnsTopology μ ν) x ↔
      ∃ r > 0, ∃ lam ∈ Set.Ioo (0 : ℝ) 1, ifnsBall μ ν x lam r ⊆ U := by
  let _ : TopologicalSpace X := ifnsTopology μ ν
  refine ⟨fun hU ↦ ?_, ?_⟩
  · rcases mem_nhds_iff.mp hU with ⟨V, hVU, hV_open, hxV⟩
    rcases (isOpen_ifnsTopology_iff h).mp hV_open x hxV with ⟨r, hr, lam, hlam, hball⟩
    exact ⟨r, hr, lam, hlam, hball.trans hVU⟩
  · rintro ⟨r, hr, lam, hlam, hsub⟩
    exact Filter.mem_of_superset
      ((isOpen_ifnsBall h x lam hr).mem_nhds (mem_ifnsBall_self h x hlam.1 hr)) hsub

/-- Every Saadati–Park intuitionistic fuzzy normed space is Hausdorff (`T2Space`) under
`ifnsTopology μ ν`. -/
theorem t2Space_ifnsTopology (h : IsIntuitionisticFuzzyNorm μ ν T S) :
    @T2Space X (ifnsTopology μ ν) := by
  let _ : TopologicalSpace X := ifnsTopology μ ν
  refine ⟨fun {x y} hxy ↦ ?_⟩
  rcases h.exists_mu_lt_one_of_ne_zero (sub_ne_zero.mpr hxy) with ⟨t₀, ht₀, hlt⟩
  set lam : ℝ := (1 - μ (x - y) t₀) / 2
  have hnonneg : 0 ≤ μ (x - y) t₀ := h.mu_nonneg (x - y) ht₀
  have hlam : lam ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨by dsimp only [lam]; linarith, by dsimp only [lam]; linarith⟩
  have hlt_lam : μ (x - y) t₀ < 1 - lam := by dsimp only [lam]; linarith
  rcases h.triangle_lt hlam with ⟨s, hs, htri⟩
  set r : ℝ := t₀ / 2
  have hr : 0 < r := half_pos ht₀
  refine ⟨ifnsBall μ ν x s r, ifnsBall μ ν y s r,
    isOpen_ifnsBall h x s hr, isOpen_ifnsBall h y s hr,
    mem_ifnsBall_self h x hs.1 hr, mem_ifnsBall_self h y hs.1 hr,
    Set.disjoint_left.mpr fun z hzx hzy ↦ ?_⟩
  have hxz : 1 - s < μ (x - z) r := by
    rw [h.mu_sub_comm x z hr]
    exact hzx.1
  have hsum := (htri (x - z) (z - y) hr hr).1 hxz hzy.1
  have hvec : (x - z) + (z - y) = x - y := by abel
  have hrad : r + r = t₀ := by dsimp only [r]; ring
  rw [hvec, hrad] at hsum
  exact absurd hsum (not_lt.mpr hlt_lam.le)

/-- Every Saadati–Park intuitionistic fuzzy normed space is first-countable under
`ifnsTopology μ ν`. -/
theorem firstCountableTopology_ifnsTopology (h : IsIntuitionisticFuzzyNorm μ ν T S) :
    @FirstCountableTopology X (ifnsTopology μ ν) := by
  let _ : TopologicalSpace X := ifnsTopology μ ν
  refine ⟨fun x ↦ ?_⟩
  have hbasis : (@nhds X (ifnsTopology μ ν) x).HasBasis (fun _ : ℕ ↦ True)
      (fun n ↦ ifnsBall μ ν x (1 / ((n : ℝ) + 2)) (1 / ((n : ℝ) + 2))) := by
    refine ⟨fun U ↦ ?_⟩
    rw [mem_nhds_ifnsTopology_iff h]
    refine ⟨?_, ?_⟩
    · rintro ⟨r, hr, lam, hlam, hsub⟩
      rcases exists_nat_one_div_lt (lt_min hr hlam.1) with ⟨n, hn⟩
      have hn_pos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
      have hn2 : (1 : ℝ) / ((n : ℝ) + 2) < 1 / ((n : ℝ) + 1) :=
        div_lt_div_of_pos_left one_pos (by positivity) (by linarith)
      have hn_lt : 1 / ((n : ℝ) + 2) < min r lam := hn2.trans hn
      have hn_r : 1 / ((n : ℝ) + 2) ≤ r := (hn_lt.trans_le (min_le_left _ _)).le
      have hn_lam : 1 / ((n : ℝ) + 2) ≤ lam := (hn_lt.trans_le (min_le_right _ _)).le
      exact ⟨n, trivial, (ifnsBall_subset_ifnsBall h x hn_lam hn_pos hn_r).trans hsub⟩
    · rintro ⟨n, -, hsub⟩
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
      have hlt : (1 : ℝ) / ((n : ℝ) + 2) < 1 := by
        rw [div_lt_one (by positivity)]
        linarith [Nat.cast_nonneg (α := ℝ) n]
      exact ⟨1 / ((n : ℝ) + 2), hpos, 1 / ((n : ℝ) + 2), ⟨hpos, hlt⟩, hsub⟩
  exact hbasis.isCountablyGenerated

/-- Vector addition is jointly continuous under `ifnsTopology μ ν`. -/
theorem continuousAdd_ifnsTopology (h : IsIntuitionisticFuzzyNorm μ ν T S) :
    @ContinuousAdd X (ifnsTopology μ ν) _ := by
  let _ : TopologicalSpace X := ifnsTopology μ ν
  refine ⟨continuous_iff_continuousAt.mpr fun p U hU ↦ ?_⟩
  rcases (mem_nhds_ifnsTopology_iff h).mp hU with ⟨r, hr, lam, hlam, hsub⟩
  rcases h.triangle_lt hlam with ⟨s, hs, htri⟩
  have hr2 : 0 < r / 2 := half_pos hr
  have hmem1 : ifnsBall μ ν p.1 s (r / 2) ∈ 𝓝 p.1 :=
    (mem_nhds_ifnsTopology_iff h).mpr ⟨r / 2, hr2, s, hs, Set.Subset.rfl⟩
  have hmem2 : ifnsBall μ ν p.2 s (r / 2) ∈ 𝓝 p.2 :=
    (mem_nhds_ifnsTopology_iff h).mpr ⟨r / 2, hr2, s, hs, Set.Subset.rfl⟩
  have hprod : ifnsBall μ ν p.1 s (r / 2) ×ˢ ifnsBall μ ν p.2 s (r / 2) ∈ 𝓝 p := by
    rw [nhds_prod_eq]
    exact Filter.prod_mem_prod hmem1 hmem2
  rw [Filter.mem_map]
  refine Filter.mem_of_superset hprod fun q hq ↦ hsub ?_
  have hpair := htri (q.1 - p.1) (q.2 - p.2) hr2 hr2
  have hvec : (q.1 - p.1) + (q.2 - p.2) = (q.1 + q.2) - (p.1 + p.2) := by abel
  have hrad : r / 2 + r / 2 = r := by ring
  rw [mem_ifnsBall_iff, ← hvec, ← hrad]
  exact ⟨hpair.1 hq.1.1 hq.2.1, hpair.2 hq.1.2 hq.2.2⟩

/-- Scalar multiplication `ℝ × X → X` is jointly continuous under `ifnsTopology μ ν`. -/
theorem continuousSMul_ifnsTopology (h : IsIntuitionisticFuzzyNorm μ ν T S) :
    @ContinuousSMul ℝ X _ inferInstance (ifnsTopology μ ν) := by
  let _ : TopologicalSpace X := ifnsTopology μ ν
  refine ⟨continuous_iff_continuousAt.mpr fun p U hU ↦ ?_⟩
  rcases (mem_nhds_ifnsTopology_iff h).mp hU with ⟨r, hr, lam, hlam, hsub⟩
  rcases h.triangle_lt hlam with ⟨s, hs, htri⟩
  have hr2 : 0 < r / 2 := half_pos hr
  have h1s : 1 - s < (1 : ℝ) := by linarith [hs.1]
  have hev_mu : ∀ᶠ t in Filter.atTop, 1 - s < μ p.2 t :=
    h.mu_tendsto_atTop p.2 (IsOpen.mem_nhds isOpen_Ioi h1s)
  have hev_nu : ∀ᶠ t in Filter.atTop, ν p.2 t < s :=
    h.nu_tendsto_atTop p.2 (IsOpen.mem_nhds isOpen_Iio hs.1)
  rcases Filter.eventually_atTop.mp (hev_mu.and hev_nu) with ⟨R₀, hR₀⟩
  set R : ℝ := max 1 R₀
  have hR_pos : 0 < R := lt_of_lt_of_le one_pos (le_max_left _ _)
  set δ : ℝ := min 1 ((r / 2) / R)
  have hδ_pos : 0 < δ := lt_min one_pos (div_pos hr2 hR_pos)
  set r' : ℝ := (r / 2) / (|p.1| + 1)
  have hr'_pos : 0 < r' := div_pos hr2 (by positivity)
  have hmem1 : Metric.ball p.1 δ ∈ 𝓝 p.1 := Metric.ball_mem_nhds p.1 hδ_pos
  have hmem2 : ifnsBall μ ν p.2 s r' ∈ 𝓝 p.2 :=
    (mem_nhds_ifnsTopology_iff h).mpr ⟨r', hr'_pos, s, hs, Set.Subset.rfl⟩
  have hprod : Metric.ball p.1 δ ×ˢ ifnsBall μ ν p.2 s r' ∈ 𝓝 p := by
    rw [nhds_prod_eq]
    exact Filter.prod_mem_prod hmem1 hmem2
  rw [Filter.mem_map]
  refine Filter.mem_of_superset hprod fun q hq ↦ hsub ?_
  have hdist : |q.1 - p.1| < δ := by simpa [Metric.mem_ball, Real.dist_eq] using hq.1
  have hq1_bound : |q.1| < |p.1| + 1 := by
    have h1 : |q.1 - p.1| < 1 := hdist.trans_le (min_le_left _ _)
    calc
      |q.1| = |(q.1 - p.1) + p.1| := by ring_nf
      _ ≤ |q.1 - p.1| + |p.1| := abs_add_le _ _
      _ < 1 + |p.1| := by linarith
      _ = |p.1| + 1 := add_comm _ _
  have hterm1_mu : 1 - s < μ (q.1 • (q.2 - p.2)) (r / 2) := by
    by_cases hq0 : q.1 = 0
    · rw [hq0, zero_smul, h.mu_zero_apply_pos hr2]
      linarith [hs.1]
    · rw [h.mu_smul q.1 hq0 (q.2 - p.2) hr2]
      have hq_abs_pos : 0 < |q.1| := abs_pos.mpr hq0
      have hr'_le : r' ≤ (r / 2) / |q.1| :=
        div_le_div_of_nonneg_left hr2.le hq_abs_pos hq1_bound.le
      exact lt_of_lt_of_le hq.2.1 (h.mu_monotone_pos (q.2 - p.2) hr'_pos hr'_le)
  have hterm1_nu : ν (q.1 • (q.2 - p.2)) (r / 2) < s := by
    by_cases hq0 : q.1 = 0
    · rw [hq0, zero_smul, h.nu_zero_apply_pos hr2]
      exact hs.1
    · rw [h.nu_smul q.1 hq0 (q.2 - p.2) hr2]
      have hq_abs_pos : 0 < |q.1| := abs_pos.mpr hq0
      have hr'_le : r' ≤ (r / 2) / |q.1| :=
        div_le_div_of_nonneg_left hr2.le hq_abs_pos hq1_bound.le
      exact lt_of_le_of_lt (h.nu_antitone_pos (q.2 - p.2) hr'_pos hr'_le) hq.2.2
  have hterm2 : 1 - s < μ ((q.1 - p.1) • p.2) (r / 2) ∧ ν ((q.1 - p.1) • p.2) (r / 2) < s := by
    by_cases hdiff0 : q.1 - p.1 = 0
    · rw [hdiff0, zero_smul, h.mu_zero_apply_pos hr2, h.nu_zero_apply_pos hr2]
      exact ⟨by linarith [hs.1], hs.1⟩
    · rw [h.mu_smul (q.1 - p.1) hdiff0 p.2 hr2, h.nu_smul (q.1 - p.1) hdiff0 p.2 hr2]
      have hdiff_pos : 0 < |q.1 - p.1| := abs_pos.mpr hdiff0
      have hlt_div : |q.1 - p.1| < (r / 2) / R := hdist.trans_le (min_le_right _ _)
      have hR_lt : R < (r / 2) / |q.1 - p.1| := (lt_div_iff₀ hdiff_pos).mpr
        (by simpa [mul_comm] using (lt_div_iff₀ hR_pos).mp hlt_div)
      exact hR₀ _ ((le_max_right 1 R₀).trans hR_lt.le)
  have hpair := htri (q.1 • (q.2 - p.2)) ((q.1 - p.1) • p.2) hr2 hr2
  have hvec : q.1 • (q.2 - p.2) + (q.1 - p.1) • p.2 = q.1 • q.2 - p.1 • p.2 := by
    rw [smul_sub, sub_smul]
    abel
  have hrad : r / 2 + r / 2 = r := by ring
  rw [mem_ifnsBall_iff, ← hvec, ← hrad]
  exact ⟨hpair.1 hterm1_mu hterm2.1, hpair.2 hterm1_nu hterm2.2⟩

/-- Filter convergence in `ifnsTopology μ ν` is equivalent to `μ (u n - ξ) t → 1` and
`ν (u n - ξ) t → 0` for all `t > 0`. -/
theorem tendsto_ifnsTopology_iff (h : IsIntuitionisticFuzzyNorm μ ν T S)
    {α : Type*} {F : Filter α} {u : α → X} {ξ : X} :
    Filter.Tendsto u F (@nhds X (ifnsTopology μ ν) ξ) ↔
      (∀ t > 0, Filter.Tendsto (fun n ↦ μ (u n - ξ) t) F (𝓝 1)) ∧
      (∀ t > 0, Filter.Tendsto (fun n ↦ ν (u n - ξ) t) F (𝓝 0)) := by
  refine ⟨fun hu ↦ ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩, fun ⟨hmu, hnu⟩ U hU ↦ ?_⟩
  · rw [Metric.tendsto_nhds]
    intro ε hε
    set lam : ℝ := min (ε / 2) (1 / 2)
    have hlam : lam ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨lt_min (half_pos hε) (by norm_num),
        lt_of_le_of_lt (min_le_right _ _) (by norm_num)⟩
    have hball_mem : ifnsBall μ ν ξ lam t ∈ @nhds X (ifnsTopology μ ν) ξ :=
      (mem_nhds_ifnsTopology_iff h).mpr ⟨t, ht, lam, hlam, Set.Subset.rfl⟩
    refine Filter.Eventually.mono (hu hball_mem) fun n hn ↦ ?_
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (h.mu_le_one (u n - ξ) ht))]
    have h1 : 1 - μ (u n - ξ) t < lam := by linarith [hn.1]
    exact h1.trans_le ((min_le_left _ _).trans_lt (half_lt_self hε) |>.le)
  · rw [Metric.tendsto_nhds]
    intro ε hε
    set lam : ℝ := min (ε / 2) (1 / 2)
    have hlam : lam ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨lt_min (half_pos hε) (by norm_num),
        lt_of_le_of_lt (min_le_right _ _) (by norm_num)⟩
    have hball_mem : ifnsBall μ ν ξ lam t ∈ @nhds X (ifnsTopology μ ν) ξ :=
      (mem_nhds_ifnsTopology_iff h).mpr ⟨t, ht, lam, hlam, Set.Subset.rfl⟩
    refine Filter.Eventually.mono (hu hball_mem) fun n hn ↦ ?_
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (h.nu_nonneg (u n - ξ) ht)]
    exact hn.2.trans_le ((min_le_left _ _).trans_lt (half_lt_self hε) |>.le)
  · rcases (mem_nhds_ifnsTopology_iff h).mp hU with ⟨r, hr, lam, hlam, hsub⟩
    have h1 : 1 - lam < (1 : ℝ) := by linarith [hlam.1]
    have hev_mu : ∀ᶠ n in F, 1 - lam < μ (u n - ξ) r :=
      (hmu r hr) (IsOpen.mem_nhds isOpen_Ioi h1)
    have hev_nu : ∀ᶠ n in F, ν (u n - ξ) r < lam :=
      (hnu r hr) (IsOpen.mem_nhds isOpen_Iio hlam.1)
    exact (hev_mu.and hev_nu).mono fun _ hn ↦ hsub hn

/-- Closed sets in `ifnsTopology μ ν` are characterized by double-sequence limits along
`Filter.atTop ×ˢ Filter.atTop`. -/
theorem isClosed_iff_doubleSeq_tendsto_ifns (h : IsIntuitionisticFuzzyNorm μ ν T S) {S : Set X} :
    @IsClosed X (ifnsTopology μ ν) S ↔
      ∀ (y : ℕ → ℕ → X) (β : X), (∀ m n, y m n ∈ S) →
        Filter.Tendsto (Function.uncurry y) (Filter.atTop ×ˢ Filter.atTop)
          (@nhds X (ifnsTopology μ ν) β) → β ∈ S := by
  let _ : TopologicalSpace X := ifnsTopology μ ν
  have hfc : FirstCountableTopology X := firstCountableTopology_ifnsTopology h
  refine ⟨fun hS y β hy hlim ↦ ?_, fun hseq ↦ ?_⟩
  · exact hS.mem_of_tendsto hlim (Filter.Eventually.of_forall fun p ↦ hy p.1 p.2)
  · rw [← closure_subset_iff_isClosed]
    intro β hβ
    rcases mem_closure_iff_seq_limit.mp hβ with ⟨x, hxS, hxlim⟩
    refine hseq (fun m _ ↦ x m) β (fun m _ ↦ hxS m) ?_
    exact hxlim.comp Filter.tendsto_fst

end TopologyProperties

/-- The intuitionistic fuzzy norm topology induced by `(normProbNorm X, normFuzzyNonmem X)`
coincides with the norm topology of `X`. -/
theorem ifnsTopology_normProbNorm_eq (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] :
    ifnsTopology (normProbNorm X) (normFuzzyNonmem X) = (inferInstance : TopologicalSpace X) := by
  rw [← pnsTopology_normProbNorm_eq X]
  refine TopologicalSpace.ext_nhds fun x ↦ Filter.ext fun U ↦ ?_
  rw [mem_nhds_ifnsTopology_iff (instIsIntuitionisticFuzzyNormProductLukasiewicz X),
    mem_nhds_pnsTopology_iff (instIsProbabilisticNormNormProbNormGodel X)]
  refine ⟨?_, ?_⟩
  · rintro ⟨r, hr, lam, hlam, hsub⟩
    rw [ifnsBall_normProbNorm_eq_pnsBall x hr hlam.2] at hsub
    exact ⟨r, hr, lam, hlam, hsub⟩
  · rintro ⟨r, hr, lam, hlam, hsub⟩
    refine ⟨r, hr, lam, hlam, ?_⟩
    rwa [ifnsBall_normProbNorm_eq_pnsBall x hr hlam.2]

end PaperLib.ProbabilisticNorm
