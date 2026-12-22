module

public import PaperLib.Order.Lattice.ResiduatedTriangularNorm

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Continuous Triangular Norms and Foundations of Probabilistic Normed Spaces

This module develops the unified topological, order-theoretic, and algebraic calculus of continuous
triangular norms on $[0, 1]$ together with the foundational infrastructure for probabilistic normed
spaces in the sense of Šerstnev and Alsina–Schweizer–Sklar:

1. **Continuous triangular norm calculus** (`PaperLib.TNorm.IsContinuous`): joint and uniform
   continuity on $[0, 1]^2$, continuity classifications for the canonical Gödel, product,
   Łukasiewicz, nilpotent minimum, and drastic t-norms, uniform neighborhood control near $1$, the
   residuation adjunction, divisibility and prelinearity, arbitrary supremum and nonempty infimum
   distributivity, iterated t-norm powers (`PaperLib.TNorm.pow`) and finite tail products
   (`PaperLib.TNorm.tProd`), existence of slow-decaying sequences approaching $1$ with uniformly
   bounded products, and the Gödel characterization $T^2(a) = T^3(a) \implies T = T_{\mathrm{G}}$.
2. **Distance distribution functions** (`PaperLib.ProbabilisticNorm.IsProbDistFun` and
   `PaperLib.ProbabilisticNorm.ProbDistFun`): monotone, left-continuous functions `ℝ → ℝ` tending
   to `0` at `-∞` and `1` at `+∞`, with range `[0, 1]`, `unitInterval`-valued projections,
   `sInf`/`sSup` characterizations, and positive/negative witnesses.
3. **Probabilistic normed spaces** (`PaperLib.ProbabilisticNorm.IsProbabilisticNorm`): Šerstnev's
   axiomatic class `IsProbabilisticNorm ϑ T` on a real vector space, elementary calculus
   (nonnegativity, parity, symmetry of differences, nondegeneracy, triangle inequalities, and
   monotonicity in the t-norm), and impossibility witnesses for discontinuous t-norms and
   constant-zero functionals.

## Main declarations

- `PaperLib.TNorm.IsContinuous`, `PaperLib.TNorm.isContinuous_iff`,
  `PaperLib.TNorm.isContinuous_godel`, `PaperLib.TNorm.isContinuous_product`,
  `PaperLib.TNorm.isContinuous_lukasiewicz`, `PaperLib.TNorm.not_isContinuous_nilpotentMin`,
  `PaperLib.TNorm.not_isContinuous_drastic`, `PaperLib.TNorm.product_ne_godel`,
  `PaperLib.TNorm.IsContinuous.uniformContinuous`,
  `PaperLib.TNorm.IsContinuous.exists_delta_sub_lt`,
  `PaperLib.TNorm.IsContinuous.exists_unitInterval_lt_mul_right`,
  `PaperLib.TNorm.IsContinuous.exists_Ioo_lt_one_sub`,
  `PaperLib.TNorm.IsContinuous.exists_unitInterval_lt_self`.
- `PaperLib.TNorm.IsContinuous.isResiduated`, `PaperLib.TNorm.IsContinuous.le_resid_iff`,
  `PaperLib.TNorm.IsContinuous.min_eq_mul_resid`, `PaperLib.TNorm.IsContinuous.resid_max_resid`,
  `PaperLib.TNorm.IsContinuous.resid_resid_eq_mul_resid`,
  `PaperLib.TNorm.IsContinuous.resid_comm`, `PaperLib.TNorm.IsContinuous.resid_trans`,
  `PaperLib.TNorm.IsContinuous.mul_sSup`, `PaperLib.TNorm.IsContinuous.mul_iSup`,
  `PaperLib.TNorm.IsContinuous.iSup_mul`, `PaperLib.TNorm.IsContinuous.resid_iInf`,
  `PaperLib.TNorm.IsContinuous.iSup_resid`, `PaperLib.TNorm.IsContinuous.mul_iInf_nonempty`,
  `PaperLib.TNorm.IsContinuous.iInf_mul_nonempty`, `PaperLib.TNorm.IsContinuous.iInf_mul_iInf`.
- `PaperLib.TNorm.pow`, `PaperLib.TNorm.continuous_pow`, `PaperLib.TNorm.tProd`,
  `PaperLib.TNorm.IsContinuous.tendsto_mul`, `PaperLib.TNorm.IsContinuous.exists_pow_two_gt`,
  `PaperLib.TNorm.IsContinuous.exists_mul_gt_of_lt`,
  `PaperLib.TNorm.IsContinuous.exists_pow_sequence`,
  `PaperLib.TNorm.IsContinuous.eq_godel_of_pow_two_eq_pow_three`.
- `PaperLib.ProbabilisticNorm.IsProbDistFun`, `PaperLib.ProbabilisticNorm.isProbDistFun_iff`,
  `PaperLib.ProbabilisticNorm.IsProbDistFun.unitVal`,
  `PaperLib.ProbabilisticNorm.IsProbDistFun.coe_unitVal`,
  `PaperLib.ProbabilisticNorm.isProbDistFun_iff_sInf_sSup`,
  `PaperLib.ProbabilisticNorm.ProbDistFun`, `PaperLib.ProbabilisticNorm.exists_isProbDistFun`,
  `PaperLib.ProbabilisticNorm.exists_not_isProbDistFun`.
- `PaperLib.ProbabilisticNorm.IsProbabilisticNorm`,
  `PaperLib.ProbabilisticNorm.isProbabilisticNorm_iff`,
  `PaperLib.ProbabilisticNorm.IsProbabilisticNorm.triangle_lt`,
  `PaperLib.ProbabilisticNorm.IsProbabilisticNorm.mono_tNorm`,
  `PaperLib.ProbabilisticNorm.not_isProbabilisticNorm_drastic`,
  `PaperLib.ProbabilisticNorm.not_isProbabilisticNorm_const_zero`.

## References

* Rahul Mondal, Nesar Hossain, *Rough Statistical Convergence of Double Sequences in
  Probabilistic Normed Spaces*, arXiv:2302.11142 (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter Topology unitInterval

namespace PaperLib.TNorm

open _root_.TNorm

/-! ### Continuous Triangular Norms -/

section Continuity

/-- A triangular norm $T$ on $[0, 1]$ is continuous if $(x, y) \mapsto T(x, y)$ is jointly
continuous on $[0, 1] \times [0, 1]$. -/
@[expose] def IsContinuous (T : TNorm) : Prop :=
  Continuous (fun p : unitInterval × unitInterval ↦ T p.1 p.2)

/-- Definitional characterization of `PaperLib.TNorm.IsContinuous`. -/
@[grind =]
lemma isContinuous_iff {T : TNorm} :
    IsContinuous T ↔ Continuous (fun p : unitInterval × unitInterval ↦ T p.1 p.2) :=
  Iff.rfl

/-- The Gödel (minimum) t-norm $T_{\mathrm{G}}$ is continuous on $[0, 1]^2$. -/
lemma isContinuous_godel : IsContinuous godel :=
  continuous_godel

/-- The product t-norm $T_{\mathrm{P}}$ is continuous on $[0, 1]^2$. -/
lemma isContinuous_product : IsContinuous product :=
  continuous_product

/-- The Łukasiewicz t-norm $T_{\mathrm{L}}$ is continuous on $[0, 1]^2$. -/
lemma isContinuous_lukasiewicz : IsContinuous lukasiewicz :=
  continuous_lukasiewicz

/-- Every continuous t-norm is uniformly continuous on the compact square $[0, 1]^2$. -/
lemma IsContinuous.uniformContinuous {T : TNorm} (hT : IsContinuous T) :
    UniformContinuous (fun p : unitInterval × unitInterval ↦ T p.1 p.2) :=
  CompactSpace.uniformContinuous_of_continuous hT

/-- Real-valued uniform $\varepsilon$-$\delta$ modulus in the second argument for a continuous
t-norm $T$. -/
theorem IsContinuous.exists_delta_sub_lt {T : TNorm} (hT : IsContinuous T) {ε : ℝ}
    (hε : 0 < ε) : ∃ δ > 0, ∀ p q q' : unitInterval,
      |(q : ℝ) - (q' : ℝ)| < δ → |(T p q : ℝ) - (T p q' : ℝ)| < ε := by
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuous_iff.mp hT.uniformContinuous ε hε
  refine ⟨δ, hδ, fun p q q' hqq' ↦ ?_⟩
  have hdist : dist (p, q) (p, q') < δ := by
    rw [Prod.dist_eq, max_lt_iff]
    exact ⟨by simpa only [dist_self] using hδ, by simpa only [Subtype.dist_eq, Real.dist_eq]⟩
  simpa only [Subtype.dist_eq, Real.dist_eq] using h hdist


/-- Continuity of $T$ at $(a, 1)$ yields, for every $c < a$, a nontrivial element $u \in (0, 1)$
satisfying $c < T(a, u)$. -/
theorem IsContinuous.exists_unitInterval_lt_mul_right {T : TNorm} (hT : IsContinuous T)
    (a : unitInterval) {c : ℝ} (hc : c < (a : ℝ)) :
    ∃ u : unitInterval, 0 < u ∧ u < 1 ∧ c < (T a u : ℝ) := by
  let g : unitInterval → ℝ := fun u ↦ (T a u : ℝ)
  have hg : Continuous g :=
    continuous_subtypeVal.comp (hT.comp (continuous_const.prodMk continuous_id))
  have hg1 : g 1 = (a : ℝ) := by simp [g]
  have hnhds : g ⁻¹' Set.Ioi c ∈ 𝓝 (1 : unitInterval) :=
    hg.continuousAt.preimage_mem_nhds (by simpa [hg1] using IsOpen.mem_nhds isOpen_Ioi hc)
  rcases Metric.mem_nhds_iff.mp hnhds with ⟨δ, hδ, hball⟩
  set ε : ℝ := min (δ / 2) (1 / 2)
  have hε_pos : 0 < ε := lt_min (half_pos hδ) (by norm_num)
  have hε_le_half : ε ≤ 1 / 2 := min_le_right _ _
  have hε_lt_δ : ε < δ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)
  let u : unitInterval := ⟨1 - ε, by linarith, by linarith⟩
  have hu_pos : 0 < u := by
    rw [← Subtype.coe_lt_coe, Set.Icc.coe_zero]
    change 0 < 1 - ε
    linarith
  have hu_lt_one : u < 1 := by
    rw [← Subtype.coe_lt_coe, Set.Icc.coe_one]
    change 1 - ε < 1
    linarith
  have hu_dist : dist u (1 : unitInterval) < δ := by
    change |(1 - ε) - 1| < δ
    simpa [abs_of_pos hε_pos] using hε_lt_δ
  exact ⟨u, hu_pos, hu_lt_one, hball hu_dist⟩

/-- Continuity of $T$ at $(1, 1)$ yields, for every $\lambda \in (0, 1)$, a threshold
$s \in (0, 1)$ such that $1 - s < x$ and $1 - s < y$ imply $1 - \lambda < T(x, y)$. -/
theorem IsContinuous.exists_Ioo_lt_one_sub {T : TNorm} (hT : IsContinuous T)
    {lam : ℝ} (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ s ∈ Set.Ioo (0 : ℝ) 1,
      ∀ x y : unitInterval, 1 - s < (x : ℝ) → 1 - s < (y : ℝ) → 1 - lam < (T x y : ℝ) := by
  let f : unitInterval × unitInterval → ℝ := fun p ↦ (T p.1 p.2 : ℝ)
  have hf : Continuous f := continuous_subtypeVal.comp hT
  have hf1 : f (1, 1) = 1 := by simp [f]
  have hlt1 : 1 - lam < f (1, 1) := by
    rw [hf1]
    linarith [hlam.1]
  have hnhds : f ⁻¹' Set.Ioi (1 - lam) ∈ 𝓝 ((1 : unitInterval), (1 : unitInterval)) :=
    hf.continuousAt.preimage_mem_nhds (IsOpen.mem_nhds isOpen_Ioi hlt1)
  rw [nhds_prod_eq] at hnhds
  rcases Filter.mem_prod_iff.mp hnhds with ⟨U, hU, V, hV, hUV⟩
  rcases Metric.mem_nhds_iff.mp (Filter.inter_mem hU hV) with ⟨δ, hδ, hball⟩
  set s : ℝ := min (δ / 2) (1 / 2)
  have hs_pos : 0 < s := lt_min (half_pos hδ) (by norm_num)
  have hs_lt_one : s < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hs_lt_δ : s < δ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)
  refine ⟨s, ⟨hs_pos, hs_lt_one⟩, fun x y hx hy ↦ ?_⟩
  have hx_ball : x ∈ Metric.ball (1 : unitInterval) δ := by
    rw [Metric.mem_ball]
    change |(x : ℝ) - 1| < δ
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr x.property.2)]
    linarith
  have hy_ball : y ∈ Metric.ball (1 : unitInterval) δ := by
    rw [Metric.mem_ball]
    change |(y : ℝ) - 1| < δ
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr y.property.2)]
    linarith
  exact hUV (Set.mk_mem_prod (hball hx_ball).1 (hball hy_ball).2)

/-- Continuity of $T$ at $(1, 1)$ yields, for every $\lambda \in (0, 1)$, an element
$u \in (0, 1)$ satisfying $1 - \lambda < T(u, u)$. -/
theorem IsContinuous.exists_unitInterval_lt_self {T : TNorm} (hT : IsContinuous T)
    {lam : ℝ} (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ u : unitInterval, 0 < u ∧ u < 1 ∧ 1 - lam < (T u u : ℝ) := by
  rcases hT.exists_Ioo_lt_one_sub hlam with ⟨s, hs, hbound⟩
  have hs_half_pos : 0 < 1 - s / 2 := by linarith [hs.1, hs.2]
  have hs_half_lt : 1 - s / 2 < 1 := by linarith [hs.1]
  let u : unitInterval := ⟨1 - s / 2, hs_half_pos.le, hs_half_lt.le⟩
  have hu_pos : 0 < u := by
    rw [← Subtype.coe_lt_coe, Set.Icc.coe_zero]
    exact hs_half_pos
  have hu_lt_one : u < 1 := by
    rw [← Subtype.coe_lt_coe, Set.Icc.coe_one]
    exact hs_half_lt
  have hsu : 1 - s < (u : ℝ) := by
    change 1 - s < 1 - s / 2
    linarith [hs.1]
  exact ⟨u, hu_pos, hu_lt_one, hbound u u hsu hsu⟩


end Continuity

section Residuation

/-- Every continuous t-norm $T$ is residuated. -/
lemma IsContinuous.isResiduated {T : TNorm} (hT : IsContinuous T) : T.IsResiduated :=
  T.isResiduated_of_continuous hT

/-- Galois adjunction for a continuous t-norm $T$:
$z \le R_T(x, y) \iff T(z, x) \le y$ for all $x, y, z \in [0, 1]$. -/
lemma IsContinuous.le_resid_iff {T : TNorm} (hT : IsContinuous T) (x y z : unitInterval) :
    z ≤ T.resid x y ↔ T z x ≤ y := hT.isResiduated x y z

/-- Modus ponens bound $T(R_T(x, y), x) \le y$ for a continuous t-norm $T$. -/
lemma IsContinuous.resid_mul_le {T : TNorm} (hT : IsContinuous T) (x y : unitInterval) :
    T (T.resid x y) x ≤ y := hT.isResiduated.resid_mul_le x y

/-- Commuted modus ponens bound $T(x, R_T(x, y)) \le y$ for a continuous t-norm $T$. -/
lemma IsContinuous.mul_resid_le {T : TNorm} (hT : IsContinuous T) (x y : unitInterval) :
    T x (T.resid x y) ≤ y := hT.isResiduated.mul_resid_le x y

/-- Order characterization via residuum for a continuous t-norm $T$:
$x \le y \iff R_T(x, y) = 1$. -/
lemma IsContinuous.le_iff_resid_eq_one {T : TNorm} (hT : IsContinuous T) {x y : unitInterval} :
    x ≤ y ↔ T.resid x y = 1 := hT.isResiduated.le_iff_resid_eq_one

/-- Reflexivity of residuation for a continuous t-norm $T$: $R_T(x, x) = 1$. -/
lemma IsContinuous.resid_self {T : TNorm} (hT : IsContinuous T) (x : unitInterval) :
    T.resid x x = 1 := hT.isResiduated.resid_self x

/-- Left unit law for residuation of a continuous t-norm $T$: $R_T(1, y) = y$. -/
lemma IsContinuous.one_resid {T : TNorm} (hT : IsContinuous T) (y : unitInterval) :
    T.resid 1 y = y := hT.isResiduated.one_resid y

/-- Divisibility law for a continuous t-norm $T$: $\min(x, y) = T(x, R_T(x, y))$. -/
theorem IsContinuous.min_eq_mul_resid {T : TNorm} (hT : IsContinuous T) (x y : unitInterval) :
    min x y = T x (T.resid x y) := T.min_eq_mul_resid hT x y

/-- Prelinearity law for a continuous t-norm $T$: $\max(R_T(x, y), R_T(y, x)) = 1$. -/
theorem IsContinuous.resid_max_resid {T : TNorm} (hT : IsContinuous T) (x y : unitInterval) :
    max (T.resid x y) (T.resid y x) = 1 := hT.isResiduated.resid_max_resid x y

/-- Currying law for a continuous t-norm $T$: $R_T(x, R_T(y, z)) = R_T(T(x, y), z)$. -/
theorem IsContinuous.resid_resid_eq_mul_resid {T : TNorm} (hT : IsContinuous T)
    (x y z : unitInterval) : T.resid x (T.resid y z) = T.resid (T x y) z :=
  hT.isResiduated.resid_resid_eq_mul_resid x y z

/-- Exchange of antecedents for a continuous t-norm $T$:
$R_T(x, R_T(y, z)) = R_T(y, R_T(x, z))$. -/
theorem IsContinuous.resid_comm {T : TNorm} (hT : IsContinuous T) (x y z : unitInterval) :
    T.resid x (T.resid y z) = T.resid y (T.resid x z) := hT.isResiduated.resid_comm x y z

/-- Transitivity of residuation for a continuous t-norm $T$:
$T(R_T(x, y), R_T(y, z)) \le R_T(x, z)$. -/
theorem IsContinuous.resid_trans {T : TNorm} (hT : IsContinuous T) (x y z : unitInterval) :
    T (T.resid x y) (T.resid y z) ≤ T.resid x z := by
  rw [hT.le_resid_iff, T.assoc, T.comm (T.resid y z) x, ← T.assoc]
  exact (T.mono (hT.resid_mul_le x y) le_rfl).trans (hT.mul_resid_le y z)

/-- Monotonicity of $R_T(x, y)$ in the consequent $y$ for a continuous t-norm $T$. -/
lemma IsContinuous.resid_mono_right {T : TNorm} (hT : IsContinuous T) (x : unitInterval)
    {y₁ y₂ : unitInterval} (hy : y₁ ≤ y₂) : T.resid x y₁ ≤ T.resid x y₂ :=
  (hT.le_resid_iff x y₂ _).mpr ((hT.resid_mul_le x y₁).trans hy)

/-- Antitonicity of $R_T(x, y)$ in the antecedent $x$ for a continuous t-norm $T$. -/
lemma IsContinuous.resid_antitone_left {T : TNorm} (hT : IsContinuous T) {x₁ x₂ : unitInterval}
    (hx : x₁ ≤ x₂) (y : unitInterval) : T.resid x₂ y ≤ T.resid x₁ y :=
  (hT.le_resid_iff x₁ y _).mpr ((T.mono le_rfl hx).trans (hT.resid_mul_le x₂ y))

/-- Zero antecedent law for residuation of a continuous t-norm $T$: $R_T(0, y) = 1$. -/
lemma IsContinuous.zero_resid {T : TNorm} (hT : IsContinuous T) (y : unitInterval) :
    T.resid 0 y = 1 := hT.le_iff_resid_eq_one.mp nonneg'

/-- Unit consequent law for residuation of a continuous t-norm $T$: $R_T(x, 1) = 1$. -/
lemma IsContinuous.resid_one {T : TNorm} (hT : IsContinuous T) (x : unitInterval) :
    T.resid x 1 = 1 := hT.le_iff_resid_eq_one.mp le_one'

end Residuation

section SupInfDistributivity

/-- Arbitrary supremum distributivity in the second argument for a continuous t-norm $T$:
$T(a, \sup S) = \sup \{T(a, b) \mid b \in S\}$. -/
theorem IsContinuous.mul_sSup {T : TNorm} (hT : IsContinuous T) (a : unitInterval)
    (s : Set unitInterval) : T a (sSup s) = sSup ((fun b ↦ T a b) '' s) := by
  refine le_antisymm ?_ (sSup_le ?_)
  · rw [T.comm, ← hT.le_resid_iff]
    refine sSup_le fun b hb ↦ ?_
    rw [hT.le_resid_iff, T.comm]
    exact le_sSup ⟨b, hb, rfl⟩
  · rintro _ ⟨b, hb, rfl⟩
    exact T.mono le_rfl (le_sSup hb)

/-- Indexed supremum distributivity in the second argument for a continuous t-norm $T$:
$T(a, \bigvee_i f(i)) = \bigvee_i T(a, f(i))$. -/
theorem IsContinuous.mul_iSup {T : TNorm} (hT : IsContinuous T) {ι : Sort*} (a : unitInterval)
    (f : ι → unitInterval) : T a (⨆ i, f i) = ⨆ i, T a (f i) := by
  simp only [iSup, hT.mul_sSup, ← Set.range_comp]; rfl

/-- Indexed supremum distributivity in the first argument for a continuous t-norm $T$:
$T(\bigvee_i f(i), b) = \bigvee_i T(f(i), b)$. -/
theorem IsContinuous.iSup_mul {T : TNorm} (hT : IsContinuous T) {ι : Sort*}
    (f : ι → unitInterval) (b : unitInterval) : T (⨆ i, f i) b = ⨆ i, T (f i) b := by
  simp only [T.comm _ b, hT.mul_iSup]

/-- Residuation preserves arbitrary infima in the consequent for a continuous t-norm $T$:
$R_T(a, \bigwedge_i f(i)) = \bigwedge_i R_T(a, f(i))$. -/
theorem IsContinuous.resid_iInf {T : TNorm} (hT : IsContinuous T) {ι : Sort*} (a : unitInterval)
    (f : ι → unitInterval) : T.resid a (⨅ i, f i) = ⨅ i, T.resid a (f i) := by
  refine le_antisymm (le_iInf fun i ↦ hT.resid_mono_right a (iInf_le f i)) ?_
  rw [hT.le_resid_iff]
  exact le_iInf fun i ↦ (hT.le_resid_iff a (f i) _).mp (iInf_le _ i)

/-- Residuation turns arbitrary suprema in the antecedent into infima for a continuous t-norm $T$:
$R_T(\bigvee_i f(i), b) = \bigwedge_i R_T(f(i), b)$. -/
theorem IsContinuous.iSup_resid {T : TNorm} (hT : IsContinuous T) {ι : Sort*}
    (f : ι → unitInterval) (b : unitInterval) :
    T.resid (⨆ i, f i) b = ⨅ i, T.resid (f i) b := by
  refine le_antisymm (le_iInf fun i ↦ hT.resid_antitone_left (le_iSup f i) b) ?_
  rw [hT.le_resid_iff, hT.mul_iSup]
  refine iSup_le fun i ↦ ?_
  rw [← hT.le_resid_iff]
  exact iInf_le _ i


/-- Nonempty infimum distributivity in the second argument for a continuous t-norm $T$. -/
theorem IsContinuous.mul_iInf_nonempty {T : TNorm} (hT : IsContinuous T) {ι : Sort*} [Nonempty ι]
    (a : unitInterval) (f : ι → unitInterval) :
    T a (⨅ i : ι, f i) = ⨅ i : ι, T a (f i) := by
  refine le_antisymm (le_iInf fun i ↦ T.mono le_rfl (iInf_le f i)) ?_; by_contra hnot
  set b := ⨅ i : ι, f i; have hlt : T a b < ⨅ i : ι, T a (f i) := lt_of_not_ge hnot
  by_cases hb1 : b = 1
  · obtain ⟨i₀⟩ := ‹Nonempty ι›
    have hfi : f i₀ = 1 := le_antisymm le_one' (hb1 ▸ iInf_le f i₀)
    exact absurd (hlt.trans_le ((iInf_le (fun i ↦ T a (f i)) i₀).trans (by rw [hfi, hb1])))
      (lt_irrefl _)
  · obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp
      (IsOpen.mem_nhds (isOpen_Iio.preimage (hT.comp (continuous_const.prodMk continuous_id))) hlt)
    let η : ℝ := min ((1 - (b : ℝ)) / 2) (δ / 2)
    have hη : 0 < η := lt_min
      (half_pos (sub_pos.mpr (lt_of_le_of_ne le_one' (Subtype.coe_ne_coe.mpr hb1)))) (half_pos hδ)
    let q : unitInterval := ⟨(b : ℝ) + η, by linarith [b.property.1],
      by linarith [b.property.2, min_le_left ((1 - (b : ℝ)) / 2) (δ / 2)]⟩
    have hq_mem : q ∈ Metric.ball b δ := by
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq,
        show (q : ℝ) - b = η by dsimp [q]; ring, abs_of_pos hη]
      exact (min_le_right _ _).trans_lt (half_lt_self hδ)
    obtain ⟨i, hi⟩ : ∃ i : ι, f i < q := by
      by_contra hall; push Not at hall
      exact absurd ((Subtype.coe_lt_coe.mp (by dsimp [q]; linarith) : b < q).trans_le
        (le_iInf hall)) (lt_irrefl b)
    exact absurd
      ((hball hq_mem).trans_le ((iInf_le (fun j ↦ T a (f j)) i).trans (T.mono le_rfl hi.le)))
      (lt_irrefl _)

/-- Nonempty infimum distributivity in the first argument for a continuous t-norm $T$. -/
theorem IsContinuous.iInf_mul_nonempty {T : TNorm} (hT : IsContinuous T) {ι : Sort*} [Nonempty ι]
    (f : ι → unitInterval) (b : unitInterval) :
    T (⨅ i : ι, f i) b = ⨅ i : ι, T (f i) b := by
  simp only [T.comm _ b, hT.mul_iInf_nonempty]

/-- Joint nonempty infimum distributivity in both arguments for a continuous t-norm $T$. -/
theorem IsContinuous.iInf_mul_iInf {T : TNorm} (hT : IsContinuous T) {ι κ : Sort*} [Nonempty ι]
    [Nonempty κ] (f : ι → unitInterval) (g : κ → unitInterval) :
    T (⨅ i : ι, f i) (⨅ j : κ, g j) = ⨅ i : ι, ⨅ j : κ, T (f i) (g j) := by
  rw [hT.iInf_mul_nonempty]; exact iInf_congr fun i ↦ hT.mul_iInf_nonempty (f i) g

end SupInfDistributivity

section Powers

/-- Iterated t-norm power $T^n(a)$ defined by $T^0(a) = 1$ and $T^{n+1}(a) = T(a, T^n(a))$. -/
@[expose] def pow (T : TNorm) (a : unitInterval) : ℕ → unitInterval
  | 0 => 1
  | n + 1 => T a (pow T a n)

/-- Zeroth t-norm power is $1$: $T^0(a) = 1$. -/
@[simp, grind =]
lemma pow_zero (T : TNorm) (a : unitInterval) : pow T a 0 = 1 := rfl

/-- Successor recurrence for t-norm powers: $T^{n+1}(a) = T(a, T^n(a))$. -/
@[simp, grind =]
lemma pow_succ (T : TNorm) (a : unitInterval) (n : ℕ) : pow T a (n + 1) = T a (pow T a n) := rfl

/-- First t-norm power is $a$: $T^1(a) = a$. -/
lemma pow_one (T : TNorm) (a : unitInterval) : pow T a 1 = a := by
  rw [pow_succ, pow_zero, T.one_right]

/-- Second t-norm power is $T(a, a)$: $T^2(a) = T(a, a)$. -/
lemma pow_two (T : TNorm) (a : unitInterval) : pow T a 2 = T a a := by
  rw [pow_succ, pow_one]

/-- Multiplicative law for t-norm powers: $T^{m+n}(a) = T(T^m(a), T^n(a))$. -/
lemma pow_add (T : TNorm) (a : unitInterval) (m n : ℕ) :
    pow T a (m + n) = T (pow T a m) (pow T a n) := by
  induction m with
  | zero => rw [Nat.zero_add, pow_zero, T.one_left]
  | succ m ih => rw [Nat.succ_add, pow_succ, ih, pow_succ, T.assoc]

/-- Monotonicity of t-norm powers in the base: $a \le b \implies T^n(a) \le T^n(b)$. -/
lemma pow_mono (T : TNorm) {a b : unitInterval} (hab : a ≤ b) (n : ℕ) :
    pow T a n ≤ pow T b n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact T.mono hab ih

/-- Every positive t-norm power is bounded above by its base: $T^n(a) \le a$ for $n \ge 1$. -/
lemma pow_le_self (T : TNorm) (a : unitInterval) {n : ℕ} (hn : 1 ≤ n) : pow T a n ≤ a := by
  rcases Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hn) with ⟨k, rfl⟩
  exact T.le_left a (pow T a k)

/-- Continuity of the $n$-th power map $a \mapsto T^n(a)$ for any continuous t-norm $T$. -/
@[continuity, fun_prop]
lemma continuous_pow {T : TNorm} (hT : IsContinuous T) (n : ℕ) :
    Continuous (fun a : unitInterval ↦ pow T a n) := by
  induction n with
  | zero => simpa only [pow_zero] using continuous_const
  | succ n ih =>
    change Continuous (fun a ↦ T a (pow T a n))
    exact hT.comp (continuous_id.prodMk ih)

end Powers

section ContinuityLimits

/-- Limit preservation under a continuous t-norm $T$: if $f \to a$ and $g \to b$ along a filter
$l$, then $T(f, g) \to T(a, b)$ along $l$. -/
lemma IsContinuous.tendsto_mul {T : TNorm} (hT : IsContinuous T) {α : Type*} {l : Filter α}
    {f g : α → unitInterval} {a b : unitInterval}
    (hf : Tendsto f l (𝓝 a)) (hg : Tendsto g l (𝓝 b)) :
    Tendsto (fun i ↦ T (f i) (g i)) l (𝓝 (T a b)) :=
  hT.continuousAt.tendsto.comp (hf.prodMk_nhds hg)

/-- Gap-finding square root lemma for a continuous t-norm $T$: for every $r < 1$, there exists
$s < 1$ with $r < T(s, s)$. -/
theorem IsContinuous.exists_pow_two_gt {T : TNorm} (hT : IsContinuous T) {r : unitInterval}
    (hr : r < 1) : ∃ s : unitInterval, s < 1 ∧ r < T s s := by
  have hcont : Continuous (fun s : unitInterval ↦ T s s) :=
    hT.comp (continuous_id.prodMk continuous_id)
  have hnhds : {s : unitInterval | r < T s s} ∈ 𝓝 (1 : unitInterval) := by
    refine IsOpen.mem_nhds (isOpen_Ioi.preimage hcont) ?_
    simpa only [Set.mem_ofPred_eq, T.one_left] using hr
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hnhds
  let η : ℝ := min (1 / 2) (δ / 2)
  have hη_pos : 0 < η := lt_min (by norm_num) (half_pos hδ)
  have hη_le : η ≤ 1 / 2 := min_le_left _ _
  have hη_lt : η < δ := (min_le_right _ _).trans_lt (half_lt_self hδ)
  let s : unitInterval := ⟨1 - η, by linarith, by linarith⟩
  refine ⟨s, Subtype.coe_lt_coe.mp (by dsimp [s]; linarith), hball ?_⟩
  rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, Set.Icc.coe_one]
  dsimp [s]
  rw [show (1 - η) - 1 = -η by ring, abs_neg, abs_of_pos hη_pos]
  exact hη_lt

/-- Gap-finding left-factor lemma for a continuous t-norm $T$: whenever $r < T(a, b)$, there
exists $s < a$ with $r < T(s, b)$. -/
theorem IsContinuous.exists_mul_gt_of_lt {T : TNorm} (hT : IsContinuous T) {a b r : unitInterval}
    (hr : r < T a b) : ∃ s < a, r < T s b := by
  have ha_pos : 0 < (a : ℝ) :=
    Subtype.coe_lt_coe.mp (nonneg'.trans_lt (hr.trans_le (T.le_left a b)))
  have hcont : Continuous (fun s : unitInterval ↦ T s b) :=
    hT.comp (continuous_id.prodMk continuous_const)
  have hnhds : {s : unitInterval | r < T s b} ∈ 𝓝 a :=
    IsOpen.mem_nhds (isOpen_Ioi.preimage hcont) hr
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hnhds
  let η : ℝ := min ((a : ℝ) / 2) (δ / 2)
  have hη_pos : 0 < η := lt_min (half_pos ha_pos) (half_pos hδ)
  have hη_le : η ≤ (a : ℝ) / 2 := min_le_left _ _
  have hη_lt : η < δ := (min_le_right _ _).trans_lt (half_lt_self hδ)
  let s : unitInterval := ⟨(a : ℝ) - η, by linarith, by linarith [a.property.2]⟩
  refine ⟨s, Subtype.coe_lt_coe.mp (by dsimp [s]; linarith), hball ?_⟩
  rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
  dsimp [s]
  rw [show ((a : ℝ) - η) - (a : ℝ) = -η by ring, abs_neg, abs_of_pos hη_pos]
  exact hη_lt

/-- Finite t-norm product of length $d$ starting at index $m$:
$\mathrm{tProd}_T(t, m, 0) = 1$ and
$\mathrm{tProd}_T(t, m, d + 1) = T(\mathrm{tProd}_T(t, m, d), t(m + d))$. -/
@[expose] def tProd (T : TNorm) (t : ℕ → unitInterval) (m : ℕ) : ℕ → unitInterval
  | 0 => 1
  | d + 1 => T (tProd T t m d) (t (m + d))

/-- Empty-length finite product is $1$. -/
@[simp, grind =]
lemma tProd_zero (T : TNorm) (t : ℕ → unitInterval) (m : ℕ) : tProd T t m 0 = 1 := rfl

/-- Step recurrence for `PaperLib.TNorm.tProd`. -/
@[simp, grind =]
lemma tProd_succ (T : TNorm) (t : ℕ → unitInterval) (m d : ℕ) :
    tProd T t m (d + 1) = T (tProd T t m d) (t (m + d)) := rfl

/-- Splitting law for finite t-norm products:
$\mathrm{tProd}_T(t, m, d_1 + d_2) =
  T(\mathrm{tProd}_T(t, m, d_1), \mathrm{tProd}_T(t, m + d_1, d_2))$. -/
lemma tProd_add (T : TNorm) (t : ℕ → unitInterval) (m d₁ d₂ : ℕ) :
    tProd T t m (d₁ + d₂) = T (tProd T t m d₁) (tProd T t (m + d₁) d₂) := by
  induction d₂ with
  | zero => rw [Nat.add_zero, tProd_zero, T.one_right]
  | succ d₂ ih =>
    rw [← Nat.add_assoc, tProd_succ, ih, tProd_succ, T.assoc, Nat.add_assoc]

/-- Finite t-norm products are antitone in their length $d$. -/
lemma tProd_antitone (T : TNorm) (t : ℕ → unitInterval) (m : ℕ) : Antitone (tProd T t m) :=
  antitone_nat_of_succ_le fun _ ↦ T.le_left _ _

/-- Any nonempty finite t-norm product starting at $m$ is bounded above by $t(m)$. -/
lemma tProd_le_self (T : TNorm) (t : ℕ → unitInterval) (m : ℕ) {d : ℕ} (hd : 1 ≤ d) :
    tProd T t m d ≤ t m := by
  calc
    tProd T t m d ≤ tProd T t m 1 := tProd_antitone T t m hd
    _ = t m := by rw [tProd_succ, tProd_zero, T.one_left, Nat.add_zero]

private noncomputable def seqThresh (m : ℕ) : unitInterval :=
  ⟨1 - 1 / ((m : ℝ) + 2),
    by
      have hm : (2 : ℝ) ≤ (m : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) m]
      have hdiv : 1 / ((m : ℝ) + 2) ≤ 1 := by
        rw [div_le_one (by linarith)]; linarith
      linarith,
    by
      have hdiv : 0 ≤ 1 / ((m : ℝ) + 2) :=
        div_nonneg zero_le_one (by linarith [Nat.cast_nonneg (α := ℝ) m])
      linarith⟩

private lemma coe_seqThresh (m : ℕ) : (seqThresh m : ℝ) = 1 - 1 / ((m : ℝ) + 2) := rfl

private lemma seqThresh_lt_one (m : ℕ) : seqThresh m < 1 := by
  rw [← Subtype.coe_lt_coe, coe_seqThresh, Set.Icc.coe_one]
  have hpos : 0 < 1 / ((m : ℝ) + 2) :=
    div_pos zero_lt_one (by linarith [Nat.cast_nonneg (α := ℝ) m])
  linarith

private lemma tProd_congr_lt (T : TNorm) {f g : ℕ → unitInterval} {m d : ℕ}
    (h : ∀ i < m + d, f i = g i) : tProd T f m d = tProd T g m d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [tProd_succ, tProd_succ, ih (fun i hi ↦ h i (hi.trans (Nat.lt_succ_self _))),
      h (m + d) (by omega)]

private def GoodPrefix (T : TNorm) (n : ℕ) (f : ℕ → unitInterval) : Prop :=
  (∀ i < n, f i < 1) ∧
  (∀ i, i + 1 < n → f i < f (i + 1)) ∧
  (∀ i < n, seqThresh i < f i) ∧
  (∀ m d, m + d ≤ n → seqThresh m < tProd T f m d)

private lemma goodPrefix_zero (T : TNorm) : GoodPrefix T 0 (fun _ ↦ 0) := by
  refine ⟨fun i hi ↦ absurd hi (Nat.not_lt_zero i),
    fun i hi ↦ absurd hi (Nat.not_lt_zero _),
    fun i hi ↦ absurd hi (Nat.not_lt_zero i), fun m d hmd ↦ ?_⟩
  obtain rfl : d = 0 := by omega
  rw [tProd_zero]
  exact seqThresh_lt_one m

private lemma exists_common_tail_bound {T : TNorm} (hT : IsContinuous T) (n : ℕ)
    (f : ℕ → unitInterval) (hf : GoodPrefix T n f) :
    ∀ S : Finset ℕ, (∀ m ∈ S, m < n) →
      ∃ u < 1, ∀ m ∈ S, seqThresh m < T (tProd T f m (n - m)) u := by
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro _
    exact ⟨0, zero_lt_one, fun m hm ↦ absurd hm (Finset.notMem_empty m)⟩
  | @insert m S hm ih =>
    intro hS
    have hm_lt : m < n := hS m (Finset.mem_insert_self m S)
    obtain ⟨u₁, hu₁_lt, hu₁⟩ := ih (fun k hk ↦ hS k (Finset.mem_insert_of_mem hk))
    have hgt : seqThresh m < T 1 (tProd T f m (n - m)) := by
      rw [T.one_left]
      exact hf.2.2.2 m (n - m) (by omega)
    obtain ⟨u₂, hu₂_lt, hu₂⟩ := hT.exists_mul_gt_of_lt hgt
    refine ⟨max u₁ u₂, max_lt hu₁_lt hu₂_lt, fun k hk ↦ ?_⟩
    rcases Finset.mem_insert.mp hk with rfl | hkS
    · exact hu₂.trans_le (by rw [T.comm]; exact T.mono le_rfl (le_max_right _ _))
    · exact (hu₁ k hkS).trans_le (T.mono le_rfl (le_max_left _ _))

private lemma exists_step_goodPrefix {T : TNorm} (hT : IsContinuous T) (n : ℕ)
    (f : ℕ → unitInterval) (hf : GoodPrefix T n f) :
    ∃ g : ℕ → unitInterval, GoodPrefix T (n + 1) g ∧ ∀ i < n, g i = f i := by
  obtain ⟨u₀, hu₀_lt, hu₀⟩ := exists_common_tail_bound hT n f hf (Finset.range n)
    (fun m hm ↦ Finset.mem_range.mp hm)
  let prev : unitInterval := if hn : 0 < n then f (n - 1) else 0
  have hprev_lt : prev < 1 := by
    by_cases hn : 0 < n
    · simp only [prev, hn, ↓reduceDIte]
      exact hf.1 (n - 1) (Nat.sub_lt hn Nat.one_pos)
    · simp only [prev, hn, ↓reduceDIte]
      exact zero_lt_one
  let u : unitInterval := max u₀ (max (seqThresh n) prev)
  have hu_lt : u < 1 := max_lt hu₀_lt (max_lt (seqThresh_lt_one n) hprev_lt)
  have hu_coe : (u : ℝ) < 1 := hu_lt
  let x : unitInterval := ⟨((u : ℝ) + 1) / 2,
    by linarith [u.property.1, u.property.2], by linarith [u.property.1, u.property.2]⟩
  have hu_lt_x : u < x := Subtype.coe_lt_coe.mp (by dsimp [x]; linarith)
  have hx_lt : x < 1 := Subtype.coe_lt_coe.mp (by dsimp [x]; linarith)
  let g : ℕ → unitInterval := fun i ↦ if i < n then f i else x
  refine ⟨g, ⟨?_, ?_, ?_, ?_⟩, fun i hi ↦ by simp only [g, hi, ↓reduceIte]⟩
  · intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi' | rfl
    · simpa only [g, hi', ↓reduceIte] using hf.1 i hi'
    · simpa only [g, lt_self_iff_false, ↓reduceIte] using hx_lt
  · intro i hi
    by_cases hi1 : i + 1 < n
    · have hi0 : i < n := Nat.lt_of_succ_lt hi1
      simpa only [g, hi0, hi1, ↓reduceIte] using hf.2.1 i hi1
    · have hin : i + 1 = n := by omega
      have hi_lt : i < n := by omega
      have hprev : prev = f i := by
        dsimp [prev]
        split_ifs with hn
        · rw [← hin, Nat.add_sub_cancel]
        · omega
      have hle : prev ≤ u := (le_max_right _ _).trans (le_max_right _ _)
      have hlt : f i < x := hprev ▸ hle.trans_lt hu_lt_x
      simpa only [g, hi_lt, hin, lt_self_iff_false, ↓reduceIte] using hlt
  · intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi' | rfl
    · simpa only [g, hi', ↓reduceIte] using hf.2.2.1 i hi'
    · have hle : seqThresh i ≤ u := (le_max_left _ _).trans (le_max_right _ _)
      simpa only [g, lt_self_iff_false, ↓reduceIte] using hle.trans_lt hu_lt_x
  · intro m d hmd
    rcases le_iff_lt_or_eq.mp hmd with hlt | heq
    · have hmd' : m + d ≤ n := Nat.lt_succ_iff.mp hlt
      rw [tProd_congr_lt T (g := f) (fun i hi ↦ by simp only [g, hi.trans_le hmd', ↓reduceIte])]
      exact hf.2.2.2 m d hmd'
    · cases d with
      | zero =>
        rw [tProd_zero]
        exact seqThresh_lt_one m
      | succ d =>
        have hmd_lt : m + d = n := by omega
        rw [tProd_succ, tProd_congr_lt T (g := f)
          (fun i hi ↦ by simp only [g, show i < n by omega, ↓reduceIte])]
        have hgn : g (m + d) = x := by simp only [g, hmd_lt, lt_self_iff_false, ↓reduceIte]
        rw [hgn]
        rcases eq_or_lt_of_le (show m ≤ n by omega) with rfl | hm_lt
        · obtain rfl : d = 0 := by omega
          rw [tProd_zero, T.one_left]
          exact ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hu_lt_x
        · have hd_eq : d = n - m := by omega
          rw [hd_eq]
          have hmem : m ∈ Finset.range n := Finset.mem_range.mpr hm_lt
          exact (hu₀ m hmem).trans_le (T.mono le_rfl ((le_max_left _ _).trans hu_lt_x.le))

/-- Existence of a strictly increasing sequence $(t_n)$ in $[0, 1)$ converging to $1$ whose
finite t-norm products stay above $1 - 1 / (m + 2)$ for all starting indices $m$ and lengths $d$. -/
theorem IsContinuous.exists_pow_sequence {T : TNorm} (hT : IsContinuous T) :
    ∃ t : ℕ → unitInterval, StrictMono t ∧ (∀ n, t n < 1) ∧ Tendsto t atTop (𝓝 1) ∧
      ∀ m d : ℕ, (1 - 1 / ((m : ℝ) + 2)) < (tProd T t m d : ℝ) := by
  let S (n : ℕ) := { f : ℕ → unitInterval // GoodPrefix T n f }
  let step (n : ℕ) (s : S n) : S (n + 1) :=
    ⟨Classical.choose (exists_step_goodPrefix hT n s.val s.property),
      (Classical.choose_spec (exists_step_goodPrefix hT n s.val s.property)).1⟩
  let seq : (n : ℕ) → S n := Nat.rec ⟨fun _ ↦ 0, goodPrefix_zero T⟩ step
  have hcompat : ∀ n i, i < n → (seq (n + 1)).val i = (seq n).val i := fun n i hi ↦
    (Classical.choose_spec (exists_step_goodPrefix hT n (seq n).val (seq n).property)).2 i hi
  have hagree : ∀ m n i, i < m → m ≤ n → (seq n).val i = (seq m).val i := by
    intro m n i him hmn
    induction hmn with
    | refl => rfl
    | @step k hmk ih => exact (hcompat k i (him.trans_le hmk)).trans ih
  let t : ℕ → unitInterval := fun n ↦ (seq (n + 1)).val n
  have ht_agree : ∀ n i, i < n → t i = (seq n).val i :=
    fun n i hi ↦ (hagree (i + 1) n i (Nat.lt_succ_self i) hi).symm
  refine ⟨t, strictMono_nat_of_lt_succ fun n ↦ ?_, fun n ↦ ?_, ?_, fun m d ↦ ?_⟩
  · have h0 : t n = (seq (n + 2)).val n := ht_agree (n + 2) n (by omega)
    have h1 : t (n + 1) = (seq (n + 2)).val (n + 1) := ht_agree (n + 2) (n + 1) (by omega)
    rw [h0, h1]
    exact (seq (n + 2)).property.2.1 n (by omega)
  · exact (seq (n + 1)).property.1 n (Nat.lt_succ_self n)
  · have hthresh : Tendsto seqThresh atTop (𝓝 1) := by
      rw [tendsto_subtype_rng]
      have hlim : Tendsto (fun m : ℕ ↦ (1 : ℝ) - 1 / ((m : ℝ) + 2)) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub (by
          simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one, add_assoc,
            one_add_one_eq_two] using
            (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
              (tendsto_add_atTop_nat 1))
      simpa only [coe_seqThresh, Set.Icc.coe_one, sub_zero] using hlim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hthresh tendsto_const_nhds
      (fun n ↦ ?_) (fun _ ↦ le_one')
    exact ((seq (n + 1)).property.2.2.1 n (Nat.lt_succ_self n)).le
  · have hprod : tProd T t m d = tProd T (seq (m + d)).val m d :=
      tProd_congr_lt T (fun i hi ↦ ht_agree (m + d) i hi)
    rw [hprod]
    exact Subtype.coe_lt_coe.mpr ((seq (m + d)).property.2.2.2 m d le_rfl)

end ContinuityLimits

section GodelCharacterization

/-- A continuous t-norm $T$ satisfying $T^2(a) = T^3(a)$ for all $a \in [0, 1]$ is the Gödel
t-norm $T_{\mathrm{G}} = \min$. -/
theorem IsContinuous.eq_godel_of_pow_two_eq_pow_three {T : TNorm} (hT : IsContinuous T)
    (hpow : ∀ a : unitInterval, pow T a 2 = pow T a 3) : T = godel := by
  have hidem_sq : ∀ x : unitInterval, T (T x x) (T x x) = T x x := by
    intro x
    have hx := hpow x
    rw [pow_two, pow_succ, pow_two] at hx
    calc
      T (T x x) (T x x) = T x (T x (T x x)) := T.assoc x x (T x x)
      _ = T x (T x x) := congrArg (T x) hx.symm
      _ = T x x := hx.symm
  have hidem : ∀ a : unitInterval, T a a = a := by
    intro a
    by_contra hne
    have hlt : T a a < a := lt_of_le_of_ne (T.le_left a a) hne
    let e : unitInterval := T a a
    let S : Set unitInterval := {y : unitInterval | T y y ≤ e}
    have haS : a ∈ S := show T a a ≤ e from le_rfl
    let c : unitInterval := sSup S
    have hac : a ≤ c := le_sSup haS
    have hec : e < c := hlt.trans_le hac
    have hcont : Continuous (fun y : unitInterval ↦ T y y) :=
      hT.comp (continuous_id.prodMk continuous_id)
    have hSclosed : IsClosed S := isClosed_Iic.preimage hcont
    have hcS : c ∈ S := by
      have hSimg_ne : (Subtype.val '' S).Nonempty := ⟨a, a, haS, rfl⟩
      have hSimg_bdd : BddAbove (Subtype.val '' S) :=
        ⟨1, by rintro _ ⟨y, -, rfl⟩; exact y.property.2⟩
      have hSimg_closed : IsClosed (Subtype.val '' S) :=
        (hSclosed.isCompact.image continuous_subtypeVal).isClosed
      have hcoe : (c : ℝ) = sSup (Subtype.val '' S) :=
        Set.Icc.coe_sSup zero_le_one ⟨a, haS⟩
      obtain ⟨y, hyS, hyc⟩ := hSimg_closed.csSup_mem hSimg_ne hSimg_bdd
      have hy_eq : y = c := Subtype.ext (hyc.trans hcoe.symm)
      exact hy_eq ▸ hyS
    have hcc_le : T c c ≤ e := hcS
    have hc_lt_one : c < 1 := by
      refine lt_of_le_of_ne le_one' fun hc1 ↦ ?_
      have h1 : (1 : unitInterval) ≤ e := by simpa only [hc1, T.one_left] using hcc_le
      exact absurd (h1.trans_lt (hec.trans_le le_one')) (lt_irrefl (1 : unitInterval))
    have hnhds : {y : unitInterval | T y y < c} ∈ 𝓝 c :=
      IsOpen.mem_nhds (isOpen_Iio.preimage hcont) (hcc_le.trans_lt hec)
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hnhds
    let η : ℝ := min ((1 - (c : ℝ)) / 2) (δ / 2)
    have hη_pos : 0 < η :=
      lt_min (half_pos (sub_pos.mpr (Subtype.coe_lt_coe.mpr hc_lt_one))) (half_pos hδ)
    have hη_le : η ≤ (1 - (c : ℝ)) / 2 := min_le_left _ _
    have hη_lt : η < δ := (min_le_right _ _).trans_lt (half_lt_self hδ)
    let y : unitInterval := ⟨(c : ℝ) + η, by linarith [c.property.1], by linarith [c.property.2]⟩
    have hcy : c < y := Subtype.coe_lt_coe.mp (by dsimp [y]; linarith)
    have hy_not_S : y ∉ S := fun hyS ↦ absurd (le_sSup hyS) (not_le_of_gt hcy)
    have he_lt_w : e < T y y := lt_of_not_ge hy_not_S
    have hw_lt_c : T y y < c := by
      refine hball ?_
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
      dsimp [y]
      rw [show ((c : ℝ) + η) - (c : ℝ) = η by ring, abs_of_pos hη_pos]
      exact hη_lt
    have hw_idem : T (T y y) (T y y) = T y y := hidem_sq y
    have hw_le_e : T y y ≤ e := by
      calc
        T y y = T (T y y) (T y y) := hw_idem.symm
        _ ≤ T c c := T.mono hw_lt_c.le hw_lt_c.le
        _ ≤ e := hcc_le
    exact absurd (he_lt_w.trans_le hw_le_e) (lt_irrefl e)
  ext x y
  rcases le_total x y with hxy | hyx
  · rw [godel_apply, min_eq_left hxy]
    exact le_antisymm (T.le_left x y)
      (calc
        x = T x x := (hidem x).symm
        _ ≤ T x y := T.mono le_rfl hxy)
  · rw [godel_apply, min_eq_right hyx]
    exact le_antisymm (T.le_right x y)
      (calc
        y = T y y := (hidem y).symm
        _ ≤ T x y := T.mono hyx le_rfl)

end GodelCharacterization

section Witnesses

/-- Fodor's nilpotent minimum t-norm $T_{\mathrm{NM}}$ is not continuous. -/
theorem not_isContinuous_nilpotentMin : ¬ IsContinuous nilpotentMin :=
  not_continuous_nilpotentMin

/-- The drastic t-norm $T_{\mathrm{D}}$ is not continuous. -/
theorem not_isContinuous_drastic : ¬ IsContinuous drastic :=
  fun h ↦ not_isResiduated_drastic h.isResiduated

/-- The product t-norm $T_{\mathrm{P}}$ and the Gödel t-norm $T_{\mathrm{G}}$ are distinct. -/
theorem product_ne_godel : product ≠ godel := by
  intro h
  have hu : (product halfUnitInterval halfUnitInterval : ℝ) =
      (godel halfUnitInterval halfUnitInterval : ℝ) :=
    congrArg Subtype.val (congrFun₂ (congrArg TNorm.toFun h) halfUnitInterval halfUnitInterval)
  rw [coe_product, coe_godel, coe_halfUnitInterval] at hu
  norm_num at hu

end Witnesses

end PaperLib.TNorm

namespace PaperLib.ProbabilisticNorm

/-! ### Distance Distribution Functions -/

/-- A function $f : \mathbb{R} \to \mathbb{R}$ is a distance distribution function if it is
monotone, left-continuous everywhere on $\mathbb{R}$, tends to $0$ at $-\infty$, and tends to $1$
at $+\infty$. -/
class IsProbDistFun (f : ℝ → ℝ) : Prop where
  /-- A distance distribution function is non-decreasing. -/
  monotone : Monotone f
  /-- A distance distribution function is left-continuous at every real point. -/
  continuousWithinAt_Iic : ∀ t : ℝ, ContinuousWithinAt f (Set.Iic t) t
  /-- A distance distribution function tends to `0` at `-∞`. -/
  tendsto_atBot : Filter.Tendsto f Filter.atBot (𝓝 0)
  /-- A distance distribution function tends to `1` at `+∞`. -/
  tendsto_atTop : Filter.Tendsto f Filter.atTop (𝓝 1)

/-- Definitional characterization of `IsProbDistFun`. -/
@[grind =]
theorem isProbDistFun_iff {f : ℝ → ℝ} :
    IsProbDistFun f ↔
      Monotone f ∧
      (∀ t : ℝ, ContinuousWithinAt f (Set.Iic t) t) ∧
      Filter.Tendsto f Filter.atBot (𝓝 0) ∧
      Filter.Tendsto f Filter.atTop (𝓝 1) :=
  ⟨fun h ↦ ⟨h.monotone, h.continuousWithinAt_Iic, h.tendsto_atBot, h.tendsto_atTop⟩,
   fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

namespace IsProbDistFun

/-- Every distance distribution function is everywhere nonnegative. -/
theorem nonneg {f : ℝ → ℝ} (hf : IsProbDistFun f) (t : ℝ) : 0 ≤ f t :=
  le_of_tendsto_of_tendsto hf.tendsto_atBot tendsto_const_nhds
    ((Filter.eventually_le_atBot t).mono fun _ hs ↦ hf.monotone hs)

/-- Every distance distribution function is bounded above by `1`. -/
theorem le_one {f : ℝ → ℝ} (hf : IsProbDistFun f) (t : ℝ) : f t ≤ 1 :=
  le_of_tendsto_of_tendsto tendsto_const_nhds hf.tendsto_atTop
    ((Filter.eventually_ge_atTop t).mono fun _ hs ↦ hf.monotone hs)

/-- Every value of a distance distribution function lies in `[0, 1]`. -/
theorem mem_Icc {f : ℝ → ℝ} (hf : IsProbDistFun f) (t : ℝ) : f t ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨hf.nonneg t, hf.le_one t⟩

/-- The value of a distance distribution function `f` at `t` viewed in `unitInterval`. -/
@[expose] def unitVal {f : ℝ → ℝ} (hf : IsProbDistFun f) (t : ℝ) : unitInterval :=
  ⟨f t, hf.mem_Icc t⟩

/-- Real coercion of `IsProbDistFun.unitVal` agrees with function evaluation. -/
@[simp, grind =]
lemma coe_unitVal {f : ℝ → ℝ} (hf : IsProbDistFun f) (t : ℝ) :
    (hf.unitVal t : ℝ) = f t :=
  rfl

/-- `IsProbDistFun.unitVal` is non-decreasing in `t`. -/
theorem unitVal_mono {f : ℝ → ℝ} (hf : IsProbDistFun f) : Monotone hf.unitVal :=
  fun _ _ hst ↦ hf.monotone hst

/-- The infimum of the range of any distance distribution function is `0`. -/
theorem sInf_range_eq_zero {f : ℝ → ℝ} (hf : IsProbDistFun f) : sInf (Set.range f) = 0 := by
  have hne : (Set.range f).Nonempty := ⟨f 0, 0, rfl⟩
  have hbdd : BddBelow (Set.range f) := ⟨0, Set.forall_mem_range.mpr hf.nonneg⟩
  refine le_antisymm ?_ (le_csInf hne (Set.forall_mem_range.mpr hf.nonneg))
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  rw [zero_add]
  have hev : ∀ᶠ t in Filter.atBot, f t < ε :=
    hf.tendsto_atBot (IsOpen.mem_nhds isOpen_Iio hε)
  rcases hev.exists with ⟨t, ht⟩
  exact (csInf_le hbdd ⟨t, rfl⟩).trans ht.le

/-- The supremum of the range of any distance distribution function is `1`. -/
theorem sSup_range_eq_one {f : ℝ → ℝ} (hf : IsProbDistFun f) : sSup (Set.range f) = 1 := by
  have hne : (Set.range f).Nonempty := ⟨f 0, 0, rfl⟩
  have hbdd : BddAbove (Set.range f) := ⟨1, Set.forall_mem_range.mpr hf.le_one⟩
  refine le_antisymm (csSup_le hne (Set.forall_mem_range.mpr hf.le_one)) ?_
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hlt : 1 - ε < (1 : ℝ) := by linarith
  have hev : ∀ᶠ t in Filter.atTop, 1 - ε < f t :=
    hf.tendsto_atTop (IsOpen.mem_nhds isOpen_Ioi hlt)
  rcases hev.exists with ⟨t, ht⟩
  have hle : 1 - ε ≤ sSup (Set.range f) := ht.le.trans (le_csSup hbdd ⟨t, rfl⟩)
  linarith

end IsProbDistFun

/-- Equivalent characterization of `IsProbDistFun` via boundedness and range extrema `sInf = 0`
and `sSup = 1`. -/
theorem isProbDistFun_iff_sInf_sSup {f : ℝ → ℝ} :
    IsProbDistFun f ↔
      Monotone f ∧
      (∀ t : ℝ, ContinuousWithinAt f (Set.Iic t) t) ∧
      BddBelow (Set.range f) ∧
      BddAbove (Set.range f) ∧
      sInf (Set.range f) = 0 ∧
      sSup (Set.range f) = 1 := by
  refine ⟨fun hf ↦ ⟨hf.monotone, hf.continuousWithinAt_Iic,
    ⟨0, Set.forall_mem_range.mpr hf.nonneg⟩, ⟨1, Set.forall_mem_range.mpr hf.le_one⟩,
    hf.sInf_range_eq_zero, hf.sSup_range_eq_one⟩, ?_⟩
  rintro ⟨hmono, hcont, hbelow, habove, hinf, hsup⟩
  refine ⟨hmono, hcont, ?_, ?_⟩
  · have hlim := tendsto_atBot_ciInf hmono hbelow
    rwa [← sInf_range, hinf] at hlim
  · have hlim := tendsto_atTop_ciSup hmono habove
    rwa [← sSup_range, hsup] at hlim

/-- Bundled structure of a distance distribution function $f : \mathbb{R} \to \mathbb{R}$. -/
structure ProbDistFun where
  /-- The underlying real-valued function on `ℝ`. -/
  toFun : ℝ → ℝ
  /-- Monotonicity of the distance distribution function. -/
  monotone' : Monotone toFun
  /-- Left-continuity of the distance distribution function at every real parameter. -/
  continuousWithinAt_Iic' : ∀ t : ℝ, ContinuousWithinAt toFun (Set.Iic t) t
  /-- Asymptotic vanishing at `-∞`. -/
  tendsto_atBot' : Filter.Tendsto toFun Filter.atBot (𝓝 0)
  /-- Asymptotic normalization to `1` at `+∞`. -/
  tendsto_atTop' : Filter.Tendsto toFun Filter.atTop (𝓝 1)

namespace ProbDistFun

/-- `FunLike` instance identifying a bundled `ProbDistFun` with its underlying real function. -/
instance instFunLike : FunLike ProbDistFun ℝ ℝ where
  coe := ProbDistFun.toFun
  coe_injective f g h := by
    cases f
    cases g
    congr

/-- Coercion to `ℝ → ℝ` agrees with the `toFun` field. -/
@[simp, grind =]
lemma toFun_eq_coe (f : ProbDistFun) : f.toFun = ⇑f := rfl

/-- Two bundled distance distribution functions are equal if they agree pointwise on `ℝ`. -/
@[ext]
lemma ext {f g : ProbDistFun} (h : ∀ t : ℝ, f t = g t) : f = g :=
  DFunLike.ext f g h

/-- Every bundled `ProbDistFun` satisfies `IsProbDistFun`. -/
instance instIsProbDistFun (f : ProbDistFun) : IsProbDistFun f :=
  ⟨f.monotone', f.continuousWithinAt_Iic', f.tendsto_atBot', f.tendsto_atTop'⟩

/-- Construct a bundled `ProbDistFun` from a function satisfying `IsProbDistFun`. -/
@[expose] def ofIsProbDistFun (f : ℝ → ℝ) (hf : IsProbDistFun f) : ProbDistFun where
  toFun := f
  monotone' := hf.monotone
  continuousWithinAt_Iic' := hf.continuousWithinAt_Iic
  tendsto_atBot' := hf.tendsto_atBot
  tendsto_atTop' := hf.tendsto_atTop

/-- Evaluating `ProbDistFun.ofIsProbDistFun` recovers the underlying function. -/
@[simp, grind =]
lemma ofIsProbDistFun_apply (f : ℝ → ℝ) (hf : IsProbDistFun f) (t : ℝ) :
    ofIsProbDistFun f hf t = f t :=
  rfl

/-- A bundled distance distribution function is non-decreasing. -/
theorem monotone (f : ProbDistFun) : Monotone f :=
  f.monotone'

/-- A bundled distance distribution function is left-continuous everywhere. -/
theorem continuousWithinAt_Iic (f : ProbDistFun) (t : ℝ) :
    ContinuousWithinAt f (Set.Iic t) t :=
  f.continuousWithinAt_Iic' t

/-- A bundled distance distribution function tends to `0` at `-∞`. -/
theorem tendsto_atBot (f : ProbDistFun) : Filter.Tendsto f Filter.atBot (𝓝 0) :=
  f.tendsto_atBot'

/-- A bundled distance distribution function tends to `1` at `+∞`. -/
theorem tendsto_atTop (f : ProbDistFun) : Filter.Tendsto f Filter.atTop (𝓝 1) :=
  f.tendsto_atTop'

/-- Every value of a bundled distance distribution function is nonnegative. -/
theorem nonneg (f : ProbDistFun) (t : ℝ) : 0 ≤ f t :=
  (instIsProbDistFun f).nonneg t

/-- Every value of a bundled distance distribution function is at most `1`. -/
theorem le_one (f : ProbDistFun) (t : ℝ) : f t ≤ 1 :=
  (instIsProbDistFun f).le_one t

/-- The value of `f : ProbDistFun` at `t` viewed in `unitInterval`. -/
@[expose] def unitVal (f : ProbDistFun) (t : ℝ) : unitInterval :=
  (instIsProbDistFun f).unitVal t

/-- Real coercion of `ProbDistFun.unitVal` agrees with function evaluation. -/
@[simp, grind =]
lemma coe_unitVal (f : ProbDistFun) (t : ℝ) : (f.unitVal t : ℝ) = f t :=
  rfl

end ProbDistFun

/-- Positive witness: there exists a distance distribution function `f : ℝ → ℝ`. -/
theorem exists_isProbDistFun : ∃ f : ℝ → ℝ, IsProbDistFun f := by
  let f : ℝ → ℝ := fun t ↦ if t ≤ 0 then 0 else t / (t + 1)
  refine ⟨f, ⟨?_, ?_, ?_, ?_⟩⟩
  · intro a b hab
    dsimp only [f]
    split_ifs with ha hb hb
    · exact le_rfl
    · exact div_nonneg (by linarith) (by linarith)
    · linarith
    · rw [div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith
  · intro t
    by_cases ht : t ≤ 0
    · refine ContinuousWithinAt.congr (continuousWithinAt_const (b := (0 : ℝ))) ?_ ?_
      · intro s hs
        have hst : s ≤ 0 := le_trans hs ht
        simp [f, hst]
      · simp [f, ht]
    · have ht_pos : 0 < t := lt_of_not_ge ht
      have hne : t + 1 ≠ 0 := by linarith
      have hcont : ContinuousAt (fun s : ℝ ↦ s / (s + 1)) t :=
        continuousAt_id.div (continuousAt_id.add continuousAt_const) hne
      refine (hcont.continuousWithinAt).congr_of_eventuallyEq ?_ ?_
      · refine Filter.Eventually.filter_mono nhdsWithin_le_nhds ?_
        filter_upwards [IsOpen.mem_nhds isOpen_Ioi ht_pos] with s hs
        simp [f, not_le.mpr hs]
      · simp [f, ht]
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_le_atBot (0 : ℝ)] with t ht
    simp [f, ht]
  · have hlim : Filter.Tendsto (fun t : ℝ ↦ 1 - 1 / (t + 1)) Filter.atTop (𝓝 (1 - 0)) := by
      refine tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop ?_)
      exact Filter.tendsto_atTop_add_const_right Filter.atTop 1 Filter.tendsto_id
    rw [sub_zero] at hlim
    refine hlim.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with t ht
    have hne : t + 1 ≠ 0 := by linarith
    simp only [f, not_le.mpr ht, ↓reduceIte]
    field_simp [hne]
    ring

/-- Negative witness: the constant-`0` function fails `IsProbDistFun`. -/
theorem exists_not_isProbDistFun : ∃ f : ℝ → ℝ, ¬ IsProbDistFun f := by
  refine ⟨fun _ ↦ 0, fun hf ↦ ?_⟩
  have h01 : (0 : ℝ) = 1 := tendsto_nhds_unique tendsto_const_nhds hf.tendsto_atTop
  norm_num at h01

/-! ### Šerstnev Probabilistic Normed Spaces -/

/-- A real vector space $X$ equipped with $\vartheta : X \to \mathbb{R} \to \mathbb{R}$ and a
triangular norm $T$ forms a Šerstnev (Alsina–Schweizer–Sklar) probabilistic normed space if each
$\vartheta(x)$ is a distance distribution function vanishing at $0$, $T$ is continuous,
$\vartheta(x, t) = 1$ for all $t > 0$ iff $x = 0$,
$\vartheta(\alpha x, t) = \vartheta(x, t / |\alpha|)$ for $\alpha \neq 0$ and $t > 0$, and
$T(\vartheta(x, t), \vartheta(y, s)) \le \vartheta(x + y, s + t)$ for $s, t \ge 0$. -/
class IsProbabilisticNorm {X : Type*} [AddCommGroup X] [Module ℝ X]
    (ϑ : X → ℝ → ℝ) (T : TNorm) : Prop where
  /-- Every vector `x` maps to a distance distribution function `ϑ x`. -/
  distFun : ∀ x : X, IsProbDistFun (ϑ x)
  /-- The underlying triangular norm `T` is jointly continuous on `[0, 1]²`. -/
  continuous_tNorm : PaperLib.TNorm.IsContinuous T
  /-- Every distribution function vanishes at `0`. -/
  map_zero_param : ∀ x : X, ϑ x 0 = 0
  /-- `ϑ x t = 1` for all `t > 0` characterizes `x = 0`. -/
  forall_pos_eq_one_iff : ∀ x : X, (∀ t > 0, ϑ x t = 1) ↔ x = 0
  /-- Homogeneity with respect to nonzero scalar multiplication. -/
  smul_apply : ∀ (α : ℝ), α ≠ 0 → ∀ (x : X) {t : ℝ}, 0 < t → ϑ (α • x) t = ϑ x (t / |α|)
  /-- Šerstnev's probabilistic triangle inequality for `s, t ≥ 0`. -/
  triangle : ∀ (x y : X) {s t : ℝ}, 0 ≤ s → 0 ≤ t →
    (T ((distFun x).unitVal t) ((distFun y).unitVal s) : ℝ) ≤ ϑ (x + y) (s + t)

/-- Definitional characterization of `IsProbabilisticNorm`. -/
@[grind =]
theorem isProbabilisticNorm_iff {X : Type*} [AddCommGroup X] [Module ℝ X]
    (ϑ : X → ℝ → ℝ) (T : TNorm) :
    IsProbabilisticNorm ϑ T ↔
      (∀ x : X, IsProbDistFun (ϑ x)) ∧
      PaperLib.TNorm.IsContinuous T ∧
      (∀ x : X, ϑ x 0 = 0) ∧
      (∀ x : X, (∀ t > 0, ϑ x t = 1) ↔ x = 0) ∧
      (∀ (α : ℝ), α ≠ 0 → ∀ (x : X) {t : ℝ}, 0 < t → ϑ (α • x) t = ϑ x (t / |α|)) ∧
      (∀ (x y : X) {s t : ℝ}, 0 ≤ s → 0 ≤ t →
        ∀ (hx : IsProbDistFun (ϑ x)) (hy : IsProbDistFun (ϑ y)),
          (T (hx.unitVal t) (hy.unitVal s) : ℝ) ≤ ϑ (x + y) (s + t)) := by
  refine ⟨fun h ↦ ⟨h.distFun, h.continuous_tNorm, h.map_zero_param, h.forall_pos_eq_one_iff,
    h.smul_apply, fun x y {s t} hs ht hx hy ↦ ?_⟩, ?_⟩
  · exact h.triangle x y hs ht
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    exact ⟨h1, h2, h3, h4, h5, fun x y {s t} hs ht ↦ h6 x y hs ht (h1 x) (h1 y)⟩

namespace IsProbabilisticNorm

section Calculus

variable {X : Type*} [AddCommGroup X] [Module ℝ X] {ϑ : X → ℝ → ℝ} {T : TNorm}

/-- Nonnegativity of a probabilistic norm at every vector and real parameter. -/
theorem nonneg (hϑ : IsProbabilisticNorm ϑ T) (x : X) (t : ℝ) : 0 ≤ ϑ x t :=
  (hϑ.distFun x).nonneg t

/-- Upper bound `1` for a probabilistic norm at every vector and real parameter. -/
theorem le_one (hϑ : IsProbabilisticNorm ϑ T) (x : X) (t : ℝ) : ϑ x t ≤ 1 :=
  (hϑ.distFun x).le_one t

/-- Values of a probabilistic norm always lie in `[0, 1]`. -/
theorem mem_Icc (hϑ : IsProbabilisticNorm ϑ T) (x : X) (t : ℝ) : ϑ x t ∈ Set.Icc (0 : ℝ) 1 :=
  (hϑ.distFun x).mem_Icc t

/-- Monotonicity of `ϑ x` in the real parameter. -/
theorem monotone (hϑ : IsProbabilisticNorm ϑ T) (x : X) : Monotone (ϑ x) :=
  (hϑ.distFun x).monotone

/-- Left-continuity of `ϑ x` at every real parameter. -/
theorem continuousWithinAt_Iic (hϑ : IsProbabilisticNorm ϑ T) (x : X) (t : ℝ) :
    ContinuousWithinAt (ϑ x) (Set.Iic t) t :=
  (hϑ.distFun x).continuousWithinAt_Iic t

/-- Asymptotic limit `0` as the parameter tends to `-∞`. -/
theorem tendsto_atBot (hϑ : IsProbabilisticNorm ϑ T) (x : X) :
    Filter.Tendsto (ϑ x) Filter.atBot (𝓝 0) :=
  (hϑ.distFun x).tendsto_atBot

/-- Asymptotic limit `1` as the parameter tends to `+∞`. -/
theorem tendsto_atTop (hϑ : IsProbabilisticNorm ϑ T) (x : X) :
    Filter.Tendsto (ϑ x) Filter.atTop (𝓝 1) :=
  (hϑ.distFun x).tendsto_atTop

/-- A probabilistic norm vanishes identically on `(-∞, 0]`. -/
theorem eq_zero_of_nonpos (hϑ : IsProbabilisticNorm ϑ T) (x : X) {t : ℝ} (ht : t ≤ 0) :
    ϑ x t = 0 :=
  le_antisymm ((hϑ.monotone x ht).trans_eq (hϑ.map_zero_param x)) (hϑ.nonneg x t)

/-- At `x = 0`, a probabilistic norm equals `1` for every strictly positive parameter. -/
theorem zero_apply_pos (hϑ : IsProbabilisticNorm ϑ T) {t : ℝ} (ht : 0 < t) : ϑ 0 t = 1 :=
  (hϑ.forall_pos_eq_one_iff 0).mpr rfl t ht

/-- Negation invariance: $\vartheta(-x, t) = \vartheta(x, t)$ for all $x$ and $t$. -/
theorem neg_apply (hϑ : IsProbabilisticNorm ϑ T) (x : X) (t : ℝ) : ϑ (-x) t = ϑ x t := by
  by_cases ht : t ≤ 0
  · rw [hϑ.eq_zero_of_nonpos (-x) ht, hϑ.eq_zero_of_nonpos x ht]
  · have ht_pos : 0 < t := lt_of_not_ge ht
    have hneg : (-x : X) = (-1 : ℝ) • x := by simp
    rw [hneg, hϑ.smul_apply (-1) (by norm_num) x ht_pos]
    norm_num

/-- Symmetry of differences: $\vartheta(x - y, t) = \vartheta(y - x, t)$. -/
theorem sub_comm (hϑ : IsProbabilisticNorm ϑ T) (x y : X) (t : ℝ) :
    ϑ (x - y) t = ϑ (y - x) t := by
  rw [← neg_sub y x, hϑ.neg_apply]

/-- Every nonzero vector `x ≠ 0` satisfies `ϑ x t < 1` at some `t > 0`. -/
theorem exists_lt_one_of_ne_zero (hϑ : IsProbabilisticNorm ϑ T) {x : X} (hx : x ≠ 0) :
    ∃ t > 0, ϑ x t < 1 := by
  have hnot : ¬ ∀ t > 0, ϑ x t = 1 := mt (hϑ.forall_pos_eq_one_iff x).mp hx
  push Not at hnot
  rcases hnot with ⟨t, ht, hne⟩
  exact ⟨t, ht, lt_of_le_of_ne (hϑ.le_one x t) hne⟩

/-- Symmetrized parameter order for Šerstnev's triangle inequality. -/
theorem triangle_add (hϑ : IsProbabilisticNorm ϑ T) (x y : X) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    (T ((hϑ.distFun x).unitVal s) ((hϑ.distFun y).unitVal t) : ℝ) ≤ ϑ (x + y) (s + t) := by
  simpa [add_comm] using hϑ.triangle x y ht hs

/-- Equal-parameter specialization of the triangle inequality at radius `t ≥ 0`. -/
theorem triangle_self (hϑ : IsProbabilisticNorm ϑ T) (x y : X) {t : ℝ} (ht : 0 ≤ t) :
    (T ((hϑ.distFun x).unitVal t) ((hϑ.distFun y).unitVal t) : ℝ) ≤ ϑ (x + y) (2 * t) := by
  simpa [two_mul] using hϑ.triangle x y ht ht

/-- Threshold form of the triangle inequality: for every $\lambda \in (0, 1)$, there exists
$s \in (0, 1)$ such that $1 - s < \vartheta(x, t)$ and $1 - s < \vartheta(y, r)$ ($t, r \ge 0$)
imply $1 - \lambda < \vartheta(x + y, t + r)$. -/
theorem triangle_lt (hϑ : IsProbabilisticNorm ϑ T) {lam : ℝ} (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ s ∈ Set.Ioo (0 : ℝ) 1,
      ∀ (x y : X) {t r : ℝ}, 0 ≤ t → 0 ≤ r →
        1 - s < ϑ x t → 1 - s < ϑ y r → 1 - lam < ϑ (x + y) (t + r) := by
  rcases hϑ.continuous_tNorm.exists_Ioo_lt_one_sub hlam with ⟨s, hs, hT⟩
  refine ⟨s, hs, fun x y {t r} ht hr hx hy ↦ ?_⟩
  have h1 : 1 - lam < (T ((hϑ.distFun x).unitVal t) ((hϑ.distFun y).unitVal r) : ℝ) :=
    hT _ _ hx hy
  have h2 := hϑ.triangle x y hr ht
  rw [add_comm r t] at h2
  exact h1.trans_le h2

/-- Monotonicity in the triangular norm: if $T' \le T$ and $T'$ is continuous, any `T`-probabilistic
norm is also a `T'`-probabilistic norm. -/
theorem mono_tNorm {T' : TNorm} (hle : T' ≤ T) (hT' : PaperLib.TNorm.IsContinuous T')
    (hϑ : IsProbabilisticNorm ϑ T) : IsProbabilisticNorm ϑ T' where
  distFun := hϑ.distFun
  continuous_tNorm := hT'
  map_zero_param := hϑ.map_zero_param
  forall_pos_eq_one_iff := hϑ.forall_pos_eq_one_iff
  smul_apply := hϑ.smul_apply
  triangle x y {s t} hs ht :=
    (Subtype.coe_le_coe.mpr
      (hle ((hϑ.distFun x).unitVal t) ((hϑ.distFun y).unitVal s))).trans
      (hϑ.triangle x y hs ht)

end Calculus

end IsProbabilisticNorm

/-! ### Negative Witnesses -/

/-- No functional can form a probabilistic normed space under the discontinuous drastic t-norm. -/
theorem not_isProbabilisticNorm_drastic {X : Type*} [AddCommGroup X] [Module ℝ X]
    (ϑ : X → ℝ → ℝ) : ¬ IsProbabilisticNorm ϑ TNorm.drastic :=
  fun h ↦ PaperLib.TNorm.not_isContinuous_drastic h.continuous_tNorm

/-- The identically zero functional fails `IsProbabilisticNorm` for every triangular norm. -/
theorem not_isProbabilisticNorm_const_zero {X : Type*} [AddCommGroup X] [Module ℝ X]
    (T : TNorm) : ¬ IsProbabilisticNorm (fun (_ : X) (_ : ℝ) ↦ (0 : ℝ)) T := by
  intro h
  have h01 : (0 : ℝ) = 1 := tendsto_nhds_unique tendsto_const_nhds (h.tendsto_atTop 0)
  norm_num at h01

end PaperLib.ProbabilisticNorm
