module

public import Mathlib.Dynamics.FixedPoints.Topology
public import Mathlib.Topology.MetricSpace.Contracting

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Geometric Step-Decay Bounds and Maia's Two-Metric Fixed-Point Theorem

Geometric step-decay sequences and quantitative orbit error bounds on pseudometric spaces,
together with Maia's two-metric fixed-point theorem and its incomplete-metric separating witness.

## Main declarations

- `step_seq_add_le`, `cauchySeq_of_step_decay`, `apriori_dist_le_of_step_decay`,
  `aposteriori_dist_le_of_step_decay`, `dist_add_sub_one_le_of_step_decay`: Cauchy convergence and
  error bounds for geometrically decaying step sequences.
- `IsMaiaContraction`, `IsMaiaContraction.fixedPoint`, `maiaBrokenMetric`, `maiaWitnessMap`:
  Maia's two-metric fixed-point theorem, error bounds, and incomplete-metric witness.

## References

* Vasile Berinde, Mădălina Păcurar, *Recent developments in the fixed point theory of enriched
  contractive mappings. A survey*, arXiv:2404.04928 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

section GeometricStepDecay

open Filter Function
open scoped Topology NNReal

variable {X : Type*} [PseudoMetricSpace X]

/-- If $(s_n)_{n \ge 0}$ satisfies $s_{n+1} \le \delta s_n$ for all $n \in \mathbb{N}$ with
$\delta \ge 0$, then $s_{m+j} \le \delta^j s_m$ for all $m, j \in \mathbb{N}$. -/
theorem step_seq_add_le {s : ℕ → ℝ} {δ : ℝ} (hδ₀ : 0 ≤ δ) (hs : ∀ n, s (n + 1) ≤ δ * s n)
    (m j : ℕ) : s (m + j) ≤ δ ^ j * s m := by
  induction j with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc, pow_succ', mul_assoc]
    exact (hs (m + k)).trans (mul_le_mul_of_nonneg_left ih hδ₀)

/-- Any sequence $(x_n)_{n \ge 0}$ in a pseudometric space whose consecutive distances are
dominated by $(s_n)_{n \ge 0}$ with $s_{n+1} \le \delta s_n$ and $\delta \in [0, 1)$ is Cauchy. -/
theorem cauchySeq_of_step_decay {x : ℕ → X} {s : ℕ → ℝ} {δ : ℝ} (hδ₀ : 0 ≤ δ) (hδ₁ : δ < 1)
    (hdist : ∀ n, dist (x n) (x (n + 1)) ≤ s n) (hs : ∀ n, s (n + 1) ≤ δ * s n) :
    CauchySeq x := by
  refine cauchySeq_of_le_geometric δ (s 0) hδ₁ fun n ↦ ?_
  calc dist (x n) (x (n + 1)) ≤ s (0 + n) := by simpa using hdist n
    _ ≤ δ ^ n * s 0 := step_seq_add_le hδ₀ hs 0 n
    _ = s 0 * δ ^ n := mul_comm _ _

/-- If $(x_n)_{n \ge 0}$ converges to $p$ and $d(x_k, x_{k+1}) \le s_k$ with $s_{k+1} \le \delta
s_k$ for $\delta \in [0, 1)$, then $d(x_n, p) \le s_n / (1 - \delta)$. -/
theorem dist_le_div_one_sub_of_step_decay {x : ℕ → X} {s : ℕ → ℝ} {δ : ℝ} {p : X} (hδ₀ : 0 ≤ δ)
    (hδ₁ : δ < 1) (hdist : ∀ k, dist (x k) (x (k + 1)) ≤ s k) (hs : ∀ k, s (k + 1) ≤ δ * s k)
    (hp : Tendsto x atTop (𝓝 p)) (n : ℕ) : dist (x n) p ≤ s n / (1 - δ) := by
  have hshift : Tendsto (fun k ↦ x (n + k)) atTop (𝓝 p) := by
    simpa only [Nat.add_comm] using (tendsto_add_atTop_iff_nat n).mpr hp
  refine dist_le_of_le_geometric_of_tendsto₀ δ (s n) hδ₁ (fun k ↦ ?_) hshift
  calc dist (x (n + k)) (x (n + (k + 1)))
      = dist (x (n + k)) (x (n + k + 1)) := by rw [Nat.add_assoc]
    _ ≤ s (n + k) := hdist (n + k)
    _ ≤ δ ^ k * s n := step_seq_add_le hδ₀ hs n k
    _ = s n * δ ^ k := mul_comm _ _

/-- A priori error bound $d(x_n, p) \le \frac{\delta^n}{1 - \delta} s_0$ for a convergent sequence
with geometrically decaying step bounds. -/
theorem apriori_dist_le_of_step_decay {x : ℕ → X} {s : ℕ → ℝ} {δ : ℝ} {p : X} (hδ₀ : 0 ≤ δ)
    (hδ₁ : δ < 1) (hdist : ∀ k, dist (x k) (x (k + 1)) ≤ s k) (hs : ∀ k, s (k + 1) ≤ δ * s k)
    (hp : Tendsto x atTop (𝓝 p)) (n : ℕ) : dist (x n) p ≤ δ ^ n / (1 - δ) * s 0 := by
  have hpos : 0 < 1 - δ := sub_pos.mpr hδ₁
  calc dist (x n) p ≤ s (0 + n) / (1 - δ) := by
        simpa using dist_le_div_one_sub_of_step_decay hδ₀ hδ₁ hdist hs hp n
    _ ≤ (δ ^ n * s 0) / (1 - δ) := div_le_div_of_nonneg_right (step_seq_add_le hδ₀ hs 0 n) hpos.le
    _ = δ ^ n / (1 - δ) * s 0 := by ring

/-- Unified $(n, i)$-step error bound $d(x_{n+i-1}, p) \le \frac{\delta^i}{1 - \delta} s_{n-1}$
for $n \ge 1$ and $i \in \mathbb{N}$. -/
theorem dist_add_sub_one_le_of_step_decay {x : ℕ → X} {s : ℕ → ℝ} {δ : ℝ} {p : X} (hδ₀ : 0 ≤ δ)
    (hδ₁ : δ < 1) (hdist : ∀ k, dist (x k) (x (k + 1)) ≤ s k) (hs : ∀ k, s (k + 1) ≤ δ * s k)
    (hp : Tendsto x atTop (𝓝 p)) {n : ℕ} (hn : 1 ≤ n) (i : ℕ) :
    dist (x (n + i - 1)) p ≤ δ ^ i / (1 - δ) * s (n - 1) := by
  have hpos : 0 < 1 - δ := sub_pos.mpr hδ₁
  have hidx : n + i - 1 = (n - 1) + i := by omega
  calc dist (x (n + i - 1)) p
      ≤ s (n + i - 1) / (1 - δ) :=
        dist_le_div_one_sub_of_step_decay hδ₀ hδ₁ hdist hs hp (n + i - 1)
    _ = s ((n - 1) + i) / (1 - δ) := by rw [hidx]
    _ ≤ (δ ^ i * s (n - 1)) / (1 - δ) :=
        div_le_div_of_nonneg_right (step_seq_add_le hδ₀ hs (n - 1) i) hpos.le
    _ = δ ^ i / (1 - δ) * s (n - 1) := by ring

/-- Subtractive $(n, i)$-step error bound $d(x_n, p) \le \frac{\delta^i}{1 - \delta} s_{n-i}$ for
$i \le n$. -/
theorem dist_le_of_le_of_step_decay {x : ℕ → X} {s : ℕ → ℝ} {δ : ℝ} {p : X} (hδ₀ : 0 ≤ δ)
    (hδ₁ : δ < 1) (hdist : ∀ k, dist (x k) (x (k + 1)) ≤ s k) (hs : ∀ k, s (k + 1) ≤ δ * s k)
    (hp : Tendsto x atTop (𝓝 p)) {n i : ℕ} (hi : i ≤ n) :
    dist (x n) p ≤ δ ^ i / (1 - δ) * s (n - i) := by
  have hpos : 0 < 1 - δ := sub_pos.mpr hδ₁
  calc dist (x n) p ≤ s n / (1 - δ) := dist_le_div_one_sub_of_step_decay hδ₀ hδ₁ hdist hs hp n
    _ = s ((n - i) + i) / (1 - δ) := by rw [Nat.sub_add_cancel hi]
    _ ≤ (δ ^ i * s (n - i)) / (1 - δ) :=
        div_le_div_of_nonneg_right (step_seq_add_le hδ₀ hs (n - i) i) hpos.le
    _ = δ ^ i / (1 - δ) * s (n - i) := by ring

/-- A posteriori error bound $d(x_n, p) \le \frac{\delta}{1 - \delta} s_{n-1}$ for $n \ge 1$. -/
theorem aposteriori_dist_le_of_step_decay {x : ℕ → X} {s : ℕ → ℝ} {δ : ℝ} {p : X} (hδ₀ : 0 ≤ δ)
    (hδ₁ : δ < 1) (hdist : ∀ k, dist (x k) (x (k + 1)) ≤ s k) (hs : ∀ k, s (k + 1) ≤ δ * s k)
    (hp : Tendsto x atTop (𝓝 p)) {n : ℕ} (hn : 1 ≤ n) :
    dist (x n) p ≤ δ / (1 - δ) * s (n - 1) := by
  simpa using dist_le_of_le_of_step_decay hδ₀ hδ₁ hdist hs hp hn

/-- Subtractive $(n, i)$-step iterate bound $d(T^{[n]}(x_0), p) \le \frac{K^i}{1 - K}
d(T^{[n-i+1]}(x_0), T^{[n-i]}(x_0))$ for a Banach `ContractingWith` map when $i \le n$. -/
theorem _root_.ContractingWith.dist_iterate_fixedPoint_le_of_le {Y : Type*} [MetricSpace Y]
    [Nonempty Y] [CompleteSpace Y] {K : ℝ≥0} {T : Y → Y} (hT : ContractingWith K T) (x₀ : Y)
    {n i : ℕ} (hi : i ≤ n) :
    dist (T^[n] x₀) (hT.fixedPoint T) ≤
      (K : ℝ) ^ i / (1 - (K : ℝ)) * dist (T^[n - i + 1] x₀) (T^[n - i] x₀) := by
  have hstep : ∀ k, dist (T^[k + 1] x₀) (T^[k + 2] x₀) ≤
      (K : ℝ) * dist (T^[k] x₀) (T^[k + 1] x₀) :=
    fun k ↦ by simpa only [iterate_succ_apply'] using hT.dist_le_mul (T^[k] x₀) (T^[k + 1] x₀)
  have hle := dist_le_of_le_of_step_decay K.coe_nonneg (NNReal.coe_lt_one.mpr hT.1)
    (fun _ ↦ le_rfl) hstep (hT.tendsto_iterate_fixedPoint x₀) hi
  rwa [dist_comm (T^[n - i] x₀)] at hle

/-- Sharp a posteriori iterate bound $d(T^{[n]}(x_0), p) \le \frac{K}{1 - K} d(T^{[n]}(x_0),
T^{[n-1]}(x_0))$ for a Banach `ContractingWith` map when $n \ge 1$. -/
theorem _root_.ContractingWith.aposteriori_dist_iterate_fixedPoint_le_mul {Y : Type*}
    [MetricSpace Y] [Nonempty Y] [CompleteSpace Y] {K : ℝ≥0} {T : Y → Y}
    (hT : ContractingWith K T) (x₀ : Y) {n : ℕ} (hn : 1 ≤ n) :
    dist (T^[n] x₀) (hT.fixedPoint T) ≤
      (K : ℝ) / (1 - (K : ℝ)) * dist (T^[n] x₀) (T^[n - 1] x₀) := by
  simpa [Nat.sub_add_cancel hn] using hT.dist_iterate_fixedPoint_le_of_le x₀ hn

/-- Unified $(n, i)$-step iterate bound $d(T^{[n+i-1]}(x_0), p) \le \frac{K^i}{1 - K}
d(T^{[n]}(x_0), T^{[n-1]}(x_0))$ for a Banach `ContractingWith` map when $n \ge 1$. -/
theorem _root_.ContractingWith.dist_iterate_add_sub_one_fixedPoint_le {Y : Type*} [MetricSpace Y]
    [Nonempty Y] [CompleteSpace Y] {K : ℝ≥0} {T : Y → Y} (hT : ContractingWith K T) (x₀ : Y)
    {n : ℕ} (hn : 1 ≤ n) (i : ℕ) :
    dist (T^[n + i - 1] x₀) (hT.fixedPoint T) ≤
      (K : ℝ) ^ i / (1 - (K : ℝ)) * dist (T^[n] x₀) (T^[n - 1] x₀) := by
  have hstep : ∀ k, dist (T^[k + 1] x₀) (T^[k + 2] x₀) ≤
      (K : ℝ) * dist (T^[k] x₀) (T^[k + 1] x₀) :=
    fun k ↦ by simpa only [iterate_succ_apply'] using hT.dist_le_mul (T^[k] x₀) (T^[k + 1] x₀)
  have hle := dist_add_sub_one_le_of_step_decay K.coe_nonneg (NNReal.coe_lt_one.mpr hT.1)
    (fun _ ↦ le_rfl) hstep (hT.tendsto_iterate_fixedPoint x₀) hn i
  rw [Nat.sub_add_cancel hn, dist_comm (T^[n - 1] x₀)] at hle; exact hle

/-- Right-hand jump discontinuity criterion on $\mathbb{R}$: if $f(x_0 + 1/(n+1)) = y \ne f(x_0)$
for all $n \in \mathbb{N}$, then $f$ is not continuous on $\mathbb{R}$. -/
theorem not_continuous_of_right_seq_eq {f : ℝ → ℝ} {x₀ y : ℝ}
    (hseq : ∀ n : ℕ, f (x₀ + 1 / ((n : ℝ) + 1)) = y) (hne : y ≠ f x₀) : ¬ Continuous f := by
  intro hcont
  have hu : Tendsto (fun n : ℕ ↦ x₀ + 1 / ((n : ℝ) + 1)) atTop (𝓝 x₀) := by
    simpa using (tendsto_const_nhds (x := x₀)).add tendsto_one_div_add_atTop_nhds_zero_nat
  have hlim := (hcont.tendsto x₀).comp hu
  have heq : (f ∘ fun n : ℕ ↦ x₀ + 1 / ((n : ℝ) + 1)) = fun _ ↦ y := funext hseq
  rw [heq] at hlim
  exact hne (tendsto_nhds_unique tendsto_const_nhds hlim)

end GeometricStepDecay

section MaiaTwoMetric

open Set Filter Function
open scoped Topology NNReal

/-- A self-mapping $T : X \to X$ is a *Maia two-metric contraction* with respect to a metric $d$,
a dominating metric $\rho$, and constant $c \in [0, 1)$ if $d(x, y) \le \rho(x, y)$ for all
$x, y \in X$, $T$ is continuous with respect to $d$, and $\rho(Tx, Ty) \le c \, \rho(x, y)$ for
all $x, y \in X$. -/
def IsMaiaContraction {X : Type*} (md mρ : MetricSpace X) (c : ℝ) (T : X → X) : Prop :=
  0 ≤ c ∧ c < 1 ∧ (∀ x y, md.dist x y ≤ mρ.dist x y) ∧
    Continuous[md.toUniformSpace.toTopologicalSpace, md.toUniformSpace.toTopologicalSpace] T ∧
    ∀ x y, mρ.dist (T x) (T y) ≤ c * mρ.dist x y

/-- Unfolding characterization of `IsMaiaContraction md mρ c T`. -/
@[grind =]
lemma isMaiaContraction_iff {X : Type*} {md mρ : MetricSpace X} {c : ℝ} {T : X → X} :
    IsMaiaContraction md mρ c T ↔ 0 ≤ c ∧ c < 1 ∧ (∀ x y, md.dist x y ≤ mρ.dist x y) ∧
      Continuous[md.toUniformSpace.toTopologicalSpace, md.toUniformSpace.toTopologicalSpace] T ∧
      ∀ x y, mρ.dist (T x) (T y) ≤ c * mρ.dist x y :=
  Iff.rfl

/-- Uniqueness of fixed points for any map strictly contractive with respect to a metric $\rho$. -/
theorem eq_of_isFixedPt_of_metric_contraction {X : Type*} (mρ : MetricSpace X) {c : ℝ} {T : X → X}
    (hc₁ : c < 1) (hT : ∀ x y, mρ.dist (T x) (T y) ≤ c * mρ.dist x y) {p q : X}
    (hp : IsFixedPt T p) (hq : IsFixedPt T q) : p = q := by
  let : MetricSpace X := mρ
  have hle : mρ.dist p q ≤ c * mρ.dist p q := by
    calc mρ.dist p q = mρ.dist (T p) (T q) := by rw [hp.eq, hq.eq]
      _ ≤ c * mρ.dist p q := hT p q
  exact dist_le_zero.mp (by nlinarith [dist_nonneg (x := p) (y := q)])

namespace IsMaiaContraction

variable {X : Type*} {md mρ : MetricSpace X} {c : ℝ} {T : X → X}

/-- Bridge from a `ContractingWith` hypothesis in $(X, \rho)$ to `IsMaiaContraction`. -/
theorem of_contractingWith {K : ℝ≥0} (hle : ∀ x y, md.dist x y ≤ mρ.dist x y)
    (hcont :
      Continuous[md.toUniformSpace.toTopologicalSpace, md.toUniformSpace.toTopologicalSpace] T)
    (hK : @ContractingWith X mρ.toEMetricSpace K T) : IsMaiaContraction md mρ K T := by
  let : MetricSpace X := mρ
  exact ⟨K.coe_nonneg, NNReal.coe_lt_one.mpr hK.1, hle, hcont, hK.dist_le_mul⟩

/-- At most one fixed point exists for a Maia two-metric contraction. -/
theorem eq_of_isFixedPt (h : IsMaiaContraction md mρ c T) {p q : X} (hp : IsFixedPt T p)
    (hq : IsFixedPt T q) : p = q :=
  eq_of_isFixedPt_of_metric_contraction mρ h.2.1 h.2.2.2.2 hp hq

/-- Geometric iterate contraction $\rho(T^{[n]} x, T^{[n]} y) \le c^n \rho(x, y)$ in $\rho$. -/
theorem metric_dist_iterate_le (h : IsMaiaContraction md mρ c T) (x y : X) (n : ℕ) :
    mρ.dist (T^[n] x) (T^[n] y) ≤ c ^ n * mρ.dist x y := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [iterate_succ_apply', iterate_succ_apply', pow_succ', mul_assoc]
    exact (h.2.2.2.2 _ _).trans (mul_le_mul_of_nonneg_left ih h.1)

/-- Every Picard orbit of a Maia two-metric contraction is a Cauchy sequence in $(X, d)$. -/
theorem cauchySeq_iterate (h : IsMaiaContraction md mρ c T) (x₀ : X) :
    @CauchySeq X ℕ md.toUniformSpace inferInstance (fun n ↦ T^[n] x₀) := by
  let : MetricSpace X := md
  exact cauchySeq_of_step_decay h.1 h.2.1 (fun k ↦ h.2.2.1 (T^[k] x₀) (T^[k + 1] x₀))
    (fun k ↦ by simpa only [iterate_succ_apply'] using h.2.2.2.2 (T^[k] x₀) (T^[k + 1] x₀))

/-- Maia's two-metric fixed-point theorem: if $(X, d)$ is a nonempty complete metric space,
$\rho$ is a metric on $X$ with $d \le \rho$, $T$ is $d$-continuous, and $T$ is a $c$-contraction
in $\rho$ for $c \in [0, 1)$, then $T$ admits a unique fixed point in $X$. -/
theorem existsUnique_fixedPt [Nonempty X] (h : IsMaiaContraction md mρ c T)
    (hcomp : @CompleteSpace X md.toUniformSpace) : ∃! p : X, IsFixedPt T p := by
  let : MetricSpace X := md
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨p, hp⟩ := cauchySeq_tendsto_of_complete (h.cauchySeq_iterate x₀)
  have hcont : Continuous T := h.2.2.2.1
  have hfp : IsFixedPt T p := isFixedPt_of_tendsto_iterate hp hcont.continuousAt
  exact ⟨p, hfp, fun q hq ↦ h.eq_of_isFixedPt hq hfp⟩

/-- Distinguished unique fixed point of a Maia two-metric contraction on $(X, d)$. -/
noncomputable def fixedPoint [Nonempty X] (h : IsMaiaContraction md mρ c T)
    (hcomp : @CompleteSpace X md.toUniformSpace) : X :=
  (h.existsUnique_fixedPt hcomp).choose

/-- Explicit definition of `IsMaiaContraction.fixedPoint`. -/
lemma fixedPoint_def [Nonempty X] (h : IsMaiaContraction md mρ c T)
    (hcomp : @CompleteSpace X md.toUniformSpace) :
    h.fixedPoint hcomp = (h.existsUnique_fixedPt hcomp).choose :=
  rfl

/-- `IsMaiaContraction.fixedPoint` is a fixed point of $T$. -/
theorem isFixedPt_fixedPoint [Nonempty X] (h : IsMaiaContraction md mρ c T)
    (hcomp : @CompleteSpace X md.toUniformSpace) : IsFixedPt T (h.fixedPoint hcomp) :=
  (h.existsUnique_fixedPt hcomp).choose_spec.1

/-- Applying $T$ to `IsMaiaContraction.fixedPoint` returns `IsMaiaContraction.fixedPoint`. -/
theorem apply_fixedPoint [Nonempty X] (h : IsMaiaContraction md mρ c T)
    (hcomp : @CompleteSpace X md.toUniformSpace) : T (h.fixedPoint hcomp) = h.fixedPoint hcomp :=
  h.isFixedPt_fixedPoint hcomp

/-- Uniqueness characterization of `IsMaiaContraction.fixedPoint`. -/
theorem eq_fixedPoint_of_isFixedPt [Nonempty X] (h : IsMaiaContraction md mρ c T)
    (hcomp : @CompleteSpace X md.toUniformSpace) {q : X} (hq : IsFixedPt T q) :
    q = h.fixedPoint hcomp :=
  (h.existsUnique_fixedPt hcomp).choose_spec.2 q hq

/-- The fixed-point set of a Maia two-metric contraction is the singleton of
`IsMaiaContraction.fixedPoint`. -/
theorem fixedPoints_eq_singleton [Nonempty X] (h : IsMaiaContraction md mρ c T)
    (hcomp : @CompleteSpace X md.toUniformSpace) : fixedPoints T = {h.fixedPoint hcomp} :=
  Set.ext fun _ ↦
    ⟨fun hq ↦ h.eq_fixedPoint_of_isFixedPt hcomp hq,
      fun hq ↦ hq.symm ▸ h.isFixedPt_fixedPoint hcomp⟩

/-- Geometric bound $d(T^{[n]}(x_0), p) \le c^n \rho(x_0, p)$ for a Maia two-metric contraction. -/
theorem dist_iterate_le_pow_mul [Nonempty X] (h : IsMaiaContraction md mρ c T)
    (hcomp : @CompleteSpace X md.toUniformSpace) (x₀ : X) (n : ℕ) :
    md.dist (T^[n] x₀) (h.fixedPoint hcomp) ≤ c ^ n * mρ.dist x₀ (h.fixedPoint hcomp) := by
  calc md.dist (T^[n] x₀) (h.fixedPoint hcomp)
      = md.dist (T^[n] x₀) (T^[n] (h.fixedPoint hcomp)) := by
        rw [(h.isFixedPt_fixedPoint hcomp).iterate n]
    _ ≤ mρ.dist (T^[n] x₀) (T^[n] (h.fixedPoint hcomp)) := h.2.2.1 _ _
    _ ≤ c ^ n * mρ.dist x₀ (h.fixedPoint hcomp) :=
        h.metric_dist_iterate_le x₀ (h.fixedPoint hcomp) n

/-- Every Picard orbit $T^{[n]}(x_0)$ converges in $(X, d)$ to `IsMaiaContraction.fixedPoint`. -/
theorem tendsto_iterate [Nonempty X] (h : IsMaiaContraction md mρ c T)
    (hcomp : @CompleteSpace X md.toUniformSpace) (x₀ : X) :
    Tendsto (fun n ↦ T^[n] x₀) atTop
      (@nhds X md.toUniformSpace.toTopologicalSpace (h.fixedPoint hcomp)) := by
  let : MetricSpace X := md
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ ↦ dist_nonneg) (h.dist_iterate_le_pow_mul hcomp x₀) ?_
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one h.1 h.2.1).mul_const _

/-- A priori error bound $d(T^{[n]}(x_0), p) \le \frac{c^n}{1 - c} \rho(x_0, Tx_0)$. -/
theorem apriori_dist_iterate_le [Nonempty X] (h : IsMaiaContraction md mρ c T)
    (hcomp : @CompleteSpace X md.toUniformSpace) (x₀ : X) (n : ℕ) :
    md.dist (T^[n] x₀) (h.fixedPoint hcomp) ≤ c ^ n / (1 - c) * mρ.dist x₀ (T x₀) := by
  let : MetricSpace X := md
  exact apriori_dist_le_of_step_decay h.1 h.2.1 (fun k ↦ h.2.2.1 (T^[k] x₀) (T^[k + 1] x₀))
    (fun k ↦ by simpa only [iterate_succ_apply'] using h.2.2.2.2 (T^[k] x₀) (T^[k + 1] x₀))
    (h.tendsto_iterate hcomp x₀) n

/-- Subtractive $(n, i)$-step error bound for Maia's two-metric theorem ($i \le n$). -/
theorem dist_iterate_le_of_le [Nonempty X] (h : IsMaiaContraction md mρ c T)
    (hcomp : @CompleteSpace X md.toUniformSpace) (x₀ : X) {n i : ℕ} (hi : i ≤ n) :
    md.dist (T^[n] x₀) (h.fixedPoint hcomp) ≤
      c ^ i / (1 - c) * mρ.dist (T^[n - i + 1] x₀) (T^[n - i] x₀) := by
  let : MetricSpace X := md
  have hle := dist_le_of_le_of_step_decay h.1 h.2.1 (fun k ↦ h.2.2.1 (T^[k] x₀) (T^[k + 1] x₀))
    (fun k ↦ by simpa only [iterate_succ_apply'] using h.2.2.2.2 (T^[k] x₀) (T^[k + 1] x₀))
    (h.tendsto_iterate hcomp x₀) hi
  rwa [mρ.dist_comm (T^[n - i] x₀)] at hle

/-- A posteriori error bound $d(T^{[n]}(x_0), p) \le \frac{c}{1 - c} \rho(T^{[n]}(x_0),
T^{[n-1]}(x_0))$ for Maia's two-metric theorem ($n \ge 1$). -/
theorem aposteriori_dist_iterate_le [Nonempty X] (h : IsMaiaContraction md mρ c T)
    (hcomp : @CompleteSpace X md.toUniformSpace) (x₀ : X) {n : ℕ} (hn : 1 ≤ n) :
    md.dist (T^[n] x₀) (h.fixedPoint hcomp) ≤
      c / (1 - c) * mρ.dist (T^[n] x₀) (T^[n - 1] x₀) := by
  simpa [Nat.sub_add_cancel hn] using h.dist_iterate_le_of_le hcomp x₀ hn

/-- Additive $(n, i)$-step error bound for Maia's two-metric theorem ($n \ge 1$). -/
theorem dist_iterate_add_sub_one_le [Nonempty X] (h : IsMaiaContraction md mρ c T)
    (hcomp : @CompleteSpace X md.toUniformSpace) (x₀ : X) {n : ℕ} (hn : 1 ≤ n) (i : ℕ) :
    md.dist (T^[n + i - 1] x₀) (h.fixedPoint hcomp) ≤
      c ^ i / (1 - c) * mρ.dist (T^[n] x₀) (T^[n - 1] x₀) := by
  let : MetricSpace X := md
  have hle := dist_add_sub_one_le_of_step_decay h.1 h.2.1
    (fun k ↦ h.2.2.1 (T^[k] x₀) (T^[k + 1] x₀))
    (fun k ↦ by simpa only [iterate_succ_apply'] using h.2.2.2.2 (T^[k] x₀) (T^[k + 1] x₀))
    (h.tendsto_iterate hcomp x₀) hn i
  rw [Nat.sub_add_cancel hn, mρ.dist_comm (T^[n - 1] x₀)] at hle; exact hle

end IsMaiaContraction

/-- Standalone formulation of Maia's two-metric fixed-point theorem with unbundled hypotheses. -/
theorem existsUnique_fixedPt_of_dist_le_metric {X : Type*} [Nonempty X] (md mρ : MetricSpace X)
    (hcomp : @CompleteSpace X md.toUniformSpace) {c : ℝ} {T : X → X} (hc₀ : 0 ≤ c) (hc₁ : c < 1)
    (hle : ∀ x y, md.dist x y ≤ mρ.dist x y)
    (hcont :
      Continuous[md.toUniformSpace.toTopologicalSpace, md.toUniformSpace.toTopologicalSpace] T)
    (hT : ∀ x y, mρ.dist (T x) (T y) ≤ c * mρ.dist x y) : ∃! p : X, IsFixedPt T p :=
  IsMaiaContraction.existsUnique_fixedPt ⟨hc₀, hc₁, hle, hcont, hT⟩ hcomp

/-- Piecewise affine strictly increasing embedding $f : \mathbb{R} \to \mathbb{R}$ given by
$f(x) = x$ for $x \le 0$ and $f(x) = 4x + 1$ for $x > 0$. -/
noncomputable def maiaEmbed (x : ℝ) : ℝ := if x ≤ 0 then x else 4 * x + 1

/-- Explicit unfolding formula for `maiaEmbed`. -/
lemma maiaEmbed_def : maiaEmbed = fun x : ℝ ↦ if x ≤ 0 then x else 4 * x + 1 := rfl

/-- Evaluation formula for `maiaEmbed x`. -/
@[simp, grind =]
lemma maiaEmbed_apply (x : ℝ) : maiaEmbed x = if x ≤ 0 then x else 4 * x + 1 := rfl

/-- On $(-\infty, 0]$, `maiaEmbed` acts as the identity. -/
lemma maiaEmbed_of_nonpos {x : ℝ} (hx : x ≤ 0) : maiaEmbed x = x := by
  rw [maiaEmbed_apply]; split_ifs; rfl

/-- On $(0, \infty)$, `maiaEmbed` equals $4 x + 1$. -/
lemma maiaEmbed_of_pos {x : ℝ} (hx : 0 < x) : maiaEmbed x = 4 * x + 1 := by
  rw [maiaEmbed_apply]; split_ifs <;> [linarith; rfl]

/-- The piecewise embedding `maiaEmbed` is injective on $\mathbb{R}$. -/
lemma maiaEmbed_injective : Injective maiaEmbed := by
  intro x y hxy; rw [maiaEmbed_apply, maiaEmbed_apply] at hxy
  split_ifs at hxy with hx hy hy <;> linarith

/-- Incomplete metric $\rho(x, y) = |f(x) - f(y)|$ on $\mathbb{R}$ induced by `maiaEmbed`,
dominating the standard Euclidean metric on $\mathbb{R}$. -/
@[instance_reducible]
noncomputable def maiaBrokenMetric : MetricSpace ℝ :=
  MetricSpace.induced maiaEmbed maiaEmbed_injective inferInstance

/-- Explicit definition of `maiaBrokenMetric`. -/
lemma maiaBrokenMetric_def :
    maiaBrokenMetric = MetricSpace.induced maiaEmbed maiaEmbed_injective inferInstance :=
  rfl

/-- Distance formula for `maiaBrokenMetric` in terms of `maiaEmbed`. -/
@[simp, grind =]
lemma maiaBrokenMetric_dist (x y : ℝ) :
    maiaBrokenMetric.dist x y = |maiaEmbed x - maiaEmbed y| :=
  rfl

/-- The Euclidean distance on $\mathbb{R}$ is dominated by `maiaBrokenMetric`. -/
theorem dist_le_maiaBrokenMetric (x y : ℝ) : dist x y ≤ maiaBrokenMetric.dist x y := by
  rw [Real.dist_eq, maiaBrokenMetric_dist, maiaEmbed_apply, maiaEmbed_apply]
  split_ifs with hx hy hy
  · exact le_rfl
  · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
  · rw [abs_of_pos (by linarith), abs_of_pos (by linarith)]; linarith
  · rw [show 4 * x + 1 - (4 * y + 1) = (4 : ℝ) * (x - y) by ring, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 4)]; linarith [abs_nonneg (x - y)]

/-- The metric space $(\mathbb{R}, \rho)$ given by `maiaBrokenMetric` is not complete. -/
theorem not_completeSpace_maiaBrokenMetric :
    ¬ @CompleteSpace ℝ maiaBrokenMetric.toUniformSpace := by
  have hgen : ∀ (α : Type) (f : α → ℝ) (hf : Injective f) (u : ℕ → α),
      Tendsto (fun n ↦ f (u n)) atTop (𝓝 (1 : ℝ)) → (∀ y, f y ≠ 1) →
      ¬ @CompleteSpace α (MetricSpace.induced f hf inferInstance).toUniformSpace := by
    intro α f hf u hlim hne hcomp; let : MetricSpace α := MetricSpace.induced f hf inferInstance
    have hcauchy : CauchySeq u := Metric.cauchySeq_iff.mpr fun ε hε ↦ by
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim (ε / 2) (half_pos hε)
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      calc dist (u m) (u n) = dist (f (u m)) (f (u n)) := rfl
        _ ≤ dist (f (u m)) 1 + dist 1 (f (u n)) := dist_triangle _ 1 _
        _ < ε := by rw [dist_comm 1]; linarith [hN m hm, hN n hn]
    obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hcauchy
    exact hne y (tendsto_nhds_unique
      (Metric.tendsto_nhds.mpr fun ε hε ↦ Metric.tendsto_nhds.mp hy ε hε) hlim)
  refine hgen ℝ maiaEmbed maiaEmbed_injective (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) ?_ fun y ↦ ?_
  · rw [show (fun n : ℕ ↦ maiaEmbed (1 / ((n : ℝ) + 1))) =
      fun n : ℕ ↦ 4 * (1 / ((n : ℝ) + 1)) + 1 from funext fun _ ↦ maiaEmbed_of_pos (by positivity)]
    simpa using ((tendsto_const_nhds (x := (4 : ℝ))).mul
      tendsto_one_div_add_atTop_nhds_zero_nat).add (tendsto_const_nhds (x := (1 : ℝ)))
  · rw [maiaEmbed_apply]; split_ifs <;> linarith

/-- Continuous map $T(x) = -2 \max(x, 0)$ on $\mathbb{R}$, witnessing Maia's two-metric theorem
with respect to `maiaBrokenMetric`. -/
def maiaWitnessMap (x : ℝ) : ℝ := -2 * max x 0

/-- Explicit unfolding formula for `maiaWitnessMap`. -/
lemma maiaWitnessMap_def : maiaWitnessMap = fun x : ℝ ↦ -2 * max x 0 := rfl

/-- Evaluation formula for `maiaWitnessMap x`. -/
@[simp, grind =]
lemma maiaWitnessMap_apply (x : ℝ) : maiaWitnessMap x = -2 * max x 0 := rfl

/-- `maiaWitnessMap` satisfies the hypotheses of Maia's two-metric fixed-point theorem on
$(\mathbb{R}, |\cdot|, \rho)$ with contraction factor $1 / 2$. -/
theorem isMaiaContraction_maiaWitnessMap :
    IsMaiaContraction (inferInstance : MetricSpace ℝ) maiaBrokenMetric (1 / 2) maiaWitnessMap := by
  have hcont : Continuous maiaWitnessMap := by
    rw [maiaWitnessMap_def]; exact continuous_const.mul (continuous_id.max continuous_const)
  refine ⟨by norm_num, by norm_num, dist_le_maiaBrokenMetric, hcont, fun x y ↦ ?_⟩
  have hTx : maiaWitnessMap x ≤ 0 := by rw [maiaWitnessMap_apply]; nlinarith [le_max_right x 0]
  have hTy : maiaWitnessMap y ≤ 0 := by rw [maiaWitnessMap_apply]; nlinarith [le_max_right y 0]
  rw [maiaBrokenMetric_dist, maiaBrokenMetric_dist, maiaEmbed_of_nonpos hTx,
    maiaEmbed_of_nonpos hTy, maiaWitnessMap_apply, maiaWitnessMap_apply]
  rcases le_or_gt x 0 with hx | hx <;> rcases le_or_gt y 0 with hy | hy
  · rw [max_eq_right hx, max_eq_right hy, maiaEmbed_of_nonpos hx, maiaEmbed_of_nonpos hy]; simp
  · rw [max_eq_right hx, max_eq_left hy.le, maiaEmbed_of_nonpos hx, maiaEmbed_of_pos hy]
    simp only [mul_zero, zero_sub]
    rw [abs_of_pos (by linarith), abs_of_neg (by linarith)]; linarith
  · rw [max_eq_left hx.le, max_eq_right hy, maiaEmbed_of_pos hx, maiaEmbed_of_nonpos hy]
    simp only [mul_zero, sub_zero]
    rw [abs_of_neg (by linarith), abs_of_pos (by linarith)]; linarith
  · rw [max_eq_left hx.le, max_eq_left hy.le, maiaEmbed_of_pos hx, maiaEmbed_of_pos hy,
      show -2 * x - -2 * y = (-2 : ℝ) * (x - y) by ring,
      show 4 * x + 1 - (4 * y + 1) = (4 : ℝ) * (x - y) by ring, abs_mul, abs_mul,
      abs_of_neg (by norm_num : (-2 : ℝ) < 0), abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    linarith [abs_nonneg (x - y)]

/-- `maiaWitnessMap` is not a Banach contraction with respect to the Euclidean metric on
$\mathbb{R}$. -/
theorem not_contractingWith_maiaWitnessMap (K : ℝ≥0) : ¬ ContractingWith K maiaWitnessMap := by
  intro hK; have h10 := hK.dist_le_mul 1 0; have hKlt : (K : ℝ) < 1 := NNReal.coe_lt_one.mpr hK.1
  norm_num [maiaWitnessMap_apply, Real.dist_eq] at h10; linarith

/-- Non-vacuity witness for `IsMaiaContraction` on a `Nontrivial` complete metric space whose
contractive metric is incomplete. -/
theorem exists_nontrivial_isMaiaContraction :
    ∃ (X : Type) (md mρ : MetricSpace X) (T : X → X),
      Nontrivial X ∧ @CompleteSpace X md.toUniformSpace ∧
        ¬ @CompleteSpace X mρ.toUniformSpace ∧ IsMaiaContraction md mρ (1 / 2) T :=
  ⟨ℝ, inferInstance, maiaBrokenMetric, maiaWitnessMap, inferInstance, inferInstance,
    not_completeSpace_maiaBrokenMetric, isMaiaContraction_maiaWitnessMap⟩

/-- The identity map on $\mathbb{R}$ is not a Maia two-metric contraction for any pair of metrics
and constant. -/
theorem not_isMaiaContraction_id (md mρ : MetricSpace ℝ) (c : ℝ) :
    ¬ IsMaiaContraction md mρ c (id : ℝ → ℝ) :=
  fun h ↦ zero_ne_one (h.eq_of_isFixedPt (isFixedPt_id 0) (isFixedPt_id 1))

/-- Non-tautology witness: there exists a self-mapping on $\mathbb{R}$ failing `IsMaiaContraction`
for every pair of metrics and contraction constant. -/
theorem exists_not_isMaiaContraction :
    ∃ T : ℝ → ℝ, ∀ md mρ c, ¬ IsMaiaContraction md mρ c T :=
  ⟨id, not_isMaiaContraction_id⟩

end MaiaTwoMetric
