module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.MetricSpace.Basic

/-!
# Metric-Preserving Functions via Monotonicity and Subadditivity

This module formalizes Corazza's elementary criterion for metric-preserving functions on the
nonnegative reals: a function $F : \mathbb{R} \to \mathbb{R}$ that vanishes only at $0$, is
monotone with respect to sums on the range of $\rho$, and is subadditive preserves the metric space
(and pseudometric space) axioms under post-composition $(x, y) \mapsto F(\rho(x, y))$.

We also formalize standard applications ($\sin$ on $[0, \pi / 2]$ and $x \mapsto 1 - e^{-x}$ on
$[0, \infty)$) together with a continuous piecewise-linear counterexample demonstrating that
subadditivity and zero separation without monotonicity do not preserve the triangle inequality.

## Main declarations

- `Metric.PreservingOn`: predicate bundling zero-separation, monotonicity on sum bounds, and
  subadditivity of $F$ on a set $S \subseteq \mathbb{R}$.
- `Metric.PreservingOn.nonneg`: automatic nonnegativity of $F$ on $S \cap [0, \infty)$ when
  $0 \in S$ and $F(0) = 0$.
- `MetricSpace.ofSubadditive`, `PseudoMetricSpace.ofSubadditive`: induced metric and pseudometric
  space structures $(x, y) \mapsto F(\rho(x, y))$.
- `MetricSpace.ofSubadditiveMonotone`, `PseudoMetricSpace.ofSubadditiveMonotone`: specialization
  to monotone subadditive functions on $[0, \infty)$.
- `Real.sin_le_sin_add_sin_of_le_add`: monotonicity-subadditivity bound for $\sin$ on
  $[0, \pi / 2]$.
- `Real.oneSubExpNeg`, `Real.oneSubExpNeg_subadditive`, `Real.oneSubExpNeg_strictMono`: properties
  of $F(x) = 1 - e^{-x}$ and `Metric.expTransformMetricSpace`.
- `Metric.nonmonotoneCounterexampleF`, `Metric.not_triangle_of_nonmonotone_subadditive`:
  counterexample showing monotonicity cannot be omitted from the metric-preservation theorem.
-/

public section

open Set

namespace Metric

/-- Predicate stating that $F : \mathbb{R} \to \mathbb{R}$ is metric-preserving on a subset
$S \subseteq \mathbb{R}$: it vanishes on $S$ only at $0$, respects sum bounds $c \le a + b$
for $a, b, c \in S$, and is subadditive on $S$. -/
structure PreservingOn (S : Set ℝ) (F : ℝ → ℝ) : Prop where
  /-- On $S$, $F(a) = 0$ if and only if $a = 0$. -/
  eq_zero_iff : ∀ a ∈ S, F a = 0 ↔ a = 0
  /-- Order compatibility with sums in $S$: $c \le a + b \implies F(c) \le F(a + b)$. -/
  mono_add : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, c ≤ a + b → F c ≤ F (a + b)
  /-- Subadditivity on $S$: $F(a + b) \le F(a) + F(b)$. -/
  subadd : ∀ a ∈ S, ∀ b ∈ S, F (a + b) ≤ F a + F b

/-- Automatic nonnegativity from zero vanishing, sum-bound monotonicity, and subadditivity:
since $0 \le a + a$ for $a \ge 0$, $0 = F(0) \le F(a + a) \le 2 F(a)$. -/
theorem nonneg_of_subadditive_zero {S : Set ℝ} {F : ℝ → ℝ}
    (h0 : (0 : ℝ) ∈ S) (hF0 : F 0 = 0)
    (hF_mono : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, c ≤ a + b → F c ≤ F (a + b))
    (hF_subadd : ∀ a ∈ S, ∀ b ∈ S, F (a + b) ≤ F a + F b)
    {a : ℝ} (haS : a ∈ S) (ha0 : 0 ≤ a) : 0 ≤ F a := by
  have h1 : F 0 ≤ F (a + a) := hF_mono a haS a haS 0 h0 (add_nonneg ha0 ha0)
  have h2 : F (a + a) ≤ F a + F a := hF_subadd a haS a haS
  linarith

/-- Nonnegativity on $S \cap [0, \infty)$ for any `Metric.PreservingOn S F` when $0 \in S$. -/
theorem PreservingOn.nonneg {S : Set ℝ} {F : ℝ → ℝ} (hF : PreservingOn S F)
    (h0 : (0 : ℝ) ∈ S) {a : ℝ} (haS : a ∈ S) (ha0 : 0 ≤ a) : 0 ≤ F a :=
  nonneg_of_subadditive_zero h0 ((hF.eq_zero_iff 0 h0).mpr rfl) hF.mono_add hF.subadd haS ha0

end Metric

namespace PseudoMetricSpace

/-- Given a pseudometric space $(X, \rho)$ whose distances take values in $S \subseteq \mathbb{R}$
and a function $F : \mathbb{R} \to \mathbb{R}$ vanishing at $0$ (when $0 \in S$), satisfying
$F(c) \le F(a + b)$ whenever $a, b, c \in S$ with $c \le a + b$, and subadditive on $S$, the
composition $(x, y) \mapsto F(\rho(x, y))$ defines a pseudometric space structure on $X$. -/
@[instance_reducible]
noncomputable def ofSubadditive {X : Type*} [PseudoMetricSpace X]
    (S : Set ℝ) (F : ℝ → ℝ)
    (hS : ∀ x y : X, dist x y ∈ S)
    (hF_zero : (0 : ℝ) ∈ S → F 0 = 0)
    (hF_mono : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, c ≤ a + b → F c ≤ F (a + b))
    (hF_subadd : ∀ a ∈ S, ∀ b ∈ S, F (a + b) ≤ F a + F b) :
    PseudoMetricSpace X where
  dist x y := F (dist x y)
  dist_self x := by
    rw [dist_self]
    exact hF_zero (by simpa [dist_self] using hS x x)
  dist_comm x y := by rw [dist_comm]
  dist_triangle x y z :=
    le_trans (hF_mono _ (hS x y) _ (hS y z) _ (hS x z) (dist_triangle x y z))
      (hF_subadd _ (hS x y) _ (hS y z))
  edist x y := ENNReal.ofReal (F (dist x y))
  edist_dist _ _ := rfl

/-- Specialization of `PseudoMetricSpace.ofSubadditive` to monotone subadditive functions
$F : [0, \infty) \to \mathbb{R}$ with $F(0) = 0$. -/
@[instance_reducible]
noncomputable def ofSubadditiveMonotone {X : Type*} [PseudoMetricSpace X]
    (F : ℝ → ℝ) (hF_zero : F 0 = 0)
    (hF_mono : MonotoneOn F (Ici 0))
    (hF_subadd : ∀ a ≥ (0 : ℝ), ∀ b ≥ (0 : ℝ), F (a + b) ≤ F a + F b) :
    PseudoMetricSpace X :=
  ofSubadditive (Ici 0) F
    (fun _ _ => dist_nonneg)
    (fun _ => hF_zero)
    (fun _ ha _ hb _ hc hcab => hF_mono hc (add_nonneg ha hb) hcab)
    hF_subadd

end PseudoMetricSpace

namespace MetricSpace

/-- Given a metric space $(X, \rho)$ whose distances take values in $S \subseteq \mathbb{R}$ and a
function $F : \mathbb{R} \to \mathbb{R}$ satisfying $F(a) = 0 \leftrightarrow a = 0$ on $S$,
$F(c) \le F(a + b)$ whenever $a, b, c \in S$ with $c \le a + b$, and subadditivity on $S$, the
composition $(x, y) \mapsto F(\rho(x, y))$ defines a metric space structure on $X$. -/
@[instance_reducible]
noncomputable def ofSubadditive {X : Type*} [MetricSpace X]
    (S : Set ℝ) (F : ℝ → ℝ)
    (hS : ∀ x y : X, dist x y ∈ S)
    (hF_zero : ∀ a ∈ S, F a = 0 ↔ a = 0)
    (hF_mono : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, c ≤ a + b → F c ≤ F (a + b))
    (hF_subadd : ∀ a ∈ S, ∀ b ∈ S, F (a + b) ≤ F a + F b) :
    MetricSpace X where
  dist x y := F (dist x y)
  dist_self x := (hF_zero (dist x x) (hS x x)).mpr (dist_self x)
  dist_comm x y := by rw [dist_comm]
  dist_triangle x y z :=
    le_trans (hF_mono _ (hS x y) _ (hS y z) _ (hS x z) (dist_triangle x y z))
      (hF_subadd _ (hS x y) _ (hS y z))
  edist x y := ENNReal.ofReal (F (dist x y))
  edist_dist _ _ := rfl
  eq_of_dist_eq_zero {x y} h :=
    dist_eq_zero.mp ((hF_zero (dist x y) (hS x y)).mp h)

/-- Construct a `MetricSpace` via `Metric.PreservingOn`. -/
@[instance_reducible]
noncomputable def ofPreservingOn {X : Type*} [MetricSpace X]
    (S : Set ℝ) (F : ℝ → ℝ) (hS : ∀ x y : X, dist x y ∈ S)
    (hF : Metric.PreservingOn S F) : MetricSpace X :=
  ofSubadditive S F hS hF.eq_zero_iff hF.mono_add hF.subadd

/-- Specialization of `MetricSpace.ofSubadditive` to monotone subadditive functions
$F : [0, \infty) \to \mathbb{R}$ with $F(a) = 0 \leftrightarrow a = 0$ for $a \ge 0$. -/
@[instance_reducible]
noncomputable def ofSubadditiveMonotone {X : Type*} [MetricSpace X]
    (F : ℝ → ℝ)
    (hF_zero : ∀ a ≥ (0 : ℝ), F a = 0 ↔ a = 0)
    (hF_mono : MonotoneOn F (Ici 0))
    (hF_subadd : ∀ a ≥ (0 : ℝ), ∀ b ≥ (0 : ℝ), F (a + b) ≤ F a + F b) :
    MetricSpace X :=
  ofSubadditive (Ici 0) F
    (fun _ _ => dist_nonneg)
    hF_zero
    (fun _ ha _ hb _ hc hcab => hF_mono hc (add_nonneg ha hb) hcab)
    hF_subadd

end MetricSpace

namespace Real

/-- Combined monotonicity and subadditivity of $\sin$ on $[0, \pi / 2]$: for
$a, b, c \in [0, \pi / 2]$ with $c \le a + b$, $\sin c \le \sin a + \sin b$. -/
theorem sin_le_sin_add_sin_of_le_add {a b c : ℝ}
    (ha : a ∈ Icc 0 (Real.pi / 2)) (hb : b ∈ Icc 0 (Real.pi / 2))
    (hc : c ∈ Icc 0 (Real.pi / 2)) (hcab : c ≤ a + b) :
    Real.sin c ≤ Real.sin a + Real.sin b := by
  have hmono : MonotoneOn Real.sin (Icc 0 (Real.pi / 2)) :=
    Real.strictMonoOn_sin.monotoneOn.mono (Icc_subset_Icc_left (by linarith [Real.pi_pos]))
  by_cases hab : a + b ≤ Real.pi / 2
  · have hsa : 0 ≤ Real.sin a :=
      Real.sin_nonneg_of_nonneg_of_le_pi ha.1 (le_trans ha.2 (by linarith [Real.pi_pos]))
    have hsb : 0 ≤ Real.sin b :=
      Real.sin_nonneg_of_nonneg_of_le_pi hb.1 (le_trans hb.2 (by linarith [Real.pi_pos]))
    exact le_trans (hmono hc ⟨add_nonneg ha.1 hb.1, hab⟩ hcab)
      (Real.sin_add_le_sin_add_sin hsa hsb)
  · push Not at hab
    have hpi_sub : Real.pi / 2 - a ∈ Icc 0 (Real.pi / 2) :=
      ⟨by linarith [ha.2], by linarith [ha.1]⟩
    have hcos_le : Real.cos a ≤ Real.sin b := by
      rw [← Real.sin_pi_div_two_sub]
      exact hmono hpi_sub hb (by linarith)
    have hsa : 0 ≤ Real.sin a :=
      Real.sin_nonneg_of_nonneg_of_le_pi ha.1 (le_trans ha.2 (by linarith [Real.pi_pos]))
    have hca : 0 ≤ Real.cos a :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [ha.1, Real.pi_pos], ha.2⟩
    have hsq : 1 ≤ (Real.sin a + Real.cos a) ^ 2 := by
      have hid := Real.sin_sq_add_cos_sq a
      nlinarith
    have hone : 1 ≤ Real.sin a + Real.cos a := by nlinarith
    have hsc : Real.sin c ≤ 1 := Real.sin_le_one c
    linarith

/-- The bounded monotone subadditive metric transform $F(x) = 1 - e^{-x}$. -/
@[expose] noncomputable def oneSubExpNeg (x : ℝ) : ℝ :=
  1 - Real.exp (-x)

/-- Definitional unfolding of `Real.oneSubExpNeg`. -/
theorem oneSubExpNeg_def (x : ℝ) : oneSubExpNeg x = 1 - Real.exp (-x) := rfl

/-- Evaluation of `Real.oneSubExpNeg` at $0$. -/
@[simp]
theorem oneSubExpNeg_zero : oneSubExpNeg 0 = 0 := by
  simp [oneSubExpNeg_def]

/-- For $a \ge 0$, $0 \le 1 - e^{-a}$. -/
theorem oneSubExpNeg_nonneg {a : ℝ} (ha : 0 ≤ a) : 0 ≤ oneSubExpNeg a := by
  rw [oneSubExpNeg_def, sub_nonneg, Real.exp_le_one_iff]
  linarith

/-- For $a > 0$, $0 < 1 - e^{-a}$. -/
theorem oneSubExpNeg_pos {a : ℝ} (ha : 0 < a) : 0 < oneSubExpNeg a := by
  rw [oneSubExpNeg_def, sub_pos, Real.exp_lt_one_iff]
  linarith

/-- For every $a \in \mathbb{R}$, $1 - e^{-a} < 1$. -/
theorem oneSubExpNeg_lt_one (a : ℝ) : oneSubExpNeg a < 1 := by
  rw [oneSubExpNeg_def, sub_lt_self_iff]
  exact Real.exp_pos (-a)

/-- For every $a \in \mathbb{R}$, $1 - e^{-a} = 0$ if and only if $a = 0$. -/
@[simp]
theorem oneSubExpNeg_eq_zero_iff (a : ℝ) : oneSubExpNeg a = 0 ↔ a = 0 := by
  rw [oneSubExpNeg_def, sub_eq_zero, eq_comm, Real.exp_eq_one_iff, neg_eq_zero]

/-- The function $x \mapsto 1 - e^{-x}$ is strictly increasing on $\mathbb{R}$. -/
theorem oneSubExpNeg_strictMono : StrictMono oneSubExpNeg := by
  intro a b hab
  rw [oneSubExpNeg_def, oneSubExpNeg_def, sub_lt_sub_iff_left, Real.exp_lt_exp]
  linarith

/-- The function $x \mapsto 1 - e^{-x}$ is monotone on $[0, \infty)$. -/
theorem oneSubExpNeg_monotoneOn : MonotoneOn oneSubExpNeg (Ici 0) :=
  oneSubExpNeg_strictMono.monotone.monotoneOn (Ici 0)

/-- Subadditivity of $x \mapsto 1 - e^{-x}$ on $[0, \infty)$: for $a, b \ge 0$,
$1 - e^{-(a + b)} \le (1 - e^{-a}) + (1 - e^{-b})$. -/
theorem oneSubExpNeg_subadditive {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    oneSubExpNeg (a + b) ≤ oneSubExpNeg a + oneSubExpNeg b := by
  have hprod : 0 ≤ oneSubExpNeg a * oneSubExpNeg b :=
    mul_nonneg (oneSubExpNeg_nonneg ha) (oneSubExpNeg_nonneg hb)
  have hid : oneSubExpNeg a + oneSubExpNeg b - oneSubExpNeg (a + b) =
      oneSubExpNeg a * oneSubExpNeg b := by
    simp only [oneSubExpNeg_def, neg_add, Real.exp_add]
    ring
  linarith

end Real

namespace Metric

/-- The bounded exponential transform $(x, y) \mapsto 1 - \exp(-\rho(x, y))$ on a pseudometric
space $(X, \rho)$. -/
@[instance_reducible]
noncomputable def expTransformPseudoMetricSpace (X : Type*) [PseudoMetricSpace X] :
    PseudoMetricSpace X :=
  PseudoMetricSpace.ofSubadditiveMonotone Real.oneSubExpNeg Real.oneSubExpNeg_zero
    Real.oneSubExpNeg_monotoneOn (fun _ ha _ hb => Real.oneSubExpNeg_subadditive ha hb)

/-- The bounded exponential transform $(x, y) \mapsto 1 - \exp(-\rho(x, y))$ on a metric space
$(X, \rho)$. -/
@[instance_reducible]
noncomputable def expTransformMetricSpace (X : Type*) [MetricSpace X] : MetricSpace X :=
  MetricSpace.ofSubadditiveMonotone Real.oneSubExpNeg
    (fun a _ => Real.oneSubExpNeg_eq_zero_iff a)
    Real.oneSubExpNeg_monotoneOn
    (fun _ ha _ hb => Real.oneSubExpNeg_subadditive ha hb)

/-- Continuous piecewise-linear counterexample $F : \mathbb{R} \to \mathbb{R}$ satisfying
$F(a) \ge 0$, $F(a) = 0 \leftrightarrow a = 0$, and $F(a + b) \le F(a) + F(b)$ for all
$a, b \ge 0$, given on $[0, \infty)$ by $x$ on $[0, 1]$, $4 - 3x$ on $[1, 5/4]$, and $1/4$ on
$[5/4, \infty)$. -/
@[expose] noncomputable def nonmonotoneCounterexampleF (x : ℝ) : ℝ :=
  if x ≤ 1 then x else if x ≤ 5 / 4 then 4 - 3 * x else 1 / 4

/-- Definitional unfolding of `Metric.nonmonotoneCounterexampleF`. -/
theorem nonmonotoneCounterexampleF_def (x : ℝ) :
    nonmonotoneCounterexampleF x =
      if x ≤ 1 then x else if x ≤ 5 / 4 then 4 - 3 * x else 1 / 4 := rfl

/-- Necessity of monotonicity in metric preservation: `nonmonotoneCounterexampleF` is nonnegative,
vanishes on $[0, \infty)$ only at $0$, and is subadditive on $[0, \infty)$, yet fails the triangle
inequality for $F(\mathrm{dist}(x, y))$ on $\mathbb{R}$. -/
theorem not_triangle_of_nonmonotone_subadditive :
    (∀ a ≥ (0 : ℝ), 0 ≤ nonmonotoneCounterexampleF a) ∧
    (∀ a ≥ (0 : ℝ), nonmonotoneCounterexampleF a = 0 ↔ a = 0) ∧
    (∀ a ≥ (0 : ℝ), ∀ b ≥ (0 : ℝ),
      nonmonotoneCounterexampleF (a + b) ≤
        nonmonotoneCounterexampleF a + nonmonotoneCounterexampleF b) ∧
    ¬ (∀ x y z : ℝ,
      nonmonotoneCounterexampleF (dist x z) ≤
        nonmonotoneCounterexampleF (dist x y) + nonmonotoneCounterexampleF (dist y z)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a ha
    rw [nonmonotoneCounterexampleF_def]
    split_ifs <;> linarith
  · intro a ha
    rw [nonmonotoneCounterexampleF_def]
    split_ifs <;> constructor <;> intro h <;> linarith
  · intro a ha b hb
    rw [nonmonotoneCounterexampleF_def, nonmonotoneCounterexampleF_def,
      nonmonotoneCounterexampleF_def]
    split_ifs <;> linarith
  · intro htri
    have h := htri 0 (5 / 4) 1
    simp only [Real.dist_eq, nonmonotoneCounterexampleF_def] at h
    norm_num at h

end Metric

namespace PaperLib.Metric

/-- Distance induced by the restricted pseudometric transform `PseudoMetricSpace.ofSubadditive`. -/
theorem pseudoMetricSpace_ofSubadditive_dist {X : Type*} [PseudoMetricSpace X]
    (S : Set ℝ) (F : ℝ → ℝ)
    (hS : ∀ x y : X, dist x y ∈ S)
    (hF_zero : (0 : ℝ) ∈ S → F 0 = 0)
    (hF_mono : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, c ≤ a + b → F c ≤ F (a + b))
    (hF_subadd : ∀ a ∈ S, ∀ b ∈ S, F (a + b) ≤ F a + F b)
    (x y : X) :
    @dist X
      (_root_.PseudoMetricSpace.ofSubadditive S F hS hF_zero hF_mono hF_subadd).toDist x y =
        F (dist x y) := by
  delta _root_.PseudoMetricSpace.ofSubadditive
  rfl

/-- Distance induced by the monotone subadditive pseudometric transform. -/
theorem pseudoMetricSpace_ofSubadditiveMonotone_dist {X : Type*} [PseudoMetricSpace X]
    (F : ℝ → ℝ) (hF_zero : F 0 = 0)
    (hF_mono : MonotoneOn F (Ici 0))
    (hF_subadd : ∀ a ≥ (0 : ℝ), ∀ b ≥ (0 : ℝ), F (a + b) ≤ F a + F b)
    (x y : X) :
    @dist X
      (_root_.PseudoMetricSpace.ofSubadditiveMonotone F hF_zero hF_mono hF_subadd).toDist x y =
        F (dist x y) := by
  delta _root_.PseudoMetricSpace.ofSubadditiveMonotone _root_.PseudoMetricSpace.ofSubadditive
  rfl

/-- Distance induced by the restricted metric transform `MetricSpace.ofSubadditive`. -/
theorem metricSpace_ofSubadditive_dist {X : Type*} [MetricSpace X]
    (S : Set ℝ) (F : ℝ → ℝ)
    (hS : ∀ x y : X, dist x y ∈ S)
    (hF_zero : ∀ a ∈ S, F a = 0 ↔ a = 0)
    (hF_mono : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, c ≤ a + b → F c ≤ F (a + b))
    (hF_subadd : ∀ a ∈ S, ∀ b ∈ S, F (a + b) ≤ F a + F b)
    (x y : X) :
    @dist X
      (_root_.MetricSpace.ofSubadditive S F hS hF_zero hF_mono hF_subadd).toDist x y =
        F (dist x y) := by
  delta _root_.MetricSpace.ofSubadditive
  rfl

/-- Distance induced by a `Metric.PreservingOn` transform. -/
theorem metricSpace_ofPreservingOn_dist {X : Type*} [MetricSpace X]
    (S : Set ℝ) (F : ℝ → ℝ) (hS : ∀ x y : X, dist x y ∈ S)
    (hF : _root_.Metric.PreservingOn S F) (x y : X) :
    @dist X
      (_root_.MetricSpace.ofPreservingOn S F hS hF).toDist x y =
        F (dist x y) := by
  delta _root_.MetricSpace.ofPreservingOn _root_.MetricSpace.ofSubadditive
  rfl

/-- Distance induced by the monotone subadditive metric transform. -/
theorem metricSpace_ofSubadditiveMonotone_dist {X : Type*} [MetricSpace X]
    (F : ℝ → ℝ) (hF_zero : ∀ a ≥ (0 : ℝ), F a = 0 ↔ a = 0)
    (hF_mono : MonotoneOn F (Ici 0))
    (hF_subadd : ∀ a ≥ (0 : ℝ), ∀ b ≥ (0 : ℝ), F (a + b) ≤ F a + F b)
    (x y : X) :
    @dist X
      (_root_.MetricSpace.ofSubadditiveMonotone F hF_zero hF_mono hF_subadd).toDist x y =
        F (dist x y) := by
  delta _root_.MetricSpace.ofSubadditiveMonotone _root_.MetricSpace.ofSubadditive
  rfl

/-- Distance in the bounded exponential pseudometric is the original distance's transform. -/
theorem expTransformPseudoMetricSpace_dist (X : Type*) [PseudoMetricSpace X] (x y : X) :
    @dist X
      (_root_.Metric.expTransformPseudoMetricSpace X).toDist x y =
        Real.oneSubExpNeg (dist x y) := by
  delta _root_.Metric.expTransformPseudoMetricSpace
    _root_.PseudoMetricSpace.ofSubadditiveMonotone _root_.PseudoMetricSpace.ofSubadditive
  rfl

/-- Distance in the bounded exponential metric is the original distance's transform. -/
theorem expTransformMetricSpace_dist (X : Type*) [MetricSpace X] (x y : X) :
    @dist X
      (_root_.Metric.expTransformMetricSpace X).toDist x y =
        Real.oneSubExpNeg (dist x y) := by
  delta _root_.Metric.expTransformMetricSpace _root_.MetricSpace.ofSubadditiveMonotone
    _root_.MetricSpace.ofSubadditive
  rfl

end PaperLib.Metric

end
