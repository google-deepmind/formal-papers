module

public import PaperLib.Topology.FixedPoint.ClassicalContraction
public import PaperLib.Topology.FixedPoint.Expansive

import PaperLib.Topology.FixedPoint.Maia
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Singh Iterated Kannan Contractions

Iterated Kannan contractions (Singh contractions), where an iterate $T^{[p]}$ ($p \ge 1$) of
a self-mapping $T : X \to X$ satisfies Kannan's contraction inequality with parameter
$a \in [0, 1/2)$ on a pseudometric space or a forward-invariant subset. All theorems in this
module are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `FixedPoint.IsSinghContraction`, `FixedPoint.isSinghContraction_iff`,
  `FixedPoint.isSinghContraction_iff_isKannanContraction`,
  `FixedPoint.isSinghContraction_one_iff`,
  `FixedPoint.IsSinghContraction.of_dist_iterate_le_mul`,
  `FixedPoint.IsSinghContraction.of_dist_le_mul`,
  `FixedPoint.IsSinghContraction.of_contractingWith`: Singh iterated Kannan contractions,
  equivalences with Kannan contractions on $T^{[p]}$ and at $p = 1$, and bridges from Lipschitz
  and Banach contractions.
- `FixedPoint.IsSinghContraction.isUniqueAlmostContraction`,
  `FixedPoint.IsSinghContraction.eq_of_isFixedPt`,
  `FixedPoint.IsSinghContraction.cauchySeq_iterate_pow`,
  `FixedPoint.IsSinghContraction.fixedPoint`,
  `FixedPoint.IsSinghContraction.existsUnique_fixedPt`,
  `FixedPoint.IsSinghContraction.tendsto_iterate_pow`,
  `FixedPoint.IsSinghContraction.tendsto_iterate`,
  `FixedPoint.IsSinghContraction.apriori_dist_iterate_pow_le`,
  `FixedPoint.IsSinghContraction.dist_iterate_mul_le_pow_mul`: almost-contraction embedding,
  uniqueness, Cauchy sub-orbits, Singh's fixed-point theorem, global Picard orbit convergence,
  and geometric/a priori block error bounds.
- `FixedPoint.IsSinghContraction.not_isExpansiveWith`,
  `FixedPoint.IsSinghContraction.of_isExpansiveWith_rightInverse`,
  `FixedPoint.IsSinghContraction.fixedPoint_eq_isExpansiveWith_fixedPoint`,
  `FixedPoint.IsSinghContraction.exists_rightInverse_isSinghContraction_fixedPoint_eq`:
  disjointness of Singh contractions from $q$-expansive mappings on nontrivial metric spaces and
  inverse-duality fixed-point bridges to `IsExpansiveWith.fixedPoint`.
- `FixedPoint.IsSinghContractionOn`, `FixedPoint.isSinghContractionOn_univ_iff`,
  `FixedPoint.IsSinghContractionOn.of_dist_le_mul`,
  `FixedPoint.IsSinghContractionOn.existsUnique_fixedPt`,
  `FixedPoint.IsSinghContractionOn.existsUnique_fixedPt_of_isClosed`,
  `FixedPoint.IsSinghContractionOn.tendsto_iterate`: invariant-subset Singh contractions,
  complete and closed subset fixed-point theorems, and subset orbit convergence.
- `FixedPoint.singhNonKannanMap`, `FixedPoint.isSinghContraction_singhNonKannanMap`,
  `FixedPoint.not_isKannanContraction_singhNonKannanMap`,
  `FixedPoint.exists_nontrivial_isSinghContraction_not_kannan`,
  `FixedPoint.not_isSinghContraction_id`, `FixedPoint.exists_not_isSinghContraction`,
  `FixedPoint.exists_nontrivial_complete_singh_half_fixedPt_free`: discontinuous non-Kannan
  witnesses on $\mathbb{R}$, non-contraction witnesses, and threshold sharpness at $a = 1/2$.

## References

* Nicola Fabiano, Zouaoui Bekri, *A Restatement of Fixed Point Existence: From Banach to Singh
  Contractions*, arXiv:2607.01261 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace FixedPoint

open Set Filter Function
open scoped Topology NNReal

section GlobalSinghContraction

private lemma dist_iterate_le_pow_mul_of_dist_le_mul {X : Type*} [PseudoMetricSpace X]
    {μ : ℝ} {T : X → X} (hμ₀ : 0 ≤ μ) (hT : ∀ x y, dist (T x) (T y) ≤ μ * dist x y)
    (n : ℕ) (x y : X) : dist (T^[n] x) (T^[n] y) ≤ μ ^ n * dist x y := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [iterate_succ_apply', iterate_succ_apply', pow_succ', mul_assoc]
    exact (hT _ _).trans (mul_le_mul_of_nonneg_left ih hμ₀)

/-- A self-mapping $T : X \to X$ on a pseudometric space is a *Singh contraction* of order
$p \ge 1$ and parameter $a \in [0, 1/2)$ if $0 < p$, $0 \le a < 1/2$, and $T^{[p]}$ satisfies
Kannan's inequality $d(T^{[p]} x, T^{[p]} y) \le a \bigl(d(x, T^{[p]} x) + d(y, T^{[p]} y)\bigr)$
for all $x, y \in X$. -/
def IsSinghContraction {X : Type*} [PseudoMetricSpace X] (p : ℕ) (a : ℝ) (T : X → X) : Prop :=
  0 < p ∧ 0 ≤ a ∧ a < 1 / 2 ∧
    ∀ x y, dist (T^[p] x) (T^[p] y) ≤ a * (dist x (T^[p] x) + dist y (T^[p] y))

/-- Definitional equality for `IsSinghContraction p a T`. -/
lemma isSinghContraction_def {X : Type*} [PseudoMetricSpace X] (p : ℕ) (a : ℝ) (T : X → X) :
    IsSinghContraction p a T = (0 < p ∧ 0 ≤ a ∧ a < 1 / 2 ∧
      ∀ x y, dist (T^[p] x) (T^[p] y) ≤ a * (dist x (T^[p] x) + dist y (T^[p] y))) := by
  rfl

/-- Unfolding characterization of `IsSinghContraction p a T`. -/
lemma isSinghContraction_iff {X : Type*} [PseudoMetricSpace X] {p : ℕ} {a : ℝ} {T : X → X} :
    IsSinghContraction p a T ↔ 0 < p ∧ 0 ≤ a ∧ a < 1 / 2 ∧
      ∀ x y, dist (T^[p] x) (T^[p] y) ≤ a * (dist x (T^[p] x) + dist y (T^[p] y)) := by
  rfl

/-- Equivalence between `IsSinghContraction p a T` and $0 < p$ together with Kannan
contractivity of the $p$-th iterate $T^{[p]}$. -/
theorem isSinghContraction_iff_isKannanContraction {X : Type*} [PseudoMetricSpace X]
    {p : ℕ} {a : ℝ} {T : X → X} :
    IsSinghContraction p a T ↔ 0 < p ∧ IsKannanContraction a (T^[p]) := by
  rw [isSinghContraction_iff, isKannanContraction_iff]

/-- At $p = 1$, `IsSinghContraction 1 a T` coincides with `IsKannanContraction a T`. -/
theorem isSinghContraction_one_iff {X : Type*} [PseudoMetricSpace X] {a : ℝ} {T : X → X} :
    IsSinghContraction 1 a T ↔ IsKannanContraction a T := by
  rw [isSinghContraction_iff_isKannanContraction, iterate_one]
  exact and_iff_right Nat.one_pos

/-- Every Kannan contraction is a Singh contraction of order $1$. -/
theorem isSinghContraction_of_isKannanContraction {X : Type*} [PseudoMetricSpace X]
    {a : ℝ} {T : X → X} (h : IsKannanContraction a T) : IsSinghContraction 1 a T :=
  isSinghContraction_one_iff.mpr h

namespace IsSinghContraction

/-- Positivity of the iterate order $p$ in a Singh contraction. -/
theorem pos {X : Type*} [PseudoMetricSpace X] {p : ℕ} {a : ℝ} {T : X → X}
    (h : IsSinghContraction p a T) : 0 < p :=
  (isSinghContraction_iff.mp h).1

/-- Nonnegativity of the contraction parameter $a$ in a Singh contraction. -/
theorem nonneg {X : Type*} [PseudoMetricSpace X] {p : ℕ} {a : ℝ} {T : X → X}
    (h : IsSinghContraction p a T) : 0 ≤ a :=
  (isSinghContraction_iff.mp h).2.1

/-- Strict upper bound $a < 1/2$ for the parameter of a Singh contraction. -/
theorem lt_half {X : Type*} [PseudoMetricSpace X] {p : ℕ} {a : ℝ} {T : X → X}
    (h : IsSinghContraction p a T) : a < 1 / 2 :=
  (isSinghContraction_iff.mp h).2.2.1

/-- The $p$-th iterate $T^{[p]}$ of a Singh contraction is a Kannan contraction with
parameter $a$. -/
theorem isKannanContraction_iterate {X : Type*} [PseudoMetricSpace X] {p : ℕ} {a : ℝ}
    {T : X → X} (h : IsSinghContraction p a T) : IsKannanContraction a (T^[p]) :=
  (isSinghContraction_iff_isKannanContraction.mp h).2

/-- Every Singh contraction satisfies `IsUniqueAlmostContraction` for $T^{[p]}$. -/
theorem isUniqueAlmostContraction {X : Type*} [PseudoMetricSpace X] {p : ℕ} {a : ℝ} {T : X → X}
    (h : IsSinghContraction p a T) :
    IsUniqueAlmostContraction (a / (1 - a)) (2 * a / (1 - a)) (a / (1 - a)) (2 * a / (1 - a))
      (T^[p]) :=
  h.isKannanContraction_iterate.isUniqueAlmostContraction

/-- Monotonicity of `IsSinghContraction` in the contraction parameter $a \le b < 1/2$. -/
theorem mono {X : Type*} [PseudoMetricSpace X] {p : ℕ} {a b : ℝ} {T : X → X}
    (h : IsSinghContraction p a T) (hab : a ≤ b) (hb : b < 1 / 2) :
    IsSinghContraction p b T := by
  rw [isSinghContraction_iff] at h ⊢
  refine ⟨h.1, h.2.1.trans hab, hb, fun x y ↦ ?_⟩
  exact (h.2.2.2 x y).trans (mul_le_mul_of_nonneg_right hab (add_nonneg dist_nonneg dist_nonneg))

/-- If $T^{[p]}$ is $c$-Lipschitz with $0 \le c < 1/3$ and $0 < p$, then $T$ is a Singh
contraction of order $p$ with parameter $\frac{c}{1 - c} \in [0, 1/2)$. -/
theorem of_dist_iterate_le_mul {X : Type*} [PseudoMetricSpace X] {p : ℕ} {c : ℝ} {T : X → X}
    (hp : 0 < p) (hc₀ : 0 ≤ c) (hc₁ : c < 1 / 3)
    (hT : ∀ x y, dist (T^[p] x) (T^[p] y) ≤ c * dist x y) :
    IsSinghContraction p (c / (1 - c)) T := by
  have hden : 0 < 1 - c := by linarith
  refine isSinghContraction_iff.mpr
    ⟨hp, div_nonneg hc₀ hden.le, (div_lt_iff₀ hden).mpr (by linarith), fun x y ↦ ?_⟩
  have htri : dist x y ≤ dist x (T^[p] x) + dist (T^[p] x) (T^[p] y) + dist y (T^[p] y) := by
    simpa only [dist_comm (T^[p] y) y] using dist_triangle4 x (T^[p] x) (T^[p] y) y
  have hle :
      dist (T^[p] x) (T^[p] y) * (1 - c) ≤ c * (dist x (T^[p] x) + dist y (T^[p] y)) := by
    nlinarith [hT x y]
  exact ((le_div_iff₀ hden).mpr hle).trans_eq (by ring)

/-- If $T$ is $\mu$-Lipschitz with $0 \le \mu$, $0 < p$, and $\mu^p < 1/3$, then $T$ is a Singh
contraction of order $p$ with parameter $\frac{\mu^p}{1 - \mu^p} \in [0, 1/2)$. -/
theorem of_dist_le_mul {X : Type*} [PseudoMetricSpace X] {p : ℕ} {μ : ℝ} {T : X → X}
    (hp : 0 < p) (hμ₀ : 0 ≤ μ) (hμp : μ ^ p < 1 / 3)
    (hT : ∀ x y, dist (T x) (T y) ≤ μ * dist x y) :
    IsSinghContraction p (μ ^ p / (1 - μ ^ p)) T :=
  of_dist_iterate_le_mul hp (pow_nonneg hμ₀ p) hμp
    (dist_iterate_le_pow_mul_of_dist_le_mul hμ₀ hT p)

/-- If $T$ is $\mu$-Lipschitz with strictly positive $\mu > 0$, $0 < p$, and $\mu^p < 1/3$, then
the induced Singh parameter $\frac{\mu^p}{1 - \mu^p}$ is strictly positive. -/
theorem of_dist_le_mul_pos {X : Type*} [PseudoMetricSpace X] {p : ℕ} {μ : ℝ} {T : X → X}
    (hp : 0 < p) (hμ₀ : 0 < μ) (hμp : μ ^ p < 1 / 3)
    (hT : ∀ x y, dist (T x) (T y) ≤ μ * dist x y) :
    0 < μ ^ p / (1 - μ ^ p) ∧ IsSinghContraction p (μ ^ p / (1 - μ ^ p)) T :=
  ⟨div_pos (pow_pos hμ₀ p) (by linarith), of_dist_le_mul hp hμ₀.le hμp hT⟩

/-- If $T$ is `ContractingWith K` on a metric space and $K^p < 1/3$ for $0 < p$, then $T$ is a
Singh contraction of order $p$ with parameter $\frac{K^p}{1 - K^p}$. -/
theorem of_contractingWith {X : Type*} [MetricSpace X] {K : ℝ≥0} {p : ℕ} {T : X → X}
    (hp : 0 < p) (hK : ContractingWith K T) (hKp : (K : ℝ) ^ p < 1 / 3) :
    IsSinghContraction p ((K : ℝ) ^ p / (1 - (K : ℝ) ^ p)) T :=
  of_dist_le_mul hp K.coe_nonneg hKp hK.dist_le_mul

/-- Every Banach `ContractingWith` map on a metric space is a Singh contraction for a sufficiently
large iterate order $p \ge 1$, with strictly positive parameter whenever $K > 0$. -/
theorem exists_of_contractingWith {X : Type*} [MetricSpace X] {K : ℝ≥0} {T : X → X}
    (hK : ContractingWith K T) :
    ∃ p a, IsSinghContraction p a T ∧ (0 < (K : ℝ) → 0 < a) := by
  have htend : Tendsto (fun n : ℕ ↦ (K : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one K.coe_nonneg (NNReal.coe_lt_one.mpr hK.1)
  have hev : ∀ᶠ n in atTop, (K : ℝ) ^ n < 1 / 3 :=
    htend.eventually (gt_mem_nhds (by norm_num))
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  let p := max N 1
  have hp : 0 < p := Nat.lt_of_lt_of_le Nat.one_pos (le_max_right N 1)
  have hKp : (K : ℝ) ^ p < 1 / 3 := hN p (le_max_left N 1)
  refine ⟨p, (K : ℝ) ^ p / (1 - (K : ℝ) ^ p), of_contractingWith hp hK hKp, fun hKpos ↦ ?_⟩
  exact div_pos (pow_pos hKpos p) (by linarith)

/-- Every $p$-step Picard sub-orbit $\bigl((T^{[p]})^{[n]}(x_0)\bigr)_{n \ge 0}$ of a Singh
contraction on a pseudometric space is Cauchy. -/
theorem cauchySeq_iterate_pow {X : Type*} [PseudoMetricSpace X] {p : ℕ} {a : ℝ} {T : X → X}
    (h : IsSinghContraction p a T) (x₀ : X) : CauchySeq (fun n ↦ (T^[p])^[n] x₀) :=
  h.isKannanContraction_iterate.cauchySeq_iterate x₀

section MetricSpace

variable {X : Type*} [MetricSpace X] {p : ℕ} {a : ℝ} {T : X → X}

/-- At most one fixed point exists for a Singh contraction on a metric space. -/
theorem eq_of_isFixedPt (h : IsSinghContraction p a T) {q₁ q₂ : X} (hq₁ : IsFixedPt T q₁)
    (hq₂ : IsFixedPt T q₂) : q₁ = q₂ :=
  h.isKannanContraction_iterate.eq_of_isFixedPt (hq₁.iterate p) (hq₂.iterate p)

variable [CompleteSpace X] [Nonempty X]

/-- Distinguished unique fixed point of a Singh contraction on a complete metric space,
forwarding transparently to `IsKannanContraction.fixedPoint` on the $p$-th iterate $T^{[p]}$. -/
noncomputable abbrev fixedPoint (h : IsSinghContraction p a T) : X :=
  h.isKannanContraction_iterate.fixedPoint

/-- Explicit definition of `IsSinghContraction.fixedPoint`. -/
lemma fixedPoint_def (h : IsSinghContraction p a T) :
    h.fixedPoint = h.isKannanContraction_iterate.fixedPoint := by
  rfl

/-- `IsSinghContraction.fixedPoint` is a fixed point of $T$. -/
theorem isFixedPt_fixedPoint (h : IsSinghContraction p a T) : IsFixedPt T h.fixedPoint := by
  have hfp : IsFixedPt (T^[p]) h.fixedPoint :=
    h.isKannanContraction_iterate.isFixedPt_fixedPoint
  have hTfp : IsFixedPt (T^[p]) (T h.fixedPoint) := by
    rw [IsFixedPt, ← iterate_succ_apply, iterate_succ_apply', hfp.eq]
  exact h.isKannanContraction_iterate.eq_fixedPoint_of_isFixedPt hTfp

/-- Uniqueness characterization of `IsSinghContraction.fixedPoint`. -/
theorem eq_fixedPoint_of_isFixedPt (h : IsSinghContraction p a T) {q : X}
    (hq : IsFixedPt T q) : q = h.fixedPoint :=
  h.isKannanContraction_iterate.eq_fixedPoint_of_isFixedPt (hq.iterate p)

/-- Singh's fixed-point theorem: every Singh contraction on a nonempty complete metric space
admits a unique fixed point. -/
theorem existsUnique_fixedPt (h : IsSinghContraction p a T) : ∃! q : X, IsFixedPt T q :=
  ⟨h.fixedPoint, h.isFixedPt_fixedPoint, fun _ hq ↦ h.eq_fixedPoint_of_isFixedPt hq⟩

/-- The fixed-point set of a Singh contraction on a nonempty complete metric space is a singleton.
-/
theorem fixedPoints_eq_singleton (h : IsSinghContraction p a T) :
    fixedPoints T = {h.fixedPoint} :=
  Set.ext fun _ ↦
    ⟨fun hq ↦ h.eq_fixedPoint_of_isFixedPt hq, fun hq ↦ hq.symm ▸ h.isFixedPt_fixedPoint⟩

/-- For every $x_0 \in X$, the $p$-step sub-orbit $(T^{[p]})^{[n]}(x_0)$ converges to
`IsSinghContraction.fixedPoint`. -/
theorem tendsto_iterate_pow (h : IsSinghContraction p a T) (x₀ : X) :
    Tendsto (fun n ↦ (T^[p])^[n] x₀) atTop (𝓝 h.fixedPoint) :=
  h.isKannanContraction_iterate.tendsto_iterate x₀

/-- For every $x_0 \in X$, the full Picard orbit $T^{[n]}(x_0)$ of a Singh contraction converges
to `IsSinghContraction.fixedPoint`. -/
theorem tendsto_iterate (h : IsSinghContraction p a T) (x₀ : X) :
    Tendsto (fun n ↦ T^[n] x₀) atTop (𝓝 h.fixedPoint) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hp : 0 < p := h.pos
  have hconv : ∀ r : Fin p, ∃ Q : ℕ, ∀ q ≥ Q,
      dist ((T^[p])^[q] (T^[r.val] x₀)) h.fixedPoint < ε :=
    fun r ↦ Metric.tendsto_atTop.mp (h.tendsto_iterate_pow (T^[r.val] x₀)) ε hε
  choose Q hQ using hconv
  let Qmax : ℕ := Finset.univ.sup Q
  refine ⟨p * Qmax, fun n hn ↦ ?_⟩
  have hq : Qmax ≤ n / p := (Nat.le_div_iff_mul_le hp).mpr (by simpa [Nat.mul_comm] using hn)
  have hr : n % p < p := Nat.mod_lt n hp
  have hQr : Q ⟨n % p, hr⟩ ≤ n / p := (Finset.le_sup (Finset.mem_univ ⟨n % p, hr⟩)).trans hq
  have hid : T^[n] x₀ = (T^[p])^[n / p] (T^[n % p] x₀) := by
    rw [← iterate_mul, Nat.mul_comm p (n / p), ← iterate_add_apply, Nat.mul_comm (n / p) p,
      Nat.div_add_mod]
  rw [hid]
  exact hQ ⟨n % p, hr⟩ (n / p) hQr

/-- A priori error bound for the $p$-step sub-orbit of a Singh contraction. -/
theorem apriori_dist_iterate_pow_le (h : IsSinghContraction p a T) (x₀ : X) (n : ℕ) :
    dist ((T^[p])^[n] x₀) h.fixedPoint ≤
      (a / (1 - a)) ^ n / (1 - a / (1 - a)) * dist x₀ (T^[p] x₀) :=
  h.isKannanContraction_iterate.apriori_dist_iterate_le x₀ n

/-- Block geometric rate $d(T^{[p n]}(x_0), x^\ast) \le \bigl(\frac{a}{1 - a}\bigr)^n
d(x_0, x^\ast)$ for a Singh contraction. -/
theorem dist_iterate_mul_le_pow_mul (h : IsSinghContraction p a T) (x₀ : X) (n : ℕ) :
    dist (T^[p * n] x₀) h.fixedPoint ≤ (a / (1 - a)) ^ n * dist x₀ h.fixedPoint := by
  simpa only [iterate_mul, fixedPoint_def] using
    h.isKannanContraction_iterate.dist_iterate_le_pow_mul x₀ n

end MetricSpace

section ExpansiveBridge

private lemma pow_mul_dist_le_dist_iterate_of_isExpansiveWith {X : Type*} [PseudoMetricSpace X]
    {q : ℝ} {U : X → X} (hU : IsExpansiveWith q U) (n : ℕ) (x y : X) :
    q ^ n * dist x y ≤ dist (U^[n] x) (U^[n] y) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [iterate_succ_apply', iterate_succ_apply', pow_succ', mul_assoc]
    exact (mul_le_mul_of_nonneg_left ih (lt_trans zero_lt_one hU.one_lt).le).trans
      (hU.mul_dist_le _ _)

/-- On a nontrivial metric space, a Singh contraction cannot be $q$-expansive for any $q$,
confirming that `FixedPoint.IsSinghContraction` and `IsExpansiveWith` govern disjoint classes of
self-mappings. -/
theorem not_isExpansiveWith {X : Type*} [MetricSpace X] [Nontrivial X] {p : ℕ} {a q : ℝ}
    {T : X → X} (hS : IsSinghContraction p a T) : ¬ IsExpansiveWith q T := by
  intro hE
  have hqp : 1 < q ^ p := one_lt_pow₀ hE.one_lt hS.pos.ne'
  have h1a : 0 < 1 - a := by linarith [hS.lt_half]
  have ha_lt : a / (1 - a) < 1 := (div_lt_one h1a).mpr (by linarith [hS.lt_half])
  have hfix : ∀ x : X, IsFixedPt (T^[p]) x := fun x ↦ by
    have h1 : q ^ p * dist x (T^[p] x) ≤ dist (T^[p] x) (T^[p] (T^[p] x)) :=
      pow_mul_dist_le_dist_iterate_of_isExpansiveWith hE p x (T^[p] x)
    have h2 : dist (T^[p] x) (T^[p] (T^[p] x)) ≤ a / (1 - a) * dist x (T^[p] x) :=
      hS.isKannanContraction_iterate.step_dist_le x
    have hd0 : dist x (T^[p] x) = 0 := by
      nlinarith [dist_nonneg (x := x) (y := T^[p] x)]
    exact (dist_eq_zero.mp hd0).symm
  obtain ⟨x, y, hxy⟩ := exists_pair_ne X
  exact hxy (hS.isKannanContraction_iterate.eq_of_isFixedPt (hfix x) (hfix y))

/-- If $U$ is $q$-expansive on a pseudometric space and $V$ is a right inverse of $U$, then for
every iterate order $p > 0$ with $(1 / q)^p < 1 / 3$, $V$ is a Singh contraction of order $p$
and parameter $\frac{(1 / q)^p}{1 - (1 / q)^p}$. -/
theorem of_isExpansiveWith_rightInverse {X : Type*} [PseudoMetricSpace X] {q : ℝ} {p : ℕ}
    {U V : X → X} (hU : IsExpansiveWith q U) (hUV : Function.RightInverse V U)
    (hp : 0 < p) (hqp : (1 / q) ^ p < 1 / 3) :
    IsSinghContraction p ((1 / q) ^ p / (1 - (1 / q) ^ p)) V := by
  have hq_pos : 0 < q := lt_trans zero_lt_one hU.one_lt
  refine of_dist_le_mul hp (by positivity) hqp fun x y ↦ ?_
  have hmul : q * dist (V x) (V y) ≤ dist x y := by
    simpa only [hUV x, hUV y] using hU.mul_dist_le (V x) (V y)
  rw [one_div_mul_eq_div, le_div_iff₀' hq_pos]
  exact hmul

/-- Inverse-duality fixed-point bridge: if $U$ is surjective $q$-expansive on a nonempty complete
metric space and $V$ is a right inverse of $U$ satisfying `IsSinghContraction`, then
`hV.fixedPoint` coincides with Wang's expansive fixed point `hU.fixedPoint hsurj`. -/
theorem fixedPoint_eq_isExpansiveWith_fixedPoint {X : Type*} [MetricSpace X] [CompleteSpace X]
    [Nonempty X] {p : ℕ} {a q : ℝ} {U V : X → X} (hV : IsSinghContraction p a V)
    (hU : IsExpansiveWith q U) (hsurj : Function.Surjective U)
    (hUV : Function.RightInverse V U) : hV.fixedPoint = hU.fixedPoint hsurj := by
  have hUp : IsFixedPt U hV.fixedPoint := by
    change U hV.fixedPoint = hV.fixedPoint
    calc U hV.fixedPoint = U (V hV.fixedPoint) := by rw [hV.isFixedPt_fixedPoint.eq]
      _ = hV.fixedPoint := hUV hV.fixedPoint
  exact hU.eq_fixedPoint_of_isFixedPt hsurj hUp

/-- Every surjective $q$-expansive mapping $U$ on a nonempty complete metric space admits a right
inverse $V$ that is a Singh contraction whose unique fixed point coincides with
`hU.fixedPoint hsurj`. -/
theorem exists_rightInverse_isSinghContraction_fixedPoint_eq {X : Type*} [MetricSpace X]
    [CompleteSpace X] [Nonempty X] {q : ℝ} {U : X → X} (hU : IsExpansiveWith q U)
    (hsurj : Function.Surjective U) :
    ∃ (V : X → X) (p : ℕ) (a : ℝ) (hV : IsSinghContraction p a V),
      Function.RightInverse V U ∧ hV.fixedPoint = hU.fixedPoint hsurj := by
  obtain ⟨V, hUV⟩ := Function.surjective_iff_hasRightInverse.mp hsurj
  have hq_pos : 0 < q := lt_trans zero_lt_one hU.one_lt
  let K : ℝ≥0 := ⟨1 / q, by positivity⟩
  have hK_lt : K < 1 := by
    change (1 / q : ℝ) < 1
    exact (div_lt_one hq_pos).mpr hU.one_lt
  have hcontr : ContractingWith K V := by
    refine ⟨hK_lt, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
    have hmul : q * dist (V x) (V y) ≤ dist x y := by
      simpa only [hUV x, hUV y] using hU.mul_dist_le (V x) (V y)
    change dist (V x) (V y) ≤ (1 / q) * dist x y
    rw [one_div_mul_eq_div, le_div_iff₀' hq_pos]
    exact hmul
  obtain ⟨p, a, hV, _⟩ := exists_of_contractingWith hcontr
  exact ⟨V, p, a, hV, hUV, hV.fixedPoint_eq_isExpansiveWith_fixedPoint hU hsurj hUV⟩

end ExpansiveBridge

end IsSinghContraction

end GlobalSinghContraction

section SubsetSinghContraction

private lemma dist_iterate_le_pow_mul_on {X : Type*} [PseudoMetricSpace X] {s : Set X} {μ : ℝ}
    {T : X → X} (hs : MapsTo T s s) (hμ₀ : 0 ≤ μ)
    (hT : ∀ x ∈ s, ∀ y ∈ s, dist (T x) (T y) ≤ μ * dist x y)
    (n : ℕ) {x y : X} (hx : x ∈ s) (hy : y ∈ s) :
    dist (T^[n] x) (T^[n] y) ≤ μ ^ n * dist x y := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [iterate_succ_apply', iterate_succ_apply', pow_succ', mul_assoc]
    exact (hT _ (hs.iterate k hx) _ (hs.iterate k hy)).trans (mul_le_mul_of_nonneg_left ih hμ₀)

/-- Subset formulation of Singh's contraction condition: $T$ is a *Singh contraction on $s$* of
order $p \ge 1$ and parameter $a \in [0, 1/2)$ if $d(T^{[p]} x, T^{[p]} y) \le a \bigl(d(x,
T^{[p]} x) + d(y, T^{[p]} y)\bigr)$ for all $x, y \in s$. -/
def IsSinghContractionOn {X : Type*} [PseudoMetricSpace X] (s : Set X) (p : ℕ) (a : ℝ)
    (T : X → X) : Prop :=
  0 < p ∧ 0 ≤ a ∧ a < 1 / 2 ∧
    ∀ x ∈ s, ∀ y ∈ s, dist (T^[p] x) (T^[p] y) ≤ a * (dist x (T^[p] x) + dist y (T^[p] y))

/-- Definitional equality for `IsSinghContractionOn s p a T`. -/
lemma isSinghContractionOn_def {X : Type*} [PseudoMetricSpace X] (s : Set X) (p : ℕ) (a : ℝ)
    (T : X → X) :
    IsSinghContractionOn s p a T = (0 < p ∧ 0 ≤ a ∧ a < 1 / 2 ∧
      ∀ x ∈ s, ∀ y ∈ s,
        dist (T^[p] x) (T^[p] y) ≤ a * (dist x (T^[p] x) + dist y (T^[p] y))) := by
  rfl

/-- Unfolding characterization of `IsSinghContractionOn s p a T`. -/
lemma isSinghContractionOn_iff {X : Type*} [PseudoMetricSpace X] {s : Set X} {p : ℕ} {a : ℝ}
    {T : X → X} :
    IsSinghContractionOn s p a T ↔ 0 < p ∧ 0 ≤ a ∧ a < 1 / 2 ∧
      ∀ x ∈ s, ∀ y ∈ s, dist (T^[p] x) (T^[p] y) ≤ a * (dist x (T^[p] x) + dist y (T^[p] y)) := by
  rfl

/-- `IsSinghContractionOn Set.univ p a T` is equivalent to `IsSinghContraction p a T`. -/
theorem isSinghContractionOn_univ_iff {X : Type*} [PseudoMetricSpace X] {p : ℕ} {a : ℝ}
    {T : X → X} :
    IsSinghContractionOn Set.univ p a T ↔ IsSinghContraction p a T := by
  simp [isSinghContractionOn_iff, isSinghContraction_iff]

/-- Every global Singh contraction restricts to a Singh contraction on any subset $s \subseteq X$.
-/
theorem IsSinghContraction.isSinghContractionOn {X : Type*} [PseudoMetricSpace X] {p : ℕ} {a : ℝ}
    {T : X → X} (h : IsSinghContraction p a T) (s : Set X) :
    IsSinghContractionOn s p a T :=
  ⟨h.pos, h.nonneg, h.lt_half, fun x _ y _ ↦ (isSinghContraction_iff.mp h).2.2.2 x y⟩

namespace IsSinghContractionOn

/-- Restricting a Singh contraction on a forward-invariant subset $s$ yields a global Singh
contraction on the subtype $s$. -/
theorem isSinghContraction_restrict {X : Type*} [PseudoMetricSpace X] {s : Set X} {p : ℕ}
    {a : ℝ} {T : X → X} (h : IsSinghContractionOn s p a T) (hs : MapsTo T s s) :
    IsSinghContraction p a (hs.restrict T s s) := by
  rw [isSinghContractionOn_iff] at h
  refine isSinghContraction_iff.mpr ⟨h.1, h.2.1, h.2.2.1, fun x y ↦ ?_⟩
  simpa only [Subtype.dist_eq, MapsTo.val_restrict_apply, MapsTo.iterate_restrict] using
    h.2.2.2 x.val x.property y.val y.property

/-- At most one fixed point of $T$ belongs to $s$ when $T$ is a Singh contraction on $s$. -/
theorem eq_of_isFixedPt {X : Type*} [MetricSpace X] {s : Set X} {p : ℕ} {a : ℝ} {T : X → X}
    (h : IsSinghContractionOn s p a T) {q₁ q₂ : X} (hq₁ : q₁ ∈ s) (hfp₁ : IsFixedPt T q₁)
    (hq₂ : q₂ ∈ s) (hfp₂ : IsFixedPt T q₂) : q₁ = q₂ := by
  have hle := (isSinghContractionOn_iff.mp h).2.2.2 q₁ hq₁ q₂ hq₂
  rw [(hfp₁.iterate p).eq, (hfp₂.iterate p).eq] at hle
  simp only [dist_self, add_zero, mul_zero] at hle
  exact dist_le_zero.mp hle

/-- If $T^{[p]}$ is $c$-Lipschitz on $s$ with $0 \le c < 1/3$ and $0 < p$, then $T$ is a Singh
contraction on $s$ with parameter $\frac{c}{1 - c}$. -/
theorem of_dist_iterate_le_mul {X : Type*} [PseudoMetricSpace X] {s : Set X} {p : ℕ} {c : ℝ}
    {T : X → X} (hp : 0 < p) (hc₀ : 0 ≤ c) (hc₁ : c < 1 / 3)
    (hT : ∀ x ∈ s, ∀ y ∈ s, dist (T^[p] x) (T^[p] y) ≤ c * dist x y) :
    IsSinghContractionOn s p (c / (1 - c)) T := by
  have hden : 0 < 1 - c := by linarith
  refine isSinghContractionOn_iff.mpr
    ⟨hp, div_nonneg hc₀ hden.le, (div_lt_iff₀ hden).mpr (by linarith), fun x hx y hy ↦ ?_⟩
  have htri : dist x y ≤ dist x (T^[p] x) + dist (T^[p] x) (T^[p] y) + dist y (T^[p] y) := by
    simpa only [dist_comm (T^[p] y) y] using dist_triangle4 x (T^[p] x) (T^[p] y) y
  have hle :
      dist (T^[p] x) (T^[p] y) * (1 - c) ≤ c * (dist x (T^[p] x) + dist y (T^[p] y)) := by
    nlinarith [hT x hx y hy]
  exact ((le_div_iff₀ hden).mpr hle).trans_eq (by ring)

/-- If $T$ maps $s$ into itself and is $\mu$-Lipschitz on $s$ with $0 \le \mu$, $0 < p$, and
$\mu^p < 1/3$, then $T$ is a Singh contraction on $s$ with parameter $\frac{\mu^p}{1 - \mu^p}$. -/
theorem of_dist_le_mul {X : Type*} [PseudoMetricSpace X] {s : Set X} {p : ℕ} {μ : ℝ}
    {T : X → X} (hs : MapsTo T s s) (hp : 0 < p) (hμ₀ : 0 ≤ μ) (hμp : μ ^ p < 1 / 3)
    (hT : ∀ x ∈ s, ∀ y ∈ s, dist (T x) (T y) ≤ μ * dist x y) :
    IsSinghContractionOn s p (μ ^ p / (1 - μ ^ p)) T :=
  of_dist_iterate_le_mul hp (pow_nonneg hμ₀ p) hμp
    (fun _ hx _ hy ↦ dist_iterate_le_pow_mul_on hs hμ₀ hT p hx hy)

/-- Invariant-subset Singh fixed-point theorem: if $s \subseteq X$ is nonempty, complete, and
forward-invariant under $T$, and $T$ is a Singh contraction on $s$, then $T$ admits a unique fixed
point in $s$. -/
theorem existsUnique_fixedPt {X : Type*} [MetricSpace X] {s : Set X} {p : ℕ} {a : ℝ}
    {T : X → X} (h : IsSinghContractionOn s p a T) (hsc : IsComplete s) (hsne : s.Nonempty)
    (hs : MapsTo T s s) : ∃! x ∈ s, IsFixedPt T x := by
  have : CompleteSpace s := hsc.completeSpace_coe
  have : Nonempty s := hsne.to_subtype
  have hsub := h.isSinghContraction_restrict hs
  refine ⟨hsub.fixedPoint.val, ⟨hsub.fixedPoint.property, ?_⟩, fun y ⟨hys, hy_fp⟩ ↦ ?_⟩
  · simpa only [IsFixedPt, MapsTo.val_restrict_apply] using
      congrArg Subtype.val hsub.isFixedPt_fixedPoint.eq
  · have hy_sub : IsFixedPt (hs.restrict T s s) ⟨y, hys⟩ := Subtype.ext hy_fp.eq
    exact congrArg Subtype.val (hsub.eq_fixedPoint_of_isFixedPt hy_sub)

/-- Closed invariant-subset Singh fixed-point theorem on a complete metric space. -/
theorem existsUnique_fixedPt_of_isClosed {X : Type*} [MetricSpace X] [CompleteSpace X]
    {s : Set X} {p : ℕ} {a : ℝ} {T : X → X} (h : IsSinghContractionOn s p a T)
    (hsc : IsClosed s) (hsne : s.Nonempty) (hs : MapsTo T s s) :
    ∃! x ∈ s, IsFixedPt T x :=
  h.existsUnique_fixedPt hsc.isComplete hsne hs

/-- Orbit convergence on a complete forward-invariant subset $s \subseteq X$: for every
$x_0 \in s$, the Picard orbit $T^{[n]}(x_0)$ converges to the unique fixed point $q \in s$. -/
theorem tendsto_iterate {X : Type*} [MetricSpace X] {s : Set X} {p : ℕ} {a : ℝ} {T : X → X}
    (h : IsSinghContractionOn s p a T) (hsc : IsComplete s) (hs : MapsTo T s s)
    {q : X} (hq : q ∈ s) (hq_fp : IsFixedPt T q) {x₀ : X} (hx₀ : x₀ ∈ s) :
    Tendsto (fun n ↦ T^[n] x₀) atTop (𝓝 q) := by
  have : CompleteSpace s := hsc.completeSpace_coe
  have : Nonempty s := ⟨⟨q, hq⟩⟩
  have hsub := h.isSinghContraction_restrict hs
  have hq_sub : (⟨q, hq⟩ : s) = hsub.fixedPoint :=
    hsub.eq_fixedPoint_of_isFixedPt (Subtype.ext hq_fp.eq)
  have ht := (continuous_subtypeVal.tendsto hsub.fixedPoint).comp
    (hsub.tendsto_iterate ⟨x₀, hx₀⟩)
  rw [← hq_sub] at ht
  refine ht.congr fun n ↦ ?_
  simp [MapsTo.iterate_restrict]

end IsSinghContractionOn

end SubsetSinghContraction

section SinghWitnesses

/-- Separating discontinuous witness $T : \mathbb{R} \to \mathbb{R}$ sending $1 \mapsto 1/2$ and
all $x \ne 1$ to $0$. Its second iterate vanishes identically, so $T$ is a Singh contraction of
order $2$ without being a Kannan contraction, a Banach contraction, or continuous. -/
noncomputable def singhNonKannanMap (x : ℝ) : ℝ := if x = 1 then 1 / 2 else 0

/-- Explicit unfolding formula for `singhNonKannanMap`. -/
lemma singhNonKannanMap_def :
    singhNonKannanMap = fun x : ℝ ↦ if x = 1 then 1 / 2 else 0 := by
  rfl

/-- Evaluation formula for `singhNonKannanMap x`. -/
@[simp, grind =]
lemma singhNonKannanMap_apply (x : ℝ) :
    singhNonKannanMap x = if x = 1 then 1 / 2 else 0 := by
  rfl

/-- The second iterate of `singhNonKannanMap` is identically zero on $\mathbb{R}$. -/
@[simp]
theorem singhNonKannanMap_iterate_two (x : ℝ) : (singhNonKannanMap^[2]) x = 0 := by
  rw [iterate_succ_apply', iterate_one]
  by_cases hx : x = 1
  · subst hx
    norm_num [singhNonKannanMap_apply]
  · simp [singhNonKannanMap_apply, hx]

/-- `singhNonKannanMap` is a Singh contraction of order $p = 2$ and parameter $a = 1/4$. -/
theorem isSinghContraction_singhNonKannanMap :
    IsSinghContraction 2 (1 / 4) singhNonKannanMap := by
  refine isSinghContraction_iff.mpr ⟨by norm_num, by norm_num, by norm_num, fun x y ↦ ?_⟩
  simp only [singhNonKannanMap_iterate_two, dist_self]
  positivity

/-- `singhNonKannanMap` is not a Kannan contraction for any parameter $a \in \mathbb{R}$. -/
theorem not_isKannanContraction_singhNonKannanMap (a : ℝ) :
    ¬ IsKannanContraction a singhNonKannanMap := by
  intro h
  have hle := h.2.2 1 (1 / 2)
  norm_num [singhNonKannanMap_apply, Real.dist_eq] at hle
  linarith [h.2.1]

/-- `singhNonKannanMap` is not continuous on $\mathbb{R}$. -/
theorem not_continuous_singhNonKannanMap : ¬ Continuous singhNonKannanMap :=
  not_continuous_of_right_seq_eq (x₀ := 1) (y := 0)
    (fun n ↦ by
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      simp only [singhNonKannanMap_apply]
      split_ifs with h <;> [linarith; rfl])
    (by norm_num [singhNonKannanMap_apply])

/-- `singhNonKannanMap` is not a Banach contraction (`ContractingWith`) for any $K$. -/
theorem not_contractingWith_singhNonKannanMap (K : ℝ≥0) :
    ¬ ContractingWith K singhNonKannanMap :=
  fun hK ↦ not_continuous_singhNonKannanMap hK.2.continuous

/-- Non-vacuity and separation witness: there exists a discontinuous Singh contraction of
order $2$ on a `Nontrivial` complete metric space that is not a Kannan contraction for any $a$. -/
theorem exists_nontrivial_isSinghContraction_not_kannan :
    ∃ (X : Type) (m : MetricSpace X) (T : X → X),
      Nontrivial X ∧ @CompleteSpace X m.toUniformSpace ∧
        ¬ Continuous[m.toUniformSpace.toTopologicalSpace,
          m.toUniformSpace.toTopologicalSpace] T ∧
        (∀ a, ¬ @IsKannanContraction X m.toPseudoMetricSpace a T) ∧
        @IsSinghContraction X m.toPseudoMetricSpace 2 (1 / 4) T :=
  ⟨ℝ, inferInstance, singhNonKannanMap, inferInstance, inferInstance,
    not_continuous_singhNonKannanMap, not_isKannanContraction_singhNonKannanMap,
    isSinghContraction_singhNonKannanMap⟩

/-- The identity map on $\mathbb{R}$ is not a Singh contraction for any $(p, a)$. -/
theorem not_isSinghContraction_id (p : ℕ) (a : ℝ) : ¬ IsSinghContraction p a (id : ℝ → ℝ) :=
  fun h ↦ zero_ne_one (h.eq_of_isFixedPt (isFixedPt_id 0) (isFixedPt_id 1))

/-- Non-tautology witness: there exists a map on $\mathbb{R}$ failing `IsSinghContraction` for all
parameters $(p, a)$. -/
theorem exists_not_isSinghContraction : ∃ T : ℝ → ℝ, ∀ p a, ¬ IsSinghContraction p a T :=
  ⟨id, not_isSinghContraction_id⟩

/-- Sharpness of $a < 1/2$ in Singh's fixed-point theorem: via `kannanThresholdSet` and
`kannanThresholdMap` at $p = 1$ and $a = 1/2$, there exists a `Nontrivial` complete metric space,
a self-map $T$, and $p > 0$ satisfying the Singh inequality with $a = 1/2$ and no fixed points. -/
theorem exists_nontrivial_complete_singh_half_fixedPt_free :
    ∃ (X : Type) (m : MetricSpace X) (T : X → X) (p : ℕ),
      Nontrivial X ∧ @CompleteSpace X m.toUniformSpace ∧ 0 < p ∧
        (∀ x y, m.dist (T^[p] x) (T^[p] y) ≤
          (1 / 2) * (m.dist x (T^[p] x) + m.dist y (T^[p] y))) ∧
        fixedPoints T = ∅ :=
  ⟨kannanThresholdSet, inferInstance, kannanThresholdMap, 1, inferInstance, inferInstance,
    Nat.one_pos, dist_kannanThresholdMap_le_half, fixedPoints_kannanThresholdMap_eq_empty⟩

end SinghWitnesses

end FixedPoint
