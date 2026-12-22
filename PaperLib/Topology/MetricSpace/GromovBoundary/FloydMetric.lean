module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Topology.MetricSpace.Completion
public import Mathlib.Topology.MetricSpace.GromovProduct

import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Unit-Geodesic Spaces and the Exponential Floyd Metric

Unit-step discrete paths (`Metric.IsUnitStepPath`), unit-geodesic metric spaces
(`Metric.IsUnitGeodesicSpace`), extended-real decay (`Metric.expNegMulENNReal`), and the
exponential Floyd metric (`Metric.floydDist`) with wrapper `Metric.FloydSpace`.

For basepoint $o \in X$ and $a \in \mathbb{R}$, the Floyd length of $\gamma: \mathbb{N} \to X$
of length $k \in \mathbb{N}$ is
$$\ell_{o, a}(\gamma) = \sum_{i = 0}^{k - 1} \exp\bigl(-a \max(\mathrm{dist}(o, \gamma(i)),
  \mathrm{dist}(o, \gamma(i + 1)))\bigr).$$
On any unit-geodesic space, the infimum over unit-step paths defines a genuine metric
`Metric.floydDist` for all $a \in \mathbb{R}$ (recovering `dist` at $a = 0$). For $a > 0$,
`floydDist o a x y` satisfies the Gromov-product bound
$\frac{1 + e^{-a}}{1 - e^{-a}} e^{-a (x \mid y)_o} \le \frac{2}{1 - e^{-a}} e^{-a (x \mid y)_o}$,
global diameter bound $\frac{2 e^{-a}}{1 - e^{-a}}$, and basepoint shift factor
$e^{|a|\,\mathrm{dist}(o, o')}$. Every point of `Metric.FloydSpace o a` is isolated in its metric
completion, so the Floyd boundary is closed and sequences converging to it escape to infinity.

## Main declarations

- `Metric.expNegMulENNReal`: extended-real decay $t \mapsto e^{-a t}$ on $[0, \infty]$.
- `Metric.IsUnitStepPath`, `Metric.IsUnitGeodesicSpace`: unit-step paths and geodesic spaces.
- `Metric.floydPathLength`, `Metric.floydPathSet`, `Metric.floydDist`: Floyd length and metric.
- `Metric.exp_neg_abs_le_floydDist_of_ne`, `Metric.floydDist_pos_of_ne`: quantitative separation.
- `Metric.floydDist_le_sharp_exp_gromovProduct`, `Metric.floydDist_le_exp_gromovProduct`:
  Gromov-product upper bounds for $a > 0$.
- `Metric.floydDist_basepoint_le`, `Metric.floydDist_le_sharp_const`, `Metric.floydDist_le_const`:
  basepoint and global diameter bounds for $a > 0$.
- `Metric.floydDist_change_basepoint_le_abs`, `Metric.floydDist_change_basepoint_le`,
  `Metric.exp_neg_mul_floydDist_le`: basepoint-change bi-Lipschitz comparison.
- `Metric.FloydSpace`: single-field wrapper with `MetricSpace`, `BoundedSpace`, basepoint
  Lipschitz bound, and metric completion isolation.
- `Int.instIsUnitGeodesicSpace`, `Metric.floydDist_int_zero_one`,
  `Metric.cauchySeq_floydSpace_int_natCast`, `Metric.not_isUnitGeodesicSpace_real`: witnesses.

## Source correspondence

- `Metric.expNegMulENNReal`, `Metric.IsUnitStepPath`,
  `Metric.IsUnitGeodesicSpace`, `Metric.floydPathLength`, `Metric.floydDist`, `Metric.FloydSpace`.
- `Metric.expNegMulENNReal`, `Metric.expNegMulENNReal_def`,
  `Metric.IsUnitStepPath`, `Metric.isUnitStepPath_def`, `Metric.IsUnitGeodesicSpace`,
  `Metric.floydPathLength`, `Metric.floydPathLength_def`, `Metric.floydPathSet`,
  `Metric.floydPathSet_def`, `Metric.floydDist`, `Metric.floydDist_def`, `Metric.FloydSpace`.
- `Metric.floydDist_nonneg`, `Metric.floydDist_self`,
  `Metric.floydDist_comm`, `Metric.floydDist_triangle`, `Metric.exp_neg_abs_le_floydDist_of_ne`,
  `Metric.floydDist_pos_of_ne`, `Metric.floydDist_le_sharp_exp_gromovProduct`,
  `Metric.floydDist_le_exp_gromovProduct`, `Metric.floydDist_le_sharp_const`,
  `Metric.floydDist_le_const`, `Metric.floydDist_change_basepoint_le_abs`,
  `Metric.floydDist_change_basepoint_le`, `Metric.exp_neg_mul_floydDist_le`,
  `Metric.FloydSpace.instMetricSpace`, `Metric.FloydSpace.ball_coe_completion_eq_singleton`,
  `Metric.FloydSpace.tendsto_dist_atTop_of_tendsto_completion`, `Int.instIsUnitGeodesicSpace`,
  `Metric.cauchySeq_floydSpace_int_natCast`, `Metric.not_isUnitGeodesicSpace_real`.
-/

@[expose] public section

open scoped ENNReal NNReal Topology
open Filter Set

namespace Metric

/-! ### Extended-Real Exponential Decay -/

section ExpNegMulENNReal

/-- Extended-real exponential decay $t \mapsto \exp(-a \cdot t)$ on $[0, \infty]$, set to $0$ at
$t = \infty$. For $a > 0$ this is strictly antitone and continuous on $[0, \infty]$. -/
noncomputable def expNegMulENNReal (a : ℝ) (t : ℝ≥0∞) : ℝ :=
  if t = ⊤ then 0 else Real.exp (-a * t.toReal)

/-- Equational unfolding of `Metric.expNegMulENNReal`. -/
theorem expNegMulENNReal_def (a : ℝ) (t : ℝ≥0∞) :
    expNegMulENNReal a t = if t = ⊤ then 0 else Real.exp (-a * t.toReal) := rfl

@[simp, grind =] lemma expNegMulENNReal_top (a : ℝ) : expNegMulENNReal a ⊤ = 0 := by
  simp [expNegMulENNReal]

@[simp, grind =] lemma expNegMulENNReal_zero (a : ℝ) : expNegMulENNReal a 0 = 1 := by
  simp [expNegMulENNReal]

@[simp, grind =] lemma expNegMulENNReal_coe (a : ℝ) (r : ℝ≥0) :
    expNegMulENNReal a (r : ℝ≥0∞) = Real.exp (-a * (r : ℝ)) := by simp [expNegMulENNReal]

/-- Evaluation of `Metric.expNegMulENNReal` on `ENNReal.ofReal r` for $r \ge 0$. -/
lemma expNegMulENNReal_ofReal (a : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    expNegMulENNReal a (ENNReal.ofReal r) = Real.exp (-a * r) := by
  simp [expNegMulENNReal, ENNReal.toReal_ofReal hr]

/-- Evaluation of `Metric.expNegMulENNReal` away from $\infty$. -/
lemma expNegMulENNReal_eq_exp_of_ne_top (a : ℝ) {t : ℝ≥0∞} (ht : t ≠ ⊤) :
    expNegMulENNReal a t = Real.exp (-a * t.toReal) := by simp [expNegMulENNReal, ht]

/-- `Metric.expNegMulENNReal` is always nonnegative. -/
lemma expNegMulENNReal_nonneg (a : ℝ) (t : ℝ≥0∞) : 0 ≤ expNegMulENNReal a t := by
  by_cases ht : t = ⊤
  · simp [ht]
  · rw [expNegMulENNReal_eq_exp_of_ne_top a ht]; exact (Real.exp_pos _).le

/-- `Metric.expNegMulENNReal` is strictly positive on finite extended nonnegative reals. -/
lemma expNegMulENNReal_pos_of_ne_top (a : ℝ) {t : ℝ≥0∞} (ht : t ≠ ⊤) :
    0 < expNegMulENNReal a t := by
  rw [expNegMulENNReal_eq_exp_of_ne_top a ht]; exact Real.exp_pos _

@[simp, grind =] lemma expNegMulENNReal_eq_zero_iff (a : ℝ) (t : ℝ≥0∞) :
    expNegMulENNReal a t = 0 ↔ t = ⊤ := by
  by_cases ht : t = ⊤
  · simp [ht]
  · simp [ht, expNegMulENNReal_eq_exp_of_ne_top a ht, (Real.exp_pos _).ne']

/-- For $a \ge 0$, `Metric.expNegMulENNReal a` is antitone on $[0, \infty]$. -/
theorem expNegMulENNReal_anti {a : ℝ} (ha : 0 ≤ a) : Antitone (expNegMulENNReal a) := by
  intro s t hst
  by_cases ht : t = ⊤
  · rw [ht, expNegMulENNReal_top]; exact expNegMulENNReal_nonneg a s
  · rw [expNegMulENNReal_eq_exp_of_ne_top a (ne_top_of_le_ne_top ht hst),
      expNegMulENNReal_eq_exp_of_ne_top a ht]
    exact Real.exp_le_exp.mpr (by nlinarith [ENNReal.toReal_mono ht hst])

/-- For $a \ge 0$, `Metric.expNegMulENNReal a t ≤ 1`. -/
lemma expNegMulENNReal_le_one {a : ℝ} (ha : 0 ≤ a) (t : ℝ≥0∞) : expNegMulENNReal a t ≤ 1 := by
  simpa using expNegMulENNReal_anti ha (zero_le (a := t))

/-- For $a > 0$, `Metric.expNegMulENNReal a` is strictly antitone on $[0, \infty]$. -/
theorem expNegMulENNReal_strictAnti {a : ℝ} (ha : 0 < a) : StrictAnti (expNegMulENNReal a) := by
  intro s t hst
  have hs : s ≠ ⊤ := ne_top_of_lt hst
  by_cases ht : t = ⊤
  · rw [ht, expNegMulENNReal_top]; exact expNegMulENNReal_pos_of_ne_top a hs
  · rw [expNegMulENNReal_eq_exp_of_ne_top a hs, expNegMulENNReal_eq_exp_of_ne_top a ht]
    exact Real.exp_lt_exp.mpr (by nlinarith [ENNReal.toReal_strict_mono ht hst])

/-- For $a > 0$, $\exp(-a \cdot t) \to 0$ as $t \to \infty$ in $[0, \infty]$. -/
theorem tendsto_expNegMulENNReal_top {a : ℝ} (ha : 0 < a) :
    Tendsto (expNegMulENNReal a) (𝓝 ⊤) (𝓝 0) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  let M : ℝ := max 0 (-Real.log ε / a) + 1
  have hM : 0 < M := by positivity
  filter_upwards [eventually_gt_nhds (ENNReal.ofReal_lt_top (r := M))] with t ht
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (expNegMulENNReal_nonneg a t)]
  by_cases htop : t = ⊤
  · simpa [htop] using hε
  · rw [expNegMulENNReal_eq_exp_of_ne_top a htop]
    have hMlt : M < t.toReal := by
      simpa [ENNReal.toReal_ofReal hM.le] using ENNReal.toReal_strict_mono htop ht
    have hlog : -Real.log ε / a < t.toReal :=
      (lt_of_le_of_lt (le_max_right _ _) (lt_add_one _)).trans hMlt
    have hmul := mul_lt_mul_of_pos_left hlog ha
    rw [mul_div_cancel₀ _ ha.ne'] at hmul
    exact (Real.exp_lt_exp.mpr (by linarith)).trans_eq (Real.exp_log hε)

/-- For $a > 0$, `Metric.expNegMulENNReal a` is continuous on $[0, \infty]$. -/
theorem continuous_expNegMulENNReal {a : ℝ} (ha : 0 < a) : Continuous (expNegMulENNReal a) := by
  rw [continuous_iff_continuousAt]; intro t
  by_cases ht : t = ⊤
  · rw [ht, ContinuousAt, expNegMulENNReal_top]; exact tendsto_expNegMulENNReal_top ha
  · have hcont : ContinuousAt (fun s : ℝ≥0∞ ↦ Real.exp (-a * s.toReal)) t :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousAt.comp
        (ENNReal.continuousAt_toReal ht)
    refine hcont.congr ?_
    filter_upwards [eventually_ne_nhds ht] with s hs
    exact (expNegMulENNReal_eq_exp_of_ne_top a hs).symm

end ExpNegMulENNReal

/-! ### Unit-Step Paths and Unit-Geodesic Spaces -/

section UnitStepPaths

variable {X : Type*} [PseudoMetricSpace X]

/-- A discrete path $\gamma : \mathbb{N} \to X$ of length $k \in \mathbb{N}$ is a unit-step path
from $x$ to $y$ if $\gamma(0) = x$, $\gamma(k) = y$, and $\mathrm{dist}(\gamma(i), \gamma(i+1)) = 1$
for every $i < k$. -/
def IsUnitStepPath (x y : X) (k : ℕ) (γ : ℕ → X) : Prop :=
  γ 0 = x ∧ γ k = y ∧ ∀ i < k, dist (γ i) (γ (i + 1)) = 1

/-- Equational unfolding of `Metric.IsUnitStepPath`. -/
theorem isUnitStepPath_def (x y : X) (k : ℕ) (γ : ℕ → X) :
    IsUnitStepPath x y k γ = (γ 0 = x ∧ γ k = y ∧ ∀ i < k, dist (γ i) (γ (i + 1)) = 1) := rfl

@[simp, grind =] lemma isUnitStepPath_iff (x y : X) (k : ℕ) (γ : ℕ → X) :
    IsUnitStepPath x y k γ ↔ γ 0 = x ∧ γ k = y ∧ ∀ i < k, dist (γ i) (γ (i + 1)) = 1 := Iff.rfl

/-- The constant path of length $0$ is a unit-step path from $x$ to $x$. -/
lemma isUnitStepPath_refl (x : X) : IsUnitStepPath x x 0 (fun _ ↦ x) :=
  ⟨rfl, rfl, fun _ hi ↦ absurd hi (Nat.not_lt_zero _)⟩

/-- A single edge at unit distance yields a unit-step path of length $1$. -/
lemma isUnitStepPath_single {x y : X} (h : dist x y = 1) :
    IsUnitStepPath x y 1 (fun i ↦ if i = 0 then x else y) :=
  ⟨by simp, by simp, fun i hi ↦ by obtain rfl := Nat.lt_one_iff.mp hi; simpa using h⟩

/-- A unit-step path between distinct points has length at least $1$. -/
lemma IsUnitStepPath.pos_of_ne {x y : X} {k : ℕ} {γ : ℕ → X}
    (h : IsUnitStepPath x y k γ) (hne : x ≠ y) : 1 ≤ k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact absurd (h.1.symm.trans h.2.1) hne
  · exact hk

/-- Reversing a unit-step path from $x$ to $y$ produces a unit-step path from $y$ to $x$. -/
theorem IsUnitStepPath.reverse {x y : X} {k : ℕ} {γ : ℕ → X} (h : IsUnitStepPath x y k γ) :
    IsUnitStepPath y x k (fun i ↦ γ (k - i)) := by
  refine ⟨by simpa using h.2.1, by simpa using h.1, fun i hi ↦ ?_⟩
  dsimp only; rw [dist_comm, ← show k - (i + 1) + 1 = k - i by omega]
  exact h.2.2 (k - (i + 1)) (by omega)

/-- Concatenating unit-step paths from $x$ to $y$ and $y$ to $z$ gives a unit-step path
from $x$ to $z$ of length $k_1 + k_2$. -/
theorem IsUnitStepPath.append {x y z : X} {k₁ k₂ : ℕ} {γ₁ γ₂ : ℕ → X}
    (h₁ : IsUnitStepPath x y k₁ γ₁) (h₂ : IsUnitStepPath y z k₂ γ₂) :
    IsUnitStepPath x z (k₁ + k₂) (fun i ↦ if i ≤ k₁ then γ₁ i else γ₂ (i - k₁)) := by
  refine ⟨by simp [h₁.1], ?_, fun i hi ↦ ?_⟩
  · by_cases hk₂ : k₂ = 0
    · subst hk₂; simp [h₁.2.1, h₂.1.symm.trans h₂.2.1]
    · simp [show ¬ k₁ + k₂ ≤ k₁ by omega, h₂.2.1]
  · dsimp only
    by_cases hi1 : i < k₁
    · have hle2 : i + 1 ≤ k₁ := hi1
      simp only [hi1.le, hle2, ↓reduceIte]; exact h₁.2.2 i hi1
    · by_cases heq : i = k₁
      · subst heq
        simp only [le_refl, ↓reduceIte, show ¬ i + 1 ≤ i by omega, Nat.add_sub_cancel_left]
        rw [h₁.2.1, ← h₂.1]; exact h₂.2.2 0 (by omega)
      · simp only [show ¬ i ≤ k₁ by omega, show ¬ i + 1 ≤ k₁ by omega, ↓reduceIte,
          show i + 1 - k₁ = i - k₁ + 1 by omega]
        exact h₂.2.2 (i - k₁) (by omega)

/-- Prefix of length $m \le k$ of a unit-step path. -/
lemma IsUnitStepPath.take {x y : X} {k : ℕ} {γ : ℕ → X}
    (h : IsUnitStepPath x y k γ) {m : ℕ} (hm : m ≤ k) : IsUnitStepPath x (γ m) m γ :=
  ⟨h.1, rfl, fun i hi ↦ h.2.2 i (hi.trans_le hm)⟩

/-- Suffix starting at $m \le k$ of a unit-step path. -/
lemma IsUnitStepPath.drop {x y : X} {k : ℕ} {γ : ℕ → X}
    (h : IsUnitStepPath x y k γ) {m : ℕ} (hm : m ≤ k) :
    IsUnitStepPath (γ m) y (k - m) (fun i ↦ γ (m + i)) := by
  refine ⟨by simp, ?_, fun i hi ↦ ?_⟩
  · dsimp only; rw [Nat.add_sub_cancel' hm]; exact h.2.1
  · dsimp only; simpa only [Nat.add_assoc] using h.2.2 (m + i) (by omega)

/-- Distance between endpoints of a unit-step path is bounded by its step count $k$. -/
theorem IsUnitStepPath.dist_le {x y : X} {k : ℕ} {γ : ℕ → X}
    (h : IsUnitStepPath x y k γ) : dist x y ≤ (k : ℝ) := by
  induction k generalizing y with
  | zero => rw [h.1.symm.trans h.2.1, dist_self, Nat.cast_zero]
  | succ k ih =>
    have h1 := ih (h.take (Nat.le_succ k))
    have h2 : dist (γ k) y = 1 := h.2.1 ▸ h.2.2 k (Nat.lt_succ_self k)
    push_cast; linarith [dist_triangle x (γ k) y]

/-- Along a unit-step geodesic ($\mathrm{dist}(x, y) = k$), $\mathrm{dist}(\gamma(i), \gamma(j)) =
j - i$ for all $i \le j \le k$. -/
theorem IsUnitStepPath.dist_eq_of_geodesic {x y : X} {k : ℕ} {γ : ℕ → X}
    (h : IsUnitStepPath x y k γ) (hgeo : dist x y = (k : ℝ))
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ k) : dist (γ i) (γ j) = ((j - i : ℕ) : ℝ) := by
  have h1 : dist x (γ i) ≤ (i : ℝ) := (h.take (hij.trans hj)).dist_le
  have h2 : dist (γ i) (γ j) ≤ ((j - i : ℕ) : ℝ) := ((h.take hj).drop hij).dist_le
  have h3 : dist (γ j) y ≤ ((k - j : ℕ) : ℝ) := (h.drop hj).dist_le
  have hsum : (i : ℝ) + ((j - i : ℕ) : ℝ) + ((k - j : ℕ) : ℝ) = (k : ℝ) := by
    exact_mod_cast (show i + (j - i) + (k - j) = k by omega)
  linarith [dist_triangle x (γ j) y, dist_triangle x (γ i) (γ j)]

/-- Along a unit-step geodesic from $x$ to $y$ of length $k$, $\mathrm{dist}(x, \gamma(i)) = i$. -/
lemma IsUnitStepPath.dist_start_eq_of_geodesic {x y : X} {k : ℕ} {γ : ℕ → X}
    (h : IsUnitStepPath x y k γ) (hgeo : dist x y = (k : ℝ)) {i : ℕ} (hi : i ≤ k) :
    dist x (γ i) = (i : ℝ) := by
  rw [← h.1]; simpa only [Nat.sub_zero] using h.dist_eq_of_geodesic hgeo (Nat.zero_le i) hi

/-- Along a unit-step geodesic from $x$ to $y$ of length $k$, $\mathrm{dist}(\gamma(i), y) = k - i$.
-/
lemma IsUnitStepPath.dist_end_eq_of_geodesic {x y : X} {k : ℕ} {γ : ℕ → X}
    (h : IsUnitStepPath x y k γ) (hgeo : dist x y = (k : ℝ)) {i : ℕ} (hi : i ≤ k) :
    dist (γ i) y = ((k - i : ℕ) : ℝ) := by
  rw [← h.2.1]; exact h.dist_eq_of_geodesic hgeo hi le_rfl

end UnitStepPaths

section UnitGeodesicSpace

/-- A metric space $X$ is a unit-geodesic space if every pair of points $x, y \in X$ is connected
by a unit-step path of length equal to $\mathrm{dist}(x, y) \in \mathbb{N}$. -/
class IsUnitGeodesicSpace (X : Type*) [MetricSpace X] : Prop where
  /-- Every pair of points admits a unit-step geodesic path. -/
  exists_unitGeodesic : ∀ x y : X,
    ∃ (k : ℕ) (γ : ℕ → X), dist x y = (k : ℝ) ∧ IsUnitStepPath x y k γ

variable (X : Type*) [MetricSpace X] in
/-- Logical characterization of `Metric.IsUnitGeodesicSpace`. -/
theorem isUnitGeodesicSpace_iff :
    IsUnitGeodesicSpace X ↔
      ∀ x y : X, ∃ (k : ℕ) (γ : ℕ → X), dist x y = (k : ℝ) ∧ IsUnitStepPath x y k γ :=
  ⟨fun h ↦ h.exists_unitGeodesic, fun h ↦ ⟨h⟩⟩

section Derived

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

/-- Every distance in a unit-geodesic space is a natural number. -/
lemma IsUnitGeodesicSpace.exists_nat_dist [IsUnitGeodesicSpace X] (x y : X) :
    ∃ k : ℕ, dist x y = (k : ℝ) := by
  obtain ⟨k, _, hk, _⟩ := IsUnitGeodesicSpace.exists_unitGeodesic x y; exact ⟨k, hk⟩

/-- Distinct points in a unit-geodesic space are at distance at least $1$. -/
lemma IsUnitGeodesicSpace.one_le_dist_of_ne [IsUnitGeodesicSpace X]
    {x y : X} (hne : x ≠ y) : (1 : ℝ) ≤ dist x y := by
  obtain ⟨k, γ, hk, hγ⟩ := IsUnitGeodesicSpace.exists_unitGeodesic x y
  rw [hk]; exact_mod_cast hγ.pos_of_ne hne

/-- Every unit-geodesic space has the discrete topology. -/
theorem IsUnitGeodesicSpace.discreteTopology [IsUnitGeodesicSpace X] : DiscreteTopology X := by
  refine discreteTopology_iff_isOpen_singleton.mpr fun x ↦ ?_
  have hball : ball x (1 / 2) = {x} := by
    ext y; simp only [mem_ball, mem_singleton_iff]
    exact ⟨fun hlt ↦ by_contra fun hne ↦ by
      linarith [IsUnitGeodesicSpace.one_le_dist_of_ne hne], fun h ↦ by simp [h]⟩
  exact hball ▸ isOpen_ball

/-- Isometric equivalences preserve the unit-geodesic property. -/
theorem _root_.IsometryEquiv.isUnitGeodesicSpace [IsUnitGeodesicSpace X] (e : X ≃ᵢ Y) :
    IsUnitGeodesicSpace Y := by
  refine ⟨fun u v ↦ ?_⟩
  obtain ⟨k, γ, hk, hγ⟩ := IsUnitGeodesicSpace.exists_unitGeodesic (e.symm u) (e.symm v)
  exact ⟨k, fun i ↦ e (γ i), by simpa only [e.symm.dist_eq] using hk,
    by simp [hγ.1], by simp [hγ.2.1], fun i hi ↦ by rw [e.dist_eq]; exact hγ.2.2 i hi⟩

/-- `Metric.IsUnitGeodesicSpace` is invariant under isometric equivalence. -/
theorem _root_.IsometryEquiv.isUnitGeodesicSpace_iff (e : X ≃ᵢ Y) :
    IsUnitGeodesicSpace X ↔ IsUnitGeodesicSpace Y :=
  ⟨fun h ↦ @IsometryEquiv.isUnitGeodesicSpace X Y _ _ h e,
    fun h ↦ @IsometryEquiv.isUnitGeodesicSpace Y X _ _ h e.symm⟩

end Derived

end UnitGeodesicSpace

/-! ### Exponential Floyd Path Length and Floyd Distance -/

section FloydPathLength

variable {X : Type*} [PseudoMetricSpace X]

/-- Exponential Floyd length
$\sum_{i=0}^{k-1} \exp(-a \max(\mathrm{dist}(o, \gamma(i)), \mathrm{dist}(o, \gamma(i+1))))$
of a discrete path $\gamma : \mathbb{N} \to X$ of length $k$. -/
noncomputable def floydPathLength (o : X) (a : ℝ) (k : ℕ) (γ : ℕ → X) : ℝ :=
  ∑ i ∈ Finset.range k, Real.exp (-a * max (dist o (γ i)) (dist o (γ (i + 1))))

/-- Equational unfolding of `Metric.floydPathLength`. -/
theorem floydPathLength_def (o : X) (a : ℝ) (k : ℕ) (γ : ℕ → X) :
    floydPathLength o a k γ =
      ∑ i ∈ Finset.range k, Real.exp (-a * max (dist o (γ i)) (dist o (γ (i + 1)))) := rfl

@[simp, grind =] lemma floydPathLength_zero (o : X) (a : ℝ) (γ : ℕ → X) :
    floydPathLength o a 0 γ = 0 := by simp [floydPathLength]

@[simp, grind =] lemma floydPathLength_one (o : X) (a : ℝ) (γ : ℕ → X) :
    floydPathLength o a 1 γ = Real.exp (-a * max (dist o (γ 0)) (dist o (γ 1))) := by
  simp [floydPathLength]

/-- Step-by-step recursion for `Metric.floydPathLength`. -/
lemma floydPathLength_succ (o : X) (a : ℝ) (k : ℕ) (γ : ℕ → X) :
    floydPathLength o a (k + 1) γ =
      floydPathLength o a k γ + Real.exp (-a * max (dist o (γ k)) (dist o (γ (k + 1)))) :=
  Finset.sum_range_succ _ k

/-- `Metric.floydPathLength` is always nonnegative. -/
lemma floydPathLength_nonneg (o : X) (a : ℝ) (k : ℕ) (γ : ℕ → X) :
    0 ≤ floydPathLength o a k γ := Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le

@[simp, grind =] lemma floydPathLength_zero_param (o : X) (k : ℕ) (γ : ℕ → X) :
    floydPathLength o 0 k γ = (k : ℝ) := by simp [floydPathLength]

/-- Reversing a discrete path preserves its Floyd length. -/
theorem floydPathLength_reverse (o : X) (a : ℝ) (k : ℕ) (γ : ℕ → X) :
    floydPathLength o a k (fun i ↦ γ (k - i)) = floydPathLength o a k γ := by
  rw [floydPathLength, floydPathLength]
  have hsum :
      ∑ i ∈ Finset.range k,
        Real.exp (-a * max (dist o (γ (k - i))) (dist o (γ (k - (i + 1))))) =
      ∑ i ∈ Finset.range k,
        Real.exp (-a * max (dist o (γ (k - 1 - i))) (dist o (γ (k - 1 - i + 1)))) :=
    Finset.sum_congr rfl fun i hi ↦ by
      have hik : i < k := Finset.mem_range.mp hi
      rw [show k - (i + 1) = k - 1 - i by omega, show k - i = k - 1 - i + 1 by omega, max_comm]
  rw [hsum]
  exact Finset.sum_range_reflect
    (fun j ↦ Real.exp (-a * max (dist o (γ j)) (dist o (γ (j + 1))))) k

/-- The Floyd length of a concatenated path equals the sum of the Floyd lengths of its pieces. -/
theorem floydPathLength_append (o : X) (a : ℝ) {k₁ k₂ : ℕ} {γ₁ γ₂ : ℕ → X}
    (h : γ₁ k₁ = γ₂ 0) :
    floydPathLength o a (k₁ + k₂) (fun i ↦ if i ≤ k₁ then γ₁ i else γ₂ (i - k₁)) =
      floydPathLength o a k₁ γ₁ + floydPathLength o a k₂ γ₂ := by
  rw [floydPathLength, Finset.sum_range_add]
  congr 1
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hik : i < k₁ := Finset.mem_range.mp hi; have hle2 : i + 1 ≤ k₁ := hik
    simp only [hik.le, hle2, ↓reduceIte]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hgt : ¬ k₁ + i + 1 ≤ k₁ := by omega
    by_cases hi0 : i = 0
    · subst hi0; simp only [Nat.add_zero, le_refl, ↓reduceIte, hgt, Nat.add_sub_cancel_left, h]
    · simp only [show ¬ k₁ + i ≤ k₁ by omega, hgt, ↓reduceIte,
        show k₁ + i - k₁ = i by omega, show k₁ + i + 1 - k₁ = i + 1 by omega]

private lemma abs_max_dist_sub_le (o o' u v : X) :
    |max (dist o u) (dist o v) - max (dist o' u) (dist o' v)| ≤ dist o o' := by
  have hle : ∀ a b : X, max (dist a u) (dist a v) ≤ dist a b + max (dist b u) (dist b v) :=
    fun a b ↦ max_le
      (by linarith [dist_triangle a b u, le_max_left (dist b u) (dist b v)])
      (by linarith [dist_triangle a b v, le_max_right (dist b u) (dist b v)])
  rw [abs_le]
  exact ⟨by linarith [hle o' o, dist_comm o' o], by linarith [hle o o']⟩

/-- Change-of-basepoint multiplicative bound on `Metric.floydPathLength` for all $a \in \mathbb{R}$.
-/
theorem floydPathLength_change_basepoint_le_abs (o o' : X) (a : ℝ) (k : ℕ) (γ : ℕ → X) :
    floydPathLength o' a k γ ≤ Real.exp (|a| * dist o o') * floydPathLength o a k γ := by
  rw [floydPathLength, floydPathLength, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
  have hmul : a * (max (dist o (γ i)) (dist o (γ (i + 1))) -
      max (dist o' (γ i)) (dist o' (γ (i + 1)))) ≤ |a| * dist o o' :=
    (le_abs_self _).trans <| by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (abs_max_dist_sub_le o o' _ _) (abs_nonneg a)
  linarith

end FloydPathLength

section FloydDistBasic

variable {X : Type*} [PseudoMetricSpace X]

private lemma sum_exp_offset_le {a : ℝ} (ha : 0 < a) (g : ℝ) (n : ℕ) :
    ∑ r ∈ Finset.range n, Real.exp (-a * (g + (r : ℝ))) ≤
      Real.exp (-a * g) / (1 - Real.exp (-a)) := by
  have hlt : Real.exp (-a) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hden : 0 < 1 - Real.exp (-a) := sub_pos.mpr hlt
  have h : ∀ r ∈ Finset.range n,
      Real.exp (-a * (g + (r : ℝ))) = Real.exp (-a * g) * (Real.exp (-a)) ^ r := fun r _ ↦ by
    rw [← Real.exp_natCast_mul, ← Real.exp_add]; congr 1; ring
  rw [Finset.sum_congr rfl h, ← Finset.mul_sum, geom_sum_eq hlt.ne, ← neg_div_neg_eq, neg_sub,
    neg_sub]
  have hfrac : (1 - Real.exp (-a) ^ n) / (1 - Real.exp (-a)) ≤ 1 / (1 - Real.exp (-a)) :=
    div_le_div_of_nonneg_right (by linarith [pow_nonneg (Real.exp_pos (-a)).le n]) hden.le
  calc Real.exp (-a * g) * ((1 - Real.exp (-a) ^ n) / (1 - Real.exp (-a)))
      ≤ Real.exp (-a * g) * (1 / (1 - Real.exp (-a))) := by gcongr
    _ = Real.exp (-a * g) / (1 - Real.exp (-a)) := by ring

/-- Set of exponential Floyd lengths of all unit-step paths from $x$ to $y$. -/
def floydPathSet (o : X) (a : ℝ) (x y : X) : Set ℝ :=
  { r : ℝ | ∃ (k : ℕ) (γ : ℕ → X), IsUnitStepPath x y k γ ∧ r = floydPathLength o a k γ }

/-- Equational unfolding of `Metric.floydPathSet`. -/
theorem floydPathSet_def (o : X) (a : ℝ) (x y : X) :
    floydPathSet o a x y =
      { r : ℝ | ∃ (k : ℕ) (γ : ℕ → X), IsUnitStepPath x y k γ ∧ r = floydPathLength o a k γ } :=
  rfl

@[simp, grind =] lemma mem_floydPathSet_iff (o : X) (a : ℝ) (x y : X) (r : ℝ) :
    r ∈ floydPathSet o a x y ↔
      ∃ (k : ℕ) (γ : ℕ → X), IsUnitStepPath x y k γ ∧ r = floydPathLength o a k γ := Iff.rfl

/-- Every `Metric.floydPathSet` is bounded below by $0$. -/
lemma bddBelow_floydPathSet (o : X) (a : ℝ) (x y : X) : BddBelow (floydPathSet o a x y) :=
  ⟨0, fun _ ⟨k, γ, _, hr⟩ ↦ hr ▸ floydPathLength_nonneg o a k γ⟩

/-- The exponential Floyd distance between $x$ and $y$ relative to basepoint $o$ and parameter
$a \in \mathbb{R}$, defined as the infimum of Floyd lengths over all unit-step paths from $x$
to $y$. -/
noncomputable def floydDist (o : X) (a : ℝ) (x y : X) : ℝ :=
  sInf (floydPathSet o a x y)

/-- Equational unfolding of `Metric.floydDist`. -/
theorem floydDist_def (o : X) (a : ℝ) (x y : X) :
    floydDist o a x y = sInf (floydPathSet o a x y) := rfl

/-- `Metric.floydDist` is bounded above by the Floyd length of any unit-step path. -/
lemma floydDist_le_pathLength (o : X) (a : ℝ) {x y : X} {k : ℕ} {γ : ℕ → X}
    (h : IsUnitStepPath x y k γ) : floydDist o a x y ≤ floydPathLength o a k γ :=
  csInf_le (bddBelow_floydPathSet o a x y) ⟨k, γ, h, rfl⟩

/-- `Metric.floydDist` is always nonnegative. -/
theorem floydDist_nonneg (o : X) (a : ℝ) (x y : X) : 0 ≤ floydDist o a x y :=
  Real.sInf_nonneg fun _ ⟨_, _, _, hr⟩ ↦ hr ▸ floydPathLength_nonneg o a _ _

@[simp, grind =] theorem floydDist_self (o : X) (a : ℝ) (x : X) : floydDist o a x x = 0 :=
  le_antisymm (by simpa only [floydPathLength_zero] using
    floydDist_le_pathLength o a (isUnitStepPath_refl x)) (floydDist_nonneg o a x x)

/-- `Metric.floydDist` is symmetric in $x$ and $y$. -/
theorem floydDist_comm (o : X) (a : ℝ) (x y : X) : floydDist o a x y = floydDist o a y x := by
  have hsub : ∀ u v : X, floydPathSet o a u v ⊆ floydPathSet o a v u :=
    fun u v _ ⟨k, γ, hγ, hr⟩ ↦
      ⟨k, fun i ↦ γ (k - i), hγ.reverse, hr.trans (floydPathLength_reverse o a k γ).symm⟩
  rw [floydDist, floydDist, Set.Subset.antisymm (hsub x y) (hsub y x)]

/-- Floyd distance between points $\gamma(m)$ and $\gamma(n)$ ($m \le n$) along a unit-step
geodesic ray with $\mathrm{dist}(o, \gamma(i)) = i$ is at most $\frac{e^{-a(m + 1)}}{1 - e^{-a}}$.
-/
theorem floydDist_ray_segment_le (o : X) {a : ℝ} (ha : 0 < a) {γ : ℕ → X}
    (hstep : ∀ i, dist (γ i) (γ (i + 1)) = 1) (hdist : ∀ i, dist o (γ i) = (i : ℝ))
    {m n : ℕ} (hmn : m ≤ n) :
    floydDist o a (γ m) (γ n) ≤ Real.exp (-a * ((m : ℝ) + 1)) / (1 - Real.exp (-a)) := by
  have hpath : IsUnitStepPath (γ m) (γ n) (n - m) (fun i ↦ γ (m + i)) :=
    ⟨by simp, by dsimp only; rw [Nat.add_sub_cancel' hmn],
      fun i _ ↦ by dsimp only; simpa only [Nat.add_assoc] using hstep (m + i)⟩
  have hsum : floydPathLength o a (n - m) (fun i ↦ γ (m + i)) =
      ∑ i ∈ Finset.range (n - m), Real.exp (-a * (((m : ℝ) + 1) + (i : ℝ))) :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [hdist (m + i), hdist (m + (i + 1)),
        max_eq_right (by exact_mod_cast (show m + i ≤ m + (i + 1) by omega))]
      congr 2; push_cast; ring
  exact (floydDist_le_pathLength o a hpath).trans
    (hsum.le.trans (sum_exp_offset_le ha ((m : ℝ) + 1) (n - m)))

end FloydDistBasic

section FloydDistGeodesic

variable {X : Type*} [MetricSpace X] [IsUnitGeodesicSpace X]

/-- In a unit-geodesic space, `Metric.floydPathSet` is nonempty for every pair of points. -/
lemma nonempty_floydPathSet (o : X) (a : ℝ) (x y : X) : (floydPathSet o a x y).Nonempty := by
  obtain ⟨k, γ, _, hγ⟩ := IsUnitGeodesicSpace.exists_unitGeodesic x y
  exact ⟨floydPathLength o a k γ, k, γ, hγ, rfl⟩

/-- Triangle inequality for `Metric.floydDist` on any unit-geodesic space and $a \in \mathbb{R}$. -/
theorem floydDist_triangle (o : X) (a : ℝ) (x y z : X) :
    floydDist o a x z ≤ floydDist o a x y + floydDist o a y z := by
  have hstep : ∀ r₁ ∈ floydPathSet o a x y, ∀ r₂ ∈ floydPathSet o a y z,
      floydDist o a x z ≤ r₁ + r₂ := by
    rintro _ ⟨k₁, γ₁, h₁, rfl⟩ _ ⟨k₂, γ₂, h₂, rfl⟩
    exact floydPathLength_append o a (h₁.2.1.trans h₂.1.symm) ▸
      floydDist_le_pathLength o a (h₁.append h₂)
  have h1 : ∀ r₁ ∈ floydPathSet o a x y, floydDist o a x z - r₁ ≤ floydDist o a y z :=
    fun r₁ hr₁ ↦ le_csInf (nonempty_floydPathSet o a y z) fun r₂ hr₂ ↦ by
      linarith [hstep r₁ hr₁ r₂ hr₂]
  have h2 : floydDist o a x z - floydDist o a y z ≤ floydDist o a x y :=
    le_csInf (nonempty_floydPathSet o a x y) fun r₁ hr₁ ↦ by linarith [h1 r₁ hr₁]
  linarith

/-- Bounding `Metric.floydDist` by a path allowing stationary steps ($\mathrm{dist}(\gamma(i),
\gamma(i+1)) \le 1$). -/
theorem floydDist_le_pathLength_of_dist_le_one (o : X) (a : ℝ) {x y : X} {k : ℕ} {γ : ℕ → X}
    (h0 : γ 0 = x) (hk : γ k = y) (hstep : ∀ i < k, dist (γ i) (γ (i + 1)) ≤ 1) :
    floydDist o a x y ≤ floydPathLength o a k γ := by
  induction k generalizing y with
  | zero => subst h0; subst hk; simp [floydDist_self]
  | succ k ih =>
    have hpre := ih rfl fun i hi ↦ hstep i (Nat.lt_succ_of_lt hi)
    have hlast : floydDist o a (γ k) y ≤
        Real.exp (-a * max (dist o (γ k)) (dist o (γ (k + 1)))) := by
      subst hk
      by_cases heq : γ k = γ (k + 1)
      · rw [← heq, floydDist_self]; exact (Real.exp_pos _).le
      · have hd1 : dist (γ k) (γ (k + 1)) = 1 :=
          le_antisymm (hstep k (Nat.lt_succ_self k)) (IsUnitGeodesicSpace.one_le_dist_of_ne heq)
        simpa only [floydPathLength_one, ↓reduceIte, Nat.one_ne_zero] using
          floydDist_le_pathLength o a (isUnitStepPath_single hd1)
    rw [floydPathLength_succ]
    exact (floydDist_triangle o a x (γ k) y).trans (add_le_add hpre hlast)

@[simp, grind =] theorem floydDist_zero_param (o : X) (x y : X) :
    floydDist o 0 x y = dist x y := by
  refine le_antisymm ?_ (le_csInf (nonempty_floydPathSet o 0 x y) ?_)
  · obtain ⟨k, γ, hk, hγ⟩ := IsUnitGeodesicSpace.exists_unitGeodesic x y
    exact (floydDist_le_pathLength o 0 hγ).trans (by rw [floydPathLength_zero_param, hk])
  · rintro _ ⟨k, γ, hγ, rfl⟩; rw [floydPathLength_zero_param]; exact hγ.dist_le

/-- Quantitative positive lower bound for distinct points $x \neq y$, valid for every
$a \in \mathbb{R}$: $\exp(-|a|(\mathrm{dist}(o, x) + 1)) \le \tilde{\rho}_a(x, y)$. -/
theorem exp_neg_abs_le_floydDist_of_ne (o : X) (a : ℝ) {x y : X} (hne : x ≠ y) :
    Real.exp (-|a| * (dist o x + 1)) ≤ floydDist o a x y := by
  refine le_csInf (nonempty_floydPathSet o a x y) ?_
  rintro _ ⟨k, γ, hγ, rfl⟩
  have hk : 0 < k := hγ.pos_of_ne hne
  rw [floydPathLength]
  refine le_trans ?_
    (Finset.single_le_sum (fun _ _ ↦ (Real.exp_pos _).le) (Finset.mem_range.mpr hk))
  refine Real.exp_le_exp.mpr ?_
  have hstep : dist x (γ 1) = 1 := hγ.1 ▸ hγ.2.2 0 hk
  have hd1 : dist o (γ 1) ≤ dist o x + 1 := by linarith [dist_triangle o x (γ 1)]
  have hmax_le : max (dist o (γ 0)) (dist o (γ 1)) ≤ dist o x + 1 := by
    rw [hγ.1]; exact max_le (by linarith) hd1
  have hneg_a : -|a| * (dist o x + 1) ≤ -|a| * max (dist o (γ 0)) (dist o (γ 1)) := by
    nlinarith [abs_nonneg a]
  exact hneg_a.trans
    (mul_le_mul_of_nonneg_right (by linarith [le_abs_self a]) (le_max_of_le_left dist_nonneg))

/-- Quantitative lower bound $\exp(-a(\mathrm{dist}(o, x) + 1)) \le \tilde{\rho}_a(x, y)$ for
$a \ge 0$ and $x \neq y$. -/
lemma exp_neg_le_floydDist_of_ne (o : X) {a : ℝ} (ha : 0 ≤ a) {x y : X} (hne : x ≠ y) :
    Real.exp (-a * (dist o x + 1)) ≤ floydDist o a x y := by
  simpa only [abs_of_nonneg ha] using exp_neg_abs_le_floydDist_of_ne o a hne

/-- Distinct points have strictly positive Floyd distance for every $a \in \mathbb{R}$. -/
theorem floydDist_pos_of_ne (o : X) (a : ℝ) {x y : X} (hne : x ≠ y) :
    0 < floydDist o a x y :=
  lt_of_lt_of_le (Real.exp_pos _) (exp_neg_abs_le_floydDist_of_ne o a hne)

/-- Separation axiom for `Metric.floydDist` valid for every $a \in \mathbb{R}$. -/
theorem eq_of_floydDist_eq_zero (o : X) (a : ℝ) {x y : X} (h : floydDist o a x y = 0) : x = y :=
  by_contra fun hne ↦ (floydDist_pos_of_ne o a hne).ne' h

@[simp, grind =] lemma floydDist_eq_zero_iff (o : X) (a : ℝ) (x y : X) :
    floydDist o a x y = 0 ↔ x = y :=
  ⟨eq_of_floydDist_eq_zero o a, fun h ↦ h ▸ floydDist_self o a x⟩

/-- Sharp Gromov-product upper bound on the exponential Floyd distance: on any unit-geodesic space
(without hyperbolicity assumptions) and for $a > 0$,
$\tilde{\rho}_a(x, y) \le \frac{1 + e^{-a}}{1 - e^{-a}} e^{-a (x \mid y)_o}$. -/
theorem floydDist_le_sharp_exp_gromovProduct (o : X) {a : ℝ} (ha : 0 < a) (x y : X) :
    floydDist o a x y ≤
      (1 + Real.exp (-a)) / (1 - Real.exp (-a)) * Real.exp (-a * gromovProduct o x y) := by
  obtain ⟨k, γ, hk, hγ⟩ := IsUnitGeodesicSpace.exists_unitGeodesic x y
  refine (floydDist_le_pathLength o a hγ).trans ?_
  let g : ℝ := gromovProduct o x y
  let t : ℝ := gromovProduct x o y
  let m : ℕ := ⌊t⌋₊
  have hm_le_t : (m : ℝ) ≤ t := Nat.floor_le (gromovProduct_nonneg x o y)
  have ht_lt_m1 : t < (m : ℝ) + 1 := Nat.lt_floor_add_one t
  have hm_le_k : m ≤ k := by exact_mod_cast (hm_le_t.trans (hk ▸ gromovProduct_le_dist_right x o y))
  have hgt_sum : g + t = dist o x := by
    simpa [g, t, gromovProduct_comm] using gromovProduct_add_gromovProduct₁₂ o x y
  have hgy_sum : g - t = dist o y - (k : ℝ) := by
    simp only [g, t, gromovProduct_eq, dist_comm x o, hk]; ring
  rw [floydPathLength, (Nat.add_sub_of_le hm_le_k).symm, Finset.sum_range_add]
  have hleft :
      ∑ i ∈ Finset.range m, Real.exp (-a * max (dist o (γ i)) (dist o (γ (i + 1)))) ≤
      Real.exp (-a * (g + 1)) / (1 - Real.exp (-a)) := by
    calc ∑ i ∈ Finset.range m, Real.exp (-a * max (dist o (γ i)) (dist o (γ (i + 1))))
        ≤ ∑ i ∈ Finset.range m, Real.exp (-a * ((g + 1) + ((m - 1 - i : ℕ) : ℝ))) := by
          refine Finset.sum_le_sum fun i hi ↦ Real.exp_le_exp.mpr ?_
          have him : i < m := Finset.mem_range.mp hi
          have hdist_x := hγ.dist_start_eq_of_geodesic hk (him.le.trans hm_le_k)
          have hdist_o : dist o x - (i : ℝ) ≤ dist o (γ i) := by
            linarith [dist_triangle o (γ i) x, dist_comm (γ i) x]
          have hsub : (m : ℝ) - (i : ℝ) = ((m - 1 - i : ℕ) : ℝ) + 1 := by
            rw [← Nat.cast_sub him.le, show m - i = m - 1 - i + 1 by omega]; push_cast; ring
          have hmax : (g + 1) + ((m - 1 - i : ℕ) : ℝ) ≤
              max (dist o (γ i)) (dist o (γ (i + 1))) := le_max_of_le_left (by linarith)
          nlinarith
      _ = ∑ r ∈ Finset.range m, Real.exp (-a * ((g + 1) + (r : ℝ))) :=
          Finset.sum_range_reflect (fun r ↦ Real.exp (-a * ((g + 1) + (r : ℝ)))) m
      _ ≤ Real.exp (-a * (g + 1)) / (1 - Real.exp (-a)) := sum_exp_offset_le ha (g + 1) m
  have hright :
      ∑ r ∈ Finset.range (k - m),
        Real.exp (-a * max (dist o (γ (m + r))) (dist o (γ (m + r + 1)))) ≤
      Real.exp (-a * g) / (1 - Real.exp (-a)) := by
    calc ∑ r ∈ Finset.range (k - m),
          Real.exp (-a * max (dist o (γ (m + r))) (dist o (γ (m + r + 1))))
        ≤ ∑ r ∈ Finset.range (k - m), Real.exp (-a * (g + (r : ℝ))) := by
          refine Finset.sum_le_sum fun r hr ↦ Real.exp_le_exp.mpr ?_
          have hrk : m + r + 1 ≤ k := by have := Finset.mem_range.mp hr; omega
          have hdist_y := hγ.dist_end_eq_of_geodesic hk hrk
          have hcast : ((k - (m + r + 1) : ℕ) : ℝ) = (k : ℝ) - ((m : ℝ) + (r : ℝ) + 1) := by
            rw [Nat.cast_sub hrk]; push_cast; ring
          have hdist_o : dist o y - ((k : ℝ) - ((m : ℝ) + (r : ℝ) + 1)) ≤ dist o (γ (m + r + 1)) :=
            by linarith [dist_triangle o (γ (m + r + 1)) y]
          have hmax : g + (r : ℝ) ≤ max (dist o (γ (m + r))) (dist o (γ (m + r + 1))) :=
            le_max_of_le_right (by linarith)
          nlinarith
      _ ≤ Real.exp (-a * g) / (1 - Real.exp (-a)) := sum_exp_offset_le ha g (k - m)
  have hexp : Real.exp (-a * (g + 1)) = Real.exp (-a * g) * Real.exp (-a) := by
    rw [← Real.exp_add]; congr 1; ring
  have hcomb : Real.exp (-a * (g + 1)) / (1 - Real.exp (-a)) +
      Real.exp (-a * g) / (1 - Real.exp (-a)) =
      (1 + Real.exp (-a)) / (1 - Real.exp (-a)) * Real.exp (-a * g) := by
    rw [hexp]; ring
  linarith [add_le_add hleft hright]

/-- Gromov-product upper bound on the exponential Floyd distance: on any unit-geodesic space and
for $a > 0$, $\tilde{\rho}_a(x, y) \le \frac{2}{1 - e^{-a}} e^{-a (x \mid y)_o}$. -/
theorem floydDist_le_exp_gromovProduct (o : X) {a : ℝ} (ha : 0 < a) (x y : X) :
    floydDist o a x y ≤
      2 / (1 - Real.exp (-a)) * Real.exp (-a * gromovProduct o x y) := by
  have hden : 0 < 1 - Real.exp (-a) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have hexp_le : Real.exp (-a) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  refine (floydDist_le_sharp_exp_gromovProduct o ha x y).trans ?_; gcongr; linarith

/-- Upper bound on the Floyd distance from the basepoint $o$ to any point $x$:
$\tilde{\rho}_a(o, x) \le \frac{e^{-a}}{1 - e^{-a}}$ for $a > 0$. -/
theorem floydDist_basepoint_le (o : X) {a : ℝ} (ha : 0 < a) (x : X) :
    floydDist o a o x ≤ Real.exp (-a) / (1 - Real.exp (-a)) := by
  obtain ⟨k, γ, hk, hγ⟩ := IsUnitGeodesicSpace.exists_unitGeodesic o x
  refine (floydDist_le_pathLength o a hγ).trans ?_
  have hsum : floydPathLength o a k γ =
      ∑ i ∈ Finset.range k, Real.exp (-a * (1 + (i : ℝ))) :=
    Finset.sum_congr rfl fun i hi ↦ by
      have hik : i < k := Finset.mem_range.mp hi
      rw [hγ.dist_start_eq_of_geodesic hk hik.le, hγ.dist_start_eq_of_geodesic hk hik,
        max_eq_right (by exact_mod_cast Nat.le_succ i)]
      congr 2; push_cast; ring
  simpa only [mul_one] using hsum.le.trans (sum_exp_offset_le ha 1 k)

/-- Sharp global diameter bound on `Metric.floydDist` for $a > 0$:
$\tilde{\rho}_a(x, y) \le \frac{2 e^{-a}}{1 - e^{-a}}$. -/
theorem floydDist_le_sharp_const (o : X) {a : ℝ} (ha : 0 < a) (x y : X) :
    floydDist o a x y ≤ 2 * Real.exp (-a) / (1 - Real.exp (-a)) := by
  have htri : floydDist o a x y ≤ floydDist o a o x + floydDist o a o y := by
    rw [← floydDist_comm o a x o]; exact floydDist_triangle o a x o y
  have hsum : Real.exp (-a) / (1 - Real.exp (-a)) + Real.exp (-a) / (1 - Real.exp (-a)) =
      2 * Real.exp (-a) / (1 - Real.exp (-a)) := by ring
  linarith [floydDist_basepoint_le o ha x, floydDist_basepoint_le o ha y]

/-- Global diameter bound on `Metric.floydDist` for $a > 0$:
$\tilde{\rho}_a(x, y) \le \frac{2}{1 - e^{-a}}$. -/
theorem floydDist_le_const (o : X) {a : ℝ} (ha : 0 < a) (x y : X) :
    floydDist o a x y ≤ 2 / (1 - Real.exp (-a)) := by
  have hden : 0 < 1 - Real.exp (-a) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have hexp_le : Real.exp (-a) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  exact (floydDist_le_sharp_const o ha x y).trans (div_le_div_of_nonneg_right (by linarith) hden.le)

/-- Upper bi-Lipschitz comparison under change of basepoint for all $a \in \mathbb{R}$. -/
theorem floydDist_change_basepoint_le_abs (o o' : X) (a : ℝ) (x y : X) :
    floydDist o' a x y ≤ Real.exp (|a| * dist o o') * floydDist o a x y := by
  rw [mul_comm, ← div_le_iff₀ (Real.exp_pos _)]
  refine le_csInf (nonempty_floydPathSet o a x y) ?_
  rintro _ ⟨k, γ, hγ, rfl⟩
  rw [div_le_iff₀ (Real.exp_pos _), mul_comm]
  exact (floydDist_le_pathLength o' a hγ).trans
    (floydPathLength_change_basepoint_le_abs o o' a k γ)

/-- Lower bi-Lipschitz comparison under change of basepoint for all $a \in \mathbb{R}$. -/
theorem exp_neg_abs_mul_floydDist_le (o o' : X) (a : ℝ) (x y : X) :
    Real.exp (-|a| * dist o o') * floydDist o a x y ≤ floydDist o' a x y := by
  have h := floydDist_change_basepoint_le_abs o' o a x y
  rw [dist_comm o' o] at h
  calc Real.exp (-|a| * dist o o') * floydDist o a x y
      ≤ Real.exp (-|a| * dist o o') * (Real.exp (|a| * dist o o') * floydDist o' a x y) :=
        mul_le_mul_of_nonneg_left h (Real.exp_pos _).le
    _ = floydDist o' a x y := by
        rw [← mul_assoc, ← Real.exp_add, show -|a| * dist o o' + |a| * dist o o' = 0 by ring,
          Real.exp_zero, one_mul]

/-- Upper bi-Lipschitz comparison under change of basepoint for $a \ge 0$. -/
theorem floydDist_change_basepoint_le (o o' : X) {a : ℝ} (ha : 0 ≤ a) (x y : X) :
    floydDist o' a x y ≤ Real.exp (a * dist o o') * floydDist o a x y := by
  simpa only [abs_of_nonneg ha] using floydDist_change_basepoint_le_abs o o' a x y

/-- Lower bi-Lipschitz comparison under change of basepoint for $a \ge 0$. -/
theorem exp_neg_mul_floydDist_le (o o' : X) {a : ℝ} (ha : 0 ≤ a) (x y : X) :
    Real.exp (-a * dist o o') * floydDist o a x y ≤ floydDist o' a x y := by
  simpa only [abs_of_nonneg ha] using exp_neg_abs_mul_floydDist_le o o' a x y

end FloydDistGeodesic

/-! ### The `FloydSpace` Wrapper and Metric Completion Isolation -/

section FloydSpace

/-- Type synonym equipping a pseudometric space $X$ with the exponential Floyd distance
`Metric.floydDist o a` centered at basepoint $o \in X$ with parameter $a \in \mathbb{R}$. -/
@[ext]
structure FloydSpace {X : Type*} [PseudoMetricSpace X] (o : X) (a : ℝ) where
  /-- Underlying point of `X`. -/
  val : X

namespace FloydSpace

section Basic

variable {X : Type*} [PseudoMetricSpace X]

/-- Construct an element of `Metric.FloydSpace o a` from a point of $X$. -/
def ofVal (o : X) (a : ℝ) (x : X) : FloydSpace o a := ⟨x⟩

@[simp, grind =] lemma val_ofVal (o : X) (a : ℝ) (x : X) : (ofVal o a x).val = x := rfl

@[simp, grind =] lemma ofVal_val {o : X} {a : ℝ} (p : FloydSpace o a) : ofVal o a p.val = p := rfl

/-- Canonical underlying bijection between `Metric.FloydSpace o a` and $X$. -/
def equiv (o : X) (a : ℝ) : FloydSpace o a ≃ X where
  toFun p := p.val
  invFun x := ofVal o a x
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =] lemma equiv_apply (o : X) (a : ℝ) (p : FloydSpace o a) :
    equiv o a p = p.val := rfl

@[simp, grind =] lemma equiv_symm_apply (o : X) (a : ℝ) (x : X) :
    (equiv o a).symm x = ofVal o a x := rfl

/-- Inhabited instance via the basepoint $o$. -/
instance instInhabited (o : X) (a : ℝ) : Inhabited (FloydSpace o a) := ⟨ofVal o a o⟩

end Basic

section MetricStructure

variable {X : Type*} [MetricSpace X] [IsUnitGeodesicSpace X]

/-- Canonical `MetricSpace` structure on `Metric.FloydSpace o a`, induced by `Metric.floydDist o a`
for every $a \in \mathbb{R}$. -/
noncomputable instance instMetricSpace (o : X) (a : ℝ) : MetricSpace (FloydSpace o a) where
  dist p q := floydDist o a p.val q.val
  dist_self p := floydDist_self o a p.val
  dist_comm p q := floydDist_comm o a p.val q.val
  dist_triangle p q r := floydDist_triangle o a p.val q.val r.val
  eq_of_dist_eq_zero {p q} h := FloydSpace.ext (eq_of_floydDist_eq_zero o a h)

@[simp, grind =] lemma dist_floydSpace {o : X} {a : ℝ} (p q : FloydSpace o a) :
    dist p q = floydDist o a p.val q.val := rfl

/-- Distance between embedded points `ofVal o a x` and `ofVal o a y`. -/
lemma dist_ofVal (o : X) (a : ℝ) (x y : X) :
    dist (ofVal o a x) (ofVal o a y) = floydDist o a x y := rfl

/-- For $a > 0$, `Metric.FloydSpace o a` is a bounded metric space. -/
theorem boundedSpace_of_pos (o : X) {a : ℝ} (ha : 0 < a) : BoundedSpace (FloydSpace o a) :=
  ⟨⟨2 * Real.exp (-a) / (1 - Real.exp (-a)), fun p _ q _ ↦
    floydDist_le_sharp_const o ha p.val q.val⟩⟩

/-- Every `Metric.FloydSpace o a` carries the discrete topology. -/
theorem discreteTopology (o : X) (a : ℝ) : DiscreteTopology (FloydSpace o a) := by
  refine discreteTopology_iff_isOpen_singleton.mpr fun p ↦ ?_
  have hball : ball p (Real.exp (-|a| * (dist o p.val + 1))) = {p} := by
    ext q; simp only [mem_ball, mem_singleton_iff]
    refine ⟨fun hlt ↦ by_contra fun hne ↦ ?_,
      fun h ↦ by simp only [h, dist_self]; exact Real.exp_pos _⟩
    rw [dist_comm, dist_floydSpace] at hlt
    linarith [exp_neg_abs_le_floydDist_of_ne o a (fun hv ↦ hne (FloydSpace.ext hv.symm))]
  exact hball ▸ isOpen_ball

/-- Changing the basepoint from $o$ to $o'$ is Lipschitz with constant
$\exp(|a|\,\mathrm{dist}(o, o'))$. -/
theorem lipschitzWith_changeBasepoint (o o' : X) (a : ℝ) :
    LipschitzWith ⟨Real.exp (|a| * dist o o'), (Real.exp_pos _).le⟩
      (fun p : FloydSpace o a ↦ ofVal o' a p.val) :=
  LipschitzWith.of_dist_le_mul fun p q ↦ floydDist_change_basepoint_le_abs o o' a p.val q.val

/-- Every unit-step geodesic ray from $o$ is a Cauchy sequence in `Metric.FloydSpace o a`
for $a > 0$. -/
theorem cauchySeq_of_geodesicRay (o : X) {a : ℝ} (ha : 0 < a) {γ : ℕ → X}
    (hstep : ∀ i, dist (γ i) (γ (i + 1)) = 1) (hdist : ∀ i, dist o (γ i) = (i : ℝ)) :
    CauchySeq (fun n ↦ ofVal o a (γ n)) := by
  rw [Metric.cauchySeq_iff]; intro ε hε
  have hden : 0 < 1 - Real.exp (-a) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have hexp : Tendsto (fun m : ℕ ↦ Real.exp (-a * ((m : ℝ) + 1))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp <| Tendsto.const_mul_atTop_of_neg (by linarith)
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have htend : Tendsto (fun m : ℕ ↦ Real.exp (-a * ((m : ℝ) + 1)) / (1 - Real.exp (-a)))
      atTop (𝓝 0) := by simpa only [zero_div] using hexp.div_const (1 - Real.exp (-a))
  obtain ⟨N, hN⟩ := (tendsto_order.mp htend).2 ε hε |>.exists_forall_of_atTop
  have hbound : ∀ {m n : ℕ}, N ≤ m → m ≤ n → floydDist o a (γ m) (γ n) < ε :=
    fun {m _} hm hmn ↦ by
    refine ((floydDist_ray_segment_le o ha hstep hdist hmn).trans ?_).trans_lt (hN N le_rfl)
    exact div_le_div_of_nonneg_right
      (Real.exp_le_exp.mpr (by nlinarith [show (N : ℝ) ≤ (m : ℝ) by exact_mod_cast hm])) hden.le
  refine ⟨N, fun m hm n hn ↦ ?_⟩
  rcases le_total m n with hmn | hnm
  · exact hbound hm hmn
  · rw [dist_comm]; exact hbound hn hnm

/-- Every point of `Metric.FloydSpace o a` is isolated in its metric completion: the open ball of
radius $\exp(-|a|(\mathrm{dist}(o, p) + 1))$ around $p$ in `UniformSpace.Completion` is $\{p\}$.
-/
theorem ball_coe_completion_eq_singleton (o : X) (a : ℝ) (p : FloydSpace o a) :
    ball (p : UniformSpace.Completion (FloydSpace o a))
      (Real.exp (-|a| * (dist o p.val + 1))) =
      {(p : UniformSpace.Completion (FloydSpace o a))} := by
  let R : ℝ := Real.exp (-|a| * (dist o p.val + 1))
  let p' : UniformSpace.Completion (FloydSpace o a) := p
  ext ζ; simp only [mem_ball, mem_singleton_iff]
  refine ⟨fun hlt ↦ by_contra fun hne ↦ ?_,
    fun h ↦ by simp only [h, dist_self]; exact Real.exp_pos _⟩
  obtain ⟨q, hq⟩ := Metric.denseRange_iff.mp
    (UniformSpace.Completion.denseRange_coe (α := FloydSpace o a)) ζ
    (min (R - dist ζ p') (dist ζ p')) (lt_min (by linarith) (dist_pos.mpr hne))
  have hqp : q ≠ p := fun heq ↦ lt_irrefl _ (heq ▸ hq.trans_le (min_le_right _ _))
  have h1 : dist (q : UniformSpace.Completion (FloydSpace o a)) ζ < R - dist ζ p' := by
    rw [dist_comm]; exact hq.trans_le (min_le_left _ _)
  have htri : dist (q : UniformSpace.Completion (FloydSpace o a)) p' < R := by
    linarith [dist_triangle (q : UniformSpace.Completion (FloydSpace o a)) ζ p']
  rw [UniformSpace.Completion.dist_eq, dist_comm, dist_floydSpace] at htri
  linarith [exp_neg_abs_le_floydDist_of_ne o a (fun hv ↦ hqp (FloydSpace.ext hv.symm))]

/-- The embedded image of `Metric.FloydSpace o a` is open in its metric completion. -/
theorem isOpen_range_coe_completion (o : X) (a : ℝ) :
    IsOpen (range ((↑) : FloydSpace o a → UniformSpace.Completion (FloydSpace o a))) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨p, rfl⟩
  refine mem_of_superset (ball_mem_nhds _ (Real.exp_pos (-|a| * (dist o p.val + 1)))) ?_
  rw [ball_coe_completion_eq_singleton o a p]; exact singleton_subset_iff.mpr ⟨p, rfl⟩

/-- The Floyd boundary (the complement of `Metric.FloydSpace o a` in its completion) is closed. -/
theorem isClosed_compl_range_coe_completion (o : X) (a : ℝ) :
    IsClosed (range ((↑) : FloydSpace o a → UniformSpace.Completion (FloydSpace o a)))ᶜ :=
  (isOpen_range_coe_completion o a).isClosed_compl

/-- Any sequence in $X$ converging in the Floyd completion to a boundary point outside the image of
`Metric.FloydSpace o a` must escape to infinity in the original metric `dist o`. -/
theorem tendsto_dist_atTop_of_tendsto_completion (o : X) (a : ℝ)
    {u : ℕ → X} {ζ : UniformSpace.Completion (FloydSpace o a)}
    (hζ : ζ ∉ range ((↑) : FloydSpace o a → UniformSpace.Completion (FloydSpace o a)))
    (hu : Tendsto (fun n ↦ (ofVal o a (u n) : UniformSpace.Completion (FloydSpace o a)))
      atTop (𝓝 ζ)) :
    Tendsto (fun n ↦ dist o (u n)) atTop atTop := by
  rw [tendsto_atTop_atTop]; intro B
  let M : ℝ := max B 0
  let ε : ℝ := Real.exp (-|a| * (M + 1))
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu.cauchySeq ε (Real.exp_pos _)
  refine ⟨N, fun n hn ↦ by_contra fun hlt ↦ ?_⟩
  push Not at hlt
  have hleM : dist o (u n) ≤ M := hlt.le.trans (le_max_left B 0)
  have hconst : ∀ m ≥ N, u m = u n := fun m hm ↦ by_contra fun hne ↦ by
    have hlt_d : floydDist o a (u n) (u m) < ε := by
      simpa only [UniformSpace.Completion.dist_eq, dist_ofVal] using hN n hn m hm
    have hge_d := exp_neg_abs_le_floydDist_of_ne o a (fun heq ↦ hne heq.symm)
    have hmono : ε ≤ Real.exp (-|a| * (dist o (u n) + 1)) :=
      Real.exp_le_exp.mpr (by nlinarith [abs_nonneg a])
    linarith
  have hev : ∀ᶠ m in atTop,
      (ofVal o a (u m) : UniformSpace.Completion (FloydSpace o a)) =
      (ofVal o a (u n) : UniformSpace.Completion (FloydSpace o a)) :=
    eventually_atTop.mpr ⟨N, fun m hm ↦ by rw [hconst m hm]⟩
  exact hζ ⟨ofVal o a (u n),
    (tendsto_nhds_unique hu (tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm))).symm⟩

end MetricStructure

end FloydSpace

end FloydSpace

/-! ### Nontrivial Positive and Negative Witnesses -/

section Witnesses

private lemma dist_int_eq (x y : ℤ) : dist x y = |(x : ℝ) - (y : ℝ)| :=
  Real.dist_eq (x : ℝ) (y : ℝ)

/-- The integers $\mathbb{Z}$ with their standard metric form a unit-geodesic metric space. -/
instance _root_.Int.instIsUnitGeodesicSpace : IsUnitGeodesicSpace ℤ where
  exists_unitGeodesic x y := by
    let k : ℕ := (y - x).natAbs
    by_cases hxy : x ≤ y
    · have hk : (k : ℤ) = y - x := Int.natAbs_of_nonneg (sub_nonneg.mpr hxy)
      refine ⟨k, fun i ↦ x + (i : ℤ), ?_, by simp, by dsimp only; omega, fun i _ ↦ ?_⟩
      · rw [dist_int_eq, abs_of_nonpos (by exact_mod_cast sub_nonpos.mpr hxy), neg_sub]
        exact_mod_cast hk.symm
      · rw [dist_int_eq]; push_cast
        rw [show ((x : ℝ) + (i : ℝ)) - ((x : ℝ) + ((i : ℝ) + 1)) = -1 by ring, abs_neg, abs_one]
    · have hyx : y ≤ x := le_of_not_ge hxy
      have hk : (k : ℤ) = x - y := by
        have hkeq : k = (x - y).natAbs := by dsimp only [k]; rw [← Int.natAbs_neg (y - x), neg_sub]
        rw [hkeq]; exact Int.natAbs_of_nonneg (sub_nonneg.mpr hyx)
      refine ⟨k, fun i ↦ x - (i : ℤ), ?_, by simp, by dsimp only; omega, fun i _ ↦ ?_⟩
      · rw [dist_int_eq, abs_of_nonneg (by exact_mod_cast sub_nonneg.mpr hyx)]
        exact_mod_cast hk.symm
      · rw [dist_int_eq]; push_cast
        rw [show ((x : ℝ) - (i : ℝ)) - ((x : ℝ) - ((i : ℝ) + 1)) = 1 by ring, abs_one]

/-- Exact value of the Floyd distance between $0$ and $1$ in $\mathbb{Z}$ for $a \ge 0$:
$\tilde{\rho}_a(0, 1) = e^{-a}$. -/
theorem floydDist_int_zero_one {a : ℝ} (ha : 0 ≤ a) :
    floydDist (0 : ℤ) a 0 1 = Real.exp (-a) := by
  refine le_antisymm ?_ ?_
  · have h1 : dist (0 : ℤ) 1 = 1 := by rw [dist_int_eq]; norm_num
    simpa [floydPathLength_one, h1] using
      floydDist_le_pathLength (0 : ℤ) a (isUnitStepPath_single h1)
  · simpa [dist_self] using
      exp_neg_le_floydDist_of_ne (0 : ℤ) ha (x := (0 : ℤ)) (y := (1 : ℤ)) zero_ne_one

/-- Positive separation witness: the Floyd distance between $0$ and $1$ in $\mathbb{Z}$ is strictly
positive for every $a \in \mathbb{R}$. -/
theorem floydDist_int_zero_one_pos (a : ℝ) : 0 < floydDist (0 : ℤ) a 0 1 :=
  floydDist_pos_of_ne (0 : ℤ) a zero_ne_one

/-- For $a > 0$, the positive ray $n \mapsto n$ in $\mathbb{Z}$ is a Cauchy sequence in
`Metric.FloydSpace (0 : ℤ) a`. -/
theorem cauchySeq_floydSpace_int_natCast {a : ℝ} (ha : 0 < a) :
    CauchySeq (fun n : ℕ ↦ FloydSpace.ofVal (0 : ℤ) a (n : ℤ)) := by
  refine FloydSpace.cauchySeq_of_geodesicRay (0 : ℤ) ha (γ := fun n : ℕ ↦ (n : ℤ)) ?_ ?_
  · intro i; rw [dist_int_eq]; push_cast
    rw [show (i : ℝ) - ((i : ℝ) + 1) = -1 by ring, abs_neg, abs_one]
  · intro i; rw [dist_int_eq]; push_cast
    rw [zero_sub, abs_neg, abs_of_nonneg (Nat.cast_nonneg i)]

/-- Negative witness: the real line $\mathbb{R}$ is not a unit-geodesic metric space because
$\mathrm{dist}(0, 1/2) = 1/2 \notin \mathbb{N}$. -/
theorem not_isUnitGeodesicSpace_real : ¬ IsUnitGeodesicSpace ℝ := by
  intro h
  obtain ⟨k, hk⟩ := h.exists_nat_dist (0 : ℝ) (1 / 2)
  have hd : dist (0 : ℝ) (1 / 2) = 1 / 2 := by rw [Real.dist_eq]; norm_num
  rw [hd] at hk
  have hnat : 1 = 2 * k := by
    exact_mod_cast (show (1 : ℝ) = ((2 * k : ℕ) : ℝ) by push_cast; linarith)
  omega

end Witnesses

end Metric
