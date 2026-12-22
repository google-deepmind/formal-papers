module

public import PaperLib.Analysis.FormalizedPaper.FirmlyNonexpansive
public import PaperLib.Analysis.FormalizedPaper.SabachShtern
public import PaperLib.Geometry.Metric.ConicalBicombing.Hyperbolic
public import PaperLib.Geometry.Metric.Hadamard

/-!
# Metric Asymptotic Regularity, $(P_2)$, Condition (C1), and Jointly Firmly Nonexpansive Maps

This module develops reusable metric-space and $W$-hyperbolic fixed-point regularity and
contractive resolvent interfaces over `Mathlib`, `TauCeti`, and `PaperLib`:

- **Asymptotic regularity** (`Metric.IsAsymptoticallyRegular`,
  `Metric.IsMapAsymptoticallyRegular`, `Metric.IsFamilyAsymptoticallyRegular`) for sequences,
  single self-mappings, and countable families of self-mappings, together with bridges from linear
  or general `IsConvergenceRate` decay estimates.
- **Property $(P_2)$** (`Metric.IsP2`), **jointly $(P_2)$** (`Metric.IsJointlyP2`), and
  **condition (C1)** (`Metric.IsConditionC1`) of Ariza-Ruiz--L\'opez-Acedo--Nicolae and
  Leu\c{s}tean--Nicolae--Sipo\c{s} for families indexed over positive step parameters
  $\gamma : \iota \to \mathbb{R}$, including the unconditional implication
  `Metric.IsJointlyP2.isConditionC1` on arbitrary pseudometric spaces and $1$-Lipschitzness
  (`Metric.IsP2.lipschitzWith_one`, `Metric.IsJointlyP2.lipschitzWith_one`) on $\mathrm{CAT}(0)$
  spaces via Reshetnyak's quadruple inequality.
- **$W$-hyperbolic firm nonexpansiveness** (`Metric.WHyperbolicSpace.IsFirmlyNonexpansive`) and
  **jointly firmly nonexpansive families** (`Metric.WHyperbolicSpace.IsJointlyFirmlyNonexpansive`),
  with their $1$-Lipschitzness, condition (C1), $\mathrm{CAT}(0)$ implication to
  `Metric.IsJointlyP2`, and inner-product-space characterization equating
  `Metric.WHyperbolicSpace.IsJointlyFirmlyNonexpansive`, `Metric.IsJointlyP2`, and Hilbert
  cross-monotonicity of scaled displacements.
- **Nontrivial witnesses**: positive and negative witnesses on arbitrary `[Nontrivial E]` real
  inner product spaces separating $1$-Lipschitz maps, $(P_2)$ / firmly nonexpansive maps, and
  jointly firmly nonexpansive vs. condition-(C1) families.

## Main declarations

- `Metric.IsAsymptoticallyRegular`, `Metric.isAsymptoticallyRegular_def`,
  `Metric.isAsymptoticallyRegular_iff`
- `Metric.IsMapAsymptoticallyRegular`, `Metric.isMapAsymptoticallyRegular_def`,
  `Metric.isMapAsymptoticallyRegular_iff`
- `Metric.IsFamilyAsymptoticallyRegular`, `Metric.isFamilyAsymptoticallyRegular_def`,
  `Metric.isFamilyAsymptoticallyRegular_iff`
- `IsConvergenceRate.isAsymptoticallyRegular`, `IsConvergenceRate.isMapAsymptoticallyRegular`,
  `IsConvergenceRate.isFamilyAsymptoticallyRegular`
- `Metric.IsP2`, `Metric.isP2_def`, `Metric.isP2_iff`, `Metric.IsP2.lipschitzWith_one`
- `Metric.IsConditionC1`, `Metric.isConditionC1_def`, `Metric.isConditionC1_iff`,
  `Metric.IsConditionC1.pos`, `Metric.IsConditionC1.dist_le`, `Metric.IsConditionC1.dist_le_add`
- `Metric.IsJointlyP2`, `Metric.isJointlyP2_def`, `Metric.isJointlyP2_iff`,
  `Metric.IsJointlyP2.pos`, `Metric.IsJointlyP2.isP2`, `Metric.IsJointlyP2.lipschitzWith_one`,
  `Metric.IsJointlyP2.isConditionC1`, `Metric.isJointlyP2_inner_iff`
- `Metric.WHyperbolicSpace.IsFirmlyNonexpansive`,
  `Metric.WHyperbolicSpace.isFirmlyNonexpansive_def`,
  `Metric.WHyperbolicSpace.isFirmlyNonexpansive_iff`,
  `Metric.WHyperbolicSpace.IsFirmlyNonexpansive.lipschitzWith_one`,
  `Metric.WHyperbolicSpace.isFirmlyNonexpansive_ofNormedSpace_iff`
- `Metric.WHyperbolicSpace.IsJointlyFirmlyNonexpansive`,
  `Metric.WHyperbolicSpace.isJointlyFirmlyNonexpansive_def`,
  `Metric.WHyperbolicSpace.isJointlyFirmlyNonexpansive_iff`,
  `Metric.WHyperbolicSpace.IsJointlyFirmlyNonexpansive.pos`,
  `Metric.WHyperbolicSpace.IsJointlyFirmlyNonexpansive.isFirmlyNonexpansive`,
  `Metric.WHyperbolicSpace.IsJointlyFirmlyNonexpansive.lipschitzWith_one`,
  `Metric.WHyperbolicSpace.IsJointlyFirmlyNonexpansive.isConditionC1`,
  `Metric.WHyperbolicSpace.IsJointlyFirmlyNonexpansive.isJointlyP2`,
  `Metric.WHyperbolicSpace.isJointlyFirmlyNonexpansive_ofNormedSpace_iff_inner`,
  `Metric.WHyperbolicSpace.isJointlyFirmlyNonexpansive_ofNormedSpace_iff_isJointlyP2`

## References

* Horaţiu Cheval, Laurenţiu Leuştean, *Linear rates of asymptotic regularity for Halpern-type
  iterations*, arXiv:2303.05406 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set
open scoped InnerProductSpace NNReal Topology

namespace Metric

/-! ### 1. Asymptotic Regularity in Pseudometric Spaces -/

section AsymptoticRegularity

variable {X : Type*} [PseudoMetricSpace X]

/-- A sequence `a : ℕ → X` in a pseudometric space is *asymptotically regular* if consecutive step
distances converge to `0`: `dist (a n) (a (n + 1)) → 0` as `n → ∞`. -/
def IsAsymptoticallyRegular (a : ℕ → X) : Prop :=
  Tendsto (fun n ↦ dist (a n) (a (n + 1))) atTop (𝓝 0)

theorem isAsymptoticallyRegular_def (a : ℕ → X) :
    IsAsymptoticallyRegular a = Tendsto (fun n ↦ dist (a n) (a (n + 1))) atTop (𝓝 0) :=
  rfl

@[simp, grind =]
theorem isAsymptoticallyRegular_iff {a : ℕ → X} :
    IsAsymptoticallyRegular a ↔ Tendsto (fun n ↦ dist (a n) (a (n + 1))) atTop (𝓝 0) :=
  Iff.rfl

/-- A sequence `a : ℕ → X` is *$T$-asymptotically regular* with respect to `T : X → X` if the
step residuals `dist (a n) (T (a n))` converge to `0` as `n → ∞`. -/
def IsMapAsymptoticallyRegular (T : X → X) (a : ℕ → X) : Prop :=
  Tendsto (fun n ↦ dist (a n) (T (a n))) atTop (𝓝 0)

theorem isMapAsymptoticallyRegular_def (T : X → X) (a : ℕ → X) :
    IsMapAsymptoticallyRegular T a = Tendsto (fun n ↦ dist (a n) (T (a n))) atTop (𝓝 0) :=
  rfl

@[simp, grind =]
theorem isMapAsymptoticallyRegular_iff {T : X → X} {a : ℕ → X} :
    IsMapAsymptoticallyRegular T a ↔ Tendsto (fun n ↦ dist (a n) (T (a n))) atTop (𝓝 0) :=
  Iff.rfl

/-- A sequence `a : ℕ → X` is *$(T_n)$-asymptotically regular* with respect to a countable family
`T : ℕ → X → X` if `dist (a n) (T n (a n)) → 0` as `n → ∞`. -/
def IsFamilyAsymptoticallyRegular (T : ℕ → X → X) (a : ℕ → X) : Prop :=
  Tendsto (fun n ↦ dist (a n) (T n (a n))) atTop (𝓝 0)

theorem isFamilyAsymptoticallyRegular_def (T : ℕ → X → X) (a : ℕ → X) :
    IsFamilyAsymptoticallyRegular T a = Tendsto (fun n ↦ dist (a n) (T n (a n))) atTop (𝓝 0) :=
  rfl

@[simp, grind =]
theorem isFamilyAsymptoticallyRegular_iff {T : ℕ → X → X} {a : ℕ → X} :
    IsFamilyAsymptoticallyRegular T a ↔ Tendsto (fun n ↦ dist (a n) (T n (a n))) atTop (𝓝 0) :=
  Iff.rfl

theorem isFamilyAsymptoticallyRegular_const_iff {T : X → X} {a : ℕ → X} :
    IsFamilyAsymptoticallyRegular (fun _ ↦ T) a ↔ IsMapAsymptoticallyRegular T a :=
  Iff.rfl

end AsymptoticRegularity

end Metric

section RateBridges

variable {X : Type*} [PseudoMetricSpace X]

/-- Any convergence rate for consecutive step distances `dist (a n) (a (n + 1))` implies
`Metric.IsAsymptoticallyRegular a`. -/
theorem IsConvergenceRate.isAsymptoticallyRegular {a : ℕ → X} {φ : ℕ → ℕ}
    (h : IsConvergenceRate (fun n ↦ dist (a n) (a (n + 1))) φ) :
    Metric.IsAsymptoticallyRegular a :=
  h.tendsto_zero (Eventually.of_forall fun _ ↦ dist_nonneg)

/-- Any convergence rate for map residuals `dist (a n) (T (a n))` implies
`Metric.IsMapAsymptoticallyRegular T a`. -/
theorem IsConvergenceRate.isMapAsymptoticallyRegular {T : X → X} {a : ℕ → X} {φ : ℕ → ℕ}
    (h : IsConvergenceRate (fun n ↦ dist (a n) (T (a n))) φ) :
    Metric.IsMapAsymptoticallyRegular T a :=
  h.tendsto_zero (Eventually.of_forall fun _ ↦ dist_nonneg)

/-- Any convergence rate for family residuals `dist (a n) (T n (a n))` implies
`Metric.IsFamilyAsymptoticallyRegular T a`. -/
theorem IsConvergenceRate.isFamilyAsymptoticallyRegular {T : ℕ → X → X} {a : ℕ → X} {φ : ℕ → ℕ}
    (h : IsConvergenceRate (fun n ↦ dist (a n) (T n (a n))) φ) :
    Metric.IsFamilyAsymptoticallyRegular T a :=
  h.tendsto_zero (Eventually.of_forall fun _ ↦ dist_nonneg)

end RateBridges

namespace Metric

/-! ### 2. Property $(P_2)$, Condition (C1), and Jointly $(P_2)$ Families -/

section P2AndC1

variable {ι X : Type*} [PseudoMetricSpace X]

/-- Property $(P_2)$ of Ariza-Ruiz--L\'opez-Acedo--Nicolae for `T : X → X`:
`2 * d(T x, T y) ^ 2 ≤ d(x, T y) ^ 2 + d(y, T x) ^ 2 - d(x, T x) ^ 2 - d(y, T y) ^ 2`
for all `x, y : X`. -/
def IsP2 (T : X → X) : Prop :=
  ∀ ⦃x y : X⦄, 2 * dist (T x) (T y) ^ 2 ≤
    dist x (T y) ^ 2 + dist y (T x) ^ 2 - dist x (T x) ^ 2 - dist y (T y) ^ 2

theorem isP2_def (T : X → X) :
    IsP2 T = (∀ ⦃x y : X⦄, 2 * dist (T x) (T y) ^ 2 ≤
      dist x (T y) ^ 2 + dist y (T x) ^ 2 - dist x (T x) ^ 2 - dist y (T y) ^ 2) :=
  rfl

@[simp, grind =]
theorem isP2_iff {T : X → X} :
    IsP2 T ↔ ∀ ⦃x y : X⦄, 2 * dist (T x) (T y) ^ 2 ≤
      dist x (T y) ^ 2 + dist y (T x) ^ 2 - dist x (T x) ^ 2 - dist y (T y) ^ 2 :=
  Iff.rfl

/-- Condition `(C1)` of Leu\c{s}tean--Nicolae--Sipo\c{s} for a family `T : ι → X → X` with positive
parameters `γ : ι → ℝ`: `∀ i, 0 < γ i` and for all `n m : ι` and `y : X`,
`dist (T n y) (T m y) ≤ (|γ n - γ m| / γ n) * dist y (T n y)`. -/
def IsConditionC1 (T : ι → X → X) (γ : ι → ℝ) : Prop :=
  (∀ i : ι, 0 < γ i) ∧
    ∀ ⦃n m : ι⦄ ⦃y : X⦄, dist (T n y) (T m y) ≤ |γ n - γ m| / γ n * dist y (T n y)

theorem isConditionC1_def (T : ι → X → X) (γ : ι → ℝ) :
    IsConditionC1 T γ =
      ((∀ i : ι, 0 < γ i) ∧
        ∀ ⦃n m : ι⦄ ⦃y : X⦄, dist (T n y) (T m y) ≤ |γ n - γ m| / γ n * dist y (T n y)) :=
  rfl

@[simp, grind =]
theorem isConditionC1_iff {T : ι → X → X} {γ : ι → ℝ} :
    IsConditionC1 T γ ↔
      (∀ i : ι, 0 < γ i) ∧
        ∀ ⦃n m : ι⦄ ⦃y : X⦄, dist (T n y) (T m y) ≤ |γ n - γ m| / γ n * dist y (T n y) :=
  Iff.rfl

theorem IsConditionC1.pos {T : ι → X → X} {γ : ι → ℝ} (h : IsConditionC1 T γ) (i : ι) :
    0 < γ i :=
  h.1 i

theorem IsConditionC1.dist_le {T : ι → X → X} {γ : ι → ℝ} (h : IsConditionC1 T γ)
    (n m : ι) (y : X) :
    dist (T n y) (T m y) ≤ |γ n - γ m| / γ n * dist y (T n y) :=
  @h.2 n m y

/-- Triangle-inequality consequence of `Metric.IsConditionC1`:
`dist y (T m y) ≤ dist y (T n y) + (|γ n - γ m| / γ n) * dist y (T n y)`. -/
theorem IsConditionC1.dist_le_add {T : ι → X → X} {γ : ι → ℝ} (h : IsConditionC1 T γ)
    (n m : ι) (y : X) :
    dist y (T m y) ≤ dist y (T n y) + |γ n - γ m| / γ n * dist y (T n y) :=
  (dist_triangle y (T n y) (T m y)).trans (add_le_add le_rfl (h.dist_le n m y))

/-- The jointly $(P_2)$ property of Leu\c{s}tean--Nicolae--Sipo\c{s} for a family `T : ι → X → X`
with positive step parameters `γ : ι → ℝ`: `∀ i, 0 < γ i` and for all `n m : ι`, `x y : X`,
`(γ n + γ m) * d(T n x, T m y)^2 ≤ γ m * (d(x, T m y)^2 - d(x, T n x)^2) +`
`γ n * (d(y, T n x)^2 - d(y, T m y)^2)`. -/
def IsJointlyP2 (T : ι → X → X) (γ : ι → ℝ) : Prop :=
  (∀ i : ι, 0 < γ i) ∧
    ∀ ⦃n m : ι⦄ ⦃x y : X⦄,
      (γ n + γ m) * dist (T n x) (T m y) ^ 2 ≤
        γ m * (dist x (T m y) ^ 2 - dist x (T n x) ^ 2) +
          γ n * (dist y (T n x) ^ 2 - dist y (T m y) ^ 2)

theorem isJointlyP2_def (T : ι → X → X) (γ : ι → ℝ) :
    IsJointlyP2 T γ =
      ((∀ i : ι, 0 < γ i) ∧
        ∀ ⦃n m : ι⦄ ⦃x y : X⦄,
          (γ n + γ m) * dist (T n x) (T m y) ^ 2 ≤
            γ m * (dist x (T m y) ^ 2 - dist x (T n x) ^ 2) +
              γ n * (dist y (T n x) ^ 2 - dist y (T m y) ^ 2)) :=
  rfl

@[simp, grind =]
theorem isJointlyP2_iff {T : ι → X → X} {γ : ι → ℝ} :
    IsJointlyP2 T γ ↔
      (∀ i : ι, 0 < γ i) ∧
        ∀ ⦃n m : ι⦄ ⦃x y : X⦄,
          (γ n + γ m) * dist (T n x) (T m y) ^ 2 ≤
            γ m * (dist x (T m y) ^ 2 - dist x (T n x) ^ 2) +
              γ n * (dist y (T n x) ^ 2 - dist y (T m y) ^ 2) :=
  Iff.rfl

theorem IsJointlyP2.pos {T : ι → X → X} {γ : ι → ℝ} (h : IsJointlyP2 T γ) (i : ι) : 0 < γ i :=
  h.1 i

/-- Every member `T n` of a jointly $(P_2)$ family satisfies property $(P_2)$. -/
theorem IsJointlyP2.isP2 {T : ι → X → X} {γ : ι → ℝ} (h : IsJointlyP2 T γ) (n : ι) :
    IsP2 (T n) := by
  intro x y
  have hnn := h.2 (n := n) (m := n) (x := x) (y := y)
  have hpos : 0 < γ n := h.pos n
  have hfac : γ n * (2 * dist (T n x) (T n y) ^ 2) ≤
      γ n * (dist x (T n y) ^ 2 + dist y (T n x) ^ 2 -
        dist x (T n x) ^ 2 - dist y (T n y) ^ 2) := by
    linarith
  exact le_of_mul_le_mul_left hfac hpos

/-- Every jointly $(P_2)$ family on an arbitrary pseudometric space satisfies condition `(C1)`. -/
theorem IsJointlyP2.isConditionC1 {T : ι → X → X} {γ : ι → ℝ} (h : IsJointlyP2 T γ) :
    IsConditionC1 T γ := by
  refine ⟨h.1, fun {n m y} ↦ ?_⟩
  set u := T n y
  set v := T m y
  set a := dist y u
  set b := dist y v
  set c := dist u v
  have ha0 : 0 ≤ a := dist_nonneg
  have hc0 : 0 ≤ c := dist_nonneg
  have hgn : 0 < γ n := h.pos n
  have hgm : 0 < γ m := h.pos m
  have hp2 : (γ n + γ m) * c ^ 2 ≤ (γ n - γ m) * (a ^ 2 - b ^ 2) := by
    have hraw : (γ n + γ m) * c ^ 2 ≤ γ m * (b ^ 2 - a ^ 2) + γ n * (a ^ 2 - b ^ 2) :=
      h.2 (n := n) (m := m) (x := y) (y := y)
    linarith
  rcases eq_or_lt_of_le hc0 with hc_zero | hc_pos
  · rw [← hc_zero]
    exact mul_nonneg (div_nonneg (abs_nonneg _) hgn.le) ha0
  · rcases le_total (γ m) (γ n) with hmn | hnm
    · have hca_sq : c ^ 2 ≤ a ^ 2 := by
        have h1 : (γ n + γ m) * c ^ 2 ≤ (γ n - γ m) * a ^ 2 :=
          hp2.trans (by nlinarith [sub_nonneg.2 hmn, sq_nonneg b])
        have h2 : (γ n - γ m) * a ^ 2 ≤ (γ n + γ m) * a ^ 2 := by nlinarith [sq_nonneg a]
        nlinarith [add_pos hgn hgm]
      have hca : c ≤ a := by nlinarith
      have htri : a - c ≤ b := by linarith [dist_triangle y v u, dist_comm v u]
      have hb_sq : (a - c) ^ 2 ≤ b ^ 2 := by nlinarith
      have hsub : a ^ 2 - b ^ 2 ≤ 2 * a * c - c ^ 2 := by nlinarith
      have hkey : (γ n + γ m) * c ^ 2 ≤ (γ n - γ m) * (2 * a * c - c ^ 2) :=
        hp2.trans (mul_le_mul_of_nonneg_left hsub (sub_nonneg.2 hmn))
      have hmul : γ n * c ≤ (γ n - γ m) * a := by
        nlinarith [hc_pos]
      rw [abs_of_nonneg (sub_nonneg.2 hmn), div_mul_eq_mul_div, le_div_iff₀ hgn]
      linarith
    · have hb0 : 0 ≤ b := dist_nonneg
      have htri : b ≤ a + c := dist_triangle y u v
      have hb_sq : b ^ 2 ≤ (a + c) ^ 2 := by nlinarith
      have hsub : b ^ 2 - a ^ 2 ≤ 2 * a * c + c ^ 2 := by nlinarith
      have hkey : (γ n + γ m) * c ^ 2 ≤ (γ m - γ n) * (2 * a * c + c ^ 2) := by
        have hp2' : (γ n + γ m) * c ^ 2 ≤ (γ m - γ n) * (b ^ 2 - a ^ 2) := by linarith
        exact hp2'.trans (mul_le_mul_of_nonneg_left hsub (sub_nonneg.2 hnm))
      have hmul : γ n * c ≤ (γ m - γ n) * a := by
        nlinarith [hc_pos]
      rw [abs_of_nonpos (sub_nonpos.2 hnm), neg_sub, div_mul_eq_mul_div, le_div_iff₀ hgn]
      linarith

/-- On a $\mathrm{CAT}(0)$ pseudometric space, every mapping satisfying property $(P_2)$ is
$1$-Lipschitz. -/
theorem IsP2.lipschitzWith_one [TauCeti.IsCATZeroSpace X] {T : X → X} (h : IsP2 T) :
    LipschitzWith 1 T := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul]
  have hres := TauCeti.IsCATZeroSpace.dist_sq_add_dist_sq_le x y (T y) (T x)
  rw [dist_comm (T x) x, dist_comm (T y) (T x)] at hres
  have hp2 := h (x := x) (y := y)
  have hsq : dist (T x) (T y) ^ 2 ≤ dist x y ^ 2 := by
    nlinarith [sq_nonneg (dist x y - dist (T x) (T y))]
  nlinarith [dist_nonneg (x := T x) (y := T y), dist_nonneg (x := x) (y := y)]

/-- On a $\mathrm{CAT}(0)$ pseudometric space, every member `T n` of a jointly $(P_2)$ family is
$1$-Lipschitz. -/
theorem IsJointlyP2.lipschitzWith_one [TauCeti.IsCATZeroSpace X] {T : ι → X → X} {γ : ι → ℝ}
    (h : IsJointlyP2 T γ) (n : ι) : LipschitzWith 1 (T n) :=
  (h.isP2 n).lipschitzWith_one

end P2AndC1

section InnerJointlyP2

variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma inner_cross_id_eq {T : ι → E → E} (n m : ι) (x y : E) :
    2 * ⟪x - T n x, T n x - T m y⟫_ℝ =
        dist x (T m y) ^ 2 - dist x (T n x) ^ 2 - dist (T n x) (T m y) ^ 2 ∧
      2 * ⟪y - T m y, T m y - T n x⟫_ℝ =
        dist y (T n x) ^ 2 - dist y (T m y) ^ 2 - dist (T n x) (T m y) ^ 2 := by
  refine ⟨?_, ?_⟩
  · simp only [dist_eq_norm, show x - T m y = (x - T n x) + (T n x - T m y) by abel,
      norm_add_sq_real]
    ring
  · simp only [dist_eq_norm, show y - T n x = (y - T m y) + (T m y - T n x) by abel,
      norm_add_sq_real, norm_sub_rev (T m y) (T n x)]
    ring

/-- Inner-product characterization of `Metric.IsJointlyP2`: a family `(T, γ)` on a real inner
product space is jointly $(P_2)$ if and only if `∀ i, 0 < γ i` and
`0 ≤ γ m * ⟪x - T n x, T n x - T m y⟫_ℝ + γ n * ⟪y - T m y, T m y - T n x⟫_ℝ` for all
`n, m : ι` and `x, y : E`. -/
theorem isJointlyP2_inner_iff {T : ι → E → E} {γ : ι → ℝ} :
    IsJointlyP2 T γ ↔
      (∀ i : ι, 0 < γ i) ∧
        ∀ n m : ι, ∀ x y : E,
          0 ≤ γ m * ⟪x - T n x, T n x - T m y⟫_ℝ + γ n * ⟪y - T m y, T m y - T n x⟫_ℝ := by
  refine and_congr Iff.rfl ⟨fun h n m x y ↦ ?_, fun h {n m x y} ↦ ?_⟩
  · obtain ⟨h1, h2⟩ := inner_cross_id_eq (T := T) n m x y
    have hm : 2 * (γ m * ⟪x - T n x, T n x - T m y⟫_ℝ) =
        γ m * (dist x (T m y) ^ 2 - dist x (T n x) ^ 2) - γ m * dist (T n x) (T m y) ^ 2 := by
      linear_combination γ m * h1
    have hn : 2 * (γ n * ⟪y - T m y, T m y - T n x⟫_ℝ) =
        γ n * (dist y (T n x) ^ 2 - dist y (T m y) ^ 2) - γ n * dist (T n x) (T m y) ^ 2 := by
      linear_combination γ n * h2
    have hxy := h (n := n) (m := m) (x := x) (y := y)
    linarith
  · obtain ⟨h1, h2⟩ := inner_cross_id_eq (T := T) n m x y
    have hm : 2 * (γ m * ⟪x - T n x, T n x - T m y⟫_ℝ) =
        γ m * (dist x (T m y) ^ 2 - dist x (T n x) ^ 2) - γ m * dist (T n x) (T m y) ^ 2 := by
      linear_combination γ m * h1
    have hn : 2 * (γ n * ⟪y - T m y, T m y - T n x⟫_ℝ) =
        γ n * (dist y (T n x) ^ 2 - dist y (T m y) ^ 2) - γ n * dist (T n x) (T m y) ^ 2 := by
      linear_combination γ n * h2
    have hxy := h n m x y
    linarith

end InnerJointlyP2

/-! ### 3. $W$-Hyperbolic Firm Nonexpansiveness and Jointly Firmly Nonexpansive Families -/

namespace WHyperbolicSpace

section GeneralWHyperbolic

variable {ι X : Type*} [PseudoMetricSpace X]

/-- A self-map `T : X → X` on a $W$-hyperbolic space `(X, W)` is *firmly nonexpansive* (in the
sense of Ariza-Ruiz--Leu\c{s}tean--L\'opez-Acedo) if for all `x, y : X` and `t ∈ [0, 1]`,
`dist (T x) (T y) ≤ dist (W x (T x) t) (W y (T y) t)`. -/
def IsFirmlyNonexpansive (W : WHyperbolicSpace X) (T : X → X) : Prop :=
  ∀ ⦃x y : X⦄ ⦃t : ℝ⦄, t ∈ Icc (0 : ℝ) 1 →
    dist (T x) (T y) ≤ dist (W x (T x) t) (W y (T y) t)

theorem isFirmlyNonexpansive_def (W : WHyperbolicSpace X) (T : X → X) :
    W.IsFirmlyNonexpansive T =
      (∀ ⦃x y : X⦄ ⦃t : ℝ⦄, t ∈ Icc (0 : ℝ) 1 →
        dist (T x) (T y) ≤ dist (W x (T x) t) (W y (T y) t)) :=
  rfl

@[simp, grind =]
theorem isFirmlyNonexpansive_iff {W : WHyperbolicSpace X} {T : X → X} :
    W.IsFirmlyNonexpansive T ↔
      ∀ ⦃x y : X⦄ ⦃t : ℝ⦄, t ∈ Icc (0 : ℝ) 1 →
        dist (T x) (T y) ≤ dist (W x (T x) t) (W y (T y) t) :=
  Iff.rfl

/-- Every $W$-hyperbolic firmly nonexpansive mapping is $1$-Lipschitz. -/
theorem IsFirmlyNonexpansive.lipschitzWith_one {W : WHyperbolicSpace X} {T : X → X}
    (h : W.IsFirmlyNonexpansive T) : LipschitzWith 1 T := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  simpa only [NNReal.coe_one, one_mul, W.apply_zero] using h (left_mem_Icc.2 zero_le_one)

/-- A family `T : ι → X → X` on a $W$-hyperbolic space `(X, W)` is *jointly firmly nonexpansive*
with respect to positive step parameters `γ : ι → ℝ` (in the sense of
Leu\c{s}tean--Nicolae--Sipo\c{s}) if `∀ i, 0 < γ i` and for all `n, m : ι`, `x, y : X`, and
`α, β ∈ [0, 1]` satisfying `(1 - α) * γ n = (1 - β) * γ m`,
`dist (T n x) (T m y) ≤ dist (W x (T n x) α) (W y (T m y) β)`. -/
def IsJointlyFirmlyNonexpansive (W : WHyperbolicSpace X) (T : ι → X → X) (γ : ι → ℝ) : Prop :=
  (∀ i : ι, 0 < γ i) ∧
    ∀ ⦃n m : ι⦄ ⦃x y : X⦄ ⦃α β : ℝ⦄, α ∈ Icc (0 : ℝ) 1 → β ∈ Icc (0 : ℝ) 1 →
      (1 - α) * γ n = (1 - β) * γ m →
        dist (T n x) (T m y) ≤ dist (W x (T n x) α) (W y (T m y) β)

theorem isJointlyFirmlyNonexpansive_def (W : WHyperbolicSpace X) (T : ι → X → X) (γ : ι → ℝ) :
    W.IsJointlyFirmlyNonexpansive T γ =
      ((∀ i : ι, 0 < γ i) ∧
        ∀ ⦃n m : ι⦄ ⦃x y : X⦄ ⦃α β : ℝ⦄, α ∈ Icc (0 : ℝ) 1 → β ∈ Icc (0 : ℝ) 1 →
          (1 - α) * γ n = (1 - β) * γ m →
            dist (T n x) (T m y) ≤ dist (W x (T n x) α) (W y (T m y) β)) :=
  rfl

@[simp, grind =]
theorem isJointlyFirmlyNonexpansive_iff {W : WHyperbolicSpace X} {T : ι → X → X} {γ : ι → ℝ} :
    W.IsJointlyFirmlyNonexpansive T γ ↔
      (∀ i : ι, 0 < γ i) ∧
        ∀ ⦃n m : ι⦄ ⦃x y : X⦄ ⦃α β : ℝ⦄, α ∈ Icc (0 : ℝ) 1 → β ∈ Icc (0 : ℝ) 1 →
          (1 - α) * γ n = (1 - β) * γ m →
            dist (T n x) (T m y) ≤ dist (W x (T n x) α) (W y (T m y) β) :=
  Iff.rfl

theorem IsJointlyFirmlyNonexpansive.pos {W : WHyperbolicSpace X} {T : ι → X → X} {γ : ι → ℝ}
    (h : W.IsJointlyFirmlyNonexpansive T γ) (i : ι) : 0 < γ i :=
  h.1 i

/-- Every member `T n` of a jointly firmly nonexpansive family on a $W$-hyperbolic space is firmly
nonexpansive. -/
theorem IsJointlyFirmlyNonexpansive.isFirmlyNonexpansive {W : WHyperbolicSpace X}
    {T : ι → X → X} {γ : ι → ℝ} (h : W.IsJointlyFirmlyNonexpansive T γ) (n : ι) :
    W.IsFirmlyNonexpansive (T n) :=
  fun _ _ _ ht ↦ h.2 ht ht rfl

/-- Every member `T n` of a jointly firmly nonexpansive family on a $W$-hyperbolic space is
$1$-Lipschitz. -/
theorem IsJointlyFirmlyNonexpansive.lipschitzWith_one {W : WHyperbolicSpace X}
    {T : ι → X → X} {γ : ι → ℝ} (h : W.IsJointlyFirmlyNonexpansive T γ) (n : ι) :
    LipschitzWith 1 (T n) :=
  (h.isFirmlyNonexpansive n).lipschitzWith_one

/-- For a unit-parameter constant family `fun (_ : ι) ↦ T`, joint firm nonexpansiveness is
equivalent to firm nonexpansiveness of `T` (when `ι` is nonempty). -/
theorem isJointlyFirmlyNonexpansive_const_one_iff [Nonempty ι] {W : WHyperbolicSpace X}
    {T : X → X} :
    W.IsJointlyFirmlyNonexpansive (fun _ : ι ↦ T) (fun _ : ι ↦ (1 : ℝ)) ↔
      W.IsFirmlyNonexpansive T := by
  refine ⟨fun h ↦ h.isFirmlyNonexpansive (Classical.arbitrary ι), fun h ↦ ?_⟩
  refine ⟨fun _ ↦ zero_lt_one, fun {n m x y α β} hα hβ heq ↦ ?_⟩
  have hab : α = β := by linarith
  subst hab
  exact h hα

/-- Every jointly firmly nonexpansive family on an arbitrary $W$-hyperbolic space satisfies
condition `(C1)`. -/
theorem IsJointlyFirmlyNonexpansive.isConditionC1 {W : WHyperbolicSpace X}
    {T : ι → X → X} {γ : ι → ℝ} (h : W.IsJointlyFirmlyNonexpansive T γ) :
    IsConditionC1 T γ := by
  refine ⟨h.1, fun {n m y} ↦ ?_⟩
  have hgn : 0 < γ n := h.pos n
  have hgm : 0 < γ m := h.pos m
  rcases le_total (γ m) (γ n) with hmn | hnm
  · set α : ℝ := 1 - γ m / γ n
    have hα : α ∈ Icc (0 : ℝ) 1 :=
      ⟨sub_nonneg.2 ((div_le_one hgn).2 hmn), sub_le_self _ (div_nonneg hgm.le hgn.le)⟩
    have heq : (1 - α) * γ n = (1 - 0) * γ m := by
      dsimp only [α]
      field_simp
      ring
    have hd := h.2 (n := n) (m := m) (x := y) (y := y) hα (left_mem_Icc.2 zero_le_one) heq
    rw [W.apply_zero, dist_comm _ y, W.dist_source_apply _ _ hα] at hd
    rw [show α = (γ n - γ m) / γ n by dsimp only [α]; field_simp] at hd
    rwa [abs_of_nonneg (sub_nonneg.2 hmn)]
  · set β : ℝ := 1 - γ n / γ m
    have hβ : β ∈ Icc (0 : ℝ) 1 :=
      ⟨sub_nonneg.2 ((div_le_one hgm).2 hnm), sub_le_self _ (div_nonneg hgn.le hgm.le)⟩
    have heq : (1 - 0) * γ n = (1 - β) * γ m := by
      dsimp only [β]
      field_simp
      ring
    have hd := h.2 (n := n) (m := m) (x := y) (y := y) (left_mem_Icc.2 zero_le_one) hβ heq
    rw [W.apply_zero, W.dist_source_apply _ _ hβ] at hd
    have htri : dist y (T m y) ≤ dist y (T n y) + dist (T n y) (T m y) := dist_triangle _ _ _
    have hd' : dist (T n y) (T m y) ≤ (1 - γ n / γ m) * (dist y (T n y) + dist (T n y) (T m y)) :=
      hd.trans (mul_le_mul_of_nonneg_left htri (by linarith [hβ.1]))
    have hmul : (γ n / γ m) * dist (T n y) (T m y) ≤
        ((γ m - γ n) / γ m) * dist y (T n y) := by
      have hid1 : 1 - γ n / γ m = (γ m - γ n) / γ m := by field_simp
      have hsplit : dist (T n y) (T m y) =
          (γ n / γ m) * dist (T n y) (T m y) + ((γ m - γ n) / γ m) * dist (T n y) (T m y) := by
        field_simp
        ring
      rw [hid1, mul_add] at hd'
      linarith
    rw [abs_of_nonpos (sub_nonpos.2 hnm), neg_sub]
    have hfin := mul_le_mul_of_nonneg_left hmul hgm.le
    have hlhs : γ m * ((γ n / γ m) * dist (T n y) (T m y)) = γ n * dist (T n y) (T m y) := by
      field_simp
    have hrhs : γ m * (((γ m - γ n) / γ m) * dist y (T n y)) = (γ m - γ n) * dist y (T n y) := by
      field_simp
    rw [hlhs, hrhs] at hfin
    rwa [div_mul_eq_mul_div, le_div_iff₀ hgn, mul_comm _ (γ n)]

end GeneralWHyperbolic

section CATZero

variable {ι X : Type*} [MetricSpace X] [TauCeti.IsCATZeroSpace X]

/-- On a $\mathrm{CAT}(0)$ metric space, every jointly firmly nonexpansive family with respect to
`(WHyperbolicSpace.ofCATZeroSpace X)` is jointly $(P_2)$. -/
theorem IsJointlyFirmlyNonexpansive.isJointlyP2 {T : ι → X → X} {γ : ι → ℝ}
    (h : (ofCATZeroSpace X).IsJointlyFirmlyNonexpansive T γ) : IsJointlyP2 T γ := by
  refine ⟨h.1, fun {n m x y} ↦ ?_⟩
  set u := T n x
  set v := T m y
  have hgn : 0 < γ n := h.pos n
  have hgm : 0 < γ m := h.pos m
  set μ : ℝ := min (γ n) (γ m)
  have hμ : 0 < μ := lt_min hgn hgm
  set a0 : ℝ := μ / γ n
  set b0 : ℝ := μ / γ m
  have ha0 : 0 < a0 := div_pos hμ hgn
  have ha0_le : a0 ≤ 1 := (div_le_one hgn).2 (min_le_left _ _)
  have hb0 : 0 < b0 := div_pos hμ hgm
  have hb0_le : b0 ≤ 1 := (div_le_one hgm).2 (min_le_right _ _)
  have hseg_ux : TauCeti.IsGeodesicSegment (TauCeti.catZeroGeodesic u x) u x :=
    TauCeti.isGeodesicSegment_catZeroGeodesic u x
  have hseg_vy : TauCeti.IsGeodesicSegment (TauCeti.catZeroGeodesic v y) v y :=
    TauCeti.isGeodesicSegment_catZeroGeodesic v y
  set L : ℝ := a0 * (dist x v ^ 2 - dist u x ^ 2 - dist u v ^ 2) +
    b0 * (dist u y ^ 2 - dist v y ^ 2 - dist u v ^ 2)
  suffices hL : 0 ≤ L by
    have hL_eq : L = (μ / (γ n * γ m)) *
        (γ m * (dist x v ^ 2 - dist u x ^ 2) + γ n * (dist u y ^ 2 - dist v y ^ 2) -
          (γ n + γ m) * dist u v ^ 2) := by
      dsimp only [L, a0, b0]
      field_simp
      ring
    rw [hL_eq] at hL
    have hscale : 0 < μ / (γ n * γ m) := div_pos hμ (mul_pos hgn hgm)
    have hnonneg : 0 ≤ γ m * (dist x v ^ 2 - dist u x ^ 2) +
        γ n * (dist u y ^ 2 - dist v y ^ 2) - (γ n + γ m) * dist u v ^ 2 :=
      nonneg_of_mul_nonneg_right hL hscale
    rw [dist_comm u x, dist_comm u y, dist_comm v y] at hnonneg
    linarith
  -- For `t ∈ (0, 1]`, test joint firm nonexpansiveness at `α = 1 - t * a0`, `β = 1 - t * b0`.
  have hbound : ∀ t ∈ Ioc (0 : ℝ) 1,
      0 ≤ t * L +
        t ^ 2 * (a0 ^ 2 * dist u x ^ 2 + b0 ^ 2 * dist v y ^ 2 +
          a0 * b0 * (dist u v ^ 2 + dist x y ^ 2)) := by
    intro t ht
    set a : ℝ := t * a0
    set b : ℝ := t * b0
    have ha_mem : a ∈ Icc (0 : ℝ) 1 := ⟨mul_nonneg ht.1.le ha0.le, by nlinarith [ht.2, ha0_le]⟩
    have hb_mem : b ∈ Icc (0 : ℝ) 1 := ⟨mul_nonneg ht.1.le hb0.le, by nlinarith [ht.2, hb0_le]⟩
    have hα_mem : 1 - a ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.2 ha_mem.2, sub_le_self _ ha_mem.1⟩
    have hβ_mem : 1 - b ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.2 hb_mem.2, sub_le_self _ hb_mem.1⟩
    have hpar : (1 - (1 - a)) * γ n = (1 - (1 - b)) * γ m := by
      rw [sub_sub_cancel, sub_sub_cancel]
      dsimp only [a, b, a0, b0]
      field_simp
    set p : X := TauCeti.catZeroGeodesic u x a
    set q : X := TauCeti.catZeroGeodesic v y b
    have hp_eq : ofCATZeroSpace X x u (1 - a) = p := by
      rw [(ofCATZeroSpace X).apply_symm hα_mem, sub_sub_cancel, ofCATZeroSpace_apply]
    have hq_eq : ofCATZeroSpace X y v (1 - b) = q := by
      rw [(ofCATZeroSpace X).apply_symm hβ_mem, sub_sub_cancel, ofCATZeroSpace_apply]
    have hdist_uv_pq : dist u v ≤ dist p q := by
      rw [← hp_eq, ← hq_eq]
      exact h.2 (n := n) (m := m) (x := x) (y := y) hα_mem hβ_mem hpar
    have hsq_uv_pq : dist u v ^ 2 ≤ dist p q ^ 2 := by
      nlinarith [dist_nonneg (x := u) (y := v), dist_nonneg (x := p) (y := q)]
    have hpq : dist p q ^ 2 ≤
        (1 - b) * dist p v ^ 2 + b * dist p y ^ 2 - b * (1 - b) * dist v y ^ 2 :=
      hseg_vy.dist_sq_le p hb_mem
    have hpv : dist p v ^ 2 ≤
        (1 - a) * dist u v ^ 2 + a * dist x v ^ 2 - a * (1 - a) * dist u x ^ 2 := by
      have hraw := hseg_ux.dist_sq_le v ha_mem
      change dist v p ^ 2 ≤
        (1 - a) * dist v u ^ 2 + a * dist v x ^ 2 - a * (1 - a) * dist u x ^ 2 at hraw
      rwa [dist_comm v p, dist_comm v u, dist_comm v x] at hraw
    have hpy : dist p y ^ 2 ≤
        (1 - a) * dist u y ^ 2 + a * dist x y ^ 2 - a * (1 - a) * dist u x ^ 2 := by
      have hraw := hseg_ux.dist_sq_le y ha_mem
      change dist y p ^ 2 ≤
        (1 - a) * dist y u ^ 2 + a * dist y x ^ 2 - a * (1 - a) * dist u x ^ 2 at hraw
      rwa [dist_comm y p, dist_comm y u, dist_comm y x] at hraw
    have h1b : 0 ≤ 1 - b := sub_nonneg.2 hb_mem.2
    have hcomb : dist u v ^ 2 ≤
        (1 - b) * ((1 - a) * dist u v ^ 2 + a * dist x v ^ 2 - a * (1 - a) * dist u x ^ 2) +
          b * ((1 - a) * dist u y ^ 2 + a * dist x y ^ 2 - a * (1 - a) * dist u x ^ 2) -
            b * (1 - b) * dist v y ^ 2 := by
      have htmp1 := mul_le_mul_of_nonneg_left hpv h1b
      have htmp2 := mul_le_mul_of_nonneg_left hpy hb_mem.1
      linarith
    have hexpand :
        (1 - b) * ((1 - a) * dist u v ^ 2 + a * dist x v ^ 2 - a * (1 - a) * dist u x ^ 2) +
          b * ((1 - a) * dist u y ^ 2 + a * dist x y ^ 2 - a * (1 - a) * dist u x ^ 2) -
            b * (1 - b) * dist v y ^ 2 - dist u v ^ 2 =
          t * L + t ^ 2 * (a0 ^ 2 * dist u x ^ 2 + b0 ^ 2 * dist v y ^ 2 +
            a0 * b0 * (dist u v ^ 2 - dist x v ^ 2 - dist u y ^ 2 + dist x y ^ 2)) := by
      dsimp only [a, b, L]
      ring
    have hupper :
        a0 ^ 2 * dist u x ^ 2 + b0 ^ 2 * dist v y ^ 2 +
            a0 * b0 * (dist u v ^ 2 - dist x v ^ 2 - dist u y ^ 2 + dist x y ^ 2) ≤
          a0 ^ 2 * dist u x ^ 2 + b0 ^ 2 * dist v y ^ 2 +
            a0 * b0 * (dist u v ^ 2 + dist x y ^ 2) := by
      have hab0 : 0 ≤ a0 * b0 := mul_nonneg ha0.le hb0.le
      nlinarith [sq_nonneg (dist x v), sq_nonneg (dist u y)]
    have hquad_t2 : 0 ≤ t ^ 2 := sq_nonneg t
    linarith [mul_le_mul_of_nonneg_left hupper hquad_t2]
  by_contra! hL_neg
  set C : ℝ := a0 ^ 2 * dist u x ^ 2 + b0 ^ 2 * dist v y ^ 2 +
    a0 * b0 * (dist u v ^ 2 + dist x y ^ 2)
  have hC0 : 0 ≤ C := by
    dsimp only [C]
    positivity
  set t₀ : ℝ := min 1 ((-L) / (2 * (C + 1)))
  have ht₀_pos : 0 < t₀ := lt_min zero_lt_one (div_pos (neg_pos.2 hL_neg) (by positivity))
  have ht₀_le : t₀ ≤ 1 := min_le_left _ _
  have h1 := hbound t₀ ⟨ht₀_pos, ht₀_le⟩
  have ht₀C : t₀ * C ≤ (-L) / 2 := by
    calc
      t₀ * C ≤ ((-L) / (2 * (C + 1))) * C := mul_le_mul_of_nonneg_right (min_le_right _ _) hC0
      _ ≤ (-L) / 2 := by
        have hpos : 0 < C + 1 := by positivity
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) two_pos]
        nlinarith
  have hfinal : t₀ * L + t₀ ^ 2 * C ≤ t₀ * (L / 2) := by nlinarith [ht₀_pos]
  nlinarith [mul_neg_of_pos_of_neg ht₀_pos (by linarith : L / 2 < 0)]

end CATZero

section InnerProduct

variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- On any real inner product space `E`, `WHyperbolicSpace.ofNormedSpace E` and
`WHyperbolicSpace.ofCATZeroSpace E` agree pointwise, allowing `CAT(0)` theorems to apply directly
to the affine structure. -/
private theorem ofNormedSpace_eq_ofCATZeroSpace (x y : E) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    ofNormedSpace E x y t = ofCATZeroSpace E x y t := by
  rw [ofNormedSpace_apply, ofCATZeroSpace_apply,
    ← ((TauCeti.isGeodesicSegment_lineMap x y).eq_catZeroGeodesic ht),
    AffineMap.lineMap_apply_module]

/-- On any real inner product space `E`, a mapping `T : E → E` is firmly nonexpansive with respect
to `WHyperbolicSpace.ofNormedSpace E` if and only if it is firmly nonexpansive in the Hilbert-space
sense `IsFirmlyNonexpansive T`. -/
theorem isFirmlyNonexpansive_ofNormedSpace_iff {T : E → E} :
    (ofNormedSpace E).IsFirmlyNonexpansive T ↔ _root_.IsFirmlyNonexpansive T := by
  rw [isFirmlyNonexpansive_iff, isFirmlyNonexpansive_iff_isCocoercive_one, isCocoercive_iff]
  refine ⟨fun h x y ↦ ?_, fun h x y t ht ↦ ?_⟩
  · have hpos : ∀ t ∈ Ico (0 : ℝ) 1,
        0 ≤ (1 - t) * ‖(x - y) - (T x - T y)‖ ^ 2 +
          2 * (⟪T x - T y, x - y⟫_ℝ - ‖T x - T y‖ ^ 2) := by
      intro t ht
      have hdt := h (x := x) (y := y) (t := t) ⟨ht.1, ht.2.le⟩
      rw [ofNormedSpace_apply, ofNormedSpace_apply, dist_eq_norm, dist_eq_norm] at hdt
      have hsq : ‖T x - T y‖ ^ 2 ≤ ‖((1 - t) • x + t • T x) - ((1 - t) • y + t • T y)‖ ^ 2 := by
        nlinarith [norm_nonneg (T x - T y), norm_nonneg (((1 - t) • x + t • T x) -
          ((1 - t) • y + t • T y))]
      have hcomb : ((1 - t) • x + t • T x) - ((1 - t) • y + t • T y) =
          (1 - t) • (x - y) + t • (T x - T y) := by module
      rw [hcomb, norm_add_sq_real, norm_smul, norm_smul,
        Real.norm_of_nonneg (sub_nonneg.2 ht.2.le), Real.norm_of_nonneg ht.1,
        real_inner_smul_left, real_inner_smul_right] at hsq
      have hdiff_sq : ‖(x - y) - (T x - T y)‖ ^ 2 =
          ‖x - y‖ ^ 2 - 2 * ⟪x - y, T x - T y⟫_ℝ + ‖T x - T y‖ ^ 2 := norm_sub_sq_real _ _
      have hfac : (1 - t) * ((1 - t) * ‖(x - y) - (T x - T y)‖ ^ 2 +
          2 * (⟪T x - T y, x - y⟫_ℝ - ‖T x - T y‖ ^ 2)) =
          ((1 - t) * ‖x - y‖) ^ 2 + 2 * ((1 - t) * (t * ⟪x - y, T x - T y⟫_ℝ)) +
            (t * ‖T x - T y‖) ^ 2 - ‖T x - T y‖ ^ 2 := by
        rw [hdiff_sq, real_inner_comm (T x - T y) (x - y)]
        ring
      have hmul_nonneg : 0 ≤ (1 - t) * ((1 - t) * ‖(x - y) - (T x - T y)‖ ^ 2 +
          2 * (⟪T x - T y, x - y⟫_ℝ - ‖T x - T y‖ ^ 2)) := by
        linarith
      exact nonneg_of_mul_nonneg_right hmul_nonneg (sub_pos.2 ht.2)
    by_contra! hlt
    set δ : ℝ := ‖T x - T y‖ ^ 2 - ⟪T x - T y, x - y⟫_ℝ
    have hδ : 0 < δ := sub_pos.2 (by simpa [one_mul] using hlt)
    set R : ℝ := ‖(x - y) - (T x - T y)‖ ^ 2
    have hR : 0 ≤ R := sq_nonneg _
    set t : ℝ := max 0 (1 - δ / (R + 1))
    have ht_ge0 : 0 ≤ t := le_max_left _ _
    have ht_lt1 : t < 1 := max_lt zero_lt_one (by linarith [div_pos hδ (by positivity : 0 < R + 1)])
    have h1t : 1 - t ≤ δ / (R + 1) := by linarith [le_max_right 0 (1 - δ / (R + 1))]
    have hterm := hpos t ⟨ht_ge0, ht_lt1⟩
    have hRC : (1 - t) * R ≤ δ := by
      calc
        (1 - t) * R ≤ (δ / (R + 1)) * R := mul_le_mul_of_nonneg_right h1t hR
        _ ≤ δ := by
          rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
          nlinarith
    have hcontra : (1 - t) * R + 2 * (-δ) < 0 := by nlinarith
    exact absurd hterm (not_le.2 (by dsimp only [δ, R] at hcontra; linarith))
  · have hx := h x y
    rw [one_mul] at hx
    rw [ofNormedSpace_apply, ofNormedSpace_apply, dist_eq_norm, dist_eq_norm]
    have hcomb : ((1 - t) • x + t • T x) - ((1 - t) • y + t • T y) =
        (1 - t) • (x - y) + t • (T x - T y) := by module
    rw [hcomb]
    have hsq : ‖T x - T y‖ ^ 2 ≤ ‖(1 - t) • (x - y) + t • (T x - T y)‖ ^ 2 := by
      rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 ht.2),
        Real.norm_of_nonneg ht.1, real_inner_smul_left, real_inner_smul_right,
        real_inner_comm (T x - T y) (x - y)]
      have hdiff_sq : 0 ≤ ‖(x - y) - (T x - T y)‖ ^ 2 := sq_nonneg _
      have hdiff_eq : ‖(x - y) - (T x - T y)‖ ^ 2 =
          ‖x - y‖ ^ 2 - 2 * ⟪T x - T y, x - y⟫_ℝ + ‖T x - T y‖ ^ 2 := by
        rw [norm_sub_sq_real, real_inner_comm]
      nlinarith [sub_nonneg.2 ht.2, sq_nonneg (1 - t), hdiff_sq, hdiff_eq, hx]
    nlinarith [norm_nonneg (T x - T y), norm_nonneg ((1 - t) • (x - y) + t • (T x - T y))]

/-- Inner-product characterization of jointly firmly nonexpansive families on a real inner
product space `E`: `(ofNormedSpace E).IsJointlyFirmlyNonexpansive T γ` holds if and only if
`∀ i, 0 < γ i` and `0 ≤ γ m * ⟪x - T n x, T n x - T m y⟫_ℝ + γ n * ⟪y - T m y, T m y - T n x⟫_ℝ`
for all `n, m : ι` and `x, y : E`. -/
theorem isJointlyFirmlyNonexpansive_ofNormedSpace_iff_inner {T : ι → E → E} {γ : ι → ℝ} :
    (ofNormedSpace E).IsJointlyFirmlyNonexpansive T γ ↔
      (∀ i : ι, 0 < γ i) ∧
        ∀ n m : ι, ∀ x y : E,
          0 ≤ γ m * ⟪x - T n x, T n x - T m y⟫_ℝ + γ n * ⟪y - T m y, T m y - T n x⟫_ℝ := by
  refine ⟨fun h ↦ ?_, fun ⟨hpos, hinner⟩ ↦ ?_⟩
  · have hjcat : (ofCATZeroSpace E).IsJointlyFirmlyNonexpansive T γ := by
      refine ⟨h.1, fun {n m x y α β} hα hβ heq ↦ ?_⟩
      simpa only [← ofNormedSpace_eq_ofCATZeroSpace _ _ α hα,
        ← ofNormedSpace_eq_ofCATZeroSpace _ _ β hβ] using h.2 hα hβ heq
    exact isJointlyP2_inner_iff.1 (IsJointlyFirmlyNonexpansive.isJointlyP2 hjcat)
  · refine ⟨hpos, fun {n m x y α β} hα hβ heq ↦ ?_⟩
    set c : ℝ := (1 - α) * γ n
    have hc0 : 0 ≤ c := mul_nonneg (sub_nonneg.2 hα.2) (hpos n).le
    rcases eq_or_lt_of_le hc0 with hc_zero | hc_pos
    · have hα1 : α = 1 := by
        have h1 : 1 - α = 0 := (mul_eq_zero.1 hc_zero.symm).resolve_right (hpos n).ne'
        linarith
      have hβ1 : β = 1 := by
        have hc_zero' : (1 - β) * γ m = 0 := heq.symm.trans hc_zero.symm
        have h1 : 1 - β = 0 := (mul_eq_zero.1 hc_zero').resolve_right (hpos m).ne'
        linarith
      simp only [hα1, hβ1, apply_one, le_rfl]
    · set u := T n x
      set v := T m y
      have hdiff : ofNormedSpace E x u α - ofNormedSpace E y v β =
          (u - v) + c • ((γ n)⁻¹ • (x - u) - (γ m)⁻¹ • (y - v)) := by
        rw [ofNormedSpace_apply, ofNormedSpace_apply]
        have h1 : c • ((γ n)⁻¹ • (x - u)) = (1 - α) • (x - u) := by
          rw [smul_smul, show c * (γ n)⁻¹ = 1 - α by dsimp only [c]; field_simp [(hpos n).ne']]
        have h2 : c • ((γ m)⁻¹ • (y - v)) = (1 - β) • (y - v) := by
          rw [smul_smul, show c * (γ m)⁻¹ = 1 - β by rw [heq]; field_simp [(hpos m).ne']]
        rw [smul_sub c, h1, h2]
        module
      have hcross : 0 ≤ ⟪u - v, (γ n)⁻¹ • (x - u) - (γ m)⁻¹ • (y - v)⟫_ℝ := by
        rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right,
          real_inner_comm (x - u) (u - v),
          show ⟪u - v, y - v⟫_ℝ = -⟪y - v, v - u⟫_ℝ by
            rw [real_inner_comm, ← neg_sub v u, inner_neg_right]]
        have hmul : (γ n)⁻¹ * ⟪x - u, u - v⟫_ℝ - (γ m)⁻¹ * -⟪y - v, v - u⟫_ℝ =
            (γ n * γ m)⁻¹ * (γ m * ⟪x - u, u - v⟫_ℝ + γ n * ⟪y - v, v - u⟫_ℝ) := by
          field_simp [(hpos n).ne', (hpos m).ne']
          ring
        rw [hmul]
        exact mul_nonneg (inv_nonneg.2 (mul_nonneg (hpos n).le (hpos m).le)) (hinner n m x y)
      rw [dist_eq_norm, dist_eq_norm, hdiff]
      have hsq : ‖u - v‖ ^ 2 ≤ ‖(u - v) + c • ((γ n)⁻¹ • (x - u) - (γ m)⁻¹ • (y - v))‖ ^ 2 := by
        rw [norm_add_sq_real, real_inner_smul_right]
        have h1 : 0 ≤ 2 * (c * ⟪u - v, (γ n)⁻¹ • (x - u) - (γ m)⁻¹ • (y - v)⟫_ℝ) :=
          mul_nonneg zero_le_two (mul_nonneg hc_pos.le hcross)
        have h2 : 0 ≤ ‖c • ((γ n)⁻¹ • (x - u) - (γ m)⁻¹ • (y - v))‖ ^ 2 := sq_nonneg _
        linarith
      nlinarith [norm_nonneg (u - v),
        norm_nonneg ((u - v) + c • ((γ n)⁻¹ • (x - u) - (γ m)⁻¹ • (y - v)))]

/-- On any real inner product space `E`, joint firm nonexpansiveness with respect to
`WHyperbolicSpace.ofNormedSpace E` coincides with `Metric.IsJointlyP2`. -/
theorem isJointlyFirmlyNonexpansive_ofNormedSpace_iff_isJointlyP2 {T : ι → E → E} {γ : ι → ℝ} :
    (ofNormedSpace E).IsJointlyFirmlyNonexpansive T γ ↔ IsJointlyP2 T γ :=
  isJointlyFirmlyNonexpansive_ofNormedSpace_iff_inner.trans isJointlyP2_inner_iff.symm

end InnerProduct

end WHyperbolicSpace

/-! ### 4. Positive and Negative Witnesses -/

section Witnesses

/-- Positive asymptotic-regularity witness on any nontrivial normed space `E`: the harmonic decay
sequence `n ↦ (1 / (n + 1)) • v` converges at linear rate `k ↦ 2 * (k + 1) - 1`, hence is
asymptotically regular, `0`-asymptotically regular, and `(fun _ _ ↦ 0)`-asymptotically regular. -/
theorem exists_isAsymptoticallyRegular_harmonic (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Nontrivial E] :
    ∃ (v : E) (a : ℕ → E), v ≠ 0 ∧
      IsAsymptoticallyRegular a ∧
      IsMapAsymptoticallyRegular (fun _ ↦ (0 : E)) a ∧
      IsFamilyAsymptoticallyRegular (fun _ _ ↦ (0 : E)) a := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  set a : ℕ → E := fun n ↦ (1 / ((n : ℝ) + 1)) • v
  have hbound : ∀ n : ℕ, n ≥ 0 →
      dist (a n) (a (n + 1)) ≤ ((Nat.ceil ‖v‖ + 1 : ℕ) : ℝ) / ((n : ℝ) + (1 : ℕ)) := by
    intro n _
    dsimp only [a]
    rw [dist_eq_norm, ← sub_smul, norm_smul]
    have hcoeff : ‖(1 / ((n : ℝ) + 1) - 1 / (((n + 1 : ℕ) : ℝ) + 1) : ℝ)‖ ≤
        1 / ((n : ℝ) + (1 : ℕ)) := by
      have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hn2 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) + 1 := by positivity
      have heq : 1 / ((n : ℝ) + 1) - 1 / (((n + 1 : ℕ) : ℝ) + 1) =
          1 / (((n : ℝ) + 1) * (((n + 1 : ℕ) : ℝ) + 1)) := by
        push_cast
        field_simp
        ring
      rw [heq, Real.norm_of_nonneg (by positivity)]
      have hm : (n : ℝ) + 1 ≤ ((n : ℝ) + 1) * (((n + 1 : ℕ) : ℝ) + 1) := by
        nlinarith [Nat.cast_nonneg (α := ℝ) n]
      simpa only [Nat.cast_one] using one_div_le_one_div_of_le hn1 hm
    calc
      ‖1 / ((n : ℝ) + 1) - 1 / (((n + 1 : ℕ) : ℝ) + 1)‖ * ‖v‖
          ≤ (1 / ((n : ℝ) + (1 : ℕ))) * ((Nat.ceil ‖v‖ + 1 : ℕ) : ℝ) := by
        refine mul_le_mul hcoeff ?_ (norm_nonneg v) (by positivity)
        have hnv : ‖v‖ ≤ (Nat.ceil ‖v‖ : ℝ) := Nat.le_ceil _
        push_cast
        linarith
      _ = ((Nat.ceil ‖v‖ + 1 : ℕ) : ℝ) / ((n : ℝ) + (1 : ℕ)) := by ring
  have hrate : IsConvergenceRate (fun n ↦ dist (a n) (a (n + 1)))
      (fun k ↦ (Nat.ceil ‖v‖ + 1) * (k + 1) - 1) :=
    isConvergenceRate_nat_sub (N₀ := 0) (K := Nat.ceil ‖v‖ + 1) (D := 1)
      (by omega) (by omega) hbound
  have hmap_bound : ∀ n : ℕ, n ≥ 0 →
      dist (a n) ((fun _ ↦ (0 : E)) (a n)) ≤
        ((Nat.ceil ‖v‖ + 1 : ℕ) : ℝ) / ((n : ℝ) + (1 : ℕ)) := by
    intro n _
    dsimp only [a]
    rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity)]
    have hnv : ‖v‖ ≤ ((Nat.ceil ‖v‖ + 1 : ℕ) : ℝ) := by
      have := Nat.le_ceil ‖v‖
      push_cast
      linarith
    rw [Nat.cast_one, one_div_mul_eq_div]
    exact div_le_div_of_nonneg_right hnv (by positivity)
  have hmap_rate : IsConvergenceRate (fun n ↦ dist (a n) ((fun _ ↦ (0 : E)) (a n)))
      (fun k ↦ (Nat.ceil ‖v‖ + 1) * (k + 1) - 1) :=
    isConvergenceRate_nat_sub (N₀ := 0) (K := Nat.ceil ‖v‖ + 1) (D := 1)
      (by omega) (by omega) hmap_bound
  have har := hrate.isAsymptoticallyRegular
  have hmar := hmap_rate.isMapAsymptoticallyRegular (T := fun _ ↦ (0 : E))
  exact ⟨v, a, hv, har, hmar, isFamilyAsymptoticallyRegular_const_iff.2 hmar⟩

/-- Negative witness: on any nontrivial normed space, the alternating sequence `n ↦ ((-1) ^ n) • v`
fails `Metric.IsAsymptoticallyRegular`. -/
theorem not_isAsymptoticallyRegular_alternating (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Nontrivial E] :
    ∃ (v : E) (a : ℕ → E), v ≠ 0 ∧ ¬ IsAsymptoticallyRegular a := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  refine ⟨v, fun n ↦ ((-1 : ℝ) ^ n) • v, hv, fun har ↦ ?_⟩
  have hconst : ∀ n : ℕ, dist (((-1 : ℝ) ^ n) • v) (((-1 : ℝ) ^ (n + 1)) • v) = 2 * ‖v‖ := by
    intro n
    rw [dist_eq_norm, ← sub_smul, pow_succ,
      show (-1 : ℝ) ^ n - (-1 : ℝ) ^ n * (-1 : ℝ) = 2 * (-1 : ℝ) ^ n by ring,
      norm_smul, norm_mul, Real.norm_ofNat, norm_pow, norm_neg, norm_one, one_pow, mul_one]
  have hlim : Tendsto (fun _ : ℕ ↦ 2 * ‖v‖) atTop (𝓝 0) := by
    rw [isAsymptoticallyRegular_iff] at har
    simpa only [hconst] using har
  have heq : 2 * ‖v‖ = 0 := (tendsto_nhds_unique hlim tendsto_const_nhds).symm
  exact hv (norm_eq_zero.1 (by linarith))

/-- Positive witness for jointly firmly nonexpansive, jointly $(P_2)$, and condition-`(C1)`
families on any nontrivial real inner product space `E`: the scalar resolvent family
`T n x = (1 + γ n)⁻¹ • x` (for `γ n = (n + 2 : ℝ) / (n + 1)`) satisfies all three properties and
is $1$-Lipschitz. -/
theorem exists_isJointlyFirmlyNonexpansive_nontrivial (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Nontrivial E] :
    let γ : ℕ → ℝ := fun n ↦ ((n : ℝ) + 2) / ((n : ℝ) + 1)
    let T : ℕ → E → E := fun n x ↦ (1 + γ n)⁻¹ • x
    (∃ v : E, v ≠ 0 ∧ T 0 v ≠ v) ∧
      (WHyperbolicSpace.ofNormedSpace E).IsJointlyFirmlyNonexpansive T γ ∧
      IsJointlyP2 T γ ∧ IsConditionC1 T γ ∧ (∀ n, LipschitzWith 1 (T n)) := by
  intro γ T
  have hpos : ∀ i : ℕ, 0 < γ i := fun i ↦ by dsimp only [γ]; positivity
  have hjfne : (WHyperbolicSpace.ofNormedSpace E).IsJointlyFirmlyNonexpansive T γ := by
    rw [WHyperbolicSpace.isJointlyFirmlyNonexpansive_ofNormedSpace_iff_inner]
    refine ⟨hpos, fun n m x y ↦ ?_⟩
    have hn_pos : 0 < 1 + γ n := by linarith [hpos n]
    have hm_pos : 0 < 1 + γ m := by linarith [hpos m]
    have hxn : x - T n x = γ n • T n x := by
      dsimp only [T]
      rw [smul_smul]
      have hsc : (1 : ℝ) - (1 + γ n)⁻¹ = γ n * (1 + γ n)⁻¹ := by
        field_simp [hn_pos.ne']
        ring
      calc
        x - (1 + γ n)⁻¹ • x = (1 - (1 + γ n)⁻¹) • x := by module
        _ = (γ n * (1 + γ n)⁻¹) • x := by rw [hsc]
    have hym : y - T m y = γ m • T m y := by
      dsimp only [T]
      rw [smul_smul]
      have hsc : (1 : ℝ) - (1 + γ m)⁻¹ = γ m * (1 + γ m)⁻¹ := by
        field_simp [hm_pos.ne']
        ring
      calc
        y - (1 + γ m)⁻¹ • y = (1 - (1 + γ m)⁻¹) • y := by module
        _ = (γ m * (1 + γ m)⁻¹) • y := by rw [hsc]
    have h1 : ⟪x - T n x, T n x - T m y⟫_ℝ = γ n * ⟪T n x, T n x - T m y⟫_ℝ := by
      rw [hxn, real_inner_smul_left]
    have h2 : ⟪y - T m y, T m y - T n x⟫_ℝ = γ m * ⟪T m y, T m y - T n x⟫_ℝ := by
      rw [hym, real_inner_smul_left]
    rw [h1, h2]
    have hsq : γ m * (γ n * ⟪T n x, T n x - T m y⟫_ℝ) +
        γ n * (γ m * ⟪T m y, T m y - T n x⟫_ℝ) =
        (γ n * γ m) * ‖T n x - T m y‖ ^ 2 := by
      have hid : ⟪T n x, T n x - T m y⟫_ℝ - ⟪T m y, T n x - T m y⟫_ℝ = ‖T n x - T m y‖ ^ 2 := by
        rw [← inner_sub_left, real_inner_self_eq_norm_sq]
      have hflip : ⟪T m y, T m y - T n x⟫_ℝ = -⟪T m y, T n x - T m y⟫_ℝ := by
        rw [← neg_sub (T n x) (T m y), inner_neg_right]
      rw [hflip, ← hid]
      ring
    rw [hsq]
    exact mul_nonneg (mul_nonneg (hpos n).le (hpos m).le) (sq_nonneg _)
  have hjp2 : IsJointlyP2 T γ :=
    WHyperbolicSpace.isJointlyFirmlyNonexpansive_ofNormedSpace_iff_isJointlyP2.1 hjfne
  have hdisp : ∃ v : E, v ≠ 0 ∧ T 0 v ≠ v := by
    obtain ⟨v, hv⟩ := exists_ne (0 : E)
    refine ⟨v, hv, fun heq ↦ hv ?_⟩
    have hsub : ((1 - (1 + γ 0)⁻¹ : ℝ) • v) = 0 := by
      have h1 : T 0 v = (1 + γ 0)⁻¹ • v := rfl
      rw [sub_smul, one_smul, ← h1, heq, sub_self]
    have hcoeff : (1 : ℝ) - (1 + γ 0)⁻¹ ≠ 0 := by
      dsimp only [γ]
      norm_num
    exact (smul_eq_zero.1 hsub).resolve_left hcoeff
  exact ⟨hdisp, hjfne, hjp2, hjfne.isConditionC1, fun n ↦ hjfne.lipschitzWith_one n⟩

/-- Separation witness on any nontrivial real inner product space `E`: negation `x ↦ -x` is
$1$-Lipschitz and satisfies `IsConditionC1` with constant step `γ = 1`, yet fails both `Metric.IsP2`
and `WHyperbolicSpace.IsFirmlyNonexpansive` (and hence also `Metric.IsJointlyP2` and
`WHyperbolicSpace.IsJointlyFirmlyNonexpansive`). -/
theorem exists_lipschitzWith_one_not_isP2_and_not_isFirmlyNonexpansive (E : Type*)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Nontrivial E] :
    let T : E → E := fun x ↦ -x
    LipschitzWith 1 T ∧
      IsConditionC1 (fun _ : ℕ ↦ T) (fun _ : ℕ ↦ (1 : ℝ)) ∧
      ¬ IsP2 T ∧
      ¬ (WHyperbolicSpace.ofNormedSpace E).IsFirmlyNonexpansive T ∧
      ¬ IsJointlyP2 (fun _ : ℕ ↦ T) (fun _ : ℕ ↦ (1 : ℝ)) ∧
      ¬ (WHyperbolicSpace.ofNormedSpace E).IsJointlyFirmlyNonexpansive
        (fun _ : ℕ ↦ T) (fun _ : ℕ ↦ (1 : ℝ)) := by
  intro T
  have hlip : LipschitzWith 1 T := lipschitzWith_one_neg_id
  have hc1 : IsConditionC1 (fun _ : ℕ ↦ T) (fun _ : ℕ ↦ (1 : ℝ)) :=
    ⟨fun _ ↦ zero_lt_one, fun {_ _ y} ↦ by simp⟩
  have hnot_fne : ¬ (WHyperbolicSpace.ofNormedSpace E).IsFirmlyNonexpansive T := by
    rw [WHyperbolicSpace.isFirmlyNonexpansive_ofNormedSpace_iff]
    exact not_isFirmlyNonexpansive_neg_id
  have hnot_jfne : ¬ (WHyperbolicSpace.ofNormedSpace E).IsJointlyFirmlyNonexpansive
      (fun _ : ℕ ↦ T) (fun _ : ℕ ↦ (1 : ℝ)) := by
    rw [WHyperbolicSpace.isJointlyFirmlyNonexpansive_const_one_iff]
    exact hnot_fne
  have hnot_jp2 : ¬ IsJointlyP2 (fun _ : ℕ ↦ T) (fun _ : ℕ ↦ (1 : ℝ)) := by
    rw [← WHyperbolicSpace.isJointlyFirmlyNonexpansive_ofNormedSpace_iff_isJointlyP2]
    exact hnot_jfne
  have hnot_p2 : ¬ IsP2 T := by
    obtain ⟨v, hv⟩ := exists_ne (0 : E)
    intro hp2
    have h := hp2 (x := v) (y := -v)
    simp only [T, neg_neg, dist_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      add_zero, zero_sub] at h
    have hdv : dist v (-v) = 2 * ‖v‖ := by
      rw [dist_eq_norm, sub_neg_eq_add, ← two_smul ℝ v, norm_smul, Real.norm_ofNat]
    rw [dist_comm (-v) v, hdv] at h
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.2 hv
    nlinarith
  exact ⟨hlip, hc1, hnot_p2, hnot_fne, hnot_jp2, hnot_jfne⟩

/-- Negative witness for `Metric.IsConditionC1`: a mismatching constant family `T 0 x = 0`,
`T 1 x = x` with equal parameters `γ _ = 1` fails `IsConditionC1` on any nontrivial normed group
`E`. -/
theorem not_isConditionC1_of_distinct_at_equal_gamma (E : Type*) [NormedAddCommGroup E]
    [Nontrivial E] :
    let T : Fin 2 → E → E := ![fun _ ↦ (0 : E), id]
    ¬ IsConditionC1 T (fun _ ↦ (1 : ℝ)) := by
  intro T hc1
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have h := hc1.dist_le 0 1 v
  simp only [T, Matrix.cons_val_zero, Matrix.cons_val_one, id_eq, sub_self, abs_zero, zero_div,
    zero_mul, dist_zero_left] at h
  exact hv (norm_le_zero_iff.1 h)

end Witnesses

end Metric
