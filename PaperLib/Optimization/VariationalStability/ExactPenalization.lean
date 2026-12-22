module

public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Exact Penalization and Value-Function Calmness

Value-function calmness, local calmness, and exact distance penalization for parametric
constrained optimization problems of the form
$$\inf_{y \in Y} \{g(x, y) \mid H(x, y) \in D\}$$
over general parameter, decision, and constraint spaces `(E₁, E₂, Q)`:

- **Perturbed and penalized value functions (`pertValueFn`, `penaltyValueFn`)**: extended-real
  parametric infimal value under right-hand-side constraint perturbations $H(x, y) + u \in D$ and
  its $\ell_1$-type exact penalty relaxation $g(x, y) + \lambda\,\mathrm{dist}(H(x, y), D)$.
- **Pointwise and local calmness (`IsCalmAtWith`, `IsCalmAt`, `IsLocallyCalmAtWith`,
  `IsLocallyCalmAt`)**: calmness with penalty threshold $\lambda \ge 0$ at a point $x$ and
  uniformly on a closed ball $\overline{B}(x_0, \rho)$ with radius $\rho > 0$.
- **Exact penalization characterization (`isCalmAtWith_iff_penaltyValueFn_eq`)**: when $D \neq
  \emptyset$ and $\lambda \ge 0$, calmness with threshold $\lambda$ holds if and only if
  `penaltyValueFn Y D g H x λ = pertValueFn Y D g H x 0`, and persists for all larger penalty
  parameters (`penaltyValueFn_eq_of_isCalmAtWith_of_le`).
- **Lipschitz and metric error bound criterion (`isCalmAtWith_of_lipschitzOn_errorBound`,
  `isCalmAtWith_of_lipschitzOnWith_errorBound`)**: Lipschitz continuity of $g(x, \cdot)$ on $Y$
  with constant $\kappa_1$ together with the metric error bound
  $\mathrm{infEDist}(y, \{z \in Y \mid H(x, z) \in D\}) \le \kappa_2\,\mathrm{dist}(H(x, y), D)$
  yields calmness with penalty threshold $\kappa_1 \kappa_2$.
- **Concrete witnesses on `ℝ`**: quadratic-constraint examples exhibiting both calmness with
  threshold $0$ and failure of calmness.

## Main declarations

- `VariationalAnalysis.pertValueFn`, `VariationalAnalysis.penaltyValueFn`,
  `VariationalAnalysis.IsCalmAtWith`, `VariationalAnalysis.IsCalmAt`,
  `VariationalAnalysis.IsLocallyCalmAtWith`, `VariationalAnalysis.IsLocallyCalmAt`.
- `VariationalAnalysis.penaltyValueFn_mono_right`,
  `VariationalAnalysis.penaltyValueFn_le_pertValueFn_zero`,
  `VariationalAnalysis.isCalmAtWith_iff_penaltyValueFn_eq`,
  `VariationalAnalysis.penaltyValueFn_eq_of_isCalmAtWith_of_le`,
  `VariationalAnalysis.isCalmAtWith_of_lipschitzOn_errorBound`,
  `VariationalAnalysis.isCalmAtWith_of_lipschitzOnWith_errorBound`.
- `VariationalAnalysis.isCalmAtWith_zero_const_sq_witness`,
  `VariationalAnalysis.not_isCalmAt_id_sq_witness`.

## References

* Johannes O. Royset, *On Stability in Optimistic Bilevel Optimization*, arXiv:2408.13323 (2024)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open Set
open scoped NNReal ENNReal

namespace VariationalAnalysis

private lemma ereal_le_coe_of_forall_pos {a : EReal} {r c : ℝ} (hc : 0 ≤ c)
    (h : ∀ ε : ℝ, 0 < ε → a ≤ ((r + c * ε : ℝ) : EReal)) : a ≤ (r : EReal) := by
  cases a with
  | bot => exact bot_le
  | top =>
    exfalso
    have h1 := h 1 zero_lt_one
    simp at h1
  | coe a₀ =>
    rw [EReal.coe_le_coe_iff]
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    have hε := h (δ / (c + 1)) (div_pos hδ (by linarith))
    rw [EReal.coe_le_coe_iff] at hε
    have hmul : c * (δ / (c + 1)) ≤ δ := by
      rw [mul_div_assoc', div_le_iff₀ (by linarith)]
      nlinarith
    linarith

/-! ### Perturbed and penalized value functions -/

section PertValueFn

variable {E₁ E₂ Q : Type*} [Add Q]

/-- Perturbed value function $V(x, u) = \inf_{y \in Y} \{g(x, y) \mid H(x, y) + u \in D\}$
taking values in `EReal`. -/
noncomputable def pertValueFn (Y : Set E₂) (D : Set Q) (g : E₁ → E₂ → ℝ) (H : E₁ → E₂ → Q)
    (x : E₁) (u : Q) : EReal :=
  ⨅ y ∈ {y ∈ Y | H x y + u ∈ D}, (g x y : EReal)

lemma pertValueFn_def (Y : Set E₂) (D : Set Q) (g : E₁ → E₂ → ℝ) (H : E₁ → E₂ → Q)
    (x : E₁) (u : Q) :
    pertValueFn Y D g H x u = ⨅ y ∈ {y ∈ Y | H x y + u ∈ D}, (g x y : EReal) := rfl

@[simp, grind =] lemma pertValueFn_empty_left (D : Set Q) (g : E₁ → E₂ → ℝ) (H : E₁ → E₂ → Q)
    (x : E₁) (u : Q) : pertValueFn (∅ : Set E₂) D g H x u = ⊤ := by
  simp [pertValueFn_def]

@[simp, grind =] lemma pertValueFn_empty_right (Y : Set E₂) (g : E₁ → E₂ → ℝ) (H : E₁ → E₂ → Q)
    (x : E₁) (u : Q) : pertValueFn Y (∅ : Set Q) g H x u = ⊤ := by
  simp [pertValueFn_def]

/-- Any feasible `y ∈ Y` with `H x y + u ∈ D` gives an upper bound on `pertValueFn`. -/
lemma pertValueFn_le_of_mem {Y : Set E₂} {D : Set Q} {g : E₁ → E₂ → ℝ} {H : E₁ → E₂ → Q}
    {x : E₁} {u : Q} {y : E₂} (hy : y ∈ Y) (hH : H x y + u ∈ D) :
    pertValueFn Y D g H x u ≤ (g x y : EReal) :=
  iInf₂_le y ⟨hy, hH⟩

/-- Characterization of lower bounds on `pertValueFn`. -/
lemma le_pertValueFn_iff {Y : Set E₂} {D : Set Q} {g : E₁ → E₂ → ℝ} {H : E₁ → E₂ → Q}
    {x : E₁} {u : Q} {a : EReal} :
    a ≤ pertValueFn Y D g H x u ↔ ∀ y ∈ Y, H x y + u ∈ D → a ≤ (g x y : EReal) := by
  simp [pertValueFn_def]

/-- `pertValueFn` equals `⊤` if and only if the perturbed feasible set is empty. -/
lemma pertValueFn_eq_top_iff {Y : Set E₂} {D : Set Q} {g : E₁ → E₂ → ℝ} {H : E₁ → E₂ → Q}
    {x : E₁} {u : Q} :
    pertValueFn Y D g H x u = ⊤ ↔ {y ∈ Y | H x y + u ∈ D} = ∅ := by
  refine ⟨fun h ↦ eq_empty_iff_forall_notMem.mpr fun y hy ↦ ?_,
    fun h ↦ by simp [pertValueFn_def, h]⟩
  have hle : (⊤ : EReal) ≤ (g x y : EReal) := h ▸ pertValueFn_le_of_mem hy.1 hy.2
  exact EReal.coe_ne_top (g x y) (top_le_iff.mp hle)

/-- `pertValueFn` is `< ⊤` if and only if the perturbed feasible set is nonempty. -/
lemma pertValueFn_lt_top_iff {Y : Set E₂} {D : Set Q} {g : E₁ → E₂ → ℝ} {H : E₁ → E₂ → Q}
    {x : E₁} {u : Q} :
    pertValueFn Y D g H x u < ⊤ ↔ ∃ y ∈ Y, H x y + u ∈ D := by
  rw [lt_top_iff_ne_top, ne_eq, pertValueFn_eq_top_iff, ← ne_eq, ne_empty_iff_nonempty]
  rfl

/-- `pertValueFn` is antitone in the domain `Y`. -/
lemma pertValueFn_anti_left {Y₁ Y₂ : Set E₂} {D : Set Q} {g : E₁ → E₂ → ℝ} {H : E₁ → E₂ → Q}
    {x : E₁} {u : Q} (hY : Y₁ ⊆ Y₂) :
    pertValueFn Y₂ D g H x u ≤ pertValueFn Y₁ D g H x u :=
  le_pertValueFn_iff.mpr fun _ hy hH ↦ pertValueFn_le_of_mem (hY hy) hH

/-- `pertValueFn` is antitone in the target set `D`. -/
lemma pertValueFn_anti_right {Y : Set E₂} {D₁ D₂ : Set Q} {g : E₁ → E₂ → ℝ} {H : E₁ → E₂ → Q}
    {x : E₁} {u : Q} (hD : D₁ ⊆ D₂) :
    pertValueFn Y D₂ g H x u ≤ pertValueFn Y D₁ g H x u :=
  le_pertValueFn_iff.mpr fun _ hy hH ↦ pertValueFn_le_of_mem hy (hD hH)

end PertValueFn

section PertValueFnZero

variable {E₁ E₂ Q : Type*} [AddZeroClass Q]

@[simp, grind =] lemma pertValueFn_zero (Y : Set E₂) (D : Set Q) (g : E₁ → E₂ → ℝ)
    (H : E₁ → E₂ → Q) (x : E₁) :
    pertValueFn Y D g H x 0 = ⨅ y ∈ {y ∈ Y | H x y ∈ D}, (g x y : EReal) := by
  simp [pertValueFn_def]

/-- Any feasible `y ∈ Y` with `H x y ∈ D` gives an upper bound on `pertValueFn Y D g H x 0`. -/
lemma pertValueFn_zero_le_of_mem {Y : Set E₂} {D : Set Q} {g : E₁ → E₂ → ℝ} {H : E₁ → E₂ → Q}
    {x : E₁} {y : E₂} (hy : y ∈ Y) (hH : H x y ∈ D) :
    pertValueFn Y D g H x 0 ≤ (g x y : EReal) :=
  pertValueFn_le_of_mem hy (by simpa using hH)

end PertValueFnZero

section PenaltyValueFn

variable {E₁ E₂ Q : Type*} [PseudoMetricSpace Q]

/-- Exact distance-penalized value function
$\mu(x, \lambda) = \inf_{y \in Y} \bigl(g(x, y) + \lambda\,\mathrm{dist}(H(x, y), D)\bigr)$
taking values in `EReal`. -/
noncomputable def penaltyValueFn (Y : Set E₂) (D : Set Q) (g : E₁ → E₂ → ℝ) (H : E₁ → E₂ → Q)
    (x : E₁) (l : ℝ) : EReal :=
  ⨅ y ∈ Y, ((g x y + l * Metric.infDist (H x y) D : ℝ) : EReal)

lemma penaltyValueFn_def (Y : Set E₂) (D : Set Q) (g : E₁ → E₂ → ℝ) (H : E₁ → E₂ → Q)
    (x : E₁) (l : ℝ) :
    penaltyValueFn Y D g H x l =
      ⨅ y ∈ Y, ((g x y + l * Metric.infDist (H x y) D : ℝ) : EReal) := rfl

@[simp, grind =] lemma penaltyValueFn_empty_left (D : Set Q) (g : E₁ → E₂ → ℝ) (H : E₁ → E₂ → Q)
    (x : E₁) (l : ℝ) : penaltyValueFn (∅ : Set E₂) D g H x l = ⊤ := by
  simp [penaltyValueFn_def]

@[simp, grind =] lemma penaltyValueFn_empty_right (Y : Set E₂) (g : E₁ → E₂ → ℝ) (H : E₁ → E₂ → Q)
    (x : E₁) (l : ℝ) : penaltyValueFn Y (∅ : Set Q) g H x l = ⨅ y ∈ Y, (g x y : EReal) := by
  simp [penaltyValueFn_def]

@[simp, grind =] lemma penaltyValueFn_zero (Y : Set E₂) (D : Set Q) (g : E₁ → E₂ → ℝ)
    (H : E₁ → E₂ → Q) (x : E₁) :
    penaltyValueFn Y D g H x 0 = ⨅ y ∈ Y, (g x y : EReal) := by
  simp [penaltyValueFn_def]

/-- Any `y ∈ Y` gives an upper bound on `penaltyValueFn`. -/
lemma penaltyValueFn_le_of_mem {Y : Set E₂} {D : Set Q} {g : E₁ → E₂ → ℝ} {H : E₁ → E₂ → Q}
    {x : E₁} {l : ℝ} {y : E₂} (hy : y ∈ Y) :
    penaltyValueFn Y D g H x l ≤ ((g x y + l * Metric.infDist (H x y) D : ℝ) : EReal) :=
  iInf₂_le y hy

/-- Characterization of lower bounds on `penaltyValueFn`. -/
lemma le_penaltyValueFn_iff {Y : Set E₂} {D : Set Q} {g : E₁ → E₂ → ℝ} {H : E₁ → E₂ → Q}
    {x : E₁} {l : ℝ} {a : EReal} :
    a ≤ penaltyValueFn Y D g H x l ↔
      ∀ y ∈ Y, a ≤ ((g x y + l * Metric.infDist (H x y) D : ℝ) : EReal) := by
  simp [penaltyValueFn_def]

/-- The penalized value function is monotone in the penalty parameter `l`. -/
theorem penaltyValueFn_mono_right (Y : Set E₂) (D : Set Q) (g : E₁ → E₂ → ℝ) (H : E₁ → E₂ → Q)
    (x : E₁) {l₁ l₂ : ℝ} (hl : l₁ ≤ l₂) :
    penaltyValueFn Y D g H x l₁ ≤ penaltyValueFn Y D g H x l₂ := by
  refine le_penaltyValueFn_iff.mpr fun y hy ↦ (penaltyValueFn_le_of_mem hy).trans ?_
  rw [EReal.coe_le_coe_iff]
  have hdist : 0 ≤ Metric.infDist (H x y) D := Metric.infDist_nonneg
  nlinarith

end PenaltyValueFn

section PenaltyComparison

variable {E₁ E₂ Q : Type*} [SeminormedAddCommGroup Q]

/-- The penalized value function never exceeds the unperturbed value `pertValueFn Y D g H x 0`. -/
theorem penaltyValueFn_le_pertValueFn_zero (Y : Set E₂) (D : Set Q) (g : E₁ → E₂ → ℝ)
    (H : E₁ → E₂ → Q) (x : E₁) (l : ℝ) :
    penaltyValueFn Y D g H x l ≤ pertValueFn Y D g H x 0 := by
  refine le_pertValueFn_iff.mpr fun y hy hH ↦ ?_
  have hH0 : H x y ∈ D := by simpa using hH
  calc
    penaltyValueFn Y D g H x l ≤
        ((g x y + l * Metric.infDist (H x y) D : ℝ) : EReal) := penaltyValueFn_le_of_mem hy
    _ = (g x y : EReal) := by simp [Metric.infDist_zero_of_mem hH0]

end PenaltyComparison

/-! ### Pointwise and local calmness -/

section Calmness

variable {E₁ E₂ Q : Type*} [SeminormedAddCommGroup Q]

/-- `pertValueFn` is calm at `x` with penalty threshold `l ≥ 0` if
`pertValueFn Y D g H x 0 ≤ pertValueFn Y D g H x u + ((l * ‖u‖ : ℝ) : EReal)` for all `u : Q`. -/
def IsCalmAtWith (Y : Set E₂) (D : Set Q) (g : E₁ → E₂ → ℝ) (H : E₁ → E₂ → Q)
    (x : E₁) (l : ℝ) : Prop :=
  0 ≤ l ∧ ∀ u : Q, pertValueFn Y D g H x 0 ≤ pertValueFn Y D g H x u + ((l * ‖u‖ : ℝ) : EReal)

lemma isCalmAtWith_def (Y : Set E₂) (D : Set Q) (g : E₁ → E₂ → ℝ) (H : E₁ → E₂ → Q)
    (x : E₁) (l : ℝ) :
    IsCalmAtWith Y D g H x l =
      (0 ≤ l ∧ ∀ u : Q,
        pertValueFn Y D g H x 0 ≤ pertValueFn Y D g H x u + ((l * ‖u‖ : ℝ) : EReal)) := rfl

@[simp, grind =] lemma isCalmAtWith_iff {Y : Set E₂} {D : Set Q} {g : E₁ → E₂ → ℝ}
    {H : E₁ → E₂ → Q} {x : E₁} {l : ℝ} :
    IsCalmAtWith Y D g H x l ↔
      0 ≤ l ∧ ∀ u : Q,
        pertValueFn Y D g H x 0 ≤ pertValueFn Y D g H x u + ((l * ‖u‖ : ℝ) : EReal) := Iff.rfl

/-- `pertValueFn` is calm at `x` if there exists a penalty threshold `l` satisfying
`IsCalmAtWith Y D g H x l`. -/
def IsCalmAt (Y : Set E₂) (D : Set Q) (g : E₁ → E₂ → ℝ) (H : E₁ → E₂ → Q) (x : E₁) : Prop :=
  ∃ l, IsCalmAtWith Y D g H x l

lemma isCalmAt_def (Y : Set E₂) (D : Set Q) (g : E₁ → E₂ → ℝ) (H : E₁ → E₂ → Q) (x : E₁) :
    IsCalmAt Y D g H x = (∃ l, IsCalmAtWith Y D g H x l) := rfl

@[simp, grind =] lemma isCalmAt_iff {Y : Set E₂} {D : Set Q} {g : E₁ → E₂ → ℝ} {H : E₁ → E₂ → Q}
    {x : E₁} : IsCalmAt Y D g H x ↔ ∃ l, IsCalmAtWith Y D g H x l := Iff.rfl

lemma IsCalmAtWith.nonneg {Y : Set E₂} {D : Set Q} {g : E₁ → E₂ → ℝ} {H : E₁ → E₂ → Q}
    {x : E₁} {l : ℝ} (h : IsCalmAtWith Y D g H x l) : 0 ≤ l := h.1

lemma IsCalmAtWith.le_add {Y : Set E₂} {D : Set Q} {g : E₁ → E₂ → ℝ} {H : E₁ → E₂ → Q}
    {x : E₁} {l : ℝ} (h : IsCalmAtWith Y D g H x l) (u : Q) :
    pertValueFn Y D g H x 0 ≤ pertValueFn Y D g H x u + ((l * ‖u‖ : ℝ) : EReal) := h.2 u

/-- Monotonicity of `IsCalmAtWith` in the penalty threshold `l`. -/
theorem IsCalmAtWith.mono {Y : Set E₂} {D : Set Q} {g : E₁ → E₂ → ℝ} {H : E₁ → E₂ → Q}
    {x : E₁} {l₁ l₂ : ℝ} (h : IsCalmAtWith Y D g H x l₁) (hl : l₁ ≤ l₂) :
    IsCalmAtWith Y D g H x l₂ := by
  refine ⟨h.nonneg.trans hl, fun u ↦ (h.le_add u).trans (add_le_add_right ?_ _)⟩
  rw [EReal.coe_le_coe_iff]
  exact mul_le_mul_of_nonneg_right hl (norm_nonneg u)

lemma IsCalmAtWith.isCalmAt {Y : Set E₂} {D : Set Q} {g : E₁ → E₂ → ℝ} {H : E₁ → E₂ → Q}
    {x : E₁} {l : ℝ} (h : IsCalmAtWith Y D g H x l) : IsCalmAt Y D g H x := ⟨l, h⟩

lemma isCalmAtWith_empty_left {D : Set Q} {g : E₁ → E₂ → ℝ} {H : E₁ → E₂ → Q}
    {x : E₁} {l : ℝ} (hl : 0 ≤ l) : IsCalmAtWith (∅ : Set E₂) D g H x l :=
  ⟨hl, fun u ↦ by
    rw [pertValueFn_empty_left, pertValueFn_empty_left,
      EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]⟩

lemma isCalmAtWith_empty_right {Y : Set E₂} {g : E₁ → E₂ → ℝ} {H : E₁ → E₂ → Q}
    {x : E₁} {l : ℝ} (hl : 0 ≤ l) : IsCalmAtWith Y (∅ : Set Q) g H x l :=
  ⟨hl, fun u ↦ by
    rw [pertValueFn_empty_right, pertValueFn_empty_right,
      EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]⟩

section LocalCalmness

variable [PseudoMetricSpace E₁]

/-- `pertValueFn` is locally calm at `x₀` with penalty threshold `l ≥ 0` and radius `ρ > 0` if
calmness with threshold `l` holds uniformly for all `x ∈ Metric.closedBall x₀ ρ`. -/
def IsLocallyCalmAtWith (Y : Set E₂) (D : Set Q) (g : E₁ → E₂ → ℝ) (H : E₁ → E₂ → Q)
    (x₀ : E₁) (l ρ : ℝ) : Prop :=
  0 ≤ l ∧ 0 < ρ ∧ ∀ x ∈ Metric.closedBall x₀ ρ, ∀ u : Q,
    pertValueFn Y D g H x 0 ≤ pertValueFn Y D g H x u + ((l * ‖u‖ : ℝ) : EReal)

lemma isLocallyCalmAtWith_def (Y : Set E₂) (D : Set Q) (g : E₁ → E₂ → ℝ) (H : E₁ → E₂ → Q)
    (x₀ : E₁) (l ρ : ℝ) :
    IsLocallyCalmAtWith Y D g H x₀ l ρ =
      (0 ≤ l ∧ 0 < ρ ∧ ∀ x ∈ Metric.closedBall x₀ ρ, ∀ u : Q,
        pertValueFn Y D g H x 0 ≤ pertValueFn Y D g H x u + ((l * ‖u‖ : ℝ) : EReal)) := rfl

@[simp, grind =] lemma isLocallyCalmAtWith_iff {Y : Set E₂} {D : Set Q} {g : E₁ → E₂ → ℝ}
    {H : E₁ → E₂ → Q} {x₀ : E₁} {l ρ : ℝ} :
    IsLocallyCalmAtWith Y D g H x₀ l ρ ↔
      0 ≤ l ∧ 0 < ρ ∧ ∀ x ∈ Metric.closedBall x₀ ρ, ∀ u : Q,
        pertValueFn Y D g H x 0 ≤ pertValueFn Y D g H x u + ((l * ‖u‖ : ℝ) : EReal) := Iff.rfl

/-- `pertValueFn` is locally calm at `x₀` if there exist a penalty threshold `l` and radius `ρ`
satisfying `IsLocallyCalmAtWith Y D g H x₀ l ρ`. -/
def IsLocallyCalmAt (Y : Set E₂) (D : Set Q) (g : E₁ → E₂ → ℝ) (H : E₁ → E₂ → Q)
    (x₀ : E₁) : Prop :=
  ∃ l ρ, IsLocallyCalmAtWith Y D g H x₀ l ρ

lemma isLocallyCalmAt_def (Y : Set E₂) (D : Set Q) (g : E₁ → E₂ → ℝ) (H : E₁ → E₂ → Q)
    (x₀ : E₁) : IsLocallyCalmAt Y D g H x₀ = (∃ l ρ, IsLocallyCalmAtWith Y D g H x₀ l ρ) := rfl

@[simp, grind =] lemma isLocallyCalmAt_iff {Y : Set E₂} {D : Set Q} {g : E₁ → E₂ → ℝ}
    {H : E₁ → E₂ → Q} {x₀ : E₁} :
    IsLocallyCalmAt Y D g H x₀ ↔ ∃ l ρ, IsLocallyCalmAtWith Y D g H x₀ l ρ := Iff.rfl

lemma IsLocallyCalmAtWith.nonneg {Y : Set E₂} {D : Set Q} {g : E₁ → E₂ → ℝ} {H : E₁ → E₂ → Q}
    {x₀ : E₁} {l ρ : ℝ} (h : IsLocallyCalmAtWith Y D g H x₀ l ρ) : 0 ≤ l := h.1

lemma IsLocallyCalmAtWith.pos {Y : Set E₂} {D : Set Q} {g : E₁ → E₂ → ℝ} {H : E₁ → E₂ → Q}
    {x₀ : E₁} {l ρ : ℝ} (h : IsLocallyCalmAtWith Y D g H x₀ l ρ) : 0 < ρ := h.2.1

/-- Local calmness on `Metric.closedBall x₀ ρ` implies pointwise calmness at every point in the
ball. -/
theorem IsLocallyCalmAtWith.isCalmAtWith {Y : Set E₂} {D : Set Q} {g : E₁ → E₂ → ℝ}
    {H : E₁ → E₂ → Q} {x₀ : E₁} {l ρ : ℝ} (h : IsLocallyCalmAtWith Y D g H x₀ l ρ) {x : E₁}
    (hx : x ∈ Metric.closedBall x₀ ρ) : IsCalmAtWith Y D g H x l :=
  ⟨h.nonneg, h.2.2 x hx⟩

lemma IsLocallyCalmAtWith.isCalmAtWith_center {Y : Set E₂} {D : Set Q} {g : E₁ → E₂ → ℝ}
    {H : E₁ → E₂ → Q} {x₀ : E₁} {l ρ : ℝ} (h : IsLocallyCalmAtWith Y D g H x₀ l ρ) :
    IsCalmAtWith Y D g H x₀ l :=
  h.isCalmAtWith (Metric.mem_closedBall_self h.pos.le)

/-- Monotonicity of `IsLocallyCalmAtWith`: increasing `l` and shrinking `ρ > 0`. -/
theorem IsLocallyCalmAtWith.mono {Y : Set E₂} {D : Set Q} {g : E₁ → E₂ → ℝ} {H : E₁ → E₂ → Q}
    {x₀ : E₁} {l₁ l₂ ρ₁ ρ₂ : ℝ} (h : IsLocallyCalmAtWith Y D g H x₀ l₁ ρ₁) (hl : l₁ ≤ l₂)
    (hρ₀ : 0 < ρ₂) (hρ : ρ₂ ≤ ρ₁) : IsLocallyCalmAtWith Y D g H x₀ l₂ ρ₂ :=
  ⟨h.nonneg.trans hl, hρ₀, fun _ hx ↦
    ((h.isCalmAtWith (Metric.closedBall_subset_closedBall hρ hx)).mono hl).le_add⟩

lemma IsLocallyCalmAtWith.isLocallyCalmAt {Y : Set E₂} {D : Set Q} {g : E₁ → E₂ → ℝ}
    {H : E₁ → E₂ → Q} {x₀ : E₁} {l ρ : ℝ} (h : IsLocallyCalmAtWith Y D g H x₀ l ρ) :
    IsLocallyCalmAt Y D g H x₀ := ⟨l, ρ, h⟩

/-- Local calmness at `x₀` implies pointwise calmness at `x₀`. -/
theorem IsLocallyCalmAt.isCalmAt {Y : Set E₂} {D : Set Q} {g : E₁ → E₂ → ℝ} {H : E₁ → E₂ → Q}
    {x₀ : E₁} (h : IsLocallyCalmAt Y D g H x₀) : IsCalmAt Y D g H x₀ :=
  let ⟨l, _, hlρ⟩ := h
  ⟨l, hlρ.isCalmAtWith_center⟩

end LocalCalmness

end Calmness

/-! ### Exact penalization characterization and sufficient conditions -/

section ExactPenalization

variable {E₁ E₂ Q : Type*} [SeminormedAddCommGroup Q]

/-- Exact penalization characterization of calmness: for nonempty `D` and `0 ≤ l`,
`IsCalmAtWith Y D g H x l` holds if and only if the penalized infimum equals the unperturbed
constrained infimum. -/
theorem isCalmAtWith_iff_penaltyValueFn_eq {Y : Set E₂} {D : Set Q} {g : E₁ → E₂ → ℝ}
    {H : E₁ → E₂ → Q} {x : E₁} {l : ℝ} (hD : D.Nonempty) (hl : 0 ≤ l) :
    IsCalmAtWith Y D g H x l ↔ penaltyValueFn Y D g H x l = pertValueFn Y D g H x 0 := by
  refine ⟨fun h ↦ le_antisymm (penaltyValueFn_le_pertValueFn_zero Y D g H x l) ?_,
    fun heq ↦ ⟨hl, fun u ↦ ?_⟩⟩
  · refine le_penaltyValueFn_iff.mpr fun y hy ↦ ereal_le_coe_of_forall_pos hl fun ε hε ↦ ?_
    have hlt : Metric.infDist (H x y) D < Metric.infDist (H x y) D + ε := lt_add_of_pos_right _ hε
    obtain ⟨d, hd, hdist⟩ := (Metric.infDist_lt_iff hD).mp hlt
    let u : Q := d - H x y
    have hHu : H x y + u ∈ D := by simpa [u] using hd
    have hnorm : ‖u‖ < Metric.infDist (H x y) D + ε := by
      simpa [u, dist_eq_norm, norm_sub_rev] using hdist
    calc
      pertValueFn Y D g H x 0 ≤ pertValueFn Y D g H x u + ((l * ‖u‖ : ℝ) : EReal) := h.le_add u
      _ ≤ (g x y : EReal) + ((l * (Metric.infDist (H x y) D + ε) : ℝ) : EReal) := by
        refine add_le_add (pertValueFn_le_of_mem hy hHu) ?_
        rw [EReal.coe_le_coe_iff]
        exact mul_le_mul_of_nonneg_left hnorm.le hl
      _ = ((g x y + l * Metric.infDist (H x y) D + l * ε : ℝ) : EReal) := by
        rw [← EReal.coe_add]
        congr 1
        ring
  · refine (EReal.sub_le_iff_le_add (.inl (EReal.coe_ne_bot _))
      (.inl (EReal.coe_ne_top _))).mp ?_
    refine le_pertValueFn_iff.mpr fun y hy hHu ↦ ?_
    refine (EReal.sub_le_iff_le_add (.inl (EReal.coe_ne_bot _))
      (.inl (EReal.coe_ne_top _))).mpr ?_
    have htri : Metric.infDist (H x y) D ≤ ‖u‖ := by
      calc
        Metric.infDist (H x y) D ≤ Metric.infDist (H x y + u) D + dist (H x y) (H x y + u) :=
          Metric.infDist_le_infDist_add_dist
        _ = ‖u‖ := by simp [Metric.infDist_zero_of_mem hHu, dist_eq_norm]
    calc
      pertValueFn Y D g H x 0 = penaltyValueFn Y D g H x l := heq.symm
      _ ≤ ((g x y + l * Metric.infDist (H x y) D : ℝ) : EReal) := penaltyValueFn_le_of_mem hy
      _ ≤ (g x y : EReal) + ((l * ‖u‖ : ℝ) : EReal) := by
        rw [← EReal.coe_add, EReal.coe_le_coe_iff]
        have hmul : l * Metric.infDist (H x y) D ≤ l * ‖u‖ := mul_le_mul_of_nonneg_left htri hl
        linarith

/-- Exact penalization persists for any penalty parameter `l ≥ l₀` once calmness holds with
threshold `l₀`. -/
theorem penaltyValueFn_eq_of_isCalmAtWith_of_le {Y : Set E₂} {D : Set Q} {g : E₁ → E₂ → ℝ}
    {H : E₁ → E₂ → Q} {x : E₁} {l₀ l : ℝ} (h : IsCalmAtWith Y D g H x l₀) (hl : l₀ ≤ l)
    (hD : D.Nonempty) : penaltyValueFn Y D g H x l = pertValueFn Y D g H x 0 :=
  (isCalmAtWith_iff_penaltyValueFn_eq hD (h.nonneg.trans hl)).mp (h.mono hl)

/-- Sufficient condition for calmness at `x`: if `g x` is `κ₁`-Lipschitz on `Y` and `H x`
satisfies a metric error bound with constant `κ₂` toward `{z ∈ Y | H x z ∈ D}`, then
`pertValueFn` is calm at `x` with penalty threshold `κ₁ * κ₂`. -/
theorem isCalmAtWith_of_lipschitzOn_errorBound [PseudoMetricSpace E₂]
    {Y : Set E₂} {D : Set Q} {g : E₁ → E₂ → ℝ} {H : E₁ → E₂ → Q} {x : E₁}
    {κ₁ κ₂ : ℝ} (hκ₁ : 0 ≤ κ₁) (hκ₂ : 0 ≤ κ₂)
    (hg : ∀ y ∈ Y, ∀ y' ∈ Y, |g x y - g x y'| ≤ κ₁ * dist y y')
    (hreg : ∀ y ∈ Y,
      Metric.infEDist y {z ∈ Y | H x z ∈ D} ≤ ENNReal.ofReal (κ₂ * Metric.infDist (H x y) D)) :
    IsCalmAtWith Y D g H x (κ₁ * κ₂) := by
  rcases Y.eq_empty_or_nonempty with rfl | hY
  · exact isCalmAtWith_empty_left (mul_nonneg hκ₁ hκ₂)
  · obtain ⟨y₀, hy₀⟩ := hY
    let S : Set E₂ := {z ∈ Y | H x z ∈ D}
    have hS_ne_top : Metric.infEDist y₀ S ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hreg y₀ hy₀)
    have hS : S.Nonempty :=
      Set.ne_empty_iff_nonempty.mp (Metric.infEDist_eq_top_iff.not.mp hS_ne_top)
    have ⟨z₀, _, hz₀D⟩ := hS
    have hD : D.Nonempty := ⟨H x z₀, hz₀D⟩
    refine (isCalmAtWith_iff_penaltyValueFn_eq hD (mul_nonneg hκ₁ hκ₂)).mpr
      (le_antisymm (penaltyValueFn_le_pertValueFn_zero Y D g H x (κ₁ * κ₂)) ?_)
    refine le_penaltyValueFn_iff.mpr fun y' hy' ↦ ereal_le_coe_of_forall_pos hκ₁ fun ε hε ↦ ?_
    have hdist_le : Metric.infDist y' S ≤ κ₂ * Metric.infDist (H x y') D := by
      rw [Metric.infDist]
      exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg hκ₂ Metric.infDist_nonneg) (hreg y' hy')
    have hlt : Metric.infDist y' S < Metric.infDist y' S + ε := lt_add_of_pos_right _ hε
    obtain ⟨y, hyS, hy_dist⟩ := (Metric.infDist_lt_iff hS).mp hlt
    have hg_le : g x y ≤ g x y' + κ₁ * dist y' y := by
      have hsub := le_trans (le_abs_self (g x y - g x y')) (hg y hyS.1 y' hy')
      rw [dist_comm] at hsub
      linarith
    have hgoal : g x y ≤ g x y' + (κ₁ * κ₂) * Metric.infDist (H x y') D + κ₁ * ε := by
      have h1 : κ₁ * dist y' y ≤ κ₁ * (κ₂ * Metric.infDist (H x y') D + ε) :=
        mul_le_mul_of_nonneg_left (hy_dist.le.trans (by gcongr)) hκ₁
      linarith
    exact (pertValueFn_zero_le_of_mem hyS.1 hyS.2).trans (EReal.coe_le_coe_iff.mpr hgoal)

/-- Convenience corollary of `isCalmAtWith_of_lipschitzOn_errorBound` taking a Mathlib
`LipschitzOnWith` hypothesis on `g x`. -/
theorem isCalmAtWith_of_lipschitzOnWith_errorBound [PseudoMetricSpace E₂]
    {Y : Set E₂} {D : Set Q} {g : E₁ → E₂ → ℝ} {H : E₁ → E₂ → Q} {x : E₁}
    {κ₁ : ℝ≥0} {κ₂ : ℝ} (hκ₂ : 0 ≤ κ₂) (hg : LipschitzOnWith κ₁ (g x) Y)
    (hreg : ∀ y ∈ Y,
      Metric.infEDist y {z ∈ Y | H x z ∈ D} ≤ ENNReal.ofReal (κ₂ * Metric.infDist (H x y) D)) :
    IsCalmAtWith Y D g H x ((κ₁ : ℝ) * κ₂) :=
  isCalmAtWith_of_lipschitzOn_errorBound κ₁.coe_nonneg hκ₂
    (fun y hy y' hy' ↦ by simpa [Real.dist_eq] using hg.dist_le_mul y hy y' hy') hreg

end ExactPenalization

/-! ### Concrete witnesses on `ℝ` -/

section Witnesses

/-- Positive witness: with `Y = [-1, 1]`, `D = (-∞, 0]`, `g _ _ = 0`, and `H _ y = y ^ 2`,
the value function is calm at `0` with penalty threshold `0`. -/
theorem isCalmAtWith_zero_const_sq_witness :
    IsCalmAtWith (Set.Icc (-1 : ℝ) 1) (Set.Iic (0 : ℝ)) (fun _ _ ↦ 0) (fun _ y ↦ y ^ 2)
      (0 : ℝ) 0 := by
  refine ⟨le_rfl, fun u ↦ ?_⟩
  have h0 : pertValueFn (Set.Icc (-1 : ℝ) 1) (Set.Iic (0 : ℝ)) (fun _ _ ↦ 0) (fun _ y ↦ y ^ 2)
      (0 : ℝ) 0 ≤ (0 : EReal) :=
    pertValueFn_zero_le_of_mem (y := 0) ⟨by norm_num, by norm_num⟩ (by norm_num)
  have hu : (0 : EReal) ≤ pertValueFn (Set.Icc (-1 : ℝ) 1) (Set.Iic (0 : ℝ))
      (fun _ _ ↦ 0) (fun _ y ↦ y ^ 2) (0 : ℝ) u :=
    le_pertValueFn_iff.mpr fun _ _ _ ↦ le_rfl
  simpa using h0.trans hu

/-- Negative witness: with `Y = [-1, 1]`, `D = (-∞, 0]`, `g _ y = y`, and `H _ y = y ^ 2`,
the value function fails to be calm at `0` for any penalty threshold. -/
theorem not_isCalmAt_id_sq_witness :
    ¬ IsCalmAt (Set.Icc (-1 : ℝ) 1) (Set.Iic (0 : ℝ)) (fun _ y ↦ y) (fun _ y ↦ y ^ 2)
      (0 : ℝ) := by
  rintro ⟨l, hl, hcalm⟩
  let t : ℝ := min 1 (1 / (2 * (l + 1)))
  have ht_pos : 0 < t := lt_min zero_lt_one (one_div_pos.mpr (by linarith))
  have ht_le_one : t ≤ 1 := min_le_left _ _
  have ht_le_inv : t ≤ 1 / (2 * (l + 1)) := min_le_right _ _
  have hmemY : -t ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hmemD : (-t) ^ 2 + (-(t ^ 2)) ∈ Set.Iic (0 : ℝ) := by
    change (-t) ^ 2 + (-(t ^ 2)) ≤ 0
    ring_nf
    exact le_rfl
  have h0 : (0 : EReal) ≤ pertValueFn (Set.Icc (-1 : ℝ) 1) (Set.Iic (0 : ℝ))
      (fun _ y ↦ y) (fun _ y ↦ y ^ 2) (0 : ℝ) 0 := by
    refine le_pertValueFn_iff.mpr fun y _ hH ↦ ?_
    have hy0 : y ^ 2 ≤ 0 := by simpa using hH
    have hy_eq : y = 0 := sq_eq_zero_iff.mp (le_antisymm hy0 (sq_nonneg y))
    simp [hy_eq]
  have hineq := h0.trans (hcalm (-(t ^ 2)))
  have hu : pertValueFn (Set.Icc (-1 : ℝ) 1) (Set.Iic (0 : ℝ))
      (fun _ y ↦ y) (fun _ y ↦ y ^ 2) (0 : ℝ) (-(t ^ 2)) ≤ ((-t : ℝ) : EReal) :=
    pertValueFn_le_of_mem hmemY hmemD
  have hle : (0 : EReal) ≤ ((-t : ℝ) : EReal) + ((l * ‖-(t ^ 2)‖ : ℝ) : EReal) :=
    hineq.trans (by gcongr)
  rw [Real.norm_eq_abs, abs_neg, abs_of_nonneg (sq_nonneg t), ← EReal.coe_add,
    ← EReal.coe_zero, EReal.coe_le_coe_iff] at hle
  have hlt1 : l * t < 1 := by
    have hmul : l * t ≤ l * (1 / (2 * (l + 1))) := mul_le_mul_of_nonneg_left ht_le_inv hl
    have hfrac : l * (1 / (2 * (l + 1))) < 1 := by
      rw [mul_one_div, div_lt_one (by linarith)]
      linarith
    exact hmul.trans_lt hfrac
  have h1le : 1 ≤ l * t := by
    have ht_le : t ≤ l * (t * t) := by linarith
    have : 1 * t ≤ (l * t) * t := by linarith
    exact le_of_mul_le_mul_right this ht_pos
  linarith

/-- Positive local-calmness witness on `ℝ` for the constant objective with quadratic constraint. -/
theorem isLocallyCalmAtWith_zero_const_sq_witness :
    IsLocallyCalmAtWith (Set.Icc (-1 : ℝ) 1) (Set.Iic (0 : ℝ)) (fun _ _ ↦ 0) (fun _ y ↦ y ^ 2)
      (0 : ℝ) 0 1 :=
  ⟨le_rfl, zero_lt_one, fun _ _ u ↦ isCalmAtWith_zero_const_sq_witness.le_add u⟩

/-- Negative local-calmness witness on `ℝ` for the linear objective with quadratic constraint. -/
theorem not_isLocallyCalmAt_id_sq_witness :
    ¬ IsLocallyCalmAt (Set.Icc (-1 : ℝ) 1) (Set.Iic (0 : ℝ)) (fun _ y ↦ y) (fun _ y ↦ y ^ 2)
      (0 : ℝ) :=
  fun h ↦ not_isCalmAt_id_sq_witness h.isCalmAt

end Witnesses

end VariationalAnalysis
