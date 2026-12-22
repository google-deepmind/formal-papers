module

public import PaperLib.Topology.BMetricSpace.Contraction
public import Mathlib.Topology.ContinuousMap.Compact

import PaperLib.Topology.BMetricSpace.Lipschitz
import Mathlib.Tactic

/-!
# Generalized $\gamma$-$\psi$-Geraghty Contractions and Function-Space $b$-Metrics

Building on `PaperLib.Topology.BMetricSpace.Contraction` and
`Mathlib.Topology.ContinuousMap.Compact`, this module develops generalized
$\gamma$-$\psi$-Geraghty fixed-point theory on complete $b$-metric spaces and the supremum
squared-$b$-metric on spaces of continuous real-valued functions over compact spaces:

1. **Control function classes and $\gamma$-admissibility**: `BMetric.IsGeraghtyPsi`,
   `BMetric.IsGeraghtyTheta`, `BMetric.IsGammaAdmissible`, and `BMetric.IsGenGammaPsiGeraghty`,
   with nonnegativity, strict positivity, zero-equivalence, and ratio-comparison APIs
   (`BMetric.IsGeraghtyPsi.div_le_div`), canonical models (`BMetric.isGeraghtyPsi_id`,
   `BMetric.isGeraghtyPsi_div_one_add`, `BMetric.isGeraghtyTheta_rat_two`), and negative
   witnesses (`BMetric.not_isGeraghtyPsi_const_zero`, `BMetric.not_isGeraghtyTheta_const_inv_sq`).
2. **Afshari–Aydi–Karapınar fixed-point theorem**:
   `BMetric.exists_fixedPt_of_isGenGammaPsiGeraghty`, established via Picard-orbit admissibility,
   the ratio-comparison bound yielding Cauchyness from
   `BMetric.IsBMetric.isCauchySeq_of_ratio_lt_one`, and orbital $\gamma$-limit transfer, together
   with a nonlinear witness on $(\mathbb{R}, \mathrm{sqDist})$ and sharpness counterexamples when
   `IsGeraghtyPsi` or `IsGeraghtyTheta` fails.
3. **Supremum squared-$b$-metric on `C(K, ℝ)`**: `BMetric.continuousMapSqDist` for compact spaces
   $K$, its $2$-$b$-metric and completeness structures (`BMetric.isBMetric_two_continuousMapSqDist`,
   `BMetric.isComplete_continuousMapSqDist`), supremum and convergence characterizations
   (`BMetric.continuousMapSqDist_eq_sSup`, `BMetric.continuousMapSqDist_le_iff`,
   `BMetric.convergesTo_continuousMapSqDist_iff`), closedness and completeness of the nonnegative
   cone (`BMetric.isClosedSet_nonneg_continuousMapSqDist`,
   `BMetric.isComplete_nonneg_continuousMapSqDist`), and a nonlinear fixed-point application on
   nonnegative continuous functions on $[0, 1]$.

## Main declarations

- `BMetric.IsGeraghtyPsi`, `BMetric.IsGeraghtyPsi.nonneg`, `BMetric.IsGeraghtyPsi.pos`,
  `BMetric.IsGeraghtyPsi.eq_zero_iff`, `BMetric.IsGeraghtyPsi.div_le_div`,
  `BMetric.isGeraghtyPsi_id`, `BMetric.not_isGeraghtyPsi_const_zero`.
- `BMetric.IsGeraghtyTheta`, `BMetric.IsGeraghtyTheta.nonneg`, `BMetric.IsGeraghtyTheta.lt_inv_sq`,
  `BMetric.IsGeraghtyTheta.lt_one`, `BMetric.isGeraghtyTheta_rat_two`,
  `BMetric.not_isGeraghtyTheta_const_inv_sq`.
- `BMetric.IsGammaAdmissible`, `BMetric.IsGenGammaPsiGeraghty`,
  `BMetric.exists_fixedPt_of_isGenGammaPsiGeraghty`.
- `BMetric.continuousMapSqDist`, `BMetric.isBMetric_two_continuousMapSqDist`,
  `BMetric.isComplete_continuousMapSqDist`, `BMetric.continuousMapSqDist_eq_sSup`,
  `BMetric.sq_sub_le_continuousMapSqDist`, `BMetric.continuousMapSqDist_le_iff`,
  `BMetric.convergesTo_continuousMapSqDist_iff`, `BMetric.isClosedSet_nonneg_continuousMapSqDist`,
  `BMetric.isComplete_nonneg_continuousMapSqDist`.

## References

* Faouzi Haddouchi, *Existence results for a generalized fractional boundary value problem in
  $b$-metric space*, arXiv:2106.00045 (2021) (source licensed under CC BY 4.0).
-/

public section

open Filter Set
open scoped Topology

namespace BMetric

/-! ### Control Functions and $\gamma$-Admissibility -/

section ControlFunctions

/-- A Geraghty comparison function $\psi : \mathbb{R} \to \mathbb{R}$ is strictly increasing and
continuous on $[0, \infty)$, vanishes at $0$, and satisfies $\psi(\tau x) \le \tau \psi(x)$ and
$\psi(\tau x) \le \tau x$ for all $\tau > 1$ and $x \ge 0$. -/
@[expose] def IsGeraghtyPsi (ψ : ℝ → ℝ) : Prop :=
  StrictMonoOn ψ (Ici 0) ∧ ContinuousOn ψ (Ici 0) ∧ ψ 0 = 0 ∧
    ∀ τ > 1, ∀ x ≥ 0, ψ (τ * x) ≤ τ * ψ x ∧ ψ (τ * x) ≤ τ * x

/-- Definitional unfolding of `BMetric.IsGeraghtyPsi`. -/
lemma isGeraghtyPsi_def (ψ : ℝ → ℝ) :
    IsGeraghtyPsi ψ =
      (StrictMonoOn ψ (Ici 0) ∧ ContinuousOn ψ (Ici 0) ∧ ψ 0 = 0 ∧
        ∀ τ > 1, ∀ x ≥ 0, ψ (τ * x) ≤ τ * ψ x ∧ ψ (τ * x) ≤ τ * x) := rfl

/-- Unfolding characterization of `BMetric.IsGeraghtyPsi`. -/
lemma isGeraghtyPsi_iff {ψ : ℝ → ℝ} :
    IsGeraghtyPsi ψ ↔
      StrictMonoOn ψ (Ici 0) ∧ ContinuousOn ψ (Ici 0) ∧ ψ 0 = 0 ∧
        ∀ τ > 1, ∀ x ≥ 0, ψ (τ * x) ≤ τ * ψ x ∧ ψ (τ * x) ≤ τ * x := Iff.rfl

namespace IsGeraghtyPsi

/-- Every `IsGeraghtyPsi` function is strictly increasing on $[0, \infty)$. -/
lemma strictMonoOn {ψ : ℝ → ℝ} (hψ : IsGeraghtyPsi ψ) : StrictMonoOn ψ (Ici 0) := hψ.1

/-- Every `IsGeraghtyPsi` function is monotone on $[0, \infty)$. -/
lemma monotoneOn {ψ : ℝ → ℝ} (hψ : IsGeraghtyPsi ψ) : MonotoneOn ψ (Ici 0) :=
  hψ.1.monotoneOn

/-- Every `IsGeraghtyPsi` function is continuous on $[0, \infty)$. -/
lemma continuousOn {ψ : ℝ → ℝ} (hψ : IsGeraghtyPsi ψ) : ContinuousOn ψ (Ici 0) := hψ.2.1

/-- Every `IsGeraghtyPsi` function vanishes at $0$. -/
lemma map_zero {ψ : ℝ → ℝ} (hψ : IsGeraghtyPsi ψ) : ψ 0 = 0 := hψ.2.2.1

/-- An `IsGeraghtyPsi` function takes nonnegative values on $[0, \infty)$. -/
lemma nonneg {ψ : ℝ → ℝ} (hψ : IsGeraghtyPsi ψ) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ ψ x := by
  simpa only [hψ.map_zero] using hψ.monotoneOn (mem_Ici.mpr le_rfl) (mem_Ici.mpr hx) hx

/-- An `IsGeraghtyPsi` function takes strictly positive values on $(0, \infty)$. -/
lemma pos {ψ : ℝ → ℝ} (hψ : IsGeraghtyPsi ψ) {x : ℝ} (hx : 0 < x) : 0 < ψ x := by
  simpa only [hψ.map_zero] using hψ.strictMonoOn (mem_Ici.mpr le_rfl) (mem_Ici.mpr hx.le) hx

/-- For $x \ge 0$, an `IsGeraghtyPsi` function satisfies $\psi(x) = 0 \iff x = 0$. -/
lemma eq_zero_iff {ψ : ℝ → ℝ} (hψ : IsGeraghtyPsi ψ) {x : ℝ} (hx : 0 ≤ x) :
    ψ x = 0 ↔ x = 0 := by
  constructor
  · intro h0
    by_contra hne
    exact (hψ.pos (lt_of_le_of_ne hx (Ne.symm hne))).ne' h0
  · rintro rfl
    exact hψ.map_zero

/-- On $[0, \infty)$, an `IsGeraghtyPsi` function reflects non-strict inequalities:
$\psi(x) \le \psi(y) \iff x \le y$. -/
lemma le_iff_le {ψ : ℝ → ℝ} (hψ : IsGeraghtyPsi ψ) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ψ x ≤ ψ y ↔ x ≤ y :=
  hψ.strictMonoOn.le_iff_le (mem_Ici.mpr hx) (mem_Ici.mpr hy)

/-- On $[0, \infty)$, an `IsGeraghtyPsi` function reflects strict inequalities:
$\psi(x) < \psi(y) \iff x < y$. -/
lemma lt_iff_lt {ψ : ℝ → ℝ} (hψ : IsGeraghtyPsi ψ) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ψ x < ψ y ↔ x < y :=
  hψ.strictMonoOn.lt_iff_lt (mem_Ici.mpr hx) (mem_Ici.mpr hy)

/-- Cross-multiplied ratio inequality for `IsGeraghtyPsi`: if $0 < y \le x$, then
$y\,\psi(x) \le x\,\psi(y)$. -/
theorem mul_le_mul {ψ : ℝ → ℝ} (hψ : IsGeraghtyPsi ψ) {x y : ℝ} (hy : 0 < y) (hyx : y ≤ x) :
    y * ψ x ≤ x * ψ y := by
  rcases hyx.eq_or_lt with rfl | hlt
  · exact le_rfl
  · have hτ : 1 < x / y := (one_lt_div hy).mpr hlt
    have hsub : ψ ((x / y) * y) ≤ (x / y) * ψ y := (hψ.2.2.2 (x / y) hτ y hy.le).1
    rw [div_mul_cancel₀ x hy.ne'] at hsub
    have hmul : y * ψ x ≤ y * ((x / y) * ψ y) := mul_le_mul_of_nonneg_left hsub hy.le
    have heq : y * ((x / y) * ψ y) = x * ψ y := by
      have hy0 : y ≠ 0 := hy.ne'
      field_simp [hy0]
    exact hmul.trans_eq heq

/-- Ratio comparison inequality for `IsGeraghtyPsi`: if $0 < y \le x$, then
$y / x \le \psi(y) / \psi(x)$. -/
theorem div_le_div {ψ : ℝ → ℝ} (hψ : IsGeraghtyPsi ψ) {x y : ℝ} (hy : 0 < y) (hyx : y ≤ x) :
    y / x ≤ ψ y / ψ x := by
  have hx : 0 < x := hy.trans_le hyx
  have hψx : 0 < ψ x := hψ.pos hx
  rw [div_le_div_iff₀ hx hψx]
  have hmul := hψ.mul_le_mul hy hyx
  linarith

end IsGeraghtyPsi

/-- The identity map on $\mathbb{R}$ satisfies `BMetric.IsGeraghtyPsi`. -/
theorem isGeraghtyPsi_id : IsGeraghtyPsi id := by
  refine isGeraghtyPsi_iff.mpr ⟨strictMonoOn_id, continuousOn_id, rfl, fun τ _ x _ ↦ ?_⟩
  exact ⟨le_rfl, le_rfl⟩

/-- The bounded rational comparison function $\psi(t) = t / (1 + t)$ satisfies
`BMetric.IsGeraghtyPsi`. -/
theorem isGeraghtyPsi_div_one_add : IsGeraghtyPsi (fun t : ℝ ↦ t / (1 + t)) := by
  refine isGeraghtyPsi_iff.mpr ⟨?_, ?_, by norm_num, fun τ hτ x hx ↦ ?_⟩
  · intro a ha b hb hab
    have ha0 : 0 ≤ a := ha
    have hb0 : 0 ≤ b := hb
    have ha1 : 0 < 1 + a := by linarith
    have hb1 : 0 < 1 + b := by linarith
    rw [div_lt_div_iff₀ ha1 hb1]
    nlinarith
  · refine continuousOn_id.div (continuousOn_const.add continuousOn_id) fun x hx ↦ ?_
    have hx0 : 0 ≤ x := hx
    linarith
  · have h1 : 0 < 1 + τ * x := by nlinarith
    have h2 : 0 < 1 + x := by linarith
    have hle1 : τ * x / (1 + τ * x) ≤ τ * (x / (1 + x)) := by
      have hmul : τ * x / (1 + τ * x) ≤ τ * x / (1 + x) := by
        rw [div_le_div_iff₀ h1 h2]
        have hstep : 1 + x ≤ 1 + τ * x := by nlinarith
        exact mul_le_mul_of_nonneg_left hstep (mul_nonneg (by linarith) hx)
      exact hmul.trans_eq (by ring)
    have hle2 : τ * x / (1 + τ * x) ≤ τ * x := by
      exact div_le_self (by nlinarith) (by nlinarith)
    exact ⟨hle1, hle2⟩

/-- Negative witness: the identically zero function fails `BMetric.IsGeraghtyPsi`. -/
theorem not_isGeraghtyPsi_const_zero : ¬ IsGeraghtyPsi (fun _ : ℝ ↦ (0 : ℝ)) := by
  intro hψ
  have hlt := hψ.strictMonoOn (mem_Ici.mpr le_rfl) (mem_Ici.mpr zero_le_one) zero_lt_one
  exact lt_irrefl (0 : ℝ) hlt

/-- A Geraghty weight function $\theta : \mathbb{R} \to \mathbb{R}$ at $b$-metric constant $r$ is
monotone on $[0, \infty)$ and maps $[0, \infty)$ into $[0, 1 / r^2)$. -/
@[expose] def IsGeraghtyTheta (r : ℝ) (θ : ℝ → ℝ) : Prop :=
  MonotoneOn θ (Ici 0) ∧ ∀ t ≥ 0, 0 ≤ θ t ∧ θ t < 1 / r ^ 2

/-- Definitional unfolding of `BMetric.IsGeraghtyTheta`. -/
lemma isGeraghtyTheta_def (r : ℝ) (θ : ℝ → ℝ) :
    IsGeraghtyTheta r θ =
      (MonotoneOn θ (Ici 0) ∧ ∀ t ≥ 0, 0 ≤ θ t ∧ θ t < 1 / r ^ 2) := rfl

/-- Unfolding characterization of `BMetric.IsGeraghtyTheta`. -/
lemma isGeraghtyTheta_iff {r : ℝ} {θ : ℝ → ℝ} :
    IsGeraghtyTheta r θ ↔
      MonotoneOn θ (Ici 0) ∧ ∀ t ≥ 0, 0 ≤ θ t ∧ θ t < 1 / r ^ 2 := Iff.rfl

namespace IsGeraghtyTheta

/-- Every `IsGeraghtyTheta` function is monotone on $[0, \infty)$. -/
lemma monotoneOn {r : ℝ} {θ : ℝ → ℝ} (hθ : IsGeraghtyTheta r θ) : MonotoneOn θ (Ici 0) :=
  hθ.1

/-- An `IsGeraghtyTheta` function is nonnegative on $[0, \infty)$. -/
lemma nonneg {r : ℝ} {θ : ℝ → ℝ} (hθ : IsGeraghtyTheta r θ) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ θ t :=
  (hθ.2 t ht).1

/-- An `IsGeraghtyTheta` function satisfies $\theta(t) < 1 / r^2$ for all $t \ge 0$. -/
lemma lt_inv_sq {r : ℝ} {θ : ℝ → ℝ} (hθ : IsGeraghtyTheta r θ) {t : ℝ} (ht : 0 ≤ t) :
    θ t < 1 / r ^ 2 :=
  (hθ.2 t ht).2

/-- When $1 \le r$, every `IsGeraghtyTheta` function satisfies $\theta(t) < 1$ for all
$t \ge 0$. -/
lemma lt_one {r : ℝ} {θ : ℝ → ℝ} (hθ : IsGeraghtyTheta r θ) (hr : 1 ≤ r) {t : ℝ}
    (ht : 0 ≤ t) : θ t < 1 := by
  have hr2 : 1 ≤ r ^ 2 := by nlinarith
  have hinv : 1 / r ^ 2 ≤ 1 := div_le_one_of_le₀ hr2 (sq_nonneg r)
  exact (hθ.lt_inv_sq ht).trans_le hinv

end IsGeraghtyTheta

/-- Positive witness at $r = 2$: the rational function $t \mapsto \frac{1 + t^2}{6 + 4 t^2}$
satisfies `BMetric.IsGeraghtyTheta 2`. -/
theorem isGeraghtyTheta_rat_two :
    IsGeraghtyTheta 2 (fun t : ℝ ↦ (1 + t ^ 2) / (6 + 4 * t ^ 2)) := by
  refine isGeraghtyTheta_iff.mpr ⟨?_, fun t _ ↦ ?_⟩
  · intro s hs t ht hst
    have hs0 : 0 ≤ s := hs
    have hden_s : 0 < 6 + 4 * s ^ 2 := by positivity
    have hden_t : 0 < 6 + 4 * t ^ 2 := by positivity
    rw [div_le_div_iff₀ hden_s hden_t]
    have hsq : s ^ 2 ≤ t ^ 2 := by nlinarith
    nlinarith
  · have hden : 0 < 6 + 4 * t ^ 2 := by positivity
    refine ⟨by positivity, ?_⟩
    rw [div_lt_div_iff₀ hden (by norm_num : (0 : ℝ) < 2 ^ 2)]
    linarith

/-- Negative witness: for every $r \in \mathbb{R}$, the constant function $t \mapsto 1 / r^2$ fails
`BMetric.IsGeraghtyTheta r`. -/
theorem not_isGeraghtyTheta_const_inv_sq (r : ℝ) :
    ¬ IsGeraghtyTheta r (fun _ : ℝ ↦ 1 / r ^ 2) := by
  intro hθ
  exact lt_irrefl (1 / r ^ 2) (hθ.lt_inv_sq le_rfl)

/-- A self-mapping $A : X \to X$ is *$\gamma$-admissible* with respect to $\gamma : X \times X \to
\mathbb{R}$ if $1 \le \gamma(x, y)$ implies $1 \le \gamma(A(x), A(y))$ for all $x, y \in X$. -/
@[expose] def IsGammaAdmissible {X : Type*} (γ : X → X → ℝ) (A : X → X) : Prop :=
  ∀ x y, 1 ≤ γ x y → 1 ≤ γ (A x) (A y)

/-- Definitional unfolding of `BMetric.IsGammaAdmissible`. -/
lemma isGammaAdmissible_def {X : Type*} (γ : X → X → ℝ) (A : X → X) :
    IsGammaAdmissible γ A = (∀ x y, 1 ≤ γ x y → 1 ≤ γ (A x) (A y)) := rfl

/-- Unfolding characterization of `BMetric.IsGammaAdmissible`. -/
lemma isGammaAdmissible_iff {X : Type*} {γ : X → X → ℝ} {A : X → X} :
    IsGammaAdmissible γ A ↔ ∀ x y, 1 ≤ γ x y → 1 ≤ γ (A x) (A y) := Iff.rfl

/-- Iterates preserve $\gamma$-admissibility: if $A$ is $\gamma$-admissible and
$1 \le \gamma(x, y)$, then $1 \le \gamma(A^n(x), A^n(y))$ for every $n \in \mathbb{N}$. -/
lemma IsGammaAdmissible.iterate {X : Type*} {γ : X → X → ℝ} {A : X → X}
    (hadm : IsGammaAdmissible γ A) {x y : X} (hxy : 1 ≤ γ x y) :
    ∀ n : ℕ, 1 ≤ γ (A^[n] x) (A^[n] y)
  | 0 => hxy
  | n + 1 => by
      simpa only [Function.iterate_succ_apply'] using
        hadm (A^[n] x) (A^[n] y) (hadm.iterate hxy n)

/-- Along any Picard orbit starting from $x_0$ with $1 \le \gamma(x_0, A(x_0))$, a
$\gamma$-admissible map satisfies $1 \le \gamma(A^n(x_0), A^{n+1}(x_0))$ for all $n \in \mathbb{N}$.
-/
lemma IsGammaAdmissible.iterate_succ {X : Type*} {γ : X → X → ℝ} {A : X → X}
    (hadm : IsGammaAdmissible γ A) {x₀ : X} (hx₀ : 1 ≤ γ x₀ (A x₀)) (n : ℕ) :
    1 ≤ γ (A^[n] x₀) (A^[n + 1] x₀) := by
  simpa only [Function.iterate_succ_apply] using hadm.iterate hx₀ n

/-- A self-mapping $A : X \to X$ is a *generalized $\gamma$-$\psi$-Geraghty contraction* on
$(X, d)$ at $b$-metric constant $r$ with control functions $(\psi, \theta)$ if `IsGeraghtyPsi ψ`,
`IsGeraghtyTheta r θ`, and
$\gamma(x, y)\,\psi\bigl(r^3 d(A(x), A(y))\bigr) \le \theta\bigl(\psi(d(x, y))\bigr)\,\psi(d(x, y))$
for all $x, y \in X$. -/
@[expose] def IsGenGammaPsiGeraghty {X : Type*} (r : ℝ) (d : X → X → ℝ) (γ : X → X → ℝ)
    (ψ θ : ℝ → ℝ) (A : X → X) : Prop :=
  IsGeraghtyPsi ψ ∧ IsGeraghtyTheta r θ ∧
    ∀ x y, γ x y * ψ (r ^ 3 * d (A x) (A y)) ≤ θ (ψ (d x y)) * ψ (d x y)

/-- Definitional unfolding of `BMetric.IsGenGammaPsiGeraghty`. -/
lemma isGenGammaPsiGeraghty_def {X : Type*} (r : ℝ) (d : X → X → ℝ) (γ : X → X → ℝ)
    (ψ θ : ℝ → ℝ) (A : X → X) :
    IsGenGammaPsiGeraghty r d γ ψ θ A =
      (IsGeraghtyPsi ψ ∧ IsGeraghtyTheta r θ ∧
        ∀ x y, γ x y * ψ (r ^ 3 * d (A x) (A y)) ≤ θ (ψ (d x y)) * ψ (d x y)) := rfl

/-- Unfolding characterization of `BMetric.IsGenGammaPsiGeraghty`. -/
lemma isGenGammaPsiGeraghty_iff {X : Type*} {r : ℝ} {d : X → X → ℝ} {γ : X → X → ℝ}
    {ψ θ : ℝ → ℝ} {A : X → X} :
    IsGenGammaPsiGeraghty r d γ ψ θ A ↔
      IsGeraghtyPsi ψ ∧ IsGeraghtyTheta r θ ∧
        ∀ x y, γ x y * ψ (r ^ 3 * d (A x) (A y)) ≤ θ (ψ (d x y)) * ψ (d x y) := Iff.rfl

/-- Projection to `IsGeraghtyPsi` from `BMetric.IsGenGammaPsiGeraghty`. -/
lemma IsGenGammaPsiGeraghty.isGeraghtyPsi {X : Type*} {r : ℝ} {d : X → X → ℝ} {γ : X → X → ℝ}
    {ψ θ : ℝ → ℝ} {A : X → X} (hA : IsGenGammaPsiGeraghty r d γ ψ θ A) :
    IsGeraghtyPsi ψ := hA.1

/-- Projection to `IsGeraghtyTheta` from `BMetric.IsGenGammaPsiGeraghty`. -/
lemma IsGenGammaPsiGeraghty.isGeraghtyTheta {X : Type*} {r : ℝ} {d : X → X → ℝ} {γ : X → X → ℝ}
    {ψ θ : ℝ → ℝ} {A : X → X} (hA : IsGenGammaPsiGeraghty r d γ ψ θ A) :
    IsGeraghtyTheta r θ := hA.2.1

/-- The generalized $\gamma$-$\psi$-Geraghty contraction inequality at $(x, y)$. -/
lemma IsGenGammaPsiGeraghty.contraction_ineq {X : Type*} {r : ℝ} {d : X → X → ℝ} {γ : X → X → ℝ}
    {ψ θ : ℝ → ℝ} {A : X → X} (hA : IsGenGammaPsiGeraghty r d γ ψ θ A) (x y : X) :
    γ x y * ψ (r ^ 3 * d (A x) (A y)) ≤ θ (ψ (d x y)) * ψ (d x y) := hA.2.2 x y

end ControlFunctions

/-! ### Generalized $\gamma$-$\psi$-Geraghty Fixed-Point Theorem -/

section FixedPointTheorem

/-- Afshari–Aydi–Karapınar fixed-point theorem: every $\gamma$-admissible generalized
$\gamma$-$\psi$-Geraghty contraction on a complete $b$-metric space admitting a starting point
$x_0$ with $1 \le \gamma(x_0, A(x_0))$ and satisfying $\gamma$-limit preservation along
admissible convergent sequences possesses a fixed point. -/
theorem exists_fixedPt_of_isGenGammaPsiGeraghty {X : Type*} {r : ℝ} {d : X → X → ℝ}
    {γ : X → X → ℝ} {ψ θ : ℝ → ℝ} {A : X → X} (hd : IsBMetric r d) (hc : IsComplete d)
    (hA : IsGenGammaPsiGeraghty r d γ ψ θ A) (hadm : IsGammaAdmissible γ A)
    (hx₀ : ∃ x₀, 1 ≤ γ x₀ (A x₀))
    (hlim : ∀ (x : ℕ → X) (l : X), ConvergesTo d x l →
      (∀ n, 1 ≤ γ (x n) (x (n + 1))) → ∀ n, 1 ≤ γ (x n) l) :
    ∃ x : X, Function.IsFixedPt A x := by
  rcases hx₀ with ⟨x₀, hx₀⟩
  let x : ℕ → X := fun n ↦ A^[n] x₀
  have hγ : ∀ n : ℕ, 1 ≤ γ (x n) (x (n + 1)) := hadm.iterate_succ hx₀
  by_cases heq : ∃ n : ℕ, x n = x (n + 1)
  · rcases heq with ⟨n, hn⟩
    refine ⟨x n, ?_⟩
    change A (A^[n] x₀) = A^[n] x₀
    simpa only [x, Function.iterate_succ_apply'] using hn.symm
  · push Not at heq
    have hd_pos : ∀ n : ℕ, 0 < d (x n) (x (n + 1)) := fun n ↦ hd.pos_of_ne (heq n)
    have hψ : IsGeraghtyPsi ψ := hA.isGeraghtyPsi
    have hθ : IsGeraghtyTheta r θ := hA.isGeraghtyTheta
    have hr1 : 1 ≤ r := hd.one_le
    have hr3_ge : 1 ≤ r ^ 3 := one_le_pow₀ hr1
    have hr3_pos : 0 < r ^ 3 := pow_pos hd.pos 3
    have hstep_lt : ∀ n : ℕ, r ^ 3 * d (x (n + 1)) (x (n + 2)) < d (x n) (x (n + 1)) := by
      intro n
      have hdn_pos : 0 < d (x n) (x (n + 1)) := hd_pos n
      have hdn1_nn : 0 ≤ r ^ 3 * d (x (n + 1)) (x (n + 2)) :=
        mul_nonneg hr3_pos.le (hd.nonneg _ _)
      have hψ_nn : 0 ≤ ψ (r ^ 3 * d (x (n + 1)) (x (n + 2))) := hψ.nonneg hdn1_nn
      have hineq : γ (x n) (x (n + 1)) * ψ (r ^ 3 * d (x (n + 1)) (x (n + 2))) ≤
          θ (ψ (d (x n) (x (n + 1)))) * ψ (d (x n) (x (n + 1))) := by
        simpa only [x, Function.iterate_succ_apply'] using hA.contraction_ineq (x n) (x (n + 1))
      have hle_mul : ψ (r ^ 3 * d (x (n + 1)) (x (n + 2))) ≤
          γ (x n) (x (n + 1)) * ψ (r ^ 3 * d (x (n + 1)) (x (n + 2))) :=
        le_mul_of_one_le_left hψ_nn (hγ n)
      have hθ_lt : θ (ψ (d (x n) (x (n + 1)))) < 1 :=
        hθ.lt_one hr1 (hψ.nonneg hdn_pos.le)
      have hψdn_pos : 0 < ψ (d (x n) (x (n + 1))) := hψ.pos hdn_pos
      have hlt_rhs : θ (ψ (d (x n) (x (n + 1)))) * ψ (d (x n) (x (n + 1))) <
          ψ (d (x n) (x (n + 1))) := by
        simpa only [one_mul] using mul_lt_mul_of_pos_right hθ_lt hψdn_pos
      have hψ_lt : ψ (r ^ 3 * d (x (n + 1)) (x (n + 2))) < ψ (d (x n) (x (n + 1))) :=
        (hle_mul.trans hineq).trans_lt hlt_rhs
      exact (hψ.lt_iff_lt hdn1_nn hdn_pos.le).mp hψ_lt
    have hstep_le : ∀ n : ℕ, d (x (n + 1)) (x (n + 2)) ≤ d (x n) (x (n + 1)) := by
      intro n
      have hle1 : d (x (n + 1)) (x (n + 2)) ≤ r ^ 3 * d (x (n + 1)) (x (n + 2)) :=
        le_mul_of_one_le_left (hd.nonneg _ _) hr3_ge
      exact hle1.trans (hstep_lt n).le
    have hle_zero : ∀ n : ℕ, d (x n) (x (n + 1)) ≤ d (x 0) (x 1) := by
      intro n
      induction n with
      | zero => exact le_rfl
      | succ n ih => exact (hstep_le n).trans ih
    let ρ : ℝ := θ (ψ (d (x 0) (x 1))) / r ^ 3
    have hρ0 : 0 ≤ ρ :=
      div_nonneg (hθ.nonneg (hψ.nonneg (hd.nonneg _ _))) hr3_pos.le
    have hρ1 : ρ < 1 := by
      rw [div_lt_one hr3_pos]
      exact (hθ.lt_one hr1 (hψ.nonneg (hd.nonneg _ _))).trans_le hr3_ge
    have hratio : ∀ n : ℕ, d (x (n + 2)) (x (n + 1)) ≤ ρ * d (x (n + 1)) (x n) := by
      intro n
      have hy_pos : 0 < r ^ 3 * d (x (n + 1)) (x (n + 2)) := mul_pos hr3_pos (hd_pos (n + 1))
      have hz_pos : 0 < d (x n) (x (n + 1)) := hd_pos n
      have hyz : r ^ 3 * d (x (n + 1)) (x (n + 2)) ≤ d (x n) (x (n + 1)) := (hstep_lt n).le
      have hdiv : (r ^ 3 * d (x (n + 1)) (x (n + 2))) / d (x n) (x (n + 1)) ≤
          ψ (r ^ 3 * d (x (n + 1)) (x (n + 2))) / ψ (d (x n) (x (n + 1))) :=
        hψ.div_le_div hy_pos hyz
      have hineq : γ (x n) (x (n + 1)) * ψ (r ^ 3 * d (x (n + 1)) (x (n + 2))) ≤
          θ (ψ (d (x n) (x (n + 1)))) * ψ (d (x n) (x (n + 1))) := by
        simpa only [x, Function.iterate_succ_apply'] using hA.contraction_ineq (x n) (x (n + 1))
      have hψ_nn : 0 ≤ ψ (r ^ 3 * d (x (n + 1)) (x (n + 2))) := hψ.nonneg hy_pos.le
      have hle_mul : ψ (r ^ 3 * d (x (n + 1)) (x (n + 2))) ≤
          θ (ψ (d (x n) (x (n + 1)))) * ψ (d (x n) (x (n + 1))) :=
        (le_mul_of_one_le_left hψ_nn (hγ n)).trans hineq
      have hψz_pos : 0 < ψ (d (x n) (x (n + 1))) := hψ.pos hz_pos
      have hdiv_θ : ψ (r ^ 3 * d (x (n + 1)) (x (n + 2))) / ψ (d (x n) (x (n + 1))) ≤
          θ (ψ (d (x n) (x (n + 1)))) := by
        rw [div_le_iff₀ hψz_pos]
        exact hle_mul
      have hψ_mono : ψ (d (x n) (x (n + 1))) ≤ ψ (d (x 0) (x 1)) :=
        hψ.monotoneOn (mem_Ici.mpr hz_pos.le) (mem_Ici.mpr (hd.nonneg _ _)) (hle_zero n)
      have hθ_mono : θ (ψ (d (x n) (x (n + 1)))) ≤ θ (ψ (d (x 0) (x 1))) :=
        hθ.monotoneOn (mem_Ici.mpr hψz_pos.le) (mem_Ici.mpr (hψ.nonneg (hd.nonneg _ _))) hψ_mono
      have hle_θ0 : (r ^ 3 * d (x (n + 1)) (x (n + 2))) / d (x n) (x (n + 1)) ≤
          θ (ψ (d (x 0) (x 1))) := (hdiv.trans hdiv_θ).trans hθ_mono
      have hmul_z : r ^ 3 * d (x (n + 1)) (x (n + 2)) ≤
          θ (ψ (d (x 0) (x 1))) * d (x n) (x (n + 1)) := (div_le_iff₀ hz_pos).mp hle_θ0
      have hdiv_r3 : d (x (n + 1)) (x (n + 2)) ≤ ρ * d (x n) (x (n + 1)) := by
        dsimp only [ρ]
        rw [div_mul_eq_mul_div, le_div_iff₀ hr3_pos]
        linarith
      rw [hd.symm (x (n + 2)) (x (n + 1)), hd.symm (x (n + 1)) (x n)]
      exact hdiv_r3
    have hcauchy : IsCauchySeq d x := hd.isCauchySeq_of_ratio_lt_one hρ0 hρ1 hratio
    rcases (isComplete_iff.mp hc) x hcauchy with ⟨l, hl⟩
    have hγl : ∀ n : ℕ, 1 ≤ γ (x n) l := hlim x l hl hγ
    have hstep_l : ∀ n : ℕ, d (x (n + 1)) (A l) ≤ d (x n) l := by
      intro n
      have hdn_nn : 0 ≤ d (x n) l := hd.nonneg _ _
      have hdn1_nn : 0 ≤ r ^ 3 * d (x (n + 1)) (A l) := mul_nonneg hr3_pos.le (hd.nonneg _ _)
      have hψ_nn : 0 ≤ ψ (r ^ 3 * d (x (n + 1)) (A l)) := hψ.nonneg hdn1_nn
      have hineq : γ (x n) l * ψ (r ^ 3 * d (x (n + 1)) (A l)) ≤
          θ (ψ (d (x n) l)) * ψ (d (x n) l) := by
        simpa only [x, Function.iterate_succ_apply'] using hA.contraction_ineq (x n) l
      have hle_mul : ψ (r ^ 3 * d (x (n + 1)) (A l)) ≤
          γ (x n) l * ψ (r ^ 3 * d (x (n + 1)) (A l)) :=
        le_mul_of_one_le_left hψ_nn (hγl n)
      have hθ_lt : θ (ψ (d (x n) l)) < 1 := hθ.lt_one hr1 (hψ.nonneg hdn_nn)
      have hψ_rhs : θ (ψ (d (x n) l)) * ψ (d (x n) l) ≤ ψ (d (x n) l) := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hθ_lt.le (hψ.nonneg hdn_nn)
      have hr3_le : r ^ 3 * d (x (n + 1)) (A l) ≤ d (x n) l :=
        (hψ.le_iff_le hdn1_nn hdn_nn).mp ((hle_mul.trans hineq).trans hψ_rhs)
      exact (le_mul_of_one_le_left (hd.nonneg _ _) hr3_ge).trans hr3_le
    have hbound : ∀ n : ℕ, d l (A l) ≤ r * (d (x (n + 1)) l + d (x n) l) := by
      intro n
      have htri : d l (A l) ≤ r * (d l (x (n + 1)) + d (x (n + 1)) (A l)) :=
        hd.triangle l (A l) (x (n + 1))
      rw [hd.symm l (x (n + 1))] at htri
      exact htri.trans (mul_le_mul_of_nonneg_left (add_le_add_right (hstep_l n) _) hd.s_nonneg)
    have ht0 : Tendsto (fun n ↦ d (x n) l) atTop (nhds 0) := convergesTo_iff.mp hl
    have ht1 : Tendsto (fun n ↦ d (x (n + 1)) l) atTop (nhds 0) :=
      convergesTo_iff.mp (hl.shift 1)
    have hlim_rhs : Tendsto (fun n ↦ r * (d (x (n + 1)) l + d (x n) l)) atTop (nhds 0) := by
      simpa using tendsto_const_nhds.mul (ht1.add ht0)
    have hzero : d l (A l) = 0 :=
      le_antisymm (ge_of_tendsto hlim_rhs (Eventually.of_forall hbound)) (hd.nonneg l (A l))
    exact ⟨l, (hd.eq_zero_iff.mp hzero).symm⟩

/-! ### Nonlinear and Sharpness Witnesses -/

/-- Positive nonlinear witness on $(\mathbb{R}, \mathrm{sqDist})$ ($r = 2$): with the indicator
weight $\gamma = \mathbf{1}_{[0, 1] \times [0, 1]}$, nonlinear Geraghty control
$\psi(t) = t / (1 + t)$, rational $\theta(t) = (1 + t^2) / (6 + 4 t^2)$, and nonlinear self-map
$A(x) = x^2 / 32 + 1 / 4$ (which is not linear and not a global contraction on $\mathbb{R}$), all
hypotheses of `BMetric.exists_fixedPt_of_isGenGammaPsiGeraghty` hold and $A$ admits a fixed point
in $\mathbb{R}$. -/
theorem isGenGammaPsiGeraghty_sqDist_nonlinear :
    ∃ (γ : ℝ → ℝ → ℝ) (ψ : ℝ → ℝ) (A : ℝ → ℝ),
      (¬ ∃ c : ℝ, A = fun x ↦ c * x) ∧
      (∃ x y, 1 < sqDist (A x) (A y) / sqDist x y) ∧
      IsGenGammaPsiGeraghty 2 sqDist γ ψ
        (fun t : ℝ ↦ (1 + t ^ 2) / (6 + 4 * t ^ 2)) A ∧
      IsGammaAdmissible γ A ∧
      (∃ x₀, 1 ≤ γ x₀ (A x₀)) ∧
      (∀ (x : ℕ → ℝ) (l : ℝ), ConvergesTo sqDist x l →
        (∀ n, 1 ≤ γ (x n) (x (n + 1))) → ∀ n, 1 ≤ γ (x n) l) ∧
      ∃ x : ℝ, Function.IsFixedPt A x := by
  classical
  let γ : ℝ → ℝ → ℝ := fun x y ↦ if x ∈ Icc (0 : ℝ) 1 ∧ y ∈ Icc (0 : ℝ) 1 then 1 else 0
  let ψ : ℝ → ℝ := fun t ↦ t / (1 + t)
  let θ : ℝ → ℝ := fun t ↦ (1 + t ^ 2) / (6 + 4 * t ^ 2)
  let A : ℝ → ℝ := fun x ↦ x ^ 2 / 32 + 1 / 4
  have hA_mem : ∀ x ∈ Icc (0 : ℝ) 1, A x ∈ Icc (0 : ℝ) 1 := by
    intro x ⟨hx0, hx1⟩
    have hsq0 : 0 ≤ x ^ 2 := sq_nonneg x
    have hsq1 : x ^ 2 ≤ 1 := by nlinarith
    exact ⟨by dsimp only [A]; linarith, by dsimp only [A]; linarith⟩
  have hnonlin : ¬ ∃ c : ℝ, A = fun x ↦ c * x := by
    rintro ⟨c, hc⟩
    have h0 := congrFun hc 0
    norm_num [A] at h0
  have hnoncontr : ∃ x y, 1 < sqDist (A x) (A y) / sqDist x y := by
    refine ⟨0, 100, ?_⟩
    norm_num [A, sqDist_apply]
  have hA_contr : IsGenGammaPsiGeraghty 2 sqDist γ ψ θ A := by
    refine isGenGammaPsiGeraghty_iff.mpr ⟨isGeraghtyPsi_div_one_add, isGeraghtyTheta_rat_two, ?_⟩
    intro x y
    by_cases hxy : x ∈ Icc (0 : ℝ) 1 ∧ y ∈ Icc (0 : ℝ) 1
    · have hγ_xy : γ x y = 1 := ite_eq_left_iff.mpr (fun h ↦ (h hxy).elim)
      rw [hγ_xy, one_mul]
      rcases hxy with ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩
      have hsub_sq : sqDist (A x) (A y) ≤ (1 / 256) * sqDist x y := by
        simp only [sqDist_apply, A]
        have hdiff : x ^ 2 / 32 + 1 / 4 - (y ^ 2 / 32 + 1 / 4) =
            (x + y) / 32 * (x - y) := by ring
        rw [hdiff, mul_pow]
        have hxy2 : ((x + y) / 32) ^ 2 ≤ (1 / 16 : ℝ) ^ 2 := by
          have hs0 : 0 ≤ (x + y) / 32 := by linarith
          have hs1 : (x + y) / 32 ≤ 1 / 16 := by linarith
          nlinarith
        have heq : (1 / 16 : ℝ) ^ 2 * (x - y) ^ 2 = 1 / 256 * (x - y) ^ 2 := by norm_num
        exact (mul_le_mul_of_nonneg_right hxy2 (sq_nonneg (x - y))).trans_eq heq
      have ht_nn : 0 ≤ sqDist x y := isBMetric_two_sqDist.nonneg x y
      have ht_le1 : sqDist x y ≤ 1 := by
        simp only [sqDist_apply]
        nlinarith
      have h8_le : (2 : ℝ) ^ 3 * sqDist (A x) (A y) ≤ (1 / 32) * sqDist x y := by linarith
      have hψ_mono : ψ ((2 : ℝ) ^ 3 * sqDist (A x) (A y)) ≤ ψ ((1 / 32) * sqDist x y) := by
        refine isGeraghtyPsi_div_one_add.monotoneOn
          (mem_Ici.mpr (mul_nonneg (by norm_num) (isBMetric_two_sqDist.nonneg _ _)))
          (mem_Ici.mpr (mul_nonneg (by norm_num) ht_nn)) h8_le
      have hψ_bd : ψ ((1 / 32) * sqDist x y) ≤ (1 / 6) * ψ (sqDist x y) := by
        dsimp only [ψ]
        have hden1 : 0 < 1 + (1 / 32) * sqDist x y := by linarith
        have hden2 : 0 < 1 + sqDist x y := by linarith
        have heq : (1 / 6 : ℝ) * (sqDist x y / (1 + sqDist x y)) =
            sqDist x y / (6 * (1 + sqDist x y)) := by
          field_simp
        rw [heq, div_le_div_iff₀ hden1 (by linarith)]
        nlinarith
      have hθ_ge : (1 / 6 : ℝ) ≤ θ (ψ (sqDist x y)) := by
        dsimp only [θ]
        rw [le_div_iff₀ (by positivity)]
        have hsq : 0 ≤ ψ (sqDist x y) ^ 2 := sq_nonneg _
        linarith
      have hψ_nn : 0 ≤ ψ (sqDist x y) := isGeraghtyPsi_div_one_add.nonneg ht_nn
      exact (hψ_mono.trans hψ_bd).trans (mul_le_mul_of_nonneg_right hθ_ge hψ_nn)
    · have hγ_xy : γ x y = 0 := ite_eq_right_iff.mpr (fun h ↦ (hxy h).elim)
      rw [hγ_xy, zero_mul]
      exact mul_nonneg (isGeraghtyTheta_rat_two.nonneg
        (isGeraghtyPsi_div_one_add.nonneg (isBMetric_two_sqDist.nonneg x y)))
        (isGeraghtyPsi_div_one_add.nonneg (isBMetric_two_sqDist.nonneg x y))
  have hadm : IsGammaAdmissible γ A := by
    intro x y hxy
    have hx_mem : x ∈ Icc (0 : ℝ) 1 ∧ y ∈ Icc (0 : ℝ) 1 := by
      by_contra hno
      have h0 : γ x y = 0 := ite_eq_right_iff.mpr (fun h ↦ (hno h).elim)
      linarith
    exact le_of_eq (ite_eq_left_iff.mpr (fun h ↦
      (h ⟨hA_mem x hx_mem.1, hA_mem y hx_mem.2⟩).elim)).symm
  have hx₀ : ∃ x₀, 1 ≤ γ x₀ (A x₀) := by
    refine ⟨0, ?_⟩
    exact le_of_eq (ite_eq_left_iff.mpr (fun h ↦
      (h ⟨⟨le_rfl, zero_le_one⟩, hA_mem 0 ⟨le_rfl, zero_le_one⟩⟩).elim)).symm
  have hlim : ∀ (x : ℕ → ℝ) (l : ℝ), ConvergesTo sqDist x l →
      (∀ n, 1 ≤ γ (x n) (x (n + 1))) → ∀ n, 1 ≤ γ (x n) l := by
    intro x l hconv hxγ n
    have hx_mem : ∀ k : ℕ, x k ∈ Icc (0 : ℝ) 1 := by
      intro k
      by_contra hk
      have h0 : γ (x k) (x (k + 1)) = 0 := ite_eq_right_iff.mpr (fun h ↦ (hk h.1).elim)
      linarith [hxγ k]
    have hl_mem : l ∈ Icc (0 : ℝ) 1 :=
      (isBMetric_two_sqDist.isClosedSet_iff_seq.mp isClosedSet_Icc_sqDist) x l hx_mem hconv
    exact le_of_eq (ite_eq_left_iff.mpr (fun h ↦ (h ⟨hx_mem n, hl_mem⟩).elim)).symm
  have hfix : ∃ x : ℝ, Function.IsFixedPt A x :=
    exists_fixedPt_of_isGenGammaPsiGeraghty isBMetric_two_sqDist isComplete_sqDist
      hA_contr hadm hx₀ hlim
  exact ⟨γ, ψ, A, hnonlin, hnoncontr, hA_contr, hadm, hx₀, hlim, hfix⟩

/-- Sharpness counterexample on `Bool`: dropping `IsGeraghtyPsi` (taking $\psi = 0$) leaves all
other hypotheses of `BMetric.exists_fixedPt_of_isGenGammaPsiGeraghty` satisfied for `Bool.not` on
`(Bool, discreteDist)`, yet `Bool.not` has no fixed point. -/
theorem exists_no_fixedPt_of_not_isGeraghtyPsi :
    ∃ (d : Bool → Bool → ℝ) (γ : Bool → Bool → ℝ) (ψ θ : ℝ → ℝ) (A : Bool → Bool),
      IsBMetric 1 d ∧ IsComplete d ∧ ¬ IsGeraghtyPsi ψ ∧ IsGeraghtyTheta 1 θ ∧
      (∀ x y, γ x y * ψ (1 ^ 3 * d (A x) (A y)) ≤ θ (ψ (d x y)) * ψ (d x y)) ∧
      IsGammaAdmissible γ A ∧ (∃ x₀, 1 ≤ γ x₀ (A x₀)) ∧
      (∀ (x : ℕ → Bool) (l : Bool), ConvergesTo d x l →
        (∀ n, 1 ≤ γ (x n) (x (n + 1))) → ∀ n, 1 ≤ γ (x n) l) ∧
      ¬ ∃ x : Bool, Function.IsFixedPt A x := by
  let θ : ℝ → ℝ := fun _ ↦ 0
  have hθ : IsGeraghtyTheta 1 θ :=
    isGeraghtyTheta_iff.mpr ⟨fun _ _ _ _ _ ↦ le_rfl, fun _ _ ↦ ⟨le_rfl, by norm_num⟩⟩
  refine ⟨discreteDist, fun _ _ ↦ 1, fun _ ↦ 0, θ, Bool.not, isBMetric_one_discreteDist Bool,
    isComplete_discreteDist Bool, not_isGeraghtyPsi_const_zero, hθ, fun _ _ ↦ by norm_num,
    fun _ _ _ ↦ le_rfl, ⟨false, le_rfl⟩, fun _ _ _ _ _ ↦ le_rfl, ?_⟩
  rintro ⟨b, hb⟩
  cases b <;> cases hb

/-- Sharpness counterexample on `Bool`: relaxing `IsGeraghtyTheta` to allow $\theta = 1 / r^2$
(at $r = 1$, $\theta \equiv 1$, $\psi = \mathrm{id}$) satisfies every other hypothesis of
`BMetric.exists_fixedPt_of_isGenGammaPsiGeraghty` for `Bool.not` on `(Bool, discreteDist)`, yet
`Bool.not` has no fixed point. -/
theorem exists_no_fixedPt_of_not_isGeraghtyTheta :
    ∃ (d : Bool → Bool → ℝ) (γ : Bool → Bool → ℝ) (ψ θ : ℝ → ℝ) (A : Bool → Bool),
      IsBMetric 1 d ∧ IsComplete d ∧ IsGeraghtyPsi ψ ∧ ¬ IsGeraghtyTheta 1 θ ∧
      (∀ x y, γ x y * ψ (1 ^ 3 * d (A x) (A y)) ≤ θ (ψ (d x y)) * ψ (d x y)) ∧
      IsGammaAdmissible γ A ∧ (∃ x₀, 1 ≤ γ x₀ (A x₀)) ∧
      (∀ (x : ℕ → Bool) (l : Bool), ConvergesTo d x l →
        (∀ n, 1 ≤ γ (x n) (x (n + 1))) → ∀ n, 1 ≤ γ (x n) l) ∧
      ¬ ∃ x : Bool, Function.IsFixedPt A x := by
  refine ⟨discreteDist, fun _ _ ↦ 1, id, fun _ ↦ 1, Bool.not, isBMetric_one_discreteDist Bool,
    isComplete_discreteDist Bool, isGeraghtyPsi_id,
    by simpa using not_isGeraghtyTheta_const_inv_sq 1, fun x y ↦ ?_,
    fun _ _ _ ↦ le_rfl, ⟨false, le_rfl⟩, fun _ _ _ _ _ ↦ le_rfl, ?_⟩
  · by_cases hxy : x = y
    · subst hxy; simp
    · have hnot : (!x) ≠ (!y) := by simpa using hxy
      simp [discreteDist_of_ne hxy, discreteDist_of_ne hnot]
  · rintro ⟨b, hb⟩
    cases b <;> cases hb

end FixedPointTheorem

/-! ### Supremum Squared-$b$-Metric on `C(K, ℝ)` -/

section ContinuousMapSqDist

variable {K : Type*} [TopologicalSpace K] [CompactSpace K]

/-- The supremum squared-$b$-metric $d_{\infty}^2(u, v) = (\sup_{t \in K} |u(t) - v(t)|)^2$ on
the space $C(K, \mathbb{R})$ of continuous real-valued functions on a compact space $K$, realized
via `BMetric.rpowDist 2`. -/
@[expose] noncomputable def continuousMapSqDist (u v : C(K, ℝ)) : ℝ :=
  rpowDist 2 u v

/-- Definitional unfolding of `BMetric.continuousMapSqDist`. -/
lemma continuousMapSqDist_def (u v : C(K, ℝ)) :
    continuousMapSqDist u v = rpowDist 2 u v := rfl

/-- Evaluation formula for `BMetric.continuousMapSqDist` in terms of the supremum metric on
$C(K, \mathbb{R})$. -/
@[simp, grind =]
lemma continuousMapSqDist_apply (u v : C(K, ℝ)) :
    continuousMapSqDist u v = dist u v ^ 2 := by
  simp only [continuousMapSqDist_def, rpowDist_apply]
  exact Real.rpow_two (dist u v)

/-- On any compact space $K$, `BMetric.continuousMapSqDist` is a $b$-metric on $C(K, \mathbb{R})$
with constant $s = 2$. -/
theorem isBMetric_two_continuousMapSqDist :
    IsBMetric 2 (continuousMapSqDist : C(K, ℝ) → C(K, ℝ) → ℝ) := by
  have h := isBMetric_rpowDist (X := C(K, ℝ)) (r := 2) (by norm_num)
  have h2 : (2 : ℝ) ^ ((2 : ℝ) - 1) = 2 := by norm_num
  rw [h2] at h
  exact h

/-- On any compact space $K$, $(C(K, \mathbb{R}), \mathrm{continuousMapSqDist})$ is a complete
$b$-metric space. -/
theorem isComplete_continuousMapSqDist :
    IsComplete (continuousMapSqDist : C(K, ℝ) → C(K, ℝ) → ℝ) := by
  have : CompleteSpace C(K, ℝ) :=
    (ContinuousMap.isometryEquivBoundedOfCompact K ℝ).completeSpace_iff.mpr inferInstance
  exact isComplete_rpowDist (X := C(K, ℝ)) (by norm_num)

/-- Pointwise squared difference is bounded above by `BMetric.continuousMapSqDist`. -/
theorem sq_sub_le_continuousMapSqDist (u v : C(K, ℝ)) (t : K) :
    (u t - v t) ^ 2 ≤ continuousMapSqDist u v := by
  rw [continuousMapSqDist_apply]
  have hle : dist (u t) (v t) ≤ dist u v := ContinuousMap.dist_apply_le_dist t
  have hsq : dist (u t) (v t) ^ 2 ≤ dist u v ^ 2 :=
    pow_le_pow_left₀ dist_nonneg hle 2
  simpa only [Real.dist_eq, sq_abs] using hsq

/-- Uniform upper-bound characterization for `BMetric.continuousMapSqDist`: for $M \ge 0$,
$d_{\infty}^2(u, v) \le M$ if and only if $(u(t) - v(t))^2 \le M$ for every $t \in K$. -/
theorem continuousMapSqDist_le_iff {u v : C(K, ℝ)} {M : ℝ} (hM : 0 ≤ M) :
    continuousMapSqDist u v ≤ M ↔ ∀ t : K, (u t - v t) ^ 2 ≤ M := by
  rw [continuousMapSqDist_apply, ← Real.sq_sqrt hM,
    sq_le_sq, abs_of_nonneg dist_nonneg, abs_of_nonneg (Real.sqrt_nonneg M),
    ContinuousMap.dist_le (Real.sqrt_nonneg M)]
  refine forall_congr' fun t ↦ ?_
  rw [Real.dist_eq, ← abs_of_nonneg (Real.sqrt_nonneg M), ← sq_le_sq,
    abs_of_nonneg (Real.sqrt_nonneg M), Real.sq_sqrt hM]

/-- Supremum formula for `BMetric.continuousMapSqDist` over nonempty compact spaces $K$:
$d_{\infty}^2(u, v) = \sup_{t \in K} (u(t) - v(t))^2$. -/
theorem continuousMapSqDist_eq_sSup [Nonempty K] (u v : C(K, ℝ)) :
    continuousMapSqDist u v = sSup ((fun t ↦ (u t - v t) ^ 2) '' univ) := by
  let S : Set ℝ := (fun t : K ↦ (u t - v t) ^ 2) '' univ
  obtain ⟨t₀⟩ := ‹Nonempty K›
  have hSne : S.Nonempty := ⟨(u t₀ - v t₀) ^ 2, t₀, mem_univ t₀, rfl⟩
  have hSbdd : BddAbove S := ⟨continuousMapSqDist u v, by
    rintro _ ⟨t, _, rfl⟩
    exact sq_sub_le_continuousMapSqDist u v t⟩
  have hS_nn : 0 ≤ sSup S :=
    (sq_nonneg (u t₀ - v t₀)).trans (le_csSup hSbdd ⟨t₀, mem_univ t₀, rfl⟩)
  refine le_antisymm ?_ ?_
  · rw [continuousMapSqDist_le_iff hS_nn]
    intro t
    exact le_csSup hSbdd ⟨t, mem_univ t, rfl⟩
  · refine csSup_le hSne ?_
    rintro _ ⟨t, _, rfl⟩
    exact sq_sub_le_continuousMapSqDist u v t

/-- Sequential convergence in $(C(K, \mathbb{R}), \mathrm{continuousMapSqDist})$ agrees with
convergence in the uniform metric topology on $C(K, \mathbb{R})$. -/
theorem convergesTo_continuousMapSqDist_iff {seq : ℕ → C(K, ℝ)} {l : C(K, ℝ)} :
    ConvergesTo continuousMapSqDist seq l ↔ Tendsto seq atTop (nhds l) := by
  rw [convergesTo_iff, tendsto_iff_dist_tendsto_zero (f := seq)]
  simp only [continuousMapSqDist_apply]
  constructor
  · intro h
    have hsqrt : Tendsto (fun n ↦ Real.sqrt (dist (seq n) l ^ 2)) atTop (nhds (Real.sqrt 0)) :=
      (Real.continuous_sqrt.tendsto 0).comp h
    simpa [Real.sqrt_sq dist_nonneg] using hsqrt
  · intro h
    simpa only [zero_pow (by norm_num : 2 ≠ 0)] using h.pow 2

/-- The cone $\{u \in C(K, \mathbb{R}) \mid \forall t \in K,\; 0 \le u(t)\}$ of nonnegative
continuous functions is closed in the $b$-metric space
$(C(K, \mathbb{R}), \mathrm{continuousMapSqDist})$. -/
theorem isClosedSet_nonneg_continuousMapSqDist :
    IsClosedSet continuousMapSqDist {u : C(K, ℝ) | ∀ t, 0 ≤ u t} := by
  rw [isBMetric_two_continuousMapSqDist.isClosedSet_iff_seq]
  intro seq l hmem hconv t
  have htend : Tendsto seq atTop (nhds l) := convergesTo_continuousMapSqDist_iff.mp hconv
  have heval : Tendsto (fun n ↦ seq n t) atTop (nhds (l t)) :=
    (continuous_eval_const t).continuousAt.tendsto.comp htend
  exact ge_of_tendsto heval (Eventually.of_forall fun n ↦ hmem n t)

/-- The nonnegative cone $\{u \in C(K, \mathbb{R}) \mid \forall t \in K,\; 0 \le u(t)\}$ equipped
with the restricted supremum squared-$b$-metric is complete. -/
theorem isComplete_nonneg_continuousMapSqDist :
    IsComplete (fun u v : {u : C(K, ℝ) // ∀ t, 0 ≤ u t} ↦ continuousMapSqDist u.val v.val) :=
  isComplete_continuousMapSqDist.subtype isBMetric_two_continuousMapSqDist
    isClosedSet_nonneg_continuousMapSqDist

/-- Function-space application on $C([0, 1], \mathbb{R})$: the nonlinear operator
$(A u)(t) = \frac{u(t)}{16\,(1 + u(t)^2)} + \frac{1}{4}$ on the complete $b$-metric cone of
nonnegative continuous functions on $[0, 1]$ admits a fixed point via
`BMetric.exists_fixedPt_of_isGenGammaPsiGeraghty`. -/
theorem exists_fixedPt_continuousMapSqDist_nonneg :
    ∃ u : {u : C(Set.Icc (0 : ℝ) 1, ℝ) // ∀ t, 0 ≤ u t},
      ∀ t, u.val t = u.val t / (16 * (1 + u.val t ^ 2)) + 1 / 4 := by
  let K := Set.Icc (0 : ℝ) 1
  let d : {u : C(K, ℝ) // ∀ t, 0 ≤ u t} → {u : C(K, ℝ) // ∀ t, 0 ≤ u t} → ℝ :=
    fun u v ↦ continuousMapSqDist u.val v.val
  let γ : {u : C(K, ℝ) // ∀ t, 0 ≤ u t} → {u : C(K, ℝ) // ∀ t, 0 ≤ u t} → ℝ := fun _ _ ↦ 1
  let θ : ℝ → ℝ := fun t ↦ (1 + t ^ 2) / (6 + 4 * t ^ 2)
  let A : {u : C(K, ℝ) // ∀ t, 0 ≤ u t} → {u : C(K, ℝ) // ∀ t, 0 ≤ u t} := fun u ↦
    ⟨⟨fun t ↦ u.val t / (16 * (1 + u.val t ^ 2)) + 1 / 4,
      (u.val.continuous.div (continuous_const.mul (continuous_const.add (u.val.continuous.pow 2)))
        fun t ↦ ne_of_gt (by dsimp; nlinarith [sq_nonneg (u.val t)])).add continuous_const⟩,
      fun t ↦ add_nonneg (div_nonneg (u.property t) (by nlinarith [sq_nonneg (u.val t)]))
          (by norm_num)⟩
  have hd : IsBMetric 2 d := isBMetric_two_continuousMapSqDist.subtype {u : C(K, ℝ) | ∀ t, 0 ≤ u t}
  have hc : IsComplete d := isComplete_nonneg_continuousMapSqDist
  have hA : IsGenGammaPsiGeraghty 2 d γ id θ A := by
    refine isGenGammaPsiGeraghty_iff.mpr ⟨isGeraghtyPsi_id, isGeraghtyTheta_rat_two, fun u v ↦ ?_⟩
    rw [one_mul, id_eq, id_eq]
    have hpt : ∀ t : K, (A u).val t - (A v).val t =
        (u.val t - v.val t) * (1 - u.val t * v.val t) /
          (16 * (1 + u.val t ^ 2) * (1 + v.val t ^ 2)) := by
      intro t
      dsimp only [A, ContinuousMap.coe_mk]
      have ha : 0 < 1 + u.val t ^ 2 := by positivity
      have hb : 0 < 1 + v.val t ^ 2 := by positivity
      field_simp [ha.ne', hb.ne']
      ring
    have hsq_le : ∀ t : K, ((A u).val t - (A v).val t) ^ 2 ≤ (1 / 256) * d u v := by
      intro t
      rw [hpt t]
      let a := u.val t
      let b := v.val t
      have ha0 : 0 ≤ a := u.property t
      have hb0 : 0 ≤ b := v.property t
      have ha1 : 0 < 1 + a ^ 2 := by positivity
      have hb1 : 0 < 1 + b ^ 2 := by positivity
      have hden_pos : 0 < (1 + a ^ 2) * (1 + b ^ 2) := mul_pos ha1 hb1
      have hnum : |1 - a * b| ≤ (1 + a ^ 2) * (1 + b ^ 2) := by
        rw [abs_le]
        constructor <;> nlinarith [sq_nonneg (a - b), sq_nonneg (a * b)]
      have hfrac : |1 - a * b| / ((1 + a ^ 2) * (1 + b ^ 2)) ≤ 1 :=
        (div_le_one hden_pos).mpr hnum
      have hfrac_sq : ((1 - a * b) / ((1 + a ^ 2) * (1 + b ^ 2))) ^ 2 ≤ 1 := by
        rw [← sq_abs]
        have habs_sq : (|(1 - a * b) / ((1 + a ^ 2) * (1 + b ^ 2))|) ^ 2 ≤ 1 ^ 2 := by
          rw [abs_div, abs_of_pos hden_pos]
          exact pow_le_pow_left₀ (div_nonneg (abs_nonneg _) hden_pos.le) hfrac 2
        simpa only [one_pow] using habs_sq
      have hrew : ((a - b) * (1 - a * b) / (16 * (1 + a ^ 2) * (1 + b ^ 2))) ^ 2 =
          (1 / 256) * (a - b) ^ 2 *
            ((1 - a * b) / ((1 + a ^ 2) * (1 + b ^ 2))) ^ 2 := by
        field_simp [ha1.ne', hb1.ne']
        ring
      rw [hrew]
      have hmul1 : (1 / 256 : ℝ) * (a - b) ^ 2 *
          ((1 - a * b) / ((1 + a ^ 2) * (1 + b ^ 2))) ^ 2 ≤ (1 / 256 : ℝ) * (a - b) ^ 2 :=
        mul_le_of_le_one_right (mul_nonneg (by norm_num) (sq_nonneg _)) hfrac_sq
      have hmul2 : (1 / 256 : ℝ) * (a - b) ^ 2 ≤ (1 / 256 : ℝ) * d u v :=
        mul_le_mul_of_nonneg_left (sq_sub_le_continuousMapSqDist u.val v.val t) (by norm_num)
      exact hmul1.trans hmul2
    have hd_le : d (A u) (A v) ≤ (1 / 256) * d u v := by
      dsimp only [d]
      rw [continuousMapSqDist_le_iff (mul_nonneg (by norm_num) (hd.nonneg u v))]
      exact hsq_le
    have hθ_ge : (1 / 6 : ℝ) ≤ θ (d u v) := by
      dsimp only [θ]
      rw [le_div_iff₀ (by positivity)]
      linarith [sq_nonneg (d u v)]
    have h8 : (2 : ℝ) ^ 3 * d (A u) (A v) ≤ (1 / 6) * d u v := by
      norm_num
      linarith [hd.nonneg u v]
    exact h8.trans (mul_le_mul_of_nonneg_right hθ_ge (hd.nonneg u v))
  have hadm : IsGammaAdmissible γ A := fun _ _ _ ↦ le_rfl
  have hx₀ : ∃ u₀ : {u : C(K, ℝ) // ∀ t, 0 ≤ u t}, 1 ≤ γ u₀ (A u₀) :=
    ⟨⟨0, fun _ ↦ le_rfl⟩, le_rfl⟩
  have hlim : ∀ (seq : ℕ → {u : C(K, ℝ) // ∀ t, 0 ≤ u t}) (l : {u : C(K, ℝ) // ∀ t, 0 ≤ u t}),
      ConvergesTo d seq l → (∀ n, 1 ≤ γ (seq n) (seq (n + 1))) → ∀ n, 1 ≤ γ (seq n) l :=
    fun _ _ _ _ _ ↦ le_rfl
  obtain ⟨u, hu⟩ := exists_fixedPt_of_isGenGammaPsiGeraghty hd hc hA hadm hx₀ hlim
  refine ⟨u, fun t ↦ ?_⟩
  have ht := congrArg (fun f : {u : C(K, ℝ) // ∀ t, 0 ≤ u t} ↦ f.val t) hu.eq.symm
  simpa [A] using ht

end ContinuousMapSqDist

end BMetric
