module

public import PaperLib.Analysis.ODE.CaputoODE.Basic
public import PaperLib.Analysis.ODE.CaputoODE.Comparison
public import Mathlib.Analysis.Complex.Arg
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

import PaperLib.Analysis.ODE.CaputoODE.WellPosedness
import PaperLib.Analysis.Matrix.SchurTriangular
import PaperLib.Analysis.SpecialFunctions.MittagLefflerDecay
import PaperLib.Analysis.SpecialFunctions.MittagLefflerSectorial

/-!
# Matignon Sectorial Linearization Stability for Caputo Fractional Differential Equations

Establishes Lyapunov, local asymptotic, and domain-relative global asymptotic stability predicates
for autonomous Diethelm–Caputo fractional differential equations
$({}^C D_{t_0^+}^m x)(t) = f(x(t))$ of order $m \in (0, 1]$, and proves Matignon's sectorial
linearization stability theorem:

1. **Stability predicates** (`PaperLib.ODE.IsCaputoLyapunovStableOn`,
   `PaperLib.ODE.IsCaputoAsymptoticallyStable`,
   `PaperLib.ODE.IsCaputoGloballyAsymptoticallyStableOn` and their `_def` lemmas).
2. **Matignon sectorial linearization stability**
   (`PaperLib.ODE.isCaputoAsymptoticallyStable_of_hasFDerivAt_sectorial`): if $f(x^*) = 0$ and
   every eigenvalue $\lambda \in \mathbb{C}$ of $J = D f(x^*)$ lies in the open sector
   $\{z \in \mathbb{C} \setminus \{0\} : |\arg(z)| > m \pi / 2\}$, then $x^*$ is both Lyapunov
   stable and locally asymptotically stable in $U$.

## References

* Shuvojit Mondal, Nandadulal Bairagi, *On the stability of fractional order Leslie-Gower type
  model with non-monotone functional response of intermediate predator*, arXiv:2401.06734 (2024)
  (source licensed under CC BY 4.0).
-/

open Filter MeasureTheory Set
open scoped ENNReal Real Topology

/-! ### 1. Stability Predicates for Autonomous Caputo FDEs -/

namespace PaperLib.ODE

open PaperLib.MeasureTheory

public section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Lyapunov stability of an equilibrium $x^* \in U$ for the autonomous Caputo fractional
differential equation $({}^C D_{t_0^+}^m x)(t) = f(x(t))$ relative to $U$: $x^* \in U$,
$f(x^*) = 0$, and for every $\varepsilon > 0$ there exists $\delta > 0$ with
$B(x^*, \delta) \subseteq U$ such that every initial state $x_0 \in B(x^*, \delta)$ admits at
least one global solution on $[t_0, \infty)$ remaining in $U$, and every global solution in $U$
starting
in $B(x^*, \delta)$ remains in $B(x^*, \varepsilon)$ for all $t \ge t_0$. -/
@[expose] def IsCaputoLyapunovStableOn
    (m : ℝ) (f : E → E) (t₀ : ℝ) (U : Set E) (xstar : E) : Prop :=
  xstar ∈ U ∧ f xstar = 0 ∧
    ∀ ε > 0, ∃ δ > 0, Metric.ball xstar δ ⊆ U ∧
      (∀ x₀ ∈ Metric.ball xstar δ, ∃ x : ℝ → E,
        IsCaputoIVPSolIci m (fun _ ↦ f) t₀ x₀ x ∧ ∀ t ∈ Ici t₀, x t ∈ U) ∧
      (∀ x : ℝ → E, IsCaputoIVPSolIci m (fun _ ↦ f) t₀ (x t₀) x →
        (∀ t ∈ Ici t₀, x t ∈ U) → dist (x t₀) xstar < δ → ∀ t ∈ Ici t₀, dist (x t) xstar < ε)

/-- Definitional unfolding of `PaperLib.ODE.IsCaputoLyapunovStableOn`. -/
lemma isCaputoLyapunovStableOn_def :
    (IsCaputoLyapunovStableOn : ℝ → (E → E) → ℝ → Set E → E → Prop) =
      fun m f t₀ U xstar ↦ xstar ∈ U ∧ f xstar = 0 ∧
        ∀ ε > 0, ∃ δ > 0, Metric.ball xstar δ ⊆ U ∧
          (∀ x₀ ∈ Metric.ball xstar δ, ∃ x : ℝ → E,
            IsCaputoIVPSolIci m (fun _ ↦ f) t₀ x₀ x ∧ ∀ t ∈ Ici t₀, x t ∈ U) ∧
          (∀ x : ℝ → E, IsCaputoIVPSolIci m (fun _ ↦ f) t₀ (x t₀) x →
            (∀ t ∈ Ici t₀, x t ∈ U) → dist (x t₀) xstar < δ →
            ∀ t ∈ Ici t₀, dist (x t) xstar < ε) := rfl

/-- Characterization of `PaperLib.ODE.IsCaputoLyapunovStableOn` as an equivalence. -/
theorem isCaputoLyapunovStableOn_iff
    (m : ℝ) (f : E → E) (t₀ : ℝ) (U : Set E) (xstar : E) :
    IsCaputoLyapunovStableOn m f t₀ U xstar ↔
      (xstar ∈ U ∧ f xstar = 0 ∧
        ∀ ε > 0, ∃ δ > 0, Metric.ball xstar δ ⊆ U ∧
          (∀ x₀ ∈ Metric.ball xstar δ, ∃ x : ℝ → E,
            IsCaputoIVPSolIci m (fun _ ↦ f) t₀ x₀ x ∧ ∀ t ∈ Ici t₀, x t ∈ U) ∧
          (∀ x : ℝ → E, IsCaputoIVPSolIci m (fun _ ↦ f) t₀ (x t₀) x →
            (∀ t ∈ Ici t₀, x t ∈ U) → dist (x t₀) xstar < δ →
            ∀ t ∈ Ici t₀, dist (x t) xstar < ε)) := Iff.rfl

/-- Local asymptotic stability of an equilibrium $x^* \in U$ for the autonomous Caputo fractional
differential equation $({}^C D_{t_0^+}^m x)(t) = f(x(t))$: $x^*$ is Lyapunov stable in $U$ and
attracts every global solution in $U$ starting within some ball $B(x^*, \delta_0) \subseteq U$. -/
@[expose] def IsCaputoAsymptoticallyStable
    (m : ℝ) (f : E → E) (t₀ : ℝ) (U : Set E) (xstar : E) : Prop :=
  IsCaputoLyapunovStableOn m f t₀ U xstar ∧
    ∃ δ₀ > 0, Metric.ball xstar δ₀ ⊆ U ∧
      ∀ x : ℝ → E, IsCaputoIVPSolIci m (fun _ ↦ f) t₀ (x t₀) x →
        (∀ t ∈ Ici t₀, x t ∈ U) → dist (x t₀) xstar < δ₀ → Tendsto x atTop (𝓝 xstar)

/-- Definitional unfolding of `PaperLib.ODE.IsCaputoAsymptoticallyStable`. -/
lemma isCaputoAsymptoticallyStable_def :
    (IsCaputoAsymptoticallyStable : ℝ → (E → E) → ℝ → Set E → E → Prop) =
      fun m f t₀ U xstar ↦ IsCaputoLyapunovStableOn m f t₀ U xstar ∧
        ∃ δ₀ > 0, Metric.ball xstar δ₀ ⊆ U ∧
          ∀ x : ℝ → E, IsCaputoIVPSolIci m (fun _ ↦ f) t₀ (x t₀) x →
            (∀ t ∈ Ici t₀, x t ∈ U) → dist (x t₀) xstar < δ₀ → Tendsto x atTop (𝓝 xstar) := rfl

/-- Characterization of `PaperLib.ODE.IsCaputoAsymptoticallyStable` as an equivalence. -/
theorem isCaputoAsymptoticallyStable_iff
    (m : ℝ) (f : E → E) (t₀ : ℝ) (U : Set E) (xstar : E) :
    IsCaputoAsymptoticallyStable m f t₀ U xstar ↔
      (IsCaputoLyapunovStableOn m f t₀ U xstar ∧
        ∃ δ₀ > 0, Metric.ball xstar δ₀ ⊆ U ∧
          ∀ x : ℝ → E, IsCaputoIVPSolIci m (fun _ ↦ f) t₀ (x t₀) x →
            (∀ t ∈ Ici t₀, x t ∈ U) → dist (x t₀) xstar < δ₀ →
            Tendsto x atTop (𝓝 xstar)) := Iff.rfl

/-- Domain-relative global asymptotic stability of an equilibrium $x^* \in S$ for the autonomous
Caputo fractional differential equation $({}^C D_{t_0^+}^m x)(t) = f(x(t))$ on $S$: $x^* \in S$,
$f(x^*) = 0$, $x^*$ is Lyapunov stable on $S$ (including global trajectory existence in $S$ near
$x^*$), and every global solution remaining in $S$ converges to $x^*$ as $t \to \infty$. -/
@[expose] def IsCaputoGloballyAsymptoticallyStableOn
    (m : ℝ) (f : E → E) (t₀ : ℝ) (S : Set E) (xstar : E) : Prop :=
  xstar ∈ S ∧ f xstar = 0 ∧
    (∀ ε > 0, ∃ δ > 0,
      (∀ x₀ ∈ S ∩ Metric.ball xstar δ, ∃ x : ℝ → E,
        IsCaputoIVPSolIci m (fun _ ↦ f) t₀ x₀ x ∧ ∀ t ∈ Ici t₀, x t ∈ S) ∧
      (∀ x : ℝ → E, IsCaputoIVPSolIci m (fun _ ↦ f) t₀ (x t₀) x →
        (∀ t ∈ Ici t₀, x t ∈ S) → dist (x t₀) xstar < δ → ∀ t ∈ Ici t₀, dist (x t) xstar < ε)) ∧
    (∀ x : ℝ → E, IsCaputoIVPSolIci m (fun _ ↦ f) t₀ (x t₀) x →
      (∀ t ∈ Ici t₀, x t ∈ S) → Tendsto x atTop (𝓝 xstar))

/-- Definitional unfolding of `PaperLib.ODE.IsCaputoGloballyAsymptoticallyStableOn`. -/
lemma isCaputoGloballyAsymptoticallyStableOn_def :
    (IsCaputoGloballyAsymptoticallyStableOn : ℝ → (E → E) → ℝ → Set E → E → Prop) =
      fun m f t₀ S xstar ↦ xstar ∈ S ∧ f xstar = 0 ∧
        (∀ ε > 0, ∃ δ > 0,
          (∀ x₀ ∈ S ∩ Metric.ball xstar δ, ∃ x : ℝ → E,
            IsCaputoIVPSolIci m (fun _ ↦ f) t₀ x₀ x ∧ ∀ t ∈ Ici t₀, x t ∈ S) ∧
          (∀ x : ℝ → E, IsCaputoIVPSolIci m (fun _ ↦ f) t₀ (x t₀) x →
            (∀ t ∈ Ici t₀, x t ∈ S) → dist (x t₀) xstar < δ → ∀ t ∈ Ici t₀, dist (x t) xstar < ε)) ∧
        (∀ x : ℝ → E, IsCaputoIVPSolIci m (fun _ ↦ f) t₀ (x t₀) x →
          (∀ t ∈ Ici t₀, x t ∈ S) → Tendsto x atTop (𝓝 xstar)) := rfl

/-- Characterization of `PaperLib.ODE.IsCaputoGloballyAsymptoticallyStableOn` as an equivalence.
-/
theorem isCaputoGloballyAsymptoticallyStableOn_iff
    (m : ℝ) (f : E → E) (t₀ : ℝ) (S : Set E) (xstar : E) :
    IsCaputoGloballyAsymptoticallyStableOn m f t₀ S xstar ↔
      (xstar ∈ S ∧ f xstar = 0 ∧
        (∀ ε > 0, ∃ δ > 0,
          (∀ x₀ ∈ S ∩ Metric.ball xstar δ, ∃ x : ℝ → E,
            IsCaputoIVPSolIci m (fun _ ↦ f) t₀ x₀ x ∧ ∀ t ∈ Ici t₀, x t ∈ S) ∧
          (∀ x : ℝ → E, IsCaputoIVPSolIci m (fun _ ↦ f) t₀ (x t₀) x →
            (∀ t ∈ Ici t₀, x t ∈ S) → dist (x t₀) xstar < δ →
            ∀ t ∈ Ici t₀, dist (x t) xstar < ε)) ∧
        (∀ x : ℝ → E, IsCaputoIVPSolIci m (fun _ ↦ f) t₀ (x t₀) x →
          (∀ t ∈ Ici t₀, x t ∈ S) → Tendsto x atTop (𝓝 xstar))) := Iff.rfl

/-- No point is Lyapunov stable relative to the empty domain. -/
@[simp] theorem not_isCaputoLyapunovStableOn_empty (m : ℝ) (f : E → E) (t₀ : ℝ) (xstar : E) :
    ¬ IsCaputoLyapunovStableOn m f t₀ ∅ xstar :=
  fun h ↦ h.1

/-- No point is asymptotically stable relative to the empty domain. -/
@[simp] theorem not_isCaputoAsymptoticallyStable_empty (m : ℝ) (f : E → E) (t₀ : ℝ) (xstar : E) :
    ¬ IsCaputoAsymptoticallyStable m f t₀ ∅ xstar :=
  fun h ↦ h.1.1

/-- No point is globally asymptotically stable relative to the empty domain. -/
@[simp] theorem not_isCaputoGloballyAsymptoticallyStableOn_empty
    (m : ℝ) (f : E → E) (t₀ : ℝ) (xstar : E) :
    ¬ IsCaputoGloballyAsymptoticallyStableOn m f t₀ ∅ xstar :=
  fun h ↦ h.1

/-- Global asymptotic stability on an open set `S` implies local Lyapunov stability on `S`. -/
theorem IsCaputoGloballyAsymptoticallyStableOn.isCaputoLyapunovStableOn
    {m : ℝ} {f : E → E} {t₀ : ℝ} {S : Set E} {xstar : E}
    (hS : IsOpen S) (hgas : IsCaputoGloballyAsymptoticallyStableOn m f t₀ S xstar) :
    IsCaputoLyapunovStableOn m f t₀ S xstar := by
  obtain ⟨hxstar, hfx, hstab, _⟩ := hgas
  obtain ⟨r, hr, hball_S⟩ := Metric.isOpen_iff.mp hS xstar hxstar
  refine ⟨hxstar, hfx, fun ε hε ↦ ?_⟩
  obtain ⟨δ, hδ, hex, hstay⟩ := hstab ε hε
  let δ' : ℝ := min δ r
  have hδ' : 0 < δ' := lt_min hδ hr
  refine ⟨δ', hδ', (Metric.ball_subset_ball (min_le_right _ _)).trans hball_S,
    fun x₀ hx₀ ↦ hex x₀ ⟨hball_S ((Metric.ball_subset_ball (min_le_right _ _)) hx₀),
      (Metric.ball_subset_ball (min_le_left _ _)) hx₀⟩,
    fun x hsol hxS hx₀ ↦ hstay x hsol hxS (hx₀.trans_le (min_le_left _ _))⟩

end

/-! ### 2. Sectorial Mittag-Leffler Kernel Bounds and Upper-Triangular Reduction -/

section SectorialBounds

private lemma exists_sector_angle_midpoint {m : ℝ} (hm0 : 0 < m) (hm1 : m ≤ 1)
    {lam : ℂ} (harg : m * Real.pi / 2 < |Complex.arg lam|) :
    ∃ θ : ℝ, Real.pi * m / 2 < θ ∧ θ < min Real.pi (Real.pi * m) ∧
      ∀ r : ℝ, 0 < r → θ ≤ |Complex.arg (lam * ((r ^ m : ℝ) : ℂ))| := by
  let θ : ℝ := (Real.pi * m / 2 + min |Complex.arg lam| (Real.pi * m)) / 2
  have hmin_gt : Real.pi * m / 2 < min |Complex.arg lam| (Real.pi * m) :=
    lt_min (by linarith) (by nlinarith [Real.pi_pos])
  refine ⟨θ, by dsimp [θ]; linarith, ?_, fun r hr ↦ ?_⟩
  · rw [min_eq_right (mul_le_of_le_one_right Real.pi_pos.le hm1)]
    dsimp [θ]; linarith [min_le_right |Complex.arg lam| (Real.pi * m)]
  · rw [mul_comm, Complex.arg_ofReal_mul (Real.rpow_pos_of_pos hr m) lam]
    dsimp [θ]; linarith [min_le_left |Complex.arg lam| (Real.pi * m)]

private lemma exists_norm_mittagLefflerOne_rpow_le {m : ℝ} (hm0 : 0 < m) (hm1 : m ≤ 1)
    {lam : ℂ} (hlam : lam ≠ 0) (harg : m * Real.pi / 2 < |Complex.arg lam|) :
    ∃ M₁ > 0, ∀ r : ℝ, 0 ≤ r →
      ‖Complex.mittagLefflerOne (m : ℂ) (lam * ((r ^ m : ℝ) : ℂ))‖ ≤ M₁ / (1 + r ^ m) := by
  obtain ⟨θ, hθ₁, hθ₂, hθ_arg⟩ := exists_sector_angle_midpoint hm0 hm1 harg
  obtain ⟨C₀, hC₀, hML⟩ := Complex.exists_norm_mittagLeffler_le_div_one_add_norm hm0 (1 : ℂ) hθ₁ hθ₂
  have hlam_pos : 0 < ‖lam‖ := norm_pos_iff.mpr hlam
  let M₁ : ℝ := max (max C₀ (C₀ / ‖lam‖)) ‖Complex.mittagLefflerOne (m : ℂ) 0‖
  refine ⟨M₁, lt_of_lt_of_le hC₀ ((le_max_left _ _).trans (le_max_left _ _)), fun r hr ↦ ?_⟩
  rcases hr.eq_or_lt with rfl | hr_pos
  · simp [hm0.ne', M₁]
  · have hrm_pos : 0 < r ^ m := Real.rpow_pos_of_pos hr_pos m
    have hbound := hML (lam * ((r ^ m : ℝ) : ℂ)) (hθ_arg r hr_pos)
    rw [← Complex.mittagLefflerOne_def, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hrm_pos.le] at hbound
    refine hbound.trans ((div_le_div_iff₀ (by positivity) (by positivity)).mpr ?_)
    have hM₁_ge_C₀ : C₀ ≤ M₁ := (le_max_left _ _).trans (le_max_left _ _)
    have hM₁_mul : C₀ ≤ M₁ * ‖lam‖ :=
      (div_le_iff₀ hlam_pos).mp ((le_max_right _ _).trans (le_max_left _ _))
    nlinarith

private lemma exists_rpow_mul_norm_mittagLeffler_self_le {m : ℝ} (hm0 : 0 < m) (hm1 : m ≤ 1)
    {lam : ℂ} (hlam : lam ≠ 0) (harg : m * Real.pi / 2 < |Complex.arg lam|) :
    ∃ M₂ > 0, ∀ r : ℝ, 0 < r →
      r ^ (m - 1) * ‖Complex.mittagLeffler (m : ℂ) (m : ℂ) (lam * ((r ^ m : ℝ) : ℂ))‖ ≤
        M₂ * (r ^ (m - 1) / (1 + r ^ m) ^ 2) := by
  obtain ⟨θ, hθ₁, hθ₂, hθ_arg⟩ := exists_sector_angle_midpoint hm0 hm1 harg
  obtain ⟨C₀, hC₀, hML0⟩ :=
    Complex.exists_norm_mittagLeffler_le_div_one_add_norm hm0 (0 : ℂ) hθ₁ hθ₂
  have hm_re : 0 < (m : ℂ).re := by simpa using hm0
  have hcont : Continuous fun r : ℝ ↦
      ‖Complex.mittagLeffler (m : ℂ) (m : ℂ) (lam * ((r ^ m : ℝ) : ℂ))‖ :=
    ((Complex.differentiable_mittagLeffler hm_re (m : ℂ)).continuous.comp
      (continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_id.rpow_const fun _ ↦ Or.inr hm0.le)))).norm
  obtain ⟨B₀, hB₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont.continuousOn
  have hlam_pos : 0 < ‖lam‖ := norm_pos_iff.mpr hlam
  let M₂ : ℝ := max (4 * max B₀ 1) (4 * C₀ / ‖lam‖ ^ 2)
  refine ⟨M₂, by positivity, fun r hr ↦ ?_⟩
  have hrm_pos : 0 < r ^ m := Real.rpow_pos_of_pos hr m
  have hrm1_pos : 0 < r ^ (m - 1) := Real.rpow_pos_of_pos hr (m - 1)
  have hden_pos : 0 < (1 + r ^ m) ^ 2 := by positivity
  rcases le_or_gt r 1 with hr1 | hr1
  · have hrm_le : r ^ m ≤ 1 := Real.rpow_le_one hr.le hr1 hm0.le
    have hnorm_le : ‖Complex.mittagLeffler (m : ℂ) (m : ℂ) (lam * ((r ^ m : ℝ) : ℂ))‖ ≤
        max B₀ 1 := by
      have hb := hB₀ r ⟨hr.le, hr1⟩
      rw [Real.norm_of_nonneg (norm_nonneg _)] at hb; exact hb.trans (le_max_left _ _)
    have hfrac : 1 ≤ 4 / (1 + r ^ m) ^ 2 := (le_div_iff₀ hden_pos).mpr (by nlinarith)
    have h1 : ‖Complex.mittagLeffler (m : ℂ) (m : ℂ) (lam * ((r ^ m : ℝ) : ℂ))‖ ≤
        max B₀ 1 * (4 / (1 + r ^ m) ^ 2) := by nlinarith [le_max_right B₀ (1 : ℝ)]
    calc r ^ (m - 1) * ‖Complex.mittagLeffler (m : ℂ) (m : ℂ) (lam * ((r ^ m : ℝ) : ℂ))‖
        ≤ (4 * max B₀ 1) * (r ^ (m - 1) / (1 + r ^ m) ^ 2) := by
          nlinarith [mul_le_mul_of_nonneg_left h1 hrm1_pos.le,
            show r ^ (m - 1) * (max B₀ 1 * (4 / (1 + r ^ m) ^ 2)) =
              (4 * max B₀ 1) * (r ^ (m - 1) / (1 + r ^ m) ^ 2) by ring]
      _ ≤ M₂ * (r ^ (m - 1) / (1 + r ^ m) ^ 2) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (div_nonneg hrm1_pos.le hden_pos.le)
  · have hrm_ge : 1 ≤ r ^ m := Real.one_le_rpow hr1.le hm0.le
    have h0 := hML0 (lam * ((r ^ m : ℝ) : ℂ)) (hθ_arg r hr)
    rw [Complex.mittagLeffler_zero_right hm_re, norm_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hrm_pos.le] at h0
    have h1 : ‖Complex.mittagLeffler (m : ℂ) (m : ℂ) (lam * ((r ^ m : ℝ) : ℂ))‖ ≤
        C₀ / ((‖lam‖ * r ^ m) * (1 + ‖lam‖ * r ^ m)) := by
      rw [le_div_iff₀ (by positivity)]
      have hmul := mul_le_mul_of_nonneg_right h0 (by positivity : 0 ≤ 1 + ‖lam‖ * r ^ m)
      rw [div_mul_cancel₀ C₀ (by positivity)] at hmul
      linarith [show ‖Complex.mittagLeffler (m : ℂ) (m : ℂ) (lam * ((r ^ m : ℝ) : ℂ))‖ *
          ((‖lam‖ * r ^ m) * (1 + ‖lam‖ * r ^ m)) =
        (‖lam‖ * r ^ m * ‖Complex.mittagLeffler (m : ℂ) (m : ℂ) (lam * ((r ^ m : ℝ) : ℂ))‖) *
          (1 + ‖lam‖ * r ^ m) by ring]
    have h2 : C₀ / ((‖lam‖ * r ^ m) * (1 + ‖lam‖ * r ^ m)) ≤
        (4 * C₀ / ‖lam‖ ^ 2) / (1 + r ^ m) ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) hden_pos]
      have hsq : (1 + r ^ m) ^ 2 ≤ 4 * (r ^ m) ^ 2 := by nlinarith
      have hlow : (‖lam‖ * r ^ m) ^ 2 ≤ (‖lam‖ * r ^ m) * (1 + ‖lam‖ * r ^ m) := by nlinarith
      calc C₀ * (1 + r ^ m) ^ 2 ≤ C₀ * (4 * (r ^ m) ^ 2) := mul_le_mul_of_nonneg_left hsq hC₀.le
        _ = (4 * C₀ / ‖lam‖ ^ 2) * (‖lam‖ * r ^ m) ^ 2 := by field_simp [hlam_pos.ne']
        _ ≤ (4 * C₀ / ‖lam‖ ^ 2) * ((‖lam‖ * r ^ m) * (1 + ‖lam‖ * r ^ m)) :=
            mul_le_mul_of_nonneg_left hlow (by positivity)
    have h3 := mul_le_mul_of_nonneg_left (h1.trans h2) hrm1_pos.le
    have h4 : (4 * C₀ / ‖lam‖ ^ 2) * (r ^ (m - 1) / (1 + r ^ m) ^ 2) ≤
        M₂ * (r ^ (m - 1) / (1 + r ^ m) ^ 2) :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (div_nonneg hrm1_pos.le hden_pos.le)
    linarith [show r ^ (m - 1) * ((4 * C₀ / ‖lam‖ ^ 2) / (1 + r ^ m) ^ 2) =
      (4 * C₀ / ‖lam‖ ^ 2) * (r ^ (m - 1) / (1 + r ^ m) ^ 2) by ring]

private lemma integrableOn_and_integral_rpow_div_one_add_rpow_sq_Ioi {m : ℝ} (hm0 : 0 < m) :
    IntegrableOn (fun r : ℝ ↦ r ^ (m - 1) / (1 + r ^ m) ^ 2) (Ioi 0) ∧
      (∫ r in Ioi (0 : ℝ), r ^ (m - 1) / (1 + r ^ m) ^ 2) ≤ 1 / m := by
  let g : ℝ → ℝ := fun r ↦ r ^ (m - 1) / (1 + r ^ m) ^ 2
  let Φ : ℝ → ℝ := fun r ↦ -(1 / (m * (1 + |r| ^ m)))
  have hΦ_cont : Continuous Φ := Continuous.neg (continuous_const.div
    (continuous_const.mul (continuous_const.add (continuous_abs.rpow_const fun _ ↦ Or.inr hm0.le)))
    fun r ↦ by have : 0 ≤ |r| ^ m := Real.rpow_nonneg (abs_nonneg r) m; positivity)
  have hΦ_deriv : ∀ r ∈ Ioi (0 : ℝ), HasDerivAt Φ (g r) r := fun r (hr : 0 < r) ↦ by
    have hrm_pos : 0 < r ^ m := Real.rpow_pos_of_pos hr m
    have hd1 : HasDerivAt (fun x : ℝ ↦ m * (1 + x ^ m)) (m * (m * r ^ (m - 1))) r := by
      simpa using ((Real.hasDerivAt_rpow_const (p := m) (Or.inl hr.ne')).const_add 1).const_mul m
    refine ((hd1.inv (by positivity)).neg.congr_deriv ?_).congr_of_eventuallyEq ?_
    · dsimp [g]; field_simp [hm0.ne', (by positivity : (1 + r ^ m) ≠ 0)]
    · filter_upwards [Ioi_mem_nhds hr] with x hx; simp [Φ, abs_of_pos hx]
  have h_int_bound : ∀ R : ℝ, 0 ≤ R →
      IntegrableOn g (Ioc 0 R) ∧ (∫ r in (0 : ℝ)..R, g r) ≤ 1 / m := fun R hR ↦ by
    have hint_iv : IntervalIntegrable g volume 0 R := by
      refine (intervalIntegral.intervalIntegrable_rpow' (r := m - 1) (by linarith)).mono_fun'
        (((ContinuousOn.rpow_const continuousOn_id fun r hr ↦
          Or.inl (by rw [Set.uIoc_of_le hR] at hr; exact hr.1.ne')).div
          ((continuousOn_const.add (continuousOn_id.rpow_const fun _ _ ↦ Or.inr hm0.le)).pow 2)
          fun r hr ↦ by
            rw [Set.uIoc_of_le hR] at hr; have hrm : 0 ≤ r ^ m := Real.rpow_nonneg hr.1.le m
            exact (by nlinarith : (1 + r ^ m) ^ 2 ≠ 0)).aestronglyMeasurable
          measurableSet_uIoc) ?_
      filter_upwards [ae_restrict_mem measurableSet_uIoc] with r hr
      rw [Set.uIoc_of_le hR] at hr; have hrm_nn : 0 ≤ r ^ m := Real.rpow_nonneg hr.1.le m
      rw [Real.norm_of_nonneg (div_nonneg (Real.rpow_nonneg hr.1.le _) (sq_nonneg _))]
      exact div_le_self (Real.rpow_nonneg hr.1.le (m - 1)) (by nlinarith : 1 ≤ (1 + r ^ m) ^ 2)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hR
      hΦ_cont.continuousOn (fun r hr ↦ hΦ_deriv r hr.1) hint_iv
    refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le hR).mp hint_iv, ?_⟩
    rw [hftc]; dsimp [Φ]
    rw [abs_zero, abs_of_nonneg hR, Real.zero_rpow hm0.ne', add_zero, mul_one]
    have : 0 ≤ R ^ m := Real.rpow_nonneg hR m
    have : 0 ≤ 1 / (m * (1 + R ^ m)) := by positivity
    linarith
  have hg_int : IntegrableOn g (Ioi 0) :=
    integrableOn_Ioi_of_intervalIntegral_norm_bounded (1 / m) 0
      (fun k : ℕ ↦ (h_int_bound (k : ℝ) (Nat.cast_nonneg k)).1)
      tendsto_natCast_atTop_atTop (Eventually.of_forall fun k : ℕ ↦ by
        have heq : (∫ r in (0 : ℝ)..(k : ℝ), ‖g r‖) = ∫ r in (0 : ℝ)..(k : ℝ), g r :=
          intervalIntegral.integral_congr fun r hr ↦ by
            rw [Set.uIcc_of_le (Nat.cast_nonneg k)] at hr
            exact Real.norm_of_nonneg (div_nonneg (Real.rpow_nonneg hr.1 _) (sq_nonneg _))
        rw [heq]; exact (h_int_bound (k : ℝ) (Nat.cast_nonneg k)).2)
  exact ⟨hg_int, tendsto_le_of_eventuallyLE
    (intervalIntegral_tendsto_integral_Ioi 0 hg_int tendsto_natCast_atTop_atTop)
    tendsto_const_nhds
    (Eventually.of_forall fun k : ℕ ↦ (h_int_bound (k : ℝ) (Nat.cast_nonneg k)).2)⟩

private lemma exists_triangular_weights {n : ℕ} (B : ℝ) (hB : 0 ≤ B) :
    ∃ W : Fin n → ℝ, (∀ k, 0 ≤ W k) ∧
      ∀ (a α : Fin n → ℝ), (∀ k, 0 ≤ a k) → (∀ k, 0 ≤ α k) →
        (∀ k, a k ≤ α k + B * ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ k < j), a j) →
        ∀ k, a k ≤ ∑ j : Fin n, W j * α j := by
  have haux : ∀ d : ℕ, ∃ W : Fin n → ℝ, (∀ k, 0 ≤ W k) ∧
      ∀ (a α : Fin n → ℝ), (∀ k, 0 ≤ a k) → (∀ k, 0 ≤ α k) →
        (∀ k, a k ≤ α k + B * ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ k < j), a j) →
        ∀ k : Fin n, n - 1 - k.val ≤ d → a k ≤ ∑ j : Fin n, W j * α j := by
    intro d; induction d with
    | zero =>
      refine ⟨fun _ ↦ 1, fun _ ↦ zero_le_one, fun a α _ hα hrec k hk ↦ ?_⟩
      have hemp : Finset.univ.filter (fun j : Fin n ↦ k < j) = ∅ := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false, not_lt]; have := j.isLt; have := k.isLt; omega
      have hak : a k ≤ α k := by simpa [hemp] using hrec k
      simpa using hak.trans (Finset.single_le_sum (fun j _ ↦ hα j) (Finset.mem_univ k))
    | succ d ih =>
      obtain ⟨W₀, hW₀_nn, hW₀⟩ := ih
      refine ⟨fun j ↦ 1 + B * (n : ℝ) * W₀ j, fun j ↦ by positivity [hW₀_nn j],
        fun a α ha hα hrec k hk ↦ ?_⟩
      have hsum_le : ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ k < j), a j ≤
          (n : ℝ) * ∑ i : Fin n, W₀ i * α i := by
        calc ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ k < j), a j
            ≤ ∑ _j ∈ Finset.univ.filter (fun j : Fin n ↦ k < j), ∑ i : Fin n, W₀ i * α i :=
              Finset.sum_le_sum fun j hj ↦ hW₀ a α ha hα hrec j (by
                have hkj : k.val < j.val := (Finset.mem_filter.mp hj).2
                have := j.isLt; have := k.isLt; omega)
          _ ≤ (n : ℝ) * ∑ i : Fin n, W₀ i * α i := by
              rw [Finset.sum_const, nsmul_eq_mul]
              exact mul_le_mul_of_nonneg_right
                (by exact_mod_cast (Finset.card_filter_le _ _).trans (by simp))
                (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hW₀_nn i) (hα i))
      have hαk_le : α k ≤ ∑ j : Fin n, (1 : ℝ) * α j := by
        simpa using Finset.single_le_sum
          (fun j _ ↦ mul_nonneg zero_le_one (hα j)) (Finset.mem_univ k)
      have hlin : a k ≤ (∑ j : Fin n, (1 : ℝ) * α j) + B * ((n : ℝ) * ∑ j : Fin n, W₀ j * α j) := by
        linarith [hrec k, mul_le_mul_of_nonneg_left hsum_le hB]
      refine hlin.trans_eq ?_
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
  obtain ⟨W, hW_nn, hW⟩ := haux n
  exact ⟨W, hW_nn, fun a α ha hα hrec k ↦ hW a α ha hα hrec k (by omega)⟩

end SectorialBounds

/-! ### 3. Global Existence for Bounded Continuous Caputo IVPs & Matignon Stability -/

section MatignonStability

private lemma intervalIntegrable_sub_rpow_of_le {m a b c : ℝ} (hm0 : 0 < m) :
    IntervalIntegrable (fun s : ℝ ↦ (c - s) ^ (m - 1)) volume a b := by
  simpa using (intervalIntegral.intervalIntegrable_rpow' (by linarith) :
    IntervalIntegrable (fun u : ℝ ↦ u ^ (m - 1)) volume (c - b) (c - a)).comp_sub_left c |>.symm

private lemma integral_sub_rpow_Ioo_eq {m a b c : ℝ} (hm0 : 0 < m) (hab : a ≤ b) :
    (∫ s in Ioo a b, (c - s) ^ (m - 1)) = ((c - a) ^ m - (c - b) ^ m) / m := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab]
  have := intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ u ^ (m - 1)) c (a := a) (b := b)
  simpa using this.trans (integral_rpow (Or.inl (by linarith : (-1 : ℝ) < m - 1)))

private lemma norm_mulVec_le_entrySum {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (v : Fin n → ℂ) :
    ‖A.mulVec v‖ ≤ ((∑ i : Fin n, ∑ j : Fin n, ‖A i j‖) + 1) * ‖v‖ := by
  rw [pi_norm_le_iff_of_nonneg (by positivity)]; intro i
  calc ‖∑ j : Fin n, A i j * v j‖ ≤ ∑ j : Fin n, ‖A i j * v j‖ := norm_sum_le _ _
    _ ≤ ∑ j : Fin n, ‖A i j‖ * ‖v‖ := Finset.sum_le_sum fun j _ ↦ by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_left (norm_le_pi_norm v j) (norm_nonneg _)
    _ ≤ ((∑ i' : Fin n, ∑ j : Fin n, ‖A i' j‖) + 1) * ‖v‖ := by
        rw [← Finset.sum_mul]; refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        linarith [Finset.single_le_sum (f := fun i' ↦ ∑ j : Fin n, ‖A i' j‖)
          (fun i' _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (Finset.mem_univ i)]

private def schurVec {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℂ) (u : Fin n → ℝ) : Fin n → ℂ :=
  (star Q).mulVec (fun i ↦ (u i : ℂ))

private lemma schurVec_norm_bounds {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℂ}
    (hQ : Q ∈ Matrix.unitaryGroup (Fin n) ℂ) :
    ∃ CQ ≥ 1, ∀ u : Fin n → ℝ, ‖schurVec Q u‖ ≤ CQ * ‖u‖ ∧ ‖u‖ ≤ CQ * ‖schurVec Q u‖ := by
  let CQ : ℝ := max ((∑ i : Fin n, ∑ j : Fin n, ‖(star Q) i j‖) + 1)
    ((∑ i : Fin n, ∑ j : Fin n, ‖Q i j‖) + 1)
  have hCQ : 1 ≤ CQ := le_trans (by
    have : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, ‖Q i j‖ :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    linarith) (le_max_right _ _)
  refine ⟨CQ, hCQ, fun u ↦ ⟨?_, ?_⟩⟩
  · have h2 : ‖fun i : Fin n ↦ (u i : ℂ)‖ ≤ ‖u‖ := by
      rw [pi_norm_le_iff_of_nonneg (norm_nonneg u)]; intro i; simpa using norm_le_pi_norm u i
    exact (norm_mulVec_le_entrySum (star Q) _).trans
      ((mul_le_mul_of_nonneg_left h2 (by positivity)).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg u)))
  · have hinv : Q.mulVec (schurVec Q u) = fun i : Fin n ↦ (u i : ℂ) := by
      dsimp [schurVec]
      rw [Matrix.mulVec_mulVec, Matrix.mem_unitaryGroup_iff.mp hQ, Matrix.one_mulVec]
    have h1 : ‖u‖ ≤ ‖Q.mulVec (schurVec Q u)‖ := by
      rw [hinv, pi_norm_le_iff_of_nonneg (norm_nonneg _)]; intro i
      simpa using norm_le_pi_norm (fun j : Fin n ↦ (u j : ℂ)) i
    exact h1.trans ((norm_mulVec_le_entrySum Q (schurVec Q u)).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)))

private lemma schurVec_caputo_coord {n : ℕ} {m : ℝ} (hm1 : m ≤ 1)
    (J : Matrix (Fin n) (Fin n) ℝ) {Q : Matrix (Fin n) (Fin n) ℂ}
    (hQ : Q ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (hT_tri : (star Q * J.map (algebraMap ℝ ℂ) * Q).IsUpperTriangular)
    {t₀ T_end : ℝ} {y₀ : Fin n → ℝ} {y r : ℝ → (Fin n → ℝ)}
    (hsol : IsCaputoIVPSolOn m (fun s v ↦ J.mulVec v + r s) t₀ T_end y₀ y) (k : Fin n) :
    IsCaputoIVPSolOn m
      (fun s w ↦ (star Q * J.map (algebraMap ℝ ℂ) * Q) k k * w +
        ((∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ k < j),
          (star Q * J.map (algebraMap ℝ ℂ) * Q) k j * schurVec Q (y s) j) +
          schurVec Q (r s) k))
      t₀ T_end (schurVec Q y₀ k) (fun s ↦ schurVec Q (y s) k) := by
  let JC : Matrix (Fin n) (Fin n) ℂ := J.map (algebraMap ℝ ℂ)
  let T : Matrix (Fin n) (Fin n) ℂ := star Q * JC * Q
  have hT_tri' : T.IsUpperTriangular := hT_tri
  let L : (Fin n → ℝ) →L[ℝ] ℂ :=
    { toLinearMap :=
        { toFun := fun u ↦ schurVec Q u k
          map_add' := fun u v ↦ by
            dsimp [schurVec]; simp [Matrix.mulVec, dotProduct, mul_add, Finset.sum_add_distrib]
          map_smul' := fun c u ↦ by
            dsimp [schurVec]
            simp [Matrix.mulVec, dotProduct, mul_left_comm, Finset.mul_sum] }
      cont := by
        change Continuous fun u : Fin n → ℝ ↦ ∑ j : Fin n, (star Q) k j * (u j : ℂ)
        fun_prop }
  have hmul : ∀ u : Fin n → ℝ,
      schurVec Q (J.mulVec u) = T.mulVec (schurVec Q u) := by
    intro u
    have hJC : (fun i : Fin n ↦ ((J.mulVec u) i : ℂ)) =
        JC.mulVec (fun i ↦ (u i : ℂ)) := by
      ext i
      simp only [JC, Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.ofReal_sum,
        Complex.ofReal_mul]
      rfl
    dsimp [schurVec, T]
    rw [hJC, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      Matrix.mul_assoc (star Q * JC) Q (star Q),
      Matrix.mem_unitaryGroup_iff.mp hQ, Matrix.mul_one]
  refine ⟨L.continuous.comp_continuousOn hsol.continuousOn, by simp [hsol.init], fun s hs ↦ ?_⟩
  have hc := PaperLib.ContinuousLinearMap.comp_hasCaputoDerivAt L hm1 hsol.continuousOn hs
    (hsol.hasCaputoDerivAt hs)
  have hL_add : L (J.mulVec (y s) + r s) = L (J.mulVec (y s)) + L (r s) := L.map_add _ _
  have hval : L (J.mulVec (y s) + r s) = T k k * schurVec Q (y s) k +
      ((∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ k < j),
        T k j * schurVec Q (y s) j) + schurVec Q (r s) k) := by
    rw [hL_add]; change schurVec Q (J.mulVec (y s)) k + schurVec Q (r s) k = _; rw [hmul]
    have hrow : T.mulVec (schurVec Q (y s)) k = T k k * schurVec Q (y s) k +
        ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ k < j), T k j * schurVec Q (y s) j := by
      dsimp [Matrix.mulVec, dotProduct]; rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
      congr 1; refine (Finset.sum_subset
        (fun j hj ↦ Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hj).2.ne', Finset.mem_univ j⟩)
        (fun j hj hnot ↦ ?_)).symm
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
      rw [hT_tri' (lt_of_le_of_ne hnot (Finset.mem_erase.mp hj).1), zero_mul]
    rw [hrow, add_assoc]
  change HasCaputoDerivAt m t₀ (fun s ↦ schurVec Q (y s) k)
    (T k k * schurVec Q (y s) k +
      ((∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ k < j),
        T k j * schurVec Q (y s) j) + schurVec Q (r s) k)) s
  rwa [hval] at hc

private lemma integrableOn_sub_rpow_div_one_add_rpow_sq_Ioo {m a b t : ℝ} (hm0 : 0 < m)
    (hab : a ≤ b) (hbt : b ≤ t) :
    IntegrableOn (fun s : ℝ ↦ (t - s) ^ (m - 1) / (1 + (t - s) ^ m) ^ 2) (Ioo a b) := by
  obtain ⟨hint_ker, _⟩ := integrableOn_and_integral_rpow_div_one_add_rpow_sq_Ioi hm0
  have hint_ii : IntervalIntegrable
      (fun r : ℝ ↦ r ^ (m - 1) / (1 + r ^ m) ^ 2) volume (t - b) (t - a) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (sub_le_sub_left hab t)).mpr
      (hint_ker.mono_set fun u hu ↦ by simp only [mem_Ioo, mem_Ioi] at hu ⊢; linarith)
  exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).mp
    (by simpa [sub_sub_cancel] using hint_ii.comp_sub_left t :
      IntervalIntegrable (fun s : ℝ ↦ (t - s) ^ (m - 1) / (1 + (t - s) ^ m) ^ 2) volume b a).symm

private lemma caputo_diag_conv_bound {m M₂ a b t B : ℝ} (hm0 : 0 < m) (hM₂ : 0 ≤ M₂)
    {lam : ℂ}
    (hML2 : ∀ r : ℝ, 0 < r →
      r ^ (m - 1) * ‖Complex.mittagLeffler (m : ℂ) (m : ℂ) (lam * ((r ^ m : ℝ) : ℂ))‖ ≤
        M₂ * (r ^ (m - 1) / (1 + r ^ m) ^ 2))
    (hab : a ≤ b) (hbt : b ≤ t) (hB : 0 ≤ B) {g : ℝ → ℂ}
    (hg_bd : ∀ s ∈ Ioo a b, ‖g s‖ ≤ B) :
    ‖∫ s in Ioo a b, ((t - s) ^ (m - 1) : ℝ) •
      (Complex.mittagLeffler (m : ℂ) (m : ℂ) (lam * ((t - s) ^ m : ℝ)) * g s)‖ ≤ (M₂ / m) * B := by
  rcases hab.eq_or_lt with rfl | _
  · simp only [Ioo_self, Measure.restrict_empty, integral_zero_measure, norm_zero]; positivity
  · obtain ⟨hint_ker, hint_ker_le⟩ := integrableOn_and_integral_rpow_div_one_add_rpow_sq_Ioi hm0
    refine (norm_integral_le_of_norm_le
      ((integrableOn_sub_rpow_div_one_add_rpow_sq_Ioo hm0 hab hbt).const_mul (M₂ * B)) (by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have hts : 0 < t - s := by linarith [hs.2]
      rw [norm_smul, norm_mul, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hts (m - 1))]
      have h1 := mul_le_mul (hML2 (t - s) hts) (hg_bd s hs) (norm_nonneg _)
        (mul_nonneg hM₂ (div_nonneg (Real.rpow_nonneg hts.le _) (sq_nonneg _)))
      linarith [show (t - s) ^ (m - 1) *
          (‖Complex.mittagLeffler (m : ℂ) (m : ℂ) (lam * ((t - s) ^ m : ℝ))‖ * ‖g s‖) =
        ((t - s) ^ (m - 1) *
          ‖Complex.mittagLeffler (m : ℂ) (m : ℂ) (lam * ((t - s) ^ m : ℝ))‖) * ‖g s‖ by ring,
        show (M₂ * ((t - s) ^ (m - 1) / (1 + (t - s) ^ m) ^ 2)) * B =
          (M₂ * B) * ((t - s) ^ (m - 1) / (1 + (t - s) ^ m) ^ 2) by ring])).trans ?_
    rw [integral_const_mul]
    have hint_le : (∫ s in Ioo a b, (t - s) ^ (m - 1) / (1 + (t - s) ^ m) ^ 2) ≤ 1 / m := by
      have hch : (∫ s in Ioo a b, (t - s) ^ (m - 1) / (1 + (t - s) ^ m) ^ 2) =
          ∫ r in Ioo (t - b) (t - a), r ^ (m - 1) / (1 + r ^ m) ^ 2 := by
        rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
          ← intervalIntegral.integral_of_le hab,
          ← intervalIntegral.integral_of_le (sub_le_sub_left hab t)]
        simpa using intervalIntegral.integral_comp_sub_left
          (fun r : ℝ ↦ r ^ (m - 1) / (1 + r ^ m) ^ 2) t (a := a) (b := b)
      rw [hch]; refine (setIntegral_mono_set hint_ker (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
        exact div_nonneg (Real.rpow_nonneg (le_of_lt hr) _) (sq_nonneg _))
        (ae_of_all _ fun u hu ↦ by simp only [mem_Ioo, mem_Ioi] at hu ⊢; linarith)).trans
        hint_ker_le
    calc (M₂ * B) * ∫ s in Ioo a b, (t - s) ^ (m - 1) / (1 + (t - s) ^ m) ^ 2
        ≤ (M₂ * B) * (1 / m) := mul_le_mul_of_nonneg_left hint_le (by positivity)
      _ = (M₂ / m) * B := by ring

private lemma caputo_diag_tail_step {m M₁ M₂ Gall t₀ Tcut eps : ℝ}
    (hm0 : 0 < m) (hM₁ : 0 < M₁) (hM₂ : 0 < M₂) (hGall : 0 ≤ Gall)
    (ht₀T : t₀ ≤ Tcut) (heps : 0 < eps) {lam : ℂ} {z₀ : ℂ} {z g : ℝ → ℂ}
    (hML1 : ∀ r : ℝ, 0 ≤ r →
      ‖Complex.mittagLefflerOne (m : ℂ) (lam * ((r ^ m : ℝ) : ℂ))‖ ≤ M₁ / (1 + r ^ m))
    (hML2 : ∀ r : ℝ, 0 < r →
      r ^ (m - 1) * ‖Complex.mittagLeffler (m : ℂ) (m : ℂ) (lam * ((r ^ m : ℝ) : ℂ))‖ ≤
        M₂ * (r ^ (m - 1) / (1 + r ^ m) ^ 2))
    (hg_cont : ContinuousOn g (Ici t₀)) (hg_bd : ∀ s ∈ Ici t₀, ‖g s‖ ≤ Gall)
    (hvoc : ∀ t : ℝ, t₀ ≤ t →
      z t = z₀ * Complex.mittagLefflerOne (m : ℂ) (lam * ((t - t₀) ^ m : ℝ)) +
        ∫ s in Ioo t₀ t, ((t - s) ^ (m - 1) : ℝ) •
          (Complex.mittagLeffler (m : ℂ) (m : ℂ) (lam * ((t - s) ^ m : ℝ)) * g s)) :
    ∃ Tnext ≥ Tcut, ∀ t : ℝ, Tnext ≤ t →
      ‖z t‖ ≤ (M₂ / m) * sSup ((fun s ↦ ‖g s‖) '' Icc Tcut t) + eps := by
  let R_shift : ℝ := (2 * M₁ * ‖z₀‖ / eps + 1) ^ (1 / m) +
    2 * M₂ * Gall * (Tcut - t₀) / eps + 1
  have hR_pos : 0 < R_shift := by dsimp [R_shift]; positivity
  refine ⟨Tcut + R_shift, by linarith, fun t ht ↦ ?_⟩
  have ht₀t : t₀ ≤ t := by linarith
  have hct : Tcut ≤ t := by linarith
  have ht_sub_ge : 1 ≤ t - Tcut := by
    have : 0 ≤ (2 * M₁ * ‖z₀‖ / eps + 1) ^ (1 / m) := by positivity
    have : 0 ≤ 2 * M₂ * Gall * (Tcut - t₀) / eps := by positivity
    dsimp [R_shift] at ht; linarith
  rw [hvoc t ht₀t]
  have hhom : ‖z₀ * Complex.mittagLefflerOne (m : ℂ) (lam * ((t - t₀) ^ m : ℝ))‖ ≤ eps / 2 := by
    rw [norm_mul]
    have hpow_ge : 2 * M₁ * ‖z₀‖ / eps + 1 ≤ 1 + (t - t₀) ^ m := by
      have hbase : (2 * M₁ * ‖z₀‖ / eps + 1) ^ (1 / m) ≤ t - t₀ := by
        have hnonneg : 0 ≤ 2 * M₂ * Gall * (Tcut - t₀) / eps := by positivity
        dsimp [R_shift] at ht; linarith
      have hrpow := Real.rpow_le_rpow (by positivity) hbase hm0.le
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hm0.ne', Real.rpow_one] at hrpow
      linarith
    calc ‖z₀‖ * ‖Complex.mittagLefflerOne (m : ℂ) (lam * ((t - t₀) ^ m : ℝ))‖
        ≤ ‖z₀‖ * (M₁ / (1 + (t - t₀) ^ m)) :=
          mul_le_mul_of_nonneg_left (hML1 (t - t₀) (sub_nonneg.mpr ht₀t)) (norm_nonneg _)
      _ = (M₁ * ‖z₀‖) / (1 + (t - t₀) ^ m) := by ring
      _ ≤ (M₁ * ‖z₀‖) / (2 * M₁ * ‖z₀‖ / eps + 1) := by
          rcases eq_or_lt_of_le (norm_nonneg z₀) with hz0 | hz0
          · simp [← hz0]
          · exact div_le_div_of_nonneg_left (by positivity) (by positivity) hpow_ge
      _ ≤ eps / 2 := by
          rw [div_le_div_iff₀ (by positivity) zero_lt_two]
          have : 2 * M₁ * ‖z₀‖ / eps * eps = 2 * M₁ * ‖z₀‖ := div_mul_cancel₀ _ heps.ne'
          nlinarith
  have hm_re : 0 < (m : ℂ).re := by simpa using hm0
  have hnorm_k : ∀ s ∈ Ioo t₀ t,
      ‖((t - s) ^ (m - 1) : ℝ) •
        (Complex.mittagLeffler (m : ℂ) (m : ℂ) (lam * ((t - s) ^ m : ℝ)) * g s)‖ ≤
      (M₂ * Gall) * ((t - s) ^ (m - 1) / (1 + (t - s) ^ m) ^ 2) := by
    intro s hs
    have hts : 0 < t - s := sub_pos.mpr hs.2
    rw [norm_smul, norm_mul, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hts (m - 1)),
      ← mul_assoc]
    have h1 := mul_le_mul (hML2 (t - s) hts) (hg_bd s hs.1.le) (norm_nonneg _)
      (mul_nonneg hM₂.le (div_nonneg (Real.rpow_nonneg hts.le _) (sq_nonneg _)))
    linarith [show (M₂ * ((t - s) ^ (m - 1) / (1 + (t - s) ^ m) ^ 2)) * Gall =
      (M₂ * Gall) * ((t - s) ^ (m - 1) / (1 + (t - s) ^ m) ^ 2) by ring]
  have hint_k : IntegrableOn (fun s : ℝ ↦ ((t - s) ^ (m - 1) : ℝ) •
      (Complex.mittagLeffler (m : ℂ) (m : ℂ) (lam * ((t - s) ^ m : ℝ)) * g s)) (Ioo t₀ t) := by
    refine Integrable.mono'
      ((integrableOn_sub_rpow_div_one_add_rpow_sq_Ioo hm0 ht₀t le_rfl).const_mul (M₂ * Gall))
      ((((continuousOn_const (c := t) (s := Ioo t₀ t)).sub continuousOn_id).rpow_const
        (p := m - 1) (fun s hs ↦ Or.inl (sub_pos.mpr hs.2).ne')).smul
        (ContinuousOn.mul ((Complex.differentiable_mittagLeffler hm_re (m : ℂ)).continuous.comp
          (continuous_const.mul (Complex.continuous_ofReal.comp
            ((continuous_const.sub continuous_id).rpow_const fun _ ↦ Or.inr hm0.le)))).continuousOn
          (hg_cont.mono (Ioo_subset_Icc_self.trans Icc_subset_Ici_self)))
        |>.aestronglyMeasurable measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs; exact hnorm_k s hs
  have hpast : ‖∫ s in Ioo t₀ Tcut, ((t - s) ^ (m - 1) : ℝ) •
      (Complex.mittagLeffler (m : ℂ) (m : ℂ) (lam * ((t - s) ^ m : ℝ)) * g s)‖ ≤ eps / 2 := by
    refine (norm_integral_le_of_norm_le
      (integrableOn_const (C := M₂ * Gall * (t - Tcut)⁻¹) (hs := measure_Ioo_lt_top.ne)) (by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have hts_ge : 1 ≤ t - s := by linarith [hs.2]
      have hts_pos : 0 < t - s := by linarith
      have hker_le : (t - s) ^ (m - 1) / (1 + (t - s) ^ m) ^ 2 ≤ (t - Tcut)⁻¹ := by
        have hpow_ge1 : 1 ≤ (t - s) ^ m := Real.one_le_rpow hts_ge hm0.le
        have h1 := div_le_div_of_nonneg_left (a := (t - s) ^ (m - 1))
          (Real.rpow_nonneg hts_pos.le _) (by positivity)
          (by nlinarith : ((t - s) ^ m) ^ 2 ≤ (1 + (t - s) ^ m) ^ 2)
        have h2 : (t - s) ^ (m - 1) / ((t - s) ^ m) ^ 2 = (t - s) ^ (-m - 1) := by
          rw [← Real.rpow_natCast ((t - s) ^ m) 2, ← Real.rpow_mul hts_pos.le,
            ← Real.rpow_sub hts_pos]; congr 1; push_cast; ring
        have h3 : (t - s) ^ (-m - 1) ≤ (t - s) ^ (-1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hts_ge (by linarith)
        rw [Real.rpow_neg_one] at h3; rw [← h2] at h3
        exact h1.trans (h3.trans (inv_anti₀ (by linarith) (by linarith [hs.2])))
      exact (hnorm_k s ⟨hs.1, hs.2.trans_le hct⟩).trans
        (mul_le_mul_of_nonneg_left hker_le (by positivity)))).trans ?_
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le ht₀T,
      ← mul_assoc, mul_inv_le_iff₀ (by linarith)]
    have : 2 * M₂ * Gall * (Tcut - t₀) / eps * eps = 2 * M₂ * Gall * (Tcut - t₀) :=
      div_mul_cancel₀ _ heps.ne'
    have : 0 ≤ (2 * M₁ * ‖z₀‖ / eps + 1) ^ (1 / m) := by positivity
    dsimp [R_shift] at ht; nlinarith [heps, show 0 ≤ M₂ * Gall from by positivity]
  have hS_bdd : BddAbove ((fun s ↦ ‖g s‖) '' Icc Tcut t) :=
    (isCompact_Icc.image_of_continuousOn
      (ContinuousOn.norm (hg_cont.mono fun s hs ↦ ht₀T.trans hs.1))).bddAbove
  have htail := caputo_diag_conv_bound (g := g) hm0 hM₂.le hML2 hct le_rfl
    ((norm_nonneg _).trans (le_csSup hS_bdd ⟨Tcut, ⟨le_rfl, hct⟩, rfl⟩))
    fun s hs ↦ le_csSup hS_bdd ⟨s, ⟨hs.1.le, hs.2.le⟩, rfl⟩
  have hsplit : (∫ s in Ioo t₀ t, ((t - s) ^ (m - 1) : ℝ) •
        (Complex.mittagLeffler (m : ℂ) (m : ℂ) (lam * ((t - s) ^ m : ℝ)) * g s)) =
      (∫ s in Ioo t₀ Tcut, ((t - s) ^ (m - 1) : ℝ) •
        (Complex.mittagLeffler (m : ℂ) (m : ℂ) (lam * ((t - s) ^ m : ℝ)) * g s)) +
      (∫ s in Ioo Tcut t, ((t - s) ^ (m - 1) : ℝ) •
        (Complex.mittagLeffler (m : ℂ) (m : ℂ) (lam * ((t - s) ^ m : ℝ)) * g s)) := by
    rcases ht₀T.eq_or_lt with rfl | ht₀_lt
    · simp
    · rcases hct.eq_or_lt with rfl | hct_lt
      · simp
      · rw [(Ioo_union_Ico_eq_Ioo ht₀_lt hct_lt.le).symm,
          setIntegral_union
            (disjoint_left.mpr fun _ (h1 : _ ∈ Ioo t₀ Tcut) (h2 : _ ∈ Ico Tcut t) ↦
              not_lt_of_ge h2.1 h1.2) measurableSet_Ico
            (hint_k.mono_set (Ioo_subset_Ioo_right hct_lt.le))
            (hint_k.mono_set (Ico_subset_Ioo_left ht₀_lt)),
          integral_Ico_eq_integral_Ioo]
  rw [hsplit]
  have htri := (norm_add_le _ _).trans
    (add_le_add hhom ((norm_add_le _ _).trans (add_le_add hpast htail)))
  linarith

private lemma continuous_schurVec_coord {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℂ) (k : Fin n) :
    Continuous fun u : Fin n → ℝ ↦ schurVec Q u k := by
  change Continuous fun u : Fin n → ℝ ↦ ∑ j : Fin n, (star Q) k j * (u j : ℂ)
  induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_apply a))).add ih

private lemma continuousOn_upperTri_forcing {n : ℕ} {S : Set ℝ}
    (Q : Matrix (Fin n) (Fin n) ℂ) (T : Matrix (Fin n) (Fin n) ℂ)
    {y r : ℝ → (Fin n → ℝ)} (hy : ContinuousOn y S) (hr : ContinuousOn r S) (k : Fin n) :
    ContinuousOn (fun s ↦
      (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ k < j), T k j * schurVec Q (y s) j) +
        schurVec Q (r s) k) S := by
  refine ContinuousOn.add ?_ ((continuous_schurVec_coord Q k).comp_continuousOn hr)
  induction (Finset.univ.filter (fun j : Fin n ↦ k < j)) using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (continuousOn_const.mul ((continuous_schurVec_coord Q a).comp_continuousOn hy)).add ih

private lemma norm_upperTri_forcing_le {n : ℕ} {Q T : Matrix (Fin n) (Fin n) ℂ}
    {CQ CT Bsum Br : ℝ} (hCQ : 0 ≤ CQ) (hCT : 0 ≤ CT)
    (hCQ_bd : ∀ u : Fin n → ℝ, ‖schurVec Q u‖ ≤ CQ * ‖u‖)
    (hT_entry : ∀ i j : Fin n, ‖T i j‖ ≤ CT) (k : Fin n) {y_v r_v : Fin n → ℝ}
    (hsum_bd : ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ k < j), ‖schurVec Q y_v j‖ ≤ Bsum)
    (hr_bd : ‖r_v‖ ≤ Br) :
    ‖(∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ k < j), T k j * schurVec Q y_v j) +
      schurVec Q r_v k‖ ≤ CT * Bsum + CQ * Br := by
  have hsum : ‖∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ k < j), T k j * schurVec Q y_v j‖ ≤
      CT * Bsum := by
    calc ‖∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ k < j), T k j * schurVec Q y_v j‖
        ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ k < j), ‖T k j * schurVec Q y_v j‖ :=
          norm_sum_le _ _
      _ ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ k < j), CT * ‖schurVec Q y_v j‖ :=
          Finset.sum_le_sum fun j _ ↦ by
            rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hT_entry k j) (norm_nonneg _)
      _ = CT * ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ k < j), ‖schurVec Q y_v j‖ :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ CT * Bsum := mul_le_mul_of_nonneg_left hsum_bd hCT
  have hr_s : ‖schurVec Q r_v k‖ ≤ CQ * Br :=
    ((norm_le_pi_norm (schurVec Q r_v) k).trans (hCQ_bd r_v)).trans
      (mul_le_mul_of_nonneg_left hr_bd hCQ)
  exact (norm_add_le _ _).trans (add_le_add hsum hr_s)

private lemma exists_sectorial_linear_bounds {n : ℕ} {m : ℝ} (hm0 : 0 < m) (hm1 : m ≤ 1)
    (J : Matrix (Fin n) (Fin n) ℝ)
    (heig : ∀ lam : ℂ, Polynomial.aeval lam J.charpoly = 0 →
      lam ≠ 0 ∧ m * Real.pi / 2 < |Complex.arg lam|) :
    ∃ C₁ > 0, ∃ C₂ > 0,
      (∀ (t₀ T Rr : ℝ) (y₀ : Fin n → ℝ) (y r : ℝ → (Fin n → ℝ)),
        t₀ ≤ T → 0 ≤ Rr → ContinuousOn r (Icc t₀ T) → (∀ s ∈ Icc t₀ T, ‖r s‖ ≤ Rr) →
        IsCaputoIVPSolOn m (fun s v ↦ J.mulVec v + r s) t₀ T y₀ y →
        ∀ t ∈ Icc t₀ T, ‖y t‖ ≤ C₁ * ‖y₀‖ + C₂ * Rr) ∧
      (∀ (t₀ T₂ Br Rtail η : ℝ) (y₀ : Fin n → ℝ) (y r : ℝ → (Fin n → ℝ)),
        t₀ ≤ T₂ → 0 ≤ Br → 0 ≤ Rtail → 0 < η → ContinuousOn r (Ici t₀) →
        (∀ s ∈ Ici t₀, ‖r s‖ ≤ Br) → (∀ s ∈ Ici T₂, ‖r s‖ ≤ Rtail) →
        IsCaputoIVPSolIci m (fun s v ↦ J.mulVec v + r s) t₀ y₀ y →
        ∃ T₃ ≥ T₂, ∀ t ∈ Ici T₃, ‖y t‖ ≤ C₂ * Rtail + η) := by
  let JC : Matrix (Fin n) (Fin n) ℂ := J.map (algebraMap ℝ ℂ)
  obtain ⟨Q, hQ_mem, hT_tri⟩ := Matrix.exists_mem_unitaryGroup_isUpperTriangular JC
  let T : Matrix (Fin n) (Fin n) ℂ := star Q * JC * Q
  have hdiag_eig : ∀ k : Fin n, T k k ≠ 0 ∧ m * Real.pi / 2 < |Complex.arg (T k k)| := fun k ↦ by
    refine heig (T k k) ?_
    have hcp := Matrix.charpoly_eq_prod_of_mem_unitaryGroup_isUpperTriangular hQ_mem hT_tri
    rw [Polynomial.aeval_def, ← Polynomial.eval_map, ← Matrix.charpoly_map J (algebraMap ℝ ℂ),
      hcp, Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [T])
  let hML1_ex := fun k : Fin n ↦
    exists_norm_mittagLefflerOne_rpow_le hm0 hm1 (hdiag_eig k).1 (hdiag_eig k).2
  let hML2_ex := fun k : Fin n ↦
    exists_rpow_mul_norm_mittagLeffler_self_le hm0 hm1 (hdiag_eig k).1 (hdiag_eig k).2
  let M₁ : ℝ := (∑ k : Fin n, Classical.choose (hML1_ex k)) + 1
  let M₂ : ℝ := (∑ k : Fin n, Classical.choose (hML2_ex k)) + 1
  have hM₁_pos : 0 < M₁ := by
    have := Finset.sum_nonneg (s := Finset.univ) fun k _ ↦ (Classical.choose_spec (hML1_ex k)).1.le
    linarith
  have hM₂_pos : 0 < M₂ := by
    have := Finset.sum_nonneg (s := Finset.univ) fun k _ ↦ (Classical.choose_spec (hML2_ex k)).1.le
    linarith
  have hML1 : ∀ (k : Fin n) (r : ℝ), 0 ≤ r →
      ‖Complex.mittagLefflerOne (m : ℂ) (T k k * ((r ^ m : ℝ) : ℂ))‖ ≤ M₁ / (1 + r ^ m) := by
    intro k r hr
    have hk_le : Classical.choose (hML1_ex k) ≤ M₁ := by
      have hsum := Finset.single_le_sum (fun i _ ↦ (Classical.choose_spec (hML1_ex i)).1.le)
        (Finset.mem_univ k)
      dsimp [M₁]; linarith
    have hden : 0 ≤ 1 + r ^ m := by have := Real.rpow_nonneg hr m; positivity
    exact ((Classical.choose_spec (hML1_ex k)).2 r hr).trans (div_le_div_of_nonneg_right hk_le hden)
  have hML2 : ∀ (k : Fin n) (r : ℝ), 0 < r →
      r ^ (m - 1) * ‖Complex.mittagLeffler (m : ℂ) (m : ℂ) (T k k * ((r ^ m : ℝ) : ℂ))‖ ≤
        M₂ * (r ^ (m - 1) / (1 + r ^ m) ^ 2) := by
    intro k r hr
    have hk_le : Classical.choose (hML2_ex k) ≤ M₂ := by
      have hsum := Finset.single_le_sum (fun i _ ↦ (Classical.choose_spec (hML2_ex i)).1.le)
        (Finset.mem_univ k)
      dsimp [M₂]; linarith
    exact ((Classical.choose_spec (hML2_ex k)).2 r hr).trans
      (mul_le_mul_of_nonneg_right hk_le (div_nonneg (Real.rpow_nonneg hr.le _) (sq_nonneg _)))
  obtain ⟨CQ, hCQ_ge, hCQ_bd⟩ := schurVec_norm_bounds hQ_mem
  let CT : ℝ := (∑ i : Fin n, ∑ j : Fin n, ‖T i j‖) + 1
  have hCT_ge : 1 ≤ CT := by
    have : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, ‖T i j‖ :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    linarith
  have hT_entry : ∀ i j : Fin n, ‖T i j‖ ≤ CT := fun i j ↦ by
    have h1 := Finset.single_le_sum (fun j' _ ↦ norm_nonneg (T i j')) (Finset.mem_univ j)
    have h2 := Finset.single_le_sum (f := fun i' ↦ ∑ j' : Fin n, ‖T i' j'‖)
      (fun i' _ ↦ Finset.sum_nonneg fun j' _ ↦ norm_nonneg (T i' j')) (Finset.mem_univ i)
    linarith
  obtain ⟨W, hW_nn, hW⟩ := exists_triangular_weights ((M₂ / m) * CT) (by positivity)
  let Wsum : ℝ := (∑ j : Fin n, W j) + 1
  have hWsum_nn : 0 ≤ Wsum := by
    have := Finset.sum_nonneg (s := Finset.univ) fun j _ ↦ hW_nn j; dsimp [Wsum]; linarith
  let Btail : ℝ := (M₂ / m) * CT * (n : ℝ) + 1
  have hBtail_ge : 1 ≤ Btail := by
    have : 0 ≤ (M₂ / m) * CT * (n : ℝ) := by positivity
    dsimp [Btail]; linarith
  let C₁ : ℝ := CQ * Wsum * M₁ * CQ + 1
  let C₂ : ℝ := CQ * max Wsum (Btail ^ n) * (M₂ / m) * CQ + 1
  have hfin_part : ∀ (t₀ T_end Rr : ℝ) (y₀ : Fin n → ℝ) (y r : ℝ → (Fin n → ℝ)),
      t₀ ≤ T_end → 0 ≤ Rr → ContinuousOn r (Icc t₀ T_end) → (∀ s ∈ Icc t₀ T_end, ‖r s‖ ≤ Rr) →
      IsCaputoIVPSolOn m (fun s v ↦ J.mulVec v + r s) t₀ T_end y₀ y →
      ∀ t ∈ Icc t₀ T_end, ‖y t‖ ≤ C₁ * ‖y₀‖ + C₂ * Rr := by
    intro t₀ T_end Rr y₀ y r ht₀T hRr hr_cont hr_bd hsol t ht
    let a : Fin n → ℝ := fun k ↦ sSup ((fun s ↦ ‖schurVec Q (y s) k‖) '' Icc t₀ T_end)
    have ha_bdd : ∀ k : Fin n, BddAbove ((fun s ↦ ‖schurVec Q (y s) k‖) '' Icc t₀ T_end) :=
      fun k ↦ (isCompact_Icc.image_of_continuousOn
        ((continuous_schurVec_coord Q k).comp_continuousOn hsol.continuousOn).norm).bddAbove
    have ha_le : ∀ k : Fin n, ∀ s ∈ Icc t₀ T_end, ‖schurVec Q (y s) k‖ ≤ a k :=
      fun k s hs ↦ le_csSup (ha_bdd k) ⟨s, hs, rfl⟩
    have ha_nn : ∀ k : Fin n, 0 ≤ a k := fun k ↦ (norm_nonneg _).trans (ha_le k t₀ ⟨le_rfl, ht₀T⟩)
    let α : Fin n → ℝ := fun k ↦ M₁ * ‖schurVec Q y₀ k‖ + (M₂ / m) * (CQ * Rr)
    have hα_nn : ∀ k : Fin n, 0 ≤ α k := fun k ↦ by dsimp [α]; positivity
    have hrec : ∀ k : Fin n,
        a k ≤ α k + ((M₂ / m) * CT) * ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ k < j), a j := by
      intro k
      refine csSup_le ((nonempty_Icc.mpr ht₀T).image _) ?_
      rintro _ ⟨s, hs, rfl⟩
      let gk : ℝ → ℂ := fun u ↦
        (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ k < j), T k j * schurVec Q (y u) j) +
          schurVec Q (r u) k
      have hgk_cont : ContinuousOn gk (Icc t₀ T_end) :=
        continuousOn_upperTri_forcing Q T hsol.continuousOn hr_cont k
      have hvoc := (caputo_linear_variation_complex hm0 hm1 ht₀T hgk_cont).mp
        (schurVec_caputo_coord hm1 J hQ_mem hT_tri hsol k) s hs
      have hgk_bd : ∀ u ∈ Ioo t₀ s, ‖gk u‖ ≤
          CT * (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ k < j), a j) + CQ * Rr := fun u hu ↦
        norm_upperTri_forcing_le (by positivity) (by positivity) (fun v ↦ (hCQ_bd v).1) hT_entry k
          (Finset.sum_le_sum fun j _ ↦ ha_le j u ⟨hu.1.le, hu.2.le.trans hs.2⟩)
          (hr_bd u ⟨hu.1.le, hu.2.le.trans hs.2⟩)
      have hsum_a_nn : 0 ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ k < j), a j :=
        Finset.sum_nonneg fun j _ ↦ ha_nn j
      have hconv := caputo_diag_conv_bound (g := gk) hm0 (by positivity) (hML2 k) hs.1 le_rfl
        (by positivity) hgk_bd
      have hhom : ‖schurVec Q y₀ k *
          Complex.mittagLefflerOne (m : ℂ) (T k k * ((s - t₀) ^ m : ℝ))‖ ≤
          M₁ * ‖schurVec Q y₀ k‖ := by
        rw [norm_mul, mul_comm]
        refine mul_le_mul_of_nonneg_right ((hML1 k (s - t₀) (sub_nonneg.mpr hs.1)).trans ?_)
          (norm_nonneg _)
        exact div_le_self (by positivity) (by linarith [Real.rpow_nonneg (sub_nonneg.mpr hs.1) m])
      have htri := (norm_add_le _ _).trans (add_le_add hhom hconv)
      dsimp only; rw [hvoc]
      dsimp [α, T, JC, smul_eq_mul] at htri ⊢
      linarith [show (M₂ / m) * (CT *
        (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ k < j), a j) + CQ * Rr) =
        (M₂ / m) * (CQ * Rr) + ((M₂ / m) * CT) *
          ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ k < j), a j by ring]
    have hW_bound := hW a α ha_nn hα_nn hrec
    have hz_norm : ‖schurVec Q (y t)‖ ≤ Wsum * (M₁ * (CQ * ‖y₀‖) + (M₂ / m) * (CQ * Rr)) := by
      rw [pi_norm_le_iff_of_nonneg (by positivity)]; intro k
      calc ‖schurVec Q (y t) k‖ ≤ a k := ha_le k t ht
        _ ≤ ∑ j : Fin n, W j * α j := hW_bound k
        _ ≤ ∑ j : Fin n, W j * (M₁ * (CQ * ‖y₀‖) + (M₂ / m) * (CQ * Rr)) :=
            Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (by
              have hj := (norm_le_pi_norm (schurVec Q y₀) j).trans (hCQ_bd y₀).1
              dsimp [α]; nlinarith [hM₁_pos.le]) (hW_nn j)
        _ ≤ Wsum * (M₁ * (CQ * ‖y₀‖) + (M₂ / m) * (CQ * Rr)) := by
            rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right
              (by dsimp [Wsum]; linarith) (by positivity)
    have hy_le := (hCQ_bd (y t)).2.trans (mul_le_mul_of_nonneg_left hz_norm (by positivity))
    have hW_le_max : Wsum ≤ max Wsum (Btail ^ n) := le_max_left _ _
    dsimp [C₁, C₂]
    nlinarith [norm_nonneg y₀, mul_nonneg (by positivity : 0 ≤ CQ * (M₂ / m) * CQ) hRr]
  refine ⟨C₁, by positivity, C₂, by positivity, hfin_part, ?_⟩
  intro t₀ T₂ Br Rtail η y₀ y r ht₀T₂ hBr hRtail hη hr_cont hr_all hr_tail hsol
  let B_all : ℝ := C₁ * ‖y₀‖ + C₂ * Br
  have hB_all_nn : 0 ≤ B_all := (norm_nonneg _).trans (hfin_part t₀ t₀ Br y₀ y r le_rfl hBr
    (hr_cont.mono Icc_subset_Ici_self) (fun u hu ↦ hr_all u hu.1)
    (hsol.isCaputoIVPSolOn t₀) t₀ ⟨le_rfl, le_rfl⟩)
  have hy_bd : ∀ s ∈ Ici t₀, ‖y s‖ ≤ B_all := fun s (hs : t₀ ≤ s) ↦
    hfin_part t₀ s Br y₀ y r hs hBr (hr_cont.mono Icc_subset_Ici_self)
      (fun u hu ↦ hr_all u hu.1) (hsol.isCaputoIVPSolOn s) s ⟨hs, le_rfl⟩
  let Gall : ℝ := CT * ((n : ℝ) * (CQ * B_all)) + CQ * Br
  have hGall_nn : 0 ≤ Gall := by dsimp [Gall]; positivity
  let αtail : ℝ := (M₂ / m) * (CQ * Rtail)
  have hαtail_nn : 0 ≤ αtail := by dsimp [αtail]; positivity
  have hstep_tail : ∀ Tcut eps : ℝ, T₂ ≤ Tcut → 0 < eps →
      ∃ Tnext ≥ Tcut, ∀ (k : Fin n) (t : ℝ), Tnext ≤ t →
        ‖schurVec Q (y t) k‖ ≤ (M₂ / m) * sSup ((fun s ↦ ‖(∑ j ∈ Finset.univ.filter
          (fun j : Fin n ↦ k < j), T k j * schurVec Q (y s) j) + schurVec Q (r s) k‖) ''
          Icc Tcut t) + eps := by
    intro Tcut eps hTcut heps
    have h_ex : ∀ k : Fin n, ∃ Tk ≥ Tcut, ∀ t : ℝ, Tk ≤ t →
        ‖schurVec Q (y t) k‖ ≤ (M₂ / m) * sSup ((fun s ↦ ‖(∑ j ∈ Finset.univ.filter
          (fun j : Fin n ↦ k < j), T k j * schurVec Q (y s) j) + schurVec Q (r s) k‖) ''
          Icc Tcut t) + eps := by
      intro k
      let gk : ℝ → ℂ := fun s ↦
        (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ k < j), T k j * schurVec Q (y s) j) +
          schurVec Q (r s) k
      have hgk_cont : ContinuousOn gk (Ici t₀) :=
        continuousOn_upperTri_forcing Q T hsol.continuousOn hr_cont k
      have hgk_bd : ∀ s ∈ Ici t₀, ‖gk s‖ ≤ Gall := fun s hs ↦ by
        refine norm_upperTri_forcing_le (by positivity) (by positivity) (fun u ↦ (hCQ_bd u).1)
          hT_entry k ?_ (hr_all s hs)
        refine (Finset.sum_le_sum fun j _ ↦ ((norm_le_pi_norm (schurVec Q (y s)) j).trans
          (hCQ_bd (y s)).1).trans (mul_le_mul_of_nonneg_left (hy_bd s hs) (by positivity))).trans ?_
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right
          (by exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)) (by positivity)
      exact caputo_diag_tail_step hm0 hM₁_pos hM₂_pos hGall_nn (ht₀T₂.trans hTcut) heps
        (hML1 k) (hML2 k) hgk_cont hgk_bd fun t ht ↦
        (caputo_linear_variation_complex hm0 hm1 ht (hgk_cont.mono Icc_subset_Ici_self)).mp
          (schurVec_caputo_coord hm1 J hQ_mem hT_tri (hsol.isCaputoIVPSolOn t) k) t ⟨ht, le_rfl⟩
    let Tnext : ℝ := Tcut + ∑ k : Fin n, (Classical.choose (h_ex k) - Tcut)
    have hsum_nn : (0 : ℝ) ≤ ∑ k : Fin n, (Classical.choose (h_ex k) - Tcut) :=
      Finset.sum_nonneg fun k _ ↦ sub_nonneg.mpr (Classical.choose_spec (h_ex k)).1
    refine ⟨Tnext, by linarith, fun k t ht ↦ ?_⟩
    have hTk_le : Classical.choose (h_ex k) ≤ Tnext := by
      linarith [Finset.single_le_sum
        (fun i _ ↦ sub_nonneg.mpr (Classical.choose_spec (h_ex i)).1) (Finset.mem_univ k)]
    exact (Classical.choose_spec (h_ex k)).2 t (hTk_le.trans ht)
  have hind : ∀ d : ℕ, ∀ eps > 0, ∃ Td ≥ T₂, ∀ k : Fin n, n - 1 - k.val ≤ d →
      ∀ t ∈ Ici Td, ‖schurVec Q (y t) k‖ ≤ Btail ^ d * αtail + eps := by
    intro d; induction d with
    | zero =>
      intro eps heps
      obtain ⟨T₀, hT₀, hbound⟩ := hstep_tail T₂ eps le_rfl heps
      refine ⟨T₀, hT₀, fun k hk t ht ↦ ?_⟩
      have hemp : Finset.univ.filter (fun j : Fin n ↦ k < j) = ∅ := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false, not_lt]; have := j.isLt; have := k.isLt; omega
      have hsup_le : sSup ((fun s ↦ ‖(∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ k < j),
          T k j * schurVec Q (y s) j) + schurVec Q (r s) k‖) '' Icc T₂ t) ≤ CQ * Rtail := by
        refine csSup_le ((nonempty_Icc.mpr (hT₀.trans ht)).image _) ?_
        rintro _ ⟨s, hs, rfl⟩; simp only [hemp, Finset.sum_empty, zero_add]
        exact ((norm_le_pi_norm (schurVec Q (r s)) k).trans (hCQ_bd (r s)).1).trans
          (mul_le_mul_of_nonneg_left (hr_tail s hs.1) (by positivity))
      have hb := hbound k t ht
      have hmul := mul_le_mul_of_nonneg_left hsup_le (by positivity : 0 ≤ M₂ / m)
      simp only [pow_zero, one_mul, αtail]; linarith
    | succ d ih =>
      intro eps heps
      let scale : ℝ := (M₂ / m) * CT * (n : ℝ) + 1
      have hscale_pos : 0 < scale := by positivity
      obtain ⟨Tprev, hTprev, hprev⟩ := ih (eps / (2 * scale)) (by positivity)
      obtain ⟨Tnext, hTnext, hbound⟩ := hstep_tail Tprev (eps / 2) hTprev (by positivity)
      refine ⟨Tnext, hTprev.trans hTnext, fun k hk t ht ↦ ?_⟩
      have hsup_le : sSup ((fun s ↦ ‖(∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ k < j),
          T k j * schurVec Q (y s) j) + schurVec Q (r s) k‖) '' Icc Tprev t) ≤
          CT * ((n : ℝ) * (Btail ^ d * αtail + eps / (2 * scale))) + CQ * Rtail := by
        refine csSup_le ((nonempty_Icc.mpr (hTnext.trans ht)).image _) ?_
        rintro _ ⟨s, hs, rfl⟩
        refine norm_upperTri_forcing_le (by positivity) (by positivity)
          (fun u ↦ (hCQ_bd u).1) hT_entry k ?_ (hr_tail s (hTprev.trans hs.1))
        refine (Finset.sum_le_sum fun j hj ↦ ?_).trans (by
          rw [Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right
            (by exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)) (by positivity))
        have hkj : k.val < j.val := (Finset.mem_filter.mp hj).2
        have := j.isLt; have := k.isLt; exact hprev j (by omega) s hs.1
      have herr : (M₂ / m) * (CT * ((n : ℝ) * (eps / (2 * scale)))) ≤ eps / 2 := by
        have h1 : (M₂ / m) * CT * (n : ℝ) ≤ scale := by dsimp [scale]; linarith
        rw [show (M₂ / m) * (CT * ((n : ℝ) * (eps / (2 * scale)))) =
          ((M₂ / m) * CT * (n : ℝ)) / scale * (eps / 2) by ring_nf]
        exact mul_le_of_le_one_left (by positivity) ((div_le_one hscale_pos).mpr h1)
      have hpow : 1 + ((M₂ / m) * CT * (n : ℝ)) * Btail ^ d ≤ Btail ^ (d + 1) := by
        rw [pow_succ']; have h1 : 1 ≤ Btail ^ d := one_le_pow₀ hBtail_ge
        dsimp [Btail]; nlinarith [show 0 ≤ ((M₂ / m) * CT) * (n : ℝ) from by positivity]
      have hb := hbound k t ht
      have hmul := mul_le_mul_of_nonneg_left hsup_le (by positivity : 0 ≤ M₂ / m)
      have hpow_mul := mul_le_mul_of_nonneg_right hpow hαtail_nn
      dsimp [αtail] at hb hmul hpow_mul ⊢
      linarith [show (M₂ / m) * (CT * ((n : ℝ) * (Btail ^ d * ((M₂ / m) * (CQ * Rtail)) +
        eps / (2 * scale))) + CQ * Rtail) + eps / 2 =
        (1 + ((M₂ / m) * CT * (n : ℝ)) * Btail ^ d) * ((M₂ / m) * (CQ * Rtail)) +
          ((M₂ / m) * (CT * ((n : ℝ) * (eps / (2 * scale)))) + eps / 2) by ring]
  obtain ⟨T₃, hT₃, hfinal⟩ := hind n (η / CQ) (by positivity)
  refine ⟨T₃, hT₃, fun t ht ↦ ?_⟩
  have hz_norm : ‖schurVec Q (y t)‖ ≤ Btail ^ n * αtail + η / CQ := by
    rw [pi_norm_le_iff_of_nonneg (by positivity)]; intro k; exact hfinal k (by omega) t ht
  have h1 := (hCQ_bd (y t)).2.trans (mul_le_mul_of_nonneg_left hz_norm (by positivity))
  have heq : CQ * (Btail ^ n * αtail + η / CQ) =
      CQ * (Btail ^ n) * (M₂ / m) * CQ * Rtail + η := by
    dsimp [αtail]; field_simp [(by positivity : CQ ≠ 0)]
  have h2 : CQ * (Btail ^ n) * (M₂ / m) * CQ * Rtail ≤
      CQ * max Wsum (Btail ^ n) * (M₂ / m) * CQ * Rtail := by gcongr; exact le_max_right _ _
  dsimp [C₂]; linarith

private lemma caputo_ici_norm_le_of_step {n : ℕ} {t₀ ρ : ℝ} {xstar : Fin n → ℝ}
    {x : ℝ → Fin n → ℝ} (hx_cont : ContinuousOn x (Ici t₀))
    (hx₀ : ‖x t₀ - xstar‖ < ρ)
    (hstep : ∀ T ∈ Ici t₀, (∀ s ∈ Icc t₀ T, ‖x s - xstar‖ ≤ ρ) → ‖x T - xstar‖ < ρ) :
    ∀ t ∈ Ici t₀, ‖x t - xstar‖ < ρ := by
  let S : Set ℝ := {T ∈ Ici t₀ | ∀ s ∈ Icc t₀ T, ‖x s - xstar‖ ≤ ρ}
  have hS_cl : IsClosed S := by
    rw [← isSeqClosed_iff_isClosed]; intro u T hu hu_lim
    refine ⟨isClosed_Ici.mem_of_tendsto hu_lim (Eventually.of_forall fun k ↦ (hu k).1), ?_⟩
    intro s hs; rcases hs.2.eq_or_lt with rfl | hst
    · have hlim : Tendsto (fun k ↦ ‖x (u k) - xstar‖) atTop (𝓝 ‖x s - xstar‖) :=
        ((hx_cont s hs.1).sub continuousWithinAt_const).norm.tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hu_lim
            (Eventually.of_forall fun k ↦ (hu k).1))
      exact le_of_tendsto' hlim fun k ↦ (hu k).2 (u k) ⟨(hu k).1, le_rfl⟩
    · obtain ⟨k, hk⟩ := (hu_lim.eventually_const_lt hst).exists
      exact (hu k).2 s ⟨hs.1, hk.le⟩
  have hS_sub : Ici t₀ ⊆ S := by
    let Uopen : Set ℝ := Iio t₀ ∪ S
    have hU_open : IsOpen Uopen := by
      rw [isOpen_iff_mem_nhds]; intro T hT
      rcases hT with hT_lt | hT_S
      · exact Filter.mem_of_superset (Iio_mem_nhds hT_lt) fun _ h ↦ Or.inl h
      · have hT_lt := hstep T hT_S.1 hT_S.2
        obtain ⟨δT, hδT, hδT_spec⟩ := Metric.continuousOn_iff.mp hx_cont T hT_S.1
          ((ρ - ‖x T - xstar‖) / 2) (by linarith)
        refine Filter.mem_of_superset (Metric.ball_mem_nhds T hδT) fun T' hT' ↦ ?_
        by_cases hT't₀ : t₀ ≤ T'
        · refine Or.inr ⟨hT't₀, fun s hs ↦ ?_⟩
          rcases le_or_gt s T with hsT | hsT
          · exact hT_S.2 s ⟨hs.1, hsT⟩
          · have hdist : dist s T < δT := by
              have hT'lt : T' - T < δT := by
                have h := Metric.mem_ball.mp hT'; rw [Real.dist_eq, abs_lt] at h; exact h.2
              rw [Real.dist_eq, abs_of_pos (by linarith)]; linarith [hs.2]
            have hxs := hδT_spec s (hT_S.1.trans hsT.le) hdist
            rw [dist_eq_norm] at hxs
            have htri : ‖x s - xstar‖ ≤ ‖x s - x T‖ + ‖x T - xstar‖ := by
              simpa [sub_add_sub_cancel] using norm_add_le (x s - x T) (x T - xstar)
            linarith
        · exact Or.inl (not_le.mp hT't₀)
    have hsub := isConnected_Ici.isPreconnected.subset_of_closure_inter_subset hU_open
      ⟨t₀, Set.self_mem_Ici, Or.inr ⟨Set.self_mem_Ici, fun s hs ↦ by
        rw [le_antisymm hs.2 hs.1]; exact hx₀.le⟩⟩
      (fun T ⟨hT_cl, hT_ici⟩ ↦ by
        have hmem : T ∈ Iic t₀ ∪ S := (isClosed_Iic.union hS_cl).closure_subset
          (closure_mono (fun z (hz : z ∈ Uopen) ↦ hz.elim (fun h : z < t₀ ↦ Or.inl h.le) Or.inr)
            hT_cl)
        rcases hmem with hle | hS
        · have hT_eq : T = t₀ := le_antisymm hle hT_ici
          exact Or.inr ⟨hT_ici, fun s hs ↦ by
            rw [hT_eq] at hs; rw [le_antisymm hs.2 hs.1]; exact hx₀.le⟩
        · exact Or.inr hS)
    intro t ht; rcases hsub ht with hlt | hS
    · exact absurd ht (not_le.mpr hlt)
    · exact hS
  exact fun t ht ↦ hstep t ht (hS_sub ht).2

private lemma riemannLiouvilleIntegral_holder_bound {n : ℕ} {m t₀ t₁ t₂ M : ℝ}
    (hm0 : 0 < m) (hm1 : m ≤ 1) (ht₀₁ : t₀ ≤ t₁) (ht₁₂ : t₁ ≤ t₂) (hM : 0 ≤ M)
    {h : ℝ → (Fin n → ℝ)} (hh_cont : ContinuousOn h (Icc t₀ t₂))
    (hh_bd : ∀ s ∈ Icc t₀ t₂, ‖h s‖ ≤ M) :
    ‖riemannLiouvilleIntegral m t₀ h t₂ - riemannLiouvilleIntegral m t₀ h t₁‖ ≤
      (2 * M / Real.Gamma (m + 1)) * (t₂ - t₁) ^ m := by
  have hG : 0 < Real.Gamma m := Real.Gamma_pos_of_pos hm0
  have hG1 : 0 < Real.Gamma (m + 1) := Real.Gamma_pos_of_pos (by linarith)
  rcases ht₁₂.eq_or_lt with rfl | ht₁_lt_t₂
  · simp [Real.zero_rpow hm0.ne']
  · rcases ht₀₁.eq_or_lt with rfl | ha_lt_t₁
    · rw [riemannLiouvilleIntegral_same, sub_zero]
      linarith [norm_riemannLiouvilleIntegral_le hm0 ht₁_lt_t₂.le
          (fun s hs ↦ hh_bd s (Ioo_subset_Icc_self hs)),
        show 0 ≤ M * (t₂ - t₀) ^ m / Real.Gamma (m + 1) by positivity,
        show (2 * M / Real.Gamma (m + 1)) * (t₂ - t₀) ^ m =
          2 * (M * (t₂ - t₀) ^ m / Real.Gamma (m + 1)) by ring]
    · have hint_all : IntegrableOn
          (fun s ↦ ((t₂ - s) ^ (m - 1) / Real.Gamma m) • h s) (Ioo t₀ t₂) :=
        riemannLiouvilleIntegrable_iff.mp (ContinuousOn.riemannLiouvilleIntegrable hm0 hh_cont)
      have hsplit : riemannLiouvilleIntegral m t₀ h t₂ =
          (∫ s in Ioo t₀ t₁, ((t₂ - s) ^ (m - 1) / Real.Gamma m) • h s) +
            riemannLiouvilleIntegral m t₁ h t₂ := by
        rw [riemannLiouvilleIntegral_def, (Ioo_union_Ico_eq_Ioo ha_lt_t₁ ht₁_lt_t₂.le).symm,
          setIntegral_union
            (disjoint_left.mpr fun _ (h1 : _ ∈ Ioo t₀ t₁) (h2 : _ ∈ Ico t₁ t₂) ↦
              not_lt_of_ge h2.1 h1.2) measurableSet_Ico
            (hint_all.mono_set (Ioo_subset_Ioo_right ht₁_lt_t₂.le))
            (hint_all.mono_set (Ico_subset_Ioo_left ha_lt_t₁)),
          integral_Ico_eq_integral_Ioo, ← riemannLiouvilleIntegral_def]
      have hi₁ : IntegrableOn (fun s : ℝ ↦ (t₁ - s) ^ (m - 1)) (Ioo t₀ t₁) :=
        (intervalIntegrable_iff_integrableOn_Ioo_of_le ha_lt_t₁.le).mp
          (intervalIntegrable_sub_rpow_of_le hm0)
      have hi₂ : IntegrableOn (fun s : ℝ ↦ (t₂ - s) ^ (m - 1)) (Ioo t₀ t₁) :=
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le (ha_lt_t₁.trans ht₁_lt_t₂).le).mp
          (intervalIntegrable_sub_rpow_of_le hm0)).mono_set (Ioo_subset_Ioo_right ht₁_lt_t₂.le)
      have hbound1 : ‖(∫ s in Ioo t₀ t₁, ((t₂ - s) ^ (m - 1) / Real.Gamma m) • h s) -
          riemannLiouvilleIntegral m t₀ h t₁‖ ≤ M * (t₂ - t₁) ^ m / Real.Gamma (m + 1) := by
        rw [riemannLiouvilleIntegral_def,
          ← integral_sub (hint_all.mono_set (Ioo_subset_Ioo_right ht₁_lt_t₂.le))
            (riemannLiouvilleIntegrable_iff.mp (ContinuousOn.riemannLiouvilleIntegrable hm0
              (hh_cont.mono (Icc_subset_Icc_right ht₁_lt_t₂.le))))]
        have h1 : ‖∫ s in Ioo t₀ t₁,
              (((t₂ - s) ^ (m - 1) / Real.Gamma m) • h s -
                ((t₁ - s) ^ (m - 1) / Real.Gamma m) • h s)‖ ≤
            ∫ s in Ioo t₀ t₁, (M / Real.Gamma m) * ((t₁ - s) ^ (m - 1) - (t₂ - s) ^ (m - 1)) := by
          refine norm_integral_le_of_norm_le ((hi₁.sub hi₂).const_mul _) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
          have hrpow : (t₂ - s) ^ (m - 1) ≤ (t₁ - s) ^ (m - 1) :=
            Real.rpow_le_rpow_of_nonpos (sub_pos.mpr hs.2) (by linarith) (by linarith)
          rw [← sub_smul, ← sub_div, norm_smul, Real.norm_eq_abs,
            abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hG.le)]
          have hneg_le : -(((t₂ - s) ^ (m - 1) - (t₁ - s) ^ (m - 1)) / Real.Gamma m) ≤
              ((t₁ - s) ^ (m - 1) - (t₂ - s) ^ (m - 1)) / Real.Gamma m := le_of_eq (by ring)
          calc -(((t₂ - s) ^ (m - 1) - (t₁ - s) ^ (m - 1)) / Real.Gamma m) * ‖h s‖
              ≤ (((t₁ - s) ^ (m - 1) - (t₂ - s) ^ (m - 1)) / Real.Gamma m) * M :=
                mul_le_mul hneg_le (hh_bd s ⟨hs.1.le, hs.2.le.trans ht₁_lt_t₂.le⟩)
                  (norm_nonneg _) (div_nonneg (sub_nonneg.mpr hrpow) hG.le)
            _ = (M / Real.Gamma m) * ((t₁ - s) ^ (m - 1) - (t₂ - s) ^ (m - 1)) := by ring
        have hrpow_mono : (t₁ - t₀) ^ m ≤ (t₂ - t₀) ^ m :=
          Real.rpow_le_rpow (sub_nonneg.mpr ha_lt_t₁.le) (by linarith) hm0.le
        calc ‖∫ s in Ioo t₀ t₁,
                (((t₂ - s) ^ (m - 1) / Real.Gamma m) • h s -
                  ((t₁ - s) ^ (m - 1) / Real.Gamma m) • h s)‖
            ≤ ∫ s in Ioo t₀ t₁, (M / Real.Gamma m) * ((t₁ - s) ^ (m - 1) - (t₂ - s) ^ (m - 1)) := h1
          _ = (M / Real.Gamma m) * (((t₁ - t₀) ^ m - ((t₂ - t₀) ^ m - (t₂ - t₁) ^ m)) / m) := by
              rw [integral_const_mul, integral_sub hi₁ hi₂,
                integral_sub_rpow_Ioo_eq hm0 ha_lt_t₁.le,
                integral_sub_rpow_Ioo_eq hm0 ha_lt_t₁.le, sub_self, Real.zero_rpow hm0.ne']
              ring
          _ ≤ (M / Real.Gamma m) * ((t₂ - t₁) ^ m / m) := by gcongr; linarith
          _ = M * (t₂ - t₁) ^ m / Real.Gamma (m + 1) := by
              rw [Real.Gamma_add_one hm0.ne']; field_simp [hm0.ne', hG.ne']
      have hbound2 := norm_riemannLiouvilleIntegral_le hm0 ht₁_lt_t₂.le
        (fun s hs ↦ hh_bd s ⟨ha_lt_t₁.le.trans hs.1.le, hs.2.le⟩)
      rw [hsplit, add_sub_right_comm]
      exact (norm_add_le _ _).trans (by
        linarith [add_le_add hbound1 hbound2, show (2 * M / Real.Gamma (m + 1)) * (t₂ - t₁) ^ m =
          M * (t₂ - t₁) ^ m / Real.Gamma (m + 1) + M * (t₂ - t₁) ^ m / Real.Gamma (m + 1) by ring])

private lemma holderContinuous_of_rpow_le {n : ℕ} {m L_H : ℝ} (hm0 : 0 < m) (hLH : 0 < L_H)
    {u : ℝ → (Fin n → ℝ)} (hu : ∀ t₁ t₂ : ℝ, ‖u t₁ - u t₂‖ ≤ L_H * |t₁ - t₂| ^ m) :
    Continuous u := by
  rw [Metric.continuous_iff]; intro t₁ ε hε
  refine ⟨(ε / L_H) ^ (1 / m), by positivity, fun t₂ ht ↦ ?_⟩
  have hd : |t₂ - t₁| < (ε / L_H) ^ (1 / m) := by simpa [Real.dist_eq] using ht
  have hp := Real.rpow_lt_rpow (abs_nonneg _) hd hm0
  rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hm0.ne', Real.rpow_one] at hp
  rw [dist_eq_norm]; exact (hu t₂ t₁).trans_lt
    ((mul_lt_mul_of_pos_left hp hLH).trans_eq (mul_div_cancel₀ ε hLH.ne'))

private lemma exists_global_caputo_of_continuous_bounded {n : ℕ} {m t₀ M : ℝ}
    (hm0 : 0 < m) (hm1 : m ≤ 1) (hM : 0 < M)
    {g : (Fin n → ℝ) → (Fin n → ℝ)} (hg_cont : Continuous g)
    (hg_bd : ∀ v, ‖g v‖ ≤ M) (x₀ : Fin n → ℝ) :
    ∃ x : ℝ → (Fin n → ℝ), IsCaputoIVPSolIci m (fun _ ↦ g) t₀ x₀ x := by
  have hG1 : 0 < Real.Gamma (m + 1) := Real.Gamma_pos_of_pos (by linarith)
  let L_H : ℝ := 2 * M / Real.Gamma (m + 1); have hLH : 0 < L_H := by positivity
  have hfin : ∀ k : ℕ, ∃ x_k : ℝ → (Fin n → ℝ),
      (∀ t : ℝ, ‖x_k t - x₀‖ ≤ L_H * (max (t - t₀) 0) ^ m) ∧
      (∀ t₁ t₂ : ℝ, ‖x_k t₁ - x_k t₂‖ ≤ L_H * |t₁ - t₂| ^ m) ∧
      ∀ t ∈ Icc t₀ (t₀ + (k : ℝ)),
        x_k t = x₀ + riemannLiouvilleIntegral m t₀ (fun s ↦ g (x_k s)) t := by
    intro k
    let a : ℝ := (k : ℝ) + 1; have ha : 0 < a := by dsimp [a]; positivity
    let b : ℝ := M * a ^ m / Real.Gamma (m + 1) + 1; have hb : 0 < b := by dsimp [b]; positivity
    have ha_b : a ≤ (b * Real.Gamma (m + 1) / M) ^ (1 / m) := by
      have h1 : a ^ m ≤ b * Real.Gamma (m + 1) / M := by
        rw [le_div_iff₀ hM]; dsimp [b]; nlinarith [div_mul_cancel₀ (M * a ^ m) hG1.ne']
      calc a = (a ^ m) ^ (1 / m) := by
            rw [← Real.rpow_mul ha.le, mul_one_div_cancel hm0.ne', Real.rpow_one]
        _ ≤ (b * Real.Gamma (m + 1) / M) ^ (1 / m) :=
            Real.rpow_le_rpow (by positivity) h1 (by positivity)
    obtain ⟨u, hu_sol, _⟩ := exists_isCaputoIVPSolOn_of_continuousOn
      (F := fun _ v ↦ g v) (x₀ := x₀) hm0 hm1 hb hM ha le_rfl ha_b
      (hg_cont.comp continuous_snd).continuousOn (fun _ _ v _ ↦ hg_bd v)
    let T : ℝ := t₀ + (k : ℝ)
    have ht₀T : t₀ ≤ T := by dsimp [T]; linarith [Nat.cast_nonneg (α := ℝ) k]
    have hTa : T ≤ t₀ + a := by dsimp [T, a]; linarith
    let clamp : ℝ → ℝ := fun s ↦ max t₀ (min s T)
    have hclamp_mem : ∀ s : ℝ, clamp s ∈ Icc t₀ T :=
      fun s ↦ ⟨le_max_left _ _, max_le ht₀T (min_le_right _ _)⟩
    have hclamp_eq : ∀ s ∈ Icc t₀ T, clamp s = s := fun s hs ↦ by
      dsimp [clamp]; rw [min_eq_left hs.2, max_eq_right hs.1]
    have hvol : ∀ t ∈ Icc t₀ T,
        u t = x₀ + riemannLiouvilleIntegral m t₀ (fun s ↦ g (u s)) t := fun t ht ↦
      hu_sol.eq_add_riemannLiouvilleIntegral hm0 hm1
        (hg_cont.comp_continuousOn hu_sol.continuousOn) t ⟨ht.1, ht.2.trans hTa⟩
    have hholder : ∀ t₁ t₂ : ℝ, t₁ ∈ Icc t₀ T → t₂ ∈ Icc t₀ T →
        ‖u t₁ - u t₂‖ ≤ L_H * |t₁ - t₂| ^ m := by
      have hle : ∀ s₁ s₂ : ℝ, s₁ ∈ Icc t₀ T → s₂ ∈ Icc t₀ T → s₁ ≤ s₂ →
          ‖u s₂ - u s₁‖ ≤ L_H * (s₂ - s₁) ^ m := by
        intro s₁ s₂ hs₁ hs₂ hs₁₂
        rw [hvol s₂ hs₂, hvol s₁ hs₁, add_sub_add_left_eq_sub]
        exact riemannLiouvilleIntegral_holder_bound hm0 hm1 hs₁.1 hs₁₂ hM.le
          ((hg_cont.comp_continuousOn hu_sol.continuousOn).mono
            (Icc_subset_Icc_right (hs₂.2.trans hTa))) (fun _ _ ↦ hg_bd _)
      intro t₁ t₂ ht₁ ht₂; rcases le_total t₁ t₂ with h12 | h21
      · simpa [norm_sub_rev, abs_of_nonpos (sub_nonpos.mpr h12)] using hle t₁ t₂ ht₁ ht₂ h12
      · simpa [abs_of_nonneg (sub_nonneg.mpr h21)] using hle t₂ t₁ ht₂ ht₁ h21
    refine ⟨fun t ↦ u (clamp t), fun t ↦ ?_, fun t₁ t₂ ↦ ?_, fun t ht ↦ ?_⟩
    · have h0 := hholder (clamp t) t₀ (hclamp_mem t) (left_mem_Icc.mpr ht₀T)
      rw [hu_sol.init, abs_of_nonneg (sub_nonneg.mpr (hclamp_mem t).1)] at h0
      have hle : clamp t - t₀ ≤ max (t - t₀) 0 := by
        dsimp [clamp]; rcases le_total t t₀ with h | h
        · rw [min_eq_left (h.trans ht₀T), max_eq_left h]; simp [sub_nonpos.mpr h]
        · rw [max_eq_right (le_min h ht₀T)]; linarith [min_le_left t T, le_max_left (t - t₀) 0]
      exact h0.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (sub_nonneg.mpr (hclamp_mem t).1) hle hm0.le) hLH.le)
    · have hlip : LipschitzWith 1 clamp :=
        ((LipschitzWith.const t₀).max (LipschitzWith.id.min (LipschitzWith.const T))).weaken
          (by norm_num)
      have hclamp_lip : |clamp t₁ - clamp t₂| ≤ |t₁ - t₂| := by
        simpa [Real.norm_eq_abs] using hlip.norm_sub_le t₁ t₂
      exact (hholder (clamp t₁) (clamp t₂) (hclamp_mem t₁) (hclamp_mem t₂)).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) hclamp_lip hm0.le) hLH.le)
    · dsimp only; rw [hclamp_eq t ht, hvol t ht]; congr 1
      exact riemannLiouvilleIntegral_congr fun s hs ↦ by
        rw [hclamp_eq s ⟨hs.1.le, hs.2.le.trans ht.2⟩]
  obtain ⟨u_rat, _, φ_sub, hφ_mono, hu_tend⟩ :=
    (isCompact_pi_infinite (ι := ℚ) fun q ↦
      isCompact_closedBall x₀ (L_H * (max ((q : ℝ) - t₀) 0) ^ m)).tendsto_subseq fun k q ↦ by
      rw [Metric.mem_closedBall, dist_eq_norm]; exact (Classical.choose_spec (hfin k)).1 q
  have hcauchy : ∀ t : ℝ, CauchySeq (fun j ↦ Classical.choose (hfin (φ_sub j)) t) := by
    intro t; rw [Metric.cauchySeq_iff]; intro ε hε
    obtain ⟨q, hq⟩ := Rat.denseRange_cast.exists_dist_lt t
      (show 0 < (ε / (3 * L_H)) ^ (1 / m) by positivity)
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp ((tendsto_pi_nhds.mp hu_tend q).cauchySeq)
      (ε / 3) (by positivity)
    have hq_bd : ∀ k : ℕ,
        dist (Classical.choose (hfin k) t) (Classical.choose (hfin k) q) < ε / 3 := fun k ↦ by
      have hd : |t - (q : ℝ)| < (ε / (3 * L_H)) ^ (1 / m) := by simpa [Real.dist_eq] using hq
      have hp := Real.rpow_lt_rpow (abs_nonneg _) hd hm0
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hm0.ne', Real.rpow_one] at hp
      rw [dist_eq_norm]; exact ((Classical.choose_spec (hfin k)).2.1 t q).trans_lt
        ((mul_lt_mul_of_pos_left hp hLH).trans_eq (by field_simp [hLH.ne']))
    refine ⟨N, fun i hi j hj ↦ (dist_triangle4 _ (Classical.choose (hfin (φ_sub i)) q)
      (Classical.choose (hfin (φ_sub j)) q) _).trans_lt ?_⟩
    have h2 : dist (Classical.choose (hfin (φ_sub i)) q)
        (Classical.choose (hfin (φ_sub j)) q) < ε / 3 := hN i hi j hj
    have h3 : dist (Classical.choose (hfin (φ_sub j)) q)
        (Classical.choose (hfin (φ_sub j)) t) < ε / 3 := by rw [dist_comm]; exact hq_bd (φ_sub j)
    linarith [hq_bd (φ_sub i), h2, h3]
  let x : ℝ → (Fin n → ℝ) := fun t ↦ limUnder atTop (fun j ↦ Classical.choose (hfin (φ_sub j)) t)
  have hx_tend : ∀ t : ℝ, Tendsto (fun j ↦ Classical.choose (hfin (φ_sub j)) t) atTop (𝓝 (x t)) :=
    fun t ↦ tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete (hcauchy t))
  have hx_cont : Continuous x := holderContinuous_of_rpow_le hm0 hLH fun t₁ t₂ ↦
    le_of_tendsto_of_tendsto' ((hx_tend t₁).sub (hx_tend t₂)).norm tendsto_const_nhds
      fun j ↦ (Classical.choose_spec (hfin (φ_sub j))).2.1 t₁ t₂
  refine ⟨x, isCaputoIVPSolIci_of_volterra hm0 hm1
    (hg_cont.comp hx_cont).continuousOn fun t ht ↦ ?_⟩
  obtain ⟨K₀, hK₀⟩ := exists_nat_ge (t - t₀)
  have h_ev : ∀ᶠ j in atTop, Classical.choose (hfin (φ_sub j)) t =
      x₀ + riemannLiouvilleIntegral m t₀ (fun s ↦ g (Classical.choose (hfin (φ_sub j)) s)) t :=
    eventually_atTop.mpr ⟨K₀, fun j hj ↦ (Classical.choose_spec (hfin (φ_sub j))).2.2 t ⟨ht, by
      have h1 : (K₀ : ℝ) ≤ (φ_sub j : ℝ) := Nat.cast_le.mpr (hj.trans (hφ_mono.id_le j)); linarith⟩⟩
  have h_int_tend : Tendsto (fun j ↦
      riemannLiouvilleIntegral m t₀ (fun s ↦ g (Classical.choose (hfin (φ_sub j)) s)) t)
      atTop (𝓝 (riemannLiouvilleIntegral m t₀ (fun s ↦ g (x s)) t)) := by
    simp only [riemannLiouvilleIntegral_def]
    refine tendsto_integral_of_dominated_convergence
      (fun s : ℝ ↦ (M / Real.Gamma m) * (t - s) ^ (m - 1))
      (fun j ↦ (riemannLiouvilleIntegrable_iff.mp ((hg_cont.comp (holderContinuous_of_rpow_le hm0
        hLH (Classical.choose_spec (hfin (φ_sub j))).2.1)).continuousOn.riemannLiouvilleIntegrable
        hm0)).aestronglyMeasurable)
      (((intervalIntegrable_iff_integrableOn_Ioo_of_le ht).mp
        (intervalIntegrable_sub_rpow_of_le hm0)).const_mul _) (fun j ↦ ?_) ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have hG : 0 < Real.Gamma m := Real.Gamma_pos_of_pos hm0
      rw [norm_smul, Real.norm_eq_abs,
        abs_of_pos (div_pos (Real.rpow_pos_of_pos (sub_pos.mpr hs.2) _) hG)]
      exact (mul_le_mul_of_nonneg_left (hg_bd _)
        (div_nonneg (Real.rpow_nonneg (sub_pos.mpr hs.2).le (m - 1)) hG.le)).trans_eq (by ring)
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s _
      exact tendsto_const_nhds.smul (hg_cont.continuousAt.tendsto.comp (hx_tend s))
  exact tendsto_nhds_unique (hx_tend t)
    ((tendsto_const_nhds.add h_int_tend).congr' (h_ev.mono fun _ h ↦ h.symm))

/-- **Matignon's sectorial linearization stability theorem**: for an autonomous Caputo fractional
differential equation $({}^C D_{t_0^+}^m x)(t) = f(x(t))$ of order $m \in (0, 1]$ on an open set
$U \subseteq \mathbb{R}^n$, if $x^* \in U$ is an equilibrium ($f(x^*) = 0$) where $f$ is continuous
on $U$ and Fréchet differentiable at $x^*$ with Jacobian $J = D f(x^*)$ whose eigenvalues
$\lambda \in \mathbb{C}$ all satisfy $\lambda \ne 0$ and $|\arg(\lambda)| > m \pi / 2$, then $x^*$
is both Lyapunov stable and locally asymptotically stable in $U$. -/
public theorem isCaputoAsymptoticallyStable_of_hasFDerivAt_sectorial {n : ℕ} {m t₀ : ℝ}
    (hm0 : 0 < m) (hm1 : m ≤ 1)
    {U : Set (Fin n → ℝ)} (hU : IsOpen U) {xstar : Fin n → ℝ} (hxstar : xstar ∈ U)
    {f : (Fin n → ℝ) → (Fin n → ℝ)} (hf_cont : ContinuousOn f U) (hf_eq : f xstar = 0)
    {J : Matrix (Fin n) (Fin n) ℝ}
    (hf_deriv : HasFDerivAt f (LinearMap.toContinuousLinearMap J.mulVecLin) xstar)
    (heig : ∀ lam : ℂ, Polynomial.aeval lam J.charpoly = 0 →
      lam ≠ 0 ∧ m * Real.pi / 2 < |Complex.arg lam|) :
    IsCaputoLyapunovStableOn m f t₀ U xstar ∧ IsCaputoAsymptoticallyStable m f t₀ U xstar := by
  obtain ⟨C₁₀, _, C₂, hC₂, hlin_fin, hlin_tail⟩ := exists_sectorial_linear_bounds hm0 hm1 J heig
  let C₁ : ℝ := max C₁₀ 1
  have hC₁_ge : 1 ≤ C₁ := le_max_right _ _; have hC₁ : 0 < C₁ := by positivity
  let η₀ : ℝ := 1 / (4 * C₂); have hη₀ : 0 < η₀ := by positivity
  obtain ⟨r₁, hr₁, hball_U⟩ := Metric.isOpen_iff.mp hU xstar hxstar
  obtain ⟨r₂, hr₂, hlittle⟩ := Metric.mem_nhds_iff.mp
    ((hasFDerivAt_iff_isLittleO_nhds_zero.mp hf_deriv).def hη₀)
  let ρ : ℝ := min (r₁ / 2) (r₂ / 2); have hρ : 0 < ρ := by positivity
  have hρ_U : Metric.closedBall xstar ρ ⊆ U := fun v hv ↦ hball_U
    (lt_of_le_of_lt hv (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr₁)))
  have hrem : ∀ v ∈ Metric.closedBall xstar ρ,
      ‖f v - J.mulVec (v - xstar)‖ ≤ η₀ * ‖v - xstar‖ := fun v hv ↦ by
    have hv_lt : v - xstar ∈ Metric.ball 0 r₂ := by
      rw [Metric.mem_ball, dist_zero_right]
      have h1 : ‖v - xstar‖ ≤ ρ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hv
      exact lt_of_le_of_lt h1 (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hr₂))
    simpa [hf_eq] using hlittle hv_lt
  let retract : (Fin n → ℝ) → (Fin n → ℝ) :=
    fun v ↦ xstar + (min 1 (ρ / max ‖v - xstar‖ ρ)) • (v - xstar)
  have hret_cont : Continuous retract :=
    continuous_const.add ((continuous_const.min (continuous_const.div
      ((continuous_id.sub continuous_const).norm.max continuous_const)
      fun v ↦ (lt_of_lt_of_le hρ (le_max_right _ _)).ne')).smul
      (continuous_id.sub continuous_const))
  have hret_mem : ∀ v, retract v ∈ Metric.closedBall xstar ρ := fun v ↦ by
    simp only [Metric.mem_closedBall, dist_eq_norm, retract, add_sub_cancel_left, norm_smul]
    rw [Real.norm_of_nonneg (le_min zero_le_one (by positivity))]
    calc min 1 (ρ / max ‖v - xstar‖ ρ) * ‖v - xstar‖
        ≤ (ρ / max ‖v - xstar‖ ρ) * max ‖v - xstar‖ ρ :=
          mul_le_mul (min_le_right _ _) (le_max_left _ _) (norm_nonneg _) (by positivity)
      _ = ρ := div_mul_cancel₀ ρ (lt_of_lt_of_le hρ (le_max_right _ _)).ne'
  have hret_id : ∀ v ∈ Metric.closedBall xstar ρ, retract v = v := fun v hv ↦ by
    rw [Metric.mem_closedBall, dist_eq_norm] at hv; simp [retract, max_eq_right hv, div_self hρ.ne']
  let g : (Fin n → ℝ) → (Fin n → ℝ) := fun v ↦ f (retract v)
  have hg_cont : Continuous g := hf_cont.comp_continuous hret_cont fun v ↦ hρ_U (hret_mem v)
  obtain ⟨M₀, hM₀⟩ :=
    (isCompact_closedBall xstar ρ).exists_bound_of_continuousOn (hf_cont.mono hρ_U)
  let M : ℝ := max M₀ 1; have hM : 0 < M := by positivity
  have hg_bd : ∀ v, ‖g v‖ ≤ M := fun v ↦ (hM₀ _ (hret_mem v)).trans (le_max_left _ _)
  have hshift_on : ∀ {T : ℝ} {x : ℝ → Fin n → ℝ}, t₀ ≤ T →
      IsCaputoIVPSolOn m (fun _ ↦ g) t₀ T (x t₀) x →
      IsCaputoIVPSolOn m (fun s v ↦ J.mulVec v + (g (x s) - J.mulVec (x s - xstar)))
        t₀ T (x t₀ - xstar) (fun s ↦ x s - xstar) := fun {T x} ht₀T hgx ↦ by
    have hcomp_cont : ContinuousOn
        (fun s ↦ J.mulVec (x s - xstar) + (g (x s) - J.mulVec (x s - xstar))) (Icc t₀ T) := by
      have heq : (fun s ↦ J.mulVec (x s - xstar) + (g (x s) - J.mulVec (x s - xstar))) =
          fun s ↦ g (x s) := by ext s; exact add_sub_cancel _ _
      rw [heq]; exact hg_cont.comp_continuousOn hgx.continuousOn
    refine isCaputoIVPSolOn_of_volterra hm0 hm1 ht₀T hcomp_cont fun s hs ↦ ?_
    have hv := hgx.eq_add_riemannLiouvilleIntegral hm0 hm1
      (hg_cont.comp_continuousOn hgx.continuousOn) s hs
    rw [riemannLiouvilleIntegral_congr (g := fun u ↦ g (x u)) fun u _ ↦ add_sub_cancel _ _, hv]
    abel
  have hrem_g : ∀ {v : Fin n → ℝ}, ‖v - xstar‖ ≤ ρ →
      ‖g v - J.mulVec (v - xstar)‖ ≤ η₀ * ‖v - xstar‖ := fun {v} hv ↦ by
    have hv_mem : v ∈ Metric.closedBall xstar ρ := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hv
    simpa [g, hret_id _ hv_mem] using hrem _ hv_mem
  have hlin_g_step : ∀ {r : ℝ}, 2 * C₁ * r ≤ ρ → ∀ {x : ℝ → Fin n → ℝ},
      ContinuousOn x (Ici t₀) → dist (x t₀) xstar < r →
      (∀ T ∈ Ici t₀, (∀ s ∈ Icc t₀ T, ‖x s - xstar‖ ≤ ρ) →
        IsCaputoIVPSolOn m (fun _ ↦ g) t₀ T (x t₀) x) →
      ∀ t ∈ Ici t₀, ‖x t - xstar‖ ≤ (4 / 3) * C₁ * dist (x t₀) xstar := by
    intro r hrρ x hx_cont hx₀ hseg t ht
    have hr_cont : ∀ T ∈ Ici t₀,
        ContinuousOn (fun s ↦ g (x s) - J.mulVec (x s - xstar)) (Icc t₀ T) := fun T _ ↦
      (hg_cont.comp_continuousOn (hx_cont.mono Icc_subset_Ici_self)).sub
        (J.mulVecLin.toContinuousLinearMap.continuous.comp_continuousOn
          ((hx_cont.mono Icc_subset_Ici_self).sub continuousOn_const))
    have hC₁_le : C₁₀ * ‖x t₀ - xstar‖ ≤ C₁ * dist (x t₀) xstar := by
      rw [dist_eq_norm]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
    have hlt_all : ∀ s ∈ Ici t₀, ‖x s - xstar‖ < ρ :=
      caputo_ici_norm_le_of_step hx_cont (by
        rw [← dist_eq_norm]; exact hx₀.trans_le ((le_mul_of_one_le_left
          (dist_nonneg.trans hx₀.le) (show (1 : ℝ) ≤ 2 * C₁ by linarith)).trans hrρ))
        fun T hT hball_T ↦ by
        have hfin_T := hlin_fin t₀ T (η₀ * ρ) (x t₀ - xstar) (fun s ↦ x s - xstar)
          (fun s ↦ g (x s) - J.mulVec (x s - xstar)) hT (by positivity) (hr_cont T hT)
          (fun s hs ↦ (hrem_g (hball_T s hs)).trans
            (mul_le_mul_of_nonneg_left (hball_T s hs) hη₀.le))
          (hshift_on hT (hseg T hT hball_T)) T ⟨hT, le_rfl⟩
        have hC₂_le : C₂ * (η₀ * ρ) = (1 / 4) * ρ := by dsimp only [η₀]; field_simp [hC₂.ne']
        have hdist_lt : C₁ * dist (x t₀) xstar < C₁ * r := mul_lt_mul_of_pos_left hx₀ hC₁
        linarith
    have hball_t : ∀ s ∈ Icc t₀ t, ‖x s - xstar‖ ≤ ρ := fun s hs ↦ (hlt_all s hs.1).le
    let MT : ℝ := sSup ((fun s ↦ ‖x s - xstar‖) '' Icc t₀ t)
    have hMT_bdd : BddAbove ((fun s ↦ ‖x s - xstar‖) '' Icc t₀ t) :=
      (isCompact_Icc.image_of_continuousOn
        ((hx_cont.mono Icc_subset_Ici_self).sub continuousOn_const).norm).bddAbove
    have hMT_le : ∀ s ∈ Icc t₀ t, ‖x s - xstar‖ ≤ MT := fun s hs ↦ le_csSup hMT_bdd ⟨s, hs, rfl⟩
    have hMT_nn : 0 ≤ MT := (norm_nonneg _).trans (hMT_le t₀ ⟨le_rfl, ht⟩)
    have hfin_MT : MT ≤ C₁ * dist (x t₀) xstar + (1 / 4) * MT := by
      refine csSup_le ((nonempty_Icc.mpr ht).image _) ?_
      rintro _ ⟨s, hs, rfl⟩
      have h1 := hlin_fin t₀ t (η₀ * MT) (x t₀ - xstar) (fun u ↦ x u - xstar)
        (fun u ↦ g (x u) - J.mulVec (x u - xstar)) ht (by positivity) (hr_cont t ht)
        (fun u hu ↦ (hrem_g (hball_t u hu)).trans (mul_le_mul_of_nonneg_left (hMT_le u hu) hη₀.le))
        (hshift_on ht (hseg t ht hball_t)) s hs
      have hC₂_le : C₂ * (η₀ * MT) = (1 / 4) * MT := by dsimp only [η₀]; field_simp [hC₂.ne']
      linarith
    exact (hMT_le t ⟨ht, le_rfl⟩).trans (by linarith)
  have hsol_f_to_g : ∀ {r : ℝ}, 2 * C₁ * r ≤ ρ → ∀ {x : ℝ → Fin n → ℝ},
      IsCaputoIVPSolIci m (fun _ ↦ f) t₀ (x t₀) x → (∀ t ∈ Ici t₀, x t ∈ U) →
      dist (x t₀) xstar < r →
      IsCaputoIVPSolIci m (fun _ ↦ g) t₀ (x t₀) x ∧ ∀ t ∈ Ici t₀, ‖x t - xstar‖ ≤ ρ := by
    intro r hrρ x hsol hxU hx₀
    have hball_ρ : ∀ t ∈ Ici t₀, x t ∈ Metric.closedBall xstar ρ := fun t ht ↦ by
      rw [Metric.mem_closedBall, dist_eq_norm]
      have hball := hlin_g_step hrρ hsol.continuousOn hx₀ (fun T hT hball_T ↦ by
        refine isCaputoIVPSolOn_of_volterra hm0 hm1 hT
          (hg_cont.comp_continuousOn (hsol.continuousOn.mono Icc_subset_Ici_self)) fun t ht ↦ ?_
        have hv := (hsol.isCaputoIVPSolOn T).eq_add_riemannLiouvilleIntegral hm0 hm1
          (hf_cont.comp (hsol.continuousOn.mono Icc_subset_Ici_self) fun s hs ↦ hxU s hs.1) t ht
        rw [riemannLiouvilleIntegral_congr (g := fun s ↦ g (x s)) fun s hs ↦ by
          have hxs : x s ∈ Metric.closedBall xstar ρ := by
            simpa [Metric.mem_closedBall, dist_eq_norm] using
              hball_T s ⟨hs.1.le, hs.2.le.trans ht.2⟩
          simp [g, hret_id _ hxs]] at hv
        exact hv) t ht
      nlinarith [dist_nonneg (x := x t₀) (y := xstar)]
    refine ⟨isCaputoIVPSolIci_of_volterra hm0 hm1 (hg_cont.comp_continuousOn hsol.continuousOn)
      fun t ht ↦ ?_, fun t ht ↦ by simpa [Metric.mem_closedBall, dist_eq_norm] using hball_ρ t ht⟩
    have hv := (hsol.isCaputoIVPSolOn t).eq_add_riemannLiouvilleIntegral hm0 hm1
      (hf_cont.comp (hsol.continuousOn.mono Icc_subset_Ici_self) fun s hs ↦ hxU s hs.1)
      t ⟨ht, le_rfl⟩
    rw [riemannLiouvilleIntegral_congr (g := fun s ↦ g (x s)) fun s hs ↦ by
      simp [g, hret_id _ (hball_ρ s hs.1.le)]] at hv; exact hv
  have hlyap : IsCaputoLyapunovStableOn m f t₀ U xstar := by
    refine ⟨hxstar, hf_eq, fun ε hε ↦ ?_⟩
    let δ : ℝ := min (ρ / (2 * C₁)) (ε / (2 * C₁)); have hδ : 0 < δ := by positivity
    have hδρ : 2 * C₁ * δ ≤ ρ :=
      (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)).trans_eq
        (mul_div_cancel₀ ρ (by positivity))
    have hδε : 2 * C₁ * δ ≤ ε :=
      (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans_eq
        (mul_div_cancel₀ ε (by positivity))
    refine ⟨δ, hδ, fun v hv ↦ hρ_U (Metric.mem_closedBall.mpr
      ((Metric.mem_ball.mp hv).le.trans (by nlinarith [hδρ, hC₁_ge]))),
      fun x₀ hx₀ ↦ ?_, fun x hsol hxU hx₀ t ht ↦ ?_⟩
    · obtain ⟨x, hsol_g⟩ := exists_global_caputo_of_continuous_bounded hm0 hm1 hM hg_cont hg_bd x₀
      have hsol_gx : IsCaputoIVPSolIci m (fun _ ↦ g) t₀ (x t₀) x := by
        rw [hsol_g.init]; exact hsol_g
      have hball_x : ∀ t ∈ Ici t₀, x t ∈ Metric.closedBall xstar ρ := fun t ht ↦ by
        rw [Metric.mem_closedBall, dist_eq_norm]
        have hx₀' : dist (x t₀) xstar < δ := by rw [hsol_g.init]; exact Metric.mem_ball.mp hx₀
        have := hlin_g_step hδρ hsol_gx.continuousOn hx₀'
          (fun T _ _ ↦ hsol_gx.isCaputoIVPSolOn T) t ht
        nlinarith [dist_nonneg (x := x t₀) (y := xstar)]
      refine ⟨x, isCaputoIVPSolIci_of_volterra hm0 hm1
        (hf_cont.comp hsol_g.continuousOn fun t ht ↦ hρ_U (hball_x t ht)) fun t ht ↦ ?_,
        fun t ht ↦ hρ_U (hball_x t ht)⟩
      have hv := (hsol_g.isCaputoIVPSolOn t).eq_add_riemannLiouvilleIntegral hm0 hm1
        (hg_cont.comp_continuousOn (hsol_g.continuousOn.mono Icc_subset_Ici_self)) t ⟨ht, le_rfl⟩
      rw [riemannLiouvilleIntegral_congr (g := fun s ↦ f (x s)) fun s hs ↦ by
        simp [g, hret_id _ (hball_x s hs.1.le)]] at hv; exact hv
    · obtain ⟨hsol_g, _⟩ := hsol_f_to_g hδρ hsol hxU hx₀
      rw [dist_eq_norm]
      have := hlin_g_step hδρ hsol_g.continuousOn hx₀
        (fun T _ _ ↦ hsol_g.isCaputoIVPSolOn T) t ht
      nlinarith [dist_nonneg (x := x t₀) (y := xstar), hδε]
  refine ⟨hlyap, hlyap, ρ / (2 * C₁), by positivity, fun v hv ↦ hρ_U (Metric.mem_closedBall.mpr
    ((Metric.mem_ball.mp hv).le.trans (div_le_self hρ.le (by linarith)))),
    fun x hsol hxU hx₀ ↦ ?_⟩
  obtain ⟨hsol_g, hglob_ρ⟩ :=
    hsol_f_to_g (by rw [mul_div_cancel₀ ρ (by positivity)]) hsol hxU hx₀
  let y : ℝ → (Fin n → ℝ) := fun t ↦ x t - xstar
  let r_fn : ℝ → (Fin n → ℝ) := fun t ↦ g (x t) - J.mulVec (y t)
  have hsol_y : IsCaputoIVPSolIci m (fun s v ↦ J.mulVec v + r_fn s) t₀ (x t₀ - xstar) y :=
    isCaputoIVPSolIci_iff_forall_isCaputoIVPSolOn.mpr fun T hT ↦
      hshift_on hT.le (hsol_g.isCaputoIVPSolOn T)
  have hr_cont_Ici : ContinuousOn r_fn (Ici t₀) :=
    (hg_cont.comp_continuousOn hsol_g.continuousOn).sub
      (J.mulVecLin.toContinuousLinearMap.continuous.comp_continuousOn
        (hsol_g.continuousOn.sub continuousOn_const))
  have hgeom : ∀ k : ℕ, ∃ Tk ≥ t₀, ∀ t ∈ Ici Tk, ‖y t‖ ≤ (3 / 4 : ℝ) ^ k * ρ := by
    intro k; induction k with
    | zero => exact ⟨t₀, le_rfl, fun t ht ↦ by simpa [y] using hglob_ρ t ht⟩
    | succ k ih =>
      obtain ⟨Tk, hTk, hTk_bd⟩ := ih
      obtain ⟨Tk1, hTk1, hTk1_bd⟩ := hlin_tail t₀ Tk (η₀ * ρ) (η₀ * ((3 / 4 : ℝ) ^ k * ρ))
        ((1 / 2 : ℝ) * ((3 / 4 : ℝ) ^ k * ρ)) (x t₀ - xstar) y r_fn hTk (by positivity)
        (by positivity) (by positivity) hr_cont_Ici
        (fun s hs ↦ (hrem_g (hglob_ρ s hs)).trans (mul_le_mul_of_nonneg_left (hglob_ρ s hs) hη₀.le))
        (fun s hs ↦ (hrem_g (hglob_ρ s (hTk.trans hs))).trans
          (mul_le_mul_of_nonneg_left (hTk_bd s hs) hη₀.le)) hsol_y
      refine ⟨Tk1, hTk.trans hTk1, fun t ht ↦ ?_⟩
      have hC₂_eq : C₂ * (η₀ * ((3 / 4 : ℝ) ^ k * ρ)) = (1 / 4 : ℝ) * ((3 / 4 : ℝ) ^ k * ρ) := by
        dsimp only [η₀]; field_simp [hC₂.ne']
      linarith [hTk1_bd t ht, show (3 / 4 : ℝ) ^ (k + 1) * ρ =
        (1 / 4 : ℝ) * ((3 / 4 : ℝ) ^ k * ρ) + (1 / 2 : ℝ) * ((3 / 4 : ℝ) ^ k * ρ) by
          rw [pow_succ']; ring]
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one (show 0 < ε / ρ by positivity)
    (by norm_num : (3 / 4 : ℝ) < 1)
  obtain ⟨TK, _, hTK_bd⟩ := hgeom K
  refine ⟨TK, fun t ht ↦ ?_⟩
  rw [dist_eq_norm]; exact (hTK_bd t ht).trans_lt
    ((mul_lt_mul_of_pos_right hK hρ).trans_eq (div_mul_cancel₀ ε hρ.ne'))

end MatignonStability
end PaperLib.ODE
