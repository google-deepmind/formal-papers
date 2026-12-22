module

public import PaperLib.Optimization.GameTheory.VariationalInequality
public import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Generalized $\alpha$-Symmetric $(L_0, L_1)$-Lipschitz Operators

Segment-supremum $\alpha$-symmetric $(L_0, L_1)$-Lipschitz continuity for operators $F : E \to E$
on subsets of real normed and inner product spaces, compactness and supremum attainment along
line segments, monotonicity and exponent-reduction properties, Fréchet-derivative criteria,
global segment-free exponential ($\alpha = 1$) and polynomial ($\alpha \in (0, 1)$) growth
bounds via uniform segment subdivision, pointwise compatibility bounds for strongly monotone
operators, and explicit separation witnesses.

## Main declarations

- **Core predicate & segment attainment**: `MonotoneOperator.IsL0L1LipschitzOn`,
  `MonotoneOperator.isL0L1LipschitzOn_def`, `MonotoneOperator.isL0L1LipschitzOn_iff`,
  `MonotoneOperator.nonempty_norm_rpow_segment`,
  `MonotoneOperator.IsL0L1LipschitzOn.bddAbove_norm_rpow_segment`,
  `MonotoneOperator.IsL0L1LipschitzOn.sSup_norm_rpow_segment_nonneg`,
  `MonotoneOperator.IsL0L1LipschitzOn.exists_mem_segment_eq_sSup`,
  `MonotoneOperator.IsL0L1LipschitzOn.exists_mem_Icc_eq_sSup`.
- **Closure, monotonicity & derivative criteria**: `MonotoneOperator.IsL0L1LipschitzOn.mono`,
  `MonotoneOperator.IsL0L1LipschitzOn.subset`,
  `MonotoneOperator.isL0L1LipschitzOn_of_lipschitzOnWith`,
  `MonotoneOperator.IsL0L1LipschitzOn.to_one`,
  `MonotoneOperator.isL0L1LipschitzOn_of_hasFDerivWithinAt`,
  `MonotoneOperator.isL0L1LipschitzOn_of_hasFDerivAt`.
- **Sublinear-exponent constants & global growth bounds**: `MonotoneOperator.l0l1Exp`,
  `MonotoneOperator.l0l1K0`, `MonotoneOperator.l0l1K1`, `MonotoneOperator.l0l1K2`,
  `MonotoneOperator.l0l1K2_eq_one_div_sub`,
  `MonotoneOperator.IsL0L1LipschitzOn.localLipschitz_le_mul_exp`,
  `MonotoneOperator.IsL0L1LipschitzOn.norm_sub_le_exp`,
  `MonotoneOperator.IsL0L1LipschitzOn.norm_sub_le_exp_sub_one_div`,
  `MonotoneOperator.IsL0L1LipschitzOn.norm_le_exp`,
  `MonotoneOperator.IsL0L1LipschitzOn.norm_sub_le_rpow`,
  `MonotoneOperator.IsL0L1LipschitzOn.norm_le_rpow`.
- **Strong monotonicity lower bounds & witnesses**:
  `MonotoneOperator.IsL0L1LipschitzOn.le_of_isStronglyMonotoneOperatorOn_one`,
  `MonotoneOperator.IsL0L1LipschitzOn.le_of_isStronglyMonotoneOperatorOn_lt_one`,
  `MonotoneOperator.isL0L1LipschitzOn_Ici_sq`, `MonotoneOperator.not_lipschitzOnWith_Ici_sq`,
  `MonotoneOperator.isL0L1LipschitzOn_univ_exp`,
  `MonotoneOperator.not_isL0L1LipschitzOn_univ_exp_sq`.

## References

* Ezra Greenberg, Nicolas Loizou, *Extragradient and Past Extragradient Methods for
  $(L_0,L_1)$-Lipschitz Variational Inequalities*, arXiv:2610.16886 (2026) (source licensed
  under CC BY 4.0).
-/

public section

open Filter Finset Set
open scoped NNReal RealInnerProductSpace Topology

namespace MonotoneOperator

/-! ### Core Predicate and Segment Supremum Attainment -/

section NormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- An operator $F : E \to E$ is $\alpha$-symmetric $(L_0, L_1)$-Lipschitz on $U \subseteq E$ if
$0 < \alpha \le 1$, $L_0 \ge 0$, $L_1 \ge 0$, $F$ is continuous on $U$, and for all $x, y \in U$,
$\|F(x) - F(y)\| \le (L_0 + L_1 \sup_{u \in [x, y]} \|F(u)\|^\alpha) \|x - y\|$. -/
def IsL0L1LipschitzOn (U : Set E) (α L₀ L₁ : ℝ) (F : E → E) : Prop :=
  0 < α ∧ α ≤ 1 ∧ 0 ≤ L₀ ∧ 0 ≤ L₁ ∧ ContinuousOn F U ∧
    ∀ x ∈ U, ∀ y ∈ U,
      ‖F x - F y‖ ≤ (L₀ + L₁ * sSup ((fun u ↦ ‖F u‖ ^ α) '' segment ℝ x y)) * ‖x - y‖

theorem isL0L1LipschitzOn_def (U : Set E) (α L₀ L₁ : ℝ) (F : E → E) :
    IsL0L1LipschitzOn U α L₀ L₁ F =
      (0 < α ∧ α ≤ 1 ∧ 0 ≤ L₀ ∧ 0 ≤ L₁ ∧ ContinuousOn F U ∧
        ∀ x ∈ U, ∀ y ∈ U,
          ‖F x - F y‖ ≤ (L₀ + L₁ * sSup ((fun u ↦ ‖F u‖ ^ α) '' segment ℝ x y)) * ‖x - y‖) := by
  rfl

@[simp, grind =]
theorem isL0L1LipschitzOn_iff {U : Set E} {α L₀ L₁ : ℝ} {F : E → E} :
    IsL0L1LipschitzOn U α L₀ L₁ F ↔
      0 < α ∧ α ≤ 1 ∧ 0 ≤ L₀ ∧ 0 ≤ L₁ ∧ ContinuousOn F U ∧
        ∀ x ∈ U, ∀ y ∈ U,
          ‖F x - F y‖ ≤ (L₀ + L₁ * sSup ((fun u ↦ ‖F u‖ ^ α) '' segment ℝ x y)) * ‖x - y‖ := by
  rfl

/-- Positivity of the exponent $\alpha$ for an $\alpha$-symmetric $(L_0, L_1)$-Lipschitz map. -/
theorem IsL0L1LipschitzOn.alpha_pos {U : Set E} {α L₀ L₁ : ℝ} {F : E → E}
    (hF : IsL0L1LipschitzOn U α L₀ L₁ F) : 0 < α := hF.1

/-- Upper bound $\alpha \le 1$ on the exponent of an $\alpha$-symmetric $(L_0, L_1)$-Lipschitz
map. -/
theorem IsL0L1LipschitzOn.alpha_le_one {U : Set E} {α L₀ L₁ : ℝ} {F : E → E}
    (hF : IsL0L1LipschitzOn U α L₀ L₁ F) : α ≤ 1 := hF.2.1

/-- Nonnegativity of $L_0$ for an $\alpha$-symmetric $(L_0, L_1)$-Lipschitz map. -/
theorem IsL0L1LipschitzOn.L0_nonneg {U : Set E} {α L₀ L₁ : ℝ} {F : E → E}
    (hF : IsL0L1LipschitzOn U α L₀ L₁ F) : 0 ≤ L₀ := hF.2.2.1

/-- Nonnegativity of $L_1$ for an $\alpha$-symmetric $(L_0, L_1)$-Lipschitz map. -/
theorem IsL0L1LipschitzOn.L1_nonneg {U : Set E} {α L₀ L₁ : ℝ} {F : E → E}
    (hF : IsL0L1LipschitzOn U α L₀ L₁ F) : 0 ≤ L₁ := hF.2.2.2.1

/-- Continuity on $U$ of an $\alpha$-symmetric $(L_0, L_1)$-Lipschitz map. -/
theorem IsL0L1LipschitzOn.continuousOn {U : Set E} {α L₀ L₁ : ℝ} {F : E → E}
    (hF : IsL0L1LipschitzOn U α L₀ L₁ F) : ContinuousOn F U := hF.2.2.2.2.1

/-- Segment-supremum Lipschitz bound for $x, y \in U$. -/
theorem IsL0L1LipschitzOn.norm_sub_le {U : Set E} {α L₀ L₁ : ℝ} {F : E → E}
    (hF : IsL0L1LipschitzOn U α L₀ L₁ F) {x y : E} (hx : x ∈ U) (hy : y ∈ U) :
    ‖F x - F y‖ ≤ (L₀ + L₁ * sSup ((fun u ↦ ‖F u‖ ^ α) '' segment ℝ x y)) * ‖x - y‖ :=
  hF.2.2.2.2.2 x hx y hy

private lemma isCompact_segment_real (x y : E) : IsCompact (segment ℝ x y) := by
  rw [segment_eq_image]; exact isCompact_Icc.image (by fun_prop)

private lemma bddAbove_norm_rpow_segment_of_continuousOn {U : Set E} {F : E → E} {α : ℝ}
    (hU : Convex ℝ U) (hcont : ContinuousOn F U) (hα : 0 ≤ α) {x y : E}
    (hx : x ∈ U) (hy : y ∈ U) :
    BddAbove ((fun u ↦ ‖F u‖ ^ α) '' segment ℝ x y) := by
  have hc : ContinuousOn (fun u ↦ ‖F u‖ ^ α) (segment ℝ x y) :=
    (hcont.mono (hU.segment_subset hx hy)).norm.rpow_const (fun _ _ ↦ Or.inr hα)
  exact ((isCompact_segment_real x y).image_of_continuousOn hc).bddAbove

/-- The image of $u \mapsto \|F(u)\|^\alpha$ along any closed segment $[x, y]$ is nonempty. -/
theorem nonempty_norm_rpow_segment (F : E → E) (α : ℝ) (x y : E) :
    ((fun u ↦ ‖F u‖ ^ α) '' segment ℝ x y).Nonempty :=
  ⟨‖F x‖ ^ α, x, left_mem_segment ℝ x y, rfl⟩

/-- On a convex domain $U$, the set $\{\|F(u)\|^\alpha : u \in [x, y]\}$ is bounded above for any
$x, y \in U$. -/
theorem IsL0L1LipschitzOn.bddAbove_norm_rpow_segment {U : Set E} {α L₀ L₁ : ℝ} {F : E → E}
    (hF : IsL0L1LipschitzOn U α L₀ L₁ F) (hU : Convex ℝ U) {x y : E} (hx : x ∈ U) (hy : y ∈ U) :
    BddAbove ((fun u ↦ ‖F u‖ ^ α) '' segment ℝ x y) :=
  bddAbove_norm_rpow_segment_of_continuousOn hU hF.continuousOn hF.alpha_pos.le hx hy

/-- On a convex domain $U$, the supremum of $\|F(u)\|^\alpha$ over $[x, y]$ is nonnegative for
$x, y \in U$. -/
theorem IsL0L1LipschitzOn.sSup_norm_rpow_segment_nonneg {U : Set E} {α L₀ L₁ : ℝ} {F : E → E}
    (hF : IsL0L1LipschitzOn U α L₀ L₁ F) (hU : Convex ℝ U) {x y : E} (hx : x ∈ U) (hy : y ∈ U) :
    0 ≤ sSup ((fun u ↦ ‖F u‖ ^ α) '' segment ℝ x y) :=
  le_csSup_of_le (hF.bddAbove_norm_rpow_segment hU hx hy) ⟨x, left_mem_segment ℝ x y, rfl⟩
    (by positivity)

/-- On a convex domain $U$, the supremum $\sup_{w \in [x, y]} \|F(w)\|^\alpha$ is attained at a
point $u \in [x, y]$. -/
theorem IsL0L1LipschitzOn.exists_mem_segment_eq_sSup {U : Set E} {α L₀ L₁ : ℝ} {F : E → E}
    (hF : IsL0L1LipschitzOn U α L₀ L₁ F) (hU : Convex ℝ U) {x y : E} (hx : x ∈ U) (hy : y ∈ U) :
    ∃ u ∈ segment ℝ x y, ‖F u‖ ^ α = sSup ((fun w ↦ ‖F w‖ ^ α) '' segment ℝ x y) := by
  have hc : ContinuousOn (fun u ↦ ‖F u‖ ^ α) (segment ℝ x y) :=
    (hF.continuousOn.mono (hU.segment_subset hx hy)).norm.rpow_const
      (fun _ _ ↦ Or.inr hF.alpha_pos.le)
  obtain ⟨u, hu, hmax⟩ :=
    (isCompact_segment_real x y).exists_isMaxOn ⟨x, left_mem_segment ℝ x y⟩ hc
  refine ⟨u, hu, le_antisymm (le_csSup (hF.bddAbove_norm_rpow_segment hU hx hy) ⟨u, hu, rfl⟩) ?_⟩
  refine csSup_le (nonempty_norm_rpow_segment F α x y) ?_
  rintro _ ⟨w, hw, rfl⟩; exact hmax hw

/-- On a convex domain $U$, the segment supremum $\sup_{w \in [x, y]} \|F(w)\|^\alpha$ is attained
at an affine combination $\theta x + (1 - \theta) y$ with $\theta \in [0, 1]$. -/
theorem IsL0L1LipschitzOn.exists_mem_Icc_eq_sSup {U : Set E} {α L₀ L₁ : ℝ} {F : E → E}
    (hF : IsL0L1LipschitzOn U α L₀ L₁ F) (hU : Convex ℝ U) {x y : E} (hx : x ∈ U) (hy : y ∈ U) :
    ∃ θ ∈ Set.Icc (0 : ℝ) 1,
      ‖F (θ • x + (1 - θ) • y)‖ ^ α = sSup ((fun w ↦ ‖F w‖ ^ α) '' segment ℝ x y) := by
  obtain ⟨u, hu, hu_eq⟩ := hF.exists_mem_segment_eq_sSup hU hx hy
  rw [segment_symm ℝ x y, segment_eq_image] at hu
  rcases hu with ⟨θ, hθ, rfl⟩
  exact ⟨θ, hθ, by simpa [add_comm] using hu_eq⟩

/-! ### Closure, Monotonicity, and Fréchet-Derivative Criteria -/

/-- Enlarging $(L_0, L_1)$ preserves $\alpha$-symmetric $(L_0, L_1)$-Lipschitz continuity. -/
theorem IsL0L1LipschitzOn.mono {U : Set E} {α L₀ L₁ L₀' L₁' : ℝ} {F : E → E}
    (hF : IsL0L1LipschitzOn U α L₀ L₁ F) (hL₀ : L₀ ≤ L₀') (hL₁ : L₁ ≤ L₁') :
    IsL0L1LipschitzOn U α L₀' L₁' F := by
  refine ⟨hF.alpha_pos, hF.alpha_le_one, hF.L0_nonneg.trans hL₀, hF.L1_nonneg.trans hL₁,
    hF.continuousOn, fun x hx y hy ↦ (hF.norm_sub_le hx hy).trans ?_⟩
  have hsup : 0 ≤ sSup ((fun u ↦ ‖F u‖ ^ α) '' segment ℝ x y) := by
    apply Real.sSup_nonneg; rintro _ ⟨u, -, rfl⟩; positivity
  gcongr

/-- Restricting to a subset $V \subseteq U$ preserves $\alpha$-symmetric $(L_0, L_1)$-Lipschitz
continuity. -/
theorem IsL0L1LipschitzOn.subset {U V : Set E} {α L₀ L₁ : ℝ} {F : E → E}
    (hF : IsL0L1LipschitzOn U α L₀ L₁ F) (hVU : V ⊆ U) :
    IsL0L1LipschitzOn V α L₀ L₁ F :=
  ⟨hF.alpha_pos, hF.alpha_le_one, hF.L0_nonneg, hF.L1_nonneg, hF.continuousOn.mono hVU,
    fun _ hx _ hy ↦ hF.norm_sub_le (hVU hx) (hVU hy)⟩

/-- Every $K$-Lipschitz map on $U$ is $\alpha$-symmetric $(L_0, L_1)$-Lipschitz for any
$\alpha \in (0, 1]$, $L_0 \ge K$, and $L_1 \ge 0$. -/
theorem isL0L1LipschitzOn_of_lipschitzOnWith {U : Set E} {K : ℝ≥0} {α L₀ L₁ : ℝ} {F : E → E}
    (hK : LipschitzOnWith K F U) (hα0 : 0 < α) (hα1 : α ≤ 1) (hKL₀ : (K : ℝ) ≤ L₀)
    (hL₁ : 0 ≤ L₁) :
    IsL0L1LipschitzOn U α L₀ L₁ F := by
  refine ⟨hα0, hα1, K.coe_nonneg.trans hKL₀, hL₁, hK.continuousOn, fun x hx y hy ↦ ?_⟩
  have hsup : 0 ≤ sSup ((fun u ↦ ‖F u‖ ^ α) '' segment ℝ x y) := by
    apply Real.sSup_nonneg; rintro _ ⟨u, -, rfl⟩; positivity
  exact (hK.norm_sub_le hx hy).trans
    (mul_le_mul_of_nonneg_right (by nlinarith) (norm_nonneg _))

/-- On a convex domain $U$, every $\alpha$-symmetric $(L_0, L_1)$-Lipschitz operator is also
$1$-symmetric $(L_0 + L_1, L_1)$-Lipschitz via $t^\alpha \le 1 + t$. -/
theorem IsL0L1LipschitzOn.to_one {U : Set E} {α L₀ L₁ : ℝ} {F : E → E}
    (hU : Convex ℝ U) (hF : IsL0L1LipschitzOn U α L₀ L₁ F) :
    IsL0L1LipschitzOn U 1 (L₀ + L₁) L₁ F := by
  refine ⟨zero_lt_one, le_rfl, add_nonneg hF.L0_nonneg hF.L1_nonneg, hF.L1_nonneg,
    hF.continuousOn, fun x hx y hy ↦ (hF.norm_sub_le hx hy).trans ?_⟩
  have hbdd1 := bddAbove_norm_rpow_segment_of_continuousOn hU hF.continuousOn zero_le_one hx hy
  have hsup_le : sSup ((fun u ↦ ‖F u‖ ^ α) '' segment ℝ x y) ≤
      1 + sSup ((fun u ↦ ‖F u‖ ^ (1 : ℝ)) '' segment ℝ x y) := by
    refine csSup_le (nonempty_norm_rpow_segment F α x y) ?_
    rintro _ ⟨u, hu, rfl⟩
    have hpow : ‖F u‖ ^ α ≤ 1 + ‖F u‖ ^ (1 : ℝ) := by
      rw [Real.rpow_one]
      rcases le_total ‖F u‖ 1 with hle | hge
      · linarith [Real.rpow_le_one (norm_nonneg _) hle hF.alpha_pos.le, norm_nonneg (F u)]
      · have h := Real.rpow_le_rpow_of_exponent_le hge hF.alpha_le_one
        rw [Real.rpow_one] at h; linarith
    linarith [le_csSup hbdd1 ⟨u, hu, rfl⟩]
  have hL₁ := hF.L1_nonneg
  exact mul_le_mul_of_nonneg_right (by nlinarith) (norm_nonneg _)

/-- Fréchet-derivative criterion on a convex set: if $F$ has Fréchet derivative $J(x)$ within $U$
at every $x \in U$ with $\|J(x)\| \le L_0 + L_1 \|F(x)\|^\alpha$, then $F$ is $\alpha$-symmetric
$(L_0, L_1)$-Lipschitz on $U$. -/
theorem isL0L1LipschitzOn_of_hasFDerivWithinAt {U : Set E} {α L₀ L₁ : ℝ} {F : E → E}
    {J : E → E →L[ℝ] E} (hU : Convex ℝ U) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hL₀ : 0 ≤ L₀) (hL₁ : 0 ≤ L₁) (hderiv : ∀ x ∈ U, HasFDerivWithinAt F (J x) U x)
    (hbound : ∀ x ∈ U, ‖J x‖ ≤ L₀ + L₁ * ‖F x‖ ^ α) :
    IsL0L1LipschitzOn U α L₀ L₁ F := by
  have hcont : ContinuousOn F U := fun x hx ↦ (hderiv x hx).continuousWithinAt
  refine ⟨hα0, hα1, hL₀, hL₁, hcont, fun x hx y hy ↦ ?_⟩
  let S := (fun u ↦ ‖F u‖ ^ α) '' segment ℝ x y
  have hbdd : BddAbove S := bddAbove_norm_rpow_segment_of_continuousOn hU hcont hα0.le hx hy
  let γ : ℝ → E := fun t ↦ (1 - t) • y + t • x
  have hγ_seg : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ segment ℝ x y := fun t ht ↦ by
    rw [segment_symm ℝ x y, segment_eq_image]; exact ⟨t, ht, rfl⟩
  have hγ_maps : Set.MapsTo γ (Set.Icc (0 : ℝ) 1) U :=
    fun t ht ↦ hU.segment_subset hx hy (hγ_seg t ht)
  have hγ_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt (F ∘ γ) (J (γ t) (x - y)) (Set.Icc 0 1) t := by
    intro t ht
    have hd1 : HasDerivAt (fun s : ℝ ↦ (1 - s) • y) ((-1 : ℝ) • y) t := by
      simpa using ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).smul_const y
    have hd2 : HasDerivAt (fun s : ℝ ↦ s • x) ((1 : ℝ) • x) t := (hasDerivAt_id t).smul_const x
    have hdγ : HasDerivAt γ (x - y) t := by
      simpa [γ, Pi.add_def, sub_eq_add_neg, add_comm] using hd1.add hd2
    exact (hderiv (γ t) (hγ_maps ht)).comp_hasDerivWithinAt t hdγ.hasDerivWithinAt hγ_maps
  have hγ_bound : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖J (γ t) (x - y)‖ ≤ (L₀ + L₁ * sSup S) * ‖x - y‖ := fun t ht ↦ by
    have hmem : ‖F (γ t)‖ ^ α ≤ sSup S := le_csSup hbdd ⟨γ t, hγ_seg t ht, rfl⟩
    exact ((J (γ t)).le_opNorm (x - y)).trans
      (mul_le_mul_of_nonneg_right ((hbound (γ t) (hγ_maps ht)).trans (by nlinarith))
        (norm_nonneg _))
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hγ_deriv hγ_bound
    (convex_Icc (0 : ℝ) 1) (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  have h0 : (F ∘ γ) 0 = F y := by simp [γ]
  have h1 : (F ∘ γ) 1 = F x := by simp [γ]
  rw [h1, h0] at hmvt; simpa using hmvt

/-- Fréchet-derivative criterion when $F$ has a full Fréchet derivative $J(x)$ at every $x \in U$
satisfying $\|J(x)\| \le L_0 + L_1 \|F(x)\|^\alpha$. -/
theorem isL0L1LipschitzOn_of_hasFDerivAt {U : Set E} {α L₀ L₁ : ℝ} {F : E → E}
    {J : E → E →L[ℝ] E} (hU : Convex ℝ U) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hL₀ : 0 ≤ L₀) (hL₁ : 0 ≤ L₁) (hderiv : ∀ x ∈ U, HasFDerivAt F (J x) x)
    (hbound : ∀ x ∈ U, ‖J x‖ ≤ L₀ + L₁ * ‖F x‖ ^ α) :
    IsL0L1LipschitzOn U α L₀ L₁ F :=
  isL0L1LipschitzOn_of_hasFDerivWithinAt hU hα0 hα1 hL₀ hL₁
    (fun x hx ↦ (hderiv x hx).hasFDerivWithinAt) hbound

/-! ### Sublinear-Exponent Constants and Global Growth Bounds -/

/-- The polynomial growth exponent $p_\alpha = \alpha / (1 - \alpha)$ for $\alpha \in (0, 1)$. -/
noncomputable def l0l1Exp (α : ℝ) : ℝ := α / (1 - α)

theorem l0l1Exp_def (α : ℝ) : l0l1Exp α = α / (1 - α) := by rfl

/-- Constant $K_0(\alpha, L_0) = L_0 (2^{\alpha p_\alpha} + 1)$ in the global growth bound. -/
noncomputable def l0l1K0 (α L₀ : ℝ) : ℝ := L₀ * ((2 : ℝ) ^ (α * l0l1Exp α) + 1)

theorem l0l1K0_def (α L₀ : ℝ) : l0l1K0 α L₀ = L₀ * ((2 : ℝ) ^ (α * l0l1Exp α) + 1) := by rfl

/-- Constant $K_1(\alpha, L_1) = L_1 2^{\alpha p_\alpha} 3^\alpha$ in the global growth bound. -/
noncomputable def l0l1K1 (α L₁ : ℝ) : ℝ := L₁ * (2 : ℝ) ^ (α * l0l1Exp α) * (3 : ℝ) ^ α

theorem l0l1K1_def (α L₁ : ℝ) :
    l0l1K1 α L₁ = L₁ * (2 : ℝ) ^ (α * l0l1Exp α) * (3 : ℝ) ^ α := by rfl

/-- Constant $K_2(\alpha, L_1) = L_1^{p_\alpha / \alpha} 2^{\alpha p_\alpha} 3^\alpha
(1 - \alpha)^{p_\alpha}$ in the global growth bound. -/
noncomputable def l0l1K2 (α L₁ : ℝ) : ℝ :=
  L₁ ^ (l0l1Exp α / α) * (2 : ℝ) ^ (α * l0l1Exp α) * (3 : ℝ) ^ α * (1 - α) ^ l0l1Exp α

theorem l0l1K2_def (α L₁ : ℝ) :
    l0l1K2 α L₁ =
      L₁ ^ (l0l1Exp α / α) * (2 : ℝ) ^ (α * l0l1Exp α) * (3 : ℝ) ^ α * (1 - α) ^ l0l1Exp α := by
  rfl

/-- For $\alpha > 0$, the exponent $p_\alpha / \alpha$ in $K_2(\alpha, L_1)$ equals
$1 / (1 - \alpha)$. -/
theorem l0l1K2_eq_one_div_sub {α : ℝ} (hα : 0 < α) (L₁ : ℝ) :
    l0l1K2 α L₁ =
      L₁ ^ (1 / (1 - α)) * (2 : ℝ) ^ (α * l0l1Exp α) * (3 : ℝ) ^ α * (1 - α) ^ l0l1Exp α := by
  have hexp : l0l1Exp α / α = 1 / (1 - α) := by rw [l0l1Exp_def]; field_simp [hα.ne']
  rw [l0l1K2_def, hexp]

/-- Positivity of $p_\alpha = \alpha / (1 - \alpha)$ for $\alpha \in (0, 1)$. -/
theorem l0l1Exp_pos {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) : 0 < l0l1Exp α := by
  rw [l0l1Exp_def]; exact div_pos hα0 (sub_pos.mpr hα1)

/-- Nonnegativity of $K_0(\alpha, L_0)$ for $L_0 \ge 0$. -/
theorem l0l1K0_nonneg (α : ℝ) {L₀ : ℝ} (hL₀ : 0 ≤ L₀) : 0 ≤ l0l1K0 α L₀ := by
  rw [l0l1K0_def]; positivity

/-- Strict positivity of $K_0(\alpha, L_0)$ for $L_0 > 0$. -/
theorem l0l1K0_pos (α : ℝ) {L₀ : ℝ} (hL₀ : 0 < L₀) : 0 < l0l1K0 α L₀ := by
  rw [l0l1K0_def]; positivity

/-- Nonnegativity of $K_1(\alpha, L_1)$ for $L_1 \ge 0$. -/
theorem l0l1K1_nonneg (α : ℝ) {L₁ : ℝ} (hL₁ : 0 ≤ L₁) : 0 ≤ l0l1K1 α L₁ := by
  rw [l0l1K1_def]; positivity

/-- Strict positivity of $K_1(\alpha, L_1)$ for $L_1 > 0$. -/
theorem l0l1K1_pos (α : ℝ) {L₁ : ℝ} (hL₁ : 0 < L₁) : 0 < l0l1K1 α L₁ := by
  rw [l0l1K1_def]; positivity

/-- Nonnegativity of $K_2(\alpha, L_1)$ for $\alpha \le 1$ and $L_1 \ge 0$. -/
theorem l0l1K2_nonneg {α : ℝ} (hα1 : α ≤ 1) {L₁ : ℝ} (hL₁ : 0 ≤ L₁) : 0 ≤ l0l1K2 α L₁ := by
  rw [l0l1K2_def]; have : 0 ≤ 1 - α := sub_nonneg.mpr hα1; positivity

/-- Strict positivity of $K_2(\alpha, L_1)$ for $\alpha < 1$ and $L_1 > 0$. -/
theorem l0l1K2_pos {α : ℝ} (hα1 : α < 1) {L₁ : ℝ} (hL₁ : 0 < L₁) : 0 < l0l1K2 α L₁ := by
  rw [l0l1K2_def]; have : 0 < 1 - α := sub_pos.mpr hα1; positivity

private lemma tendsto_div_add_nat (c a : ℝ) :
    Tendsto (fun n : ℕ ↦ c / ((n : ℝ) + a)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)

private noncomputable def subdivPt (x y : E) (N k : ℕ) : E :=
  (1 - (k : ℝ) / (N : ℝ)) • y + ((k : ℝ) / (N : ℝ)) • x

private lemma subdivPt_mem_segment (x y : E) {N k : ℕ} (hk : k ≤ N) :
    subdivPt x y N k ∈ segment ℝ x y := by
  rw [segment_symm ℝ x y, segment_eq_image]
  refine ⟨(k : ℝ) / (N : ℝ), ⟨by positivity, ?_⟩, rfl⟩
  rcases eq_or_lt_of_le (Nat.zero_le N) with rfl | _
  · simp
  · exact div_le_one_of_le₀ (Nat.cast_le.mpr hk) (Nat.cast_nonneg N)

private lemma subdivPt_sub (x y : E) (N k : ℕ) :
    subdivPt x y N (k + 1) - subdivPt x y N k = ((1 : ℝ) / (N : ℝ)) • (x - y) := by
  have hk : (((k + 1 : ℕ) : ℝ) / (N : ℝ)) - (k : ℝ) / (N : ℝ) = (1 : ℝ) / (N : ℝ) := by
    push_cast; ring
  dsimp only [subdivPt]; rw [← hk]; simp only [sub_smul, one_smul, smul_sub]; abel

private lemma subdiv_step_f_sub_le {U : Set E} {α L₀ L₁ B : ℝ} {F : E → E}
    (hU : Convex ℝ U) (hF : IsL0L1LipschitzOn U α L₀ L₁ F) {x y : E} (hx : x ∈ U) (hy : y ∈ U)
    {N k : ℕ} (hN : 0 < (N : ℝ)) (hk : k < N)
    (hB : ∀ u : E, ‖F u‖ ≤ ‖F (subdivPt x y N k)‖ +
        (L₀ + L₁ * sSup ((fun w ↦ ‖F w‖ ^ α) '' segment ℝ x y)) * (‖x - y‖ / (N : ℝ)) →
      ‖F u‖ ^ α ≤ B) :
    ‖F (subdivPt x y N (k + 1)) - F (subdivPt x y N k)‖ ≤
      (L₀ + L₁ * B) * (‖x - y‖ / (N : ℝ)) := by
  have hzk_seg := subdivPt_mem_segment x y hk.le
  have hzk1_seg := subdivPt_mem_segment x y hk
  have hnorm_zk : ‖subdivPt x y N (k + 1) - subdivPt x y N k‖ = ‖x - y‖ / (N : ℝ) := by
    rw [subdivPt_sub x y N k, norm_smul, Real.norm_of_nonneg (by positivity), one_div_mul_eq_div]
  have hsup : sSup ((fun u ↦ ‖F u‖ ^ α) '' segment ℝ (subdivPt x y N (k + 1))
      (subdivPt x y N k)) ≤ B := by
    refine csSup_le (nonempty_norm_rpow_segment F α _ _) ?_
    rintro _ ⟨u, hu, rfl⟩; apply hB u
    have hu_seg := (convex_segment x y).segment_subset hzk1_seg hzk_seg hu
    have hsup_le := csSup_le_csSup (hF.bddAbove_norm_rpow_segment hU hx hy)
      (nonempty_norm_rpow_segment F α u (subdivPt x y N k))
      (Set.image_mono ((convex_segment x y).segment_subset hu_seg hzk_seg))
    have hnorm_u : ‖u - subdivPt x y N k‖ ≤ ‖x - y‖ / (N : ℝ) := by
      rw [segment_symm ℝ, segment_eq_image] at hu
      rcases hu with ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
      have hsub : (1 - θ) • subdivPt x y N k + θ • subdivPt x y N (k + 1) -
          subdivPt x y N k = θ • (subdivPt x y N (k + 1) - subdivPt x y N k) := by
        rw [sub_smul, one_smul, smul_sub]; abel
      rw [hsub, norm_smul, Real.norm_of_nonneg hθ0, hnorm_zk]
      exact mul_le_of_le_one_left (div_nonneg (norm_nonneg _) hN.le) hθ1
    have h1 := hF.norm_sub_le (hU.segment_subset hx hy hu_seg) (hU.segment_subset hx hy hzk_seg)
    have hL₀ := hF.L0_nonneg; have hL₁ := hF.L1_nonneg
    have hM0 := hF.sSup_norm_rpow_segment_nonneg hU hx hy
    have hF_sub : ‖F u - F (subdivPt x y N k)‖ ≤
        (L₀ + L₁ * sSup ((fun w ↦ ‖F w‖ ^ α) '' segment ℝ x y)) * (‖x - y‖ / (N : ℝ)) :=
      h1.trans (mul_le_mul (by nlinarith) hnorm_u (norm_nonneg _) (by positivity))
    calc
      ‖F u‖ = ‖F (subdivPt x y N k) + (F u - F (subdivPt x y N k))‖ := by abel_nf
      _ ≤ ‖F (subdivPt x y N k)‖ + ‖F u - F (subdivPt x y N k)‖ := norm_add_le _ _
      _ ≤ _ := by gcongr
  have h1 := hF.norm_sub_le (hU.segment_subset hx hy hzk1_seg) (hU.segment_subset hx hy hzk_seg)
  rw [hnorm_zk] at h1
  have hL₁ := hF.L1_nonneg
  exact h1.trans (mul_le_mul_of_nonneg_right (by nlinarith) (div_nonneg (norm_nonneg _) hN.le))

private lemma norm_sub_le_sum_subdiv {F : E → E} {x y : E} {N : ℕ}
    (hN : 0 < (N : ℝ)) :
    ‖F x - F y‖ ≤
      ∑ k ∈ Finset.range N, ‖F (subdivPt x y N (k + 1)) - F (subdivPt x y N k)‖ := by
  have htel : ∀ m : ℕ, ‖F (subdivPt x y N m) - F (subdivPt x y N 0)‖ ≤
      ∑ k ∈ Finset.range m, ‖F (subdivPt x y N (k + 1)) - F (subdivPt x y N k)‖ := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ]
      calc
        ‖F (subdivPt x y N (m + 1)) - F (subdivPt x y N 0)‖
          = ‖(F (subdivPt x y N m) - F (subdivPt x y N 0)) +
              (F (subdivPt x y N (m + 1)) - F (subdivPt x y N m))‖ := by abel_nf
        _ ≤ _ := (norm_add_le _ _).trans (by gcongr)
  have hz0 : subdivPt x y N 0 = y := by simp [subdivPt]
  have hzN : subdivPt x y N N = x := by simp [subdivPt, div_self hN.ne']
  simpa [hz0, hzN] using htel N

private lemma norm_sub_le_of_subdiv_step_bound {F : E → E} {x y : E} {N : ℕ}
    (hN : 0 < (N : ℝ)) {C : ℝ}
    (hstep : ∀ k < N, ‖F (subdivPt x y N (k + 1)) - F (subdivPt x y N k)‖ ≤
      C * (‖x - y‖ / (N : ℝ))) :
    ‖F x - F y‖ ≤ C * ‖x - y‖ := by
  calc
    ‖F x - F y‖ ≤ ∑ _k ∈ Finset.range N, C * (‖x - y‖ / (N : ℝ)) :=
      (norm_sub_le_sum_subdiv hN).trans
        (Finset.sum_le_sum fun k hk ↦ hstep k (Finset.mem_range.mp hk))
    _ = (N : ℝ) * (C * (‖x - y‖ / (N : ℝ))) := by simp
    _ = C * ‖x - y‖ := by field_simp [hN.ne']

private lemma subdiv_exp_W_bound {U : Set E} {L₀ L₁ : ℝ} {F : E → E}
    (hU : Convex ℝ U) (hF : IsL0L1LipschitzOn U 1 L₀ L₁ F) {x y : E} (hx : x ∈ U) (hy : y ∈ U)
    (n : ℕ) :
    let N : ℕ := n + 1
    let D := ‖x - y‖
    let M := sSup ((fun w ↦ ‖F w‖ ^ (1 : ℝ)) '' segment ℝ x y)
    let L₀' := L₀ + L₁ * ((L₀ + L₁ * M) * (D / (N : ℝ)))
    let W : ℕ → ℝ := fun k ↦ L₀' + L₁ * ‖F (subdivPt x y N k)‖
    (∀ k < N,
      ‖F (subdivPt x y N (k + 1)) - F (subdivPt x y N k)‖ ≤ W k * (D / (N : ℝ))) ∧
    (∀ k ≤ N, W k ≤ W 0 * Real.exp ((k : ℝ) * (L₁ * (D / (N : ℝ))))) := by
  intro N D M L₀' W
  have hL₀ := hF.L0_nonneg; have hL₁ := hF.L1_nonneg
  have hM := hF.sSup_norm_rpow_segment_nonneg hU hx hy
  have hD : 0 ≤ D := norm_nonneg _
  have hN : 0 < (N : ℝ) := by positivity
  have hh : 0 ≤ D / (N : ℝ) := div_nonneg hD hN.le
  have hstep : ∀ k < N,
      ‖F (subdivPt x y N (k + 1)) - F (subdivPt x y N k)‖ ≤ W k * (D / (N : ℝ)) := by
    intro k hk
    refine (subdiv_step_f_sub_le hU hF hx hy hN hk
      (B := ‖F (subdivPt x y N k)‖ + (L₀ + L₁ * M) * (D / (N : ℝ)))
      fun u hu ↦ by rw [Real.rpow_one]; exact hu).trans_eq ?_
    dsimp only [W, L₀']; ring
  refine ⟨hstep, fun k hk ↦ ?_⟩
  induction k with
  | zero => simp
  | succ m ihm =>
    have hm_lt : m < N := Nat.lt_of_succ_le hk
    have hWm : 0 ≤ W m := by positivity
    have hnorm_succ :
        ‖F (subdivPt x y N (m + 1))‖ ≤ ‖F (subdivPt x y N m)‖ + W m * (D / (N : ℝ)) := by
      calc
        ‖F (subdivPt x y N (m + 1))‖
          = ‖F (subdivPt x y N m) + (F (subdivPt x y N (m + 1)) - F (subdivPt x y N m))‖ := by
            abel_nf
        _ ≤ ‖F (subdivPt x y N m)‖ + W m * (D / (N : ℝ)) :=
          (norm_add_le _ _).trans (by gcongr; exact hstep m hm_lt)
    have hW_succ : W (m + 1) ≤ W m * Real.exp (L₁ * (D / (N : ℝ))) := by
      calc
        W (m + 1) ≤ L₀' + L₁ * (‖F (subdivPt x y N m)‖ + W m * (D / (N : ℝ))) := by
          dsimp [W]; gcongr
        _ = W m * (L₁ * (D / (N : ℝ)) + 1) := by ring
        _ ≤ W m * Real.exp (L₁ * (D / (N : ℝ))) :=
          mul_le_mul_of_nonneg_left (Real.add_one_le_exp (L₁ * (D / (N : ℝ)))) hWm
    calc
      W (m + 1) ≤ (W 0 * Real.exp ((m : ℝ) * (L₁ * (D / (N : ℝ))))) *
          Real.exp (L₁ * (D / (N : ℝ))) :=
        hW_succ.trans (mul_le_mul_of_nonneg_right (ihm hm_lt.le) (Real.exp_nonneg _))
      _ = W 0 * Real.exp (((m + 1 : ℕ) : ℝ) * (L₁ * (D / (N : ℝ)))) := by
        rw [mul_assoc, ← Real.exp_add]; push_cast; ring_nf

private lemma tendsto_L0_subdiv {E : Type*} [Norm E]
    (L₀ L₁ M D : ℝ) (F : E → E) (y : E) :
    Tendsto (fun n : ℕ ↦
        L₀ + L₁ * ((L₀ + L₁ * M) * (D / ((n : ℝ) + 1))) + L₁ * ‖F y‖)
      atTop (𝓝 (L₀ + L₁ * ‖F y‖)) := by
  have h1 : Tendsto (fun n : ℕ ↦ (L₀ + L₁ * M) * (D / ((n : ℝ) + 1))) atTop (𝓝 0) := by
    simpa using (tendsto_div_add_nat D 1).const_mul (L₀ + L₁ * M)
  simpa using (tendsto_const_nhds.add (h1.const_mul L₁)).add tendsto_const_nhds

/-- Grönwall growth bound on local Lipschitz moduli for $1$-symmetric $(L_0, L_1)$-Lipschitz
operators on convex sets: $L_0 + L_1 \|F(x)\| \le (L_0 + L_1 \|F(y)\|) \exp(L_1 \|x - y\|)$. -/
theorem IsL0L1LipschitzOn.localLipschitz_le_mul_exp {U : Set E} {L₀ L₁ : ℝ} {F : E → E}
    (hU : Convex ℝ U) (hF : IsL0L1LipschitzOn U 1 L₀ L₁ F) {x y : E} (hx : x ∈ U) (hy : y ∈ U) :
    L₀ + L₁ * ‖F x‖ ≤ (L₀ + L₁ * ‖F y‖) * Real.exp (L₁ * ‖x - y‖) := by
  let D := ‖x - y‖
  let M := sSup ((fun w ↦ ‖F w‖ ^ (1 : ℝ)) '' segment ℝ x y)
  have hL₁ := hF.L1_nonneg
  have hM := hF.sSup_norm_rpow_segment_nonneg hU hx hy
  have hbound : ∀ n : ℕ,
      L₀ + L₁ * ((L₀ + L₁ * M) * (D / ((n : ℝ) + 1))) + L₁ * ‖F x‖ ≤
        (L₀ + L₁ * ((L₀ + L₁ * M) * (D / ((n : ℝ) + 1))) + L₁ * ‖F y‖) *
          Real.exp (L₁ * D) := by
    intro n
    let N : ℕ := n + 1
    have hN : 0 < (N : ℝ) := by positivity
    have hW_ind := (subdiv_exp_W_bound hU hF hx hy n).2 N le_rfl
    have hz0 : subdivPt x y N 0 = y := by simp [subdivPt]
    have hzN : subdivPt x y N N = x := by simp [subdivPt]
    have hNE : (N : ℝ) * (L₁ * (D / (N : ℝ))) = L₁ * D := by field_simp [hN.ne']
    dsimp only at hW_ind
    change L₀ + L₁ * ((L₀ + L₁ * M) * (D / (N : ℝ))) + L₁ * ‖F (subdivPt x y N N)‖ ≤
      (L₀ + L₁ * ((L₀ + L₁ * M) * (D / (N : ℝ))) + L₁ * ‖F (subdivPt x y N 0)‖) *
        Real.exp ((N : ℝ) * (L₁ * (D / (N : ℝ)))) at hW_ind
    rw [hz0, hzN, hNE] at hW_ind
    simpa only [N, Nat.cast_add, Nat.cast_one] using hW_ind
  have hlhs : Tendsto (fun n : ℕ ↦
      L₀ + L₁ * ((L₀ + L₁ * M) * (D / ((n : ℝ) + 1))) + L₁ * ‖F x‖)
      atTop (𝓝 (L₀ + L₁ * ‖F x‖)) := tendsto_L0_subdiv L₀ L₁ M D F x
  have hrhs : Tendsto (fun n : ℕ ↦
      (L₀ + L₁ * ((L₀ + L₁ * M) * (D / ((n : ℝ) + 1))) + L₁ * ‖F y‖) * Real.exp (L₁ * D))
      atTop (𝓝 ((L₀ + L₁ * ‖F y‖) * Real.exp (L₁ * D))) :=
    (tendsto_L0_subdiv L₀ L₁ M D F y).mul_const (Real.exp (L₁ * D))
  exact le_of_tendsto_of_tendsto hlhs hrhs (Eventually.of_forall hbound)

/-- Global exponential growth bound for $1$-symmetric $(L_0, L_1)$-Lipschitz operators on convex
sets: $\|F(x) - F(y)\| \le (L_0 + L_1 \|F(y)\|) \exp(L_1 \|x - y\|) \|x - y\|$. -/
theorem IsL0L1LipschitzOn.norm_sub_le_exp {U : Set E} {L₀ L₁ : ℝ} {F : E → E}
    (hU : Convex ℝ U) (hF : IsL0L1LipschitzOn U 1 L₀ L₁ F) {x y : E} (hx : x ∈ U) (hy : y ∈ U) :
    ‖F x - F y‖ ≤ (L₀ + L₁ * ‖F y‖) * Real.exp (L₁ * ‖x - y‖) * ‖x - y‖ := by
  let D := ‖x - y‖
  let M := sSup ((fun w ↦ ‖F w‖ ^ (1 : ℝ)) '' segment ℝ x y)
  have hL₀ := hF.L0_nonneg; have hL₁ := hF.L1_nonneg
  have hM := hF.sSup_norm_rpow_segment_nonneg hU hx hy; have hD : 0 ≤ D := norm_nonneg _
  have hbound : ∀ n : ℕ, ‖F x - F y‖ ≤
      (L₀ + L₁ * ((L₀ + L₁ * M) * (D / ((n : ℝ) + 1))) + L₁ * ‖F y‖) * Real.exp (L₁ * D) * D := by
    intro n
    let N : ℕ := n + 1
    have hN : 0 < (N : ℝ) := by positivity
    let h := D / (N : ℝ)
    have hh : 0 ≤ h := div_nonneg hD hN.le
    let L₀' := L₀ + L₁ * ((L₀ + L₁ * M) * h)
    let W : ℕ → ℝ := fun k ↦ L₀' + L₁ * ‖F (subdivPt x y N k)‖
    obtain ⟨hstep, hW_ind⟩ := subdiv_exp_W_bound hU hF hx hy n
    have hz0 : subdivPt x y N 0 = y := by simp [subdivPt]
    have hW0 : 0 ≤ W 0 := by positivity
    refine (norm_sub_le_of_subdiv_step_bound hN (C := W 0 * Real.exp (L₁ * D))
      fun k hk ↦ ?_).trans_eq (by simp only [W, L₀', h, hz0, N, D]; push_cast; rfl)
    have hk_exp : (k : ℝ) * (L₁ * h) ≤ L₁ * D := by
      calc
        (k : ℝ) * (L₁ * h) ≤ (N : ℝ) * (L₁ * h) :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk.le) (by positivity)
        _ = L₁ * D := by simp only [h]; field_simp [hN.ne']
    exact (hstep k hk).trans ((mul_le_mul_of_nonneg_right (hW_ind k hk.le) hh).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hk_exp) hW0) hh))
  have htend : Tendsto (fun n : ℕ ↦
      (L₀ + L₁ * ((L₀ + L₁ * M) * (D / ((n : ℝ) + 1))) + L₁ * ‖F y‖) * Real.exp (L₁ * D) * D)
      atTop (𝓝 ((L₀ + L₁ * ‖F y‖) * Real.exp (L₁ * D) * D)) :=
    ((tendsto_L0_subdiv L₀ L₁ M D F y).mul_const (Real.exp (L₁ * D))).mul_const D
  exact le_of_tendsto_of_tendsto' tendsto_const_nhds htend hbound

/-- Sharp integrated exponential increment bound for $1$-symmetric $(L_0, L_1)$-Lipschitz
operators with $L_1 > 0$ on convex sets:
$\|F(x) - F(y)\| \le (L_0 + L_1 \|F(y)\|) (\exp(L_1 \|x - y\|) - 1) / L_1$. -/
theorem IsL0L1LipschitzOn.norm_sub_le_exp_sub_one_div {U : Set E} {L₀ L₁ : ℝ} {F : E → E}
    (hU : Convex ℝ U) (hF : IsL0L1LipschitzOn U 1 L₀ L₁ F) (hL₁ : 0 < L₁)
    {x y : E} (hx : x ∈ U) (hy : y ∈ U) :
    ‖F x - F y‖ ≤ (L₀ + L₁ * ‖F y‖) * ((Real.exp (L₁ * ‖x - y‖) - 1) / L₁) := by
  let D := ‖x - y‖
  rcases eq_or_lt_of_le (norm_nonneg (x - y)) with hD0 | hD
  · have h1 := hF.norm_sub_le hx hy
    rw [← hD0, mul_zero] at h1 ⊢
    simpa [D] using h1
  let M := sSup ((fun w ↦ ‖F w‖ ^ (1 : ℝ)) '' segment ℝ x y)
  have hL₀ := hF.L0_nonneg
  have hM := hF.sSup_norm_rpow_segment_nonneg hU hx hy
  have hbound : ∀ n : ℕ, ‖F x - F y‖ ≤
      (L₀ + L₁ * ((L₀ + L₁ * M) * (D / ((n : ℝ) + 1))) + L₁ * ‖F y‖) *
        ((Real.exp (L₁ * D) - 1) / L₁) := by
    intro n
    let N : ℕ := n + 1
    have hN : 0 < (N : ℝ) := by positivity
    let h := D / (N : ℝ)
    have hh : 0 < h := div_pos hD hN
    let L₀' := L₀ + L₁ * ((L₀ + L₁ * M) * h)
    let W : ℕ → ℝ := fun k ↦ L₀' + L₁ * ‖F (subdivPt x y N k)‖
    obtain ⟨hstep, hW_ind⟩ := subdiv_exp_W_bound hU hF hx hy n
    have hz0 : subdivPt x y N 0 = y := by simp [subdivPt]
    have hW0 : 0 ≤ W 0 := by positivity
    let r : ℝ := Real.exp (L₁ * h)
    have hr_gt : 1 < r := Real.one_lt_exp_iff.mpr (mul_pos hL₁ hh)
    have hr_pow : r ^ N = Real.exp (L₁ * D) := by
      have hNE : (N : ℝ) * (L₁ * h) = L₁ * D := by simp only [h]; field_simp [hN.ne']
      rw [← Real.exp_natCast_mul, hNE]
    have hgeom_le : h * ∑ k ∈ Finset.range N, r ^ k ≤ (Real.exp (L₁ * D) - 1) / L₁ := by
      rw [geom_sum_eq hr_gt.ne' N, hr_pow]
      have hsub_ge : L₁ * h ≤ r - 1 := by linarith [Real.add_one_le_exp (L₁ * h)]
      have hdiv_le : (Real.exp (L₁ * D) - 1) / (r - 1) ≤ (Real.exp (L₁ * D) - 1) / (L₁ * h) :=
        div_le_div_of_nonneg_left (sub_nonneg.mpr (Real.one_le_exp (by positivity)))
          (mul_pos hL₁ hh) hsub_ge
      calc
        h * ((Real.exp (L₁ * D) - 1) / (r - 1))
          ≤ h * ((Real.exp (L₁ * D) - 1) / (L₁ * h)) :=
            mul_le_mul_of_nonneg_left hdiv_le hh.le
        _ = (Real.exp (L₁ * D) - 1) / L₁ := by field_simp [hL₁.ne', hh.ne']
    have hsum : ‖F x - F y‖ ≤ W 0 * (h * ∑ k ∈ Finset.range N, r ^ k) := by
      calc
        ‖F x - F y‖ ≤ ∑ k ∈ Finset.range N,
            ‖F (subdivPt x y N (k + 1)) - F (subdivPt x y N k)‖ := norm_sub_le_sum_subdiv hN
        _ ≤ ∑ k ∈ Finset.range N, (W 0 * h) * r ^ k := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            have hk' : k < N := Finset.mem_range.mp hk
            have hrk : Real.exp ((k : ℝ) * (L₁ * h)) = r ^ k := Real.exp_natCast_mul k (L₁ * h)
            calc
              ‖F (subdivPt x y N (k + 1)) - F (subdivPt x y N k)‖
                ≤ W k * h := hstep k hk'
              _ ≤ (W 0 * Real.exp ((k : ℝ) * (L₁ * h))) * h :=
                  mul_le_mul_of_nonneg_right (hW_ind k hk'.le) hh.le
              _ = (W 0 * h) * r ^ k := by rw [hrk]; ring
        _ = W 0 * (h * ∑ k ∈ Finset.range N, r ^ k) := by
            rw [← Finset.mul_sum]; ring
    exact hsum.trans (mul_le_mul_of_nonneg_left hgeom_le hW0) |>.trans_eq
      (by simp only [W, L₀', h, hz0, N, D]; push_cast; rfl)
  have htend : Tendsto (fun n : ℕ ↦
      (L₀ + L₁ * ((L₀ + L₁ * M) * (D / ((n : ℝ) + 1))) + L₁ * ‖F y‖) *
        ((Real.exp (L₁ * D) - 1) / L₁))
      atTop (𝓝 ((L₀ + L₁ * ‖F y‖) * ((Real.exp (L₁ * D) - 1) / L₁))) :=
    (tendsto_L0_subdiv L₀ L₁ M D F y).mul_const ((Real.exp (L₁ * D) - 1) / L₁)
  exact le_of_tendsto_of_tendsto' tendsto_const_nhds htend hbound

/-- Pointwise operator-norm upper bound for $1$-symmetric $(L_0, L_1)$-Lipschitz operators on
convex sets. -/
theorem IsL0L1LipschitzOn.norm_le_exp {U : Set E} {L₀ L₁ : ℝ} {F : E → E}
    (hU : Convex ℝ U) (hF : IsL0L1LipschitzOn U 1 L₀ L₁ F) {x y : E} (hx : x ∈ U) (hy : y ∈ U) :
    ‖F x‖ ≤ ‖F y‖ + (L₀ + L₁ * ‖F y‖) * Real.exp (L₁ * ‖x - y‖) * ‖x - y‖ := by
  calc
    ‖F x‖ = ‖F y + (F x - F y)‖ := by abel_nf
    _ ≤ ‖F y‖ + ‖F x - F y‖ := norm_add_le _ _
    _ ≤ _ := by gcongr; exact hF.norm_sub_le_exp hU hx hy

private lemma rpow_add_le_add_rpow {a b α : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hα0 : 0 < α) (hα1 : α ≤ 1) : (a + b) ^ α ≤ a ^ α + b ^ α := by
  rcases eq_or_lt_of_le (add_nonneg ha hb) with hab0 | hab_pos
  · have ha0 : a = 0 := le_antisymm (by linarith) ha
    have hb0 : b = 0 := le_antisymm (by linarith) hb
    subst ha0 hb0; simp [Real.zero_rpow hα0.ne']
  · have hself : ∀ {s : ℝ}, 0 ≤ s → s ≤ 1 → s ≤ s ^ α := fun {s} hs0 hs1 ↦ by
      rcases eq_or_lt_of_le hs0 with rfl | hs_pos
      · simp [Real.zero_rpow hα0.ne']
      · simpa using Real.rpow_le_rpow_of_exponent_ge hs_pos hs1 hα1
    have ht1 := hself (div_nonneg ha hab_pos.le) (div_le_one_of_le₀ (by linarith) hab_pos.le)
    have ht2 := hself (div_nonneg hb hab_pos.le) (div_le_one_of_le₀ (by linarith) hab_pos.le)
    have hsum1 : (1 : ℝ) ≤ (a ^ α + b ^ α) / (a + b) ^ α := by
      calc
        (1 : ℝ) = a / (a + b) + b / (a + b) := by field_simp [hab_pos.ne']
        _ ≤ (a / (a + b)) ^ α + (b / (a + b)) ^ α := add_le_add ht1 ht2
        _ = (a ^ α + b ^ α) / (a + b) ^ α := by
          rw [Real.div_rpow ha hab_pos.le, Real.div_rpow hb hab_pos.le, add_div]
    simpa using (le_div_iff₀ (Real.rpow_pos_of_pos hab_pos α)).mp hsum1

private lemma add_rpow_le_two_rpow_mul {a b α : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    a ^ α + b ^ α ≤ (2 : ℝ) ^ (1 - α) * (a + b) ^ α := by
  have hconc := (Real.concaveOn_rpow hα0 hα1).2 ha hb
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  dsimp only at hconc
  have hmid : (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b = (a + b) / 2 := by simp [smul_eq_mul]; ring
  rw [hmid, Real.div_rpow (add_nonneg ha hb) zero_le_two] at hconc
  simp only [smul_eq_mul] at hconc
  have hpow2 : (2 : ℝ) / (2 : ℝ) ^ α = (2 : ℝ) ^ (1 - α) := by
    rw [div_eq_iff (Real.rpow_pos_of_pos two_pos α).ne', ← Real.rpow_add two_pos]; norm_num
  calc
    a ^ α + b ^ α = 2 * ((1 / 2 : ℝ) * a ^ α + (1 / 2 : ℝ) * b ^ α) := by ring
    _ ≤ 2 * ((a + b) ^ α / (2 : ℝ) ^ α) := by gcongr
    _ = ((2 : ℝ) / (2 : ℝ) ^ α) * (a + b) ^ α := by ring
    _ = (2 : ℝ) ^ (1 - α) * (a + b) ^ α := by rw [hpow2]

private lemma rpow_one_sub_sub_le {u v α B : ℝ} (hu : 0 < u) (hv : 0 < v)
    (hα0 : 0 < α) (hα1 : α < 1) (hB : 0 ≤ B) (huvB : v - u ≤ B) :
    v ^ (1 - α) - u ^ (1 - α) ≤ (1 - α) * (u ^ α)⁻¹ * B := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  rcases le_or_gt v u with hle | hlt
  · have : v ^ (1 - α) ≤ u ^ (1 - α) := Real.rpow_le_rpow hv.le hle h1α.le
    have : 0 ≤ (1 - α) * (u ^ α)⁻¹ * B := by positivity
    linarith
  · have hderiv : ∀ s ∈ Set.Icc u v, HasDerivWithinAt (fun t : ℝ ↦ t ^ (1 - α))
        ((1 - α) * s ^ ((1 - α) - 1)) (Set.Icc u v) s := fun s hs ↦
      (Real.hasDerivAt_rpow_const (Or.inl (hu.trans_le hs.1).ne')).hasDerivWithinAt
    have hbd : ∀ s ∈ Set.Icc u v, ‖(1 - α) * s ^ ((1 - α) - 1)‖ ≤ (1 - α) * (u ^ α)⁻¹ := by
      intro s hs
      have hs_pos : 0 < s := hu.trans_le hs.1
      have hexp : (1 - α) - 1 = -α := by ring
      have hpow : s ^ ((1 - α) - 1) = (s ^ α)⁻¹ := by rw [hexp, Real.rpow_neg hs_pos.le]
      rw [hpow, Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left
        (inv_anti₀ (Real.rpow_pos_of_pos hu α) (Real.rpow_le_rpow hu.le hs.1 hα0.le)) h1α.le
    have hmvt := (convex_Icc u v).norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbd
      (left_mem_Icc.mpr hlt.le) (right_mem_Icc.mpr hlt.le)
    rw [Real.norm_of_nonneg (sub_nonneg.mpr hlt.le)] at hmvt
    exact ((le_abs_self _).trans hmvt).trans (by gcongr)

private lemma add_rpow_le_two_mul_rpow_add {P Q q : ℝ} (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hq : 1 ≤ q) :
    (P + Q) ^ q ≤ (2 : ℝ) ^ (q - 1) * (P ^ q + Q ^ q) := by
  exact_mod_cast NNReal.rpow_add_le_mul_rpow_add_rpow ⟨P, hP⟩ ⟨Q, hQ⟩ hq

private lemma rpow_subdiv_coef_bound {α L₀' L₁ D fy fk : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hL₀' : 0 < L₀') (hL₁ : 0 < L₁) (hD : 0 < D)
    (hfy : 0 ≤ fy) (hfk : 0 ≤ fk)
    (hVk : ((L₀' / L₁) ^ (1 / α) + fk) ^ (1 - α) ≤
      ((L₀' / L₁) ^ (1 / α) + fy) ^ (1 - α) + (1 - α) * (2 : ℝ) ^ (1 - α) * L₁ * D) :
    L₀' + L₁ * fk ^ α ≤
      L₀' * ((2 : ℝ) ^ (α * l0l1Exp α) + 1) + l0l1K1 α L₁ * fy ^ α +
        l0l1K2 α L₁ * D ^ l0l1Exp α := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  let c := (L₀' / L₁) ^ (1 / α)
  have hc : 0 < c := Real.rpow_pos_of_pos (div_pos hL₀' hL₁) _
  have hc_pow : L₁ * c ^ α = L₀' := by
    rw [← Real.rpow_mul (div_pos hL₀' hL₁).le, one_div_mul_cancel hα0.ne', Real.rpow_one,
      mul_div_cancel₀ _ hL₁.ne']
  let q := 1 / (1 - α)
  have hq1 : 1 ≤ q := one_le_one_div h1α (by linarith)
  have hq_sub : q - 1 = l0l1Exp α := by simp only [q, l0l1Exp_def]; field_simp [h1α.ne']; ring
  let Q := (1 - α) * (2 : ℝ) ^ (1 - α) * L₁ * D
  have hQ_pos : 0 < Q := by positivity
  have hfk_le : fk ≤ (2 : ℝ) ^ l0l1Exp α * (c + fy + 2 * ((1 - α) * L₁ * D) ^ q) := by
    have hV0_q : ((c + fy) ^ (1 - α)) ^ q = c + fy := by
      rw [← Real.rpow_mul (by positivity), mul_one_div_cancel h1α.ne', Real.rpow_one]
    have hQ_q : Q ^ q = 2 * ((1 - α) * L₁ * D) ^ q := by
      have hQ_eq : Q = (2 : ℝ) ^ (1 - α) * ((1 - α) * L₁ * D) := by ring
      rw [hQ_eq, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul zero_le_two,
        mul_one_div_cancel h1α.ne', Real.rpow_one]
    calc
      fk ≤ c + fk := by linarith
      _ = ((c + fk) ^ (1 - α)) ^ q := by
        rw [← Real.rpow_mul (by positivity), mul_one_div_cancel h1α.ne', Real.rpow_one]
      _ ≤ ((c + fy) ^ (1 - α) + Q) ^ q := Real.rpow_le_rpow (by positivity) hVk (by positivity)
      _ ≤ (2 : ℝ) ^ (q - 1) * (((c + fy) ^ (1 - α)) ^ q + Q ^ q) :=
        add_rpow_le_two_mul_rpow_add (by positivity) hQ_pos.le hq1
      _ = (2 : ℝ) ^ l0l1Exp α * (c + fy + 2 * ((1 - α) * L₁ * D) ^ q) := by
        rw [hq_sub, hV0_q, hQ_q, add_assoc]
  let R := 2 * ((1 - α) * L₁ * D) ^ q
  have hR_nn : 0 ≤ R := by positivity
  have hF_rpow : fk ^ α ≤ (2 : ℝ) ^ (α * l0l1Exp α) * (c ^ α + fy ^ α + R ^ α) := by
    calc
      fk ^ α ≤ ((2 : ℝ) ^ l0l1Exp α * (c + fy + R)) ^ α := Real.rpow_le_rpow hfk hfk_le hα0.le
      _ = (2 : ℝ) ^ (α * l0l1Exp α) * (c + fy + R) ^ α := by
        rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul zero_le_two,
          mul_comm (l0l1Exp α) α]
      _ ≤ (2 : ℝ) ^ (α * l0l1Exp α) * ((c + fy) ^ α + R ^ α) :=
        mul_le_mul_of_nonneg_left (rpow_add_le_add_rpow (by positivity) hR_nn hα0 hα1.le)
          (by positivity)
      _ ≤ (2 : ℝ) ^ (α * l0l1Exp α) * (c ^ α + fy ^ α + R ^ α) :=
        mul_le_mul_of_nonneg_left (by linarith [rpow_add_le_add_rpow hc.le hfy hα0 hα1.le])
          (by positivity)
  have h1_le_3 : (1 : ℝ) ≤ (3 : ℝ) ^ α := Real.one_le_rpow (by norm_num) hα0.le
  have h2_le_3 : (2 : ℝ) ^ α ≤ (3 : ℝ) ^ α := Real.rpow_le_rpow zero_le_two (by norm_num) hα0.le
  have hterm2 : L₁ * (2 : ℝ) ^ (α * l0l1Exp α) * fy ^ α ≤ l0l1K1 α L₁ * fy ^ α := by
    rw [l0l1K1_def]
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) h1_le_3)
      (by positivity)
  have hterm3 : L₁ * (2 : ℝ) ^ (α * l0l1Exp α) * R ^ α ≤ l0l1K2 α L₁ * D ^ l0l1Exp α := by
    have hqa : q * α = l0l1Exp α := by simp only [q, l0l1Exp_def]; ring
    have hR_pow : R ^ α = (2 : ℝ) ^ α * (1 - α) ^ l0l1Exp α * L₁ ^ l0l1Exp α * D ^ l0l1Exp α := by
      rw [Real.mul_rpow zero_le_two (by positivity), ← Real.rpow_mul (by positivity), hqa,
        Real.mul_rpow (by positivity) hD.le, Real.mul_rpow h1α.le hL₁.le]
      ring
    have h1p : 1 + l0l1Exp α = 1 / (1 - α) := by
      rw [l0l1Exp_def]; field_simp [h1α.ne']; ring
    have hL₁_pow : L₁ * L₁ ^ l0l1Exp α = L₁ ^ (1 / (1 - α)) := by
      rw [← h1p, Real.rpow_add hL₁, Real.rpow_one]
    rw [hR_pow, l0l1K2_eq_one_div_sub hα0]
    calc
      L₁ * (2 : ℝ) ^ (α * l0l1Exp α) *
          ((2 : ℝ) ^ α * (1 - α) ^ l0l1Exp α * L₁ ^ l0l1Exp α * D ^ l0l1Exp α)
        = L₁ ^ (1 / (1 - α)) * (2 : ℝ) ^ (α * l0l1Exp α) * (2 : ℝ) ^ α *
            (1 - α) ^ l0l1Exp α * D ^ l0l1Exp α := by rw [← hL₁_pow]; ring
      _ ≤ L₁ ^ (1 / (1 - α)) * (2 : ℝ) ^ (α * l0l1Exp α) * (3 : ℝ) ^ α *
            (1 - α) ^ l0l1Exp α * D ^ l0l1Exp α := by gcongr
  calc
    L₀' + L₁ * fk ^ α ≤ L₀' + L₁ * ((2 : ℝ) ^ (α * l0l1Exp α) * (c ^ α + fy ^ α + R ^ α)) := by
      gcongr
    _ = L₀' * ((2 : ℝ) ^ (α * l0l1Exp α) + 1) + L₁ * (2 : ℝ) ^ (α * l0l1Exp α) * fy ^ α +
          L₁ * (2 : ℝ) ^ (α * l0l1Exp α) * R ^ α := by
      have : L₁ * ((2 : ℝ) ^ (α * l0l1Exp α) * c ^ α) = (2 : ℝ) ^ (α * l0l1Exp α) * L₀' := by
        rw [← hc_pow]; ring
      linarith
    _ ≤ L₀' * ((2 : ℝ) ^ (α * l0l1Exp α) + 1) + l0l1K1 α L₁ * fy ^ α +
          l0l1K2 α L₁ * D ^ l0l1Exp α := by linarith

/-- Global polynomial growth bound for $\alpha$-symmetric $(L_0, L_1)$-Lipschitz operators with
$\alpha \in (0, 1)$ on convex sets:
$\|F(x) - F(y)\| \le (K_0 + K_1 \|F(y)\|^\alpha + K_2 \|x - y\|^{p_\alpha}) \|x - y\|$. -/
theorem IsL0L1LipschitzOn.norm_sub_le_rpow {U : Set E} {α L₀ L₁ : ℝ} {F : E → E}
    (hU : Convex ℝ U) (hF : IsL0L1LipschitzOn U α L₀ L₁ F) (hα : α < 1)
    {x y : E} (hx : x ∈ U) (hy : y ∈ U) :
    ‖F x - F y‖ ≤
      (l0l1K0 α L₀ + l0l1K1 α L₁ * ‖F y‖ ^ α + l0l1K2 α L₁ * ‖x - y‖ ^ l0l1Exp α) * ‖x - y‖ := by
  have hα0 := hF.alpha_pos; have h1α : 0 < 1 - α := sub_pos.mpr hα; have hL₀ := hF.L0_nonneg
  rcases eq_or_lt_of_le hF.L1_nonneg with rfl | hL₁
  · have hK1 : l0l1K1 α 0 = 0 := by simp [l0l1K1_def]
    have hK2 : l0l1K2 α 0 = 0 := by
      rw [l0l1K2_eq_one_div_sub hα0, Real.zero_rpow (one_div_pos.mpr h1α).ne']; ring
    have hL₀_le : L₀ ≤ l0l1K0 α L₀ := by
      rw [l0l1K0_def]; have : 0 ≤ (2 : ℝ) ^ (α * l0l1Exp α) := by positivity
      nlinarith
    rw [hK1, hK2]; have h1 := hF.norm_sub_le hx hy; simp only [zero_mul, add_zero] at h1 ⊢
    exact h1.trans (mul_le_mul_of_nonneg_right hL₀_le (norm_nonneg _))
  rcases eq_or_lt_of_le (norm_nonneg (x - y)) with hD0 | hD
  · have h1 := hF.norm_sub_le hx hy; rw [← hD0, mul_zero] at h1 ⊢; exact h1
  let D := ‖x - y‖
  let M := sSup ((fun w ↦ ‖F w‖ ^ α) '' segment ℝ x y)
  have hM := hF.sSup_norm_rpow_segment_nonneg hU hx hy
  have hbound : ∀ n : ℕ, ‖F x - F y‖ ≤
      ((L₀ + L₁ * ((L₀ + L₁ * M) * (D / ((n : ℝ) + 1))) ^ α + 1 / ((n : ℝ) + 1)) *
          ((2 : ℝ) ^ (α * l0l1Exp α) + 1) +
        l0l1K1 α L₁ * ‖F y‖ ^ α + l0l1K2 α L₁ * D ^ l0l1Exp α) * D := by
    intro n
    let N : ℕ := n + 1
    have hN : 0 < (N : ℝ) := by positivity
    let h := D / (N : ℝ)
    have hh : 0 < h := div_pos hD hN
    let δ := (L₀ + L₁ * M) * h
    have hδ : 0 ≤ δ := by positivity
    let L₀' := L₀ + L₁ * δ ^ α + 1 / (N : ℝ)
    have hL₀' : 0 < L₀' := by positivity
    let c := (L₀' / L₁) ^ (1 / α)
    have hc : 0 < c := Real.rpow_pos_of_pos (div_pos hL₀' hL₁) _
    have hc_pow : L₁ * c ^ α = L₀' := by
      rw [← Real.rpow_mul (div_pos hL₀' hL₁).le, one_div_mul_cancel hα0.ne', Real.rpow_one,
        mul_div_cancel₀ _ hL₁.ne']
    let V : ℕ → ℝ := fun k ↦ c + ‖F (subdivPt x y N k)‖
    have hV_pos : ∀ k, 0 < V k := fun k ↦ add_pos_of_pos_of_nonneg hc (norm_nonneg _)
    have hstep_F : ∀ k < N, ‖F (subdivPt x y N (k + 1)) - F (subdivPt x y N k)‖ ≤
        (L₀' + L₁ * ‖F (subdivPt x y N k)‖ ^ α) * h := fun k hk ↦ by
      refine (subdiv_step_f_sub_le hU hF hx hy hN hk
        (B := ‖F (subdivPt x y N k)‖ ^ α + δ ^ α) fun u hu ↦
          (Real.rpow_le_rpow (norm_nonneg _) hu hα0.le).trans
            (rpow_add_le_add_rpow (norm_nonneg _) hδ hα0 hα.le)).trans ?_
      exact mul_le_mul_of_nonneg_right
        (by dsimp only [L₀']; linarith [div_nonneg zero_le_one hN.le]) hh.le
    have hV_ind : ∀ k ≤ N,
        (V k) ^ (1 - α) ≤ (V 0) ^ (1 - α) + (k : ℝ) * ((1 - α) * (2 : ℝ) ^ (1 - α) * L₁ * h) := by
      intro k hk; induction k with
      | zero => simp
      | succ m ihm =>
        have hm_lt : m < N := Nat.lt_of_succ_le hk
        have h1 : V (m + 1) - V m ≤ ‖F (subdivPt x y N (m + 1)) - F (subdivPt x y N m)‖ := by
          have : ‖F (subdivPt x y N (m + 1))‖ ≤ ‖F (subdivPt x y N m)‖ +
              ‖F (subdivPt x y N (m + 1)) - F (subdivPt x y N m)‖ := by
            calc
              ‖F (subdivPt x y N (m + 1))‖
                = ‖F (subdivPt x y N m) +
                    (F (subdivPt x y N (m + 1)) - F (subdivPt x y N m))‖ := by abel_nf
              _ ≤ _ := norm_add_le _ _
          linarith
        have h2 : L₀' + L₁ * ‖F (subdivPt x y N m)‖ ^ α ≤ L₁ * (2 : ℝ) ^ (1 - α) * (V m) ^ α := by
          have hc_conc := add_rpow_le_two_rpow_mul hc.le (norm_nonneg (F (subdivPt x y N m)))
            hα0.le hα.le
          calc
            L₀' + L₁ * ‖F (subdivPt x y N m)‖ ^ α
              = L₁ * (c ^ α + ‖F (subdivPt x y N m)‖ ^ α) := by rw [← hc_pow]; ring
            _ ≤ L₁ * ((2 : ℝ) ^ (1 - α) * (V m) ^ α) := mul_le_mul_of_nonneg_left hc_conc hL₁.le
            _ = L₁ * (2 : ℝ) ^ (1 - α) * (V m) ^ α := by ring
        have hVm_diff := h1.trans ((hstep_F m hm_lt).trans (mul_le_mul_of_nonneg_right h2 hh.le))
        have hinc := rpow_one_sub_sub_le (hV_pos m) (hV_pos (m + 1)) hα0 hα (by positivity)
          hVm_diff
        have hVm_pow_pos : 0 < (V m) ^ α := Real.rpow_pos_of_pos (hV_pos m) α
        have hsimp : (1 - α) * ((V m) ^ α)⁻¹ * (L₁ * (2 : ℝ) ^ (1 - α) * (V m) ^ α * h) =
            (1 - α) * (2 : ℝ) ^ (1 - α) * L₁ * h := by field_simp [hVm_pow_pos.ne']
        rw [hsimp] at hinc; have ih_m := ihm hm_lt.le; push_cast; linarith
    have hz0 : subdivPt x y N 0 = y := by simp [subdivPt]
    refine (norm_sub_le_of_subdiv_step_bound hN
      (C := L₀' * ((2 : ℝ) ^ (α * l0l1Exp α) + 1) + l0l1K1 α L₁ * ‖F y‖ ^ α +
        l0l1K2 α L₁ * D ^ l0l1Exp α) fun k hk ↦ ?_).trans_eq
      (by simp only [L₀', δ, h, N, D]; push_cast; rfl)
    have hVk_1α : (V k) ^ (1 - α) ≤ (V 0) ^ (1 - α) + (1 - α) * (2 : ℝ) ^ (1 - α) * L₁ * D := by
      have h1 := hV_ind k hk.le
      have h2 : (k : ℝ) * ((1 - α) * (2 : ℝ) ^ (1 - α) * L₁ * h) ≤
          (1 - α) * (2 : ℝ) ^ (1 - α) * L₁ * D := by
        calc
          (k : ℝ) * ((1 - α) * (2 : ℝ) ^ (1 - α) * L₁ * h) ≤
              (N : ℝ) * ((1 - α) * (2 : ℝ) ^ (1 - α) * L₁ * h) :=
            mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk.le) (by positivity)
          _ = _ := by simp only [h]; field_simp [hN.ne']
      linarith
    simp only [V, hz0] at hVk_1α
    exact (hstep_F k hk).trans (mul_le_mul_of_nonneg_right
      (rpow_subdiv_coef_bound hα0 hα hL₀' hL₁ hD (norm_nonneg _) (norm_nonneg _) hVk_1α) hh.le)
  have htend : Tendsto (fun n : ℕ ↦
      ((L₀ + L₁ * ((L₀ + L₁ * M) * (D / ((n : ℝ) + 1))) ^ α + 1 / ((n : ℝ) + 1)) *
          ((2 : ℝ) ^ (α * l0l1Exp α) + 1) +
        l0l1K1 α L₁ * ‖F y‖ ^ α + l0l1K2 α L₁ * D ^ l0l1Exp α) * D)
      atTop (𝓝 ((l0l1K0 α L₀ + l0l1K1 α L₁ * ‖F y‖ ^ α + l0l1K2 α L₁ * D ^ l0l1Exp α) * D)) := by
    have hδ_tend : Tendsto (fun n : ℕ ↦ (L₀ + L₁ * M) * (D / ((n : ℝ) + 1))) atTop (𝓝 0) := by
      simpa using (tendsto_div_add_nat D 1).const_mul (L₀ + L₁ * M)
    have hδ_pow : Tendsto (fun n : ℕ ↦ ((L₀ + L₁ * M) * (D / ((n : ℝ) + 1))) ^ α)
        atTop (𝓝 0) := by
      simpa [Real.zero_rpow hα0.ne'] using hδ_tend.rpow_const (Or.inr hα0.le)
    have hL₀'_tend : Tendsto (fun n : ℕ ↦
        L₀ + L₁ * ((L₀ + L₁ * M) * (D / ((n : ℝ) + 1))) ^ α + 1 / ((n : ℝ) + 1))
        atTop (𝓝 L₀) := by
      simpa using (tendsto_const_nhds.add (hδ_pow.const_mul L₁)).add (tendsto_div_add_nat 1 1)
    have hK0_tend : Tendsto (fun n : ℕ ↦
        (L₀ + L₁ * ((L₀ + L₁ * M) * (D / ((n : ℝ) + 1))) ^ α + 1 / ((n : ℝ) + 1)) *
          ((2 : ℝ) ^ (α * l0l1Exp α) + 1)) atTop (𝓝 (l0l1K0 α L₀)) := by
      rw [l0l1K0_def]; exact hL₀'_tend.mul_const _
    exact ((hK0_tend.add tendsto_const_nhds).add tendsto_const_nhds).mul_const D
  exact le_of_tendsto_of_tendsto' tendsto_const_nhds htend hbound

/-- Pointwise operator-norm upper bound for $\alpha$-symmetric $(L_0, L_1)$-Lipschitz operators
with $\alpha \in (0, 1)$ on convex sets. -/
theorem IsL0L1LipschitzOn.norm_le_rpow {U : Set E} {α L₀ L₁ : ℝ} {F : E → E}
    (hU : Convex ℝ U) (hF : IsL0L1LipschitzOn U α L₀ L₁ F) (hα : α < 1)
    {x y : E} (hx : x ∈ U) (hy : y ∈ U) :
    ‖F x‖ ≤ ‖F y‖ +
      (l0l1K0 α L₀ + l0l1K1 α L₁ * ‖F y‖ ^ α + l0l1K2 α L₁ * ‖x - y‖ ^ l0l1Exp α) * ‖x - y‖ := by
  calc
    ‖F x‖ = ‖F y + (F x - F y)‖ := by abel_nf
    _ ≤ ‖F y‖ + ‖F x - F y‖ := norm_add_le _ _
    _ ≤ _ := by gcongr; exact hF.norm_sub_le_rpow hU hα hx hy

end NormedSpace

/-! ### Strong Monotonicity Lower Bounds -/

section InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma le_of_stronglyMonotone_radial_limit {U : Set E} {μ C : ℝ} {F : E → E}
    {φ : ℝ → ℝ} (hU : Convex ℝ U) (hnt : U.Nontrivial)
    (hsm : GameTheory.IsStronglyMonotoneOperatorOn U μ F) {x : E} (hx : x ∈ U)
    (hlip : ∀ y ∈ U, ‖F y - F x‖ ≤ φ ‖y - x‖ * ‖y - x‖)
    (htend : Tendsto φ (𝓝 0) (𝓝 C)) : μ ≤ C := by
  obtain ⟨z, hz, hzx⟩ := hnt.exists_ne x
  have hdist : 0 < ‖z - x‖ := norm_sub_pos_iff.mpr hzx
  let t : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 2)
  let y : ℕ → E := fun n ↦ (1 - t n) • x + t n • z
  have hbound : ∀ n : ℕ, μ ≤ φ (t n * ‖z - x‖) := by
    intro n
    have htn_pos : 0 < t n := by positivity
    have htn_le : t n ≤ 1 := div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
      (by positivity)
    have hyn_mem : y n ∈ U := hU hx hz (sub_nonneg.mpr htn_le) htn_pos.le (sub_add_cancel 1 (t n))
    have hyx_eq : y n - x = t n • (z - x) := by
      simp only [y]; rw [sub_smul, one_smul, smul_sub]; abel
    have hyx_norm : ‖y n - x‖ = t n * ‖z - x‖ := by
      rw [hyx_eq, norm_smul, Real.norm_of_nonneg htn_pos.le]
    have hyx_pos : 0 < ‖y n - x‖ := by rw [hyx_norm]; positivity
    have hmul : μ * ‖y n - x‖ ^ 2 ≤ φ ‖y n - x‖ * ‖y n - x‖ ^ 2 := by
      calc
        μ * ‖y n - x‖ ^ 2 ≤ ⟪F (y n) - F x, y n - x⟫ :=
          GameTheory.isStronglyMonotoneOperatorOn_iff.mp hsm (y n) hyn_mem x hx
        _ ≤ ‖F (y n) - F x‖ * ‖y n - x‖ := real_inner_le_norm _ _
        _ ≤ (φ ‖y n - x‖ * ‖y n - x‖) * ‖y n - x‖ :=
          mul_le_mul_of_nonneg_right (hlip (y n) hyn_mem) hyx_pos.le
        _ = φ ‖y n - x‖ * ‖y n - x‖ ^ 2 := by ring
    rw [← hyx_norm]
    exact le_of_mul_le_mul_right hmul (sq_pos_of_pos hyx_pos)
  have harg : Tendsto (fun n : ℕ ↦ t n * ‖z - x‖) atTop (𝓝 0) := by
    simpa [t, one_div] using (tendsto_div_add_nat 1 2).mul_const ‖z - x‖
  exact le_of_tendsto_of_tendsto' tendsto_const_nhds (htend.comp harg) hbound

/-- On a nontrivial convex subset $U$ of a real inner product space, any $\mu$-strongly monotone
$1$-symmetric $(L_0, L_1)$-Lipschitz operator satisfies $\mu \le L_0 + L_1 \|F(x)\|$ at every
$x \in U$. -/
theorem IsL0L1LipschitzOn.le_of_isStronglyMonotoneOperatorOn_one {U : Set E} {L₀ L₁ μ : ℝ}
    {F : E → E} (hU : Convex ℝ U) (hnt : U.Nontrivial)
    (hF : IsL0L1LipschitzOn U 1 L₀ L₁ F)
    (hsm : GameTheory.IsStronglyMonotoneOperatorOn U μ F) {x : E} (hx : x ∈ U) :
    μ ≤ L₀ + L₁ * ‖F x‖ := by
  refine le_of_stronglyMonotone_radial_limit hU hnt hsm hx
    (φ := fun r ↦ (L₀ + L₁ * ‖F x‖) * Real.exp (L₁ * r))
    (fun y hy ↦ hF.norm_sub_le_exp hU hy hx) ?_
  have hc : Continuous fun r : ℝ ↦ (L₀ + L₁ * ‖F x‖) * Real.exp (L₁ * r) := by fun_prop
  simpa using (hc.continuousAt (x := 0)).tendsto

/-- On a nontrivial convex subset $U$ of a real inner product space, any $\mu$-strongly monotone
$\alpha$-symmetric $(L_0, L_1)$-Lipschitz operator with $\alpha \in (0, 1)$ satisfies
$\mu \le K_0(\alpha, L_0) + K_1(\alpha, L_1) \|F(x)\|^\alpha$ at every $x \in U$. -/
theorem IsL0L1LipschitzOn.le_of_isStronglyMonotoneOperatorOn_lt_one {U : Set E} {α L₀ L₁ μ : ℝ}
    {F : E → E} (hU : Convex ℝ U) (hnt : U.Nontrivial)
    (hF : IsL0L1LipschitzOn U α L₀ L₁ F) (hα : α < 1)
    (hsm : GameTheory.IsStronglyMonotoneOperatorOn U μ F) {x : E} (hx : x ∈ U) :
    μ ≤ l0l1K0 α L₀ + l0l1K1 α L₁ * ‖F x‖ ^ α := by
  have hp_pos : 0 < l0l1Exp α := l0l1Exp_pos hF.alpha_pos hα
  refine le_of_stronglyMonotone_radial_limit hU hnt hsm hx
    (φ := fun r ↦ l0l1K0 α L₀ + l0l1K1 α L₁ * ‖F x‖ ^ α + l0l1K2 α L₁ * r ^ l0l1Exp α)
    (fun y hy ↦ hF.norm_sub_le_rpow hU hα hy hx) ?_
  have hpow : Tendsto (fun r : ℝ ↦ r ^ l0l1Exp α) (𝓝 0) (𝓝 0) := by
    simpa [Real.zero_rpow hp_pos.ne'] using
      (Real.continuousAt_rpow_const 0 (l0l1Exp α) (Or.inr hp_pos.le)).tendsto
  simpa using tendsto_const_nhds.add (hpow.const_mul (l0l1K2 α L₁))

end InnerProductSpace

/-! ### Separation Witnesses -/

/-- The quadratic map $x \mapsto x^2$ on $[0, \infty)$ is $(1/2)$-symmetric $(0, 2)$-Lipschitz. -/
theorem isL0L1LipschitzOn_Ici_sq :
    IsL0L1LipschitzOn (Set.Ici (0 : ℝ)) (1 / 2) 0 2 (fun x : ℝ ↦ x ^ 2) := by
  have hcont : ContinuousOn (fun x : ℝ ↦ x ^ 2) (Set.Ici 0) := (continuous_pow 2).continuousOn
  refine ⟨by norm_num, by norm_num, le_rfl, by norm_num, hcont, fun x hx y hy ↦ ?_⟩
  dsimp only
  have hbdd := bddAbove_norm_rpow_segment_of_continuousOn (convex_Ici 0) hcont
    (by norm_num : (0 : ℝ) ≤ 1 / 2) hx hy
  have hsq_half : ∀ {u : ℝ}, 0 ≤ u → ‖u ^ 2‖ ^ (1 / 2 : ℝ) = u := fun {u} hu ↦ by
    rw [Real.norm_of_nonneg (sq_nonneg u), ← Real.sqrt_eq_rpow, Real.sqrt_sq hu]
  have hx_le : x ≤ sSup ((fun u : ℝ ↦ ‖u ^ 2‖ ^ (1 / 2 : ℝ)) '' segment ℝ x y) :=
    (hsq_half hx).symm.trans_le (le_csSup hbdd ⟨x, left_mem_segment ℝ x y, rfl⟩)
  have hy_le : y ≤ sSup ((fun u : ℝ ↦ ‖u ^ 2‖ ^ (1 / 2 : ℝ)) '' segment ℝ x y) :=
    (hsq_half hy).symm.trans_le (le_csSup hbdd ⟨y, right_mem_segment ℝ x y, rfl⟩)
  calc
    ‖x ^ 2 - y ^ 2‖ = ‖(x + y) * (x - y)‖ := by ring_nf
    _ = (x + y) * ‖x - y‖ := by rw [norm_mul, Real.norm_of_nonneg (add_nonneg hx hy)]
    _ ≤ (0 + 2 * sSup ((fun u : ℝ ↦ ‖u ^ 2‖ ^ (1 / 2 : ℝ)) '' segment ℝ x y)) * ‖x - y‖ :=
      mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)

/-- The quadratic map $x \mapsto x^2$ on $[0, \infty)$ is not $K$-Lipschitz for any $K \ge 0$. -/
theorem not_lipschitzOnWith_Ici_sq (K : ℝ≥0) :
    ¬ LipschitzOnWith K (fun x : ℝ ↦ x ^ 2) (Set.Ici (0 : ℝ)) := by
  intro hK
  have hpos : 0 < (K : ℝ) + 1 := by positivity
  have h := hK.norm_sub_le (Set.mem_Ici.mpr hpos.le) (Set.mem_Ici.mpr le_rfl)
  rw [show ‖((K : ℝ) + 1) ^ 2 - (0 : ℝ) ^ 2‖ = ((K : ℝ) + 1) ^ 2 by
        simp [Real.norm_of_nonneg (sq_nonneg _)],
      show ‖((K : ℝ) + 1) - (0 : ℝ)‖ = (K : ℝ) + 1 by simp [Real.norm_of_nonneg hpos.le]] at h
  nlinarith

/-- The exponential map $x \mapsto \exp(x)$ on $\mathbb{R}$ is $1$-symmetric $(0, 1)$-Lipschitz
on $\mathbb{R}$. -/
theorem isL0L1LipschitzOn_univ_exp :
    IsL0L1LipschitzOn (Set.univ : Set ℝ) 1 0 1 Real.exp := by
  refine isL0L1LipschitzOn_of_hasFDerivAt convex_univ zero_lt_one le_rfl le_rfl zero_le_one
    (J := fun x ↦ ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (Real.exp x))
    (fun x _ ↦ (Real.hasDerivAt_exp x).hasFDerivAt) fun x _ ↦ ?_
  rw [Real.rpow_one, zero_add, one_mul]
  exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ by simp [mul_comm]

/-- The super-exponential map $x \mapsto \exp(x^2)$ on $\mathbb{R}$ is not $1$-symmetric
$(L_0, L_1)$-Lipschitz for any $L_0, L_1 \in \mathbb{R}$. -/
theorem not_isL0L1LipschitzOn_univ_exp_sq (L₀ L₁ : ℝ) :
    ¬ IsL0L1LipschitzOn (Set.univ : Set ℝ) 1 L₀ L₁ (fun x : ℝ ↦ Real.exp (x ^ 2)) := by
  intro hF
  have hL₀ := hF.L0_nonneg; have hL₁ := hF.L1_nonneg
  let t : ℝ := L₀ + 2 * L₁ + 2
  have ht_pos : 0 < t := by positivity
  have h1 := hF.norm_sub_le_exp convex_univ (Set.mem_univ t) (Set.mem_univ (0 : ℝ))
  have hlhs : Real.exp (t ^ 2) - 1 ≤ ‖Real.exp (t ^ 2) - Real.exp ((0 : ℝ) ^ 2)‖ := by
    rw [show Real.exp ((0 : ℝ) ^ 2) = 1 by simp,
      Real.norm_of_nonneg (sub_nonneg.mpr (Real.one_le_exp (sq_nonneg t)))]
  rw [show ‖t - (0 : ℝ)‖ = t by simp [Real.norm_of_nonneg ht_pos.le],
    show ‖Real.exp ((0 : ℝ) ^ 2)‖ = 1 by simp, mul_one] at h1
  have hub : Real.exp (t ^ 2) ≤ 1 + (L₀ + L₁) * Real.exp (L₁ * t) * t := by linarith
  have hexp_split : Real.exp (t ^ 2) = Real.exp (L₁ * t) * Real.exp (t * (t - L₁)) := by
    rw [← Real.exp_add]; ring_nf
  have hexp_L1 : 1 ≤ Real.exp (L₁ * t) := Real.one_le_exp (by positivity)
  have hexp_rem : 1 + t * (t - L₁) ≤ Real.exp (t * (t - L₁)) := by
    linarith [Real.add_one_le_exp (t * (t - L₁))]
  have hsub_t : t - L₁ = L₀ + L₁ + 2 := by simp [t]; ring
  have hlb : 1 + (L₀ + L₁ + 2) * Real.exp (L₁ * t) * t ≤ Real.exp (t ^ 2) := by
    rw [hexp_split]
    calc
      1 + (L₀ + L₁ + 2) * Real.exp (L₁ * t) * t
        ≤ Real.exp (L₁ * t) + Real.exp (L₁ * t) * (t * (L₀ + L₁ + 2)) := by
          have : 0 ≤ Real.exp (L₁ * t) * (t * (L₀ + L₁ + 2)) := by positivity
          linarith
      _ = Real.exp (L₁ * t) * (1 + t * (t - L₁)) := by rw [hsub_t]; ring
      _ ≤ Real.exp (L₁ * t) * Real.exp (t * (t - L₁)) :=
          mul_le_mul_of_nonneg_left hexp_rem (Real.exp_nonneg _)
  have hexp_pos : 0 < Real.exp (L₁ * t) * t := mul_pos (Real.exp_pos _) ht_pos
  nlinarith

end MonotoneOperator
