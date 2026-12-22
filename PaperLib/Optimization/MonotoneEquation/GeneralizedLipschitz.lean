module

public import PaperLib.Analysis.FormalizedPaper.FirmlyNonexpansive
public import PaperLib.Optimization.FirstOrder.AffineSmoothness
public import PaperLib.Optimization.MonotoneOperator.GeneralizedLipschitz
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Topology.MetricSpace.Holder

import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Generalized $(L_0, L_1)$-Lipschitz and Hölder-Continuous Operators

Coordinate-free theory of generalized $(L_0, L_1)$-Lipschitz operators on arbitrary real normed
spaces $E$ together with a real-normed-space bridge to Mathlib's `HolderWith`, a bridge to
`MonotoneOperator.IsL0L1LipschitzOn`, and concrete nontrivial positive and negative witnesses:

1. **Generalized $(L_0, L_1)$-Lipschitz operators** (`MonotoneEquation.IsL0L1Lipschitz`):
   defined via segment boundedness and the segment-supremum bound
   $\|F(x) - F(y)\| \le \bigl(L_0 + L_1 \sup_{u \in [x, y]} \|F(u)\|\bigr) \|x - y\|$, with
   monotonicity in $(L_0, L_1)$, global Lipschitz specializations, the exact equivalence at
   $L_1 = 0$, the gradient bridge from `Optimization.IsL0L1Smooth`, a sufficient Fréchet
   derivative criterion (`isL0L1Lipschitz_of_hasFDerivAt`), and equivalence with
   `MonotoneOperator.IsL0L1LipschitzOn Set.univ 1` for `L₀, L₁ ≥ 0`.
2. **Linewise regularity, segment-maximum attainment, and Grönwall bounds**:
   for $L_0, L_1 \ge 0$, every $(L_0, L_1)$-Lipschitz operator is Lipschitz, continuous, and
   absolutely continuous along every affine line segment, and (by factoring onto
   `MonotoneOperator.IsL0L1LipschitzOn`) attains its segment norm supremum at some
   $\theta \in [0, 1]$ (`isL0L1Lipschitz_iff_exists_max`), satisfies the Grönwall growth bound
   $L_0 + L_1 \|F(y)\| \le (L_0 + L_1 \|F(x)\|) e^{L_1 \|x - y\|}$, obeys the exponential increment
   estimates $\|F(x) - F(y)\| \le (L_0 + L_1 \|F(x)\|) e^{L_1 \|x - y\|} \|x - y\|$ (for
   $L_0, L_1 \ge 0$) and $\|F(x) - F(y)\| \le (L_0 + L_1 \|F(x)\|) (e^{L_1 \|x - y\|} - 1) / L_1$
   (for $L_1 > 0$), and is globally continuous on $E$.
3. **Hölder continuity on real normed spaces**:
   norm-difference characterization of Mathlib's `HolderWith`, pointwise norm bound, and the
   $\nu = 1$ Lipschitz equivalence.
4. **Nontrivial witnesses**:
   the planar hyperbolic saddle operator `MonotoneEquation.sinhSaddleOp` on `WithLp 2 (ℝ × ℝ)`
   (1-strongly monotone, unique zero at $0$, not globally Lipschitz, and
   $(\sqrt{1 + \rho^2}, 1 + |\rho|)$-Lipschitz) together with the sharpness counterexample
   $x \mapsto e^{x^2}$ on $\mathbb{R}$ (`not_isL0L1Lipschitz_exp_sq`).

## Main declarations

- Core definition, specializations, and `MonotoneOperator` bridge:
  `MonotoneEquation.IsL0L1Lipschitz`, `MonotoneEquation.isL0L1Lipschitz_def`,
  `MonotoneEquation.isL0L1Lipschitz_iff`, `MonotoneEquation.IsL0L1Lipschitz.bddAbove_norm_segment`,
  `MonotoneEquation.IsL0L1Lipschitz.norm_sub_le`, `MonotoneEquation.sSup_norm_segment_nonneg`,
  `MonotoneEquation.IsL0L1Lipschitz.mono`, `MonotoneEquation.isL0L1Lipschitz_of_norm_sub_le`,
  `MonotoneEquation.isL0L1Lipschitz_of_lipschitzWith`,
  `MonotoneEquation.isL0L1Lipschitz_zero_iff_norm_sub_le`,
  `MonotoneEquation.isL0L1Lipschitz_gradient_of_isL0L1Smooth`,
  `MonotoneEquation.isL0L1Lipschitz_of_hasFDerivAt`,
  `MonotoneEquation.isL0L1Lipschitz_of_isL0L1LipschitzOn`,
  `MonotoneEquation.IsL0L1Lipschitz.to_isL0L1LipschitzOn`,
  `MonotoneEquation.isL0L1Lipschitz_iff_isL0L1LipschitzOn`.
- Line regularity, segment maximum, and Grönwall bounds:
  `MonotoneEquation.IsL0L1Lipschitz.lipschitzOnWith_line`,
  `MonotoneEquation.IsL0L1Lipschitz.continuousOn_line`,
  `MonotoneEquation.IsL0L1Lipschitz.absolutelyContinuousOnInterval_line`,
  `MonotoneEquation.IsL0L1Lipschitz.exists_isMaxOn_norm_segment`,
  `MonotoneEquation.isL0L1Lipschitz_iff_exists_max`,
  `MonotoneEquation.IsL0L1Lipschitz.localLipschitz_le_mul_exp`,
  `MonotoneEquation.IsL0L1Lipschitz.norm_sub_le_mul_exp`,
  `MonotoneEquation.IsL0L1Lipschitz.norm_sub_le_exp_sub_one_div`,
  `MonotoneEquation.IsL0L1Lipschitz.continuous`.
- Hölder-continuity bridge: `MonotoneEquation.holderWith_iff_norm_sub_le`,
  `MonotoneEquation.holderWith_norm_sub_le`, `MonotoneEquation.holderWith_one_iff_lipschitzWith`.
- Nontrivial witnesses: `MonotoneEquation.sinhSaddleOp`, `MonotoneEquation.sinhSaddleOp_def`,
  `MonotoneEquation.sinhSaddleOp_fst`, `MonotoneEquation.sinhSaddleOp_snd`,
  `MonotoneEquation.sinhSaddleOp_zero`, `MonotoneEquation.sinhSaddleOp_eq_zero_iff`,
  `MonotoneEquation.isStronglyMonotoneOperator_one_sinhSaddleOp`,
  `MonotoneEquation.not_lipschitzWith_sinhSaddleOp`,
  `MonotoneEquation.isL0L1Lipschitz_sinhSaddleOp`, `MonotoneEquation.not_isL0L1Lipschitz_exp_sq`.

## References

* TaeHo Yoon, Sayantan Choudhury, Ezra Greenberg, Nicolas Loizou, *Polyak-Type Extragradient
  Methods for Monotone Root-Finding Problems*, arXiv:2609.26581 (2026) (source licensed under CC
  BY 4.0).
-/

public section

open Filter Set Topology
open scoped InnerProductSpace NNReal

namespace MonotoneEquation

/-! ### Generalized $(L_0, L_1)$-Lipschitz Operators -/

section CoreDefinitions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Generalized $(L_0, L_1)$-Lipschitz operator.** An operator `F : E → E` on a real normed space
is `(L₀, L₁)`-Lipschitz if `u ↦ ‖F u‖` is bounded above on every closed line segment `segment ℝ x y`
and satisfies `‖F x - F y‖ ≤ (L₀ + L₁ * sSup ((fun u ↦ ‖F u‖) '' segment ℝ x y)) * ‖x - y‖` for all
`x, y ∈ E`. -/
@[expose] def IsL0L1Lipschitz (L₀ L₁ : ℝ) (F : E → E) : Prop :=
  ∀ x y : E,
    BddAbove ((fun u ↦ ‖F u‖) '' segment ℝ x y) ∧
      ‖F x - F y‖ ≤ (L₀ + L₁ * sSup ((fun u ↦ ‖F u‖) '' segment ℝ x y)) * ‖x - y‖

/-- Definitional unfolding of `MonotoneEquation.IsL0L1Lipschitz`. -/
theorem isL0L1Lipschitz_def (L₀ L₁ : ℝ) (F : E → E) :
    IsL0L1Lipschitz L₀ L₁ F =
      (∀ x y : E,
        BddAbove ((fun u ↦ ‖F u‖) '' segment ℝ x y) ∧
          ‖F x - F y‖ ≤ (L₀ + L₁ * sSup ((fun u ↦ ‖F u‖) '' segment ℝ x y)) * ‖x - y‖) :=
  rfl

/-- Characterization of `MonotoneEquation.IsL0L1Lipschitz`. -/
@[simp, grind =]
theorem isL0L1Lipschitz_iff (L₀ L₁ : ℝ) (F : E → E) :
    IsL0L1Lipschitz L₀ L₁ F ↔
      ∀ x y : E,
        BddAbove ((fun u ↦ ‖F u‖) '' segment ℝ x y) ∧
          ‖F x - F y‖ ≤ (L₀ + L₁ * sSup ((fun u ↦ ‖F u‖) '' segment ℝ x y)) * ‖x - y‖ :=
  Iff.rfl

private lemma nonempty_norm_segment (F : E → E) (x y : E) :
    ((fun u ↦ ‖F u‖) '' segment ℝ x y).Nonempty :=
  ⟨‖F x‖, x, left_mem_segment ℝ x y, rfl⟩

/-- The supremum of `‖F u‖` over a closed line segment `segment ℝ x y` is nonnegative. -/
theorem sSup_norm_segment_nonneg (F : E → E) (x y : E) :
    0 ≤ sSup ((fun u ↦ ‖F u‖) '' segment ℝ x y) :=
  Real.sSup_nonneg fun _ ⟨_, _, hr⟩ ↦ hr ▸ norm_nonneg _

namespace IsL0L1Lipschitz

/-- Boundedness of `u ↦ ‖F u‖` on every closed line segment `segment ℝ x y`. -/
theorem bddAbove_norm_segment {L₀ L₁ : ℝ} {F : E → E} (h : IsL0L1Lipschitz L₀ L₁ F) (x y : E) :
    BddAbove ((fun u ↦ ‖F u‖) '' segment ℝ x y) :=
  (h x y).1

/-- Segment-supremum Lipschitz increment bound of `IsL0L1Lipschitz`. -/
theorem norm_sub_le {L₀ L₁ : ℝ} {F : E → E} (h : IsL0L1Lipschitz L₀ L₁ F) (x y : E) :
    ‖F x - F y‖ ≤ (L₀ + L₁ * sSup ((fun u ↦ ‖F u‖) '' segment ℝ x y)) * ‖x - y‖ :=
  (h x y).2

/-- Monotonicity of `IsL0L1Lipschitz` in the parameters `L₀ ≤ L₀'` and `L₁ ≤ L₁'`. -/
theorem mono {L₀ L₁ L₀' L₁' : ℝ} {F : E → E} (h : IsL0L1Lipschitz L₀ L₁ F)
    (hL₀ : L₀ ≤ L₀') (hL₁ : L₁ ≤ L₁') : IsL0L1Lipschitz L₀' L₁' F := fun x y ↦ by
  refine ⟨h.bddAbove_norm_segment x y, (h.norm_sub_le x y).trans ?_⟩
  have hs := sSup_norm_segment_nonneg F x y
  exact mul_le_mul_of_nonneg_right (by nlinarith) (norm_nonneg _)

end IsL0L1Lipschitz

/-- Every globally `L₀`-Lipschitz operator (expressed via norm differences) is `(L₀, L₁)`-Lipschitz
for every `L₁ ≥ 0`. -/
theorem isL0L1Lipschitz_of_norm_sub_le {L₀ L₁ : ℝ} {F : E → E}
    (hF : ∀ x y : E, ‖F x - F y‖ ≤ L₀ * ‖x - y‖) (hL₁ : 0 ≤ L₁) :
    IsL0L1Lipschitz L₀ L₁ F := fun x y ↦ by
  refine ⟨⟨‖F x‖ + max L₀ 0 * ‖y - x‖, ?_⟩, ?_⟩
  · rintro _ ⟨u, hu, rfl⟩
    rw [segment_eq_image'] at hu
    obtain ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩ := hu
    have hdiff : ‖x + θ • (y - x) - x‖ = θ * ‖y - x‖ := by
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hθ0]
    have hstep : ‖F (x + θ • (y - x)) - F x‖ ≤ max L₀ 0 * ‖y - x‖ := by
      calc ‖F (x + θ • (y - x)) - F x‖
          ≤ L₀ * ‖x + θ • (y - x) - x‖ := hF _ x
        _ = L₀ * (θ * ‖y - x‖) := by rw [hdiff]
        _ ≤ max L₀ 0 * (θ * ‖y - x‖) :=
            mul_le_mul_of_nonneg_right (le_max_left L₀ 0) (mul_nonneg hθ0 (norm_nonneg _))
        _ ≤ max L₀ 0 * ‖y - x‖ :=
            mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) hθ1)
              (le_max_right L₀ 0)
    have htri : ‖F (x + θ • (y - x))‖ ≤ ‖F x‖ + ‖F (x + θ • (y - x)) - F x‖ := by
      have h := norm_add_le (F (x + θ • (y - x)) - F x) (F x)
      rw [sub_add_cancel] at h
      linarith
    linarith
  · refine (hF x y).trans ?_
    have hs := sSup_norm_segment_nonneg F x y
    exact mul_le_mul_of_nonneg_right (by nlinarith) (norm_nonneg _)

/-- Every `LipschitzWith L F` operator on a real normed space is `(L, L₁)`-Lipschitz for every
`L₁ ≥ 0`. -/
theorem isL0L1Lipschitz_of_lipschitzWith {L : ℝ≥0} {L₁ : ℝ} {F : E → E}
    (hF : LipschitzWith L F) (hL₁ : 0 ≤ L₁) : IsL0L1Lipschitz (L : ℝ) L₁ F :=
  isL0L1Lipschitz_of_norm_sub_le (fun x y ↦ by simpa only [dist_eq_norm] using hF.dist_le_mul x y)
    hL₁

/-- At `L₁ = 0`, generalized `(L₀, 0)`-Lipschitz continuity coincides with global `L₀`-Lipschitz
continuity. -/
theorem isL0L1Lipschitz_zero_iff_norm_sub_le {L₀ : ℝ} {F : E → E} :
    IsL0L1Lipschitz L₀ 0 F ↔ ∀ x y : E, ‖F x - F y‖ ≤ L₀ * ‖x - y‖ :=
  ⟨fun h x y ↦ by simpa only [zero_mul, add_zero] using h.norm_sub_le x y,
    fun h ↦ isL0L1Lipschitz_of_norm_sub_le h le_rfl⟩

/-- **Sufficient Fréchet-derivative criterion.** If `F : E → E` has Fréchet derivative `D x` at
every `x : E` satisfying `‖D x‖ ≤ L₀ + L₁ * ‖F x‖` with `0 ≤ L₁`, then `F` is
`(L₀, L₁)`-Lipschitz. -/
theorem isL0L1Lipschitz_of_hasFDerivAt {L₀ L₁ : ℝ} {F : E → E} {D : E → (E →L[ℝ] E)}
    (hL₁ : 0 ≤ L₁) (hD : ∀ x : E, HasFDerivAt F (D x) x)
    (hbound : ∀ x : E, ‖D x‖ ≤ L₀ + L₁ * ‖F x‖) :
    IsL0L1Lipschitz L₀ L₁ F := by
  have hcont : Continuous F := continuous_iff_continuousAt.2 fun x ↦ (hD x).continuousAt
  intro x y
  have hcomp : IsCompact (segment ℝ x y) :=
    segment_eq_image_lineMap ℝ x y ▸ isCompact_Icc.image (AffineMap.lineMap_continuous (R := ℝ))
  have hbdd : BddAbove ((fun u ↦ ‖F u‖) '' segment ℝ x y) := (hcomp.image hcont.norm).bddAbove
  refine ⟨hbdd, ?_⟩
  have hseg_bound : ∀ u ∈ segment ℝ x y,
      ‖D u‖ ≤ L₀ + L₁ * sSup ((fun w ↦ ‖F w‖) '' segment ℝ x y) := fun u hu ↦
    (hbound u).trans <| add_le_add_right
      (mul_le_mul_of_nonneg_left (le_csSup hbdd ⟨u, hu, rfl⟩) hL₁) L₀
  have hmvt := (convex_segment x y).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun u _ ↦ (hD u).hasFDerivWithinAt) hseg_bound
    (right_mem_segment ℝ x y) (left_mem_segment ℝ x y)
  exact hmvt

/-- Every `1`-symmetric `(L₀, L₁)`-Lipschitz operator on `Set.univ` in the sense of
`MonotoneOperator.IsL0L1LipschitzOn` is `MonotoneEquation.IsL0L1Lipschitz`. -/
theorem isL0L1Lipschitz_of_isL0L1LipschitzOn {L₀ L₁ : ℝ} {F : E → E}
    (hF : MonotoneOperator.IsL0L1LipschitzOn Set.univ 1 L₀ L₁ F) :
    IsL0L1Lipschitz L₀ L₁ F := fun x y ↦ by
  have hbdd := hF.bddAbove_norm_rpow_segment convex_univ (Set.mem_univ x) (Set.mem_univ y)
  have hsub := hF.norm_sub_le (Set.mem_univ x) (Set.mem_univ y)
  simpa only [Real.rpow_one] using And.intro hbdd hsub

end CoreDefinitions

section GradientBridge

/-- The gradient of an `(L₀, L₁)`-smooth convex function (`Optimization.IsL0L1Smooth`) on a real
Hilbert space is an `(L₀, L₁)`-Lipschitz operator. -/
theorem isL0L1Lipschitz_gradient_of_isL0L1Smooth {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {L₀ L₁ : ℝ} {f : E → ℝ}
    (hf : Optimization.IsL0L1Smooth L₀ L₁ f) :
    IsL0L1Lipschitz L₀ L₁ (gradient f) :=
  fun x y ↦
    ⟨Optimization.bddAbove_norm_gradient_segment hf.convexOn hf.differentiable x y,
      hf.norm_gradient_sub_le x y⟩

end GradientBridge

/-! ### Linewise Regularity, Segment-Maximum Attainment, and Grönwall Bounds -/

section LineRegularityAndGronwall

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace IsL0L1Lipschitz

/-- Along any affine line `t ↦ x + t • v`, an `(L₀, L₁)`-Lipschitz operator with `0 ≤ L₀, L₁` is
Lipschitz on every compact interval `Set.uIcc a b` with constant
`(L₀ + L₁ * sSup_{u ∈ [x + a • v, x + b • v]} ‖F u‖) * ‖v‖`. -/
theorem lipschitzOnWith_line {L₀ L₁ : ℝ} {F : E → E} (h : IsL0L1Lipschitz L₀ L₁ F)
    (hL₀ : 0 ≤ L₀) (hL₁ : 0 ≤ L₁) (x v : E) (a b : ℝ) :
    LipschitzOnWith
      (Real.toNNReal
        ((L₀ + L₁ * sSup ((fun u ↦ ‖F u‖) '' segment ℝ (x + a • v) (x + b • v))) * ‖v‖))
      (fun t : ℝ ↦ F (x + t • v)) (uIcc a b) := by
  let γ : ℝ → E := fun t ↦ x + t • v
  have hseg_sub : ∀ s ∈ uIcc a b, γ s ∈ segment ℝ (γ a) (γ b) := fun s hs ↦ by
    rcases eq_or_ne a b with rfl | _
    · simp [show s = a by simpa using hs]
    · have hmem : s ∈ segment ℝ a b := segment_eq_uIcc a b ▸ hs
      rw [segment_eq_image'] at hmem ⊢
      obtain ⟨θ, hθ, rfl⟩ := hmem
      exact ⟨θ, hθ, by simp only [γ]; module⟩
  set M := sSup ((fun u ↦ ‖F u‖) '' segment ℝ (γ a) (γ b))
  have hM0 : 0 ≤ M := sSup_norm_segment_nonneg F (γ a) (γ b)
  have hK0 : 0 ≤ (L₀ + L₁ * M) * ‖v‖ :=
    mul_nonneg (add_nonneg hL₀ (mul_nonneg hL₁ hM0)) (norm_nonneg v)
  refine LipschitzOnWith.of_dist_le_mul fun s hs t ht ↦ ?_
  rw [Real.coe_toNNReal _ hK0, dist_eq_norm, Real.dist_eq]
  have hsSup_le : sSup ((fun u ↦ ‖F u‖) '' segment ℝ (γ s) (γ t)) ≤ M :=
    csSup_le_csSup (h.bddAbove_norm_segment (γ a) (γ b)) (nonempty_norm_segment F (γ s) (γ t))
      (image_mono ((convex_segment (γ a) (γ b)).segment_subset (hseg_sub s hs) (hseg_sub t ht)))
  have hdiff_eq : ‖γ s - γ t‖ = |s - t| * ‖v‖ := by
    rw [show γ s - γ t = (s - t) • v by simp only [γ]; module, norm_smul, Real.norm_eq_abs]
  calc ‖F (γ s) - F (γ t)‖
      ≤ (L₀ + L₁ * sSup ((fun u ↦ ‖F u‖) '' segment ℝ (γ s) (γ t))) * ‖γ s - γ t‖ :=
        h.norm_sub_le (γ s) (γ t)
    _ ≤ (L₀ + L₁ * M) * (|s - t| * ‖v‖) := by
        rw [hdiff_eq]
        exact mul_le_mul_of_nonneg_right
          (add_le_add_right (mul_le_mul_of_nonneg_left hsSup_le hL₁) L₀) (by positivity)
    _ = (L₀ + L₁ * M) * ‖v‖ * |s - t| := by ring

/-- Along any affine line `t ↦ x + t • v`, an `(L₀, L₁)`-Lipschitz operator with `0 ≤ L₀, L₁` is
continuous on every compact interval `Set.uIcc a b`. -/
theorem continuousOn_line {L₀ L₁ : ℝ} {F : E → E} (h : IsL0L1Lipschitz L₀ L₁ F)
    (hL₀ : 0 ≤ L₀) (hL₁ : 0 ≤ L₁) (x v : E) (a b : ℝ) :
    ContinuousOn (fun t : ℝ ↦ F (x + t • v)) (uIcc a b) :=
  (h.lipschitzOnWith_line hL₀ hL₁ x v a b).continuousOn

/-- Along any affine line `t ↦ x + t • v`, an `(L₀, L₁)`-Lipschitz operator with `0 ≤ L₀, L₁` is
absolutely continuous on every compact interval `Set.uIcc a b`. -/
theorem absolutelyContinuousOnInterval_line {L₀ L₁ : ℝ} {F : E → E} (h : IsL0L1Lipschitz L₀ L₁ F)
    (hL₀ : 0 ≤ L₀) (hL₁ : 0 ≤ L₁) (x v : E) (a b : ℝ) :
    AbsolutelyContinuousOnInterval (fun t : ℝ ↦ F (x + t • v)) a b :=
  (h.lipschitzOnWith_line hL₀ hL₁ x v a b).absolutelyContinuousOnInterval

private lemma to_isL0L1LipschitzOn_segment {L₀ L₁ : ℝ} {F : E → E} (h : IsL0L1Lipschitz L₀ L₁ F)
    (hL₀ : 0 ≤ L₀) (hL₁ : 0 ≤ L₁) (x y : E) :
    MonotoneOperator.IsL0L1LipschitzOn (segment ℝ x y) 1 L₀ L₁ F := by
  set M := sSup ((fun u ↦ ‖F u‖) '' segment ℝ x y)
  have hM0 : 0 ≤ M := sSup_norm_segment_nonneg F x y
  have hK0 : 0 ≤ L₀ + L₁ * M := add_nonneg hL₀ (mul_nonneg hL₁ hM0)
  have hlip : LipschitzOnWith (Real.toNNReal (L₀ + L₁ * M)) F (segment ℝ x y) := by
    refine LipschitzOnWith.of_dist_le_mul fun u hu v hv ↦ ?_
    rw [Real.coe_toNNReal _ hK0, dist_eq_norm, dist_eq_norm]
    have hsSup_le : sSup ((fun w ↦ ‖F w‖) '' segment ℝ u v) ≤ M :=
      csSup_le_csSup (h.bddAbove_norm_segment x y) (nonempty_norm_segment F u v)
        (image_mono ((convex_segment x y).segment_subset hu hv))
    exact (h.norm_sub_le u v).trans
      (mul_le_mul_of_nonneg_right
        (add_le_add_right (mul_le_mul_of_nonneg_left hsSup_le hL₁) L₀) (norm_nonneg _))
  refine MonotoneOperator.isL0L1LipschitzOn_iff.mpr
    ⟨zero_lt_one, le_rfl, hL₀, hL₁, hlip.continuousOn, fun u _ v _ ↦ ?_⟩
  simpa only [Real.rpow_one] using h.norm_sub_le u v

/-- **Segment-maximum attainment.** For an `(L₀, L₁)`-Lipschitz operator with `0 ≤ L₀, L₁`, the
segment norm supremum is attained at some `θ ∈ Set.Icc 0 1`. -/
theorem exists_isMaxOn_norm_segment {L₀ L₁ : ℝ} {F : E → E} (h : IsL0L1Lipschitz L₀ L₁ F)
    (hL₀ : 0 ≤ L₀) (hL₁ : 0 ≤ L₁) (x y : E) :
    ∃ θ ∈ Icc (0 : ℝ) 1,
      ‖F (θ • x + (1 - θ) • y)‖ = sSup ((fun u ↦ ‖F u‖) '' segment ℝ x y) := by
  have h1 := (h.to_isL0L1LipschitzOn_segment hL₀ hL₁ x y).exists_mem_Icc_eq_sSup
    (convex_segment x y) (left_mem_segment ℝ x y) (right_mem_segment ℝ x y)
  simpa only [Real.rpow_one] using h1

end IsL0L1Lipschitz

/-- Equivalence between `IsL0L1Lipschitz` and the textbook segment-maximum formulation for
`0 ≤ L₀` and `0 ≤ L₁`. -/
theorem isL0L1Lipschitz_iff_exists_max {L₀ L₁ : ℝ} {F : E → E} (hL₀ : 0 ≤ L₀) (hL₁ : 0 ≤ L₁) :
    IsL0L1Lipschitz L₀ L₁ F ↔
      ∀ x y : E, ∃ θ ∈ Icc (0 : ℝ) 1,
        IsMaxOn (fun t : ℝ ↦ ‖F (t • x + (1 - t) • y)‖) (Icc 0 1) θ ∧
        ‖F x - F y‖ ≤ (L₀ + L₁ * ‖F (θ • x + (1 - θ) • y)‖) * ‖x - y‖ := by
  constructor
  · intro h x y
    obtain ⟨θ, hθ, heq⟩ := h.exists_isMaxOn_norm_segment hL₀ hL₁ x y
    refine ⟨θ, hθ, fun t ht ↦ ?_, heq.symm ▸ h.norm_sub_le x y⟩
    change ‖F (t • x + (1 - t) • y)‖ ≤ ‖F (θ • x + (1 - θ) • y)‖
    rw [heq]
    refine le_csSup (h.bddAbove_norm_segment x y) ⟨t • x + (1 - t) • y, ?_, rfl⟩
    exact ⟨t, 1 - t, ht.1, sub_nonneg.2 ht.2, add_sub_cancel t 1, rfl⟩
  · intro h x y
    obtain ⟨θ, hθ, hmax, hle⟩ := h x y
    have hbdd : BddAbove ((fun u ↦ ‖F u‖) '' segment ℝ x y) := by
      refine ⟨‖F (θ • x + (1 - θ) • y)‖, ?_⟩
      rintro _ ⟨u, ⟨a, b, ha, hb, hab, rfl⟩, rfl⟩
      have hb_eq : b = 1 - a := by linarith
      rw [hb_eq]
      exact hmax ⟨ha, by linarith⟩
    have hsSup : sSup ((fun u ↦ ‖F u‖) '' segment ℝ x y) = ‖F (θ • x + (1 - θ) • y)‖ := by
      refine le_antisymm (csSup_le (nonempty_norm_segment F x y) ?_) ?_
      · rintro _ ⟨u, ⟨a, b, ha, hb, hab, rfl⟩, rfl⟩
        have hb_eq : b = 1 - a := by linarith
        rw [hb_eq]
        exact hmax ⟨ha, by linarith⟩
      · refine le_csSup hbdd ⟨θ • x + (1 - θ) • y, ?_, rfl⟩
        exact ⟨θ, 1 - θ, hθ.1, sub_nonneg.2 hθ.2, add_sub_cancel θ 1, rfl⟩
    exact ⟨hbdd, hsSup.symm ▸ hle⟩

namespace IsL0L1Lipschitz

/-- **Grönwall growth bound on local Lipschitz moduli.** For an `(L₀, L₁)`-Lipschitz operator with
`0 ≤ L₀, L₁` on any real normed space `E`,
`L₀ + L₁ * ‖F y‖ ≤ (L₀ + L₁ * ‖F x‖) * Real.exp (L₁ * ‖x - y‖)`. -/
theorem localLipschitz_le_mul_exp {L₀ L₁ : ℝ} {F : E → E} (h : IsL0L1Lipschitz L₀ L₁ F)
    (hL₀ : 0 ≤ L₀) (hL₁ : 0 ≤ L₁) (x y : E) :
    L₀ + L₁ * ‖F y‖ ≤ (L₀ + L₁ * ‖F x‖) * Real.exp (L₁ * ‖x - y‖) := by
  rw [norm_sub_rev x y]
  exact (h.to_isL0L1LipschitzOn_segment hL₀ hL₁ x y).localLipschitz_le_mul_exp
    (convex_segment x y) (right_mem_segment ℝ x y) (left_mem_segment ℝ x y)

/-- **Exponential increment bound (valid for all `0 ≤ L₀, L₁`).** For an `(L₀, L₁)`-Lipschitz
operator on any real normed space `E`,
`‖F x - F y‖ ≤ (L₀ + L₁ * ‖F x‖) * Real.exp (L₁ * ‖x - y‖) * ‖x - y‖`. -/
theorem norm_sub_le_mul_exp {L₀ L₁ : ℝ} {F : E → E} (h : IsL0L1Lipschitz L₀ L₁ F)
    (hL₀ : 0 ≤ L₀) (hL₁ : 0 ≤ L₁) (x y : E) :
    ‖F x - F y‖ ≤ (L₀ + L₁ * ‖F x‖) * Real.exp (L₁ * ‖x - y‖) * ‖x - y‖ := by
  rw [norm_sub_rev (F x) (F y), norm_sub_rev x y]
  exact (h.to_isL0L1LipschitzOn_segment hL₀ hL₁ x y).norm_sub_le_exp
    (convex_segment x y) (right_mem_segment ℝ x y) (left_mem_segment ℝ x y)

/-- **Sharp integrated exponential increment bound (for `0 ≤ L₀` and `0 < L₁`).** For an
`(L₀, L₁)`-Lipschitz operator on any real normed space `E`,
`‖F x - F y‖ ≤ (L₀ + L₁ * ‖F x‖) * ((Real.exp (L₁ * ‖x - y‖) - 1) / L₁)`. -/
theorem norm_sub_le_exp_sub_one_div {L₀ L₁ : ℝ} {F : E → E} (h : IsL0L1Lipschitz L₀ L₁ F)
    (hL₀ : 0 ≤ L₀) (hL₁ : 0 < L₁) (x y : E) :
    ‖F x - F y‖ ≤ (L₀ + L₁ * ‖F x‖) * ((Real.exp (L₁ * ‖x - y‖) - 1) / L₁) := by
  rw [norm_sub_rev (F x) (F y), norm_sub_rev x y]
  exact (h.to_isL0L1LipschitzOn_segment hL₀ hL₁.le x y).norm_sub_le_exp_sub_one_div
    (convex_segment x y) hL₁ (right_mem_segment ℝ x y) (left_mem_segment ℝ x y)

/-- Every `(L₀, L₁)`-Lipschitz operator with `0 ≤ L₀, L₁` on a real normed space is globally
continuous. -/
theorem continuous {L₀ L₁ : ℝ} {F : E → E} (h : IsL0L1Lipschitz L₀ L₁ F)
    (hL₀ : 0 ≤ L₀) (hL₁ : 0 ≤ L₁) : Continuous F := by
  rw [continuous_iff_continuousAt]
  intro x
  rw [Metric.continuousAt_iff]
  intro ε hε
  set M := (L₀ + L₁ * ‖F x‖) * Real.exp L₁ + 1
  have hM_pos : 0 < M := by positivity
  refine ⟨min 1 (ε / M), lt_min zero_lt_one (div_pos hε hM_pos), fun y hy ↦ ?_⟩
  rw [dist_eq_norm] at hy ⊢
  have hy1 : ‖x - y‖ ≤ 1 := by
    rw [norm_sub_rev]
    exact (hy.trans_le (min_le_left _ _)).le
  have hyε : ‖x - y‖ < ε / M := by
    rw [norm_sub_rev]
    exact hy.trans_le (min_le_right _ _)
  have hstep : ‖F y - F x‖ ≤ M * ‖x - y‖ := by
    rw [norm_sub_rev]
    calc ‖F x - F y‖
        ≤ (L₀ + L₁ * ‖F x‖) * Real.exp (L₁ * ‖x - y‖) * ‖x - y‖ :=
          h.norm_sub_le_mul_exp hL₀ hL₁ x y
      _ ≤ (L₀ + L₁ * ‖F x‖) * Real.exp L₁ * ‖x - y‖ := by
          gcongr
          simpa only [mul_one] using mul_le_mul_of_nonneg_left hy1 hL₁
      _ ≤ M * ‖x - y‖ := by
          gcongr
          linarith
  calc ‖F y - F x‖ ≤ M * ‖x - y‖ := hstep
    _ < M * (ε / M) := mul_lt_mul_of_pos_left hyε hM_pos
    _ = ε := mul_div_cancel₀ ε hM_pos.ne'

/-- For `0 ≤ L₀` and `0 ≤ L₁`, any `MonotoneEquation.IsL0L1Lipschitz` operator is
`1`-symmetric `(L₀, L₁)`-Lipschitz on `Set.univ` in the sense of
`MonotoneOperator.IsL0L1LipschitzOn`. -/
theorem to_isL0L1LipschitzOn {L₀ L₁ : ℝ} {F : E → E} (h : IsL0L1Lipschitz L₀ L₁ F)
    (hL₀ : 0 ≤ L₀) (hL₁ : 0 ≤ L₁) :
    MonotoneOperator.IsL0L1LipschitzOn Set.univ 1 L₀ L₁ F := by
  refine MonotoneOperator.isL0L1LipschitzOn_iff.mpr
    ⟨zero_lt_one, le_rfl, hL₀, hL₁, (h.continuous hL₀ hL₁).continuousOn, fun x _ y _ ↦ ?_⟩
  simpa only [Real.rpow_one] using h.norm_sub_le x y

end IsL0L1Lipschitz

/-- For `0 ≤ L₀` and `0 ≤ L₁`, `MonotoneEquation.IsL0L1Lipschitz L₀ L₁ F` is equivalent to
`MonotoneOperator.IsL0L1LipschitzOn Set.univ 1 L₀ L₁ F`. -/
theorem isL0L1Lipschitz_iff_isL0L1LipschitzOn {L₀ L₁ : ℝ} {F : E → E}
    (hL₀ : 0 ≤ L₀) (hL₁ : 0 ≤ L₁) :
    IsL0L1Lipschitz L₀ L₁ F ↔ MonotoneOperator.IsL0L1LipschitzOn Set.univ 1 L₀ L₁ F :=
  ⟨fun h ↦ h.to_isL0L1LipschitzOn hL₀ hL₁, isL0L1Lipschitz_of_isL0L1LipschitzOn⟩

end LineRegularityAndGronwall

/-! ### Hölder Continuity Bridge on Real Normed Spaces -/

section HolderBridge

variable {E G : Type*} [SeminormedAddCommGroup E] [SeminormedAddCommGroup G]

/-- Norm-difference characterization of Mathlib's `HolderWith` between seminormed additive
commutative groups. -/
theorem holderWith_iff_norm_sub_le {L ν : ℝ≥0} {F : E → G} :
    HolderWith L ν F ↔ ∀ x y : E, ‖F x - F y‖ ≤ (L : ℝ) * ‖x - y‖ ^ (ν : ℝ) := by
  constructor
  · intro h x y
    simpa only [dist_eq_norm] using h.dist_le x y
  · intro h x y
    rw [eDist_eq_eNorm_sub, eDist_eq_eNorm_sub, eNorm_eq_nnNorm, eNorm_eq_nnNorm,
      ← ENNReal.coe_rpow_of_nonneg _ ν.coe_nonneg, ← ENNReal.coe_mul, ENNReal.coe_le_coe,
      ← NNReal.coe_le_coe, NNReal.coe_mul, NNReal.coe_rpow, coe_nnNorm, coe_nnNorm]
    exact h x y

/-- Pointwise norm-difference bound for a `HolderWith L ν` operator. -/
theorem holderWith_norm_sub_le {L ν : ℝ≥0} {F : E → G} (h : HolderWith L ν F) (x y : E) :
    ‖F x - F y‖ ≤ (L : ℝ) * ‖x - y‖ ^ (ν : ℝ) :=
  holderWith_iff_norm_sub_le.mp h x y

/-- At exponent `1`, `HolderWith L 1 F` is equivalent to `LipschitzWith L F`. -/
theorem holderWith_one_iff_lipschitzWith {L : ℝ≥0} {F : E → G} :
    HolderWith L 1 F ↔ LipschitzWith L F :=
  holderWith_one

end HolderBridge

/-! ### Nontrivial Positive and Negative Witnesses -/

section Witnesses

/-- Planar hyperbolic saddle operator
`F_ρ(y, z) = (sinh y + ρ * z, sinh z - ρ * y)` on `WithLp 2 (ℝ × ℝ)`. -/
@[expose] noncomputable def sinhSaddleOp (ρ : ℝ) (p : WithLp 2 (ℝ × ℝ)) : WithLp 2 (ℝ × ℝ) :=
  WithLp.toLp 2 (Real.sinh p.fst + ρ * p.snd, Real.sinh p.snd - ρ * p.fst)

/-- Definitional unfolding of `MonotoneEquation.sinhSaddleOp`. -/
theorem sinhSaddleOp_def (ρ : ℝ) (p : WithLp 2 (ℝ × ℝ)) :
    sinhSaddleOp ρ p = WithLp.toLp 2 (Real.sinh p.fst + ρ * p.snd, Real.sinh p.snd - ρ * p.fst) :=
  rfl

/-- First coordinate of `MonotoneEquation.sinhSaddleOp`. -/
@[simp, grind =]
theorem sinhSaddleOp_fst (ρ : ℝ) (p : WithLp 2 (ℝ × ℝ)) :
    (sinhSaddleOp ρ p).fst = Real.sinh p.fst + ρ * p.snd :=
  rfl

/-- Second coordinate of `MonotoneEquation.sinhSaddleOp`. -/
@[simp, grind =]
theorem sinhSaddleOp_snd (ρ : ℝ) (p : WithLp 2 (ℝ × ℝ)) :
    (sinhSaddleOp ρ p).snd = Real.sinh p.snd - ρ * p.fst :=
  rfl

/-- `MonotoneEquation.sinhSaddleOp ρ` vanishes at the origin `0`. -/
@[simp, grind =]
theorem sinhSaddleOp_zero (ρ : ℝ) : sinhSaddleOp ρ 0 = 0 := by
  apply WithLp.ofLp_injective 2
  ext <;> simp [sinhSaddleOp_def]

private lemma sub_sq_le_sinh_sub_mul (a b : ℝ) :
    (a - b) ^ 2 ≤ (Real.sinh a - Real.sinh b) * (a - b) := by
  have hmono : Monotone (fun t : ℝ ↦ Real.sinh t - t) := by
    refine monotone_of_deriv_nonneg (by fun_prop) fun t ↦ ?_
    have hd : HasDerivAt (fun s : ℝ ↦ Real.sinh s - s) (Real.cosh t - 1) t :=
      (Real.hasDerivAt_sinh t).sub (hasDerivAt_id t)
    rw [hd.deriv]
    linarith [Real.one_le_cosh t]
  rcases le_total b a with hba | hab
  · have h := hmono hba
    nlinarith
  · have h := hmono hab
    nlinarith

/-- `MonotoneEquation.sinhSaddleOp ρ` is `1`-strongly monotone on `WithLp 2 (ℝ × ℝ)` for every
real coupling parameter `ρ`. -/
theorem isStronglyMonotoneOperator_one_sinhSaddleOp (ρ : ℝ) :
    IsStronglyMonotoneOperator 1 (sinhSaddleOp ρ) := by
  rw [isStronglyMonotoneOperator_iff]
  intro p q
  rw [one_mul, WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_inner_apply]
  simp only [WithLp.sub_fst, WithLp.sub_snd, Real.norm_eq_abs, sq_abs]
  change (p.fst - q.fst) ^ 2 + (p.snd - q.snd) ^ 2 ≤
    ⟪Real.sinh p.fst + ρ * p.snd - (Real.sinh q.fst + ρ * q.snd), p.fst - q.fst⟫_ℝ +
      ⟪Real.sinh p.snd - ρ * p.fst - (Real.sinh q.snd - ρ * q.fst), p.snd - q.snd⟫_ℝ
  simp only [RCLike.inner_apply, conj_trivial]
  have h1 := sub_sq_le_sinh_sub_mul p.fst q.fst
  have h2 := sub_sq_le_sinh_sub_mul p.snd q.snd
  linarith

/-- The origin `0` is the unique zero of `MonotoneEquation.sinhSaddleOp ρ`. -/
theorem sinhSaddleOp_eq_zero_iff (ρ : ℝ) (p : WithLp 2 (ℝ × ℝ)) :
    sinhSaddleOp ρ p = 0 ↔ p = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, sinhSaddleOp_zero]⟩
  have hmono := isStronglyMonotoneOperator_one_sinhSaddleOp ρ p 0
  rw [h, sinhSaddleOp_zero, sub_zero, sub_zero, inner_zero_left, one_mul] at hmono
  exact norm_eq_zero.mp (by nlinarith [norm_nonneg p])

/-- `MonotoneEquation.sinhSaddleOp ρ` is not globally Lipschitz for any constant `L : ℝ≥0`. -/
theorem not_lipschitzWith_sinhSaddleOp (ρ : ℝ) (L : ℝ≥0) :
    ¬ LipschitzWith L (sinhSaddleOp ρ) := by
  intro hlip
  let y : ℝ := 8 * (L : ℝ) + 1
  have hy_pos : 0 < y := by positivity
  let p : WithLp 2 (ℝ × ℝ) := WithLp.toLp 2 (y, 0)
  have hdist := hlip.dist_le_mul p 0
  rw [dist_eq_norm, dist_eq_norm, sinhSaddleOp_zero, sub_zero, sub_zero] at hdist
  have hp_norm : ‖p‖ = y := by
    have hsq : ‖p‖ ^ 2 = y ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]
      simp [p]
    exact (sq_eq_sq₀ (norm_nonneg p) hy_pos.le).mp hsq
  have hsinh_le : Real.sinh y ≤ ‖sinhSaddleOp ρ p‖ := by
    have hsq : Real.sinh y ^ 2 ≤ ‖sinhSaddleOp ρ p‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]
      simp only [sinhSaddleOp_fst, sinhSaddleOp_snd, WithLp.toLp_fst, WithLp.toLp_snd, p,
        mul_zero, add_zero, Real.sinh_zero, zero_sub, Real.norm_eq_abs, sq_abs]
      nlinarith
    exact (sq_le_sq₀ (Real.sinh_nonneg_iff.2 hy_pos.le) (norm_nonneg _)).mp hsq
  have hexp_hi : (1 + y / 2) ^ 2 ≤ Real.exp y := by
    have hhalf : 1 + y / 2 ≤ Real.exp (y / 2) := by
      linarith [Real.add_one_le_exp (y / 2)]
    have hsq := pow_le_pow_left₀ (by positivity) hhalf 2
    have hexp_sq : Real.exp (y / 2) ^ 2 = Real.exp y := by
      rw [sq, ← Real.exp_add, add_halves]
    linarith
  have hexp_lo : Real.exp (-y) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hsinh_quad : y / 2 + y ^ 2 / 8 ≤ Real.sinh y := by
    rw [Real.sinh_eq]
    nlinarith
  rw [hp_norm] at hdist
  have hineq : y / 2 + y ^ 2 / 8 ≤ (L : ℝ) * y := hsinh_quad.trans (hsinh_le.trans hdist)
  have hdiv : 1 / 2 + y / 8 ≤ (L : ℝ) := by nlinarith
  dsimp only [y] at hdiv
  linarith

/-- `MonotoneEquation.sinhSaddleOp ρ` is generalized `(√(1 + ρ²), 1 + |ρ|)`-Lipschitz on
`WithLp 2 (ℝ × ℝ)` for every `ρ : ℝ`. -/
theorem isL0L1Lipschitz_sinhSaddleOp (ρ : ℝ) :
    IsL0L1Lipschitz (Real.sqrt (1 + ρ ^ 2)) (1 + |ρ|) (sinhSaddleOp ρ) := by
  let π₁ : WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ := WithLp.fstL 2 ℝ ℝ ℝ
  let π₂ : WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ := WithLp.sndL 2 ℝ ℝ ℝ
  let e : (ℝ × ℝ) →L[ℝ] WithLp 2 (ℝ × ℝ) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm.toContinuousLinearMap
  let D : WithLp 2 (ℝ × ℝ) → (WithLp 2 (ℝ × ℝ) →L[ℝ] WithLp 2 (ℝ × ℝ)) := fun p ↦
    e.comp ((Real.cosh p.fst • π₁ + ρ • π₂).prod (Real.cosh p.snd • π₂ - ρ • π₁))
  refine isL0L1Lipschitz_of_isL0L1LipschitzOn
    (MonotoneOperator.isL0L1LipschitzOn_of_hasFDerivAt convex_univ zero_lt_one le_rfl
      (by positivity) (by positivity) (J := D) (fun p _ ↦ ?_) (fun p _ ↦ ?_))
  · have h1 : HasFDerivAt (fun q : WithLp 2 (ℝ × ℝ) ↦ Real.sinh q.fst + ρ * q.snd)
        (Real.cosh p.fst • π₁ + ρ • π₂) p := by
      have hs : HasFDerivAt (fun q : WithLp 2 (ℝ × ℝ) ↦ Real.sinh (π₁ q))
          (Real.cosh (π₁ p) • π₁) p :=
        (Real.hasDerivAt_sinh (π₁ p)).comp_hasFDerivAt p π₁.hasFDerivAt
      have hr : HasFDerivAt (fun q : WithLp 2 (ℝ × ℝ) ↦ ρ * π₂ q) (ρ • π₂) p :=
        π₂.hasFDerivAt.const_mul ρ
      exact hs.add hr
    have h2 : HasFDerivAt (fun q : WithLp 2 (ℝ × ℝ) ↦ Real.sinh q.snd - ρ * q.fst)
        (Real.cosh p.snd • π₂ - ρ • π₁) p := by
      have hs : HasFDerivAt (fun q : WithLp 2 (ℝ × ℝ) ↦ Real.sinh (π₂ q))
          (Real.cosh (π₂ p) • π₂) p :=
        (Real.hasDerivAt_sinh (π₂ p)).comp_hasFDerivAt p π₂.hasFDerivAt
      have hr : HasFDerivAt (fun q : WithLp 2 (ℝ × ℝ) ↦ ρ * π₁ q) (ρ • π₁) p :=
        π₁.hasFDerivAt.const_mul ρ
      exact hs.sub hr
    exact e.hasFDerivAt.comp p (h1.prodMk h2)
  · have hnorm_le : ‖p‖ ≤ ‖sinhSaddleOp ρ p‖ := by
      have hmono := isStronglyMonotoneOperator_one_sinhSaddleOp ρ p 0
      rw [sinhSaddleOp_zero, sub_zero, sub_zero, one_mul] at hmono
      have hcs : ⟪sinhSaddleOp ρ p, p⟫_ℝ ≤ ‖sinhSaddleOp ρ p‖ * ‖p‖ := real_inner_le_norm _ _
      rcases eq_or_lt_of_le (norm_nonneg p) with h0 | hp_pos
      · rw [← h0]; exact norm_nonneg _
      · nlinarith
    let M₀ : WithLp 2 (ℝ × ℝ) →L[ℝ] WithLp 2 (ℝ × ℝ) :=
      e.comp ((π₁ + ρ • π₂).prod (π₂ - ρ • π₁))
    let D₁ : WithLp 2 (ℝ × ℝ) →L[ℝ] WithLp 2 (ℝ × ℝ) :=
      e.comp (((Real.cosh p.fst - 1) • π₁).prod ((Real.cosh p.snd - 1) • π₂))
    have hsplit : ∀ v : WithLp 2 (ℝ × ℝ), D p v = M₀ v + D₁ v := fun v ↦ by
      apply WithLp.ofLp_injective 2
      ext <;> simp only [D, M₀, D₁, e, π₁, π₂, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.prod_apply, add_apply, sub_apply, smul_apply, smul_eq_mul,
        ContinuousLinearEquiv.coe_coe, WithLp.prodContinuousLinearEquiv_symm_apply,
        WithLp.ofLp_add, WithLp.ofLp_toLp, Prod.fst_add, Prod.snd_add,
        WithLp.fstL_apply, WithLp.sndL_apply] <;> ring
    have hM₀_bound : ∀ v : WithLp 2 (ℝ × ℝ), ‖M₀ v‖ ≤ Real.sqrt (1 + ρ ^ 2) * ‖v‖ := fun v ↦ by
      have hsq : ‖M₀ v‖ ^ 2 = (Real.sqrt (1 + ρ ^ 2) * ‖v‖) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity), WithLp.prod_norm_sq_eq_of_L2,
          WithLp.prod_norm_sq_eq_of_L2]
        simp only [M₀, e, π₁, π₂, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
          add_apply, sub_apply, smul_apply, smul_eq_mul, ContinuousLinearEquiv.coe_coe,
          WithLp.prodContinuousLinearEquiv_symm_apply, WithLp.toLp_fst, WithLp.toLp_snd,
          WithLp.fstL_apply, WithLp.sndL_apply, Real.norm_eq_abs, sq_abs]
        ring
      exact ((sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq).le
    let sVec : WithLp 2 (ℝ × ℝ) := WithLp.toLp 2 (Real.sinh p.fst, Real.sinh p.snd)
    have hD₁_bound : ∀ v : WithLp 2 (ℝ × ℝ), ‖D₁ v‖ ≤ ‖sVec‖ * ‖v‖ := fun v ↦ by
      have hcosh1 : (Real.cosh p.fst - 1) ^ 2 ≤ Real.sinh p.fst ^ 2 := by
        have hid := Real.cosh_sq_sub_sinh_sq p.fst
        have h1 := Real.one_le_cosh p.fst
        nlinarith
      have hcosh2 : (Real.cosh p.snd - 1) ^ 2 ≤ Real.sinh p.snd ^ 2 := by
        have hid := Real.cosh_sq_sub_sinh_sq p.snd
        have h1 := Real.one_le_cosh p.snd
        nlinarith
      have hsq : ‖D₁ v‖ ^ 2 ≤ (‖sVec‖ * ‖v‖) ^ 2 := by
        rw [mul_pow, WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2,
          WithLp.prod_norm_sq_eq_of_L2]
        simp only [D₁, sVec, e, π₁, π₂, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.prod_apply, smul_apply, smul_eq_mul,
          ContinuousLinearEquiv.coe_coe, WithLp.prodContinuousLinearEquiv_symm_apply,
          WithLp.toLp_fst, WithLp.toLp_snd, WithLp.fstL_apply, WithLp.sndL_apply,
          Real.norm_eq_abs, sq_abs]
        nlinarith [sq_nonneg v.fst, sq_nonneg v.snd, sq_nonneg (Real.sinh p.fst),
          sq_nonneg (Real.sinh p.snd)]
      exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
    have hsVec_le : ‖sVec‖ ≤ (1 + |ρ|) * ‖sinhSaddleOp ρ p‖ := by
      let rVec : WithLp 2 (ℝ × ℝ) := WithLp.toLp 2 (ρ * p.snd, -(ρ * p.fst))
      have heq : sVec = sinhSaddleOp ρ p - rVec := by
        apply WithLp.ofLp_injective 2
        ext <;> simp [sVec, rVec, sinhSaddleOp_def]
      have hrVec_norm : ‖rVec‖ = |ρ| * ‖p‖ := by
        have hsq : ‖rVec‖ ^ 2 = (|ρ| * ‖p‖) ^ 2 := by
          rw [mul_pow, sq_abs, WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
          simp only [rVec, WithLp.toLp_fst, WithLp.toLp_snd, Real.norm_eq_abs, sq_abs]
          ring
        exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq
      calc ‖sVec‖ = ‖sinhSaddleOp ρ p - rVec‖ := by rw [heq]
        _ ≤ ‖sinhSaddleOp ρ p‖ + ‖rVec‖ := norm_sub_le _ _
        _ = ‖sinhSaddleOp ρ p‖ + |ρ| * ‖p‖ := by rw [hrVec_norm]
        _ ≤ ‖sinhSaddleOp ρ p‖ + |ρ| * ‖sinhSaddleOp ρ p‖ := by gcongr
        _ = (1 + |ρ|) * ‖sinhSaddleOp ρ p‖ := by ring
    rw [Real.rpow_one]
    refine ContinuousLinearMap.opNorm_le_bound (D p)
      (add_nonneg (Real.sqrt_nonneg _) (mul_nonneg (by positivity) (norm_nonneg _))) fun v ↦ ?_
    calc ‖D p v‖ = ‖M₀ v + D₁ v‖ := by rw [hsplit v]
      _ ≤ ‖M₀ v‖ + ‖D₁ v‖ := norm_add_le _ _
      _ ≤ Real.sqrt (1 + ρ ^ 2) * ‖v‖ + ‖sVec‖ * ‖v‖ := add_le_add (hM₀_bound v) (hD₁_bound v)
      _ ≤ Real.sqrt (1 + ρ ^ 2) * ‖v‖ + (1 + |ρ|) * ‖sinhSaddleOp ρ p‖ * ‖v‖ := by gcongr
      _ = (Real.sqrt (1 + ρ ^ 2) + (1 + |ρ|) * ‖sinhSaddleOp ρ p‖) * ‖v‖ := by ring

/-- **Sharpness counterexample.** The super-exponential scalar map `x ↦ exp (x ^ 2)` on `ℝ` is not
generalized `(L₀, L₁)`-Lipschitz for any `0 ≤ L₀` and `0 ≤ L₁`. -/
theorem not_isL0L1Lipschitz_exp_sq {L₀ L₁ : ℝ} (hL₀ : 0 ≤ L₀) (hL₁ : 0 ≤ L₁) :
    ¬ IsL0L1Lipschitz L₀ L₁ (fun x : ℝ ↦ Real.exp (x ^ 2)) :=
  fun h ↦ MonotoneOperator.not_isL0L1LipschitzOn_univ_exp_sq L₀ L₁
    (h.to_isL0L1LipschitzOn hL₀ hL₁)

end Witnesses

end MonotoneEquation
