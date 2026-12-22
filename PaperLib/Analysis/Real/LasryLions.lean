/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Variational.MoreauDecomposition

import TauCeti.Analysis.Real.Inequalities
import TauCeti.Analysis.Real.SmallRadius

/-!
# Lasry–Lions Inf-Sup Envelopes and Hilbert $C^{1,1}$ Regularization

For `f : X → ℝ` on a pseudometric space `X` and scales `0 < σ ≤ τ`, composing the quadratic
inf-envelope `quadInfEnvelope f τ` with the quadratic sup-envelope `quadSupEnvelope · σ` forms the
*Lasry–Lions inf-sup envelope* `lasryLionsInfSup f τ σ` and dual *sup-inf envelope*
`lasryLionsSupInf f τ σ` (Lasry and Lions, 1986).

On pseudometric spaces, `lasryLionsInfSup f τ σ` minorizes `f`, dominates `quadInfEnvelope f τ`,
preserves global infima and minimizers, approximates `K`-Lipschitz functions at rate
`K ^ 2 * τ / 2`, and converges pointwise to `f x` as `τ → 0⁺` at lower semicontinuous points. On
any complete real inner product space `H` (`0 < σ < τ`), quadratic cancellation reduces
`lasryLionsInfSup f τ σ` to a rescaled `TauCeti.moreauEnvelope` of the convex, proper, lower
semicontinuous potential `lasryLionsPotential f τ`, yielding simultaneous semiconvexity and
semiconcavity, global Fréchet differentiability, and sharp `max (1 / σ) (1 / (τ - σ))`-Lipschitz
gradient continuity.

## Main declarations

* `TauCeti.quadInfEnvelope`, `TauCeti.quadSupEnvelope`, `TauCeti.lasryLionsInfSup`,
  `TauCeti.lasryLionsSupInf`, `TauCeti.bddBelow_penalized`, `TauCeti.bddAbove_penalized`,
  `TauCeti.bddAbove_lasryLions_inner`: quadratic envelopes and explicit `ciInf`/`ciSup` guards.
* `TauCeti.quadSupEnvelope_eq_neg_quadInfEnvelope_neg`,
  `TauCeti.lasryLionsSupInf_eq_neg_lasryLionsInfSup_neg`,
  `TauCeti.toReal_moreauYosida_coe_eq_quadInfEnvelope`,
  `TauCeti.moreauEnvelope_coe_eq_quadInfEnvelope`, `TauCeti.lasryLions_two_sided_sandwich`,
  `TauCeti.iInf_lasryLionsInfSup`, `TauCeti.isMinOn_quadInfEnvelope_of_isMinOn`,
  `TauCeti.isMinOn_lasryLionsInfSup_of_isMinOn`, `TauCeti.le_quadInfEnvelope_of_ball_le`: metric
  dualities, bridges, ordering, minimizer preservation, and localization.
* `TauCeti.sub_lasryLionsInfSup_le_of_lipschitzWith`,
  `TauCeti.tendsto_quadInfEnvelope_nhdsGT_zero`, `TauCeti.tendsto_lasryLionsInfSup_nhdsGT_zero`:
  quantitative `K ^ 2 * τ / 2` Lipschitz rate and pointwise `τ → 0⁺` convergence.
* `TauCeti.lasryLionsPotential`, `TauCeti.lowerSemicontinuous_lasryLionsPotential`,
  `TauCeti.lasryLionsInfSup_eq_norm_sq_div_sub_moreauEnvelope`,
  `TauCeti.convexOn_semiconvex_and_semiconcave_lasryLionsInfSup`,
  `TauCeti.hasGradientAt_lasryLionsInfSup`, `TauCeti.lipschitzWith_gradient_lasryLionsInfSup`,
  `TauCeti.lipschitzWith_deriv_lasryLionsInfSup`: Hilbert $C^{1,1}$ regularization theorem.
* `Real.cappedAbs`, `Real.not_convexOn_cappedAbs`, `Real.not_differentiableAt_cappedAbs_zero`,
  `Real.exists_lasryLions_cappedAbs_witness`: non-convex, non-smooth regularization witness.

## References

* H. Mete Soner, Valentin Tissot-Daguette, *Stopping Times of Boundaries: Relaxation and
  Continuity*, arXiv:2305.09766 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set Topology
open scoped ENNReal NNReal Pointwise RealInnerProductSpace Gradient

namespace TauCeti

/-! ### Quadratic inf/sup envelopes, Lasry–Lions envelopes, and boundedness guards -/

section MetricDefs

variable {X : Type*} [PseudoMetricSpace X] {f g : X → ℝ} {τ σ : ℝ}

/-- Real-valued *quadratic inf-envelope* `⨅ y, (f y + dist x y ^ 2 / (2 * τ))` at scale `τ`. -/
noncomputable def quadInfEnvelope (f : X → ℝ) (τ : ℝ) (x : X) : ℝ :=
  ⨅ y : X, (f y + dist x y ^ 2 / (2 * τ))

/-- Definitional expansion of `TauCeti.quadInfEnvelope`. -/
theorem quadInfEnvelope_def (f : X → ℝ) (τ : ℝ) (x : X) :
    quadInfEnvelope f τ x = ⨅ y : X, (f y + dist x y ^ 2 / (2 * τ)) := (rfl)

/-- Real-valued *quadratic sup-envelope* `⨆ y, (f y - dist x y ^ 2 / (2 * σ))` at scale `σ`. -/
noncomputable def quadSupEnvelope (f : X → ℝ) (σ : ℝ) (x : X) : ℝ :=
  ⨆ y : X, (f y - dist x y ^ 2 / (2 * σ))

/-- Definitional expansion of `TauCeti.quadSupEnvelope`. -/
theorem quadSupEnvelope_def (f : X → ℝ) (σ : ℝ) (x : X) :
    quadSupEnvelope f σ x = ⨆ y : X, (f y - dist x y ^ 2 / (2 * σ)) := (rfl)

/-- *Lasry–Lions inf-sup envelope* `quadSupEnvelope (quadInfEnvelope f τ) σ x`. -/
noncomputable def lasryLionsInfSup (f : X → ℝ) (τ σ : ℝ) (x : X) : ℝ :=
  quadSupEnvelope (quadInfEnvelope f τ) σ x

/-- Definitional expansion of `TauCeti.lasryLionsInfSup`. -/
theorem lasryLionsInfSup_def (f : X → ℝ) (τ σ : ℝ) (x : X) :
    lasryLionsInfSup f τ σ x = quadSupEnvelope (quadInfEnvelope f τ) σ x := (rfl)

/-- *Lasry–Lions sup-inf envelope* `quadInfEnvelope (quadSupEnvelope f τ) σ x`. -/
noncomputable def lasryLionsSupInf (f : X → ℝ) (τ σ : ℝ) (x : X) : ℝ :=
  quadInfEnvelope (quadSupEnvelope f τ) σ x

/-- Definitional expansion of `TauCeti.lasryLionsSupInf`. -/
theorem lasryLionsSupInf_def (f : X → ℝ) (τ σ : ℝ) (x : X) :
    lasryLionsSupInf f τ σ x = quadInfEnvelope (quadSupEnvelope f τ) σ x := (rfl)

/-- Lower-boundedness of `y ↦ f y + dist x y ^ 2 / (2 * τ)` for bounded-below `f` and `0 < τ`. -/
theorem bddBelow_penalized (hf : BddBelow (range f)) (hτ : 0 < τ) (x : X) :
    BddBelow (range fun y ↦ f y + dist x y ^ 2 / (2 * τ)) :=
  let ⟨m, hm⟩ := hf; ⟨m, by
    rintro _ ⟨y, rfl⟩; linarith [hm ⟨y, rfl⟩, show 0 ≤ dist x y ^ 2 / (2 * τ) by positivity]⟩

/-- Upper-boundedness of `y ↦ f y - dist x y ^ 2 / (2 * σ)` for bounded-above `f` and `0 < σ`. -/
theorem bddAbove_penalized (hf : BddAbove (range f)) (hσ : 0 < σ) (x : X) :
    BddAbove (range fun y ↦ f y - dist x y ^ 2 / (2 * σ)) :=
  let ⟨M, hM⟩ := hf; ⟨M, by
    rintro _ ⟨y, rfl⟩; linarith [hM ⟨y, rfl⟩, show 0 ≤ dist x y ^ 2 / (2 * σ) by positivity]⟩

/-- Upper bound `quadInfEnvelope f τ x ≤ f y + dist x y ^ 2 / (2 * τ)` for bounded-below `f`. -/
theorem quadInfEnvelope_le_add (hf : BddBelow (range f)) (hτ : 0 < τ) (x y : X) :
    quadInfEnvelope f τ x ≤ f y + dist x y ^ 2 / (2 * τ) :=
  ciInf_le (bddBelow_penalized hf hτ x) y

/-- Pointwise minorization `quadInfEnvelope f τ x ≤ f x` for bounded-below `f` and `0 < τ`. -/
theorem quadInfEnvelope_le_self (hf : BddBelow (range f)) (hτ : 0 < τ) (x : X) :
    quadInfEnvelope f τ x ≤ f x := by simpa using quadInfEnvelope_le_add hf hτ x x

/-- Greatest-lower-bound characterization of `quadInfEnvelope f τ x`. -/
theorem le_quadInfEnvelope_iff {c : ℝ} (hf : BddBelow (range f)) (hτ : 0 < τ) {x : X} :
    c ≤ quadInfEnvelope f τ x ↔ ∀ y, c ≤ f y + dist x y ^ 2 / (2 * τ) :=
  ⟨fun hc y ↦ hc.trans (quadInfEnvelope_le_add hf hτ x y), fun h ↦ @le_ciInf ℝ X _ ⟨x⟩ _ c h⟩

/-- Lower bound `f y - dist x y ^ 2 / (2 * σ) ≤ quadSupEnvelope f σ x` for bounded-above `f`. -/
theorem sub_le_quadSupEnvelope (hf : BddAbove (range f)) (hσ : 0 < σ) (x y : X) :
    f y - dist x y ^ 2 / (2 * σ) ≤ quadSupEnvelope f σ x :=
  le_ciSup (bddAbove_penalized hf hσ x) y

/-- Pointwise majorization `f x ≤ quadSupEnvelope f σ x` for bounded-above `f` and `0 < σ`. -/
theorem self_le_quadSupEnvelope (hf : BddAbove (range f)) (hσ : 0 < σ) (x : X) :
    f x ≤ quadSupEnvelope f σ x := by simpa using sub_le_quadSupEnvelope hf hσ x x

/-- Least-upper-bound characterization of `quadSupEnvelope f σ x`. -/
theorem quadSupEnvelope_le_iff {c : ℝ} (hf : BddAbove (range f)) (hσ : 0 < σ) {x : X} :
    quadSupEnvelope f σ x ≤ c ↔ ∀ y, f y - dist x y ^ 2 / (2 * σ) ≤ c :=
  ⟨fun hc y ↦ (sub_le_quadSupEnvelope hf hσ x y).trans hc, fun h ↦ @ciSup_le ℝ X _ ⟨x⟩ _ c h⟩

/-- Pointwise domination of the inner Lasry–Lions objective by `f x` when `0 < σ ≤ τ`. -/
theorem quadInfEnvelope_sub_div_le_self (hf : BddBelow (range f)) (hσ : 0 < σ) (hστ : σ ≤ τ)
    (x z : X) : quadInfEnvelope f τ z - dist x z ^ 2 / (2 * σ) ≤ f x := by
  have hz := quadInfEnvelope_le_add hf (hσ.trans_le hστ) z x
  rw [dist_comm z x] at hz
  linarith [div_le_div_of_nonneg_left (sq_nonneg (dist x z)) (by positivity : 0 < 2 * σ)
    (by linarith : 2 * σ ≤ 2 * τ)]

/-- Boundedness above (by `f x`) of `z ↦ quadInfEnvelope f τ z - dist x z ^ 2 / (2 * σ)`. -/
theorem bddAbove_lasryLions_inner (hf : BddBelow (range f)) (hσ : 0 < σ) (hστ : σ ≤ τ) (x : X) :
    BddAbove (range fun z ↦ quadInfEnvelope f τ z - dist x z ^ 2 / (2 * σ)) :=
  ⟨f x, by rintro _ ⟨z, rfl⟩; exact quadInfEnvelope_sub_div_le_self hf hσ hστ x z⟩

/-- The quadratic inf-envelope of a constant function `c` at any positive scale `τ` is `c`. -/
@[simp] theorem quadInfEnvelope_const {c : ℝ} (hτ : 0 < τ) (x : X) :
    quadInfEnvelope (fun _ : X ↦ c) τ x = c := by
  have hbdd : BddBelow (range fun _ : X ↦ c) := ⟨c, by rintro _ ⟨_, rfl⟩; exact le_rfl⟩
  exact le_antisymm (quadInfEnvelope_le_self hbdd hτ x)
    ((le_quadInfEnvelope_iff hbdd hτ).2 fun _ ↦ le_add_of_nonneg_right (by positivity))

/-- The quadratic sup-envelope of a constant function `c` at any positive scale `σ` is `c`. -/
@[simp] theorem quadSupEnvelope_const {c : ℝ} (hσ : 0 < σ) (x : X) :
    quadSupEnvelope (fun _ : X ↦ c) σ x = c := by
  have hbdd : BddAbove (range fun _ : X ↦ c) := ⟨c, by rintro _ ⟨_, rfl⟩; exact le_rfl⟩
  exact le_antisymm ((quadSupEnvelope_le_iff hbdd hσ).2 fun _ ↦ sub_le_self c (by positivity))
    (self_le_quadSupEnvelope hbdd hσ x)

/-- The Lasry–Lions inf-sup envelope of a constant function `c` at positive scales `τ, σ` is `c`. -/
@[simp] theorem lasryLionsInfSup_const {c : ℝ} (hτ : 0 < τ) (hσ : 0 < σ) (x : X) :
    lasryLionsInfSup (fun _ : X ↦ c) τ σ x = c := by
  rw [lasryLionsInfSup_def, show quadInfEnvelope (fun _ : X ↦ c) τ = fun _ : X ↦ c from
    funext (quadInfEnvelope_const hτ), quadSupEnvelope_const hσ]

/-- The Lasry–Lions sup-inf envelope of a constant function `c` at positive scales `τ, σ` is `c`. -/
@[simp] theorem lasryLionsSupInf_const {c : ℝ} (hτ : 0 < τ) (hσ : 0 < σ) (x : X) :
    lasryLionsSupInf (fun _ : X ↦ c) τ σ x = c := by
  rw [lasryLionsSupInf_def, show quadSupEnvelope (fun _ : X ↦ c) τ = fun _ : X ↦ c from
    funext (quadSupEnvelope_const hτ), quadInfEnvelope_const hσ]

/-! ### Metric properties: sign duality, Moreau–Yosida bridge, ordering, and minimizers -/

/-- Sign duality `quadSupEnvelope f σ x = -quadInfEnvelope (fun y ↦ -f y) σ x`. -/
theorem quadSupEnvelope_eq_neg_quadInfEnvelope_neg (f : X → ℝ) (σ : ℝ) (x : X) :
    quadSupEnvelope f σ x = -quadInfEnvelope (fun y ↦ -f y) σ x := by
  rw [quadSupEnvelope_def, quadInfEnvelope_def]
  change sSup (range fun y ↦ f y - dist x y ^ 2 / (2 * σ)) =
    -sInf (range fun y ↦ -f y + dist x y ^ 2 / (2 * σ))
  rw [Real.sInf_def]
  have hr : -(range fun y ↦ -f y + dist x y ^ 2 / (2 * σ)) =
      range fun y ↦ f y - dist x y ^ 2 / (2 * σ) := by
    ext r; simp only [Set.mem_neg, mem_range]
    exact ⟨fun ⟨y, hy⟩ ↦ ⟨y, by linarith⟩, fun ⟨y, hy⟩ ↦ ⟨y, by linarith⟩⟩
  rw [hr, neg_neg]

/-- Sign duality `lasryLionsSupInf f τ σ x = -lasryLionsInfSup (fun y ↦ -f y) τ σ x`. -/
theorem lasryLionsSupInf_eq_neg_lasryLionsInfSup_neg (f : X → ℝ) (τ σ : ℝ) (x : X) :
    lasryLionsSupInf f τ σ x = -lasryLionsInfSup (fun y ↦ -f y) τ σ x := by
  rw [lasryLionsSupInf_def, lasryLionsInfSup_def,
    quadSupEnvelope_eq_neg_quadInfEnvelope_neg (quadInfEnvelope (fun y ↦ -f y) τ) σ x, neg_neg]
  congr 1; ext z; rw [quadSupEnvelope_eq_neg_quadInfEnvelope_neg]

/-- Exact `EReal` identification between `TauCeti.moreauYosida` and `quadInfEnvelope`. -/
theorem moreauYosida_coe_eq_coe_quadInfEnvelope (hf : BddBelow (range f)) (hτ : 0 < τ) (x : X) :
    moreauYosida (fun y ↦ (f y : EReal)) τ.toNNReal x = (quadInfEnvelope f τ x : EReal) := by
  rw [moreauYosida_eq_iInf]
  have hterm (y : X) : (f y : EReal) + ((edist x y ^ 2 / (2 * τ.toNNReal) : ℝ≥0∞) : EReal) =
      ((f y + dist x y ^ 2 / (2 * τ) : ℝ) : EReal) := by
    rw [coe_edist_sq_div_eq_coe_dist_sq_div (Real.toNNReal_pos.2 hτ) x y,
      Real.coe_toNNReal τ hτ.le, ← EReal.coe_add]
  simp_rw [hterm]
  set e := ⨅ y : X, ((f y + dist x y ^ 2 / (2 * τ) : ℝ) : EReal)
  have hle_e : (quadInfEnvelope f τ x : EReal) ≤ e :=
    le_iInf fun y ↦ EReal.coe_le_coe_iff.2 (quadInfEnvelope_le_add hf hτ x y)
  refine le_antisymm ?_ hle_e
  have hbot : e ≠ ⊥ := ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) hle_e
  have htop : e ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top _) (iInf_le _ x)
  rw [← EReal.coe_toReal htop hbot, EReal.coe_le_coe_iff]
  exact (le_quadInfEnvelope_iff hf hτ).2 fun y ↦
    EReal.coe_le_coe_iff.1 ((EReal.coe_toReal htop hbot).le.trans (iInf_le _ y))

/-- Real-part bridge between `TauCeti.moreauYosida` and `quadInfEnvelope`. -/
theorem toReal_moreauYosida_coe_eq_quadInfEnvelope (hf : BddBelow (range f)) (hτ : 0 < τ)
    (x : X) :
    (moreauYosida (fun y ↦ (f y : EReal)) τ.toNNReal x).toReal = quadInfEnvelope f τ x := by
  rw [moreauYosida_coe_eq_coe_quadInfEnvelope hf hτ x, EReal.toReal_coe]

/-- Lower bound `quadInfEnvelope f τ z - dist x z ^ 2 / (2 * σ) ≤ lasryLionsInfSup f τ σ x`. -/
theorem quadInfEnvelope_sub_le_lasryLionsInfSup (hf : BddBelow (range f)) (hσ : 0 < σ)
    (hστ : σ ≤ τ) (x z : X) :
    quadInfEnvelope f τ z - dist x z ^ 2 / (2 * σ) ≤ lasryLionsInfSup f τ σ x :=
  le_ciSup (bddAbove_lasryLions_inner hf hσ hστ x) z

/-- Ordering `quadInfEnvelope f τ x ≤ lasryLionsInfSup f τ σ x` for `0 < σ ≤ τ`. -/
theorem quadInfEnvelope_le_lasryLionsInfSup (hf : BddBelow (range f)) (hσ : 0 < σ) (hστ : σ ≤ τ)
    (x : X) : quadInfEnvelope f τ x ≤ lasryLionsInfSup f τ σ x := by
  simpa using quadInfEnvelope_sub_le_lasryLionsInfSup hf hσ hστ x x

/-- Minorization `lasryLionsInfSup f τ σ x ≤ f x` for bounded-below `f` and `0 < σ ≤ τ`. -/
theorem lasryLionsInfSup_le_self (hf : BddBelow (range f)) (hσ : 0 < σ) (hστ : σ ≤ τ) (x : X) :
    lasryLionsInfSup f τ σ x ≤ f x :=
  @ciSup_le ℝ X _ ⟨x⟩ _ (f x) (quadInfEnvelope_sub_div_le_self hf hσ hστ x)

/-- One-sided lower sandwich `m ≤ quadInfEnvelope f τ x ≤ lasryLionsInfSup f τ σ x ≤ f x`. -/
theorem lasryLionsInfSup_bounds_of_forall_le {m : ℝ} (hm : ∀ y, m ≤ f y) (hσ : 0 < σ)
    (hστ : σ ≤ τ) (x : X) :
    m ≤ quadInfEnvelope f τ x ∧
      quadInfEnvelope f τ x ≤ lasryLionsInfSup f τ σ x ∧
      lasryLionsInfSup f τ σ x ≤ f x := by
  have hf : BddBelow (range f) := ⟨m, by rintro _ ⟨y, rfl⟩; exact hm y⟩
  have hτ : 0 < τ := hσ.trans_le hστ
  refine ⟨(le_quadInfEnvelope_iff hf hτ).2 fun y ↦ ?_,
    quadInfEnvelope_le_lasryLionsInfSup hf hσ hστ x, lasryLionsInfSup_le_self hf hσ hστ x⟩
  linarith [hm y, show 0 ≤ dist x y ^ 2 / (2 * τ) by positivity]

/-- Two-sided Lasry–Lions sandwich when `∀ y, m ≤ f y`, `∀ y, f y ≤ M`, and `0 < σ ≤ τ`. -/
theorem lasryLions_two_sided_sandwich {m M : ℝ} (hm : ∀ y, m ≤ f y) (hM : ∀ y, f y ≤ M)
    (hσ : 0 < σ) (hστ : σ ≤ τ) (x : X) :
    m ≤ quadInfEnvelope f τ x ∧ quadInfEnvelope f τ x ≤ lasryLionsInfSup f τ σ x ∧
      lasryLionsInfSup f τ σ x ≤ f x ∧ f x ≤ lasryLionsSupInf f τ σ x ∧
      lasryLionsSupInf f τ σ x ≤ quadSupEnvelope f τ x ∧ quadSupEnvelope f τ x ≤ M := by
  obtain ⟨h1, h2, h3⟩ := lasryLionsInfSup_bounds_of_forall_le hm hσ hστ x
  have hneg := lasryLionsInfSup_bounds_of_forall_le (f := fun y ↦ -f y) (m := -M)
    (fun y ↦ neg_le_neg (hM y)) hσ hστ x
  rw [lasryLionsSupInf_eq_neg_lasryLionsInfSup_neg, quadSupEnvelope_eq_neg_quadInfEnvelope_neg]
  exact ⟨h1, h2, h3, by linarith [hneg.2.2], by linarith [hneg.2.1], by linarith [hneg.1]⟩

private lemma bddBelow_range_quadInfEnvelope (hf : BddBelow (range f)) (hτ : 0 < τ) :
    BddBelow (range (quadInfEnvelope f τ)) :=
  let ⟨m, hm⟩ := hf; ⟨m, by rintro _ ⟨x, rfl⟩; exact (lasryLionsInfSup_bounds_of_forall_le
    (fun y ↦ hm ⟨y, rfl⟩) hτ le_rfl x).1⟩

private lemma bddBelow_range_lasryLionsInfSup (hf : BddBelow (range f)) (hσ : 0 < σ)
    (hστ : σ ≤ τ) : BddBelow (range (lasryLionsInfSup f τ σ)) :=
  let ⟨m, hm⟩ := hf; ⟨m, by rintro _ ⟨x, rfl⟩; exact ((lasryLionsInfSup_bounds_of_forall_le
    (fun y ↦ hm ⟨y, rfl⟩) hσ hστ x).1).trans (quadInfEnvelope_le_lasryLionsInfSup hf hσ hστ x)⟩

/-- Global infimum preservation for `quadInfEnvelope` on a nonempty pseudometric space. -/
theorem iInf_quadInfEnvelope [Nonempty X] (hf : BddBelow (range f)) (hτ : 0 < τ) :
    (⨅ x, quadInfEnvelope f τ x) = ⨅ x, f x :=
  le_antisymm (le_ciInf fun x ↦ (ciInf_le (bddBelow_range_quadInfEnvelope hf hτ) x).trans
      (quadInfEnvelope_le_self hf hτ x))
    (le_ciInf fun x ↦ (lasryLionsInfSup_bounds_of_forall_le (ciInf_le hf) hτ le_rfl x).1)

/-- Global infimum preservation for `lasryLionsInfSup` on a nonempty pseudometric space. -/
theorem iInf_lasryLionsInfSup [Nonempty X] (hf : BddBelow (range f)) (hσ : 0 < σ) (hστ : σ ≤ τ) :
    (⨅ x, lasryLionsInfSup f τ σ x) = ⨅ x, f x := by
  refine le_antisymm
    (le_ciInf fun x ↦ (ciInf_le (bddBelow_range_lasryLionsInfSup hf hσ hστ) x).trans
      (lasryLionsInfSup_le_self hf hσ hστ x)) ?_
  rw [← iInf_quadInfEnvelope hf (hσ.trans_le hστ)]
  exact le_ciInf fun x ↦ (ciInf_le (bddBelow_range_quadInfEnvelope hf (hσ.trans_le hστ)) x).trans
    (quadInfEnvelope_le_lasryLionsInfSup hf hσ hστ x)

/-- Global minimizer preservation for `quadInfEnvelope` at any scale `0 < τ`. -/
theorem isMinOn_quadInfEnvelope_of_isMinOn {x₀ : X} (hx₀ : IsMinOn f univ x₀) (hτ : 0 < τ) :
    quadInfEnvelope f τ x₀ = f x₀ ∧ IsMinOn (quadInfEnvelope f τ) univ x₀ := by
  have hm : ∀ y, f x₀ ≤ f y := isMinOn_univ_iff.1 hx₀
  have hb₀ := lasryLionsInfSup_bounds_of_forall_le hm hτ le_rfl x₀
  have hq₀ : quadInfEnvelope f τ x₀ = f x₀ := le_antisymm (hb₀.2.1.trans hb₀.2.2) hb₀.1
  exact ⟨hq₀, isMinOn_univ_iff.2 fun x ↦ hq₀.trans_le
    (lasryLionsInfSup_bounds_of_forall_le hm hτ le_rfl x).1⟩

/-- Global minimizer preservation for `lasryLionsInfSup` and `quadInfEnvelope`. -/
theorem isMinOn_lasryLionsInfSup_of_isMinOn {x₀ : X} (hx₀ : IsMinOn f univ x₀) (hσ : 0 < σ)
    (hστ : σ ≤ τ) :
    lasryLionsInfSup f τ σ x₀ = f x₀ ∧ quadInfEnvelope f τ x₀ = f x₀ ∧
      IsMinOn (quadInfEnvelope f τ) univ x₀ ∧ IsMinOn (lasryLionsInfSup f τ σ) univ x₀ := by
  have hm : ∀ y, f x₀ ≤ f y := isMinOn_univ_iff.1 hx₀
  obtain ⟨hq₀, hqmin⟩ := isMinOn_quadInfEnvelope_of_isMinOn hx₀ (hσ.trans_le hστ)
  have hb₀ := lasryLionsInfSup_bounds_of_forall_le hm hσ hστ x₀
  have hl₀ : lasryLionsInfSup f τ σ x₀ = f x₀ := le_antisymm hb₀.2.2 (hb₀.1.trans hb₀.2.1)
  refine ⟨hl₀, hq₀, hqmin, isMinOn_univ_iff.2 fun x ↦ ?_⟩
  have hbx := lasryLionsInfSup_bounds_of_forall_le hm hσ hστ x
  linarith [hl₀, hbx.1, hbx.2.1]

/-- Pointwise monotonicity of `quadInfEnvelope` in the objective function. -/
theorem quadInfEnvelope_mono (hf : BddBelow (range f)) (hg : BddBelow (range g)) (hfg : f ≤ g)
    (hτ : 0 < τ) (x : X) : quadInfEnvelope f τ x ≤ quadInfEnvelope g τ x :=
  (le_quadInfEnvelope_iff hg hτ).2 fun y ↦
    (quadInfEnvelope_le_add hf hτ x y).trans (by gcongr; exact hfg y)

/-- Pointwise monotonicity of `quadSupEnvelope` in the objective function. -/
theorem quadSupEnvelope_mono (hf : BddAbove (range f)) (hg : BddAbove (range g)) (hfg : f ≤ g)
    (hσ : 0 < σ) (x : X) : quadSupEnvelope f σ x ≤ quadSupEnvelope g σ x :=
  (quadSupEnvelope_le_iff hf hσ).2 fun y ↦
    (by gcongr; exact hfg y : f y - dist x y ^ 2 / (2 * σ) ≤ g y - dist x y ^ 2 / (2 * σ)).trans
      (sub_le_quadSupEnvelope hg hσ x y)

/-- Pointwise monotonicity of `lasryLionsInfSup` in the objective function. -/
theorem lasryLionsInfSup_mono (hf : BddBelow (range f)) (hg : BddBelow (range g)) (hfg : f ≤ g)
    (hσ : 0 < σ) (hστ : σ ≤ τ) (x : X) :
    lasryLionsInfSup f τ σ x ≤ lasryLionsInfSup g τ σ x :=
  @ciSup_le ℝ X _ ⟨x⟩ _ _ fun z ↦ by
    linarith [quadInfEnvelope_mono hf hg hfg (hσ.trans_le hστ) z,
      quadInfEnvelope_sub_le_lasryLionsInfSup hg hσ hστ x z]

/-- **Two-scale quadratic penalty localization** via `Real.le_add_sq_div_two_mul_of_sq_div_le`. -/
theorem le_quadInfEnvelope_of_ball_le {δ₀ m c' : ℝ} {x : X} (hf : BddBelow (range f))
    (hδ₀ : 0 ≤ δ₀) (hτ : 0 < τ) (hτσ : τ ≤ σ) (hm : m ≤ quadInfEnvelope f σ x)
    (hball : ∀ y, dist x y < δ₀ → c' ≤ f y)
    (hpen : c' - m + δ₀ ^ 2 / (2 * σ) ≤ δ₀ ^ 2 / (2 * τ)) :
    c' ≤ quadInfEnvelope f τ x := by
  refine (le_quadInfEnvelope_iff hf hτ).2 fun y ↦ ?_
  rcases lt_or_ge (dist x y) δ₀ with hlt | hge
  · exact (hball y hlt).trans (le_add_of_nonneg_right (by positivity))
  · exact Real.le_add_sq_div_two_mul_of_sq_div_le hδ₀ hge hτ hτσ (hpen.trans_eq (by field_simp))
      (hm.trans (quadInfEnvelope_le_add hf (hτ.trans_le hτσ) x y))

/-! ### Quantitative Lipschitz rate and pointwise convergence as `τ → 0⁺` -/

/-- Quantitative uniform approximation bound for `quadInfEnvelope` on `K`-Lipschitz functions. -/
theorem sub_quadInfEnvelope_le_of_lipschitzWith {K : ℝ≥0} (hf : BddBelow (range f))
    (hK : LipschitzWith K f) (hτ : 0 < τ) (x : X) :
    0 ≤ f x - quadInfEnvelope f τ x ∧ f x - quadInfEnvelope f τ x ≤ (K : ℝ) ^ 2 * τ / 2 := by
  refine ⟨sub_nonneg.2 (quadInfEnvelope_le_self hf hτ x), ?_⟩
  suffices f x - (K : ℝ) ^ 2 * τ / 2 ≤ quadInfEnvelope f τ x by linarith
  refine (le_quadInfEnvelope_iff hf hτ).2 fun y ↦ ?_
  have hlip : f x - f y ≤ (K : ℝ) * dist x y :=
    (le_abs_self _).trans (by simpa [Real.dist_eq] using hK.dist_le_mul x y)
  have hsq : 0 ≤ (dist x y - (K : ℝ) * τ) ^ 2 / (2 * τ) := by positivity
  have hid : (f x - (K : ℝ) ^ 2 * τ / 2) + (dist x y - (K : ℝ) * τ) ^ 2 / (2 * τ) =
      f x - (K : ℝ) * dist x y + dist x y ^ 2 / (2 * τ) := by field_simp; ring
  linarith

/-- **Quantitative Lipschitz rate for Lasry–Lions regularization.** -/
theorem sub_lasryLionsInfSup_le_of_lipschitzWith {K : ℝ≥0} (hf : BddBelow (range f))
    (hK : LipschitzWith K f) (hσ : 0 < σ) (hστ : σ ≤ τ) (x : X) :
    0 ≤ f x - lasryLionsInfSup f τ σ x ∧
      f x - lasryLionsInfSup f τ σ x ≤ f x - quadInfEnvelope f τ x ∧
      f x - quadInfEnvelope f τ x ≤ (K : ℝ) ^ 2 * τ / 2 :=
  ⟨sub_nonneg.2 (lasryLionsInfSup_le_self hf hσ hστ x),
    sub_le_sub_left (quadInfEnvelope_le_lasryLionsInfSup hf hσ hστ x) (f x),
    (sub_quadInfEnvelope_le_of_lipschitzWith hf hK (hσ.trans_le hστ) x).2⟩

/-- **Pointwise convergence of `quadInfEnvelope` at lower semicontinuous points** as `τ → 0⁺`. -/
theorem tendsto_quadInfEnvelope_nhdsGT_zero {x : X} (hf : BddBelow (range f))
    (hlsc : LowerSemicontinuousAt f x) :
    Tendsto (fun τ ↦ quadInfEnvelope f τ x) (𝓝[>] 0) (𝓝 (f x)) := by
  refine tendsto_order.2 ⟨fun c hc ↦ ?_, fun c hc ↦ ?_⟩
  · set c' := (c + f x) / 2
    obtain ⟨R₀, hR₀, hball₀⟩ := Metric.mem_nhds_iff.1 (hlsc c' (by simp only [c']; linarith))
    obtain ⟨r, ⟨hrR₀, -, -⟩, hr⟩ := exists_pos_lt_lt_two_mul_sq_lt hR₀ zero_lt_one zero_lt_one
    set m := min (quadInfEnvelope f 1 x) c'
    set K := c' - m + r ^ 2 / 2
    have hK_pos : 0 < K :=
      add_pos_of_nonneg_of_pos (sub_nonneg.2 (min_le_right _ _)) (by positivity)
    filter_upwards [Ioo_mem_nhdsGT (lt_min zero_lt_one (by positivity : 0 < r ^ 2 / (2 * K)))]
      with τ hτ
    refine (show c < c' by simp only [c']; linarith).trans_le
      (le_quadInfEnvelope_of_ball_le hf hr.le hτ.1 (hτ.2.le.trans (min_le_left _ _))
        (min_le_left (quadInfEnvelope f 1 x) c') (fun y hy ↦ ?_) ?_)
    · rw [dist_comm] at hy; exact (hball₀ (Metric.mem_ball.2 (hy.trans hrR₀))).le
    · have h1 := mul_le_mul_of_nonneg_left (hτ.2.le.trans (min_le_right _ _))
        (by positivity : (0 : ℝ) ≤ 2 * K)
      have h2 : 2 * K * (r ^ 2 / (2 * K)) = r ^ 2 := by field_simp
      rw [le_div_iff₀ (by linarith [hτ.1])]
      dsimp only [K, m] at h1 h2; linarith
  · filter_upwards [self_mem_nhdsWithin] with τ (hτ : 0 < τ)
    exact (quadInfEnvelope_le_self hf hτ x).trans_lt hc

/-- Pointwise convergence of `quadInfEnvelope` as `τ → 0⁺` at continuous points. -/
theorem tendsto_quadInfEnvelope_nhdsGT_zero_of_continuousAt {x : X} (hf : BddBelow (range f))
    (hcont : ContinuousAt f x) :
    Tendsto (fun τ ↦ quadInfEnvelope f τ x) (𝓝[>] 0) (𝓝 (f x)) :=
  tendsto_quadInfEnvelope_nhdsGT_zero hf hcont.lowerSemicontinuousAt

/-- **Pointwise convergence of `lasryLionsInfSup` as `τ → 0⁺`** along `0 < σ τ ≤ τ`. -/
theorem tendsto_lasryLionsInfSup_nhdsGT_zero {σ : ℝ → ℝ} {x : X} (hf : BddBelow (range f))
    (hlsc : LowerSemicontinuousAt f x) (hσ : ∀ᶠ τ in 𝓝[>] 0, 0 < σ τ ∧ σ τ ≤ τ) :
    Tendsto (fun τ ↦ lasryLionsInfSup f τ (σ τ) x) (𝓝[>] 0) (𝓝 (f x)) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_quadInfEnvelope_nhdsGT_zero hf hlsc) tendsto_const_nhds
    (hσ.mono fun _ h ↦ quadInfEnvelope_le_lasryLionsInfSup hf h.1 h.2 x)
    (hσ.mono fun _ h ↦ lasryLionsInfSup_le_self hf h.1 h.2 x)

/-- Pointwise convergence of `lasryLionsInfSup` as `τ → 0⁺` at continuous points. -/
theorem tendsto_lasryLionsInfSup_nhdsGT_zero_of_continuousAt {σ : ℝ → ℝ} {x : X}
    (hf : BddBelow (range f)) (hcont : ContinuousAt f x)
    (hσ : ∀ᶠ τ in 𝓝[>] 0, 0 < σ τ ∧ σ τ ≤ τ) :
    Tendsto (fun τ ↦ lasryLionsInfSup f τ (σ τ) x) (𝓝[>] 0) (𝓝 (f x)) :=
  tendsto_lasryLionsInfSup_nhdsGT_zero hf hcont.lowerSemicontinuousAt hσ

end MetricDefs

/-! ### Normed-space Moreau–Yosida bridge and the Lasry–Lions potential -/

section NormedSpace

variable {H : Type*} [NormedAddCommGroup H] {f : H → ℝ} {τ : ℝ}

/-- Exact bridge between `TauCeti.moreauEnvelope` and `quadInfEnvelope` on a normed group. -/
theorem moreauEnvelope_coe_eq_quadInfEnvelope (hf : BddBelow (range f)) (hτ : 0 < τ) (x : H) :
    moreauEnvelope (fun y ↦ (f y : EReal)) τ.toNNReal x = quadInfEnvelope f τ x := by
  rw [moreauEnvelope_def, toReal_moreauYosida_coe_eq_quadInfEnvelope hf hτ x]

/-- `NNReal`-indexed bridge between `TauCeti.moreauEnvelope` and `quadInfEnvelope`. -/
theorem moreauEnvelope_coe_nnreal_eq_quadInfEnvelope {τ : ℝ≥0} (hf : BddBelow (range f))
    (hτ : 0 < τ) (x : H) :
    moreauEnvelope (fun y ↦ (f y : EReal)) τ x = quadInfEnvelope f (τ : ℝ) x := by
  simpa [Real.toNNReal_coe] using moreauEnvelope_coe_eq_quadInfEnvelope hf (NNReal.coe_pos.2 hτ) x

/-- The convex *Lasry–Lions potential* `‖z‖ ^ 2 / (2 * τ) - quadInfEnvelope f τ z`. -/
noncomputable def lasryLionsPotential (f : H → ℝ) (τ : ℝ) (z : H) : ℝ :=
  ‖z‖ ^ 2 / (2 * τ) - quadInfEnvelope f τ z

/-- Definitional expansion of `TauCeti.lasryLionsPotential`. -/
theorem lasryLionsPotential_def (f : H → ℝ) (τ : ℝ) (z : H) :
    lasryLionsPotential f τ z = ‖z‖ ^ 2 / (2 * τ) - quadInfEnvelope f τ z := (rfl)

/-- The Lasry–Lions potential of a constant function `c` at positive scale `τ` is
`‖z‖ ^ 2 / (2 * τ) - c`. -/
@[simp] theorem lasryLionsPotential_const {c : ℝ} (hτ : 0 < τ) (z : H) :
    lasryLionsPotential (fun _ : H ↦ c) τ z = ‖z‖ ^ 2 / (2 * τ) - c := by
  rw [lasryLionsPotential_def, quadInfEnvelope_const hτ]

/-- Global lower bound `-f 0 ≤ lasryLionsPotential f τ z` for bounded-below `f` and `0 < τ`. -/
theorem neg_apply_zero_le_lasryLionsPotential (hf : BddBelow (range f)) (hτ : 0 < τ) (z : H) :
    -f 0 ≤ lasryLionsPotential f τ z := by
  have hz : quadInfEnvelope f τ z ≤ f 0 + ‖z‖ ^ 2 / (2 * τ) := by
    simpa [dist_zero_right] using quadInfEnvelope_le_add hf hτ z 0
  rw [lasryLionsPotential_def]; linarith

private lemma bddBelow_range_lasryLionsPotential (hf : BddBelow (range f)) (hτ : 0 < τ) :
    BddBelow (range (lasryLionsPotential f τ)) :=
  ⟨-f 0, by rintro _ ⟨z, rfl⟩; exact neg_apply_zero_le_lasryLionsPotential hf hτ z⟩

/-- Coercing `lasryLionsPotential f τ` to `EReal` always yields a proper functional. -/
theorem isProper_coe_lasryLionsPotential (f : H → ℝ) (τ : ℝ) :
    IsProper (fun z : H ↦ (lasryLionsPotential f τ z : EReal)) :=
  isProper_coe (lasryLionsPotential f τ)

end NormedSpace

/-! ### Lasry–Lions Hilbert-space $C^{1,1}$ regularization theorem -/

section InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {f : H → ℝ} {τ σ : ℝ}

private lemma affine_term_eq_norm_sq_div_sub (hτ : τ ≠ 0) (z y : H) :
    (1 / τ) * ⟪z, y⟫ - f y - ‖y‖ ^ 2 / (2 * τ) =
      ‖z‖ ^ 2 / (2 * τ) - (f y + dist z y ^ 2 / (2 * τ)) := by
  rw [dist_eq_norm, norm_sub_sq_real]; field_simp; ring

private lemma bddAbove_lasryLionsPotential_affine (hf : BddBelow (range f)) (hτ : 0 < τ) (z : H) :
    BddAbove (range fun y : H ↦ (1 / τ) * ⟪z, y⟫ - f y - ‖y‖ ^ 2 / (2 * τ)) := by
  obtain ⟨m, hm⟩ := bddBelow_penalized hf hτ z
  refine ⟨‖z‖ ^ 2 / (2 * τ) - m, ?_⟩
  rintro _ ⟨y, rfl⟩; dsimp only
  rw [affine_term_eq_norm_sq_div_sub (f := f) hτ.ne' z y]; linarith [hm ⟨y, rfl⟩]

private lemma convexOn_iSup_affine (c : ℝ) (g : H → ℝ) {F : H → ℝ}
    (hbdd : ∀ x : H, BddAbove (range fun y : H ↦ c * ⟪x, y⟫ + g y))
    (hF : ∀ x : H, F x = ⨆ y : H, (c * ⟪x, y⟫ + g y)) : ConvexOn ℝ univ F := by
  refine ⟨convex_univ, fun x₁ _ x₂ _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul, hF]
  refine ciSup_le fun y ↦ ?_
  have hx₁ : c * ⟪x₁, y⟫ + g y ≤ ⨆ z : H, (c * ⟪x₁, z⟫ + g z) := le_ciSup (hbdd x₁) y
  have hx₂ : c * ⟪x₂, y⟫ + g y ≤ ⨆ z : H, (c * ⟪x₂, z⟫ + g z) := le_ciSup (hbdd x₂) y
  have haff : c * ⟪a • x₁ + b • x₂, y⟫ + g y =
      a * (c * ⟪x₁, y⟫ + g y) + b * (c * ⟪x₂, y⟫ + g y) := by
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
    calc c * (a * ⟪x₁, y⟫ + b * ⟪x₂, y⟫) + g y
        = c * (a * ⟪x₁, y⟫ + b * ⟪x₂, y⟫) + (a + b) * g y := by rw [hab, one_mul]
      _ = a * (c * ⟪x₁, y⟫ + g y) + b * (c * ⟪x₂, y⟫ + g y) := by ring
  rw [haff]
  linarith [mul_le_mul_of_nonneg_left hx₁ ha, mul_le_mul_of_nonneg_left hx₂ hb]

/-- **Affine-supremum representation of `lasryLionsPotential`.** -/
theorem lasryLionsPotential_eq_iSup (hf : BddBelow (range f)) (hτ : 0 < τ) (z : H) :
    lasryLionsPotential f τ z = ⨆ y : H, ((1 / τ) * ⟪z, y⟫ - f y - ‖y‖ ^ 2 / (2 * τ)) := by
  refine le_antisymm ?_ (ciSup_le fun y ↦ ?_)
  · rw [lasryLionsPotential_def, sub_le_iff_le_add, ← sub_le_iff_le_add']
    refine (le_quadInfEnvelope_iff hf hτ).2 fun y ↦ ?_
    have hy := le_ciSup (bddAbove_lasryLionsPotential_affine hf hτ z) y
    rw [affine_term_eq_norm_sq_div_sub (f := f) hτ.ne' z y] at hy; linarith
  · rw [lasryLionsPotential_def, affine_term_eq_norm_sq_div_sub (f := f) hτ.ne' z y]
    linarith [quadInfEnvelope_le_add hf hτ z y]

/-- Extended-real affine-supremum representation of `(lasryLionsPotential f τ z : EReal)`. -/
theorem coe_lasryLionsPotential_eq_iSup (hf : BddBelow (range f)) (hτ : 0 < τ) (z : H) :
    ((lasryLionsPotential f τ z : ℝ) : EReal) =
      ⨆ y : H, (((1 / τ) * ⟪z, y⟫ - f y - ‖y‖ ^ 2 / (2 * τ) : ℝ) : EReal) := by
  set e := ⨆ y : H, (((1 / τ) * ⟪z, y⟫ - f y - ‖y‖ ^ 2 / (2 * τ) : ℝ) : EReal)
  have he_le : e ≤ (lasryLionsPotential f τ z : EReal) := iSup_le fun y ↦ EReal.coe_le_coe_iff.2
    (lasryLionsPotential_eq_iSup hf hτ z ▸ le_ciSup (bddAbove_lasryLionsPotential_affine hf hτ z) y)
  refine le_antisymm ?_ he_le
  have hbot : e ≠ ⊥ := ne_bot_of_le_ne_bot
    (EReal.coe_ne_bot ((1 / τ) * ⟪z, (0 : H)⟫ - f 0 - ‖(0 : H)‖ ^ 2 / (2 * τ)))
    (le_iSup (fun y : H ↦ (((1 / τ) * ⟪z, y⟫ - f y - ‖y‖ ^ 2 / (2 * τ) : ℝ) : EReal)) 0)
  have htop : e ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top _) he_le
  rw [← EReal.coe_toReal htop hbot, EReal.coe_le_coe_iff, lasryLionsPotential_eq_iSup hf hτ z]
  exact ciSup_le fun y ↦
    EReal.coe_le_coe_iff.1 ((le_iSup _ y).trans (EReal.coe_toReal htop hbot).ge)

/-- Convexity of `lasryLionsPotential f τ` on `univ` for bounded-below `f` and `0 < τ`. -/
theorem convexOn_lasryLionsPotential (hf : BddBelow (range f)) (hτ : 0 < τ) :
    ConvexOn ℝ univ (lasryLionsPotential f τ) := by
  refine convexOn_iSup_affine (1 / τ) (fun y ↦ -f y - ‖y‖ ^ 2 / (2 * τ)) (fun z ↦ ?_) (fun z ↦ ?_)
  · simpa only [sub_eq_add_neg, add_assoc] using bddAbove_lasryLionsPotential_affine hf hτ z
  · simpa only [sub_eq_add_neg, add_assoc] using lasryLionsPotential_eq_iSup hf hτ z

/-- Epigraph convexity of `(lasryLionsPotential f τ · : EReal)` on `H × ℝ`. -/
theorem convex_epigraph_coe_lasryLionsPotential (hf : BddBelow (range f)) (hτ : 0 < τ) :
    Convex ℝ {p : H × ℝ | ((lasryLionsPotential f τ p.1 : ℝ) : EReal) ≤ p.2} := by
  intro p₁ hp₁ p₂ hp₂ a b ha hb hab
  simp only [mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
    smul_eq_mul, EReal.coe_le_coe_iff] at hp₁ hp₂ ⊢
  exact ((convexOn_lasryLionsPotential hf hτ).2 trivial trivial ha hb hab).trans
    (add_le_add (mul_le_mul_of_nonneg_left hp₁ ha) (mul_le_mul_of_nonneg_left hp₂ hb))

/-- Real-valued lower semicontinuity of `lasryLionsPotential f τ` on `H`. -/
theorem lowerSemicontinuous_lasryLionsPotential (hf : BddBelow (range f)) (hτ : 0 < τ) :
    LowerSemicontinuous (lasryLionsPotential f τ) := by
  rw [funext (lasryLionsPotential_eq_iSup hf hτ)]
  refine lowerSemicontinuous_ciSup (bddAbove_lasryLionsPotential_affine hf hτ) fun y ↦
    Continuous.lowerSemicontinuous ?_
  exact ((continuous_const.mul (continuous_id.inner continuous_const)).sub continuous_const).sub
    continuous_const

/-- Lower semicontinuity of `(lasryLionsPotential f τ · : EReal)` on `H`. -/
theorem lowerSemicontinuous_coe_lasryLionsPotential (hf : BddBelow (range f)) (hτ : 0 < τ) :
    LowerSemicontinuous (fun z : H ↦ (lasryLionsPotential f τ z : EReal)) := by
  rw [funext (coe_lasryLionsPotential_eq_iSup hf hτ)]
  refine lowerSemicontinuous_iSup fun y ↦ (continuous_coe_real_ereal.comp ?_).lowerSemicontinuous
  exact ((continuous_const.mul (continuous_id.inner continuous_const)).sub continuous_const).sub
    continuous_const

private lemma lasryLions_resolvent_cancellation_pointwise (hσ : 0 < σ) (hστ : σ < τ) (x z : H) :
    lasryLionsPotential f τ z +
        dist ((τ / (τ - σ)) • x) z ^ 2 / (2 * (τ * σ / (τ - σ))) =
      ‖x‖ ^ 2 / (2 * (τ - σ)) - (quadInfEnvelope f τ z - dist x z ^ 2 / (2 * σ)) := by
  have hτ_ne : τ ≠ 0 := (hσ.trans hστ).ne'; have hσ_ne : σ ≠ 0 := hσ.ne'
  have hsub_ne : τ - σ ≠ 0 := (sub_pos.2 hστ).ne'
  rw [lasryLionsPotential_def, dist_eq_norm, dist_eq_norm, norm_sub_sq_real, norm_sub_sq_real,
    norm_smul, Real.norm_of_nonneg (div_nonneg (hσ.trans hστ).le (sub_pos.2 hστ).le), mul_pow,
    real_inner_smul_left]
  field_simp; ring

/-- **Exact Resolvent-Cancellation Identity (Lasry–Lions, 1986).** -/
theorem lasryLionsInfSup_eq_norm_sq_div_sub_moreauEnvelope (hf : BddBelow (range f)) (hσ : 0 < σ)
    (hστ : σ < τ) (x : H) :
    lasryLionsInfSup f τ σ x = ‖x‖ ^ 2 / (2 * (τ - σ)) -
      moreauEnvelope (fun z ↦ (lasryLionsPotential f τ z : EReal))
        ⟨τ * σ / (τ - σ), div_nonneg (mul_nonneg (hσ.trans hστ).le hσ.le) (sub_nonneg.2 hστ.le)⟩
        ((τ / (τ - σ)) • x) := by
  have hτ : 0 < τ := hσ.trans hστ
  have hρ_real : 0 < τ * σ / (τ - σ) := div_pos (mul_pos hτ hσ) (sub_pos.2 hστ)
  let ρ : ℝ≥0 := ⟨τ * σ / (τ - σ), hρ_real.le⟩
  rw [moreauEnvelope_coe_nnreal_eq_quadInfEnvelope (bddBelow_range_lasryLionsPotential hf hτ)
    (show 0 < ρ from NNReal.coe_pos.1 hρ_real)]
  change lasryLionsInfSup f τ σ x = ‖x‖ ^ 2 / (2 * (τ - σ)) -
    quadInfEnvelope (lasryLionsPotential f τ) (τ * σ / (τ - σ)) ((τ / (τ - σ)) • x)
  refine le_antisymm ?_ ?_
  · rw [lasryLionsInfSup_def, quadSupEnvelope_def]
    refine ciSup_le fun z ↦ ?_
    have hz := quadInfEnvelope_le_add (bddBelow_range_lasryLionsPotential hf hτ) hρ_real
      ((τ / (τ - σ)) • x) z
    rw [lasryLions_resolvent_cancellation_pointwise hσ hστ x z] at hz; linarith
  · rw [sub_le_comm]
    refine (le_quadInfEnvelope_iff (bddBelow_range_lasryLionsPotential hf hτ) hρ_real).2 fun z ↦ ?_
    rw [lasryLions_resolvent_cancellation_pointwise hσ hστ x z]
    linarith [quadInfEnvelope_sub_le_lasryLionsInfSup hf hσ hστ.le x z]

/-- **Semiconvexity of `lasryLionsInfSup`.** For bounded-below `f : H → ℝ` and `0 < σ ≤ τ`,
`x ↦ lasryLionsInfSup f τ σ x + ‖x‖ ^ 2 / (2 * σ)` is convex on `univ`. -/
theorem convexOn_lasryLionsInfSup_add_norm_sq_div (hf : BddBelow (range f)) (hσ : 0 < σ)
    (hστ : σ ≤ τ) :
    ConvexOn ℝ univ (fun x : H ↦ lasryLionsInfSup f τ σ x + ‖x‖ ^ 2 / (2 * σ)) := by
  have hterm (x z : H) :
      (1 / σ) * ⟪x, z⟫ + (quadInfEnvelope f τ z - ‖z‖ ^ 2 / (2 * σ)) =
        (quadInfEnvelope f τ z - dist x z ^ 2 / (2 * σ)) + ‖x‖ ^ 2 / (2 * σ) := by
    rw [dist_eq_norm, norm_sub_sq_real]; field_simp; ring
  have hbdd (x : H) : BddAbove (range fun z : H ↦
      (1 / σ) * ⟪x, z⟫ + (quadInfEnvelope f τ z - ‖z‖ ^ 2 / (2 * σ))) :=
    ⟨f x + ‖x‖ ^ 2 / (2 * σ), by
      rintro _ ⟨z, rfl⟩; dsimp only; rw [hterm x z]
      linarith [quadInfEnvelope_sub_div_le_self hf hσ hστ x z]⟩
  refine convexOn_iSup_affine (1 / σ) (fun z ↦ quadInfEnvelope f τ z - ‖z‖ ^ 2 / (2 * σ)) hbdd
    fun x ↦ le_antisymm ?_ (ciSup_le fun z ↦ ?_)
  · rw [← le_sub_iff_add_le, lasryLionsInfSup_def, quadSupEnvelope_def]
    refine ciSup_le fun z ↦ ?_
    have hz : (1 / σ) * ⟪x, z⟫ + (quadInfEnvelope f τ z - ‖z‖ ^ 2 / (2 * σ)) ≤
        ⨆ y : H, ((1 / σ) * ⟪x, y⟫ + (quadInfEnvelope f τ y - ‖y‖ ^ 2 / (2 * σ))) :=
      le_ciSup (hbdd x) z
    rw [hterm x z] at hz; linarith
  · rw [hterm x z]; linarith [quadInfEnvelope_sub_le_lasryLionsInfSup hf hσ hστ x z]

end InnerProductSpace

section HilbertSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {f : H → ℝ} {τ σ : ℝ}

/-- **Semiconcavity of `lasryLionsInfSup`.** On a Hilbert space `H`, for bounded-below `f : H → ℝ`
and `0 < σ < τ`, `x ↦ ‖x‖ ^ 2 / (2 * (τ - σ)) - lasryLionsInfSup f τ σ x` is convex on `univ`. -/
theorem convexOn_norm_sq_div_sub_lasryLionsInfSup (hf : BddBelow (range f)) (hσ : 0 < σ)
    (hστ : σ < τ) :
    ConvexOn ℝ univ (fun x : H ↦ ‖x‖ ^ 2 / (2 * (τ - σ)) - lasryLionsInfSup f τ σ x) := by
  have hτ : 0 < τ := hσ.trans hστ
  let ρ : ℝ≥0 := ⟨τ * σ / (τ - σ), div_nonneg (mul_nonneg hτ.le hσ.le) (sub_nonneg.2 hστ.le)⟩
  have hcomp := (convexOn_moreauEnvelope (isProper_coe_lasryLionsPotential f τ)
    (convex_epigraph_coe_lasryLionsPotential hf hτ)
    (lowerSemicontinuous_coe_lasryLionsPotential hf hτ)
    (show 0 < ρ from NNReal.coe_pos.1 (div_pos (mul_pos hτ hσ) (sub_pos.2 hστ)))).comp_linearMap
    (LinearMap.lsmul ℝ H (τ / (τ - σ)))
  have heq : (fun x : H ↦ ‖x‖ ^ 2 / (2 * (τ - σ)) - lasryLionsInfSup f τ σ x) =
      moreauEnvelope (fun z ↦ (lasryLionsPotential f τ z : EReal)) ρ ∘
        LinearMap.lsmul ℝ H (τ / (τ - σ)) := by
    ext x; dsimp only [Function.comp_apply, LinearMap.lsmul_apply]
    rw [lasryLionsInfSup_eq_norm_sq_div_sub_moreauEnvelope hf hσ hστ x, sub_sub_cancel]
  rw [heq]; simpa only [preimage_univ] using hcomp

/-- **Simultaneous semiconvexity and semiconcavity of `lasryLionsInfSup`.** -/
theorem convexOn_semiconvex_and_semiconcave_lasryLionsInfSup (hf : BddBelow (range f))
    (hσ : 0 < σ) (hστ : σ < τ) :
    ConvexOn ℝ univ (fun x : H ↦ lasryLionsInfSup f τ σ x + ‖x‖ ^ 2 / (2 * σ)) ∧
      ConvexOn ℝ univ (fun x : H ↦ ‖x‖ ^ 2 / (2 * (τ - σ)) - lasryLionsInfSup f τ σ x) :=
  ⟨convexOn_lasryLionsInfSup_add_norm_sq_div hf hσ hστ.le,
    convexOn_norm_sq_div_sub_lasryLionsInfSup hf hσ hστ⟩

private lemma hasGradientAt_norm_sq_div {c : ℝ} (hc : c ≠ 0) (x : H) :
    HasGradientAt (fun z : H ↦ ‖z‖ ^ 2 / (2 * c)) (c⁻¹ • x) x := by
  rw [hasGradientAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  filter_upwards [Metric.ball_mem_nhds (0 : H) (mul_pos (mul_pos two_pos (abs_pos.2 hc)) hε)]
    with h hh
  have hh_le : ‖h‖ ≤ 2 * |c| * ε := by simpa [dist_zero_right] using (Metric.mem_ball.1 hh).le
  have hid : ‖x + h‖ ^ 2 / (2 * c) - ‖x‖ ^ 2 / (2 * c) - ⟪c⁻¹ • x, h⟫ = ‖h‖ ^ 2 / (2 * c) := by
    rw [norm_add_sq_real, real_inner_smul_left]; field_simp; ring
  rw [hid, Real.norm_eq_abs, abs_div, abs_of_nonneg (sq_nonneg ‖h‖), abs_mul,
    abs_of_pos (two_pos : (0 : ℝ) < 2)]
  calc ‖h‖ ^ 2 / (2 * |c|) = (‖h‖ / (2 * |c|)) * ‖h‖ := by ring
    _ ≤ ε * ‖h‖ := by gcongr; rwa [div_le_iff₀ (mul_pos two_pos (abs_pos.2 hc)), mul_comm]

private lemma hasGradientAt_comp_smul {G : H → ℝ} {g x : H} (α : ℝ)
    (hG : HasGradientAt G g (α • x)) :
    HasGradientAt (fun z : H ↦ G (α • z)) (α • g) x := by
  have heq : (InnerProductSpace.toDual ℝ H) (α • g) =
      ((InnerProductSpace.toDual ℝ H) g).comp (α • ContinuousLinearMap.id ℝ H) := by
    ext v; simp [InnerProductSpace.toDual_apply_apply]
  rw [hasGradientAt_iff_hasFDerivAt, heq]
  exact hG.hasFDerivAt.comp x (α • ContinuousLinearMap.id ℝ H).hasFDerivAt

/-- **Global Fréchet gradient of `lasryLionsInfSup` on a Hilbert space.** -/
theorem hasGradientAt_lasryLionsInfSup (hf : BddBelow (range f)) (hσ : 0 < σ) (hστ : σ < τ)
    (x : H) :
    HasGradientAt (lasryLionsInfSup f τ σ)
      (σ⁻¹ • (proximalMap (fun z ↦ (lasryLionsPotential f τ z : EReal))
        ⟨τ * σ / (τ - σ), div_nonneg (mul_nonneg (hσ.trans hστ).le hσ.le) (sub_nonneg.2 hστ.le)⟩
        ((τ / (τ - σ)) • x) - x)) x := by
  have hτ : 0 < τ := hσ.trans hστ; have hsub : 0 < τ - σ := sub_pos.2 hστ
  set ρ : ℝ≥0 := ⟨τ * σ / (τ - σ), div_nonneg (mul_nonneg hτ.le hσ.le) (sub_nonneg.2 hστ.le)⟩
  have h2 := hasGradientAt_comp_smul (τ / (τ - σ)) (hasGradientAt_moreauEnvelope
    (isProper_coe_lasryLionsPotential f τ) (convex_epigraph_coe_lasryLionsPotential hf hτ)
    (lowerSemicontinuous_coe_lasryLionsPotential hf hτ)
    (show 0 < ρ from NNReal.coe_pos.1 (div_pos (mul_pos hτ hσ) hsub)) ((τ / (τ - σ)) • x))
  have hdiff : HasGradientAt
      (fun z : H ↦ ‖z‖ ^ 2 / (2 * (τ - σ)) -
        moreauEnvelope (fun y ↦ (lasryLionsPotential f τ y : EReal)) ρ ((τ / (τ - σ)) • z))
      ((τ - σ)⁻¹ • x - (τ / (τ - σ)) • ((ρ : ℝ)⁻¹ • ((τ / (τ - σ)) • x -
        proximalMap (fun y ↦ (lasryLionsPotential f τ y : EReal)) ρ ((τ / (τ - σ)) • x)))) x := by
    rw [hasGradientAt_iff_hasFDerivAt, map_sub]
    exact (hasGradientAt_norm_sq_div hsub.ne' x).hasFDerivAt.sub h2.hasFDerivAt
  set P := proximalMap (fun y ↦ (lasryLionsPotential f τ y : EReal)) ρ ((τ / (τ - σ)) • x)
  have hτ_ne : τ ≠ 0 := hτ.ne'; have hσ_ne : σ ≠ 0 := hσ.ne'; have hsub_ne : τ - σ ≠ 0 := hsub.ne'
  have hsc₁ : (τ / (τ - σ)) * (ρ : ℝ)⁻¹ = σ⁻¹ := by
    change (τ / (τ - σ)) * (τ * σ / (τ - σ))⁻¹ = σ⁻¹; field_simp
  have hsc₂ : (τ - σ)⁻¹ - σ⁻¹ * (τ / (τ - σ)) = -σ⁻¹ := by field_simp; ring
  have hvec : (τ - σ)⁻¹ • x - (τ / (τ - σ)) • ((ρ : ℝ)⁻¹ • ((τ / (τ - σ)) • x - P)) =
      σ⁻¹ • (P - x) := by
    rw [smul_smul, hsc₁, smul_sub, smul_smul, ← sub_add, ← sub_smul, hsc₂, neg_smul, smul_sub]
    abel
  rwa [← funext (lasryLionsInfSup_eq_norm_sq_div_sub_moreauEnvelope hf hσ hστ), hvec] at hdiff

/-- **Global Fréchet differentiability of `lasryLionsInfSup` on a Hilbert space.** -/
theorem differentiable_lasryLionsInfSup (hf : BddBelow (range f)) (hσ : 0 < σ) (hστ : σ < τ) :
    Differentiable ℝ (lasryLionsInfSup f τ σ) :=
  fun x ↦ (hasGradientAt_lasryLionsInfSup hf hσ hστ x).differentiableAt

/-- Explicit proximal formula for the Hilbert gradient `∇ (lasryLionsInfSup f τ σ) x`. -/
theorem gradient_lasryLionsInfSup (hf : BddBelow (range f)) (hσ : 0 < σ) (hστ : σ < τ) (x : H) :
    ∇ (lasryLionsInfSup f τ σ) x =
      σ⁻¹ • (proximalMap (fun z ↦ (lasryLionsPotential f τ z : EReal))
        ⟨τ * σ / (τ - σ), div_nonneg (mul_nonneg (hσ.trans hστ).le hσ.le) (sub_nonneg.2 hστ.le)⟩
        ((τ / (τ - σ)) • x) - x) :=
  (hasGradientAt_lasryLionsInfSup hf hσ hστ x).gradient

/-- **Sharp $\max(\sigma^{-1}, (\tau - \sigma)^{-1})$-Lipschitz continuity of the Hilbert gradient
`∇ (lasryLionsInfSup f τ σ)`.** -/
theorem lipschitzWith_gradient_lasryLionsInfSup (hf : BddBelow (range f)) (hσ : 0 < σ)
    (hστ : σ < τ) :
    LipschitzWith ⟨max (1 / σ) (1 / (τ - σ)), le_max_of_le_left (by positivity)⟩
      (∇ (lasryLionsInfSup f τ σ)) := by
  have hτ : 0 < τ := hσ.trans hστ
  have hsub : 0 < τ - σ := sub_pos.2 hστ
  let ρ : ℝ≥0 := ⟨τ * σ / (τ - σ), div_nonneg (mul_nonneg hτ.le hσ.le) (sub_nonneg.2 hστ.le)⟩
  have hρ : 0 < ρ := NNReal.coe_pos.1 (div_pos (mul_pos hτ hσ) hsub)
  have hproper := isProper_coe_lasryLionsPotential f τ
  have hconv := convex_epigraph_coe_lasryLionsPotential hf hτ
  have hlsc := lowerSemicontinuous_coe_lasryLionsPotential hf hτ
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [gradient_lasryLionsInfSup hf hσ hστ x, gradient_lasryLionsInfSup hf hσ hστ y,
    dist_eq_norm, dist_eq_norm]
  set u := (τ / (τ - σ)) • x; set v := (τ / (τ - σ)) • y
  set P := proximalMap (fun z ↦ (lasryLionsPotential f τ z : EReal)) ρ
  set p := P u - P v; set Δ := x - y
  have huv : u - v = (τ / (τ - σ)) • Δ := by simp only [u, v, Δ, ← smul_sub]
  have hdiff : σ⁻¹ • (P u - x) - σ⁻¹ • (P v - y) = σ⁻¹ • (p - Δ) := by
    simp only [p, Δ, ← smul_sub]; congr 1; abel
  change ‖σ⁻¹ • (P u - x) - σ⁻¹ • (P v - y)‖ ≤ max (1 / σ) (1 / (τ - σ)) * ‖Δ‖
  rw [hdiff]
  rcases le_total (2 * σ) τ with hcase | hcase
  · have hfirm := norm_proximalMap_sub_sq_le_inner hproper hconv hlsc hρ u v
    change ‖p‖ ^ 2 ≤ ⟪p, u - v⟫ at hfirm
    rw [huv, real_inner_smul_right] at hfirm
    have hpΔ_nonneg : 0 ≤ ⟪p, Δ⟫ :=
      nonneg_of_mul_nonneg_right ((sq_nonneg ‖p‖).trans hfirm) (by positivity)
    have hp2 : ‖p‖ ^ 2 ≤ 2 * ⟪p, Δ⟫ :=
      hfirm.trans (mul_le_mul_of_nonneg_right ((div_le_iff₀ hsub).2 (by linarith)) hpΔ_nonneg)
    have hnorm : ‖p - Δ‖ ≤ ‖Δ‖ :=
      (abs_le_of_sq_le_sq' (by rw [norm_sub_sq_real]; linarith) (norm_nonneg Δ)).2
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    calc σ⁻¹ * ‖p - Δ‖ ≤ (1 / σ) * ‖Δ‖ := by
          rw [one_div]; exact mul_le_mul_of_nonneg_left hnorm (by positivity)
      _ ≤ max (1 / σ) (1 / (τ - σ)) * ‖Δ‖ :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg Δ)
  · set q := (u - P u) - (v - P v)
    have hfirm := norm_sub_proximalMap_sub_sq_le_inner hproper hconv hlsc hρ u v
    change ‖q‖ ^ 2 ≤ ⟪q, u - v⟫ at hfirm
    rw [huv, real_inner_smul_right] at hfirm
    have hqΔ_nonneg : 0 ≤ ⟪q, Δ⟫ :=
      nonneg_of_mul_nonneg_right ((sq_nonneg ‖q‖).trans hfirm) (by positivity)
    set w := ((τ - σ) / σ) • q
    have hσ_ne : σ ≠ 0 := hσ.ne'; have hsub_ne : τ - σ ≠ 0 := hsub.ne'
    have hpq : p = (τ / (τ - σ)) • Δ - q := by rw [← huv]; simp only [p, q]; abel
    have hc₁ : σ⁻¹ * (τ / (τ - σ) - 1) = (τ - σ)⁻¹ := by field_simp; ring
    have hc₂ : (τ - σ)⁻¹ * ((τ - σ) / σ) = σ⁻¹ := by field_simp
    have hrew : σ⁻¹ • (p - Δ) = (τ - σ)⁻¹ • (Δ - w) := by
      calc σ⁻¹ • (p - Δ)
          = σ⁻¹ • ((τ / (τ - σ) - 1) • Δ - q) := by rw [hpq]; congr 1; module
        _ = (σ⁻¹ * (τ / (τ - σ) - 1)) • Δ - σ⁻¹ • q := by rw [smul_sub, smul_smul]
        _ = (τ - σ)⁻¹ • Δ - ((τ - σ)⁻¹ * ((τ - σ) / σ)) • q := by rw [hc₁, hc₂]
        _ = (τ - σ)⁻¹ • (Δ - w) := by dsimp only [Δ, w]; module
    have hw_sq : ‖w‖ ^ 2 ≤ 2 * ⟪w, Δ⟫ := by
      dsimp only [w]
      rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow, real_inner_smul_left]
      have hmul := mul_le_mul_of_nonneg_left hfirm (sq_nonneg ((τ - σ) / σ))
      have hcoef : ((τ - σ) / σ) ^ 2 * (τ / (τ - σ)) ≤ 2 * ((τ - σ) / σ) := by
        have h1 : ((τ - σ) / σ) ^ 2 * (τ / (τ - σ)) = (τ - σ) * τ / σ ^ 2 := by field_simp
        have h2 : 2 * ((τ - σ) / σ) = (τ - σ) * (2 * σ) / σ ^ 2 := by field_simp
        rw [h1, h2]; gcongr
      nlinarith [mul_le_mul_of_nonneg_right hcoef hqΔ_nonneg]
    have hnorm : ‖Δ - w‖ ≤ ‖Δ‖ :=
      (abs_le_of_sq_le_sq' (by rw [norm_sub_sq_real, real_inner_comm w Δ]; linarith)
        (norm_nonneg Δ)).2
    rw [hrew, norm_smul, Real.norm_of_nonneg (by positivity)]
    calc (τ - σ)⁻¹ * ‖Δ - w‖ ≤ (1 / (τ - σ)) * ‖Δ‖ := by
          rw [one_div]; exact mul_le_mul_of_nonneg_left hnorm (by positivity)
      _ ≤ max (1 / σ) (1 / (τ - σ)) * ‖Δ‖ :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg Δ)

/-- At any global minimizer `x₀` of `f : H → ℝ`, the proximal step at `((τ / (τ - σ)) • x₀)` equals
`x₀` and `∇ (lasryLionsInfSup f τ σ) x₀ = 0`. -/
theorem gradient_lasryLionsInfSup_eq_zero_of_isMinOn {x₀ : H} (hx₀ : IsMinOn f univ x₀)
    (hσ : 0 < σ) (hστ : σ < τ) :
    proximalMap (fun z ↦ (lasryLionsPotential f τ z : EReal))
        ⟨τ * σ / (τ - σ), div_nonneg (mul_nonneg (hσ.trans hστ).le hσ.le) (sub_nonneg.2 hστ.le)⟩
        ((τ / (τ - σ)) • x₀) = x₀ ∧
      ∇ (lasryLionsInfSup f τ σ) x₀ = 0 := by
  have hf : BddBelow (range f) := ⟨f x₀, by rintro _ ⟨y, rfl⟩; exact isMinOn_univ_iff.1 hx₀ y⟩
  have hτ : 0 < τ := hσ.trans hστ
  let ρ : ℝ≥0 := ⟨τ * σ / (τ - σ), div_nonneg (mul_nonneg hτ.le hσ.le) (sub_nonneg.2 hστ.le)⟩
  have hρ : 0 < ρ := NNReal.coe_pos.1 (div_pos (mul_pos hτ hσ) (sub_pos.2 hστ))
  have hpx₀ : x₀ = proximalMap (fun z ↦ (lasryLionsPotential f τ z : EReal)) ρ
      ((τ / (τ - σ)) • x₀) := by
    rw [eq_proximalMap_iff_mem_moreauYosidaResolvent (isProper_coe_lasryLionsPotential f τ)
      (convex_epigraph_coe_lasryLionsPotential hf hτ)
      (lowerSemicontinuous_coe_lasryLionsPotential hf hτ) hρ,
      mem_moreauYosidaResolvent_iff_isMinOn, isMinOn_univ_iff]
    intro z
    rw [coe_edist_sq_div_eq_coe_dist_sq_div hρ, coe_edist_sq_div_eq_coe_dist_sq_div hρ,
      ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
    change lasryLionsPotential f τ x₀ + dist ((τ / (τ - σ)) • x₀) x₀ ^ 2 / (2 * (τ * σ / (τ - σ))) ≤
      lasryLionsPotential f τ z + dist ((τ / (τ - σ)) • x₀) z ^ 2 / (2 * (τ * σ / (τ - σ)))
    rw [lasryLions_resolvent_cancellation_pointwise hσ hστ x₀ x₀,
      lasryLions_resolvent_cancellation_pointwise hσ hστ x₀ z, dist_self,
      (isMinOn_lasryLionsInfSup_of_isMinOn hx₀ hσ hστ.le).2.1]
    linarith [quadInfEnvelope_sub_div_le_self hf hσ hστ.le x₀ z,
      show (0 : ℝ) ^ 2 / (2 * σ) = 0 by norm_num]
  exact ⟨hpx₀.symm, by rw [gradient_lasryLionsInfSup hf hσ hστ x₀, ← hpx₀, sub_self, smul_zero]⟩

end HilbertSpace

/-! ### One-dimensional derivative specialization on `ℝ` -/

section RealDeriv

variable {f : ℝ → ℝ} {τ σ : ℝ}

private lemma hasDerivAt_of_hasGradientAt {g : ℝ → ℝ} {v x : ℝ} (h : HasGradientAt g v x) :
    HasDerivAt g v x := by
  simpa [InnerProductSpace.toDual_apply_apply] using h.hasFDerivAt.hasDerivAt

/-- One-dimensional derivative formula for `lasryLionsInfSup f τ σ` on `ℝ`. -/
theorem hasDerivAt_lasryLionsInfSup (hf : BddBelow (range f)) (hσ : 0 < σ) (hστ : σ < τ)
    (x : ℝ) : HasDerivAt (lasryLionsInfSup f τ σ) (∇ (lasryLionsInfSup f τ σ) x) x :=
  hasDerivAt_of_hasGradientAt
    ((gradient_lasryLionsInfSup hf hσ hστ x) ▸ hasGradientAt_lasryLionsInfSup hf hσ hστ x)

/-- Identification `deriv (lasryLionsInfSup f τ σ) x = ∇ (lasryLionsInfSup f τ σ) x` on `ℝ`. -/
theorem deriv_lasryLionsInfSup_eq_gradient (hf : BddBelow (range f)) (hσ : 0 < σ) (hστ : σ < τ)
    (x : ℝ) : deriv (lasryLionsInfSup f τ σ) x = ∇ (lasryLionsInfSup f τ σ) x :=
  (hasDerivAt_lasryLionsInfSup hf hσ hστ x).deriv

/-- Sharp $\max(\sigma^{-1}, (\tau - \sigma)^{-1})$-Lipschitz continuity of
`deriv (lasryLionsInfSup f τ σ)` on `ℝ`. -/
theorem lipschitzWith_deriv_lasryLionsInfSup (hf : BddBelow (range f)) (hσ : 0 < σ)
    (hστ : σ < τ) :
    LipschitzWith ⟨max (1 / σ) (1 / (τ - σ)), le_max_of_le_left (by positivity)⟩
      (deriv (lasryLionsInfSup f τ σ)) := by
  rw [funext (deriv_lasryLionsInfSup_eq_gradient hf hσ hστ)]
  exact lipschitzWith_gradient_lasryLionsInfSup hf hσ hστ

/-- At any global minimizer `x₀` of `f : ℝ → ℝ`, `deriv (lasryLionsInfSup f τ σ) x₀ = 0`. -/
theorem deriv_lasryLionsInfSup_eq_zero_of_isMinOn {x₀ : ℝ} (hx₀ : IsMinOn f univ x₀) (hσ : 0 < σ)
    (hστ : σ < τ) : deriv (lasryLionsInfSup f τ σ) x₀ = 0 := by
  have hf : BddBelow (range f) := ⟨f x₀, by rintro _ ⟨y, rfl⟩; exact isMinOn_univ_iff.1 hx₀ y⟩
  rw [deriv_lasryLionsInfSup_eq_gradient hf hσ hστ x₀,
    (gradient_lasryLionsInfSup_eq_zero_of_isMinOn hx₀ hσ hστ).2]

end RealDeriv

end TauCeti

/-! ### Non-convex, non-differentiable smoothing witness on `ℝ` -/

namespace Real

/-- The capped absolute value `min |x| 1` on `ℝ`: bounded between `0` and `1`, `1`-Lipschitz,
non-convex on `ℝ`, and non-differentiable at `0`. -/
def cappedAbs (x : ℝ) : ℝ := min |x| 1

/-- Definitional expansion of `Real.cappedAbs`. -/
theorem cappedAbs_def (x : ℝ) : cappedAbs x = min |x| 1 := (rfl)

/-- Value of `Real.cappedAbs` at `0`. -/
@[simp, grind =] theorem cappedAbs_zero : cappedAbs 0 = 0 := by simp [cappedAbs_def]

/-- Value of `Real.cappedAbs` at `1`. -/
@[simp, grind =] theorem cappedAbs_one : cappedAbs 1 = 1 := by simp [cappedAbs_def]

/-- Value of `Real.cappedAbs` at `-1`. -/
@[simp, grind =] theorem cappedAbs_neg_one : cappedAbs (-1) = 1 := by simp [cappedAbs_def]

/-- Evenness of `Real.cappedAbs`. -/
theorem cappedAbs_neg (x : ℝ) : cappedAbs (-x) = cappedAbs x := by simp [cappedAbs_def]

/-- Pointwise bounds `0 ≤ cappedAbs x ≤ 1` for every `x : ℝ`. -/
theorem cappedAbs_nonneg_and_le_one (x : ℝ) : 0 ≤ cappedAbs x ∧ cappedAbs x ≤ 1 :=
  ⟨le_min (abs_nonneg x) zero_le_one, min_le_right |x| 1⟩

private lemma bddBelow_range_cappedAbs : BddBelow (range cappedAbs) :=
  ⟨0, by rintro _ ⟨x, rfl⟩; exact (cappedAbs_nonneg_and_le_one x).1⟩

private lemma isMinOn_cappedAbs_zero : IsMinOn cappedAbs univ 0 := by
  rw [isMinOn_univ_iff, cappedAbs_zero]; exact fun x ↦ (cappedAbs_nonneg_and_le_one x).1

/-- `Real.cappedAbs` is `1`-Lipschitz on `ℝ`. -/
theorem lipschitzWith_cappedAbs : LipschitzWith 1 cappedAbs := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  simp only [NNReal.coe_one, one_mul, Real.dist_eq, cappedAbs_def]
  have habs : |(|x| - |y|)| ≤ |x - y| := abs_abs_sub_abs_le_abs_sub x y
  set a := |x|; set b := |y|
  have hmin : |min a 1 - min b 1| ≤ |a - b| := by
    rcases le_total a 1 with ha | ha <;> rcases le_total b 1 with hb | hb <;>
      simp only [min_eq_left, min_eq_right, ha, hb]
    · exact le_rfl
    · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
    · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
    · rw [sub_self, abs_zero]; exact abs_nonneg _
  exact hmin.trans habs

/-- `Real.cappedAbs` is *not* convex on `ℝ` (witnessed by `x = 0`, `y = 2`, midpoint `1`). -/
theorem not_convexOn_cappedAbs : ¬ ConvexOn ℝ univ cappedAbs := by
  intro hconv
  have hmid := @hconv.2 (0 : ℝ) trivial (2 : ℝ) trivial (1 / 2 : ℝ) (1 / 2 : ℝ)
    (by norm_num) (by norm_num) (by norm_num)
  have h1 : (1 / 2 : ℝ) • (0 : ℝ) + (1 / 2 : ℝ) • (2 : ℝ) = 1 := by norm_num
  have h2 : cappedAbs 2 = 1 := by
    rw [cappedAbs_def, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; exact min_eq_right (by norm_num)
  rw [h1, cappedAbs_one, cappedAbs_zero, h2, smul_eq_mul, smul_eq_mul] at hmid
  linarith

/-- `Real.cappedAbs` is *not* differentiable at `0`. -/
theorem not_differentiableAt_cappedAbs_zero : ¬ DifferentiableAt ℝ cappedAbs 0 := by
  intro hd
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1
    ((hasDerivAt_iff_isLittleO_nhds_zero.1 hd.hasDerivAt).bound (by norm_num : (0 : ℝ) < 1 / 2))
  set t := min (δ / 2) 1
  have ht_pos : 0 < t := lt_min (by positivity) zero_lt_one
  have ht_lt : t < δ := (min_le_left _ _).trans_lt (by linarith)
  have hb₁ : ‖cappedAbs (0 + t) - cappedAbs 0 - t • deriv cappedAbs 0‖ ≤ 1 / 2 * ‖t‖ :=
    hball (by rwa [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg ht_pos.le])
  have hb₂ : ‖cappedAbs (0 + -t) - cappedAbs 0 - (-t) • deriv cappedAbs 0‖ ≤ 1 / 2 * ‖-t‖ :=
    hball (by rwa [Metric.mem_ball, dist_zero_right, norm_neg, Real.norm_of_nonneg ht_pos.le])
  have hct : cappedAbs t = t := by
    rw [cappedAbs_def, abs_of_pos ht_pos, min_eq_left (min_le_right _ _)]
  rw [zero_add, cappedAbs_zero, sub_zero, hct, smul_eq_mul, Real.norm_eq_abs,
    Real.norm_of_nonneg ht_pos.le] at hb₁
  rw [zero_add, cappedAbs_neg, cappedAbs_zero, sub_zero, hct, smul_eq_mul, neg_mul, sub_neg_eq_add,
    Real.norm_eq_abs, norm_neg, Real.norm_of_nonneg ht_pos.le] at hb₂
  linarith [le_abs_self (t - t * deriv cappedAbs 0), le_abs_self (t + t * deriv cappedAbs 0)]

/-- Global differentiability of `TauCeti.lasryLionsInfSup cappedAbs τ σ` for `0 < σ < τ`. -/
theorem differentiable_lasryLionsInfSup_cappedAbs {τ σ : ℝ} (hσ : 0 < σ) (hστ : σ < τ) :
    Differentiable ℝ (TauCeti.lasryLionsInfSup cappedAbs τ σ) :=
  TauCeti.differentiable_lasryLionsInfSup bddBelow_range_cappedAbs hσ hστ

/-- Sharp `max (1 / σ) (1 / (τ - σ))`-Lipschitz derivative of
`TauCeti.lasryLionsInfSup cappedAbs τ σ`. -/
theorem lipschitzWith_deriv_lasryLionsInfSup_cappedAbs {τ σ : ℝ} (hσ : 0 < σ) (hστ : σ < τ) :
    LipschitzWith ⟨max (1 / σ) (1 / (τ - σ)), le_max_of_le_left (by positivity)⟩
      (deriv (TauCeti.lasryLionsInfSup cappedAbs τ σ)) :=
  TauCeti.lipschitzWith_deriv_lasryLionsInfSup bddBelow_range_cappedAbs hσ hστ

/-- Uniform `τ / 2` approximation bound for `TauCeti.lasryLionsInfSup cappedAbs τ σ`. -/
theorem cappedAbs_sub_lasryLionsInfSup_bounds {τ σ : ℝ} (hσ : 0 < σ) (hστ : σ < τ) (x : ℝ) :
    0 ≤ cappedAbs x - TauCeti.lasryLionsInfSup cappedAbs τ σ x ∧
      cappedAbs x - TauCeti.lasryLionsInfSup cappedAbs τ σ x ≤ τ / 2 := by
  have h := TauCeti.sub_lasryLionsInfSup_le_of_lipschitzWith bddBelow_range_cappedAbs
    lipschitzWith_cappedAbs hσ hστ.le x
  exact ⟨h.1, h.2.1.trans (h.2.2.trans_eq (by simp))⟩

/-- At the kink `0`, `TauCeti.lasryLionsInfSup cappedAbs τ σ 0 = 0` for all `0 < σ < τ`. -/
theorem lasryLionsInfSup_cappedAbs_zero {τ σ : ℝ} (hσ : 0 < σ) (hστ : σ < τ) :
    TauCeti.lasryLionsInfSup cappedAbs τ σ 0 = 0 := by
  rw [(TauCeti.isMinOn_lasryLionsInfSup_of_isMinOn isMinOn_cappedAbs_zero hσ hστ.le).1,
    cappedAbs_zero]

/-- At the kink `0`, `deriv (TauCeti.lasryLionsInfSup cappedAbs τ σ) 0 = 0` for `0 < σ < τ`. -/
theorem deriv_lasryLionsInfSup_cappedAbs_zero {τ σ : ℝ} (hσ : 0 < σ) (hστ : σ < τ) :
    deriv (TauCeti.lasryLionsInfSup cappedAbs τ σ) 0 = 0 :=
  TauCeti.deriv_lasryLionsInfSup_eq_zero_of_isMinOn isMinOn_cappedAbs_zero hσ hστ

/-- **Concrete $C^{1,1}$ Lasry–Lions smoothing witness on `ℝ`.** -/
theorem exists_lasryLions_cappedAbs_witness {τ σ : ℝ} (hσ : 0 < σ) (hστ : σ < τ) :
    ¬ ConvexOn ℝ univ cappedAbs ∧ ¬ DifferentiableAt ℝ cappedAbs 0 ∧
      Differentiable ℝ (TauCeti.lasryLionsInfSup cappedAbs τ σ) ∧
      LipschitzWith ⟨max (1 / σ) (1 / (τ - σ)), le_max_of_le_left (by positivity)⟩
        (deriv (TauCeti.lasryLionsInfSup cappedAbs τ σ)) ∧
      (∀ x : ℝ, 0 ≤ cappedAbs x - TauCeti.lasryLionsInfSup cappedAbs τ σ x ∧
        cappedAbs x - TauCeti.lasryLionsInfSup cappedAbs τ σ x ≤ τ / 2) ∧
      TauCeti.lasryLionsInfSup cappedAbs τ σ 0 = 0 ∧
      deriv (TauCeti.lasryLionsInfSup cappedAbs τ σ) 0 = 0 :=
  ⟨not_convexOn_cappedAbs, not_differentiableAt_cappedAbs_zero,
    differentiable_lasryLionsInfSup_cappedAbs hσ hστ,
    lipschitzWith_deriv_lasryLionsInfSup_cappedAbs hσ hστ,
    cappedAbs_sub_lasryLionsInfSup_bounds hσ hστ,
    lasryLionsInfSup_cappedAbs_zero hσ hστ, deriv_lasryLionsInfSup_cappedAbs_zero hσ hστ⟩

end Real

end
