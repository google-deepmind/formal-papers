module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import PaperLib.Analysis.ODE.LyapunovComparison
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.ODE.Gronwall

/-!
# Piecewise-Smooth Trajectories, Relative Local Lipschitzness, and Planar Hurwitz Matrices

Reusable, (under standard Lean axioms) analytical infrastructure for piecewise-smooth and planar
ODEs:
1. Relative local Lipschitz continuity (`ODE.IsLocallyLipschitzWithin`), neighborhood equivalence,
   monotonicity, continuity, algebraic/composition/clamp closure, and the convex bounded-derivative
   criterion.
2. Right- and left-isolated subsets of `ℝ` are countable and atomless-measure null.
3. Scalar exit-sign barrier comparison and sharp power-law Lyapunov decay (`K₃ / (p * K₂)`).
4. Explicit `2 × 2` Hurwitz Lyapunov matrix (`ODE.planarHurwitzLyapunov`), exact algebraic identity
   `Q * M + Mᵀ * Q = (2 * M.trace * M.det) • 1`, coercivity/Frobenius bounds, and shifted decay.
5. Active and sharpness witnesses (`x ↦ x ^ 2` vs Heaviside step, `ℕ` vs `[0, 1]`, quartic `p = 4`
   Marquez exponent counterexample, and spiral matrix `[[-1, -10], [10, -1]]`).

## Main declarations

* `ODE.IsLocallyLipschitzWithin`, `ODE.isLocallyLipschitzWithin_iff_nhdsWithin`,
  `ODE.IsLocallyLipschitzWithin.continuousWithinAt`, `ODE.IsLocallyLipschitzWithin.add`,
  `ODE.IsLocallyLipschitzWithin.sub`, `ODE.IsLocallyLipschitzWithin.smul`,
  `ODE.IsLocallyLipschitzWithin.comp`, `ODE.lipschitzWith_clamp`,
  `ODE.IsLocallyLipschitzWithin.clamp`, `ODE.isLocallyLipschitzWithin_of_hasFDerivWithinAt_convex`.
* `ODE.countable_of_forall_exists_Ioo_disjoint`,
  `ODE.countable_of_forall_exists_Ioo_left_disjoint`, `ODE.countable_not_of_forall_exists_Ioo`,
  `ODE.ae_measure_restrict_of_forall_exists_Ioo`, `ODE.ae_of_forall_exists_Ioo`.
* `ODE.nonneg_of_hasDerivWithinAt_nonneg_when_neg`,
  `ODE.nonneg_of_hasDerivWithinAt_nonneg_when_neg_Icc`,
  `ODE.nonpos_of_hasDerivWithinAt_nonpos_when_pos`, `ODE.powerLyapunov_exp_decay`,
  `ODE.powerLyapunov_exp_decay_of_le_two`.
* `ODE.planarHurwitzLyapunov`, `ODE.planarHurwitzLyapunov_mul_add_transpose_mul`,
  `ODE.planarHurwitzLyapunov_quadForm_lower`, `ODE.planarHurwitzLyapunov_quadForm_upper`,
  `ODE.planarHurwitz_exp_decay`, `ODE.planarHurwitz_shifted_exp_decay`.
* `ODE.isLocallyLipschitzWithin_sq`, `ODE.not_lipschitzWith_sq`,
  `ODE.not_isLocallyLipschitzWithin_heaviside`, `ODE.rightIsolated_nat_countable`,
  `ODE.not_rightIsolated_Icc_zero_one`, `ODE.powerLyapunov_quartic_counterexample`,
  `ODE.spiralHurwitzMatrix`, `ODE.spiralHurwitzMatrix_witness`.
-/

@[expose] public section

open Filter Matrix MeasureTheory Metric Set Topology
open scoped NNReal

namespace ODE

/-! ### 1. Relative Local Lipschitz Continuity (`IsLocallyLipschitzWithin`) -/

section LocallyLipschitzMetric

variable {E F G : Type*} [PseudoMetricSpace E] [PseudoMetricSpace F] [PseudoMetricSpace G]

/-- `f : E → F` is locally Lipschitz at `Ω₁` relative to `Ω₂` if each `x ∈ Ω₁` admits `r > 0`
and `K : ℝ≥0` with `LipschitzOnWith K f (Metric.ball x r ∩ Ω₂)`. -/
def IsLocallyLipschitzWithin (f : E → F) (Ω₁ Ω₂ : Set E) : Prop :=
  ∀ x ∈ Ω₁, ∃ r > 0, ∃ K : ℝ≥0, LipschitzOnWith K f (Metric.ball x r ∩ Ω₂)

theorem isLocallyLipschitzWithin_def (f : E → F) (Ω₁ Ω₂ : Set E) :
    IsLocallyLipschitzWithin f Ω₁ Ω₂ =
      (∀ x ∈ Ω₁, ∃ r > 0, ∃ K : ℝ≥0, LipschitzOnWith K f (Metric.ball x r ∩ Ω₂)) := rfl

@[grind =] theorem isLocallyLipschitzWithin_iff {f : E → F} {Ω₁ Ω₂ : Set E} :
    IsLocallyLipschitzWithin f Ω₁ Ω₂ ↔
      ∀ x ∈ Ω₁, ∃ r > 0, ∃ K : ℝ≥0, LipschitzOnWith K f (Metric.ball x r ∩ Ω₂) := Iff.rfl

/-- Filter-neighborhood characterization of `ODE.IsLocallyLipschitzWithin`. -/
theorem isLocallyLipschitzWithin_iff_nhdsWithin {f : E → F} {Ω₁ Ω₂ : Set E} :
    IsLocallyLipschitzWithin f Ω₁ Ω₂ ↔
      ∀ x ∈ Ω₁, ∃ U ∈ 𝓝[Ω₂] x, ∃ K : ℝ≥0, LipschitzOnWith K f U :=
  ⟨fun h x hx ↦ let ⟨r, hr, K, hlip⟩ := h x hx
    ⟨_, Metric.mem_nhdsWithin_iff.mpr ⟨r, hr, Subset.rfl⟩, K, hlip⟩,
   fun h x hx ↦ let ⟨_, hU, K, hlip⟩ := h x hx
    let ⟨r, hr, hsub⟩ := Metric.mem_nhdsWithin_iff.mp hU; ⟨r, hr, K, hlip.mono hsub⟩⟩

@[simp] theorem isLocallyLipschitzWithin_empty_left (f : E → F) (Ω₂ : Set E) :
    IsLocallyLipschitzWithin f ∅ Ω₂ := fun _ hx ↦ False.elim hx

@[simp] theorem isLocallyLipschitzWithin_empty_right (f : E → F) (Ω₁ : Set E) :
    IsLocallyLipschitzWithin f Ω₁ ∅ := fun _ _ ↦ ⟨1, zero_lt_one, 0, by simp [LipschitzOnWith]⟩

/-- Every `LipschitzOnWith` map on `Ω₂` is locally Lipschitz at any `Ω₁` within `Ω₂`. -/
theorem isLocallyLipschitzWithin_of_lipschitzOnWith {f : E → F} {K : ℝ≥0} {Ω₁ Ω₂ : Set E}
    (h : LipschitzOnWith K f Ω₂) : IsLocallyLipschitzWithin f Ω₁ Ω₂ :=
  fun _ _ ↦ ⟨1, zero_lt_one, K, h.mono inter_subset_right⟩

@[simp] theorem isLocallyLipschitzWithin_const (c : F) (Ω₁ Ω₂ : Set E) :
    IsLocallyLipschitzWithin (fun _ : E ↦ c) Ω₁ Ω₂ :=
  isLocallyLipschitzWithin_of_lipschitzOnWith ((LipschitzWith.const c).lipschitzOnWith (s := Ω₂))

@[simp] theorem isLocallyLipschitzWithin_id (Ω₁ Ω₂ : Set E) :
    IsLocallyLipschitzWithin (id : E → E) Ω₁ Ω₂ :=
  isLocallyLipschitzWithin_of_lipschitzOnWith (LipschitzWith.id.lipschitzOnWith (s := Ω₂))

/-- Antitonicity of `ODE.IsLocallyLipschitzWithin` in the first set `Ω₁`. -/
theorem IsLocallyLipschitzWithin.mono_left {f : E → F} {Ω₁ Ω₁' Ω₂ : Set E}
    (h : IsLocallyLipschitzWithin f Ω₁' Ω₂) (hsub : Ω₁ ⊆ Ω₁') :
    IsLocallyLipschitzWithin f Ω₁ Ω₂ := fun x hx ↦ h x (hsub hx)

/-- Antitonicity of `ODE.IsLocallyLipschitzWithin` in the second set `Ω₂`. -/
theorem IsLocallyLipschitzWithin.mono_right {f : E → F} {Ω₁ Ω₂ Ω₂' : Set E}
    (h : IsLocallyLipschitzWithin f Ω₁ Ω₂') (hsub : Ω₂ ⊆ Ω₂') :
    IsLocallyLipschitzWithin f Ω₁ Ω₂ := fun x hx ↦
  let ⟨r, hr, K, hlip⟩ := h x hx; ⟨r, hr, K, hlip.mono (inter_subset_inter_right _ hsub)⟩

/-- A relatively locally Lipschitz map is continuous within `Ω₂` at every `x ∈ Ω₁ ∩ Ω₂`. -/
theorem IsLocallyLipschitzWithin.continuousWithinAt {f : E → F} {Ω₁ Ω₂ : Set E}
    (h : IsLocallyLipschitzWithin f Ω₁ Ω₂) {x : E} (hx : x ∈ Ω₁ ∩ Ω₂) :
    ContinuousWithinAt f Ω₂ x := by
  obtain ⟨r, hr, _, hlip⟩ := h x hx.1
  have hcont := hlip.continuousOn.continuousWithinAt ⟨Metric.mem_ball_self hr, hx.2⟩
  rwa [ContinuousWithinAt, inter_comm,
    nhdsWithin_inter_of_mem' (nhdsWithin_le_nhds (Metric.ball_mem_nhds x hr))] at hcont

/-- Post-composition with a `LipschitzWith` map preserves `ODE.IsLocallyLipschitzWithin`. -/
theorem IsLocallyLipschitzWithin.comp_lipschitzWith {f : E → F} {g : F → G} {Ω₁ Ω₂ : Set E}
    {Kg : ℝ≥0} (hf : IsLocallyLipschitzWithin f Ω₁ Ω₂) (hg : LipschitzWith Kg g) :
    IsLocallyLipschitzWithin (g ∘ f) Ω₁ Ω₂ := fun x hx ↦
  let ⟨r, hr, Kf, hlip⟩ := hf x hx
  ⟨r, hr, Kg * Kf, (hg.lipschitzOnWith (s := univ)).comp hlip (mapsTo_univ _ _)⟩

/-- Composition of relatively locally Lipschitz maps when `f` is continuous within `Ω₂` on `Ω₁`. -/
theorem IsLocallyLipschitzWithin.comp {f : E → F} {g : F → G} {Ω₁ Ω₂ : Set E} {Θ₁ Θ₂ : Set F}
    (hg : IsLocallyLipschitzWithin g Θ₁ Θ₂) (hf : IsLocallyLipschitzWithin f Ω₁ Ω₂)
    (hmap₁ : MapsTo f Ω₁ Θ₁) (hmap₂ : MapsTo f Ω₂ Θ₂)
    (hcont : ∀ x ∈ Ω₁, ContinuousWithinAt f Ω₂ x) :
    IsLocallyLipschitzWithin (g ∘ f) Ω₁ Ω₂ := by
  rw [isLocallyLipschitzWithin_iff_nhdsWithin]
  intro x hx
  obtain ⟨rf, hrf, Kf, hlip_f⟩ := hf x hx
  obtain ⟨rg, hrg, Kg, hlip_g⟩ := hg (f x) (hmap₁ hx)
  refine ⟨Metric.ball x rf ∩ Ω₂ ∩ f ⁻¹' Metric.ball (f x) rg,
    inter_mem (Metric.mem_nhdsWithin_iff.mpr ⟨rf, hrf, Subset.rfl⟩)
      (hcont x hx (Metric.ball_mem_nhds (f x) hrg)), Kg * Kf,
    hlip_g.comp (hlip_f.mono inter_subset_left) fun _ hy ↦ ⟨hy.2, hmap₂ hy.1.2⟩⟩

/-- The clamping map `t ↦ max a (min b t)` is `1`-Lipschitz for arbitrary `a, b : ℝ`. -/
theorem lipschitzWith_clamp (a b : ℝ) : LipschitzWith 1 (fun t : ℝ ↦ max a (min b t)) := by
  simpa using (LipschitzWith.const a).max ((LipschitzWith.const b).min LipschitzWith.id)

/-- Clamping a real-valued relatively locally Lipschitz map preserves `IsLocallyLipschitzWithin`. -/
theorem IsLocallyLipschitzWithin.clamp {f : E → ℝ} {Ω₁ Ω₂ : Set E}
    (hf : IsLocallyLipschitzWithin f Ω₁ Ω₂) (a b : ℝ) :
    IsLocallyLipschitzWithin (fun x ↦ max a (min b (f x))) Ω₁ Ω₂ :=
  hf.comp_lipschitzWith (lipschitzWith_clamp a b)

end LocallyLipschitzMetric

section LocallyLipschitzNormed

variable {E F : Type*} [PseudoMetricSpace E] [SeminormedAddCommGroup F]

/-- Pointwise sum of relatively locally Lipschitz maps. -/
theorem IsLocallyLipschitzWithin.add {f g : E → F} {Ω₁ Ω₂ : Set E}
    (hf : IsLocallyLipschitzWithin f Ω₁ Ω₂) (hg : IsLocallyLipschitzWithin g Ω₁ Ω₂) :
    IsLocallyLipschitzWithin (fun x ↦ f x + g x) Ω₁ Ω₂ := fun x hx ↦ by
  obtain ⟨r₁, hr₁, K₁, hlip₁⟩ := hf x hx; obtain ⟨r₂, hr₂, K₂, hlip₂⟩ := hg x hx
  exact ⟨min r₁ r₂, lt_min hr₁ hr₂, K₁ + K₂,
    (hlip₁.mono (inter_subset_inter_left Ω₂ (Metric.ball_subset_ball (min_le_left r₁ r₂)))).add
      (hlip₂.mono (inter_subset_inter_left Ω₂ (Metric.ball_subset_ball (min_le_right r₁ r₂))))⟩

/-- Negation of a relatively locally Lipschitz map. -/
theorem IsLocallyLipschitzWithin.neg {f : E → F} {Ω₁ Ω₂ : Set E}
    (hf : IsLocallyLipschitzWithin f Ω₁ Ω₂) : IsLocallyLipschitzWithin (fun x ↦ -f x) Ω₁ Ω₂ :=
  fun x hx ↦ let ⟨r, hr, K, hlip⟩ := hf x hx; ⟨r, hr, K, hlip.neg⟩

/-- Pointwise difference of relatively locally Lipschitz maps. -/
theorem IsLocallyLipschitzWithin.sub {f g : E → F} {Ω₁ Ω₂ : Set E}
    (hf : IsLocallyLipschitzWithin f Ω₁ Ω₂) (hg : IsLocallyLipschitzWithin g Ω₁ Ω₂) :
    IsLocallyLipschitzWithin (fun x ↦ f x - g x) Ω₁ Ω₂ := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

/-- Constant real scalar multiple of a relatively locally Lipschitz map. -/
theorem IsLocallyLipschitzWithin.const_smul [NormedSpace ℝ F] {f : E → F} {Ω₁ Ω₂ : Set E}
    (c : ℝ) (hf : IsLocallyLipschitzWithin f Ω₁ Ω₂) :
    IsLocallyLipschitzWithin (fun x ↦ c • f x) Ω₁ Ω₂ := fun x hx ↦ by
  obtain ⟨r, hr, K, hlip⟩ := hf x hx
  refine ⟨r, hr, ‖c‖₊ * K, LipschitzOnWith.of_dist_le_mul fun y hy z hz ↦ ?_⟩
  rw [dist_eq_norm, ← smul_sub, norm_smul]
  have h : ‖f y - f z‖ ≤ (K : ℝ) * dist y z := by
    simpa [dist_eq_norm] using hlip.dist_le_mul y hy z hz
  exact (mul_le_mul_of_nonneg_left h (norm_nonneg c)).trans_eq
    (by simp only [NNReal.coe_mul, coe_nnNorm, mul_assoc])

/-- Pointwise scalar product `x ↦ c x • f x` (without assuming `Ω₁ ⊆ Ω₂`). -/
theorem IsLocallyLipschitzWithin.smul [NormedSpace ℝ F] {c : E → ℝ} {f : E → F} {Ω₁ Ω₂ : Set E}
    (hc : IsLocallyLipschitzWithin c Ω₁ Ω₂) (hf : IsLocallyLipschitzWithin f Ω₁ Ω₂) :
    IsLocallyLipschitzWithin (fun x ↦ c x • f x) Ω₁ Ω₂ := fun x hx ↦ by
  obtain ⟨r₁, hr₁, Kc, hc'⟩ := hc x hx; obtain ⟨r₂, hr₂, Kf, hf'⟩ := hf x hx
  let r : ℝ := min r₁ r₂; let U : Set E := Metric.ball x r ∩ Ω₂
  have hUc := hc'.mono (inter_subset_inter_left Ω₂ (Metric.ball_subset_ball (min_le_left r₁ r₂)))
  have hUf := hf'.mono (inter_subset_inter_left Ω₂ (Metric.ball_subset_ball (min_le_right r₁ r₂)))
  by_cases hne : U.Nonempty
  · obtain ⟨y₀, hy₀⟩ := hne
    let Mc : ℝ := ‖c y₀‖ + (Kc : ℝ) * (2 * r); let Mf : ℝ := ‖f y₀‖ + (Kf : ℝ) * (2 * r)
    refine ⟨r, lt_min hr₁ hr₂, ⟨Mc * Kf + Kc * Mf, by positivity⟩,
      LipschitzOnWith.of_dist_le_mul fun y hy z hz ↦ ?_⟩
    have hbd : ∀ w ∈ U, dist w y₀ ≤ 2 * r := fun w hw ↦
      (dist_triangle_right w y₀ x).trans (by linarith [mem_ball.mp hw.1, mem_ball.mp hy₀.1])
    have hcz : ‖c z‖ ≤ Mc := by
      have h1 : ‖c z - c y₀‖ ≤ Kc * dist z y₀ := by
        simpa [dist_eq_norm] using hUc.dist_le_mul z hz y₀ hy₀
      linarith [norm_sub_norm_le (c z) (c y₀), mul_le_mul_of_nonneg_left (hbd z hz) Kc.coe_nonneg]
    have hfy : ‖f y‖ ≤ Mf := by
      have h1 : ‖f y - f y₀‖ ≤ Kf * dist y y₀ := by
        simpa [dist_eq_norm] using hUf.dist_le_mul y hy y₀ hy₀
      linarith [norm_sub_norm_le (f y) (f y₀), mul_le_mul_of_nonneg_left (hbd y hy) Kf.coe_nonneg]
    have hdc : ‖c y - c z‖ ≤ Kc * dist y z := by
      simpa [dist_eq_norm] using hUc.dist_le_mul y hy z hz
    have hdf : ‖f y - f z‖ ≤ Kf * dist y z := by
      simpa [dist_eq_norm] using hUf.dist_le_mul y hy z hz
    rw [dist_eq_norm, show c y • f y - c z • f z = (c y - c z) • f y + c z • (f y - f z) by
      rw [sub_smul, smul_sub]; abel]
    calc ‖(c y - c z) • f y + c z • (f y - f z)‖
      _ ≤ ‖c y - c z‖ * ‖f y‖ + ‖c z‖ * ‖f y - f z‖ := by
            simpa [norm_smul] using norm_add_le ((c y - c z) • f y) (c z • (f y - f z))
      _ ≤ ((Kc : ℝ) * dist y z) * Mf + Mc * ((Kf : ℝ) * dist y z) := by gcongr
      _ = (Mc * Kf + Kc * Mf) * dist y z := by ring
  · exact ⟨r, lt_min hr₁ hr₂, 0, fun y hy _ _ ↦ False.elim (hne ⟨y, hy⟩)⟩

end LocallyLipschitzNormed

section BoundedDerivCriterion

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **Bounded-derivative criterion**: on convex `Ω₂`, locally bounded `HasFDerivWithinAt` on
`Metric.ball x r ∩ Ω₂` implies `IsLocallyLipschitzWithin f Ω₁ Ω₂`. -/
theorem isLocallyLipschitzWithin_of_hasFDerivWithinAt_convex {f : E → F} {Ω₁ Ω₂ : Set E}
    (hΩ₂ : Convex ℝ Ω₂)
    (h : ∀ x ∈ Ω₁, ∃ r > 0, ∃ K : ℝ≥0, ∃ f' : E → E →L[ℝ] F,
      (∀ y ∈ Metric.ball x r ∩ Ω₂, HasFDerivWithinAt f (f' y) (Metric.ball x r ∩ Ω₂) y) ∧
      (∀ y ∈ Metric.ball x r ∩ Ω₂, ‖f' y‖₊ ≤ K)) :
    IsLocallyLipschitzWithin f Ω₁ Ω₂ := fun x hx ↦
  let ⟨r, hr, K, _, hd, hb⟩ := h x hx
  ⟨r, hr, K, ((convex_ball x r).inter hΩ₂).lipschitzOnWith_of_nnNorm_hasFDerivWithin_le hd hb⟩

/-- Ambient-domain variant of the convex bounded-derivative criterion (`HasFDerivWithinAt` on
`Ω₂`). -/
theorem isLocallyLipschitzWithin_of_hasFDerivWithinAt_le {f : E → F} {f' : E → E →L[ℝ] F}
    {Ω₁ Ω₂ : Set E} (hΩ₂ : Convex ℝ Ω₂) (hderiv : ∀ y ∈ Ω₂, HasFDerivWithinAt f (f' y) Ω₂ y)
    (hbound : ∀ x ∈ Ω₁, ∃ r > 0, ∃ K : ℝ≥0, ∀ y ∈ Metric.ball x r ∩ Ω₂, ‖f' y‖₊ ≤ K) :
    IsLocallyLipschitzWithin f Ω₁ Ω₂ :=
  isLocallyLipschitzWithin_of_hasFDerivWithinAt_convex hΩ₂ fun x hx ↦
    let ⟨r, hr, K, hK⟩ := hbound x hx
    ⟨r, hr, K, f', fun y hy ↦ (hderiv y hy.2).mono inter_subset_right, hK⟩

end BoundedDerivCriterion

/-! ### 2. Right-Isolated Subsets of `ℝ` Are Countable and Measure Zero -/

section RightIsolated

/-- A right-isolated subset `E ⊆ ℝ` (`∀ t ∈ E, ∃ δ > 0, Ioo t (t + δ) ∩ E = ∅`) is countable. -/
theorem countable_of_forall_exists_Ioo_disjoint {E : Set ℝ}
    (h : ∀ t ∈ E, ∃ δ > 0, Ioo t (t + δ) ∩ E = ∅) : E.Countable := by
  classical
  have hrat : ∀ x : E, ∃ q : ℚ, x.val < (q : ℝ) ∧ ∀ y ∈ E, x.val < y → (q : ℝ) ≤ y := fun x ↦ by
    obtain ⟨δ, hδ, hdisj⟩ := h x.val x.property
    obtain ⟨q, hxq, hqδ⟩ := exists_rat_btwn (lt_add_of_pos_right x.val hδ)
    refine ⟨q, hxq, fun y hy hxy ↦ ?_⟩
    by_contra hlt; push Not at hlt
    have hm : y ∈ Ioo x.val (x.val + δ) ∩ E := ⟨⟨hxy, hlt.trans hqδ⟩, hy⟩
    rw [hdisj] at hm; exact hm
  choose φ hφ_gt hφ_le using hrat
  have hinj : Function.Injective φ := fun x y hxy ↦ by
    by_contra hne
    rcases lt_or_gt_of_ne (Subtype.coe_ne_coe.mpr hne) with hlt | hgt
    · linarith [hφ_le x y.val y.property hlt, hφ_gt y, congrArg ((↑) : ℚ → ℝ) hxy]
    · linarith [hφ_le y x.val x.property hgt, hφ_gt x, congrArg ((↑) : ℚ → ℝ) hxy]
  exact Set.countable_coe_iff.mp hinj.countable

/-- Symmetric left-isolated version: `∀ t ∈ E, ∃ δ > 0, Ioo (t - δ) t ∩ E = ∅` implies
`E.Countable`. -/
theorem countable_of_forall_exists_Ioo_left_disjoint {E : Set ℝ}
    (h : ∀ t ∈ E, ∃ δ > 0, Ioo (t - δ) t ∩ E = ∅) : E.Countable := by
  have hneg : ((- ·) '' E).Countable := by
    apply countable_of_forall_exists_Ioo_disjoint
    rintro _ ⟨t, ht, rfl⟩; obtain ⟨δ, hδ, hdisj⟩ := h t ht
    refine ⟨δ, hδ, ?_⟩
    ext s; simp only [mem_inter_iff, mem_Ioo, mem_image, mem_empty_iff_false, iff_false, not_and,
      not_exists]
    intro hs u hu hus
    have hm : u ∈ Ioo (t - δ) t ∩ E := ⟨⟨by linarith, by linarith⟩, hu⟩
    rw [hdisj] at hm; exact hm
  rw [show E = (- ·) '' ((- ·) '' E) by ext x; simp]; exact hneg.image _

/-- If `P` holds on some `(t, t + δ)` at every `t ∈ Ici a`, its failure set is countable. -/
theorem countable_not_of_forall_exists_Ioo {a : ℝ} {P : ℝ → Prop}
    (h : ∀ t ∈ Ici a, ∃ δ > 0, ∀ s ∈ Ioo t (t + δ), P s) : {t ∈ Ici a | ¬ P t}.Countable := by
  apply countable_of_forall_exists_Ioo_disjoint
  intro t ht; obtain ⟨δ, hδ, hP⟩ := h t ht.1
  refine ⟨δ, hδ, ?_⟩
  ext s; simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
  exact fun hs hsE ↦ hsE.2 (hP s hs)

/-- Atomless-measure a.e. consequence of holding on a right-open interval at every `t ∈ Ici a`. -/
theorem ae_measure_restrict_of_forall_exists_Ioo {μ : Measure ℝ} [NullSingletonClass μ]
    {a : ℝ} {P : ℝ → Prop} (h : ∀ t ∈ Ici a, ∃ δ > 0, ∀ s ∈ Ioo t (t + δ), P s) :
    ∀ᵐ t ∂(μ.restrict (Ici a)), P t := by
  rw [ae_restrict_iff' measurableSet_Ici, ae_iff,
    show {t : ℝ | ¬ (t ∈ Ici a → P t)} = {t ∈ Ici a | ¬ P t} by ext t; simp]
  exact (countable_not_of_forall_exists_Ioo h).measure_zero μ

/-- Lebesgue-measure corollary: if `P` holds on some `(t, t + δ)` at every `t ∈ Ici a`, then `P`
holds almost everywhere on `Ici a`. -/
theorem ae_of_forall_exists_Ioo {a : ℝ} {P : ℝ → Prop}
    (h : ∀ t ∈ Ici a, ∃ δ > 0, ∀ s ∈ Ioo t (t + δ), P s) :
    ∀ᵐ t ∂(volume.restrict (Ici a)), P t := ae_measure_restrict_of_forall_exists_Ioo h

end RightIsolated

/-! ### 3. Scalar Barrier / Exit-Sign Comparison and Power-Law Lyapunov Decay -/

section ExitSignComparison

/-- **Scalar exit-sign comparison on `[a, b)`**: if `g` is continuous and right-differentiable on
`Ico a b` with `0 ≤ g a`, and `0 ≤ g' s` whenever `g s < 0`, then `0 ≤ g t` on `Ico a b`. -/
theorem nonneg_of_hasDerivWithinAt_nonneg_when_neg {g g' : ℝ → ℝ} {a b : ℝ}
    (hg : ContinuousOn g (Ico a b)) (hga : 0 ≤ g a)
    (hgd : ∀ s ∈ Ico a b, HasDerivWithinAt g (g' s) (Ici s) s)
    (hsign : ∀ s ∈ Ico a b, g s < 0 → 0 ≤ g' s) : ∀ t ∈ Ico a b, 0 ≤ g t := fun t ht ↦ by
  by_contra hneg; push Not at hneg
  have hg_cc : ContinuousOn g (Icc a t) := hg.mono fun _ hs ↦ ⟨hs.1, hs.2.trans_lt ht.2⟩
  let S : Set ℝ := {s ∈ Icc a t | 0 ≤ g s}
  have hS : IsClosed S := hg_cc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  let tstar : ℝ := sSup S
  have hmem : tstar ∈ S := hS.csSup_mem ⟨a, ⟨le_rfl, ht.1⟩, hga⟩ ⟨t, fun _ hs ↦ hs.1.2⟩
  have hlt : tstar < t := lt_of_le_of_ne hmem.1.2 fun heq ↦ by linarith [heq ▸ hmem.2]
  have hlt_neg : ∀ s ∈ Ioc tstar t, g s < 0 := fun s hs ↦ by
    by_contra hnn; push Not at hnn
    exact (not_le_of_gt hs.1)
      (le_csSup ⟨t, fun _ hr ↦ hr.1.2⟩ ⟨⟨hmem.1.1.trans hs.1.le, hs.2⟩, hnn⟩)
  have hgt_le : ∀ u ∈ Ioo tstar t, g u ≤ g t := fun u hu ↦ by
    have hsub : Icc u t ⊆ Ico a b :=
      fun _ hs ↦ ⟨hmem.1.1.trans (hu.1.le.trans hs.1), hs.2.trans_lt ht.2⟩
    have hle := le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (V := (-g ·)) (V' := (-g' ·))
      (lam := 0) (hg.mono hsub).neg (fun s hs ↦ (hgd s (hsub (Ico_subset_Icc_self hs))).neg)
      (fun s hs ↦ by
        simpa using hsign s (hsub (Ico_subset_Icc_self hs))
          (hlt_neg s ⟨hu.1.trans_le hs.1, hs.2.le⟩)) ⟨hu.2.le, le_rfl⟩
    simpa only [zero_mul, neg_zero, Real.exp_zero, mul_one, neg_le_neg_iff] using hle
  have _ : (𝓝[Ioo tstar t] tstar).NeBot := by rw [nhdsWithin_Ioo_eq_nhdsGT hlt]; infer_instance
  have hcr : ContinuousWithinAt g (Ioo tstar t) tstar :=
    (hg_cc tstar hmem.1).mono fun _ hs ↦ ⟨hmem.1.1.trans hs.1.le, hs.2.le⟩
  linarith [le_of_tendsto hcr (eventually_nhdsWithin_of_forall hgt_le), hmem.2]

/-- Scalar exit-sign barrier comparison on a compact interval `Icc a b`. -/
theorem nonneg_of_hasDerivWithinAt_nonneg_when_neg_Icc {g g' : ℝ → ℝ} {a b : ℝ}
    (hg : ContinuousOn g (Icc a b)) (hga : 0 ≤ g a)
    (hgd : ∀ s ∈ Ico a b, HasDerivWithinAt g (g' s) (Ici s) s)
    (hsign : ∀ s ∈ Ico a b, g s < 0 → 0 ≤ g' s) : ∀ t ∈ Icc a b, 0 ≤ g t := by
  have hco := nonneg_of_hasDerivWithinAt_nonneg_when_neg (hg.mono Ico_subset_Icc_self) hga hgd hsign
  intro t ht
  rcases ht.2.lt_or_eq with hlt | rfl
  · exact hco t ⟨ht.1, hlt⟩
  · rcases ht.1.eq_or_lt with rfl | hat
    · exact hga
    · have _ : (𝓝[Ico a t] t).NeBot := by rw [nhdsWithin_Ico_eq_nhdsLT hat]; infer_instance
      exact ge_of_tendsto ((hg t ht).mono Ico_subset_Icc_self) (eventually_nhdsWithin_of_forall hco)

/-- **Dual scalar exit-sign comparison on `[a, b)`**: `g a ≤ 0` and `0 < g s → g' s ≤ 0` imply
`g t ≤ 0` on `Ico a b`. -/
theorem nonpos_of_hasDerivWithinAt_nonpos_when_pos {g g' : ℝ → ℝ} {a b : ℝ}
    (hg : ContinuousOn g (Ico a b)) (hga : g a ≤ 0)
    (hgd : ∀ s ∈ Ico a b, HasDerivWithinAt g (g' s) (Ici s) s)
    (hsign : ∀ s ∈ Ico a b, 0 < g s → g' s ≤ 0) : ∀ t ∈ Ico a b, g t ≤ 0 := fun t ht ↦ by
  linarith [nonneg_of_hasDerivWithinAt_nonneg_when_neg (g := (-g ·)) (g' := (-g' ·)) hg.neg
    (neg_nonneg.mpr hga) (fun s hs ↦ (hgd s hs).neg)
    (fun s hs hneg ↦ neg_nonneg.mpr (hsign s hs (by linarith))) t ht]

/-- **Sharp power-law Lyapunov decay**: for `p > 0`, `K₁, K₂ > 0`, `K₃ ≥ 0`,
`K₁ * ‖x s‖ ^ p ≤ V s ≤ K₂ * ‖x s‖ ^ p` and `V' s ≤ -K₃ * ‖x s‖ ^ p` on `Ici a` yield sharp rate
`K₃ / (p * K₂)`. -/
theorem powerLyapunov_exp_decay {E : Type*} [SeminormedAddCommGroup E]
    {x : ℝ → E} {V V' : ℝ → ℝ} {a p K₁ K₂ K₃ : ℝ}
    (hp : 0 < p) (hK₁ : 0 < K₁) (hK₂ : 0 < K₂) (hK₃ : 0 ≤ K₃) (hV : ContinuousOn V (Ici a))
    (hVd : ∀ s ∈ Ici a, HasDerivWithinAt V (V' s) (Ici s) s)
    (hlow : ∀ s ∈ Ici a, K₁ * ‖x s‖ ^ p ≤ V s) (hup : ∀ s ∈ Ici a, V s ≤ K₂ * ‖x s‖ ^ p)
    (hdec : ∀ s ∈ Ici a, V' s ≤ -K₃ * ‖x s‖ ^ p) {t : ℝ} (ht : a ≤ t) :
    V t ≤ V a * Real.exp (-(K₃ / K₂) * (t - a)) ∧
      ‖x t‖ ≤ ‖x a‖ * (K₂ / K₁) ^ (1 / p) * Real.exp (-(K₃ / (p * K₂)) * (t - a)) := by
  have hle : ∀ s ∈ Ici a, V' s ≤ -(K₃ / K₂) * V s := fun s hs ↦ by
    have hdiv : V s / K₂ ≤ ‖x s‖ ^ p := (div_le_iff₀ hK₂).mpr (by rw [mul_comm]; exact hup s hs)
    calc V' s ≤ -K₃ * ‖x s‖ ^ p := hdec s hs
      _ ≤ -K₃ * (V s / K₂) := mul_le_mul_of_nonpos_left hdiv (neg_nonpos.mpr hK₃)
      _ = -(K₃ / K₂) * V s := by ring
  have hVt : V t ≤ V a * Real.exp (-(K₃ / K₂) * (t - a)) := by
    simpa only [neg_mul] using TauCeti.le_mul_exp_of_hasDerivWithinAt_le_neg_mul hV hVd hle ht
  refine ⟨hVt, ?_⟩
  have hpow : ‖x t‖ ^ p ≤ (K₂ / K₁) * ‖x a‖ ^ p * Real.exp (-(K₃ / K₂) * (t - a)) := by
    have h1 : K₁ * ‖x t‖ ^ p ≤ K₂ * ‖x a‖ ^ p * Real.exp (-(K₃ / K₂) * (t - a)) :=
      (hlow t ht).trans (hVt.trans (mul_le_mul_of_nonneg_right (hup a le_rfl) (Real.exp_pos _).le))
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hK₁]; linarith
  have hstep :=
    Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _) hpow (by positivity : 0 ≤ 1 / p)
  have hcancel : ∀ r : ℝ, 0 ≤ r → (r ^ p) ^ (1 / p) = r := fun r hr ↦ by
    rw [← Real.rpow_mul hr, mul_one_div_cancel hp.ne', Real.rpow_one]
  have hexp_p : (Real.exp (-(K₃ / K₂) * (t - a))) ^ (1 / p) =
      Real.exp (-(K₃ / (p * K₂)) * (t - a)) := by
    rw [← Real.exp_mul]; congr 1; field_simp [hp.ne', hK₂.ne']
  rw [hcancel _ (norm_nonneg _), Real.mul_rpow (by positivity) (Real.exp_pos _).le,
    Real.mul_rpow (by positivity) (Real.rpow_nonneg (norm_nonneg _) _),
    hcancel _ (norm_nonneg _), hexp_p] at hstep
  linarith [show (K₂ / K₁) ^ (1 / p) * ‖x a‖ * Real.exp (-(K₃ / (p * K₂)) * (t - a)) =
    ‖x a‖ * (K₂ / K₁) ^ (1 / p) * Real.exp (-(K₃ / (p * K₂)) * (t - a)) by ring]

/-- Corollary of `ODE.powerLyapunov_exp_decay` for `0 < p ≤ 2`: rate `K₃ / (2 * K₂)` holds. -/
theorem powerLyapunov_exp_decay_of_le_two {E : Type*} [SeminormedAddCommGroup E]
    {x : ℝ → E} {V V' : ℝ → ℝ} {a p K₁ K₂ K₃ : ℝ}
    (hp : 0 < p) (hp2 : p ≤ 2) (hK₁ : 0 < K₁) (hK₂ : 0 < K₂) (hK₃ : 0 ≤ K₃)
    (hV : ContinuousOn V (Ici a)) (hVd : ∀ s ∈ Ici a, HasDerivWithinAt V (V' s) (Ici s) s)
    (hlow : ∀ s ∈ Ici a, K₁ * ‖x s‖ ^ p ≤ V s) (hup : ∀ s ∈ Ici a, V s ≤ K₂ * ‖x s‖ ^ p)
    (hdec : ∀ s ∈ Ici a, V' s ≤ -K₃ * ‖x s‖ ^ p) {t : ℝ} (ht : a ≤ t) :
    ‖x t‖ ≤ ‖x a‖ * (K₂ / K₁) ^ (1 / p) * Real.exp (-(K₃ / (2 * K₂)) * (t - a)) :=
  (powerLyapunov_exp_decay hp hK₁ hK₂ hK₃ hV hVd hlow hup hdec ht).2.trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg
      (div_le_div_of_nonneg_left hK₃ (mul_pos hp hK₂) (mul_le_mul_of_nonneg_right hp2 hK₂.le)))
      (sub_nonneg.mpr ht))) (by positivity))

end ExitSignComparison

/-! ### 4. Explicit `2 × 2` Hurwitz Quadratic Lyapunov Matrix -/

section PlanarHurwitzLyapunov

/-- Explicit symmetric quadratic Lyapunov matrix for `M : Matrix (Fin 2) (Fin 2) ℝ`:
`Q(M) = (det M) • 1 + (M - (tr M) • 1)ᵀ * (M - (tr M) • 1)`. -/
def planarHurwitzLyapunov (M : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  M.det • (1 : Matrix (Fin 2) (Fin 2) ℝ) + (M - M.trace • 1)ᵀ * (M - M.trace • 1)

theorem planarHurwitzLyapunov_def (M : Matrix (Fin 2) (Fin 2) ℝ) :
    planarHurwitzLyapunov M = M.det • 1 + (M - M.trace • 1)ᵀ * (M - M.trace • 1) := rfl

@[simp, grind =] theorem planarHurwitzLyapunov_zero : planarHurwitzLyapunov 0 = 0 := by
  simp [planarHurwitzLyapunov_def]

@[simp, grind =] theorem planarHurwitzLyapunov_transpose (M : Matrix (Fin 2) (Fin 2) ℝ) :
    (planarHurwitzLyapunov M)ᵀ = planarHurwitzLyapunov M := by
  simp [planarHurwitzLyapunov_def, Matrix.transpose_add, Matrix.transpose_smul,
    Matrix.transpose_mul]

/-- Exact Frobenius-norm-squared trace formula for a `2 × 2` real matrix. -/
theorem trace_transpose_mul_self_finTwo (M : Matrix (Fin 2) (Fin 2) ℝ) :
    (Mᵀ * M).trace = M 0 0 ^ 2 + M 0 1 ^ 2 + M 1 0 ^ 2 + M 1 1 ^ 2 := by
  simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]; ring

/-- The Frobenius norm squared of `M - M.trace • 1` equals that of `M`. -/
theorem trace_sub_trace_mul_self_finTwo (M : Matrix (Fin 2) (Fin 2) ℝ) :
    ((M - M.trace • (1 : Matrix (Fin 2) (Fin 2) ℝ))ᵀ * (M - M.trace • 1)).trace =
      (Mᵀ * M).trace := by
  simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]; ring

/-- **Exact `2 × 2` algebraic Lyapunov identity**:
`Q(M) * M + Mᵀ * Q(M) = (2 * M.trace * M.det) • 1`. -/
theorem planarHurwitzLyapunov_mul_add_transpose_mul (M : Matrix (Fin 2) (Fin 2) ℝ) :
    planarHurwitzLyapunov M * M + Mᵀ * planarHurwitzLyapunov M =
      (2 * M.trace * M.det) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [planarHurwitzLyapunov_def, Matrix.det_fin_two, Matrix.trace_fin_two,
      Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- Shifted algebraic Lyapunov identity for `Mσ = M + σ • 1`. -/
theorem planarHurwitzLyapunov_shifted_mul_add_transpose_mul (M : Matrix (Fin 2) (Fin 2) ℝ) (σ : ℝ) :
    let Mσ := M + σ • (1 : Matrix (Fin 2) (Fin 2) ℝ)
    planarHurwitzLyapunov Mσ * M + Mᵀ * planarHurwitzLyapunov Mσ =
      (2 * Mσ.trace * Mσ.det) • (1 : Matrix (Fin 2) (Fin 2) ℝ) -
        (2 * σ) • planarHurwitzLyapunov Mσ := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [planarHurwitzLyapunov_def, Matrix.det_fin_two, Matrix.trace_fin_two,
      Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- Exact sum-of-squares expansion of `y ⬝ᵥ (planarHurwitzLyapunov M *ᵥ y)`. -/
theorem planarHurwitzLyapunov_quadForm_eq (M : Matrix (Fin 2) (Fin 2) ℝ) (y : Fin 2 → ℝ) :
    y ⬝ᵥ (planarHurwitzLyapunov M *ᵥ y) = M.det * (y 0 ^ 2 + y 1 ^ 2) +
      (-M 1 1 * y 0 + M 0 1 * y 1) ^ 2 + (M 1 0 * y 0 - M 0 0 * y 1) ^ 2 := by
  simp [planarHurwitzLyapunov_def, dotProduct, mulVec, Matrix.det_fin_two, Matrix.trace_fin_two,
    Matrix.mul_apply, Fin.sum_univ_two]; ring

/-- Coercivity lower bound `M.det * (y 0 ^ 2 + y 1 ^ 2) ≤ y ⬝ᵥ (Q(M) *ᵥ y)`. -/
theorem planarHurwitzLyapunov_quadForm_lower (M : Matrix (Fin 2) (Fin 2) ℝ) (y : Fin 2 → ℝ) :
    M.det * (y 0 ^ 2 + y 1 ^ 2) ≤ y ⬝ᵥ (planarHurwitzLyapunov M *ᵥ y) := by
  rw [planarHurwitzLyapunov_quadForm_eq]
  nlinarith [sq_nonneg (-M 1 1 * y 0 + M 0 1 * y 1), sq_nonneg (M 1 0 * y 0 - M 0 0 * y 1)]

/-- Explicit Frobenius upper bound. -/
theorem planarHurwitzLyapunov_quadForm_upper (M : Matrix (Fin 2) (Fin 2) ℝ) (y : Fin 2 → ℝ) :
    y ⬝ᵥ (planarHurwitzLyapunov M *ᵥ y) ≤ (M.det + (Mᵀ * M).trace) * (y 0 ^ 2 + y 1 ^ 2) := by
  rw [planarHurwitzLyapunov_quadForm_eq, trace_transpose_mul_self_finTwo]
  nlinarith [sq_nonneg (M 0 1 * y 0 + M 1 1 * y 1), sq_nonneg (M 0 0 * y 0 + M 1 0 * y 1)]

/-- Strict positive definiteness of `ODE.planarHurwitzLyapunov M` when `0 < M.det`. -/
theorem planarHurwitzLyapunov_quadForm_pos {M : Matrix (Fin 2) (Fin 2) ℝ} (hdet : 0 < M.det)
    {y : Fin 2 → ℝ} (hy : y ≠ 0) : 0 < y ⬝ᵥ (planarHurwitzLyapunov M *ᵥ y) := by
  have hsum : 0 < y 0 ^ 2 + y 1 ^ 2 := by
    by_contra hle; push Not at hle
    exact hy (by ext i; fin_cases i <;>
      [exact (by nlinarith [sq_nonneg (y 0), sq_nonneg (y 1)] : y 0 = 0);
       exact (by nlinarith [sq_nonneg (y 0), sq_nonneg (y 1)] : y 1 = 0)])
  exact (mul_pos hdet hsum).trans_le (planarHurwitzLyapunov_quadForm_lower M y)

private lemma bilinear_lyapunov_form_finTwo (Q M : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ) :
    (M *ᵥ v) ⬝ᵥ (Q *ᵥ v) + v ⬝ᵥ (Q *ᵥ (M *ᵥ v)) = v ⬝ᵥ ((Q * M + Mᵀ * Q) *ᵥ v) := by
  simp [dotProduct, mulVec, Matrix.mul_apply, Fin.sum_univ_two]; ring

/-- Right-hand derivative of the planar quadratic form `r ↦ y r ⬝ᵥ (Q *ᵥ y r)`. -/
theorem hasDerivWithinAt_dotProduct_mulVec_finTwo (Q : Matrix (Fin 2) (Fin 2) ℝ)
    {y : ℝ → Fin 2 → ℝ} {v : Fin 2 → ℝ} {t : ℝ} (hy : HasDerivWithinAt y v (Ici t) t) :
    HasDerivWithinAt (fun r ↦ y r ⬝ᵥ (Q *ᵥ y r))
      (v ⬝ᵥ (Q *ᵥ y t) + y t ⬝ᵥ (Q *ᵥ v)) (Ici t) t := by
  have hy0 := (hasDerivWithinAt_pi.mp hy) 0; have hy1 := (hasDerivWithinAt_pi.mp hy) 1
  rw [show (fun r ↦ y r ⬝ᵥ (Q *ᵥ y r)) = fun r ↦
      y r 0 * (Q 0 0 * y r 0 + Q 0 1 * y r 1) + y r 1 * (Q 1 0 * y r 0 + Q 1 1 * y r 1) by
    ext r; simp [dotProduct, mulVec, Fin.sum_univ_two]]
  refine ((hy0.mul ((hy0.const_mul (Q 0 0)).add (hy1.const_mul (Q 0 1)))).add
    (hy1.mul ((hy0.const_mul (Q 1 0)).add (hy1.const_mul (Q 1 1))))).congr_deriv ?_
  simp [dotProduct, mulVec, Fin.sum_univ_two]; ring

/-- Right-hand derivative of `V(r) = y r ⬝ᵥ (Q(M) *ᵥ y r)` along `y' = M *ᵥ y`. -/
theorem hasDerivWithinAt_planarHurwitzLyapunov_energy (M : Matrix (Fin 2) (Fin 2) ℝ)
    {y : ℝ → Fin 2 → ℝ} {t : ℝ} (hy : HasDerivWithinAt y (M *ᵥ y t) (Ici t) t) :
    HasDerivWithinAt (fun r ↦ y r ⬝ᵥ (planarHurwitzLyapunov M *ᵥ y r))
      (2 * M.trace * M.det * (y t 0 ^ 2 + y t 1 ^ 2)) (Ici t) t := by
  refine (hasDerivWithinAt_dotProduct_mulVec_finTwo (planarHurwitzLyapunov M) hy).congr_deriv ?_
  rw [bilinear_lyapunov_form_finTwo, planarHurwitzLyapunov_mul_add_transpose_mul]
  simp [dotProduct, mulVec, Fin.sum_univ_two]; ring

private lemma continuousOn_dotProduct_mulVec_finTwo (Q : Matrix (Fin 2) (Fin 2) ℝ)
    {y : ℝ → Fin 2 → ℝ} {s : Set ℝ} (hy : ContinuousOn y s) :
    ContinuousOn (fun r ↦ y r ⬝ᵥ (Q *ᵥ y r)) s := by
  have hy0 := (continuous_apply 0).comp_continuousOn hy
  have hy1 := (continuous_apply 1).comp_continuousOn hy
  rw [show (fun r ↦ y r ⬝ᵥ (Q *ᵥ y r)) = fun r ↦
      y r 0 * (Q 0 0 * y r 0 + Q 0 1 * y r 1) + y r 1 * (Q 1 0 * y r 0 + Q 1 1 * y r 1) by
    ext r; simp [dotProduct, mulVec, Fin.sum_univ_two]]
  fun_prop

private lemma sqrt_decay_of_quadForm_decay {M : Matrix (Fin 2) (Fin 2) ℝ} (hdet : 0 < M.det)
    {y : ℝ → Fin 2 → ℝ} {t₀ t r : ℝ}
    (hVt : y t ⬝ᵥ (planarHurwitzLyapunov M *ᵥ y t) ≤
      y t₀ ⬝ᵥ (planarHurwitzLyapunov M *ᵥ y t₀) * Real.exp (-(2 * r) * (t - t₀))) :
    Real.sqrt (y t 0 ^ 2 + y t 1 ^ 2) ≤ Real.sqrt ((M.det + (Mᵀ * M).trace) / M.det) *
      Real.sqrt (y t₀ 0 ^ 2 + y t₀ 1 ^ 2) * Real.exp (-r * (t - t₀)) := by
  have htrF : 0 ≤ (Mᵀ * M).trace := by rw [trace_transpose_mul_self_finTwo]; positivity
  refine le_of_sq_le_sq ?_ (by positivity)
  have h1 : M.det * (y t 0 ^ 2 + y t 1 ^ 2) ≤ (M.det + (Mᵀ * M).trace) *
      (y t₀ 0 ^ 2 + y t₀ 1 ^ 2) * Real.exp (-(2 * r) * (t - t₀)) :=
    (planarHurwitzLyapunov_quadForm_lower M (y t)).trans (hVt.trans
      (mul_le_mul_of_nonneg_right (planarHurwitzLyapunov_quadForm_upper M (y t₀))
        (Real.exp_pos _).le))
  have hexp : (Real.exp (-r * (t - t₀))) ^ 2 = Real.exp (-(2 * r) * (t - t₀)) := by
    rw [← Real.exp_natCast_mul]; congr 1; ring
  rw [Real.sq_sqrt (by positivity), mul_pow, mul_pow,
    Real.sq_sqrt (div_nonneg (by linarith) hdet.le), Real.sq_sqrt (by positivity), hexp,
    div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hdet]; linarith

/-- **Exponential decay for planar Hurwitz linear systems**: if `M.trace < 0` and `0 < M.det`,
right-differentiable solutions of `y' = M *ᵥ y` on `Ici t₀` decay at rate
`α := (-M.trace) * M.det / (M.det + (Mᵀ * M).trace)`. -/
theorem planarHurwitz_exp_decay {M : Matrix (Fin 2) (Fin 2) ℝ}
    (htr : M.trace < 0) (hdet : 0 < M.det) {y : ℝ → Fin 2 → ℝ} {t₀ : ℝ}
    (hy_cont : ContinuousOn y (Ici t₀))
    (hy_deriv : ∀ s ∈ Ici t₀, HasDerivWithinAt y (M *ᵥ y s) (Ici s) s)
    {t : ℝ} (ht : t₀ ≤ t) :
    let Q := planarHurwitzLyapunov M; let C := M.det + (Mᵀ * M).trace
    let α := (-M.trace) * M.det / C
    y t ⬝ᵥ (Q *ᵥ y t) ≤ y t₀ ⬝ᵥ (Q *ᵥ y t₀) * Real.exp (-(2 * α) * (t - t₀)) ∧
      Real.sqrt (y t 0 ^ 2 + y t 1 ^ 2) ≤ Real.sqrt (C / M.det) *
        Real.sqrt (y t₀ 0 ^ 2 + y t₀ 1 ^ 2) * Real.exp (-α * (t - t₀)) := by
  intro Q C α
  have htrF : 0 ≤ (Mᵀ * M).trace := by rw [trace_transpose_mul_self_finTwo]; positivity
  have hC : 0 < C := by dsimp [C]; linarith
  have hVt : y t ⬝ᵥ (Q *ᵥ y t) ≤ y t₀ ⬝ᵥ (Q *ᵥ y t₀) * Real.exp (-(2 * α) * (t - t₀)) := by
    simpa only [neg_mul] using TauCeti.le_mul_exp_of_hasDerivWithinAt_le_neg_mul
      (continuousOn_dotProduct_mulVec_finTwo Q hy_cont)
      (fun s hs ↦ hasDerivWithinAt_planarHurwitzLyapunov_energy M (hy_deriv s hs))
      (fun s _ ↦ by
        have hup : y s ⬝ᵥ (Q *ᵥ y s) / C ≤ y s 0 ^ 2 + y s 1 ^ 2 :=
          (div_le_iff₀ hC).mpr (by rw [mul_comm]; exact planarHurwitzLyapunov_quadForm_upper M _)
        calc 2 * M.trace * M.det * (y s 0 ^ 2 + y s 1 ^ 2)
          _ ≤ 2 * M.trace * M.det * (y s ⬝ᵥ (Q *ᵥ y s) / C) :=
                mul_le_mul_of_nonpos_left hup (by nlinarith)
          _ = -(2 * α) * (y s ⬝ᵥ (Q *ᵥ y s)) := by dsimp [α]; ring) ht
  exact ⟨hVt, sqrt_decay_of_quadForm_decay hdet hVt⟩

/-- **Shifted Hurwitz exponential decay corollary**: if `Mσ := M + σ • 1` satisfies `Mσ.trace < 0`
and `0 < Mσ.det`, any right-differentiable solution of `y' = M *ᵥ y` decays at rate `σ`. -/
theorem planarHurwitz_shifted_exp_decay {M : Matrix (Fin 2) (Fin 2) ℝ} {σ : ℝ}
    (htr : (M + σ • (1 : Matrix (Fin 2) (Fin 2) ℝ)).trace < 0)
    (hdet : 0 < (M + σ • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det)
    {y : ℝ → Fin 2 → ℝ} {t₀ : ℝ} (hy_cont : ContinuousOn y (Ici t₀))
    (hy_deriv : ∀ s ∈ Ici t₀, HasDerivWithinAt y (M *ᵥ y s) (Ici s) s)
    {t : ℝ} (ht : t₀ ≤ t) :
    let Mσ := M + σ • (1 : Matrix (Fin 2) (Fin 2) ℝ); let Qσ := planarHurwitzLyapunov Mσ
    let Cσ := Mσ.det + (Mσᵀ * Mσ).trace
    y t ⬝ᵥ (Qσ *ᵥ y t) ≤ y t₀ ⬝ᵥ (Qσ *ᵥ y t₀) * Real.exp (-(2 * σ) * (t - t₀)) ∧
      Real.sqrt (y t 0 ^ 2 + y t 1 ^ 2) ≤ Real.sqrt (Cσ / Mσ.det) *
        Real.sqrt (y t₀ 0 ^ 2 + y t₀ 1 ^ 2) * Real.exp (-σ * (t - t₀)) := by
  intro Mσ Qσ Cσ
  have hVd : ∀ s ∈ Ici t₀, HasDerivWithinAt (fun r ↦ y r ⬝ᵥ (Qσ *ᵥ y r))
      (2 * Mσ.trace * Mσ.det * (y s 0 ^ 2 + y s 1 ^ 2) - 2 * σ * (y s ⬝ᵥ (Qσ *ᵥ y s)))
      (Ici s) s := fun s hs ↦ by
    refine (hasDerivWithinAt_dotProduct_mulVec_finTwo Qσ (hy_deriv s hs)).congr_deriv ?_
    rw [bilinear_lyapunov_form_finTwo, show Qσ = planarHurwitzLyapunov Mσ from rfl,
      planarHurwitzLyapunov_shifted_mul_add_transpose_mul M σ, Matrix.sub_mulVec, dotProduct_sub,
      Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, Matrix.smul_mulVec, dotProduct_smul]
    simp only [smul_eq_mul, dotProduct, Fin.sum_univ_two]; ring
  have hVt : y t ⬝ᵥ (Qσ *ᵥ y t) ≤ y t₀ ⬝ᵥ (Qσ *ᵥ y t₀) * Real.exp (-(2 * σ) * (t - t₀)) := by
    simpa only [neg_mul] using TauCeti.le_mul_exp_of_hasDerivWithinAt_le_neg_mul
      (continuousOn_dotProduct_mulVec_finTwo Qσ hy_cont) hVd
      (fun s _ ↦ by
        have hterm : 2 * Mσ.trace * Mσ.det * (y s 0 ^ 2 + y s 1 ^ 2) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (by nlinarith) (by positivity)
        linarith) ht
  exact ⟨hVt, sqrt_decay_of_quadForm_decay hdet hVt⟩

end PlanarHurwitzLyapunov

/-! ### 5. `[Nontrivial]` Active and Sharpness Witnesses -/

section Witnesses

/-- Active witness: `x ↦ x ^ 2` is locally Lipschitz on `ℝ` via the bounded-derivative criterion. -/
theorem isLocallyLipschitzWithin_sq :
    IsLocallyLipschitzWithin (fun x : ℝ ↦ x ^ 2) univ univ := by
  refine isLocallyLipschitzWithin_of_hasFDerivWithinAt_le
    (f' := fun y : ℝ ↦ ContinuousLinearMap.toSpanSingleton ℝ (2 * y)) convex_univ
    (fun y _ ↦ ?_) (fun x _ ↦ ?_)
  · have hd : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * y) y := by simpa using hasDerivAt_pow 2 y
    exact hd.hasFDerivAt.hasFDerivWithinAt
  · refine ⟨1, zero_lt_one, ⟨2 * (|x| + 1), by positivity⟩, fun y hy ↦ ?_⟩
    have hyx : |y - x| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using hy.1
    change ‖ContinuousLinearMap.toSpanSingleton ℝ (2 * y)‖ ≤ 2 * (|x| + 1)
    rw [ContinuousLinearMap.norm_toSpanSingleton, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    linarith [abs_sub_abs_le_abs_sub y x]

/-- Separation witness: `x ↦ x ^ 2` is not globally `LipschitzWith` for any `K : ℝ≥0`. -/
theorem not_lipschitzWith_sq : ∀ K : ℝ≥0, ¬ LipschitzWith K (fun x : ℝ ↦ x ^ 2) := fun K hlip ↦ by
  have h := hlip.dist_le_mul ((K : ℝ) + 1) 0
  simp only [Real.dist_eq, sq, mul_zero, sub_zero] at h
  have hpos : 0 < (K : ℝ) + 1 := by positivity
  rw [abs_of_nonneg (mul_nonneg hpos.le hpos.le), abs_of_nonneg hpos.le] at h; nlinarith

/-- Negative witness: the Heaviside step function fails `ODE.IsLocallyLipschitzWithin` on `univ`. -/
theorem not_isLocallyLipschitzWithin_heaviside :
    ¬ IsLocallyLipschitzWithin (fun x : ℝ ↦ if 0 ≤ x then (1 : ℝ) else 0) univ univ := fun h ↦ by
  have hcont := h.continuousWithinAt ⟨mem_univ 0, mem_univ 0⟩
  rw [continuousWithinAt_univ, Metric.continuousAt_iff] at hcont
  obtain ⟨δ, hδ, hstep⟩ := hcont (1 / 2) (by norm_num)
  have hval := hstep (x := -(δ / 2)) (by
    rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos (half_pos hδ)]; linarith)
  have hneg : ¬ (0 : ℝ) ≤ -(δ / 2) := by linarith
  simp only [le_rfl, hneg, ↓reduceIte, Real.dist_eq] at hval; norm_num at hval

/-- Positive witness: `Set.range (Nat.cast : ℕ → ℝ)` is right-isolated, countable, and null. -/
theorem rightIsolated_nat_countable :
    (∀ t ∈ Set.range (Nat.cast : ℕ → ℝ), ∃ δ > 0,
      Ioo t (t + δ) ∩ Set.range (Nat.cast : ℕ → ℝ) = ∅) ∧
    (Set.range (Nat.cast : ℕ → ℝ)).Countable ∧ volume (Set.range (Nat.cast : ℕ → ℝ)) = 0 := by
  have hiso : ∀ t ∈ Set.range (Nat.cast : ℕ → ℝ), ∃ δ > 0,
      Ioo t (t + δ) ∩ Set.range (Nat.cast : ℕ → ℝ) = ∅ := by
    rintro _ ⟨n, rfl⟩; refine ⟨1, zero_lt_one, ?_⟩
    ext x; simp only [mem_inter_iff, mem_Ioo, mem_range, mem_empty_iff_false, iff_false, not_and,
      not_exists]
    intro hx m hm; rw [← hm] at hx
    have h1 : n < m := Nat.cast_lt.mp hx.1; have h2 : m < n + 1 := by exact_mod_cast hx.2
    omega
  have hcnt := countable_of_forall_exists_Ioo_disjoint hiso
  exact ⟨hiso, hcnt, hcnt.measure_zero volume⟩

/-- Negative witness: `Icc (0 : ℝ) 1` is not right-isolated. -/
theorem not_rightIsolated_Icc_zero_one :
    ¬ ∀ t ∈ Icc (0 : ℝ) 1, ∃ δ > 0, Ioo t (t + δ) ∩ Icc (0 : ℝ) 1 = ∅ := fun h ↦ by
  obtain ⟨δ, hδ, hdisj⟩ := h 0 ⟨le_rfl, zero_le_one⟩
  have hpt : min (δ / 2) (1 / 2) ∈ Ioo (0 : ℝ) (0 + δ) ∩ Icc (0 : ℝ) 1 :=
    ⟨⟨lt_min (by linarith) (by norm_num), by linarith [min_le_left (δ / 2) (1 / 2)]⟩,
     ⟨le_min (by linarith) (by norm_num), (min_le_right _ _).trans (by norm_num)⟩⟩
  rw [hdisj] at hpt; exact hpt

/-- **Quartic (`p = 4`) Marquez exponent counterexample**: `x(t) = exp (-t)`, `V(t) = exp (-4 * t)`,
`K₁ = K₂ = 1`, `K₃ = 4`; sharp rate `1` is tight while naive quadratic rate `2` fails at `t = 1`. -/
theorem powerLyapunov_quartic_counterexample :
    let x : ℝ → ℝ := fun t ↦ Real.exp (-t); let V : ℝ → ℝ := fun t ↦ Real.exp (-4 * t)
    let V' : ℝ → ℝ := fun t ↦ -4 * Real.exp (-4 * t)
    ContinuousOn V (Ici 0) ∧ (∀ s ∈ Ici 0, HasDerivWithinAt V (V' s) (Ici s) s) ∧
    (∀ s ∈ Ici 0, (1 : ℝ) * ‖x s‖ ^ (4 : ℝ) ≤ V s) ∧
    (∀ s ∈ Ici 0, V s ≤ (1 : ℝ) * ‖x s‖ ^ (4 : ℝ)) ∧
    (∀ s ∈ Ici 0, V' s ≤ -(4 : ℝ) * ‖x s‖ ^ (4 : ℝ)) ∧
    ‖x 1‖ = ‖x 0‖ * (1 / 1 : ℝ) ^ (1 / 4 : ℝ) * Real.exp (-((4 : ℝ) / (4 * 1)) * (1 - 0)) ∧
    ¬ (‖x 1‖ ≤ ‖x 0‖ * (1 / 1 : ℝ) ^ (1 / 4 : ℝ) * Real.exp (-((4 : ℝ) / (2 * 1)) * (1 - 0))) := by
  intro x V V'
  have hnorm : ∀ s : ℝ, ‖x s‖ ^ (4 : ℝ) = V s := fun s ↦ by
    dsimp [x, V]; rw [abs_of_pos (Real.exp_pos _), ← Real.exp_mul]; congr 1; ring
  refine ⟨Continuous.continuousOn (by fun_prop), fun s _ ↦ ?_,
    fun s _ ↦ by rw [one_mul, hnorm], fun s _ ↦ by rw [one_mul, hnorm],
    fun s _ ↦ by rw [hnorm], ?_, ?_⟩
  · exact ((((hasDerivAt_id' s).const_mul (-4 : ℝ)).exp).congr_deriv (by ring)).hasDerivWithinAt
  · dsimp [x]; simp only [abs_of_pos (Real.exp_pos _)]; norm_num
  · dsimp [x]; simp only [abs_of_pos (Real.exp_pos _)]; norm_num

/-- Concrete `2 × 2` spiral Hurwitz matrix `[[-1, -10], [10, -1]]` with eigenvalues `-1 ± 10i`. -/
def spiralHurwitzMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦ match i, j with | 0, 0 => -1 | 0, 1 => -10 | 1, 0 => 10 | 1, 1 => -1

theorem spiralHurwitzMatrix_def :
    spiralHurwitzMatrix = Matrix.of (fun i j : Fin 2 ↦
      match i, j with | 0, 0 => -1 | 0, 1 => -10 | 1, 0 => 10 | 1, 1 => -1) := rfl

/-- Active witness: `[[-1, -10], [10, -1]]` has `trace = -2`, `det = 101`, `Q = 202 • 1`, remains
Hurwitz under `σ = 1 / 2`, and admits `y(t) = (exp (-t) cos (10 t), exp (-t) sin (10 t))`. -/
theorem spiralHurwitzMatrix_witness :
    spiralHurwitzMatrix.trace = -2 ∧ spiralHurwitzMatrix.det = 101 ∧
    planarHurwitzLyapunov spiralHurwitzMatrix = (202 : ℝ) • 1 ∧
    (spiralHurwitzMatrix + (1 / 2 : ℝ) • 1).trace < 0 ∧
    0 < (spiralHurwitzMatrix + (1 / 2 : ℝ) • 1).det ∧
    let y : ℝ → Fin 2 → ℝ := fun t i ↦
      match i with | 0 => Real.exp (-t) * Real.cos (10 * t) | 1 => Real.exp (-t) * Real.sin (10 * t)
    ∀ t : ℝ, HasDerivWithinAt y (spiralHurwitzMatrix *ᵥ y t) (Ici t) t := by
  refine ⟨by norm_num [spiralHurwitzMatrix_def, Matrix.trace_fin_two],
    by norm_num [spiralHurwitzMatrix_def, Matrix.det_fin_two],
    by ext i j; fin_cases i <;> fin_cases j <;>
        simp [planarHurwitzLyapunov_def, spiralHurwitzMatrix_def, Matrix.det_fin_two,
          Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Function.swap] <;> norm_num,
    by norm_num [spiralHurwitzMatrix_def, Matrix.trace_fin_two],
    by norm_num [spiralHurwitzMatrix_def, Matrix.det_fin_two], fun t ↦ ?_⟩
  rw [hasDerivWithinAt_pi]; intro i
  have hexp : HasDerivAt (fun r : ℝ ↦ Real.exp (-r)) (-Real.exp (-t)) t := by
    simpa using ((hasDerivAt_id t).neg).exp
  have hcos : HasDerivAt (fun r : ℝ ↦ Real.cos (10 * r)) (-Real.sin (10 * t) * 10) t := by
    have h := (Real.hasDerivAt_cos (10 * t)).comp t ((hasDerivAt_id t).const_mul (10 : ℝ))
    simpa [Function.comp_def] using h.congr_deriv (by ring)
  have hsin : HasDerivAt (fun r : ℝ ↦ Real.sin (10 * r)) (Real.cos (10 * t) * 10) t := by
    have h := (Real.hasDerivAt_sin (10 * t)).comp t ((hasDerivAt_id t).const_mul (10 : ℝ))
    simpa [Function.comp_def] using h.congr_deriv (by ring)
  fin_cases i
  · refine (hexp.mul hcos).hasDerivWithinAt.congr_deriv ?_
    simp [spiralHurwitzMatrix_def, mulVec, dotProduct, Fin.sum_univ_two]; ring
  · refine (hexp.mul hsin).hasDerivWithinAt.congr_deriv ?_
    simp [spiralHurwitzMatrix_def, mulVec, dotProduct, Fin.sum_univ_two]; ring

end Witnesses

end ODE
