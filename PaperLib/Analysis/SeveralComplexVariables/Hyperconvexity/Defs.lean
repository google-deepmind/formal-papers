module

public import PaperLib.Analysis.SeveralComplexVariables.Plurisubharmonic.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import PaperLib.Analysis.SeveralComplexVariables.Plurisubharmonic.MaximumPrinciple

/-!
# Hyperconvex Domains and the Chen–Zheng Log-Hyperconvexity Index

This module develops Stehlé–Diederich–Fornæss hyperconvexity and the Chen–Zheng
log-hyperconvexity index $\alpha_l(\Omega) \in [0, \infty]$ for subsets of complex normed spaces
and finite-dimensional complex Euclidean spaces `EuclideanSpace ℂ (Fin n)`:

1. **Hyperconvex domains and admissible log-hyperconvexity exponents**: defines
   `Complex.IsHyperconvex`, `Complex.IsLogHyperconvexExponent`, and
   `Complex.logHyperconvexityIndex`, proving admissibility of `0`, downward exponent monotonicity
   via collar shrinking, and positivity characterizations of `logHyperconvexityIndex`.
2. **Structural properties and invariance**: establishes hyperconvexity from compact sublevel sets
   of negative plurisubharmonic exhaustions, complex-affine similarity invariance of
   `logHyperconvexityIndex` on arbitrary complex normed spaces, the global boundary-distance
   characterization on nonempty bounded open subsets of `EuclideanSpace ℂ (Fin n)` (`1 ≤ n`) with
   inradius `< 1`, and the implication `0 < logHyperconvexityIndex Ω → IsHyperconvex Ω`.
3. **Benchmark evaluations**: proves `logHyperconvexityIndex (Metric.ball c R) = ⊤` (hence
   `IsHyperconvex (Metric.ball c R)`) and
   `logHyperconvexityIndex (Metric.ball 0 R \ {0}) = 0` on `EuclideanSpace ℂ (Fin n)` (`1 ≤ n`,
   `0 < R`), establishing the punctured-ball vanishing via the Hadamard three-circles maximum
   principle on planar annuli.

## Main declarations

* `Complex.IsHyperconvex`, `Complex.isHyperconvex_def`, `Complex.isHyperconvex_iff`,
  `Complex.IsHyperconvex.isOpen`, `Complex.IsHyperconvex.isBounded`, `Complex.isHyperconvex_empty`:
  Stehlé–Diederich–Fornæss hyperconvexity of bounded open sets via negative `EReal`-valued
  plurisubharmonic exhaustions.
* `Complex.IsLogHyperconvexExponent`, `Complex.isLogHyperconvexExponent_def`,
  `Complex.isLogHyperconvexExponent_iff`, `Complex.IsLogHyperconvexExponent.nonneg`,
  `Complex.isLogHyperconvexExponent_zero`, `Complex.IsLogHyperconvexExponent.mono`:
  admissible Chen–Zheng log-hyperconvexity exponents and downward monotonicity.
* `Complex.logHyperconvexityIndex`, `Complex.logHyperconvexityIndex_def`,
  `Complex.le_logHyperconvexityIndex_of_isLogHyperconvexExponent`,
  `Complex.logHyperconvexityIndex_pos_of_isLogHyperconvexExponent`,
  `Complex.exists_isLogHyperconvexExponent_pos_iff_logHyperconvexityIndex_pos`:
  the Chen–Zheng log-hyperconvexity index $\alpha_l(\Omega) \in [0, \infty]$.
* `Complex.IsPlurisubharmonicOn.isHyperconvex_of_isCompact_sublevel`,
  `Complex.isHyperconvex_of_exists_continuous_psh_exhaustion`,
  `Complex.isLogHyperconvexExponent_affine_image_iff`,
  `Complex.logHyperconvexityIndex_affine_image`,
  `Complex.isLogHyperconvexExponent_iff_global_of_infDist_lt_one`,
  `Complex.isHyperconvex_of_logHyperconvexityIndex_pos`:
  exhaustion criterion, complex-affine similarity invariance, global characterization under
  `infDist · (frontier Ω) < 1`, and hyperconvexity of positive-index domains.
* `Complex.isLogHyperconvexExponent_ball`, `Complex.logHyperconvexityIndex_ball_eq_top`,
  `Complex.isHyperconvex_ball`, `Complex.isLogHyperconvexExponent_punctured_ball_iff`,
  `Complex.logHyperconvexityIndex_punctured_ball_eq_zero`:
  exact evaluations on Euclidean balls (`⊤`) and punctured Euclidean balls (`0`).

## References

* Tianlong Yu, *On the log-hyperconvexity index of pseudoconvex H$\ddot{o}$lder domains in
  $\mathbb{C}^n$*, arXiv:2402.05047 (2025) (source licensed under CC BY 4.0).
-/

public section

open Bornology Filter Metric Set
open scoped ENNReal NNReal Topology

namespace Complex

/-! ### Hyperconvex domains and the Chen–Zheng log-hyperconvexity index -/

section Defs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- A subset `Ω` of a complex normed space `E` is **hyperconvex** (Stehlé–Diederich–Fornæss) if `Ω`
is open and bounded and admits a negative `EReal`-valued plurisubharmonic function `φ` on `Ω` whose
strict sublevel sets `{z ∈ Ω | φ z < c}` are relatively compact in `Ω` for every `c < 0`. -/
def IsHyperconvex (Ω : Set E) : Prop :=
  IsOpen Ω ∧ Bornology.IsBounded Ω ∧ ∃ φ : E → EReal, IsPlurisubharmonicOn φ Ω ∧
    (∀ z ∈ Ω, φ z < 0) ∧
    ∀ c : ℝ, c < 0 → IsCompact (closure {z ∈ Ω | φ z < (c : EReal)}) ∧
      closure {z ∈ Ω | φ z < (c : EReal)} ⊆ Ω

/-- Explicit unfolding of `Complex.IsHyperconvex`. -/
theorem isHyperconvex_def (Ω : Set E) :
    IsHyperconvex Ω = (IsOpen Ω ∧ Bornology.IsBounded Ω ∧
      ∃ φ : E → EReal, IsPlurisubharmonicOn φ Ω ∧ (∀ z ∈ Ω, φ z < 0) ∧
        ∀ c : ℝ, c < 0 → IsCompact (closure {z ∈ Ω | φ z < (c : EReal)}) ∧
          closure {z ∈ Ω | φ z < (c : EReal)} ⊆ Ω) := by
  rw [IsHyperconvex]

/-- Characterization of `Complex.IsHyperconvex`. -/
theorem isHyperconvex_iff {Ω : Set E} :
    IsHyperconvex Ω ↔ IsOpen Ω ∧ Bornology.IsBounded Ω ∧
      ∃ φ : E → EReal, IsPlurisubharmonicOn φ Ω ∧ (∀ z ∈ Ω, φ z < 0) ∧
        ∀ c : ℝ, c < 0 → IsCompact (closure {z ∈ Ω | φ z < (c : EReal)}) ∧
          closure {z ∈ Ω | φ z < (c : EReal)} ⊆ Ω := by
  rw [IsHyperconvex]

/-- Every hyperconvex set is open. -/
theorem IsHyperconvex.isOpen {Ω : Set E} (hΩ : IsHyperconvex Ω) : IsOpen Ω :=
  hΩ.1

/-- Every hyperconvex set is bounded. -/
theorem IsHyperconvex.isBounded {Ω : Set E} (hΩ : IsHyperconvex Ω) : Bornology.IsBounded Ω :=
  hΩ.2.1

/-- The empty set is vacuously hyperconvex. -/
theorem isHyperconvex_empty : IsHyperconvex (∅ : Set E) :=
  ⟨isOpen_empty, isBounded_empty, fun _ ↦ ⊥, isPlurisubharmonicOn_empty _, by simp,
    fun _ _ ↦ by simp⟩

/-- If `Ω ⊆ E` is open and bounded and `φ : E → ℝ` is a negative plurisubharmonic function on `Ω`
whose closed sublevel sets `{z ∈ Ω | φ z ≤ c}` are compact for every `c < 0`, then `Ω` is
hyperconvex. -/
theorem IsPlurisubharmonicOn.isHyperconvex_of_isCompact_sublevel {Ω : Set E} {φ : E → ℝ}
    (hpsh : IsPlurisubharmonicOn (fun z ↦ (φ z : EReal)) Ω) (hΩ : IsOpen Ω)
    (hbdd : Bornology.IsBounded Ω) (hneg : ∀ z ∈ Ω, φ z < 0)
    (hexh : ∀ c : ℝ, c < 0 → IsCompact {z ∈ Ω | φ z ≤ c}) :
    IsHyperconvex Ω := by
  refine ⟨hΩ, hbdd, fun z ↦ (φ z : EReal), hpsh,
    fun z hz ↦ EReal.coe_lt_coe_iff.mpr (hneg z hz), fun c hc ↦ ?_⟩
  have hcpt : IsCompact {z ∈ Ω | φ z ≤ c} := hexh c hc
  have hsub : {z ∈ Ω | (φ z : EReal) < (c : EReal)} ⊆ {z ∈ Ω | φ z ≤ c} :=
    fun _ ⟨hz, hlt⟩ ↦ ⟨hz, (EReal.coe_lt_coe_iff.mp hlt).le⟩
  have hcl : closure {z ∈ Ω | (φ z : EReal) < (c : EReal)} ⊆ {z ∈ Ω | φ z ≤ c} :=
    hcpt.isClosed.closure_subset_iff.mpr hsub
  exact ⟨hcpt.of_isClosed_subset isClosed_closure hcl, hcl.trans fun _ hz ↦ hz.1⟩

/-- If an open bounded subset `Ω ⊆ E` admits a continuous negative real-valued plurisubharmonic
function whose sublevel sets `{z ∈ Ω | φ z ≤ c}` are compact for all `c < 0`, then `Ω` is
hyperconvex. -/
theorem isHyperconvex_of_exists_continuous_psh_exhaustion {Ω : Set E}
    (hΩ : IsOpen Ω) (hbdd : Bornology.IsBounded Ω)
    (hexh : ∃ φ : E → ℝ, ContinuousOn φ Ω ∧ IsPlurisubharmonicOn (fun z ↦ (φ z : EReal)) Ω ∧
      (∀ z ∈ Ω, φ z < 0) ∧ ∀ c : ℝ, c < 0 → IsCompact {z ∈ Ω | φ z ≤ c}) :
    IsHyperconvex Ω := by
  obtain ⟨φ, -, hpsh, hneg, hcpt⟩ := hexh
  exact hpsh.isHyperconvex_of_isCompact_sublevel hΩ hbdd hneg hcpt

/-- A real number `α ≥ 0` is an **admissible log-hyperconvexity exponent** for `Ω ⊆ E`
(Chen–Zheng) if there exist a continuous negative real-valued plurisubharmonic function `φ` on `Ω`,
a collar radius `δ ∈ (0, 1)`, and `C > 0` such that
`-φ z ≤ C * (-Real.log (Metric.infDist z (frontier Ω))) ^ (-α)` whenever `z ∈ Ω` and
`Metric.infDist z (frontier Ω) < δ`. -/
def IsLogHyperconvexExponent (Ω : Set E) (α : ℝ) : Prop :=
  0 ≤ α ∧ ∃ φ : E → ℝ, ContinuousOn φ Ω ∧ IsPlurisubharmonicOn (fun z ↦ (φ z : EReal)) Ω ∧
    (∀ z ∈ Ω, φ z < 0) ∧ ∃ δ ∈ Set.Ioo (0 : ℝ) 1, ∃ C : ℝ, 0 < C ∧
      ∀ z ∈ Ω, Metric.infDist z (frontier Ω) < δ →
        -φ z ≤ C * (-Real.log (Metric.infDist z (frontier Ω))) ^ (-α)

/-- Explicit unfolding of `Complex.IsLogHyperconvexExponent`. -/
theorem isLogHyperconvexExponent_def (Ω : Set E) (α : ℝ) :
    IsLogHyperconvexExponent Ω α = (0 ≤ α ∧
      ∃ φ : E → ℝ, ContinuousOn φ Ω ∧ IsPlurisubharmonicOn (fun z ↦ (φ z : EReal)) Ω ∧
        (∀ z ∈ Ω, φ z < 0) ∧ ∃ δ ∈ Set.Ioo (0 : ℝ) 1, ∃ C : ℝ, 0 < C ∧
          ∀ z ∈ Ω, Metric.infDist z (frontier Ω) < δ →
            -φ z ≤ C * (-Real.log (Metric.infDist z (frontier Ω))) ^ (-α)) := by
  rw [IsLogHyperconvexExponent]

/-- Characterization of `Complex.IsLogHyperconvexExponent`. -/
theorem isLogHyperconvexExponent_iff {Ω : Set E} {α : ℝ} :
    IsLogHyperconvexExponent Ω α ↔ 0 ≤ α ∧
      ∃ φ : E → ℝ, ContinuousOn φ Ω ∧ IsPlurisubharmonicOn (fun z ↦ (φ z : EReal)) Ω ∧
        (∀ z ∈ Ω, φ z < 0) ∧ ∃ δ ∈ Set.Ioo (0 : ℝ) 1, ∃ C : ℝ, 0 < C ∧
          ∀ z ∈ Ω, Metric.infDist z (frontier Ω) < δ →
            -φ z ≤ C * (-Real.log (Metric.infDist z (frontier Ω))) ^ (-α) := by
  rw [IsLogHyperconvexExponent]

/-- Every admissible log-hyperconvexity exponent is nonnegative. -/
theorem IsLogHyperconvexExponent.nonneg {Ω : Set E} {α : ℝ}
    (h : IsLogHyperconvexExponent Ω α) : 0 ≤ α :=
  h.1

/-- Zero is an admissible log-hyperconvexity exponent for every subset `Ω ⊆ E`, witnessed by the
constant negative plurisubharmonic function `φ := -1`, `δ := 1 / 2`, and `C := 1`. -/
theorem isLogHyperconvexExponent_zero (Ω : Set E) : IsLogHyperconvexExponent Ω 0 :=
  ⟨le_rfl, fun _ ↦ -1, continuousOn_const, isPlurisubharmonicOn_coe_const (-1) Ω,
    fun _ _ ↦ by norm_num, 1 / 2, by norm_num, 1, zero_lt_one, fun _ _ _ ↦ by simp⟩

/-- **Downward monotonicity of admissible log-hyperconvexity exponents.** If `0 ≤ α₁ ≤ α₂` and
`α₂` is an admissible log-hyperconvexity exponent for `Ω`, then `α₁` is also admissible for `Ω`. -/
theorem IsLogHyperconvexExponent.mono {Ω : Set E} {α₁ α₂ : ℝ}
    (h : IsLogHyperconvexExponent Ω α₂) (hα₁ : 0 ≤ α₁) (hα : α₁ ≤ α₂) :
    IsLogHyperconvexExponent Ω α₁ := by
  rcases hα₁.eq_or_lt with rfl | hα₁_pos
  · exact isLogHyperconvexExponent_zero Ω
  · obtain ⟨_, φ, hcont, hpsh, hneg, δ₂, ⟨hδ₂0, hδ₂1⟩, C, hC, hcollar⟩ := h
    have hα₂_pos : 0 < α₂ := hα₁_pos.trans_le hα
    let δ₁ : ℝ := min δ₂ (Real.exp (-1)) / 2
    have hδ₁_pos : 0 < δ₁ := half_pos (lt_min hδ₂0 (Real.exp_pos (-1)))
    have hδ₁_lt_δ₂ : δ₁ < δ₂ :=
      (half_lt_self (lt_min hδ₂0 (Real.exp_pos (-1)))).trans_le (min_le_left _ _)
    have hδ₁_lt_exp : δ₁ < Real.exp (-1) :=
      (half_lt_self (lt_min hδ₂0 (Real.exp_pos (-1)))).trans_le (min_le_right _ _)
    refine ⟨hα₁, φ, hcont, hpsh, hneg, δ₁, ⟨hδ₁_pos, hδ₁_lt_δ₂.trans hδ₂1⟩, C, hC,
      fun z hz hd ↦ ?_⟩
    have hbound := hcollar z hz (hd.trans hδ₁_lt_δ₂)
    rcases (infDist_nonneg (x := z) (s := frontier Ω)).eq_or_lt with hd0 | hd_pos
    · rw [← hd0, Real.log_zero, neg_zero, Real.zero_rpow (neg_ne_zero.mpr hα₂_pos.ne'),
        mul_zero] at hbound
      linarith [hneg z hz]
    · have hlog_lt : Real.log (infDist z (frontier Ω)) < -1 := by
        simpa using Real.log_lt_log hd_pos (hd.trans hδ₁_lt_exp)
      have h1_le : 1 ≤ -Real.log (infDist z (frontier Ω)) := by linarith
      exact hbound.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le h1_le (neg_le_neg hα)) hC.le)

/-- The **Chen–Zheng log-hyperconvexity index** $\alpha_l(\Omega) \in [0, \infty]$ of a subset
`Ω ⊆ E`, defined as the supremum in `ℝ≥0∞` of all admissible log-hyperconvexity exponents of `Ω`. -/
noncomputable def logHyperconvexityIndex (Ω : Set E) : ℝ≥0∞ :=
  sSup (ENNReal.ofReal '' {α : ℝ | IsLogHyperconvexExponent Ω α})

/-- Explicit unfolding of `Complex.logHyperconvexityIndex`. -/
theorem logHyperconvexityIndex_def (Ω : Set E) :
    logHyperconvexityIndex Ω = sSup (ENNReal.ofReal '' {α : ℝ | IsLogHyperconvexExponent Ω α}) := by
  rw [logHyperconvexityIndex]

/-- Every admissible log-hyperconvexity exponent `α` bounds `logHyperconvexityIndex Ω` below. -/
theorem le_logHyperconvexityIndex_of_isLogHyperconvexExponent {Ω : Set E} {α : ℝ}
    (h : IsLogHyperconvexExponent Ω α) :
    ENNReal.ofReal α ≤ logHyperconvexityIndex Ω := by
  rw [logHyperconvexityIndex_def]
  exact le_sSup ⟨α, h, rfl⟩

/-- Any strictly positive admissible log-hyperconvexity exponent forces
`0 < logHyperconvexityIndex Ω`. -/
theorem logHyperconvexityIndex_pos_of_isLogHyperconvexExponent {Ω : Set E} {α : ℝ}
    (hα : 0 < α) (h : IsLogHyperconvexExponent Ω α) :
    0 < logHyperconvexityIndex Ω :=
  (ENNReal.ofReal_pos.mpr hα).trans_le (le_logHyperconvexityIndex_of_isLogHyperconvexExponent h)

/-- `0 < logHyperconvexityIndex Ω` if and only if `Ω` admits a strictly positive
log-hyperconvexity exponent `α > 0`. -/
theorem exists_isLogHyperconvexExponent_pos_iff_logHyperconvexityIndex_pos {Ω : Set E} :
    (∃ α > 0, IsLogHyperconvexExponent Ω α) ↔ 0 < logHyperconvexityIndex Ω := by
  constructor
  · rintro ⟨α, hα, h⟩
    exact logHyperconvexityIndex_pos_of_isLogHyperconvexExponent hα h
  · intro hpos
    rw [logHyperconvexityIndex_def, lt_sSup_iff] at hpos
    obtain ⟨_, ⟨α, h, rfl⟩, hpos⟩ := hpos
    exact ⟨α, ENNReal.ofReal_pos.mp hpos, h⟩

end Defs

/-! ### Complex-affine similarity invariance -/

section AffineInvariance

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

private noncomputable def complexAffineHomeomorph {c : ℂ} (hc : c ≠ 0) (z₀ : E) : E ≃ₜ E where
  toFun z := c • z + z₀
  invFun w := c⁻¹ • w + -(c⁻¹ • z₀)
  left_inv z := by
    dsimp only
    rw [smul_add, smul_smul, inv_mul_cancel₀ hc, one_smul, add_neg_cancel_right]
  right_inv w := by
    dsimp only
    rw [smul_add, smul_neg, smul_smul, mul_inv_cancel₀ hc, one_smul, smul_smul,
      mul_inv_cancel₀ hc, one_smul, add_assoc, neg_add_cancel, add_zero]
  continuous_toFun := (continuous_id.const_smul c).add continuous_const
  continuous_invFun := (continuous_id.const_smul c⁻¹).add continuous_const

private lemma infDist_image_complexAffine {c : ℂ} (hc : c ≠ 0) (z₀ : E) (s : Set E) (z : E) :
    infDist (c • z + z₀) ((fun x ↦ c • x + z₀) '' s) = ‖c‖ * infDist z s := by
  have hr : 0 < ‖c‖ := norm_pos_iff.mpr hc
  have hdist : ∀ x y : E, dist (c • x + z₀) (c • y + z₀) = ‖c‖ * dist x y := fun x y ↦ by
    rw [dist_eq_norm, dist_eq_norm, add_sub_add_right_eq_sub, ← smul_sub, norm_smul]
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  · refine le_antisymm ?_ ?_
    · rw [← inv_mul_le_iff₀ hr, le_infDist hs]
      intro y hy
      rw [inv_mul_le_iff₀ hr, ← hdist z y]
      exact infDist_le_dist_of_mem ⟨y, hy, rfl⟩
    · rw [le_infDist (hs.image _)]
      rintro _ ⟨y, hy, rfl⟩
      rw [hdist z y]
      exact mul_le_mul_of_nonneg_left (infDist_le_dist_of_mem hy) hr.le

private lemma IsLogHyperconvexExponent.affine_image {Ω : Set E} {α : ℝ}
    (h : IsLogHyperconvexExponent Ω α) {c : ℂ} (hc : c ≠ 0) (z₀ : E) :
    IsLogHyperconvexExponent ((fun z ↦ c • z + z₀) '' Ω) α := by
  rcases h.nonneg.eq_or_lt with rfl | hα_pos
  · exact isLogHyperconvexExponent_zero _
  · obtain ⟨hα, φ, hcont, hpsh, hneg, δ, ⟨hδ0, _⟩, C, hC, hcollar⟩ := h
    let e := complexAffineHomeomorph hc z₀
    have he_eq : (e : E → E) = fun z ↦ c • z + z₀ := rfl
    have he_fr : frontier ((fun z ↦ c • z + z₀) '' Ω) = (fun z ↦ c • z + z₀) '' frontier Ω := by
      rw [← he_eq, ← e.image_frontier Ω]
    let L : E →L[ℂ] E := c⁻¹ • ContinuousLinearMap.id ℂ E
    let w₀ : E := -(c⁻¹ • z₀)
    have hLw : ∀ w : E, L w + w₀ = e.symm w := fun _ ↦ rfl
    have he_apply : ∀ z : E, e z = c • z + z₀ := fun _ ↦ rfl
    have hpre_eq : {w : E | L w + w₀ ∈ Ω} = (fun z ↦ c • z + z₀) '' Ω := by
      ext w
      simp only [Set.mem_ofPred_eq, hLw, mem_image]
      refine ⟨fun hw ↦ ⟨e.symm w, hw, ?_⟩, fun ⟨z, hz, hzw⟩ ↦ ?_⟩
      · rw [← he_apply]; exact e.apply_symm_apply w
      · rw [← hzw, ← he_apply, e.symm_apply_apply]; exact hz
    let ψ : E → ℝ := fun w ↦ φ (L w + w₀)
    have hψ_cont : ContinuousOn ψ ((fun z ↦ c • z + z₀) '' Ω) :=
      hcont.comp (L.continuous.add continuous_const).continuousOn
        fun w hw ↦ by
          have hw' : w ∈ {w : E | L w + w₀ ∈ Ω} := hpre_eq.symm ▸ hw
          exact hw'
    have hψ_psh : IsPlurisubharmonicOn (fun w ↦ (ψ w : EReal)) ((fun z ↦ c • z + z₀) '' Ω) := by
      rw [← hpre_eq]
      exact hpsh.comp_continuousLinearMap_add_const L w₀
    have hψ_neg : ∀ w ∈ (fun z ↦ c • z + z₀) '' Ω, ψ w < 0 := fun w hw ↦ by
      have hw' : w ∈ {w : E | L w + w₀ ∈ Ω} := hpre_eq.symm ▸ hw
      exact hneg (L w + w₀) hw'
    let r : ℝ := ‖c‖
    have hr : 0 < r := norm_pos_iff.mpr hc
    let δ' : ℝ := min (1 / 2) (min (r * δ) (r * Real.exp (-(2 * |Real.log r| + 2))))
    have hδ'_pos : 0 < δ' :=
      lt_min (by norm_num) (lt_min (mul_pos hr hδ0) (mul_pos hr (Real.exp_pos _)))
    have hδ'_lt1 : δ' < 1 := (min_le_left _ _).trans_lt (by norm_num)
    let C' : ℝ := C * (2 : ℝ) ^ α
    have hC'_pos : 0 < C' := mul_pos hC (Real.rpow_pos_of_pos two_pos α)
    refine ⟨hα, ψ, hψ_cont, hψ_psh, hψ_neg, δ', ⟨hδ'_pos, hδ'_lt1⟩, C', hC'_pos, ?_⟩
    rintro _ ⟨z, hzΩ, rfl⟩ hd'
    have hψ_val : ψ (c • z + z₀) = φ z := by
      change φ (e.symm (e z)) = φ z
      rw [e.symm_apply_apply]
    rw [he_fr, infDist_image_complexAffine hc z₀ (frontier Ω) z] at hd' ⊢
    let d : ℝ := infDist z (frontier Ω)
    have hrd_δ : r * d < r * δ :=
      hd'.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have hd_δ : d < δ := lt_of_mul_lt_mul_left hrd_δ hr.le
    have hbound := hcollar z hzΩ hd_δ
    rcases (infDist_nonneg (x := z) (s := frontier Ω)).eq_or_lt with hd0 | hd_pos
    · rw [← hd0, Real.log_zero, neg_zero, Real.zero_rpow (neg_ne_zero.mpr hα_pos.ne'),
        mul_zero] at hbound
      linarith [hneg z hzΩ]
    · have hrd_exp : r * d < r * Real.exp (-(2 * |Real.log r| + 2)) :=
        hd'.trans_le ((min_le_right _ _).trans (min_le_right _ _))
      have hd_exp : d < Real.exp (-(2 * |Real.log r| + 2)) :=
        lt_of_mul_lt_mul_left hrd_exp hr.le
      have hlog_d_lt : Real.log d < -(2 * |Real.log r| + 2) := by
        simpa using Real.log_lt_log hd_pos hd_exp
      have hlog_mul : Real.log (r * d) = Real.log r + Real.log d :=
        Real.log_mul hr.ne' hd_pos.ne'
      have habs_r : -|Real.log r| ≤ Real.log r ∧ Real.log r ≤ |Real.log r| :=
        abs_le.mp le_rfl
      let B : ℝ := -Real.log (r * d)
      let L_d : ℝ := -Real.log d
      have hB_eq : B = L_d - Real.log r := by dsimp [B, L_d]; rw [hlog_mul]; ring
      have hB_pos : 0 < B := by linarith [abs_nonneg (Real.log r)]
      have hB_half_le : B / 2 ≤ L_d := by linarith [abs_nonneg (Real.log r)]
      have hrpow_le : L_d ^ (-α) ≤ (B / 2) ^ (-α) :=
        Real.rpow_le_rpow_of_nonpos (half_pos hB_pos) hB_half_le (neg_nonpos.mpr hα)
      have hB_div : (B / 2) ^ (-α) = (2 : ℝ) ^ α * B ^ (-α) := by
        rw [Real.rpow_neg (half_pos hB_pos).le, Real.div_rpow hB_pos.le zero_le_two,
          inv_div, div_eq_mul_inv, ← Real.rpow_neg hB_pos.le]
      rw [hψ_val]
      calc
        -φ z ≤ C * L_d ^ (-α) := hbound
        _ ≤ C * (B / 2) ^ (-α) := mul_le_mul_of_nonneg_left hrpow_le hC.le
        _ = C' * B ^ (-α) := by rw [hB_div]; dsimp [C']; ring

/-- Admissibility of a log-hyperconvexity exponent `α` is invariant under every invertible complex
affine similarity `z ↦ c • z + z₀` (`c ≠ 0`). -/
theorem isLogHyperconvexExponent_affine_image_iff (Ω : Set E) {c : ℂ} (hc : c ≠ 0) (z₀ : E)
    {α : ℝ} :
    IsLogHyperconvexExponent ((fun z ↦ c • z + z₀) '' Ω) α ↔ IsLogHyperconvexExponent Ω α := by
  constructor
  · intro h
    have hinv := h.affine_image (inv_ne_zero hc) (-(c⁻¹ • z₀))
    have himg : (fun w ↦ c⁻¹ • w + -(c⁻¹ • z₀)) '' ((fun z ↦ c • z + z₀) '' Ω) = Ω := by
      ext z
      simp only [mem_image]
      constructor
      · rintro ⟨_, ⟨x, hx, rfl⟩, hzx⟩
        have hxeq : c⁻¹ • (c • x + z₀) + -(c⁻¹ • z₀) = x :=
          (complexAffineHomeomorph hc z₀).left_inv x
        rw [hxeq] at hzx
        exact hzx ▸ hx
      · intro hz
        exact ⟨c • z + z₀, ⟨z, hz, rfl⟩, (complexAffineHomeomorph hc z₀).left_inv z⟩
    rwa [himg] at hinv
  · exact fun h ↦ h.affine_image hc z₀

/-- **Complex-affine similarity invariance of `logHyperconvexityIndex`.** For every subset `Ω` of a
complex normed space `E`, `c ∈ ℂ` with `c ≠ 0`, and `z₀ ∈ E`, the affine image
`{c • z + z₀ | z ∈ Ω}` has the same log-hyperconvexity index as `Ω`. -/
theorem logHyperconvexityIndex_affine_image (Ω : Set E) {c : ℂ} (hc : c ≠ 0) (z₀ : E) :
    logHyperconvexityIndex ((fun z ↦ c • z + z₀) '' Ω) = logHyperconvexityIndex Ω := by
  simp only [logHyperconvexityIndex_def, isLogHyperconvexExponent_affine_image_iff Ω hc z₀]

end AffineInvariance

/-! ### Structural properties on `EuclideanSpace ℂ (Fin n)` -/

section EuclideanProperties

private lemma instNontrivialEuclideanSpace {n : ℕ} (hn : 1 ≤ n) :
    Nontrivial (EuclideanSpace ℂ (Fin n)) :=
  ⟨⟨0, EuclideanSpace.single ⟨0, hn⟩ 1, fun h ↦ by
    have h1 := (EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := Fin n)).1 ⟨0, hn⟩
    dsimp only at h1
    rw [← h, norm_zero] at h1
    exact zero_ne_one h1⟩⟩

private lemma nonempty_frontier_of_isBounded {n : ℕ} (hn : 1 ≤ n)
    {Ω : Set (EuclideanSpace ℂ (Fin n))} (hbdd : Bornology.IsBounded Ω) (hne : Ω.Nonempty) :
    (frontier Ω).Nonempty := by
  have : PathConnectedSpace (EuclideanSpace ℂ (Fin n)) := IsTopologicalAddGroup.pathConnectedSpace
  obtain ⟨R, hR⟩ := hbdd.subset_closedBall 0
  let e₀ : EuclideanSpace ℂ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ 1
  have he₀ : ‖e₀‖ = 1 := (EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := Fin n)).1 ⟨0, hn⟩
  have huniv : Ω ≠ univ := fun h ↦ by
    let p : EuclideanSpace ℂ (Fin n) := (max R 0 + 1 : ℝ) • e₀
    have hp : p ∈ closedBall (0 : EuclideanSpace ℂ (Fin n)) R := hR (h ▸ mem_univ p)
    rw [mem_closedBall_zero_iff] at hp
    have hp_norm : ‖p‖ = max R 0 + 1 := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), he₀, mul_one]
    linarith [le_max_left R 0]
  exact nonempty_frontier_iff.mpr ⟨hne, huniv⟩

private lemma infDist_pos_of_mem_of_nonempty_frontier {X : Type*} [MetricSpace X] {Ω : Set X}
    (hΩ : IsOpen Ω) (hfr : (frontier Ω).Nonempty) {z : X} (hz : z ∈ Ω) :
    0 < infDist z (frontier Ω) := by
  refine (isClosed_frontier.notMem_iff_infDist_pos hfr).mp fun hz_fr ↦ ?_
  rw [hΩ.frontier_eq] at hz_fr
  exact hz_fr.2 hz

private lemma isCompact_setOf_mem_and_le_infDist_frontier {n : ℕ}
    {Ω : Set (EuclideanSpace ℂ (Fin n))} (hΩ : IsOpen Ω) (hbdd : Bornology.IsBounded Ω)
    {r : ℝ} (hr : 0 < r) :
    IsCompact {z ∈ Ω | r ≤ infDist z (frontier Ω)} := by
  have heq : {z ∈ Ω | r ≤ infDist z (frontier Ω)} =
      closure Ω ∩ {z | r ≤ infDist z (frontier Ω)} := by
    ext z
    simp only [Set.mem_ofPred_eq, mem_inter_iff]
    refine ⟨fun ⟨hz, hle⟩ ↦ ⟨subset_closure hz, hle⟩, fun ⟨hz_cl, hle⟩ ↦ ⟨?_, hle⟩⟩
    rw [closure_eq_interior_union_frontier, hΩ.interior_eq] at hz_cl
    rcases hz_cl with hz | hz_fr
    · exact hz
    · linarith [infDist_zero_of_mem hz_fr]
  rw [heq]
  exact (Metric.isCompact_of_isClosed_isBounded isClosed_closure hbdd.closure).inter_right
    (isClosed_Ici.preimage (continuous_infDist_pt (frontier Ω)))

/-- **Global boundary-distance characterization when `infDist · (frontier Ω) < 1`.** On a nonempty
bounded open set `Ω ⊆ EuclideanSpace ℂ (Fin n)` (`1 ≤ n`) satisfying
`Metric.infDist z (frontier Ω) < 1` for all `z ∈ Ω`, `α` is an admissible log-hyperconvexity
exponent if and only if `0 ≤ α` and the logarithmic upper bound holds globally on all of `Ω`. -/
theorem isLogHyperconvexExponent_iff_global_of_infDist_lt_one {n : ℕ} (hn : 1 ≤ n)
    {Ω : Set (EuclideanSpace ℂ (Fin n))} (hΩ : IsOpen Ω) (hbdd : Bornology.IsBounded Ω)
    (hne : Ω.Nonempty) (hd1 : ∀ z ∈ Ω, Metric.infDist z (frontier Ω) < 1) {α : ℝ} :
    IsLogHyperconvexExponent Ω α ↔
      0 ≤ α ∧ ∃ φ : EuclideanSpace ℂ (Fin n) → ℝ, ContinuousOn φ Ω ∧
        IsPlurisubharmonicOn (fun z ↦ (φ z : EReal)) Ω ∧ (∀ z ∈ Ω, φ z < 0) ∧
        ∃ C : ℝ, 0 < C ∧
          ∀ z ∈ Ω, -φ z ≤ C * (-Real.log (Metric.infDist z (frontier Ω))) ^ (-α) := by
  constructor
  · rintro ⟨hα, φ, hcont, hpsh, hneg, δ, ⟨hδ0, hδ1⟩, C, hC, hcollar⟩
    have hfr_ne : (frontier Ω).Nonempty := nonempty_frontier_of_isBounded hn hbdd hne
    let K : Set (EuclideanSpace ℂ (Fin n)) := {z ∈ Ω | δ ≤ infDist z (frontier Ω)}
    have hK_cpt : IsCompact K := isCompact_setOf_mem_and_le_infDist_frontier hΩ hbdd hδ0
    obtain ⟨B, hB⟩ := hK_cpt.exists_bound_of_continuousOn (hcont.neg.mono fun _ hz ↦ hz.1)
    let M : ℝ := max B 1
    let C' : ℝ := max C (M * (-Real.log δ) ^ α)
    have hC'_pos : 0 < C' := hC.trans_le (le_max_left _ _)
    refine ⟨hα, φ, hcont, hpsh, hneg, C', hC'_pos, fun z hz ↦ ?_⟩
    have hd_pos : 0 < infDist z (frontier Ω) :=
      infDist_pos_of_mem_of_nonempty_frontier hΩ hfr_ne hz
    have hlog_pos : 0 < -Real.log (infDist z (frontier Ω)) :=
      neg_pos.mpr (Real.log_neg hd_pos (hd1 z hz))
    by_cases hlt : infDist z (frontier Ω) < δ
    · exact (hcollar z hz hlt).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (Real.rpow_pos_of_pos hlog_pos (-α)).le)
    · have hge : δ ≤ infDist z (frontier Ω) := le_of_not_gt hlt
      have hzK : z ∈ K := ⟨hz, hge⟩
      have hφ_le_M : -φ z ≤ M :=
        (le_abs_self (-φ z)).trans ((hB z hzK).trans (le_max_left B 1))
      have hlog_δ_pos : 0 < -Real.log δ := neg_pos.mpr (Real.log_neg hδ0 hδ1)
      have hlog_le : -Real.log (infDist z (frontier Ω)) ≤ -Real.log δ :=
        neg_le_neg (Real.log_le_log hδ0 hge)
      have hrpow_le : (-Real.log δ) ^ (-α) ≤ (-Real.log (infDist z (frontier Ω))) ^ (-α) :=
        Real.rpow_le_rpow_of_nonpos hlog_pos hlog_le (neg_nonpos.mpr hα)
      have hcancel : M * (-Real.log δ) ^ α * (-Real.log δ) ^ (-α) = M := by
        rw [mul_assoc, ← Real.rpow_add hlog_δ_pos, add_neg_cancel, Real.rpow_zero, mul_one]
      calc
        -φ z ≤ M := hφ_le_M
        _ = (M * (-Real.log δ) ^ α) * (-Real.log δ) ^ (-α) := hcancel.symm
        _ ≤ C' * (-Real.log δ) ^ (-α) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_pos_of_pos hlog_δ_pos (-α)).le
        _ ≤ C' * (-Real.log (infDist z (frontier Ω))) ^ (-α) :=
            mul_le_mul_of_nonneg_left hrpow_le hC'_pos.le
  · rintro ⟨hα, φ, hcont, hpsh, hneg, C, hC, hglobal⟩
    exact ⟨hα, φ, hcont, hpsh, hneg, 1 / 2, by norm_num, C, hC, fun z hz _ ↦ hglobal z hz⟩

/-- **Positivity of the log-hyperconvexity index implies hyperconvexity.** Every nonempty bounded
open set `Ω ⊆ EuclideanSpace ℂ (Fin n)` (`1 ≤ n`) with `0 < logHyperconvexityIndex Ω` is
hyperconvex. -/
theorem isHyperconvex_of_logHyperconvexityIndex_pos {n : ℕ} (hn : 1 ≤ n)
    {Ω : Set (EuclideanSpace ℂ (Fin n))} (hΩ : IsOpen Ω) (hbdd : Bornology.IsBounded Ω)
    (hne : Ω.Nonempty) (hpos : 0 < logHyperconvexityIndex Ω) :
    IsHyperconvex Ω := by
  obtain ⟨α, hα_pos, _, φ, hcont, hpsh, hneg, δ, ⟨hδ0, hδ1⟩, C, hC, hcollar⟩ :=
    exists_isLogHyperconvexExponent_pos_iff_logHyperconvexityIndex_pos.mpr hpos
  have hfr_ne : (frontier Ω).Nonempty := nonempty_frontier_of_isBounded hn hbdd hne
  refine isHyperconvex_of_exists_continuous_psh_exhaustion hΩ hbdd
    ⟨φ, hcont, hpsh, hneg, fun c hc ↦ ?_⟩
  have hmc_pos : 0 < -c := neg_pos.mpr hc
  let q : ℝ := (2 * C / -c) ^ α⁻¹
  have hq_pos : 0 < q := Real.rpow_pos_of_pos (div_pos (mul_pos two_pos hC) hmc_pos) α⁻¹
  let r_c : ℝ := min (δ / 2) (Real.exp (-(q + 1)))
  have hr_pos : 0 < r_c := lt_min (half_pos hδ0) (Real.exp_pos _)
  have hr_lt_δ : r_c < δ := (min_le_left _ _).trans_lt (half_lt_self hδ0)
  have hr_lt1 : r_c < 1 := hr_lt_δ.trans hδ1
  have hlog_rc_pos : 0 < -Real.log r_c := neg_pos.mpr (Real.log_neg hr_pos hr_lt1)
  have hq_lt_log : q < -Real.log r_c := by
    have hle : Real.log r_c ≤ -(q + 1) := by
      simpa using Real.log_le_log hr_pos (min_le_right (δ / 2) (Real.exp (-(q + 1))))
    linarith
  have hq_rpow : 2 * C / -c < (-Real.log r_c) ^ α := by
    have hlt := Real.rpow_lt_rpow hq_pos.le hq_lt_log hα_pos
    have hq_eq : q ^ α = 2 * C / -c := by
      dsimp [q]
      rw [← Real.rpow_mul (div_pos (mul_pos two_pos hC) hmc_pos).le,
        inv_mul_cancel₀ hα_pos.ne', Real.rpow_one]
    rwa [hq_eq] at hlt
  have hrc_bound : C * (-Real.log r_c) ^ (-α) < -c := by
    rw [Real.rpow_neg hlog_rc_pos.le, ← div_eq_mul_inv,
      div_lt_iff₀ (Real.rpow_pos_of_pos hlog_rc_pos α)]
    have hmul := (div_lt_iff₀ hmc_pos).mp hq_rpow
    linarith
  have hsub_K : {z ∈ Ω | φ z ≤ c} ⊆ {z ∈ Ω | r_c ≤ infDist z (frontier Ω)} := by
    rintro z ⟨hzΩ, hφz⟩
    refine ⟨hzΩ, ?_⟩
    by_contra! hd_lt
    have hd_pos : 0 < infDist z (frontier Ω) :=
      infDist_pos_of_mem_of_nonempty_frontier hΩ hfr_ne hzΩ
    have hbound := hcollar z hzΩ (hd_lt.trans hr_lt_δ)
    have hlog_le : -Real.log r_c ≤ -Real.log (infDist z (frontier Ω)) :=
      neg_le_neg (Real.log_le_log hd_pos hd_lt.le)
    have hrpow_le : (-Real.log (infDist z (frontier Ω))) ^ (-α) ≤ (-Real.log r_c) ^ (-α) :=
      Real.rpow_le_rpow_of_nonpos hlog_rc_pos hlog_le (neg_nonpos.mpr hα_pos.le)
    have hle_rc : -φ z ≤ C * (-Real.log r_c) ^ (-α) :=
      hbound.trans (mul_le_mul_of_nonneg_left hrpow_le hC.le)
    linarith
  have hK_cpt : IsCompact {z ∈ Ω | r_c ≤ infDist z (frontier Ω)} :=
    isCompact_setOf_mem_and_le_infDist_frontier hΩ hbdd hr_pos
  have hclosed : IsClosed {z ∈ Ω | φ z ≤ c} := by
    refine closure_subset_iff_isClosed.mp fun z hz_cl ↦ ?_
    have hzK : z ∈ {z ∈ Ω | r_c ≤ infDist z (frontier Ω)} :=
      hK_cpt.isClosed.closure_subset_iff.mpr hsub_K hz_cl
    have hne_nhds : (𝓝[{z ∈ Ω | φ z ≤ c}] z).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hz_cl
    exact ⟨hzK.1, le_of_tendsto
      ((hcont.continuousAt (hΩ.mem_nhds hzK.1)).tendsto.mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun _ (hw : _ ∈ {z ∈ Ω | φ z ≤ c}) ↦ hw.2)⟩
  exact hK_cpt.of_isClosed_subset hclosed hsub_K

end EuclideanProperties

/-! ### Benchmark evaluations on Euclidean balls and punctured balls -/

section Benchmarks

private lemma infDist_sphere_of_norm_sub_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] {c q : E} {R : ℝ} (hR : 0 < R) (hq : ‖q - c‖ ≤ R) :
    infDist q (sphere c R) = R - ‖q - c‖ := by
  have hne : (sphere c R).Nonempty := by
    obtain ⟨u, hu⟩ := exists_ne (0 : E)
    refine ⟨c + (R / ‖u‖) • u, ?_⟩
    simp [norm_smul, div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hu), hR.le]
  refine le_antisymm ?_ ?_
  · by_cases hqc : q = c
    · subst hqc
      obtain ⟨x, hx⟩ := hne
      have hle := infDist_le_dist_of_mem (x := q) hx
      rw [mem_sphere, dist_comm] at hx
      simpa [hx] using hle
    · have hnorm_pos : 0 < ‖q - c‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hqc)
      let x : E := c + (R / ‖q - c‖) • (q - c)
      have hx : x ∈ sphere c R := by
        simp [x, norm_smul, div_mul_cancel₀ _ hnorm_pos.ne', hR.le]
      have hdist : dist q x = R - ‖q - c‖ := by
        have hsub : q - x = (1 - R / ‖q - c‖) • (q - c) := by
          dsimp only [x]; rw [sub_smul, one_smul]; abel
        rw [dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs]
        have hle1 : 1 - R / ‖q - c‖ ≤ 0 := by rw [sub_nonpos, one_le_div hnorm_pos]; exact hq
        rw [abs_of_nonpos hle1, neg_sub, sub_mul, div_mul_cancel₀ _ hnorm_pos.ne', one_mul]
      exact (infDist_le_dist_of_mem hx).trans_eq hdist
  · rw [le_infDist hne]
    intro x hx
    rw [mem_sphere, dist_eq_norm] at hx
    have htri : ‖x - c‖ ≤ ‖x - q‖ + ‖q - c‖ := by
      simpa [sub_add_sub_cancel] using norm_add_le (x - q) (q - c)
    rw [dist_comm, dist_eq_norm]
    linarith

private lemma isPlurisubharmonicOn_norm_sub_sq_sub_const {n : ℕ}
    (c : EuclideanSpace ℂ (Fin n)) (a : ℝ) (U : Set (EuclideanSpace ℂ (Fin n))) :
    IsPlurisubharmonicOn (fun z ↦ ((‖z - c‖ ^ 2 - a : ℝ) : EReal)) U := by
  have hsum_psh : ∀ s : Finset (Fin n),
      IsPlurisubharmonicOn (fun z : EuclideanSpace ℂ (Fin n) ↦
        ((∑ j ∈ s, ‖(z - c).ofLp j‖ ^ 2 : ℝ) : EReal)) univ := by
    intro s
    induction s using Finset.cons_induction with
    | empty =>
      simpa using isPlurisubharmonicOn_coe_const 0 (univ : Set (EuclideanSpace ℂ (Fin n)))
    | cons j s hj ih =>
      let proj_j : EuclideanSpace ℂ (Fin n) →L[ℂ] ℂ := EuclideanSpace.proj j
      have hj_diff : DifferentiableOn ℂ
          (fun z : EuclideanSpace ℂ (Fin n) ↦ proj_j z - c.ofLp j) univ :=
        proj_j.differentiableOn.sub (differentiableOn_const (c.ofLp j))
      have hj_psh : IsPlurisubharmonicOn (fun z : EuclideanSpace ℂ (Fin n) ↦
          ((‖(z - c).ofLp j‖ ^ 2 : ℝ) : EReal)) univ :=
        (isPlurisubharmonicOn_norm_rpow isOpen_univ hj_diff two_pos).congr fun z _ ↦ by
          dsimp only [proj_j]
          simp
      exact (hj_psh.add ih).congr fun z _ ↦ by
        rw [Pi.add_apply, Finset.sum_cons, EReal.coe_add]
  have hnorm_psh : IsPlurisubharmonicOn
      (fun z : EuclideanSpace ℂ (Fin n) ↦ ((‖z - c‖ ^ 2 : ℝ) : EReal)) univ :=
    (hsum_psh Finset.univ).congr fun z _ ↦ by rw [EuclideanSpace.norm_sq_eq]
  exact ((hnorm_psh.add (isPlurisubharmonicOn_coe_const (-a) univ)).congr fun z _ ↦ by
    rw [Pi.add_apply, ← EReal.coe_add, ← sub_eq_add_neg]).mono (subset_univ U)

private lemma le_pow_mul_neg_log_rpow_neg {d α : ℝ} (hd0 : 0 < d) (hd1 : d < 1) (hα : 0 < α) :
    d ≤ ((⌊α⌋₊ + 1 : ℕ) : ℝ) ^ (⌊α⌋₊ + 1) * (-Real.log d) ^ (-α) := by
  let k : ℕ := ⌊α⌋₊ + 1
  have hk_pos : (0 : ℝ) < k := by positivity
  have hk_ge1 : (1 : ℝ) ≤ k := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le ⌊α⌋₊)
  have hα_le_k : α ≤ k := by
    dsimp [k]
    push_cast
    exact (Nat.lt_floor_add_one α).le
  let t : ℝ := -Real.log d
  have ht_pos : 0 < t := neg_pos.mpr (Real.log_neg hd0 hd1)
  have hpow_exp : t ^ k ≤ (k : ℝ) ^ k * Real.exp t := by
    have h1 : t / k ≤ Real.exp (t / k) :=
      (lt_add_one (t / k)).le.trans (Real.add_one_le_exp (t / k))
    have h2 : (t / k) ^ k ≤ Real.exp t := by
      calc
        (t / k) ^ k ≤ (Real.exp (t / k)) ^ k := pow_le_pow_left₀ (by positivity) h1 k
        _ = Real.exp (k * (t / k)) := (Real.exp_natCast_mul k (t / k)).symm
        _ = Real.exp t := by rw [mul_div_cancel₀ t hk_pos.ne']
    rwa [div_pow, div_le_iff₀ (pow_pos hk_pos k), mul_comm] at h2
  have ht_rpow : t ^ α ≤ (k : ℝ) ^ k * d⁻¹ := by
    have hexp_eq : Real.exp t = d⁻¹ := by
      dsimp [t]; rw [Real.exp_neg, Real.exp_log hd0]
    rw [← hexp_eq]
    rcases le_total t 1 with ht1 | ht1
    · calc
        t ^ α ≤ 1 := Real.rpow_le_one ht_pos.le ht1 hα.le
        _ ≤ (k : ℝ) ^ k * Real.exp t := by
          have h1 : (1 : ℝ) ≤ (k : ℝ) ^ k := one_le_pow₀ hk_ge1
          have h2 : (1 : ℝ) ≤ Real.exp t := Real.one_le_exp ht_pos.le
          nlinarith
    · calc
        t ^ α ≤ t ^ (k : ℝ) := Real.rpow_le_rpow_of_exponent_le ht1 hα_le_k
        _ = t ^ k := Real.rpow_natCast t k
        _ ≤ (k : ℝ) ^ k * Real.exp t := hpow_exp
  have hd_mul : d * t ^ α ≤ (k : ℝ) ^ k := by
    calc
      d * t ^ α ≤ d * ((k : ℝ) ^ k * d⁻¹) := mul_le_mul_of_nonneg_left ht_rpow hd0.le
      _ = (k : ℝ) ^ k := by rw [mul_comm ((k : ℝ) ^ k), ← mul_assoc, mul_inv_cancel₀ hd0.ne',
          one_mul]
  have hmul := mul_le_mul_of_nonneg_right hd_mul (Real.rpow_pos_of_pos ht_pos (-α)).le
  rwa [mul_assoc, ← Real.rpow_add ht_pos, add_neg_cancel, Real.rpow_zero, mul_one] at hmul

/-- **Every `α ≥ 0` is an admissible log-hyperconvexity exponent on a Euclidean ball.** For
`1 ≤ n`, `c : EuclideanSpace ℂ (Fin n)`, and `0 < R`, the smooth exhaustion
`φ z = ‖z - c‖ ^ 2 - R ^ 2` witnesses `IsLogHyperconvexExponent (Metric.ball c R) α` for all
`α ≥ 0`. -/
theorem isLogHyperconvexExponent_ball {n : ℕ} (hn : 1 ≤ n) (c : EuclideanSpace ℂ (Fin n))
    {R : ℝ} (hR : 0 < R) {α : ℝ} (hα : 0 ≤ α) :
    IsLogHyperconvexExponent (Metric.ball c R) α := by
  rcases hα.eq_or_lt with rfl | hα_pos
  · exact isLogHyperconvexExponent_zero _
  · have : Nontrivial (EuclideanSpace ℂ (Fin n)) := instNontrivialEuclideanSpace hn
    let φ : EuclideanSpace ℂ (Fin n) → ℝ := fun z ↦ ‖z - c‖ ^ 2 - R ^ 2
    have hcont : ContinuousOn φ (ball c R) :=
      (((continuous_id.sub continuous_const).norm.pow 2).sub continuous_const).continuousOn
    have hpsh : IsPlurisubharmonicOn (fun z ↦ (φ z : EReal)) (ball c R) :=
      isPlurisubharmonicOn_norm_sub_sq_sub_const c (R ^ 2) (ball c R)
    have hneg : ∀ z ∈ ball c R, φ z < 0 := fun z hz ↦ by
      rw [mem_ball, dist_eq_norm] at hz
      dsimp [φ]
      nlinarith [norm_nonneg (z - c)]
    let M : ℝ := ((⌊α⌋₊ + 1 : ℕ) : ℝ) ^ (⌊α⌋₊ + 1)
    have hM_pos : 0 < M := by positivity
    refine ⟨hα, φ, hcont, hpsh, hneg, 1 / 2, by norm_num, 2 * R * M, by positivity,
      fun z hz hd ↦ ?_⟩
    rw [mem_ball, dist_eq_norm] at hz
    have hfr : frontier (ball c R) = sphere c R := frontier_ball c hR.ne'
    have hd_eq : infDist z (frontier (ball c R)) = R - ‖z - c‖ := by
      rw [hfr]; exact infDist_sphere_of_norm_sub_le hR hz.le
    let d : ℝ := infDist z (frontier (ball c R))
    have hd_pos : 0 < d := by dsimp [d]; linarith
    have hd_lt1 : d < 1 := hd.trans (by norm_num)
    have hd_bound : d ≤ M * (-Real.log d) ^ (-α) :=
      le_pow_mul_neg_log_rpow_neg hd_pos hd_lt1 hα_pos
    have hφ_eq : -φ z = (R + ‖z - c‖) * d := by
      dsimp [φ, d]; rw [hd_eq]; ring
    rw [hφ_eq]
    calc
      (R + ‖z - c‖) * d ≤ (2 * R) * d :=
        mul_le_mul_of_nonneg_right (by linarith) hd_pos.le
      _ ≤ (2 * R) * (M * (-Real.log d) ^ (-α)) :=
        mul_le_mul_of_nonneg_left hd_bound (by positivity)
      _ = (2 * R * M) * (-Real.log d) ^ (-α) := by ring

/-- **Euclidean balls have infinite log-hyperconvexity index.** For `1 ≤ n`,
`c : EuclideanSpace ℂ (Fin n)`, and `0 < R`, `logHyperconvexityIndex (Metric.ball c R) = ⊤`. -/
theorem logHyperconvexityIndex_ball_eq_top {n : ℕ} (hn : 1 ≤ n) (c : EuclideanSpace ℂ (Fin n))
    {R : ℝ} (hR : 0 < R) :
    logHyperconvexityIndex (Metric.ball c R) = ⊤ :=
  ENNReal.eq_top_of_forall_nnreal_le fun r ↦ by
    rw [← ENNReal.ofReal_coe_nnreal]
    exact le_logHyperconvexityIndex_of_isLogHyperconvexExponent
      (isLogHyperconvexExponent_ball hn c hR r.coe_nonneg)

/-- Every open Euclidean ball `Metric.ball c R` (`1 ≤ n`, `0 < R`) in
`EuclideanSpace ℂ (Fin n)` is hyperconvex. -/
theorem isHyperconvex_ball {n : ℕ} (hn : 1 ≤ n) (c : EuclideanSpace ℂ (Fin n))
    {R : ℝ} (hR : 0 < R) :
    IsHyperconvex (Metric.ball c R) :=
  isHyperconvex_of_logHyperconvexityIndex_pos hn isOpen_ball isBounded_ball
    ⟨c, mem_ball_self hR⟩
    (by rw [logHyperconvexityIndex_ball_eq_top hn c hR]; exact ENNReal.zero_lt_top)

private lemma frontier_planar_annulus_subset {η R₂ : ℝ} :
    frontier (closedBall (0 : ℂ) R₂ \ ball (0 : ℂ) η) ⊆
      sphere (0 : ℂ) η ∪ sphere (0 : ℂ) R₂ := by
  let A : Set ℂ := closedBall (0 : ℂ) R₂ \ ball (0 : ℂ) η
  have hA_closed : IsClosed A := isClosed_closedBall.sdiff isOpen_ball
  let O : Set ℂ := ball (0 : ℂ) R₂ ∩ (closedBall (0 : ℂ) η)ᶜ
  have hO_open : IsOpen O := isOpen_ball.inter isClosed_closedBall.isOpen_compl
  have hOA : O ⊆ A := fun ζ ⟨h1, h2⟩ ↦
    ⟨ball_subset_closedBall h1, fun hb ↦ h2 (ball_subset_closedBall hb)⟩
  have hO_int : O ⊆ interior A := interior_maximal hOA hO_open
  intro ζ hζ
  rw [hA_closed.frontier_eq] at hζ
  obtain ⟨⟨h_le_R₂, h_not_ball_η⟩, h_not_int⟩ := hζ
  rw [mem_closedBall_zero_iff] at h_le_R₂
  rw [mem_ball_zero_iff, not_lt] at h_not_ball_η
  have h_not_O : ζ ∉ O := fun h ↦ h_not_int (hO_int h)
  simp only [O, mem_inter_iff, mem_ball_zero_iff, mem_compl_iff, mem_closedBall_zero_iff,
    not_le, not_and_or, not_lt] at h_not_O
  rcases h_not_O with hge_R₂ | hle_η
  · exact Or.inr (mem_sphere_zero_iff_norm.mpr (le_antisymm h_le_R₂ hge_R₂))
  · exact Or.inl (mem_sphere_zero_iff_norm.mpr (le_antisymm hle_η h_not_ball_η))

private lemma planar_punctured_disc_le_circle_max {R : ℝ} (hR : 0 < R) {f : ℂ → ℝ}
    (hf_cont : ContinuousOn f (ball (0 : ℂ) R \ {0}))
    (hf_psh : IsPlurisubharmonicOn (fun ζ ↦ (f ζ : EReal)) (ball (0 : ℂ) R \ {0}))
    (hf_neg : ∀ ζ ∈ ball (0 : ℂ) R \ {0}, f ζ < 0)
    {m : ℝ} (hm_pos : 0 < m) (hm_sph : ∀ ζ ∈ sphere (0 : ℂ) (R / 2), f ζ ≤ -m)
    {r : ℝ} (hr0 : 0 < r) (hr_R2 : r < R / 2) :
    f r ≤ -m := by
  let U : Set ℂ := ball (0 : ℂ) R \ {0}
  have hU_open : IsOpen U := isOpen_ball.sdiff isClosed_singleton
  have hlog_psh_U : IsPlurisubharmonicOn (fun ζ : ℂ ↦ (Real.log ‖ζ‖ : EReal)) U :=
    (isPlurisubharmonicOn_log_ofReal_norm hU_open differentiableOn_id).congr fun ζ hζ ↦
      ENNReal.log_ofReal_of_pos (norm_pos_iff.mpr hζ.2)
  have hlog_cont_U : ContinuousOn (fun ζ : ℂ ↦ Real.log ‖ζ‖) U :=
    continuous_norm.continuousOn.log fun ζ hζ ↦ norm_ne_zero_iff.mpr hζ.2
  have h_annulus : ∀ η : ℝ, 0 < η → η < r →
      f r + m * ((Real.log r - Real.log η) / (Real.log (R / 2) - Real.log η)) ≤ 0 := by
    intro η hη0 hηr
    have hη_R2 : η < R / 2 := hηr.trans hr_R2
    have hdenom_pos : 0 < Real.log (R / 2) - Real.log η :=
      sub_pos.mpr (Real.log_lt_log hη0 hη_R2)
    let c_η : ℝ := m / (Real.log (R / 2) - Real.log η)
    have hc_η_pos : 0 < c_η := div_pos hm_pos hdenom_pos
    let u_η : ℂ → ℝ := fun ζ ↦ f ζ + c_η * (Real.log ‖ζ‖ - Real.log η)
    have hu_cont_U : ContinuousOn u_η U :=
      hf_cont.add ((hlog_cont_U.sub continuousOn_const).const_smul c_η)
    have hu_psh_U : IsPlurisubharmonicOn (fun ζ ↦ (u_η ζ : EReal)) U := by
      have hshift : IsPlurisubharmonicOn
          (fun ζ : ℂ ↦ ((Real.log ‖ζ‖ - Real.log η : ℝ) : EReal)) U :=
        (hlog_psh_U.add (isPlurisubharmonicOn_coe_const (-Real.log η) U)).congr fun ζ _ ↦ by
          rw [Pi.add_apply, ← EReal.coe_add, sub_eq_add_neg]
      have hscaled := hshift.const_mul hc_η_pos.le
      exact (hf_psh.add hscaled).congr fun ζ _ ↦ by
        simp [u_η, EReal.coe_add, EReal.coe_mul]
    let A : Set ℂ := closedBall (0 : ℂ) (R / 2) \ ball (0 : ℂ) η
    have hA_cpt : IsCompact A :=
      (isCompact_closedBall 0 (R / 2)).inter_right isOpen_ball.isClosed_compl
    have hrA : (r : ℂ) ∈ A := by
      refine ⟨?_, ?_⟩
      · rw [mem_closedBall_zero_iff, Complex.norm_of_nonneg hr0.le]; exact hr_R2.le
      · rw [mem_ball_zero_iff, Complex.norm_of_nonneg hr0.le, not_lt]; exact hηr.le
    have hAU : A ⊆ U := fun ζ ⟨h1, h2⟩ ↦ by
      rw [mem_closedBall_zero_iff] at h1
      rw [mem_ball_zero_iff, not_lt] at h2
      exact ⟨mem_ball_zero_iff.mpr (h1.trans_lt (half_lt_self hR)),
        mem_singleton_iff.not.mpr (norm_pos_iff.mp (hη0.trans_le h2))⟩
    have hu_usc_A : UpperSemicontinuousOn (fun ζ ↦ (u_η ζ : EReal)) A :=
      ((EReal.continuous_coe_iff.mpr continuous_id).comp_continuousOn
        (hu_cont_U.mono hAU)).upperSemicontinuousOn
    obtain ⟨ζ₀, hζ₀_fr, hζ₀_max⟩ :=
      (hu_psh_U.mono (interior_subset.trans hAU)).exists_mem_frontier_forall_le
        hA_cpt ⟨(r : ℂ), hrA⟩ hu_usc_A
    have hζ₀_le0 : u_η ζ₀ ≤ 0 := by
      rcases frontier_planar_annulus_subset hζ₀_fr with hsph_η | hsph_R2
      · have hnorm : ‖ζ₀‖ = η := mem_sphere_zero_iff_norm.mp hsph_η
        have hζ₀U : ζ₀ ∈ U :=
          ⟨mem_ball_zero_iff.mpr (hnorm.trans_lt (hη_R2.trans (half_lt_self hR))),
            mem_singleton_iff.not.mpr (norm_pos_iff.mp (hnorm ▸ hη0))⟩
        have hlt := hf_neg ζ₀ hζ₀U
        dsimp [u_η]
        rw [hnorm, sub_self, mul_zero, add_zero]
        exact hlt.le
      · have hnorm : ‖ζ₀‖ = R / 2 := mem_sphere_zero_iff_norm.mp hsph_R2
        have hle := hm_sph ζ₀ hsph_R2
        have hval : c_η * (Real.log ‖ζ₀‖ - Real.log η) = m := by
          dsimp [c_η]; rw [hnorm, div_mul_cancel₀ m hdenom_pos.ne']
        dsimp [u_η]
        linarith
    have hr_le : u_η (r : ℂ) ≤ u_η ζ₀ := EReal.coe_le_coe_iff.mp (hζ₀_max (r : ℂ) hrA)
    have hr_val : u_η (r : ℂ) =
        f r + m * ((Real.log r - Real.log η) / (Real.log (R / 2) - Real.log η)) := by
      dsimp [u_η, c_η]
      rw [Complex.norm_of_nonneg hr0.le]
      ring
    linarith
  by_contra! hgt
  let ε : ℝ := f r + m
  have hε_pos : 0 < ε := by dsimp [ε]; linarith
  let D : ℝ := Real.log (R / 2) - Real.log r
  have hD_pos : 0 < D := sub_pos.mpr (Real.log_lt_log hr0 hr_R2)
  let η : ℝ := min (r / 2) (Real.exp (Real.log (R / 2) - (m * D / ε + 1)))
  have hη_pos : 0 < η := lt_min (half_pos hr0) (Real.exp_pos _)
  have hη_lt_r : η < r := (min_le_left _ _).trans_lt (half_lt_self hr0)
  have hlog_η_le : Real.log η ≤ Real.log (R / 2) - (m * D / ε + 1) := by
    simpa using Real.log_le_log hη_pos (min_le_right (r / 2) _)
  let denom : ℝ := Real.log (R / 2) - Real.log η
  have hdenom_gt : m * D / ε < denom := by dsimp [denom]; linarith
  have hdenom_pos : 0 < denom := (div_pos (mul_pos hm_pos hD_pos) hε_pos).trans hdenom_gt
  have hineq := h_annulus η hη_pos hη_lt_r
  have hrew : f r + m * ((Real.log r - Real.log η) / denom) = ε - m * D / denom := by
    have hnum : Real.log r - Real.log η = denom - D := by dsimp [denom, D]; ring
    rw [hnum, sub_div, div_self hdenom_pos.ne']
    dsimp [ε]
    ring
  rw [hrew] at hineq
  have hε_le : ε ≤ m * D / denom := by linarith
  have hmul1 : ε * denom ≤ m * D := (le_div_iff₀ hdenom_pos).mp hε_le
  have hmul2 : m * D < ε * denom := by
    have := (div_lt_iff₀ hε_pos).mp hdenom_gt
    linarith
  linarith

/-- **Zero is the unique admissible log-hyperconvexity exponent of a punctured ball.** For
`1 ≤ n` and `0 < R`, `IsLogHyperconvexExponent (Metric.ball 0 R \ {0}) α ↔ α = 0` in
`EuclideanSpace ℂ (Fin n)`. -/
theorem isLogHyperconvexExponent_punctured_ball_iff {n : ℕ} (hn : 1 ≤ n) {R : ℝ} (hR : 0 < R)
    {α : ℝ} :
    IsLogHyperconvexExponent (Metric.ball (0 : EuclideanSpace ℂ (Fin n)) R \ {0}) α ↔ α = 0 := by
  let Ω : Set (EuclideanSpace ℂ (Fin n)) := ball 0 R \ {0}
  constructor
  · intro h
    rcases h.nonneg.eq_or_lt with rfl | hα_pos
    · rfl
    · exfalso
      obtain ⟨_, φ, hcont, hpsh, hneg, δ, ⟨hδ0, hδ1⟩, C, hC, hcollar⟩ := h
      let e₀ : EuclideanSpace ℂ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ 1
      have he₀_norm : ‖e₀‖ = 1 :=
        (EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := Fin n)).1 ⟨0, hn⟩
      have he₀_ne : e₀ ≠ 0 := fun h0 ↦ by simp [h0] at he₀_norm
      let L : ℂ →L[ℂ] EuclideanSpace ℂ (Fin n) := (ContinuousLinearMap.id ℂ ℂ).smulRight e₀
      let U : Set ℂ := ball (0 : ℂ) R \ {0}
      have hpre : L ⁻¹' Ω = U := by
        ext ζ
        simp only [Ω, U, mem_preimage, L, ContinuousLinearMap.smulRight_apply,
          ContinuousLinearMap.id_apply, Set.mem_sdiff, mem_ball_zero_iff, mem_singleton_iff,
          norm_smul, he₀_norm, mul_one, smul_eq_zero, or_iff_left he₀_ne]
      let f : ℂ → ℝ := fun ζ ↦ φ (L ζ)
      have hf_cont : ContinuousOn f U :=
        hcont.comp L.continuous.continuousOn fun ζ hζ ↦ by rwa [← mem_preimage, hpre]
      have hf_psh : IsPlurisubharmonicOn (fun ζ ↦ (f ζ : EReal)) U := by
        rw [← hpre]; exact hpsh.comp_continuousLinearMap L
      have hf_neg : ∀ ζ ∈ U, f ζ < 0 := fun ζ hζ ↦
        hneg (L ζ) (by rwa [← mem_preimage, hpre])
      have hSU : sphere (0 : ℂ) (R / 2) ⊆ U := fun ζ hζ ↦ by
        have hnorm : ‖ζ‖ = R / 2 := mem_sphere_zero_iff_norm.mp hζ
        exact ⟨mem_ball_zero_iff.mpr (hnorm.trans_lt (half_lt_self hR)),
          mem_singleton_iff.not.mpr (norm_pos_iff.mp (hnorm ▸ half_pos hR))⟩
      have hr2_sph : ((R / 2 : ℝ) : ℂ) ∈ sphere (0 : ℂ) (R / 2) := by
        rw [mem_sphere_zero_iff_norm, Complex.norm_of_nonneg (half_pos hR).le]
      obtain ⟨ζ_max, hζ_max_S, hζ_max⟩ :=
        (isCompact_sphere (0 : ℂ) (R / 2)).exists_isMaxOn ⟨((R / 2 : ℝ) : ℂ), hr2_sph⟩
          (hf_cont.mono hSU)
      let m : ℝ := -f ζ_max
      have hm_pos : 0 < m := neg_pos.mpr (hf_neg ζ_max (hSU hζ_max_S))
      have hm_sph : ∀ ζ ∈ sphere (0 : ℂ) (R / 2), f ζ ≤ -m := fun ζ hζ ↦ by
        simpa [m] using isMaxOn_iff.mp hζ_max ζ hζ
      have hΩ_open : IsOpen Ω := isOpen_ball.sdiff isClosed_singleton
      have h0_fr : (0 : EuclideanSpace ℂ (Fin n)) ∈ frontier Ω := by
        rw [hΩ_open.frontier_eq]
        refine ⟨Metric.mem_closure_iff.mpr fun ε hε ↦ ?_, fun h0 ↦ h0.2 rfl⟩
        let t : ℝ := min (ε / 2) (R / 2)
        have ht_pos : 0 < t := lt_min (half_pos hε) (half_pos hR)
        refine ⟨(t : ℂ) • e₀, ⟨?_, ?_⟩, ?_⟩
        · rw [mem_ball_zero_iff, norm_smul, Complex.norm_of_nonneg ht_pos.le, he₀_norm, mul_one]
          exact (min_le_right _ _).trans_lt (half_lt_self hR)
        · rw [mem_singleton_iff, smul_eq_zero, not_or]
          exact ⟨by exact_mod_cast ht_pos.ne', he₀_ne⟩
        · rw [dist_zero_left, norm_smul, Complex.norm_of_nonneg ht_pos.le, he₀_norm, mul_one]
          exact (min_le_left _ _).trans_lt (half_lt_self hε)
      let q : ℝ := (C / m) ^ α⁻¹
      have hq_pos : 0 < q := Real.rpow_pos_of_pos (div_pos hC hm_pos) α⁻¹
      let r : ℝ := min (min (δ / 2) (R / 4)) (Real.exp (-(q + 1)))
      have hr_pos : 0 < r :=
        lt_min (lt_min (half_pos hδ0) (by positivity)) (Real.exp_pos _)
      have hr_lt_δ : r < δ :=
        ((min_le_left _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hδ0)
      have hr_lt_R2 : r < R / 2 :=
        ((min_le_left _ _).trans (min_le_right _ _)).trans_lt (by linarith)
      have hr_lt1 : r < 1 := hr_lt_δ.trans hδ1
      have hfr_le : f r ≤ -m :=
        planar_punctured_disc_le_circle_max hR hf_cont hf_psh hf_neg hm_pos hm_sph hr_pos hr_lt_R2
      have hzr_mem : L r ∈ Ω := by
        rw [← mem_preimage, hpre]
        exact ⟨by rw [mem_ball_zero_iff, Complex.norm_of_nonneg hr_pos.le]; linarith,
          mem_singleton_iff.not.mpr (by exact_mod_cast hr_pos.ne')⟩
      have hdr_pos : 0 < infDist (L r) (frontier Ω) :=
        infDist_pos_of_mem_of_nonempty_frontier hΩ_open ⟨0, h0_fr⟩ hzr_mem
      have hdr_le_r : infDist (L r) (frontier Ω) ≤ r := by
        refine (infDist_le_dist_of_mem h0_fr).trans_eq ?_
        simp [L, dist_zero_right, norm_smul, he₀_norm, abs_of_pos hr_pos]
      have hbound := hcollar (L r) hzr_mem (hdr_le_r.trans_lt hr_lt_δ)
      have hlog_r_pos : 0 < -Real.log r := neg_pos.mpr (Real.log_neg hr_pos hr_lt1)
      have hlog_le : -Real.log r ≤ -Real.log (infDist (L r) (frontier Ω)) :=
        neg_le_neg (Real.log_le_log hdr_pos hdr_le_r)
      have hrpow_le : (-Real.log (infDist (L r) (frontier Ω))) ^ (-α) ≤ (-Real.log r) ^ (-α) :=
        Real.rpow_le_rpow_of_nonpos hlog_r_pos hlog_le (neg_nonpos.mpr hα_pos.le)
      have hq_lt_log : q < -Real.log r := by
        have hle : Real.log r ≤ -(q + 1) := by
          simpa using Real.log_le_log hr_pos (min_le_right _ (Real.exp (-(q + 1))))
        linarith
      have hCm_lt : C / m < (-Real.log r) ^ α := by
        have hlt := Real.rpow_lt_rpow hq_pos.le hq_lt_log hα_pos
        have hq_eq : q ^ α = C / m := by
          dsimp [q]
          rw [← Real.rpow_mul (div_pos hC hm_pos).le, inv_mul_cancel₀ hα_pos.ne', Real.rpow_one]
        rwa [hq_eq] at hlt
      have hr_bound_m : C * (-Real.log r) ^ (-α) < m := by
        rw [Real.rpow_neg hlog_r_pos.le, ← div_eq_mul_inv,
          div_lt_iff₀ (Real.rpow_pos_of_pos hlog_r_pos α)]
        have hmul := (div_lt_iff₀ hm_pos).mp hCm_lt
        linarith
      have hle_r : -f r ≤ C * (-Real.log r) ^ (-α) :=
        hbound.trans (mul_le_mul_of_nonneg_left hrpow_le hC.le)
      linarith
  · rintro rfl
    exact isLogHyperconvexExponent_zero Ω

/-- **Punctured Euclidean balls have zero log-hyperconvexity index.** For `1 ≤ n` and `0 < R`,
`logHyperconvexityIndex (Metric.ball 0 R \ {0}) = 0` in `EuclideanSpace ℂ (Fin n)`. -/
theorem logHyperconvexityIndex_punctured_ball_eq_zero {n : ℕ} (hn : 1 ≤ n) {R : ℝ} (hR : 0 < R) :
    logHyperconvexityIndex (Metric.ball (0 : EuclideanSpace ℂ (Fin n)) R \ {0}) = 0 := by
  rw [← nonpos_iff_eq_zero, logHyperconvexityIndex_def, sSup_le_iff]
  rintro _ ⟨α, hα, rfl⟩
  rw [(isLogHyperconvexExponent_punctured_ball_iff hn hR).mp hα]
  simp

end Benchmarks

end Complex
