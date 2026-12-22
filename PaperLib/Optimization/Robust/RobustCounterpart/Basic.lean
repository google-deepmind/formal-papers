module

public import PaperLib.Optimization.Convex.FenchelRockafellar
public import PaperLib.Analysis.Variational.InfimalConvolution
public import PaperLib.Optimization.ChanceConstrained.WassersteinDualNorm
public import PaperLib.Optimization.Conic.SymmetricKronecker

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Support Functions and Tractable Robust Linear Counterparts

Reusable convex-duality infrastructure for reformulating linear robust constraints
`∀ ξ ∈ S, a ⬝ᵥ ξ ≤ b` via support functions `δ*(a | S) = sSup ((a ⬝ᵥ ·) '' S)` over:

1. **General sets**: `PaperLib.Optimization.RobustCounterpart.supportFun`, exact equivalence
   `(∀ ξ ∈ S, a ⬝ᵥ ξ ≤ b) ↔ supportFun S a ≤ b` for nonempty bounded sets, singleton-zero and
   zero-direction evaluations, monotonicity, subadditivity on intersections, linear-image pullback,
   and positive scaling.
2. **Linearly transformed `ℓ_p` norm balls** `{ξ : ι → ℝ | ‖WithLp.toLp p (L⁻¹ *ᵥ ξ)‖ ≤ ρ}` for
   `1 ≤ p` and `p ∈ {1, 2, ∞}`: convexity, compactness, zero-radius singleton collapse, general
   Hölder upper bound `a ⬝ᵥ ξ ≤ ρ * ‖WithLp.toLp q (Lᵀ *ᵥ a)‖`, and exact support functions for
   `p = 1`, `p = 2`, and `p = ∞`.
3. **Axis-aligned boxes** `Set.boxSet l h`: compactness, interior characterization, exact support
   function `δ*(a | boxSet l h) = ∑ j, (max (a j) 0 * h j + min (a j) 0 * l j)` matching
   `Set.boxConjugate l h a`, and linear programming reformulation via nonnegative split variables
   `a = u - v`.
4. **Intersections of compact convex sets** `S₁ ∩ S₂`: exact infimal-convolution support-function
   identity `∃ w, δ*(a | S₁ ∩ S₂) = δ*(w | S₁) + δ*(a - w | S₂)` under Slater / interior
   intersection qualification (via `TauCeti.exists_fenchelDual_attainment`), its specialization to
   intersections `transformedLpBall p L ρ ∩ Set.boxSet l h` (including the degenerate `ρ = 0`
   boundary case), and explicit LP/SOCP corollaries for `p = 1`, `p = 2`, and `p = ∞`.

## Main declarations

- `PaperLib.Optimization.RobustCounterpart.supportFun`,
  `PaperLib.Optimization.RobustCounterpart.supportFun_le_iff`,
  `PaperLib.Optimization.RobustCounterpart.supportFun_singleton_zero`,
  `PaperLib.Optimization.RobustCounterpart.supportFun_zero_dir`,
  `PaperLib.Optimization.RobustCounterpart.supportFun_mono`,
  `PaperLib.Optimization.RobustCounterpart.supportFun_inter_le_add`,
  `PaperLib.Optimization.RobustCounterpart.supportFun_image_mulVec`,
  `PaperLib.Optimization.RobustCounterpart.supportFun_image_smul`.
- `PaperLib.Optimization.RobustCounterpart.transformedLpBall`,
  `PaperLib.Optimization.RobustCounterpart.convex_transformedLpBall`,
  `PaperLib.Optimization.RobustCounterpart.isCompact_transformedLpBall`,
  `PaperLib.Optimization.RobustCounterpart.transformedLpBall_zero_eq_singleton`,
  `PaperLib.Optimization.RobustCounterpart.dotProduct_le_of_mem_transformedLpBall`,
  `PaperLib.Optimization.RobustCounterpart.supportFun_transformedLpBall_one`,
  `PaperLib.Optimization.RobustCounterpart.supportFun_transformedLpBall_two`,
  `PaperLib.Optimization.RobustCounterpart.supportFun_transformedLpBall_top`.
- `PaperLib.Optimization.RobustCounterpart.isCompact_boxSet`,
  `PaperLib.Optimization.RobustCounterpart.mem_interior_boxSet_iff`,
  `PaperLib.Optimization.RobustCounterpart.supportFun_boxSet_eq_pos_neg`,
  `PaperLib.Optimization.RobustCounterpart.supportFun_boxSet_le_iff_exists_lp`.
- `PaperLib.Optimization.RobustCounterpart.exists_supportFun_inter_eq_add`,
  `PaperLib.Optimization.RobustCounterpart.supportFun_inter_le_iff_exists`,
  `PaperLib.Optimization.RobustCounterpart.exists_supportFun_inter_transformedLpBall_boxSet_eq_add`,
  `PaperLib.Optimization.RobustCounterpart.supportFun_inter_transformedLpBall_boxSet_le_iff_exists`,
  `PaperLib.Optimization.RobustCounterpart.supportFun_inter_transformedLpBall_one_boxSet_le_iff`,
  `PaperLib.Optimization.RobustCounterpart.supportFun_inter_transformedLpBall_two_boxSet_le_iff`,
  `PaperLib.Optimization.RobustCounterpart.supportFun_inter_transformedLpBall_top_boxSet_le_iff`.
- `PaperLib.Optimization.RobustCounterpart.exists_supportFun_inter_witness_fin2`.

## References

* Akylas Stratigakos, Honglin Wen, Elina Spyrou, Pierre Pinson, *Decision-calibrated prediction
  sets for robust power system operations*, arXiv:2606.02081 (2026) (source licensed under CC BY
  4.0).
-/

public section

open Matrix Set Topology
open scoped BigOperators ENNReal NNReal

namespace PaperLib.Optimization.RobustCounterpart

/-! ### Support Function on Finite-Dimensional Real Spaces -/

section SupportFunBasic

variable {ι : Type*} [Fintype ι]

/-- Support function `δ*(a | S) = sup_{ξ ∈ S} a ⬝ᵥ ξ` of a set `S ⊆ (ι → ℝ)` in direction
`a : ι → ℝ`. -/
@[expose] noncomputable def supportFun (S : Set (ι → ℝ)) (a : ι → ℝ) : ℝ :=
  sSup ((fun ξ ↦ dotProduct a ξ) '' S)

/-- Definitional formula for `supportFun`. -/
theorem supportFun_def (S : Set (ι → ℝ)) (a : ι → ℝ) :
    supportFun S a = sSup ((fun ξ ↦ dotProduct a ξ) '' S) := rfl

/-- Pointwise upper bound `a ⬝ᵥ ξ ≤ supportFun S a` for `ξ ∈ S` when the image is bounded above. -/
theorem dotProduct_le_supportFun {S : Set (ι → ℝ)} {a ξ : ι → ℝ}
    (hbdd : BddAbove ((fun x ↦ dotProduct a x) '' S)) (hξ : ξ ∈ S) :
    dotProduct a ξ ≤ supportFun S a :=
  le_csSup hbdd ⟨ξ, hξ, rfl⟩

/-- Exact equivalence between the robust linear constraint `∀ ξ ∈ S, a ⬝ᵥ ξ ≤ b` and the
support-function inequality `supportFun S a ≤ b` for nonempty `S` with bounded-above linear
image. -/
theorem supportFun_le_iff {S : Set (ι → ℝ)} {a : ι → ℝ} {b : ℝ}
    (hne : S.Nonempty) (hbdd : BddAbove ((fun x ↦ dotProduct a x) '' S)) :
    supportFun S a ≤ b ↔ ∀ ξ ∈ S, dotProduct a ξ ≤ b := by
  rw [supportFun_def, csSup_le_iff hbdd (hne.image _)]
  simp only [mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]

/-- The support function of the singleton `{0}` vanishes identically. -/
@[simp, grind =] theorem supportFun_singleton_zero (a : ι → ℝ) :
    supportFun ({0} : Set (ι → ℝ)) a = 0 := by
  simp [supportFun_def]

/-- The support function of any nonempty set vanishes in the zero direction. -/
theorem supportFun_zero_dir {S : Set (ι → ℝ)} (hne : S.Nonempty) :
    supportFun S 0 = 0 := by
  rw [supportFun_def]
  have himg : (fun ξ ↦ dotProduct (0 : ι → ℝ) ξ) '' S = {0} := by
    ext r
    simp only [mem_image, zero_dotProduct, mem_singleton_iff]
    exact ⟨fun ⟨_, _, h⟩ ↦ h.symm, fun h ↦ let ⟨x, hx⟩ := hne; ⟨x, hx, h.symm⟩⟩
  rw [himg, csSup_singleton]

/-- Monotonicity of `supportFun` under set inclusion `S₁ ⊆ S₂`. -/
theorem supportFun_mono {S₁ S₂ : Set (ι → ℝ)} {a : ι → ℝ} (hsub : S₁ ⊆ S₂)
    (hne₁ : S₁.Nonempty) (hbdd₂ : BddAbove ((fun x ↦ dotProduct a x) '' S₂)) :
    supportFun S₁ a ≤ supportFun S₂ a :=
  csSup_le_csSup hbdd₂ (hne₁.image _) (image_mono hsub)

/-- Subadditivity of `supportFun` on intersections: for any `w : ι → ℝ`,
`supportFun (S₁ ∩ S₂) a ≤ supportFun S₁ w + supportFun S₂ (a - w)` whenever `S₁ ∩ S₂` is
nonempty and the two images are bounded above. -/
theorem supportFun_inter_le_add {S₁ S₂ : Set (ι → ℝ)} {a w : ι → ℝ}
    (hne : (S₁ ∩ S₂).Nonempty)
    (hbdd₁ : BddAbove ((fun x ↦ dotProduct w x) '' S₁))
    (hbdd₂ : BddAbove ((fun x ↦ dotProduct (a - w) x) '' S₂)) :
    supportFun (S₁ ∩ S₂) a ≤ supportFun S₁ w + supportFun S₂ (a - w) := by
  have hbdd : BddAbove ((fun x ↦ dotProduct a x) '' (S₁ ∩ S₂)) := by
    refine ⟨supportFun S₁ w + supportFun S₂ (a - w), ?_⟩
    rintro _ ⟨ξ, ⟨hξ₁, hξ₂⟩, rfl⟩
    dsimp only
    have hsplit : dotProduct a ξ = dotProduct w ξ + dotProduct (a - w) ξ := by
      rw [← add_dotProduct, add_sub_cancel]
    rw [hsplit]
    exact add_le_add (dotProduct_le_supportFun hbdd₁ hξ₁) (dotProduct_le_supportFun hbdd₂ hξ₂)
  rw [supportFun_le_iff hne hbdd]
  rintro ξ ⟨hξ₁, hξ₂⟩
  have hsplit : dotProduct a ξ = dotProduct w ξ + dotProduct (a - w) ξ := by
    rw [← add_dotProduct, add_sub_cancel]
  rw [hsplit]
  exact add_le_add (dotProduct_le_supportFun hbdd₁ hξ₁) (dotProduct_le_supportFun hbdd₂ hξ₂)

/-- Support function of a linear image `M *ᵥ · '' S` equals `supportFun S (Mᵀ *ᵥ a)`. -/
theorem supportFun_image_mulVec (M : Matrix ι ι ℝ) (S : Set (ι → ℝ)) (a : ι → ℝ) :
    supportFun ((fun u ↦ M *ᵥ u) '' S) a = supportFun S (Mᵀ *ᵥ a) := by
  rw [supportFun_def, supportFun_def]
  congr 1
  ext r
  simp only [mem_image, exists_exists_and_eq_and]
  constructor <;> rintro ⟨u, hu, rfl⟩ <;> refine ⟨u, hu, ?_⟩
  · rw [dotProduct_mulVec, mulVec_transpose]
  · rw [dotProduct_mulVec, mulVec_transpose]

/-- Continuity of the linear functional `x ↦ a ⬝ᵥ x` on `ι → ℝ`. -/
theorem continuous_dotProduct_left (a : ι → ℝ) : Continuous (fun x : ι → ℝ ↦ dotProduct a x) := by
  unfold dotProduct
  fun_prop

/-- Continuity of matrix-vector multiplication `x ↦ M *ᵥ x` on `ι → ℝ`. -/
theorem continuous_mulVec (M : Matrix ι ι ℝ) : Continuous (fun x : ι → ℝ ↦ M *ᵥ x) :=
  continuous_pi fun i ↦ continuous_dotProduct_left (M i)

/-- For a compact set `S ⊆ (ι → ℝ)`, the image `(a ⬝ᵥ ·) '' S` is bounded above. -/
theorem bddAbove_dotProduct_image_of_isCompact {S : Set (ι → ℝ)} (hS : IsCompact S) (a : ι → ℝ) :
    BddAbove ((fun x ↦ dotProduct a x) '' S) :=
  (hS.image (continuous_dotProduct_left a)).bddAbove

/-- Scaling `S` by a nonnegative scalar `ρ ≥ 0` scales the support function by `ρ`:
`supportFun ((fun u ↦ ρ • u) '' S) a = ρ * supportFun S a` for nonempty compact `S`. -/
theorem supportFun_image_smul {S : Set (ι → ℝ)} (hne : S.Nonempty) (hS : IsCompact S)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (a : ι → ℝ) :
    supportFun ((fun u ↦ ρ • u) '' S) a = ρ * supportFun S a := by
  have hbdd := bddAbove_dotProduct_image_of_isCompact hS a
  have hbdd_smul : BddAbove ((fun ξ ↦ dotProduct a ξ) '' ((fun u ↦ ρ • u) '' S)) := by
    refine ⟨ρ * supportFun S a, ?_⟩
    rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    dsimp only
    rw [dotProduct_smul, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (dotProduct_le_supportFun hbdd hu) hρ
  apply le_antisymm
  · rw [supportFun_le_iff (hne.image _) hbdd_smul]
    rintro _ ⟨u, hu, rfl⟩
    dsimp only
    rw [dotProduct_smul, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (dotProduct_le_supportFun hbdd hu) hρ
  · by_cases hρ0 : ρ = 0
    · subst hρ0
      simp only [zero_mul]
      obtain ⟨u, hu⟩ := hne
      have h0 : dotProduct a ((0 : ℝ) • u) ≤ supportFun ((fun u ↦ (0 : ℝ) • u) '' S) a :=
        dotProduct_le_supportFun hbdd_smul ⟨u, hu, rfl⟩
      simpa using h0
    · have hρ_pos : 0 < ρ := lt_of_le_of_ne hρ (Ne.symm hρ0)
      rw [← le_div_iff₀' hρ_pos, supportFun_le_iff hne hbdd]
      intro u hu
      rw [le_div_iff₀' hρ_pos, ← smul_eq_mul, ← dotProduct_smul]
      exact dotProduct_le_supportFun hbdd_smul ⟨u, hu, rfl⟩

end SupportFunBasic

/-! ### Linearly Transformed `ℓ_p` Norm Balls -/

section TransformedLpBall

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Linearly transformed `ℓ_p` ball `{ξ : ι → ℝ | ‖WithLp.toLp p (L⁻¹ *ᵥ ξ)‖ ≤ ρ}` for an
invertible matrix `L : Matrix ι ι ℝ` and radius `ρ : ℝ`. -/
@[expose] def transformedLpBall (p : ℝ≥0∞) (L : Matrix ι ι ℝ) (ρ : ℝ) : Set (ι → ℝ) :=
  {ξ : ι → ℝ | ‖WithLp.toLp p (L⁻¹ *ᵥ ξ)‖ ≤ ρ}

/-- Definitional characterization of membership in `transformedLpBall`. -/
@[simp, grind =] theorem mem_transformedLpBall_iff {p : ℝ≥0∞} {L : Matrix ι ι ℝ} {ρ : ℝ}
    {ξ : ι → ℝ} :
    ξ ∈ transformedLpBall p L ρ ↔ ‖WithLp.toLp p (L⁻¹ *ᵥ ξ)‖ ≤ ρ := Iff.rfl

/-- For invertible `L` (`IsUnit L.det`), `transformedLpBall p L ρ` is the linear image of the
standard `ℓ_p` closed ball `{u | ‖WithLp.toLp p u‖ ≤ ρ}` under `L *ᵥ ·`. -/
theorem transformedLpBall_eq_image {p : ℝ≥0∞} {L : Matrix ι ι ℝ} (hL : IsUnit L.det) (ρ : ℝ) :
    transformedLpBall p L ρ = (fun u ↦ L *ᵥ u) '' {u : ι → ℝ | ‖WithLp.toLp p u‖ ≤ ρ} := by
  ext ξ
  simp only [mem_transformedLpBall_iff, mem_image, mem_ofPred_eq]
  constructor
  · intro hξ
    refine ⟨L⁻¹ *ᵥ ξ, hξ, ?_⟩
    rw [mulVec_mulVec, mul_nonsing_inv L hL, one_mulVec]
  · rintro ⟨u, hu, rfl⟩
    rwa [mulVec_mulVec, nonsing_inv_mul L hL, one_mulVec]

/-- Convexity of `transformedLpBall p L ρ` for `1 ≤ p`. -/
theorem convex_transformedLpBall {p : ℝ≥0∞} [Fact (1 ≤ p)] (L : Matrix ι ι ℝ) (ρ : ℝ) :
    Convex ℝ (transformedLpBall p L ρ) := by
  intro x hx y hy a b ha hb hab
  simp only [mem_transformedLpBall_iff] at hx hy ⊢
  have hlin : L⁻¹ *ᵥ (a • x + b • y) = a • (L⁻¹ *ᵥ x) + b • (L⁻¹ *ᵥ y) := by
    rw [mulVec_add, mulVec_smul, mulVec_smul]
  rw [hlin]
  have htoLp : WithLp.toLp p (a • (L⁻¹ *ᵥ x) + b • (L⁻¹ *ᵥ y)) =
      a • WithLp.toLp p (L⁻¹ *ᵥ x) + b • WithLp.toLp p (L⁻¹ *ᵥ y) := rfl
  rw [htoLp]
  calc ‖a • WithLp.toLp p (L⁻¹ *ᵥ x) + b • WithLp.toLp p (L⁻¹ *ᵥ y)‖
      ≤ ‖a • WithLp.toLp p (L⁻¹ *ᵥ x)‖ + ‖b • WithLp.toLp p (L⁻¹ *ᵥ y)‖ := norm_add_le _ _
    _ = a * ‖WithLp.toLp p (L⁻¹ *ᵥ x)‖ + b * ‖WithLp.toLp p (L⁻¹ *ᵥ y)‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    _ ≤ a * ρ + b * ρ :=
        add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
    _ = ρ := by rw [← add_mul, hab, one_mul]

/-- Compactness of `transformedLpBall p L ρ` for `1 ≤ p` and invertible `L`. -/
theorem isCompact_transformedLpBall {p : ℝ≥0∞} [Fact (1 ≤ p)] {L : Matrix ι ι ℝ}
    (hL : IsUnit L.det) (ρ : ℝ) :
    IsCompact (transformedLpBall p L ρ) := by
  rw [transformedLpBall_eq_image hL]
  have hball_eq : {u : ι → ℝ | ‖WithLp.toLp p u‖ ≤ ρ} =
      WithLp.ofLp '' Metric.closedBall (0 : PiLp p (fun _ : ι ↦ ℝ)) ρ := by
    ext u
    simp only [mem_ofPred_eq, mem_image, Metric.mem_closedBall, dist_zero_right]
    constructor
    · intro hu; exact ⟨WithLp.toLp p u, hu, rfl⟩
    · rintro ⟨v, hv, rfl⟩; exact hv
  rw [hball_eq]
  have hcpt : IsCompact (Metric.closedBall (0 : PiLp p (fun _ : ι ↦ ℝ)) ρ) :=
    isCompact_closedBall 0 ρ
  have hcont : Continuous (fun v : PiLp p (fun _ : ι ↦ ℝ) ↦ L *ᵥ WithLp.ofLp v) :=
    (continuous_mulVec L).comp (PiLp.continuous_ofLp p (fun _ : ι ↦ ℝ))
  have hcomp : ((fun u ↦ L *ᵥ u) '' (WithLp.ofLp ''
      Metric.closedBall (0 : PiLp p (fun _ : ι ↦ ℝ)) ρ)) =
      (fun v : PiLp p (fun _ : ι ↦ ℝ) ↦ L *ᵥ WithLp.ofLp v) ''
        Metric.closedBall (0 : PiLp p (fun _ : ι ↦ ℝ)) ρ := by
    rw [image_image]
  rw [hcomp]
  exact hcpt.image hcont

/-- Nonemptiness of `transformedLpBall p L ρ` whenever `1 ≤ p` and `0 ≤ ρ` (it contains `0`). -/
theorem zero_mem_transformedLpBall {p : ℝ≥0∞} [Fact (1 ≤ p)] {L : Matrix ι ι ℝ} {ρ : ℝ}
    (hρ : 0 ≤ ρ) :
    (0 : ι → ℝ) ∈ transformedLpBall p L ρ := by
  simpa [mem_transformedLpBall_iff, mulVec_zero, WithLp.toLp_zero] using hρ

/-- At zero radius (`ρ = 0`), a linearly transformed `ℓ_p` ball with `1 ≤ p` and invertible `L`
collapses to the singleton `{0}`. -/
theorem transformedLpBall_zero_eq_singleton {p : ℝ≥0∞} [Fact (1 ≤ p)] {L : Matrix ι ι ℝ}
    (hL : IsUnit L.det) :
    transformedLpBall p L 0 = {0} := by
  ext ξ
  simp only [mem_transformedLpBall_iff, mem_singleton_iff]
  constructor
  · intro hξ
    have hnorm0 : ‖WithLp.toLp p (L⁻¹ *ᵥ ξ)‖ = 0 := le_antisymm hξ (norm_nonneg _)
    have hinv0 : L⁻¹ *ᵥ ξ = 0 := by
      have h0 : WithLp.toLp p (L⁻¹ *ᵥ ξ) = 0 := norm_eq_zero.mp hnorm0
      exact congrArg WithLp.ofLp h0
    calc ξ = L *ᵥ (L⁻¹ *ᵥ ξ) := by rw [mulVec_mulVec, mul_nonsing_inv L hL, one_mulVec]
      _ = 0 := by rw [hinv0, mulVec_zero]
  · rintro rfl
    simp [mulVec_zero, WithLp.toLp_zero]

/-- General Hölder upper bound for any conjugate pair `(p, q)`:
for all `ξ ∈ transformedLpBall p L ρ` with `IsUnit L.det`,
`a ⬝ᵥ ξ ≤ ρ * ‖WithLp.toLp q (Lᵀ *ᵥ a)‖`. -/
theorem dotProduct_le_of_mem_transformedLpBall {p q : ℝ≥0∞} [p.HolderConjugate q]
    {L : Matrix ι ι ℝ} (hL : IsUnit L.det) {ρ : ℝ} {a ξ : ι → ℝ}
    (hξ : ξ ∈ transformedLpBall p L ρ) :
    dotProduct a ξ ≤ ρ * ‖WithLp.toLp q (Lᵀ *ᵥ a)‖ := by
  have : Fact (1 ≤ q) := ⟨ENNReal.HolderConjugate.one_le q p⟩
  have hrew : dotProduct a ξ = dotProduct (L⁻¹ *ᵥ ξ) (Lᵀ *ᵥ a) := by
    calc dotProduct a ξ = dotProduct a (L *ᵥ (L⁻¹ *ᵥ ξ)) := by
            rw [mulVec_mulVec, mul_nonsing_inv L hL, one_mulVec]
      _ = dotProduct (Lᵀ *ᵥ a) (L⁻¹ *ᵥ ξ) := by
            rw [dotProduct_mulVec, mulVec_transpose]
      _ = dotProduct (L⁻¹ *ᵥ ξ) (Lᵀ *ᵥ a) := dotProduct_comm _ _
  rw [hrew]
  calc dotProduct (L⁻¹ *ᵥ ξ) (Lᵀ *ᵥ a)
      ≤ |dotProduct (L⁻¹ *ᵥ ξ) (Lᵀ *ᵥ a)| := le_abs_self _
    _ ≤ ‖WithLp.toLp p (L⁻¹ *ᵥ ξ)‖ * ‖WithLp.toLp q (Lᵀ *ᵥ a)‖ :=
        ChanceConstrained.abs_dotProduct_le_piLp_norm_mul p q _ _
    _ ≤ ρ * ‖WithLp.toLp q (Lᵀ *ᵥ a)‖ :=
        mul_le_mul_of_nonneg_right hξ (norm_nonneg _)

/-- Exact support function of a linearly transformed `ℓ₁` ball (`p = 1`, dual norm `p* = ∞`):
`supportFun (transformedLpBall 1 L ρ) a = ρ * ‖WithLp.toLp ∞ (Lᵀ *ᵥ a)‖`. -/
theorem supportFun_transformedLpBall_one {L : Matrix ι ι ℝ} (hL : IsUnit L.det)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (a : ι → ℝ) :
    supportFun (transformedLpBall 1 L ρ) a = ρ * ‖WithLp.toLp ∞ (Lᵀ *ᵥ a)‖ := by
  rw [transformedLpBall_eq_image hL, supportFun_image_mulVec]
  let b := Lᵀ *ᵥ a
  have hgreat := ChanceConstrained.isGreatest_biaffineEval_over_l1Ball
    (fun _ : Unit ↦ b) (fun _ : Unit ↦ (0 : ℝ)) hρ () (0 : ι → ℝ)
  have himg : (fun ξ ↦ dotProduct b ξ) '' {u : ι → ℝ | ‖WithLp.toLp 1 u‖ ≤ ρ} =
      ChanceConstrained.biaffineEval (fun _ : Unit ↦ b) (fun _ : Unit ↦ (0 : ℝ)) () ''
        {ζ : ι → ℝ | ‖WithLp.toLp 1 (ζ - 0)‖ ≤ ρ} := by
    congr 1
    · funext ξ; simp [ChanceConstrained.biaffineEval_apply, dotProduct_comm]
    · simp
  rw [supportFun_def, himg, hgreat.csSup_eq]
  simp [ChanceConstrained.biaffineDualUpper_apply, b]

/-- Exact support function of a linearly transformed `ℓ∞` ball (`p = ∞`, dual norm `p* = 1`):
`supportFun (transformedLpBall ∞ L ρ) a = ρ * ‖WithLp.toLp 1 (Lᵀ *ᵥ a)‖`. -/
theorem supportFun_transformedLpBall_top {L : Matrix ι ι ℝ} (hL : IsUnit L.det)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (a : ι → ℝ) :
    supportFun (transformedLpBall ∞ L ρ) a = ρ * ‖WithLp.toLp 1 (Lᵀ *ᵥ a)‖ := by
  rw [transformedLpBall_eq_image hL, supportFun_image_mulVec]
  let b := Lᵀ *ᵥ a
  have hgreat := ChanceConstrained.isGreatest_biaffineEval_over_lInfBall
    (fun _ : Unit ↦ b) (fun _ : Unit ↦ (0 : ℝ)) hρ () (0 : ι → ℝ)
  have himg : (fun ξ ↦ dotProduct b ξ) '' {u : ι → ℝ | ‖WithLp.toLp ∞ u‖ ≤ ρ} =
      ChanceConstrained.biaffineEval (fun _ : Unit ↦ b) (fun _ : Unit ↦ (0 : ℝ)) () ''
        {ζ : ι → ℝ | ‖WithLp.toLp ∞ (ζ - 0)‖ ≤ ρ} := by
    congr 1
    · funext ξ; simp [ChanceConstrained.biaffineEval_apply, dotProduct_comm]
    · simp
  rw [supportFun_def, himg, hgreat.csSup_eq]
  simp [ChanceConstrained.biaffineDualUpper_apply, b]

/-- Exact support function of a linearly transformed `ℓ₂` ellipsoid (`p = 2`, self-dual `p* = 2`):
`supportFun (transformedLpBall 2 L ρ) a = ρ * ‖WithLp.toLp 2 (Lᵀ *ᵥ a)‖`. -/
theorem supportFun_transformedLpBall_two {L : Matrix ι ι ℝ} (hL : IsUnit L.det)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (a : ι → ℝ) :
    supportFun (transformedLpBall 2 L ρ) a = ρ * ‖WithLp.toLp 2 (Lᵀ *ᵥ a)‖ := by
  rw [transformedLpBall_eq_image hL, supportFun_image_mulVec]
  let b := Lᵀ *ᵥ a
  have hnorm_sq : dotProduct b b = ‖WithLp.toLp 2 b‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp [dotProduct, sq]
  have hupper : ∀ u ∈ {u : ι → ℝ | ‖WithLp.toLp 2 u‖ ≤ ρ},
      dotProduct b u ≤ ρ * ‖WithLp.toLp 2 b‖ := by
    intro u hu
    have hcs : |dotProduct u b| ≤ ‖WithLp.toLp 2 u‖ * ‖WithLp.toLp 2 b‖ :=
      ChanceConstrained.abs_dotProduct_le_piLp_norm_mul 2 2 u b
    rw [dotProduct_comm]
    exact (le_abs_self _).trans (hcs.trans (mul_le_mul_of_nonneg_right hu (norm_nonneg _)))
  have hattain : ∃ u ∈ {u : ι → ℝ | ‖WithLp.toLp 2 u‖ ≤ ρ},
      dotProduct b u = ρ * ‖WithLp.toLp 2 b‖ := by
    by_cases hb : ‖WithLp.toLp 2 b‖ = 0
    · refine ⟨0, ?_, ?_⟩
      · simpa [mem_ofPred_eq, WithLp.toLp_zero] using hρ
      · simp [hb]
    · have hb_pos : 0 < ‖WithLp.toLp 2 b‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hb)
      let u : ι → ℝ := (ρ / ‖WithLp.toLp 2 b‖) • b
      refine ⟨u, ?_, ?_⟩
      · simp only [mem_ofPred_eq, u]
        have hsmul : WithLp.toLp 2 ((ρ / ‖WithLp.toLp 2 b‖) • b) =
            (ρ / ‖WithLp.toLp 2 b‖) • WithLp.toLp 2 b := rfl
        rw [hsmul, norm_smul, Real.norm_of_nonneg (div_nonneg hρ hb_pos.le),
          div_mul_cancel₀ _ hb]
      · simp only [u, dotProduct_smul, smul_eq_mul, hnorm_sq]
        field_simp [hb]
  have hgreat : IsGreatest ((fun u ↦ dotProduct b u) '' {u : ι → ℝ | ‖WithLp.toLp 2 u‖ ≤ ρ})
      (ρ * ‖WithLp.toLp 2 b‖) := by
    refine ⟨?_, ?_⟩
    · obtain ⟨u, hu, heq⟩ := hattain
      exact ⟨u, hu, heq⟩
    · rintro r ⟨u, hu, rfl⟩
      exact hupper u hu
  rw [supportFun_def, hgreat.csSup_eq]

end TransformedLpBall

/-! ### Axis-Aligned Box Support Function and LP Reformulation -/

section BoxSupport

/-- Every axis-aligned coordinate box `Set.boxSet l h` is compact (by Tychonoff's theorem). -/
theorem isCompact_boxSet {ι : Type*} (l h : ι → ℝ) : IsCompact (Set.boxSet l h) := by
  have heq : Set.boxSet l h = Set.pi Set.univ (fun j : ι ↦ Icc (l j) (h j)) := by
    ext x
    simp only [Set.mem_boxSet_iff, Set.mem_univ_pi, Set.mem_Icc]
  rw [heq]
  exact isCompact_univ_pi fun _ ↦ isCompact_Icc

/-- Interior characterization of an axis-aligned box `Set.boxSet l h` on a finite index type: a
vector `x` lies in `interior (Set.boxSet l h)` if and only if `l j < x j ∧ x j < h j` for every
coordinate `j`. -/
theorem mem_interior_boxSet_iff {ι : Type*} [Finite ι] {l h x : ι → ℝ} :
    x ∈ interior (Set.boxSet l h) ↔ ∀ j, l j < x j ∧ x j < h j := by
  have heq : Set.boxSet l h = Set.pi Set.univ (fun j : ι ↦ Icc (l j) (h j)) := by
    ext y
    simp only [Set.mem_boxSet_iff, Set.mem_univ_pi, Set.mem_Icc]
  rw [heq, interior_pi_set Set.finite_univ]
  simp only [interior_Icc, Set.mem_univ_pi, Set.mem_Ioo]

variable {ι : Type*} [Fintype ι]

/-- Exact equality between `supportFun (Set.boxSet l h) a` and the separable positive/negative
decomposition `∑ j, (max (a j) 0 * h j + min (a j) 0 * l j)` whenever `∀ j, l j ≤ h j`. -/
theorem supportFun_boxSet_eq_pos_neg {l h : ι → ℝ} (hlh : ∀ j, l j ≤ h j) (a : ι → ℝ) :
    supportFun (Set.boxSet l h) a =
      ∑ j : ι, (max (a j) 0 * h j + min (a j) 0 * l j) := by
  have hbox : supportFun (Set.boxSet l h) a = Set.boxConjugate l h a := by
    rw [supportFun_def, Set.boxConjugate_eq_sSup hlh a]
    congr 1
    ext r
    simp only [mem_image, mem_ofPred_eq]
    constructor <;> rintro ⟨ξ, hξ, rfl⟩ <;> exact ⟨ξ, hξ, dotProduct_comm _ _⟩
  rw [hbox, Set.boxConjugate_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rcases le_total 0 (a j) with ha | ha
  · rw [max_eq_left ha, min_eq_right ha, zero_mul, add_zero, mul_comm (a j) (h j)]
    exact max_eq_right (mul_le_mul_of_nonneg_right (hlh j) ha)
  · rw [max_eq_right ha, min_eq_left ha, zero_mul, zero_add, mul_comm (a j) (l j)]
    exact max_eq_left (mul_le_mul_of_nonpos_right (hlh j) ha)

/-- Linear programming reformulation of the robust constraint over an axis-aligned box
`Set.boxSet l h`: `supportFun (Set.boxSet l h) a ≤ b` if and only if there exist nonnegative
vectors `u, v : ι → ℝ` (`a = u - v`) with `u ⬝ᵥ h - v ⬝ᵥ l ≤ b`. -/
theorem supportFun_boxSet_le_iff_exists_lp {l h : ι → ℝ} (hlh : ∀ j, l j ≤ h j)
    (a : ι → ℝ) (b : ℝ) :
    supportFun (Set.boxSet l h) a ≤ b ↔
      ∃ u v : ι → ℝ, (∀ j, 0 ≤ u j) ∧ (∀ j, 0 ≤ v j) ∧
        (∀ j, u j - v j = a j) ∧ dotProduct u h - dotProduct v l ≤ b := by
  rw [supportFun_boxSet_eq_pos_neg hlh]
  constructor
  · intro hle
    refine ⟨fun j ↦ max (a j) 0, fun j ↦ max (-a j) 0,
      fun j ↦ le_max_right _ _, fun j ↦ le_max_right _ _, ?_, ?_⟩
    · intro j
      dsimp only
      rcases le_total 0 (a j) with ha | ha
      · rw [max_eq_left ha, max_eq_right (by linarith : -a j ≤ 0), sub_zero]
      · rw [max_eq_right ha, max_eq_left (by linarith : 0 ≤ -a j), zero_sub, neg_neg]
    · calc dotProduct (fun j ↦ max (a j) 0) h - dotProduct (fun j ↦ max (-a j) 0) l
          = ∑ j : ι, (max (a j) 0 * h j - max (-a j) 0 * l j) := by
              rw [dotProduct, dotProduct, ← Finset.sum_sub_distrib]
        _ = ∑ j : ι, (max (a j) 0 * h j + min (a j) 0 * l j) := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rcases le_total 0 (a j) with ha | ha
              · rw [max_eq_right (by linarith : -a j ≤ 0), min_eq_right ha]; ring
              · rw [max_eq_left (by linarith : 0 ≤ -a j), min_eq_left ha]; ring
        _ ≤ b := hle
  · rintro ⟨u, v, hu, hv, huv, hsum⟩
    refine le_trans ?_ hsum
    rw [dotProduct, dotProduct, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hge_pos : max (a j) 0 ≤ u j := by
      refine max_le ?_ (hu j)
      linarith [huv j, hv j]
    have hdiff_eq : u j - max (a j) 0 = v j - max (-a j) 0 := by
      rcases le_total 0 (a j) with ha | ha
      · rw [max_eq_left ha, max_eq_right (by linarith : -a j ≤ 0)]; linarith [huv j]
      · rw [max_eq_right ha, max_eq_left (by linarith : 0 ≤ -a j)]; linarith [huv j]
    have hmin_eq : min (a j) 0 = -max (-a j) 0 := by
      rcases le_total 0 (a j) with ha | ha
      · rw [min_eq_right ha, max_eq_right (by linarith : -a j ≤ 0), neg_zero]
      · rw [min_eq_left ha, max_eq_left (by linarith : 0 ≤ -a j), neg_neg]
    rw [hmin_eq]
    have hnonneg : 0 ≤ u j - max (a j) 0 := sub_nonneg.mpr hge_pos
    have hmul := mul_le_mul_of_nonneg_left (hlh j) hnonneg
    have hident : (u j * h j - v j * l j) - (max (a j) 0 * h j + -max (-a j) 0 * l j) =
        (u j - max (a j) 0) * h j - (v j - max (-a j) 0) * l j := by ring
    rw [← hdiff_eq] at hident
    linarith [hident, hmul]

end BoxSupport

/-! ### Infimal-Convolution Identity for Intersections of Convex Sets -/

section IntersectionInfimalConvolution

variable {ι : Type*} [Fintype ι]

/-- Helper: every continuous linear functional on `ι → ℝ` is represented by dot product with a
vector `w : ι → ℝ`. -/
private lemma exists_vec_of_strongDual (φ : StrongDual ℝ (ι → ℝ)) :
    ∃ w : ι → ℝ, ∀ x : ι → ℝ, φ x = dotProduct w x := by
  classical
  refine ⟨fun i ↦ φ (Pi.single i 1), fun x ↦ ?_⟩
  have hx : x = ∑ i : ι, x i • Pi.single i (1 : ℝ) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hx]
  rw [map_sum]
  simp [dotProduct, mul_comm]

/-- Helper: Fenchel conjugate of `ι_S(x) - (c ⬝ᵥ x)` evaluated at `φ = (u ⬝ᵥ ·)` equals
`supportFun S (u + c)` for a nonempty compact set `S`. -/
private lemma fenchelConjugate_indicator_sub_linear {S : Set (ι → ℝ)}
    (hne : S.Nonempty) (hS : IsCompact S) (c u : ι → ℝ) (φ : StrongDual ℝ (ι → ℝ))
    (hφ : ∀ x, φ x = dotProduct u x) :
    TauCeti.fenchelConjugate TauCeti.strongDualPairing
      (fun x ↦ TauCeti.erealIndicator S x + ((-(dotProduct c x) : ℝ) : EReal)) φ =
      ((supportFun S (u + c) : ℝ) : EReal) := by
  have hbdd := bddAbove_dotProduct_image_of_isCompact hS (u + c)
  rw [TauCeti.fenchelConjugate_apply]
  apply le_antisymm
  · refine iSup_le fun x ↦ ?_
    by_cases hx : x ∈ S
    · simp only [TauCeti.strongDualPairing_apply, hφ x,
        TauCeti.erealIndicator_of_mem hx, zero_add]
      rw [← EReal.coe_sub, EReal.coe_le_coe_iff, sub_neg_eq_add, ← add_dotProduct]
      exact dotProduct_le_supportFun hbdd hx
    · simp [TauCeti.erealIndicator_of_notMem hx]
  · refine le_of_forall_lt fun y hy ↦ ?_
    cases y using EReal.rec with
    | bot =>
      obtain ⟨x, hx⟩ := hne
      calc (⊥ : EReal)
          < (((dotProduct u x - (-(dotProduct c x)) : ℝ) : EReal)) := EReal.bot_lt_coe _
        _ ≤ ⨆ x : ι → ℝ, ((TauCeti.strongDualPairing x φ : ℝ) : EReal) -
              (TauCeti.erealIndicator S x + ((-(dotProduct c x) : ℝ) : EReal)) := by
            refine le_iSup_of_le x ?_
            simp only [TauCeti.strongDualPairing_apply, hφ x, TauCeti.erealIndicator_of_mem hx,
              zero_add, ← EReal.coe_sub, le_rfl]
    | top => exact (not_lt_of_ge le_top hy).elim
    | coe r =>
      rw [EReal.coe_lt_coe_iff] at hy
      obtain ⟨v, ⟨x, hxS, rfl⟩, hrx⟩ := exists_lt_of_lt_csSup (hne.image _) hy
      refine lt_of_lt_of_le ?_ (le_iSup (fun z : ι → ℝ ↦
        ((TauCeti.strongDualPairing z φ : ℝ) : EReal) -
          (TauCeti.erealIndicator S z + ((-(dotProduct c z) : ℝ) : EReal))) x)
      simp only [TauCeti.strongDualPairing_apply, hφ x, TauCeti.erealIndicator_of_mem hxS,
        zero_add, ← EReal.coe_sub, EReal.coe_lt_coe_iff]
      rw [sub_neg_eq_add, ← add_dotProduct]
      exact hrx

/-- **Exact Infimal-Convolution Support-Function Identity for Intersections**
(Bertsimas & den Hertog, Eq. (2.38)):
let `S₁, S₂ ⊆ (ι → ℝ)` be compact convex sets such that `S₁ ∩ interior S₂` is nonempty (Slater
qualification). Then for every direction `a : ι → ℝ`, there exists `w : ι → ℝ` attaining
`supportFun (S₁ ∩ S₂) a = supportFun S₁ w + supportFun S₂ (a - w)`. -/
theorem exists_supportFun_inter_eq_add {S₁ S₂ : Set (ι → ℝ)}
    (hS₁_conv : Convex ℝ S₁) (hS₂_conv : Convex ℝ S₂)
    (hS₁_cpt : IsCompact S₁) (hS₂_cpt : IsCompact S₂)
    (hinter : (S₁ ∩ interior S₂).Nonempty) (a : ι → ℝ) :
    ∃ w : ι → ℝ, supportFun (S₁ ∩ S₂) a = supportFun S₁ w + supportFun S₂ (a - w) := by
  let E := ι → ℝ
  let f : E → EReal := fun x ↦ TauCeti.erealIndicator S₁ x + ((-(dotProduct a x) : ℝ) : EReal)
  let g : E → EReal := TauCeti.erealIndicator S₂
  let A : E →L[ℝ] E := ContinuousLinearMap.id ℝ E
  obtain ⟨x₀, hx₀₁, hx₀₂⟩ := hinter
  have hS₁_ne : S₁.Nonempty := ⟨x₀, hx₀₁⟩
  have hS₂_ne : S₂.Nonempty := ⟨x₀, interior_subset hx₀₂⟩
  have hne_inter : (S₁ ∩ S₂).Nonempty := ⟨x₀, hx₀₁, interior_subset hx₀₂⟩
  have hbdd_inter : BddAbove ((fun x ↦ dotProduct a x) '' (S₁ ∩ S₂)) :=
    bddAbove_dotProduct_image_of_isCompact (hS₁_cpt.inter_right hS₂_cpt.isClosed) a
  have hf_conv : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2} := by
    intro p₁ hp₁ p₂ hp₂ t₁ t₂ ht₁ ht₂ htsum
    simp only [mem_ofPred_eq, f] at hp₁ hp₂ ⊢
    have hp₁S : p₁.1 ∈ S₁ := by
      by_contra h
      rw [TauCeti.erealIndicator_of_notMem h, EReal.top_add_coe] at hp₁
      simp at hp₁
    have hp₂S : p₂.1 ∈ S₁ := by
      by_contra h
      rw [TauCeti.erealIndicator_of_notMem h, EReal.top_add_coe] at hp₂
      simp at hp₂
    rw [TauCeti.erealIndicator_of_mem hp₁S, zero_add, EReal.coe_le_coe_iff] at hp₁
    rw [TauCeti.erealIndicator_of_mem hp₂S, zero_add, EReal.coe_le_coe_iff] at hp₂
    have hmem : t₁ • p₁.1 + t₂ • p₂.1 ∈ S₁ := hS₁_conv hp₁S hp₂S ht₁ ht₂ htsum
    rw [show (t₁ • p₁ + t₂ • p₂).1 = t₁ • p₁.1 + t₂ • p₂.1 from rfl,
      TauCeti.erealIndicator_of_mem hmem, zero_add, EReal.coe_le_coe_iff]
    rw [show (t₁ • p₁ + t₂ • p₂).2 = t₁ * p₁.2 + t₂ * p₂.2 from rfl,
      dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    nlinarith
  have hg_conv : Convex ℝ {p : E × ℝ | g p.1 ≤ p.2} :=
    (TauCeti.convex_epigraph_erealIndicator_iff (s := S₂)).mpr hS₂_conv
  have hqual : TauCeti.HasFenchelQualification f g A :=
    TauCeti.hasFenchelQualification_iff.mpr
      ⟨fun x ↦ by
        by_cases hx : x ∈ S₁
        · simp [f, TauCeti.erealIndicator_of_mem hx]
        · simp [f, TauCeti.erealIndicator_of_notMem hx],
       fun x ↦ TauCeti.erealIndicator_ne_bot S₂ x,
       x₀, interior S₂, 0, isOpen_interior.mem_nhds hx₀₂,
       by simp [f, TauCeti.erealIndicator_of_mem hx₀₁],
       fun y hy ↦ by simp [g, TauCeti.erealIndicator_of_mem (interior_subset hy)]⟩
  have hprimal_eq : TauCeti.fenchelPrimalVal f g A = ((-(supportFun (S₁ ∩ S₂) a) : ℝ) : EReal) := by
    rw [TauCeti.fenchelPrimalVal_def]
    apply le_antisymm
    · refine le_of_forall_gt fun y hy ↦ ?_
      cases y using EReal.rec with
      | top =>
        calc (⨅ x : E, (f x + g (A x))) ≤ f x₀ + g (A x₀) := iInf_le _ x₀
          _ < ⊤ := by
            simp only [f, g, A, ContinuousLinearMap.id_apply,
              TauCeti.erealIndicator_of_mem hx₀₁,
              TauCeti.erealIndicator_of_mem (interior_subset hx₀₂), zero_add, add_zero]
            exact EReal.coe_lt_top _
      | bot => exact (not_lt_of_ge bot_le hy).elim
      | coe r =>
        rw [EReal.coe_lt_coe_iff] at hy
        have hlt : -r < supportFun (S₁ ∩ S₂) a := by linarith
        obtain ⟨v, ⟨x, hx, rfl⟩, hrx⟩ := exists_lt_of_lt_csSup (hne_inter.image _) hlt
        refine lt_of_le_of_lt (iInf_le (fun z ↦ f z + g (A z)) x) ?_
        simp only [f, g, A, ContinuousLinearMap.id_apply,
          TauCeti.erealIndicator_of_mem hx.1, TauCeti.erealIndicator_of_mem hx.2,
          zero_add, add_zero, EReal.coe_lt_coe_iff]
        linarith
    · rw [le_iInf_iff]
      intro x
      by_cases hx : x ∈ S₁ ∩ S₂
      · have hle : dotProduct a x ≤ supportFun (S₁ ∩ S₂) a :=
          dotProduct_le_supportFun hbdd_inter hx
        simp only [f, g, A, ContinuousLinearMap.id_apply,
          TauCeti.erealIndicator_of_mem hx.1, TauCeti.erealIndicator_of_mem hx.2,
          zero_add, add_zero, EReal.coe_le_coe_iff]
        linarith
      · by_cases hx1 : x ∈ S₁
        · have hx2 : x ∉ S₂ := fun h2 ↦ hx ⟨hx1, h2⟩
          simp [f, g, A, TauCeti.erealIndicator_of_mem hx1, TauCeti.erealIndicator_of_notMem hx2]
        · have hne_bot : g (A x) ≠ ⊥ := TauCeti.erealIndicator_ne_bot S₂ x
          have htop : f x = ⊤ := by simp [f, TauCeti.erealIndicator_of_notMem hx1]
          rw [htop, EReal.top_add_of_ne_bot hne_bot]
          exact le_top
  have hp_bot : TauCeti.fenchelPrimalVal f g A ≠ ⊥ := by
    rw [hprimal_eq]; exact EReal.coe_ne_bot _
  obtain ⟨yStar, _, hdual_eq⟩ :=
    TauCeti.exists_fenchelDual_attainment hf_conv hg_conv hqual hp_bot
  obtain ⟨v, hv⟩ := exists_vec_of_strongDual yStar
  have hneg_v : ∀ x, (-yStar.comp A) x = dotProduct (-v) x := fun x ↦ by
    simp [A, hv x]
  have hf_conj : TauCeti.fenchelConjugate TauCeti.strongDualPairing f (-yStar.comp A) =
      ((supportFun S₁ (-v + a) : ℝ) : EReal) :=
    fenchelConjugate_indicator_sub_linear hS₁_ne hS₁_cpt a (-v) (-yStar.comp A) hneg_v
  have hg_conj : TauCeti.fenchelConjugate TauCeti.strongDualPairing g yStar =
      ((supportFun S₂ v : ℝ) : EReal) := by
    have hg_rew : g =
        fun x ↦ TauCeti.erealIndicator S₂ x + ((-(dotProduct (0 : E) x) : ℝ) : EReal) := by
      funext x; simp [g]
    rw [hg_rew, fenchelConjugate_indicator_sub_linear hS₂_ne hS₂_cpt 0 v yStar hv, add_zero]
  rw [hprimal_eq, hf_conj, hg_conj, ← EReal.coe_add, ← EReal.coe_neg, EReal.coe_eq_coe_iff]
    at hdual_eq
  refine ⟨a - v, ?_⟩
  have h1 : -v + a = a - v := by abel
  have h2 : a - (a - v) = v := by abel
  rw [h2]
  rw [h1] at hdual_eq
  linarith

/-- Exact tractable reformulation of a robust linear constraint over an intersection `S₁ ∩ S₂`
of compact convex sets with `S₁ ∩ interior S₂` nonempty:
`supportFun (S₁ ∩ S₂) a ≤ b ↔ ∃ w, supportFun S₁ w + supportFun S₂ (a - w) ≤ b`. -/
theorem supportFun_inter_le_iff_exists {S₁ S₂ : Set (ι → ℝ)}
    (hS₁_conv : Convex ℝ S₁) (hS₂_conv : Convex ℝ S₂)
    (hS₁_cpt : IsCompact S₁) (hS₂_cpt : IsCompact S₂)
    (hinter : (S₁ ∩ interior S₂).Nonempty) (a : ι → ℝ) (b : ℝ) :
    supportFun (S₁ ∩ S₂) a ≤ b ↔
      ∃ w : ι → ℝ, supportFun S₁ w + supportFun S₂ (a - w) ≤ b := by
  obtain ⟨x₀, hx₀₁, hx₀₂⟩ := hinter
  have hne : (S₁ ∩ S₂).Nonempty := ⟨x₀, hx₀₁, interior_subset hx₀₂⟩
  constructor
  · intro hle
    obtain ⟨w, hw⟩ := exists_supportFun_inter_eq_add hS₁_conv hS₂_conv hS₁_cpt hS₂_cpt
      ⟨x₀, hx₀₁, hx₀₂⟩ a
    exact ⟨w, hw ▸ hle⟩
  · rintro ⟨w, hw⟩
    have hbdd₁ := bddAbove_dotProduct_image_of_isCompact hS₁_cpt w
    have hbdd₂ := bddAbove_dotProduct_image_of_isCompact hS₂_cpt (a - w)
    exact (supportFun_inter_le_add hne hbdd₁ hbdd₂).trans hw

end IntersectionInfimalConvolution

/-! ### Intersections of Transformed `ℓ_p` Balls with Axis-Aligned Boxes -/

section TransformedLpBallInterBox

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Exact Infimal-Convolution Identity for `transformedLpBall p L ρ ∩ Set.boxSet l h`**:
for `1 ≤ p`, invertible `L`, `0 ≤ ρ`, and a full-dimensional box containing `0`
(`∀ j, l j ≤ 0 ∧ 0 ≤ h j ∧ l j < h j`), there exists `w : ι → ℝ` such that
`supportFun (transformedLpBall p L ρ ∩ Set.boxSet l h) a =
  supportFun (transformedLpBall p L ρ) w + supportFun (Set.boxSet l h) (a - w)`. -/
theorem exists_supportFun_inter_transformedLpBall_boxSet_eq_add {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {L : Matrix ι ι ℝ} (hL : IsUnit L.det) {ρ : ℝ} (hρ : 0 ≤ ρ) {l h : ι → ℝ}
    (hlh : ∀ j, l j ≤ 0 ∧ 0 ≤ h j ∧ l j < h j) (a : ι → ℝ) :
    ∃ w : ι → ℝ,
      supportFun (transformedLpBall p L ρ ∩ Set.boxSet l h) a =
        supportFun (transformedLpBall p L ρ) w + supportFun (Set.boxSet l h) (a - w) := by
  have h0_box : (0 : ι → ℝ) ∈ Set.boxSet l h :=
    Set.mem_boxSet_iff.mpr fun j ↦ ⟨(hlh j).1, (hlh j).2.1⟩
  by_cases hρ0 : ρ = 0
  · subst hρ0
    have hball0 : transformedLpBall p L 0 = {0} := transformedLpBall_zero_eq_singleton hL
    have hinter0 : transformedLpBall p L 0 ∩ Set.boxSet l h = {0} := by
      rw [hball0]
      ext x
      simp only [mem_inter_iff, mem_singleton_iff]
      exact ⟨fun hx ↦ hx.1, fun hx ↦ ⟨hx, hx ▸ h0_box⟩⟩
    refine ⟨a, ?_⟩
    rw [hinter0, hball0, sub_self, supportFun_singleton_zero,
      supportFun_zero_dir ⟨0, h0_box⟩, add_zero]
  · have hρ_pos : 0 < ρ := lt_of_le_of_ne hρ (Ne.symm hρ0)
    let c : ι → ℝ := fun j ↦ (l j + h j) / 2
    let N : ℝ := ‖WithLp.toLp p (L⁻¹ *ᵥ c)‖
    let t : ℝ := min 1 (ρ / (N + 1))
    have hN_nonneg : 0 ≤ N := norm_nonneg _
    have hN1_pos : 0 < N + 1 := by linarith
    have ht_pos : 0 < t := lt_min zero_lt_one (div_pos hρ_pos hN1_pos)
    have ht_le_one : t ≤ 1 := min_le_left _ _
    have ht_le_div : t ≤ ρ / (N + 1) := min_le_right _ _
    have htc_ball : t • c ∈ transformedLpBall p L ρ := by
      rw [mem_transformedLpBall_iff, mulVec_smul]
      have hsmul : WithLp.toLp p (t • (L⁻¹ *ᵥ c)) = t • WithLp.toLp p (L⁻¹ *ᵥ c) := rfl
      rw [hsmul, norm_smul, Real.norm_of_nonneg ht_pos.le]
      have hmul : t * (N + 1) ≤ ρ := (le_div_iff₀ hN1_pos).mp ht_le_div
      have hle_N : t * N ≤ t * (N + 1) := by nlinarith
      exact hle_N.trans hmul
    have htc_int : t • c ∈ interior (Set.boxSet l h) := by
      rw [mem_interior_boxSet_iff]
      intro j
      obtain ⟨hl0, hh0, hlt⟩ := hlh j
      have hcj_lo : l j < c j := by dsimp [c]; linarith
      have hcj_hi : c j < h j := by dsimp [c]; linarith
      simp only [Pi.smul_apply, smul_eq_mul]
      constructor <;> nlinarith
    exact exists_supportFun_inter_eq_add (convex_transformedLpBall L ρ) (Set.convex_boxSet l h)
      (isCompact_transformedLpBall hL ρ) (isCompact_boxSet l h) ⟨t • c, htc_ball, htc_int⟩ a

/-- Exact constraint reformulation for `transformedLpBall p L ρ ∩ Set.boxSet l h`:
for `1 ≤ p`, invertible `L`, `0 ≤ ρ`, and a full-dimensional box containing `0`,
`supportFun (transformedLpBall p L ρ ∩ Set.boxSet l h) a ≤ b` if and only if there exists
`w : ι → ℝ` with
`supportFun (transformedLpBall p L ρ) w + supportFun (Set.boxSet l h) (a - w) ≤ b`. -/
theorem supportFun_inter_transformedLpBall_boxSet_le_iff_exists {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {L : Matrix ι ι ℝ} (hL : IsUnit L.det) {ρ : ℝ} (hρ : 0 ≤ ρ) {l h : ι → ℝ}
    (hlh : ∀ j, l j ≤ 0 ∧ 0 ≤ h j ∧ l j < h j) (a : ι → ℝ) (b : ℝ) :
    supportFun (transformedLpBall p L ρ ∩ Set.boxSet l h) a ≤ b ↔
      ∃ w : ι → ℝ,
        supportFun (transformedLpBall p L ρ) w + supportFun (Set.boxSet l h) (a - w) ≤ b := by
  have hne : (transformedLpBall p L ρ ∩ Set.boxSet l h).Nonempty :=
    ⟨0, zero_mem_transformedLpBall (p := p) hρ,
      Set.mem_boxSet_iff.mpr fun j ↦ ⟨(hlh j).1, (hlh j).2.1⟩⟩
  constructor
  · intro hle
    obtain ⟨w, hw⟩ :=
      exists_supportFun_inter_transformedLpBall_boxSet_eq_add (p := p) hL hρ hlh a
    exact ⟨w, hw ▸ hle⟩
  · rintro ⟨w, hw⟩
    have hbdd₁ := bddAbove_dotProduct_image_of_isCompact
      (isCompact_transformedLpBall (p := p) hL ρ) w
    have hbdd₂ := bddAbove_dotProduct_image_of_isCompact (isCompact_boxSet l h) (a - w)
    exact (supportFun_inter_le_add hne hbdd₁ hbdd₂).trans hw

/-- Explicit LP reformulation for the intersection of a transformed `ℓ₁` ball and an axis-aligned
box `Set.boxSet l h` containing `0` in its closure with nonempty interior. -/
theorem supportFun_inter_transformedLpBall_one_boxSet_le_iff {L : Matrix ι ι ℝ} (hL : IsUnit L.det)
    {ρ : ℝ} (hρ : 0 ≤ ρ) {l h : ι → ℝ} (hlh : ∀ j, l j ≤ 0 ∧ 0 ≤ h j ∧ l j < h j)
    (a : ι → ℝ) (b : ℝ) :
    supportFun (transformedLpBall 1 L ρ ∩ Set.boxSet l h) a ≤ b ↔
      ∃ w : ι → ℝ,
        ρ * ‖WithLp.toLp ∞ (Lᵀ *ᵥ w)‖ +
          ∑ j : ι, (max ((a - w) j) 0 * h j + min ((a - w) j) 0 * l j) ≤ b := by
  rw [supportFun_inter_transformedLpBall_boxSet_le_iff_exists hL hρ hlh a b]
  have hle : ∀ j, l j ≤ h j := fun j ↦ (hlh j).2.2.le
  refine exists_congr fun w ↦ ?_
  rw [supportFun_transformedLpBall_one hL hρ w, supportFun_boxSet_eq_pos_neg hle (a - w)]

/-- Explicit SOCP reformulation for the intersection of a transformed `ℓ₂` ellipsoid and an
axis-aligned box `Set.boxSet l h` containing `0` in its closure with nonempty interior. -/
theorem supportFun_inter_transformedLpBall_two_boxSet_le_iff {L : Matrix ι ι ℝ} (hL : IsUnit L.det)
    {ρ : ℝ} (hρ : 0 ≤ ρ) {l h : ι → ℝ} (hlh : ∀ j, l j ≤ 0 ∧ 0 ≤ h j ∧ l j < h j)
    (a : ι → ℝ) (b : ℝ) :
    supportFun (transformedLpBall 2 L ρ ∩ Set.boxSet l h) a ≤ b ↔
      ∃ w : ι → ℝ,
        ρ * ‖WithLp.toLp 2 (Lᵀ *ᵥ w)‖ +
          ∑ j : ι, (max ((a - w) j) 0 * h j + min ((a - w) j) 0 * l j) ≤ b := by
  rw [supportFun_inter_transformedLpBall_boxSet_le_iff_exists hL hρ hlh a b]
  have hle : ∀ j, l j ≤ h j := fun j ↦ (hlh j).2.2.le
  refine exists_congr fun w ↦ ?_
  rw [supportFun_transformedLpBall_two hL hρ w, supportFun_boxSet_eq_pos_neg hle (a - w)]

/-- Explicit LP reformulation for the intersection of a transformed `ℓ∞` ball and an axis-aligned
box `Set.boxSet l h` containing `0` in its closure with nonempty interior. -/
theorem supportFun_inter_transformedLpBall_top_boxSet_le_iff {L : Matrix ι ι ℝ} (hL : IsUnit L.det)
    {ρ : ℝ} (hρ : 0 ≤ ρ) {l h : ι → ℝ} (hlh : ∀ j, l j ≤ 0 ∧ 0 ≤ h j ∧ l j < h j)
    (a : ι → ℝ) (b : ℝ) :
    supportFun (transformedLpBall ∞ L ρ ∩ Set.boxSet l h) a ≤ b ↔
      ∃ w : ι → ℝ,
        ρ * ‖WithLp.toLp 1 (Lᵀ *ᵥ w)‖ +
          ∑ j : ι, (max ((a - w) j) 0 * h j + min ((a - w) j) 0 * l j) ≤ b := by
  rw [supportFun_inter_transformedLpBall_boxSet_le_iff_exists hL hρ hlh a b]
  have hle : ∀ j, l j ≤ h j := fun j ↦ (hlh j).2.2.le
  refine exists_congr fun w ↦ ?_
  rw [supportFun_transformedLpBall_top hL hρ w, supportFun_boxSet_eq_pos_neg hle (a - w)]

end TransformedLpBallInterBox

/-! ### Nontrivial Witness on `Fin 2` -/

section Witnesses

/-- Non-degenerate witness on `Fin 2 → ℝ`: intersecting the `ℓ₁` ball of radius `2` (with `L = I`)
and the box `[-1, 1] × [-1, 1]` in direction `a = ![1, 2]` gives support value `3`, attained via
infimal convolution at `w = 0`. -/
theorem exists_supportFun_inter_witness_fin2 :
    let S₁ : Set (Fin 2 → ℝ) := transformedLpBall 1 (1 : Matrix (Fin 2) (Fin 2) ℝ) 2
    let S₂ : Set (Fin 2 → ℝ) := Set.boxSet ![-1, -1] ![1, 1]
    let a : Fin 2 → ℝ := ![1, 2]
    supportFun (S₁ ∩ S₂) a = 3 ∧
      ∃ w : Fin 2 → ℝ, supportFun S₁ w + supportFun S₂ (a - w) = 3 := by
  intro S₁ S₂ a
  have hlh : ∀ j : Fin 2, (![-1, -1] : Fin 2 → ℝ) j ≤ (![1, 1] : Fin 2 → ℝ) j := by
    intro j; fin_cases j <;> norm_num
  have hmem : (![1, 1] : Fin 2 → ℝ) ∈ S₁ ∩ S₂ := by
    refine ⟨?_, Set.mem_boxSet_iff.mpr fun j ↦ by fin_cases j <;> norm_num⟩
    simp only [S₁, mem_transformedLpBall_iff, inv_one, one_mulVec, PiLp.norm_eq_of_L1,
      Fin.sum_univ_two, Real.norm_eq_abs]
    norm_num
  have hS₁_ne : (S₁ ∩ S₂).Nonempty := ⟨![1, 1], hmem⟩
  have hS₁_cpt : IsCompact S₁ := isCompact_transformedLpBall (p := 1) (by simp) 2
  have hS₂_cpt : IsCompact S₂ := isCompact_boxSet ![-1, -1] ![1, 1]
  have hbdd := bddAbove_dotProduct_image_of_isCompact (hS₁_cpt.inter_right hS₂_cpt.isClosed) a
  have hval : supportFun (S₁ ∩ S₂) a = 3 := by
    apply le_antisymm
    · rw [supportFun_le_iff hS₁_ne hbdd]
      rintro ξ ⟨_, hξ₂⟩
      have hξ₂' := Set.mem_boxSet_iff.mp hξ₂
      have h0 := (hξ₂' 0).2
      have h1 := (hξ₂' 1).2
      simp only [dotProduct, Fin.sum_univ_two, a]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1 ⊢
      linarith
    · have hdot : dotProduct a (![1, 1] : Fin 2 → ℝ) = 3 := by
        simp [dotProduct, Fin.sum_univ_two, a]; norm_num
      rw [← hdot]
      exact dotProduct_le_supportFun hbdd hmem
  refine ⟨hval, 0, ?_⟩
  have h1 : supportFun S₁ 0 = 0 :=
    supportFun_zero_dir ⟨0, zero_mem_transformedLpBall (by norm_num)⟩
  have h2 : supportFun S₂ (a - 0) = 3 := by
    rw [sub_zero, supportFun_boxSet_eq_pos_neg hlh]
    simp [Fin.sum_univ_two, a]
    norm_num
  linarith

end Witnesses

end PaperLib.Optimization.RobustCounterpart
