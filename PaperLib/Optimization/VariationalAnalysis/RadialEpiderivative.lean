module

public import PaperLib.Optimization.VariationalAnalysis.RadialCone
public import PaperLib.Optimization.VariationalAnalysis.HorizonClarke

import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Radial Epiderivatives and Lower Lipschitz Continuity

This module develops the radial epiderivative `VariationalAnalysis.radialEpideriv` of an
extended-real functional `f : E → EReal` at `x₀ : E` via the closed radial cone to its epigraph,
together with radial epidifferentiability, lower Lipschitz continuity, global optimality, and
Lipschitz difference-quotient representation:

1. **Definitions**: `radialEpideriv`, `IsRadiallyEpidifferentiableAt`, and `IsLowerLipschitzAt`,
   guarded at infinite base values `f x₀ = ⊥` or `f x₀ = ⊤`.
2. **Epigraph identity, closedness, and homogeneity**:
   `epigraph_radialEpideriv_eq_closedRadialCone`, `isClosed_epigraph_radialEpideriv`,
   `lowerSemicontinuous_radialEpideriv`, `radialEpideriv_le_sub`,
   `coe_toReal_add_radialEpideriv_le`, `radialEpideriv_smul_of_pos`,
   `radialEpideriv_zero_right_eq_zero`, and Kasimbeyli's epigraph-sandwich existence criterion
   (`isRadiallyEpidifferentiableAt_of_epigraph_sandwich`,
   `radialEpideriv_eq_sInf_of_epigraph_sandwich`).
3. **Global optimality and Lipschitz difference-quotient formula**:
   `isMinOn_univ_iff_forall_nonneg_radialEpideriv` and `radialEpideriv_eq_iInf_of_lipschitz`.
4. **Nontrivial witnesses**: `x ↦ |x|` at `0` (`radialEpideriv_abs_zero`,
   `isRadiallyEpidifferentiableAt_abs_zero`) and `x ↦ -Real.sqrt |x|` at `0`
   (`continuousAt_neg_sqrt_abs_zero`, `radialEpideriv_neg_sqrt_abs_zero_one`,
   `not_isRadiallyEpidifferentiableAt_neg_sqrt_abs_zero`,
   `not_isLowerLipschitzAt_neg_sqrt_abs_zero`).

All declarations are proved under standard Lean axioms.

## Main declarations

- `VariationalAnalysis.radialEpideriv`, `VariationalAnalysis.radialEpideriv_def`,
  `VariationalAnalysis.radialEpideriv_eq_sInf`, `VariationalAnalysis.radialEpideriv_of_eq_bot`,
  `VariationalAnalysis.radialEpideriv_of_eq_top`, `VariationalAnalysis.radialEpideriv_coe`.
- `VariationalAnalysis.IsRadiallyEpidifferentiableAt`,
  `VariationalAnalysis.isRadiallyEpidifferentiableAt_def`,
  `VariationalAnalysis.isRadiallyEpidifferentiableAt_iff`.
- `VariationalAnalysis.IsLowerLipschitzAt`, `VariationalAnalysis.isLowerLipschitzAt_def`,
  `VariationalAnalysis.isLowerLipschitzAt_iff`, `VariationalAnalysis.IsLowerLipschitzAt.coe_iff`.
- `VariationalAnalysis.epigraph_radialEpideriv_eq_closedRadialCone`,
  `VariationalAnalysis.radialEpideriv_le_iff`,
  `VariationalAnalysis.isClosed_epigraph_radialEpideriv`,
  `VariationalAnalysis.lowerSemicontinuous_radialEpideriv`,
  `VariationalAnalysis.radialEpideriv_le_sub`,
  `VariationalAnalysis.coe_toReal_add_radialEpideriv_le`,
  `VariationalAnalysis.radialEpideriv_smul_of_pos`,
  `VariationalAnalysis.radialEpideriv_zero_right_le`,
  `VariationalAnalysis.radialEpideriv_zero_right_eq_zero`,
  `VariationalAnalysis.isRadiallyEpidifferentiableAt_of_epigraph_sandwich`,
  `VariationalAnalysis.radialEpideriv_eq_sInf_of_epigraph_sandwich`.
- `VariationalAnalysis.isMinOn_univ_iff_forall_nonneg_radialEpideriv`,
  `VariationalAnalysis.radialEpideriv_eq_iInf_of_lipschitz`.
- `VariationalAnalysis.radialEpideriv_abs_zero`,
  `VariationalAnalysis.isRadiallyEpidifferentiableAt_abs_zero`,
  `VariationalAnalysis.continuousAt_neg_sqrt_abs_zero`,
  `VariationalAnalysis.radialEpideriv_neg_sqrt_abs_zero_one`,
  `VariationalAnalysis.not_isRadiallyEpidifferentiableAt_neg_sqrt_abs_zero`,
  `VariationalAnalysis.not_isLowerLipschitzAt_neg_sqrt_abs_zero`.

## References

* Gulcin Dinc Yalcin, Refail Kasimbeyli, *On radially epidifferentiable functions and regularity
  conditions in nonconvex optimization*, arXiv:2209.02118 (2022) (source licensed under CC BY
  4.0).
-/

@[expose] public section

open Filter Set
open scoped Topology NNReal

namespace VariationalAnalysis

/-! ### Private Helpers -/

private noncomputable def erealPosMulOrderIso {c : ℝ} (hc : 0 < c) : EReal ≃o EReal where
  toFun z := (c : EReal) * z
  invFun z := ((c⁻¹ : ℝ) : EReal) * z
  left_inv z := by
    change ((c⁻¹ : ℝ) : EReal) * ((c : EReal) * z) = z
    induction z with
    | bot => rw [EReal.coe_mul_bot_of_pos hc, EReal.coe_mul_bot_of_pos (inv_pos.mpr hc)]
    | top => rw [EReal.coe_mul_top_of_pos hc, EReal.coe_mul_top_of_pos (inv_pos.mpr hc)]
    | coe r => rw [← EReal.coe_mul, ← EReal.coe_mul, ← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]
  right_inv z := by
    change (c : EReal) * (((c⁻¹ : ℝ) : EReal) * z) = z
    induction z with
    | bot => rw [EReal.coe_mul_bot_of_pos (inv_pos.mpr hc), EReal.coe_mul_bot_of_pos hc]
    | top => rw [EReal.coe_mul_top_of_pos (inv_pos.mpr hc), EReal.coe_mul_top_of_pos hc]
    | coe r => rw [← EReal.coe_mul, ← EReal.coe_mul, ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]
  map_rel_iff' {a b} := by
    change (c : EReal) * a ≤ (c : EReal) * b ↔ a ≤ b
    have hc' : (0 : EReal) < (c : EReal) := EReal.coe_pos.mpr hc
    rw [← EReal.div_le_iff_le_mul hc' (EReal.coe_ne_top c), ← EReal.mul_div,
      EReal.mul_div_cancel (EReal.coe_ne_bot c) (EReal.coe_ne_top c) hc'.ne']

private lemma lowerSemicontinuous_of_isClosed_epigraph {E : Type*} [TopologicalSpace E]
    {g : E → EReal} (hg : IsClosed (epigraph g)) : LowerSemicontinuous g := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro b
  induction b with
  | top => simp only [Set.Iic_top, Set.preimage_univ]; exact isClosed_univ
  | coe r =>
    have hpre : g ⁻¹' Iic (r : EReal) = (fun x : E ↦ (x, r)) ⁻¹' epigraph g := by
      ext x; simp [mem_epigraph_iff]
    rw [hpre]; exact hg.preimage (continuous_id.prodMk continuous_const)
  | bot =>
    have hpre :
        g ⁻¹' Iic (⊥ : EReal) = ⋂ n : ℕ, (fun x : E ↦ (x, (-(n : ℝ)))) ⁻¹' epigraph g := by
      ext x
      simp only [mem_preimage, mem_Iic, mem_iInter, mem_epigraph_iff, le_bot_iff]
      refine ⟨fun hx _ ↦ hx ▸ bot_le, fun hx ↦ (EReal.eq_bot_iff_forall_lt _).mpr fun y ↦ ?_⟩
      obtain ⟨n, _⟩ := exists_nat_gt (-y)
      exact (hx n).trans_lt (EReal.coe_lt_coe_iff.mpr (by linarith))
    rw [hpre]; exact isClosed_iInter fun n ↦ hg.preimage (continuous_id.prodMk continuous_const)

private lemma mem_closedRadialCone_epigraph_upward {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] {f : E → EReal} {x₀ h : E} (hbot : f x₀ ≠ ⊥) (htop : f x₀ ≠ ⊤)
    {y y' : ℝ} (hy : (h, y) ∈ closedRadialCone (epigraph f) (x₀, (f x₀).toReal))
    (hy' : y ≤ y') :
    (h, y') ∈ closedRadialCone (epigraph f) (x₀, (f x₀).toReal) := by
  let g : E × ℝ → E × ℝ := fun p ↦ (p.1, p.2 + (y' - y))
  have hg : Continuous g := continuous_fst.prodMk (continuous_snd.add continuous_const)
  have hx₀_epi : (x₀, (f x₀).toReal + 1) ∈ epigraph f := by
    rw [mem_epigraph_iff, EReal.coe_add, EReal.coe_one, EReal.coe_toReal htop hbot]
    exact le_add_of_le_of_nonneg le_rfl zero_le_one
  have himg : g (h, y) ∈ closedRadialCone (epigraph f) (x₀, (f x₀).toReal) := by
    refine map_mem_closure hg hy ?_
    rintro _ ⟨c, p, hc, hp, rfl⟩
    by_cases hc0 : c = 0
    · refine ⟨y' - y, (x₀, (f x₀).toReal + 1), sub_nonneg.mpr hy', hx₀_epi, ?_⟩
      ext <;> simp [g, hc0]
    · have hp' : (p.1, p.2 + (y' - y) / c) ∈ epigraph f := by
        rw [mem_epigraph_iff] at hp ⊢
        exact hp.trans (EReal.coe_le_coe_iff.mpr (by linarith [div_nonneg (sub_nonneg.mpr hy') hc]))
      refine ⟨c, (p.1, p.2 + (y' - y) / c), hc, hp', ?_⟩
      ext
      · simp [g]
      · change c * (p.2 - (f x₀).toReal) + (y' - y) = c * (p.2 + (y' - y) / c - (f x₀).toReal)
        field_simp [hc0]; ring
  simpa [g, add_sub_cancel] using himg

private lemma exists_seq_of_mem_closedRadialCone_epigraph {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → EReal} {x₀ h : E} {y : ℝ}
    (hy : (h, y) ∈ closedRadialCone (epigraph f) (x₀, (f x₀).toReal)) :
    ∃ (l : ℕ → ℝ) (p : ℕ → E × ℝ), (∀ n, 0 < l n) ∧
      (∀ n, f (p n).1 ≤ ((p n).2 : EReal)) ∧
      Tendsto (fun n ↦ l n • ((p n).1 - x₀)) atTop (𝓝 h) ∧
      Tendsto (fun n ↦ l n * ((p n).2 - (f x₀).toReal)) atTop (𝓝 y) := by
  rw [mem_closedRadialCone_iff_exists_seq] at hy
  rcases hy with ⟨l, p, hl, hp, hlim⟩
  exact ⟨l, p, hl, hp,
    ((continuous_fst.tendsto (h, y)).comp hlim).congr fun _ ↦ rfl,
    ((continuous_snd.tendsto (h, y)).comp hlim).congr fun _ ↦ rfl⟩

/-! ### Core Definitions and API -/

section Definitions

section RadialEpiderivDef

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]

/-- The radial epiderivative of `f : E → EReal` at `x₀ : E` in direction `h : E`, guarded to
return `⊤` when `f x₀ = ⊥` or `f x₀ = ⊤`, and otherwise defined as the `EReal` infimum of
heights `y : ℝ` with `(h, y) ∈ closedRadialCone (epigraph f) (x₀, (f x₀).toReal)`. -/
noncomputable def radialEpideriv (f : E → EReal) (x₀ h : E) : EReal :=
  sInf {z : EReal | f x₀ ≠ ⊥ ∧ f x₀ ≠ ⊤ ∧
    ∃ y : ℝ, z = (y : EReal) ∧
      (h, y) ∈ closedRadialCone (epigraph f) (x₀, (f x₀).toReal)}

/-- Definitional unfolding of `VariationalAnalysis.radialEpideriv`. -/
theorem radialEpideriv_def (f : E → EReal) :
    radialEpideriv f = fun x₀ h ↦
      sInf {z : EReal | f x₀ ≠ ⊥ ∧ f x₀ ≠ ⊤ ∧
        ∃ y : ℝ, z = (y : EReal) ∧
          (h, y) ∈ closedRadialCone (epigraph f) (x₀, (f x₀).toReal)} := rfl

/-- At a finite point `f x₀ ≠ ⊥` and `f x₀ ≠ ⊤`, `radialEpideriv f x₀ h` is the infimum of
`(y : EReal)` over all `y : ℝ` with `(h, y) ∈ closedRadialCone (epigraph f) (x₀, (f x₀).toReal)`.
-/
theorem radialEpideriv_eq_sInf {f : E → EReal} {x₀ : E} (hbot : f x₀ ≠ ⊥) (htop : f x₀ ≠ ⊤)
    (h : E) :
    radialEpideriv f x₀ h =
      sInf {z : EReal | ∃ y : ℝ, z = (y : EReal) ∧
        (h, y) ∈ closedRadialCone (epigraph f) (x₀, (f x₀).toReal)} := by
  change sInf _ = _
  congr 1; ext z; simp [hbot, htop]

/-- Where `f x₀ = ⊥`, `radialEpideriv f x₀ h` defaults to `⊤`. -/
@[simp]
theorem radialEpideriv_of_eq_bot {f : E → EReal} {x₀ : E} (hx : f x₀ = ⊥) (h : E) :
    radialEpideriv f x₀ h = ⊤ := by simp [radialEpideriv, hx]

/-- Where `f x₀ = ⊤`, `radialEpideriv f x₀ h` defaults to `⊤`. -/
@[simp]
theorem radialEpideriv_of_eq_top {f : E → EReal} {x₀ : E} (hx : f x₀ = ⊤) (h : E) :
    radialEpideriv f x₀ h = ⊤ := by simp [radialEpideriv, hx]

/-- Specialization of `radialEpideriv` to a real-valued function `f : E → ℝ` coerced to `EReal`.
-/
theorem radialEpideriv_coe (f : E → ℝ) (x₀ h : E) :
    radialEpideriv (fun z ↦ (f z : EReal)) x₀ h =
      sInf {z : EReal | ∃ y : ℝ, z = (y : EReal) ∧
        (h, y) ∈ closedRadialCone (epigraph (fun z ↦ (f z : EReal))) (x₀, f x₀)} := by
  simpa only [EReal.toReal_coe] using
    radialEpideriv_eq_sInf (f := fun z ↦ (f z : EReal))
      (EReal.coe_ne_bot _) (EReal.coe_ne_top _) h

/-- A function `f : E → EReal` is radially epidifferentiable at `x₀ : E` if `f x₀` is finite
and `radialEpideriv f x₀ h` is finite for every direction `h : E`. -/
def IsRadiallyEpidifferentiableAt (f : E → EReal) (x₀ : E) : Prop :=
  f x₀ ≠ ⊥ ∧ f x₀ ≠ ⊤ ∧ ∀ h : E, radialEpideriv f x₀ h ≠ ⊥ ∧ radialEpideriv f x₀ h ≠ ⊤

/-- Definitional unfolding of `VariationalAnalysis.IsRadiallyEpidifferentiableAt`. -/
theorem isRadiallyEpidifferentiableAt_def (f : E → EReal) (x₀ : E) :
    IsRadiallyEpidifferentiableAt f x₀ =
      (f x₀ ≠ ⊥ ∧ f x₀ ≠ ⊤ ∧
        ∀ h : E, radialEpideriv f x₀ h ≠ ⊥ ∧ radialEpideriv f x₀ h ≠ ⊤) := rfl

/-- Logical characterization of `VariationalAnalysis.IsRadiallyEpidifferentiableAt`. -/
@[simp, grind =]
theorem isRadiallyEpidifferentiableAt_iff {f : E → EReal} {x₀ : E} :
    IsRadiallyEpidifferentiableAt f x₀ ↔
      f x₀ ≠ ⊥ ∧ f x₀ ≠ ⊤ ∧
        ∀ h : E, radialEpideriv f x₀ h ≠ ⊥ ∧ radialEpideriv f x₀ h ≠ ⊤ := Iff.rfl

/-- Radial epidifferentiability at `x₀` implies `f x₀ ≠ ⊥`. -/
theorem IsRadiallyEpidifferentiableAt.ne_bot {f : E → EReal} {x₀ : E}
    (hf : IsRadiallyEpidifferentiableAt f x₀) : f x₀ ≠ ⊥ := hf.1

/-- Radial epidifferentiability at `x₀` implies `f x₀ ≠ ⊤`. -/
theorem IsRadiallyEpidifferentiableAt.ne_top {f : E → EReal} {x₀ : E}
    (hf : IsRadiallyEpidifferentiableAt f x₀) : f x₀ ≠ ⊤ := hf.2.1

/-- Radial epidifferentiability at `x₀` implies `radialEpideriv f x₀ h ≠ ⊥` for all `h`. -/
theorem IsRadiallyEpidifferentiableAt.radialEpideriv_ne_bot {f : E → EReal} {x₀ : E}
    (hf : IsRadiallyEpidifferentiableAt f x₀) (h : E) : radialEpideriv f x₀ h ≠ ⊥ := (hf.2.2 h).1

/-- Radial epidifferentiability at `x₀` implies `radialEpideriv f x₀ h ≠ ⊤` for all `h`. -/
theorem IsRadiallyEpidifferentiableAt.radialEpideriv_ne_top {f : E → EReal} {x₀ : E}
    (hf : IsRadiallyEpidifferentiableAt f x₀) (h : E) : radialEpideriv f x₀ h ≠ ⊤ := (hf.2.2 h).2

end RadialEpiderivDef

section LowerLipschitzDef

variable {E : Type*} [SeminormedAddCommGroup E]

/-- A function `f : E → EReal` is lower Lipschitz at `x₀ : E` if `f x₀` is finite and there
exists `L > 0` such that `(f x₀).toReal - L * ‖x - x₀‖ ≤ f x` for all `x : E`. -/
def IsLowerLipschitzAt (f : E → EReal) (x₀ : E) : Prop :=
  f x₀ ≠ ⊥ ∧ f x₀ ≠ ⊤ ∧
    ∃ L : ℝ, 0 < L ∧ ∀ x : E, (((f x₀).toReal - L * ‖x - x₀‖ : ℝ) : EReal) ≤ f x

/-- Definitional unfolding of `VariationalAnalysis.IsLowerLipschitzAt`. -/
theorem isLowerLipschitzAt_def (f : E → EReal) (x₀ : E) :
    IsLowerLipschitzAt f x₀ =
      (f x₀ ≠ ⊥ ∧ f x₀ ≠ ⊤ ∧
        ∃ L : ℝ, 0 < L ∧ ∀ x : E, (((f x₀).toReal - L * ‖x - x₀‖ : ℝ) : EReal) ≤ f x) := rfl

/-- Logical characterization of `VariationalAnalysis.IsLowerLipschitzAt`. -/
@[simp, grind =]
theorem isLowerLipschitzAt_iff {f : E → EReal} {x₀ : E} :
    IsLowerLipschitzAt f x₀ ↔
      f x₀ ≠ ⊥ ∧ f x₀ ≠ ⊤ ∧
        ∃ L : ℝ, 0 < L ∧ ∀ x : E, (((f x₀).toReal - L * ‖x - x₀‖ : ℝ) : EReal) ≤ f x := Iff.rfl

/-- Real-valued characterization of `VariationalAnalysis.IsLowerLipschitzAt` for `f : E → ℝ`. -/
theorem IsLowerLipschitzAt.coe_iff {f : E → ℝ} {x₀ : E} :
    IsLowerLipschitzAt (fun z ↦ (f z : EReal)) x₀ ↔
      ∃ L : ℝ, 0 < L ∧ ∀ x : E, f x₀ - L * ‖x - x₀‖ ≤ f x := by
  simp only [isLowerLipschitzAt_iff, ne_eq, EReal.coe_ne_bot, EReal.coe_ne_top,
    not_false_eq_true, true_and, EReal.toReal_coe, EReal.coe_le_coe_iff]

/-- Lower Lipschitzness at `x₀` implies `f x₀ ≠ ⊥`. -/
theorem IsLowerLipschitzAt.ne_bot {f : E → EReal} {x₀ : E}
    (hf : IsLowerLipschitzAt f x₀) : f x₀ ≠ ⊥ := hf.1

/-- Lower Lipschitzness at `x₀` implies `f x₀ ≠ ⊤`. -/
theorem IsLowerLipschitzAt.ne_top {f : E → EReal} {x₀ : E}
    (hf : IsLowerLipschitzAt f x₀) : f x₀ ≠ ⊤ := hf.2.1

/-- Lower Lipschitzness at `x₀` prevents `f` from taking the value `⊥` anywhere on `E`. -/
theorem IsLowerLipschitzAt.apply_ne_bot {f : E → EReal} {x₀ : E}
    (hf : IsLowerLipschitzAt f x₀) (x : E) : f x ≠ ⊥ :=
  let ⟨_, _, _, _, hL⟩ := hf
  ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) (hL x)

end LowerLipschitzDef

end Definitions

/-! ### Epigraph Identity, Closedness, Homogeneity, and Sandwich Criterion -/

section EpigraphAndHomogeneity

section Topological

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]

private lemma radialEpideriv_eq_bot_of_forall_mem {f : E → EReal} {x₀ h : E}
    (hbot : f x₀ ≠ ⊥) (htop : f x₀ ≠ ⊤)
    (hall : ∀ y : ℝ, (h, y) ∈ closedRadialCone (epigraph f) (x₀, (f x₀).toReal)) :
    radialEpideriv f x₀ h = ⊥ := by
  rw [EReal.eq_bot_iff_forall_lt]
  intro y
  have hle : radialEpideriv f x₀ h ≤ ((y - 1 : ℝ) : EReal) := by
    rw [radialEpideriv_eq_sInf hbot htop]; exact sInf_le ⟨y - 1, rfl, hall (y - 1)⟩
  exact hle.trans_lt (EReal.coe_lt_coe_iff.mpr (by linarith))

/-- At any finite point `f x₀ ≠ ⊥` and `f x₀ ≠ ⊤`, the epigraph of `radialEpideriv f x₀` equals
`closedRadialCone (epigraph f) (x₀, (f x₀).toReal)`. -/
theorem epigraph_radialEpideriv_eq_closedRadialCone {f : E → EReal} {x₀ : E}
    (hbot : f x₀ ≠ ⊥) (htop : f x₀ ≠ ⊤) :
    epigraph (radialEpideriv f x₀) = closedRadialCone (epigraph f) (x₀, (f x₀).toReal) := by
  ext ⟨h, y⟩
  rw [mem_epigraph_iff]
  constructor
  · intro hle
    let A : Set ℝ := {u : ℝ | (h, u) ∈ closedRadialCone (epigraph f) (x₀, (f x₀).toReal)}
    have hA_closed : IsClosed A :=
      (isClosed_closedRadialCone (epigraph f) (x₀, (f x₀).toReal)).preimage
        (continuous_const.prodMk continuous_id)
    have hex : ∀ n : ℕ, ∃ u ∈ A, u < y + 1 / ((n : ℝ) + 1) := fun n ↦ by
      have hlt : radialEpideriv f x₀ h < ((y + 1 / ((n : ℝ) + 1) : ℝ) : EReal) :=
        hle.trans_lt (EReal.coe_lt_coe_iff.mpr (lt_add_of_pos_right y (by positivity)))
      rw [radialEpideriv_eq_sInf hbot htop, sInf_lt_iff] at hlt
      rcases hlt with ⟨_, ⟨u, rfl, hu⟩, hzu⟩
      exact ⟨u, hu, EReal.coe_lt_coe_iff.mp hzu⟩
    by_cases hsome : ∃ u ∈ A, u ≤ y
    · rcases hsome with ⟨u, hu, huy⟩
      exact mem_closedRadialCone_epigraph_upward hbot htop hu huy
    · push Not at hsome
      choose u huA hu_lt using hex
      have hu_lim : Tendsto u atTop (𝓝 y) := by
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
          (fun n ↦ (hsome (u n) (huA n)).le) (fun n ↦ (hu_lt n).le)
        simpa only [add_zero] using
          tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      exact hA_closed.mem_of_tendsto hu_lim (Filter.Eventually.of_forall huA)
  · intro hmem; rw [radialEpideriv_eq_sInf hbot htop]; exact sInf_le ⟨y, rfl, hmem⟩

/-- Membership characterization in `closedRadialCone (epigraph f) (x₀, (f x₀).toReal)` via
`radialEpideriv`. -/
theorem radialEpideriv_le_iff {f : E → EReal} {x₀ h : E} (hbot : f x₀ ≠ ⊥) (htop : f x₀ ≠ ⊤)
    {y : ℝ} :
    radialEpideriv f x₀ h ≤ (y : EReal) ↔
      (h, y) ∈ closedRadialCone (epigraph f) (x₀, (f x₀).toReal) := by
  change (h, y) ∈ epigraph (radialEpideriv f x₀) ↔ _
  rw [epigraph_radialEpideriv_eq_closedRadialCone hbot htop]

/-- The epigraph of `radialEpideriv f x₀` is always closed in `E × ℝ`. -/
theorem isClosed_epigraph_radialEpideriv (f : E → EReal) (x₀ : E) :
    IsClosed (epigraph (radialEpideriv f x₀)) := by
  by_cases hbot : f x₀ = ⊥
  · rw [show epigraph (radialEpideriv f x₀) = ∅ by
      ext ⟨h, y⟩; simp [mem_epigraph_iff, radialEpideriv_of_eq_bot hbot]]
    exact isClosed_empty
  · by_cases htop : f x₀ = ⊤
    · rw [show epigraph (radialEpideriv f x₀) = ∅ by
        ext ⟨h, y⟩; simp [mem_epigraph_iff, radialEpideriv_of_eq_top htop]]
      exact isClosed_empty
    · rw [epigraph_radialEpideriv_eq_closedRadialCone hbot htop]
      exact isClosed_closedRadialCone _ _

/-- The directional function `h ↦ radialEpideriv f x₀ h` is always lower semicontinuous on `E`. -/
theorem lowerSemicontinuous_radialEpideriv (f : E → EReal) (x₀ : E) :
    LowerSemicontinuous (radialEpideriv f x₀) :=
  lowerSemicontinuous_of_isClosed_epigraph (isClosed_epigraph_radialEpideriv f x₀)

/-- Difference bound `radialEpideriv f x₀ (x - x₀) ≤ (f x).toReal - (f x₀).toReal` when both
`f x₀` and `f x` are finite. -/
theorem radialEpideriv_le_sub {f : E → EReal} {x₀ x : E}
    (hbot : f x₀ ≠ ⊥) (htop : f x₀ ≠ ⊤) (hx_bot : f x ≠ ⊥) (hx_top : f x ≠ ⊤) :
    radialEpideriv f x₀ (x - x₀) ≤ (((f x).toReal - (f x₀).toReal : ℝ) : EReal) := by
  rw [radialEpideriv_le_iff hbot htop]
  have hx_mem : (x, (f x).toReal) ∈ epigraph f := by
    rw [mem_epigraph_iff, EReal.coe_toReal hx_top hx_bot]
  simpa using sub_mem_closedRadialCone hx_mem (x₀, (f x₀).toReal)

/-- Global cone minorant `(f x₀).toReal + radialEpideriv f x₀ (x - x₀) ≤ f x`, valid for all
`x : E` including when `f x = ⊤` or `f x = ⊥`. -/
theorem coe_toReal_add_radialEpideriv_le {f : E → EReal} {x₀ : E}
    (hbot : f x₀ ≠ ⊥) (htop : f x₀ ≠ ⊤) (x : E) :
    ((f x₀).toReal : EReal) + radialEpideriv f x₀ (x - x₀) ≤ f x := by
  induction hx : f x with
  | top => exact le_top
  | bot =>
    have hbot_deriv : radialEpideriv f x₀ (x - x₀) = ⊥ :=
      radialEpideriv_eq_bot_of_forall_mem hbot htop fun y ↦ by
        have hx_mem : (x, (f x₀).toReal + y) ∈ epigraph f := by
          rw [mem_epigraph_iff, hx]; exact bot_le
        simpa using sub_mem_closedRadialCone hx_mem (x₀, (f x₀).toReal)
    rw [hbot_deriv, EReal.add_bot]
  | coe r =>
    have hsub := radialEpideriv_le_sub hbot htop (hx ▸ EReal.coe_ne_bot _) (hx ▸ EReal.coe_ne_top _)
    rw [hx, EReal.toReal_coe] at hsub
    calc
      ((f x₀).toReal : EReal) + radialEpideriv f x₀ (x - x₀)
          ≤ ((f x₀).toReal : EReal) + ((r - (f x₀).toReal : ℝ) : EReal) :=
        add_le_add le_rfl hsub
      _ = (r : EReal) := by rw [← EReal.coe_add]; congr 1; ring

/-- Real-valued difference bound `radialEpideriv (fun z ↦ (f z : EReal)) x₀ (x - x₀) ≤ f x - f x₀`
for `f : E → ℝ`. -/
theorem radialEpideriv_coe_le_sub (f : E → ℝ) (x₀ x : E) :
    radialEpideriv (fun z ↦ (f z : EReal)) x₀ (x - x₀) ≤ ((f x - f x₀ : ℝ) : EReal) := by
  simpa only [EReal.toReal_coe] using
    radialEpideriv_le_sub (f := fun z ↦ (f z : EReal))
      (EReal.coe_ne_bot _) (EReal.coe_ne_top _) (EReal.coe_ne_bot _) (EReal.coe_ne_top _)

/-- Real-valued cone minorant `(f x₀ : EReal) + radialEpideriv ... ≤ (f x : EReal)`. -/
theorem coe_add_radialEpideriv_coe_le (f : E → ℝ) (x₀ x : E) :
    (f x₀ : EReal) + radialEpideriv (fun z ↦ (f z : EReal)) x₀ (x - x₀) ≤ (f x : EReal) := by
  simpa only [EReal.toReal_coe] using
    coe_toReal_add_radialEpideriv_le (f := fun z ↦ (f z : EReal))
      (EReal.coe_ne_bot _) (EReal.coe_ne_top _) x

/-- Radial epidifferentiability at `x₀` precludes `f` from taking the value `⊥` anywhere on `E`. -/
theorem apply_ne_bot_of_isRadiallyEpidifferentiableAt {f : E → EReal} {x₀ : E}
    (hf : IsRadiallyEpidifferentiableAt f x₀) (x : E) : f x ≠ ⊥ := by
  refine ne_bot_of_le_ne_bot ?_ (coe_toReal_add_radialEpideriv_le hf.ne_bot hf.ne_top x)
  rw [EReal.add_ne_bot_iff]
  exact ⟨EReal.coe_ne_bot _, hf.radialEpideriv_ne_bot (x - x₀)⟩

/-- At direction `0`, `radialEpideriv f x₀ 0 ≤ 0` whenever `f x₀` is finite. -/
theorem radialEpideriv_zero_right_le {f : E → EReal} {x₀ : E}
    (hbot : f x₀ ≠ ⊥) (htop : f x₀ ≠ ⊤) : radialEpideriv f x₀ 0 ≤ 0 := by
  rw [← EReal.coe_zero, radialEpideriv_le_iff hbot htop]
  exact zero_mem_closedRadialCone ⟨(x₀, (f x₀).toReal), by
    rw [mem_epigraph_iff, EReal.coe_toReal htop hbot]⟩ (x₀, (f x₀).toReal)

/-- **Epigraph-sandwich existence criterion**: if `f x₀` is finite and there exist
`g₁, g₂ : E → ℝ` with `epigraph g₁ ⊆ closedRadialCone (epigraph f) (x₀, (f x₀).toReal) ⊆
epigraph g₂`, then `f` is radially epidifferentiable at `x₀`. -/
theorem isRadiallyEpidifferentiableAt_of_epigraph_sandwich {f : E → EReal} {x₀ : E}
    (hbot : f x₀ ≠ ⊥) (htop : f x₀ ≠ ⊤) {g₁ g₂ : E → ℝ}
    (h₁ : epigraph (fun z ↦ (g₁ z : EReal)) ⊆
      closedRadialCone (epigraph f) (x₀, (f x₀).toReal))
    (h₂ : closedRadialCone (epigraph f) (x₀, (f x₀).toReal) ⊆
      epigraph (fun z ↦ (g₂ z : EReal))) :
    IsRadiallyEpidifferentiableAt f x₀ := by
  refine ⟨hbot, htop, fun h ↦ ⟨?_, ?_⟩⟩
  · refine ne_bot_of_le_ne_bot (EReal.coe_ne_bot (g₂ h)) ?_
    rw [radialEpideriv_eq_sInf hbot htop]
    exact le_sInf fun z ⟨y, hy_eq, hy⟩ ↦ hy_eq ▸ h₂ hy
  · refine ne_top_of_le_ne_top (EReal.coe_ne_top (g₁ h)) ?_
    rw [radialEpideriv_le_iff hbot htop]
    exact h₁ (by simp [mem_epigraph_iff])

/-- Under the epigraph-sandwich hypotheses, `radialEpideriv f x₀ h` coincides with the real
infimum `sInf {y : ℝ | (h, y) ∈ closedRadialCone (epigraph f) (x₀, (f x₀).toReal)}` coerced to
`EReal`. -/
theorem radialEpideriv_eq_sInf_of_epigraph_sandwich {f : E → EReal} {x₀ : E}
    (hbot : f x₀ ≠ ⊥) (htop : f x₀ ≠ ⊤) {g₁ g₂ : E → ℝ}
    (h₁ : epigraph (fun z ↦ (g₁ z : EReal)) ⊆
      closedRadialCone (epigraph f) (x₀, (f x₀).toReal))
    (h₂ : closedRadialCone (epigraph f) (x₀, (f x₀).toReal) ⊆
      epigraph (fun z ↦ (g₂ z : EReal))) (h : E) :
    radialEpideriv f x₀ h =
      ((sInf {y : ℝ | (h, y) ∈ closedRadialCone (epigraph f) (x₀, (f x₀).toReal)} : ℝ) :
        EReal) := by
  let A : Set ℝ := {y : ℝ | (h, y) ∈ closedRadialCone (epigraph f) (x₀, (f x₀).toReal)}
  have hAne : A.Nonempty := ⟨g₁ h, h₁ (by simp [mem_epigraph_iff])⟩
  have hAbdd : BddBelow A := ⟨g₂ h, fun y hy ↦ EReal.coe_le_coe_iff.mp (h₂ hy)⟩
  refine le_antisymm ?_ ?_
  · rw [← EReal.le_of_forall_lt_iff_le]
    intro r hr
    obtain ⟨y, hyA, hyr⟩ := (csInf_lt_iff hAbdd hAne).mp (EReal.coe_lt_coe_iff.mp hr)
    rw [radialEpideriv_eq_sInf hbot htop]
    refine (sInf_le ?_).trans (EReal.coe_le_coe hyr.le)
    exact ⟨y, rfl, hyA⟩
  · rw [radialEpideriv_eq_sInf hbot htop]
    refine le_sInf ?_
    rintro z ⟨y, rfl, hyA⟩
    exact EReal.coe_le_coe (csInf_le hAbdd hyA)

end Topological

section ContinuousSMul

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [ContinuousConstSMul ℝ E]

/-- Positive homogeneity of `radialEpideriv` in the direction argument:
`radialEpideriv f x₀ (c • h) = c * radialEpideriv f x₀ h` for `0 < c`. -/
theorem radialEpideriv_smul_of_pos (f : E → EReal) (x₀ h : E) {c : ℝ} (hc : 0 < c) :
    radialEpideriv f x₀ (c • h) = (c : EReal) * radialEpideriv f x₀ h := by
  by_cases hbot : f x₀ = ⊥
  · simp [hbot, EReal.coe_mul_top_of_pos hc]
  · by_cases htop : f x₀ = ⊤
    · simp [htop, EReal.coe_mul_top_of_pos hc]
    · rw [radialEpideriv_eq_sInf hbot htop, radialEpideriv_eq_sInf hbot htop]
      let iso := erealPosMulOrderIso hc
      let S := {z : EReal | ∃ y : ℝ, z = (y : EReal) ∧
        (h, y) ∈ closedRadialCone (epigraph f) (x₀, (f x₀).toReal)}
      have himg : {z : EReal | ∃ y : ℝ, z = (y : EReal) ∧
          (c • h, y) ∈ closedRadialCone (epigraph f) (x₀, (f x₀).toReal)} = iso '' S := by
        ext z
        constructor
        · rintro ⟨y, rfl, hy⟩
          refine ⟨((y / c : ℝ) : EReal), ⟨y / c, rfl, ?_⟩, ?_⟩
          · rw [← smul_mem_closedRadialCone_iff hc]
            convert hy using 1
            ext <;> simp [smul_eq_mul, mul_div_cancel₀ _ hc.ne']
          · change (c : EReal) * ((y / c : ℝ) : EReal) = (y : EReal)
            rw [← EReal.coe_mul, mul_div_cancel₀ _ hc.ne']
        · rintro ⟨w, ⟨y, rfl, hy⟩, rfl⟩
          refine ⟨c * y, rfl, ?_⟩
          rw [show (c • h, c * y) = c • (h, y) by ext <;> simp [smul_eq_mul]]
          exact smul_mem_closedRadialCone hy hc.le
      rw [himg, sInf_image, ← OrderIso.map_sInf]
      rfl

/-- Under `IsRadiallyEpidifferentiableAt f x₀`, `radialEpideriv f x₀ 0 = 0`. -/
theorem radialEpideriv_zero_right_eq_zero {f : E → EReal} {x₀ : E}
    (hf : IsRadiallyEpidifferentiableAt f x₀) : radialEpideriv f x₀ 0 = 0 := by
  have h2 : radialEpideriv f x₀ ((2 : ℝ) • (0 : E)) = (2 : EReal) * radialEpideriv f x₀ 0 :=
    radialEpideriv_smul_of_pos f x₀ 0 zero_lt_two
  rw [smul_zero] at h2
  set r : ℝ := (radialEpideriv f x₀ 0).toReal
  have hr : radialEpideriv f x₀ 0 = (r : EReal) :=
    (EReal.coe_toReal (hf.radialEpideriv_ne_top 0) (hf.radialEpideriv_ne_bot 0)).symm
  rw [hr, show (2 : EReal) = ((2 : ℝ) : EReal) from rfl, ← EReal.coe_mul,
    EReal.coe_eq_coe_iff] at h2
  rw [hr, show r = 0 by linarith, EReal.coe_zero]

end ContinuousSMul

end EpigraphAndHomogeneity

/-! ### Global Optimality and Lipschitz Difference-Quotient Representation -/

section OptimalityAndLipschitz

/-- Global optimality characterization: at a finite point `f x₀ ≠ ⊥` and `f x₀ ≠ ⊤`, `f` attains
its global minimum on `E` at `x₀` iff `0 ≤ radialEpideriv f x₀ h` for every `h : E`. -/
theorem isMinOn_univ_iff_forall_nonneg_radialEpideriv {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] {f : E → EReal} {x₀ : E} (hbot : f x₀ ≠ ⊥) (htop : f x₀ ≠ ⊤) :
    IsMinOn f univ x₀ ↔ ∀ h : E, 0 ≤ radialEpideriv f x₀ h := by
  rw [isMinOn_univ_iff]
  constructor
  · intro hmin h
    let C : Set (E × ℝ) := {p : E × ℝ | 0 ≤ p.2}
    have hC : IsClosed C := isClosed_le continuous_const continuous_snd
    have hsub : closedRadialCone (epigraph f) (x₀, (f x₀).toReal) ⊆ C := by
      refine closedRadialCone_subset_of_sub_mem hC
        (fun _ hc _ hv ↦ mul_nonneg hc hv) fun p hp ↦ ?_
      have hle : ((f x₀).toReal : EReal) ≤ (p.2 : EReal) := by
        rw [EReal.coe_toReal htop hbot]; exact (hmin p.1).trans hp
      simpa [C, sub_nonneg] using EReal.coe_le_coe_iff.mp hle
    rw [radialEpideriv_eq_sInf hbot htop]
    exact le_sInf fun z ⟨y, hy_eq, hy⟩ ↦ hy_eq ▸ EReal.coe_nonneg.mpr (hsub hy)
  · intro hge x
    calc
      f x₀ = ((f x₀).toReal : EReal) + 0 := by rw [EReal.coe_toReal htop hbot, add_zero]
      _ ≤ ((f x₀).toReal : EReal) + radialEpideriv f x₀ (x - x₀) :=
        add_le_add le_rfl (hge (x - x₀))
      _ ≤ f x := coe_toReal_add_radialEpideriv_le hbot htop x

/-- For a globally `K`-Lipschitz function `f : E → ℝ`, `radialEpideriv` equals the infimum of
forward difference quotients along the ray `h`. -/
theorem radialEpideriv_eq_iInf_of_lipschitz {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {K : ℝ≥0} {f : E → ℝ} (hf : LipschitzWith K f) (x₀ h : E) :
    radialEpideriv (fun z ↦ (f z : EReal)) x₀ h =
      ⨅ (t : {t : ℝ // 0 < t}), (((f (x₀ + t.val • h) - f x₀) / t.val : ℝ) : EReal) := by
  refine le_antisymm ?_ ?_
  · refine le_iInf fun ⟨t, ht⟩ ↦ ?_
    rw [radialEpideriv_le_iff (f := fun z ↦ (f z : EReal))
      (EReal.coe_ne_bot _) (EReal.coe_ne_top _), EReal.toReal_coe]
    have hp_mem : (x₀ + t • h, f (x₀ + t • h)) ∈ epigraph (fun z ↦ (f z : EReal)) := by
      simp [mem_epigraph_iff]
    have hsub : (t • h, f (x₀ + t • h) - f x₀) ∈
        closedRadialCone (epigraph (fun z ↦ (f z : EReal))) (x₀, f x₀) := by
      simpa only [Prod.mk_sub_mk, add_sub_cancel_left] using
        sub_mem_closedRadialCone hp_mem (x₀, f x₀)
    have hscaled := smul_mem_closedRadialCone hsub (inv_pos.mpr ht).le
    convert hscaled using 1
    ext
    · simp [smul_smul, inv_mul_cancel₀ ht.ne']
    · simp [smul_eq_mul, div_eq_inv_mul]
  · rw [radialEpideriv_coe]
    refine le_sInf ?_
    rintro z ⟨y, rfl, hy⟩
    obtain ⟨l, p, hl, hp, hp1, hp2⟩ := exists_seq_of_mem_closedRadialCone_epigraph hy
    simp only [EReal.toReal_coe] at hp2
    let a : ℕ → ℝ := fun n ↦ l n * ((p n).2 - f x₀) + (K : ℝ) * ‖h - l n • ((p n).1 - x₀)‖
    have ha_lim : Tendsto a atTop (𝓝 y) := by
      have h0 : Tendsto (fun n ↦ h - l n • ((p n).1 - x₀)) atTop (𝓝 (0 : E)) := by
        simpa only [sub_self] using (tendsto_const_nhds (x := h)).sub hp1
      have hnorm : Tendsto (fun n ↦ (K : ℝ) * ‖h - l n • ((p n).1 - x₀)‖) atTop (𝓝 0) := by
        simpa only [norm_zero, mul_zero] using (tendsto_const_nhds (x := (K : ℝ))).mul h0.norm
      simpa only [add_zero] using hp2.add hnorm
    have hle_a : ∀ n : ℕ,
        (⨅ (t : {t : ℝ // 0 < t}), (((f (x₀ + t.val • h) - f x₀) / t.val : ℝ) : EReal)) ≤
          (a n : EReal) := fun n ↦ by
      have hit := iInf_le (fun t : {t : ℝ // 0 < t} ↦
        (((f (x₀ + t.val • h) - f x₀) / t.val : ℝ) : EReal)) ⟨(l n)⁻¹, inv_pos.mpr (hl n)⟩
      refine hit.trans (EReal.coe_le_coe_iff.mpr ?_)
      have hlip : f (x₀ + (l n)⁻¹ • h) - f (p n).1 ≤
          (K : ℝ) * ‖(x₀ + (l n)⁻¹ • h) - (p n).1‖ := by
        have hdist := hf.dist_le_mul (x₀ + (l n)⁻¹ • h) (p n).1
        rw [Real.dist_eq, dist_eq_norm] at hdist
        exact (le_abs_self _).trans hdist
      have hnorm_eq : l n * ‖(x₀ + (l n)⁻¹ • h) - (p n).1‖ = ‖h - l n • ((p n).1 - x₀)‖ := by
        calc
          l n * ‖(x₀ + (l n)⁻¹ • h) - (p n).1‖
              = ‖l n • ((x₀ + (l n)⁻¹ • h) - (p n).1)‖ := by
            rw [norm_smul, Real.norm_of_nonneg (hl n).le]
          _ = ‖h - l n • ((p n).1 - x₀)‖ := by
            congr 1
            rw [smul_sub, smul_add, smul_smul, mul_inv_cancel₀ (hl n).ne', one_smul, smul_sub]
            abel
      have hfn : f (p n).1 ≤ (p n).2 := EReal.coe_le_coe_iff.mp (hp n)
      have hdiv : (f (x₀ + (l n)⁻¹ • h) - f x₀) / (l n)⁻¹ =
          l n * (f (x₀ + (l n)⁻¹ • h) - f x₀) := by rw [div_inv_eq_mul, mul_comm]
      rw [hdiv]
      calc
        l n * (f (x₀ + (l n)⁻¹ • h) - f x₀)
            = l n * ((f (x₀ + (l n)⁻¹ • h) - f (p n).1) + (f (p n).1 - f x₀)) := by ring
        _ ≤ l n * ((K : ℝ) * ‖(x₀ + (l n)⁻¹ • h) - (p n).1‖ + ((p n).2 - f x₀)) :=
          mul_le_mul_of_nonneg_left (add_le_add hlip (sub_le_sub_right hfn _)) (hl n).le
        _ = a n := by dsimp only [a]; rw [← hnorm_eq]; ring
    exact ge_of_tendsto (EReal.tendsto_coe.mpr ha_lim) (Filter.Eventually.of_forall hle_a)

end OptimalityAndLipschitz

/-! ### Nontrivial Witnesses -/

section Witnesses

/-- Witness 1: the radial epiderivative of `x ↦ |x|` at `0` in any direction `h : ℝ` is `|h|`. -/
theorem radialEpideriv_abs_zero (h : ℝ) :
    radialEpideriv (fun x : ℝ ↦ ((|x| : ℝ) : EReal)) 0 h = ((|h| : ℝ) : EReal) := by
  refine le_antisymm ?_ ?_
  · have hle := radialEpideriv_coe_le_sub (fun x : ℝ ↦ |x|) 0 h
    simp only [sub_zero, abs_zero] at hle
    exact hle
  · let C : Set (ℝ × ℝ) := {p : ℝ × ℝ | |p.1| ≤ p.2}
    have hC : IsClosed C := isClosed_le continuous_fst.abs continuous_snd
    have hcone : ∀ ⦃c : ℝ⦄, 0 ≤ c → ∀ ⦃v : ℝ × ℝ⦄, v ∈ C → c • v ∈ C := fun c hc v hv ↦ by
      change |c * v.1| ≤ c * v.2
      rw [abs_mul, abs_of_nonneg hc]
      exact mul_le_mul_of_nonneg_left hv hc
    have hsub : closedRadialCone (epigraph (fun x : ℝ ↦ ((|x| : ℝ) : EReal))) (0, 0) ⊆ C := by
      refine closedRadialCone_subset_of_sub_mem hC hcone fun p hp ↦ ?_
      change |p.1 - 0| ≤ p.2 - 0
      simpa only [sub_zero] using EReal.coe_le_coe_iff.mp hp
    rw [radialEpideriv_coe]
    exact le_sInf fun z ⟨y, hy_eq, hy⟩ ↦
      hy_eq ▸ EReal.coe_le_coe (hsub (by simpa [abs_zero] using hy))

/-- Witness 1: `x ↦ |x|` is radially epidifferentiable at `0`. -/
theorem isRadiallyEpidifferentiableAt_abs_zero :
    IsRadiallyEpidifferentiableAt (fun x : ℝ ↦ ((|x| : ℝ) : EReal)) 0 := by
  refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, fun h ↦ ?_⟩
  rw [radialEpideriv_abs_zero h]
  exact ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _⟩

/-- Witness 2: `x ↦ (-Real.sqrt |x| : EReal)` is continuous at `0`. -/
theorem continuousAt_neg_sqrt_abs_zero :
    ContinuousAt (fun x : ℝ ↦ (-Real.sqrt |x| : EReal)) 0 :=
  (continuous_coe_real_ereal.comp (continuous_abs.sqrt.neg)).continuousAt

/-- Witness 2: `radialEpideriv (fun x : ℝ ↦ (-Real.sqrt |x| : EReal)) 0 1 = ⊥`. -/
theorem radialEpideriv_neg_sqrt_abs_zero_one :
    radialEpideriv (fun x : ℝ ↦ (-Real.sqrt |x| : EReal)) 0 1 = ⊥ := by
  refine radialEpideriv_eq_bot_of_forall_mem (by simp) (by simp) fun y ↦ ?_
  obtain ⟨N, hN⟩ := exists_nat_gt (y ^ 2)
  rw [mem_closedRadialCone_iff_exists_seq]
  let l : ℕ → ℝ := fun n ↦ (n + N : ℝ) + 1
  let x : ℕ → ℝ := fun n ↦ 1 / l n
  refine ⟨l, fun n ↦ (x n, y / l n), fun n ↦ by positivity, fun n ↦ ?_, ?_⟩
  · rw [mem_epigraph_iff, ← EReal.coe_neg, EReal.coe_le_coe_iff]
    have hl_pos : 0 < l n := by positivity
    have hl_gt : y ^ 2 ≤ l n := hN.le.trans (by dsimp only [l]; linarith)
    have hsqrt_le : -y ≤ Real.sqrt (l n) := by
      rcases le_total y 0 with hy | hy
      · rw [← Real.sqrt_sq (neg_nonneg.mpr hy)]
        exact Real.sqrt_le_sqrt (by nlinarith)
      · exact (neg_nonpos.mpr hy).trans (Real.sqrt_nonneg _)
    have hmul : -Real.sqrt (x n) * l n ≤ y := by
      have h1 : Real.sqrt (x n) * l n = Real.sqrt (l n) := by
        dsimp only [x]
        rw [one_div, Real.sqrt_inv, inv_mul_eq_div, div_eq_iff (Real.sqrt_pos.mpr hl_pos).ne',
          ← Real.sqrt_mul hl_pos.le, Real.sqrt_mul_self hl_pos.le]
      linarith
    have hxx : |x n| = x n := abs_of_pos (by dsimp only [x]; positivity)
    rw [hxx]; exact (le_div_iff₀ hl_pos).mpr hmul
  · have h0 : ((-Real.sqrt |0| : EReal)).toReal = 0 := by simp
    have hconst : (fun n : ℕ ↦ l n • ((x n, y / l n) - ((0 : ℝ), (0 : ℝ)))) = fun _ ↦ (1, y) := by
      ext n
      · change l n * (x n - 0) = 1
        have hne : l n ≠ 0 := by positivity
        dsimp only [x]; field_simp [hne]; simp
      · change l n * (y / l n - 0) = y
        have hne : l n ≠ 0 := by positivity
        field_simp [hne]; simp
    rw [h0, hconst]; exact tendsto_const_nhds

/-- Witness 2: `x ↦ (-Real.sqrt |x| : EReal)` is not radially epidifferentiable at `0`. -/
theorem not_isRadiallyEpidifferentiableAt_neg_sqrt_abs_zero :
    ¬ IsRadiallyEpidifferentiableAt (fun x : ℝ ↦ (-Real.sqrt |x| : EReal)) 0 :=
  fun hf ↦ hf.radialEpideriv_ne_bot 1 radialEpideriv_neg_sqrt_abs_zero_one

/-- Witness 2: `x ↦ (-Real.sqrt |x| : EReal)` is not lower Lipschitz at `0`. -/
theorem not_isLowerLipschitzAt_neg_sqrt_abs_zero :
    ¬ IsLowerLipschitzAt (fun x : ℝ ↦ (-Real.sqrt |x| : EReal)) 0 := by
  have heq : (fun x : ℝ ↦ (-Real.sqrt |x| : EReal)) =
      fun x : ℝ ↦ ((-Real.sqrt |x| : ℝ) : EReal) :=
    funext fun x ↦ (EReal.coe_neg _).symm
  rw [heq, IsLowerLipschitzAt.coe_iff]
  rintro ⟨L, hL, hbound⟩
  let M : ℝ := 2 * L + 1
  have hM_pos : 0 < M := by dsimp only [M]; linarith
  have hx := hbound (1 / M ^ 2)
  have hsqrt : Real.sqrt |(1 / M ^ 2 : ℝ)| = 1 / M := by
    rw [abs_of_pos (by positivity), one_div, Real.sqrt_inv, Real.sqrt_sq hM_pos.le, one_div]
  have hnorm : ‖(1 / M ^ 2 : ℝ) - 0‖ = 1 / M ^ 2 := by
    rw [sub_zero, Real.norm_eq_abs, abs_of_pos (by positivity)]
  rw [abs_zero, Real.sqrt_zero, neg_zero, zero_sub, hnorm, hsqrt] at hx
  have hmul : -(L * (1 / M ^ 2)) * M ^ 2 ≤ -(1 / M) * M ^ 2 :=
    mul_le_mul_of_nonneg_right hx (by positivity)
  have h1 : -(L * (1 / M ^ 2)) * M ^ 2 = -L := by field_simp [hM_pos.ne']
  have h2 : -(1 / M) * M ^ 2 = -M := by field_simp [hM_pos.ne']
  rw [h1, h2] at hmul
  dsimp only [M] at hmul
  linarith

end Witnesses

end VariationalAnalysis
