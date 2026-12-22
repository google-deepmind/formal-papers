module

public import PaperLib.Analysis.BoundedVariation.VariableWiener.Basic
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Topology.MetricSpace.Bounded

import Mathlib.Analysis.Real.Cardinality
import Mathlib.Basic.ENNReal.BigOperators
import Mathlib.Basic.ENNReal.Real

/-!
# Luxemburg Norm and Banach Space Structure on Variable-Exponent Wiener Spaces

Defines the Luxemburg gauge `wbvNorm` for the variable-exponent Wiener modular `eVarWBV` on
compact intervals `[a, b]` and constructs the bundled Banach space `WBVSpace a b p` of functions
on `Set.Icc a b` vanishing at the left endpoint `a` with finite Luxemburg norm.

## Main declarations

- `VariableWiener.wbvNorm`: Luxemburg gauge
  `sInf {r : ℝ | 0 < r ∧ eVarWBV p (fun x ↦ f x / r) a b ≤ 1}`, with nonnegativity
  (`wbvNorm_nonneg`), upper bounds (`wbvNorm_le_of_eVarWBV_le`), attainment at positive gauge
  (`eVarWBV_div_wbvNorm_le_one`), oscillation estimates (`dist_le_wbvNorm`,
  `abs_sub_le_wbvNorm`), subadditivity (`wbvNorm_add_le`), homogeneity (`wbvNorm_smul`),
  definiteness (`eq_zero_on_Icc_of_wbvNorm_eq_zero`, `wbvNorm_eq_zero_iff`), and exponent
  comparison (`wbvNorm_le_of_ae_le`).
- `VariableWiener.WBVSpace`: bundled space of functions on `Set.Icc a b` normalized by `f a = 0`
  with finite `wbvNorm`, equipped with `FunLike`, `NormedAddCommGroup`, `NormedSpace ℝ`, and
  `CompleteSpace` instances.
- `VariableWiener.WBVSpace.abs_apply_sub_le_norm`, `VariableWiener.WBVSpace.abs_apply_le_norm`,
  `VariableWiener.WBVSpace.bddAbove_range`, `VariableWiener.WBVSpace.evalCLM`: pointwise
  oscillation and uniform bounds and continuous point-evaluation functionals.
- `VariableWiener.WBVSpace.ramp`, `VariableWiener.WBVSpace.norm_ramp`,
  `VariableWiener.WBVSpace.instNontrivial`: affine ramp witness and nontriviality for `a < b`.
- `VariableWiener.WBVSpace.embedOfAeLe`: contractive continuous injective linear embedding
  `WBVSpace a b p₁ →L[ℝ] WBVSpace a b p₂` under pointwise a.e. ordering `p₁ ≤ᵐ p₂`.
- `VariableWiener.WBVSpace.pointIndicator`, `VariableWiener.WBVSpace.not_separableSpace`:
  uncountable `2`-separated family of point indicators and non-separability of `WBVSpace a b p`
  for `a < b`.

## References

* Ani Ozbetelashvili, Shalva Zviadadze, *On the generalized Wiener bounded variation spaces with
  p-variable*, arXiv:2201.11537 (2022) (source licensed under CC0 1.0).
-/

@[expose] public section

namespace VariableWiener

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

/-! ### Luxemburg gauge `wbvNorm` -/

/-- Luxemburg gauge `sInf {r : ℝ | 0 < r ∧ eVarWBV p (fun x ↦ f x / r) a b ≤ 1}` associated
with the variable-exponent Wiener modular `eVarWBV` on `[a, b]`. -/
noncomputable def wbvNorm (p f : ℝ → ℝ) (a b : ℝ) : ℝ :=
  sInf {r : ℝ | 0 < r ∧ eVarWBV p (fun x ↦ f x / r) a b ≤ 1}

/-- Explicit unfolding of `wbvNorm`. -/
@[simp, grind =]
theorem wbvNorm_def (p f : ℝ → ℝ) (a b : ℝ) :
    wbvNorm p f a b = sInf {r : ℝ | 0 < r ∧ eVarWBV p (fun x ↦ f x / r) a b ≤ 1} := rfl

/-- Nonnegativity of the Luxemburg gauge `wbvNorm`. -/
theorem wbvNorm_nonneg (p f : ℝ → ℝ) (a b : ℝ) : 0 ≤ wbvNorm p f a b :=
  Real.sInf_nonneg fun _ hr ↦ hr.1.le

/-- Upper bound `wbvNorm p f a b ≤ r` from any positive scaling parameter `r > 0` in the unit
modular ball. -/
theorem wbvNorm_le_of_eVarWBV_le {p f : ℝ → ℝ} {a b r : ℝ} (hr : 0 < r)
    (hmod : eVarWBV p (fun x ↦ f x / r) a b ≤ 1) : wbvNorm p f a b ≤ r :=
  csInf_le ⟨0, fun _ hs ↦ hs.1.le⟩ ⟨hr, hmod⟩

/-- Degenerate intervals `[a, b]` with `b ≤ a` have zero Luxemburg gauge. -/
theorem wbvNorm_of_le (p f : ℝ → ℝ) {a b : ℝ} (hab : b ≤ a) : wbvNorm p f a b = 0 := by
  have hset : {r : ℝ | 0 < r ∧ eVarWBV p (fun x ↦ f x / r) a b ≤ 1} = Ioi 0 := by
    ext r; simp [hab]
  rw [wbvNorm_def, hset, csInf_Ioi]

/-- Congruence of `eVarWBV` for functions agreeing pointwise on `Set.Icc a b`. -/
theorem eVarWBV_congr_Icc {p f g : ℝ → ℝ} {a b : ℝ} (hfg : ∀ x ∈ Icc a b, f x = g x) :
    eVarWBV p f a b = eVarWBV p g a b := by
  rw [eVarWBV_def, eVarWBV_def]
  refine iSup_congr fun P ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  rw [hfg _ (P.mem_Icc_right k), hfg _ (P.mem_Icc_left k)]

/-- Congruence of `wbvNorm` for functions agreeing pointwise on `Set.Icc a b`. -/
theorem wbvNorm_congr_Icc {p f g : ℝ → ℝ} {a b : ℝ} (hfg : ∀ x ∈ Icc a b, f x = g x) :
    wbvNorm p f a b = wbvNorm p g a b := by
  rw [wbvNorm_def, wbvNorm_def]; congr 1; ext r
  exact and_congr_right fun _ ↦ by rw [eVarWBV_congr_Icc fun x hx ↦ by rw [hfg x hx]]

/-- Extended variable-exponent Wiener variation of `0` vanishes when `p` is measurable and
`1 ≤ p` a.e. on `[a, b]`. -/
theorem eVarWBV_zero (p : ℝ → ℝ) (a b : ℝ)
    (hp : Measurable p) (hp1 : ∀ᵐ t ∂(volume.restrict (Icc a b)), 1 ≤ p t) :
    eVarWBV p 0 a b = 0 :=
  eVarWBV_const hp hp1 0

/-- Every constant function has zero Luxemburg gauge when `p` is measurable and `1 ≤ p` a.e. on
`[a, b]`. -/
theorem wbvNorm_const {p : ℝ → ℝ} {a b : ℝ}
    (hp : Measurable p) (hp1 : ∀ᵐ t ∂(volume.restrict (Icc a b)), 1 ≤ p t) (c : ℝ) :
    wbvNorm p (fun _ ↦ c) a b = 0 := by
  have hset : {r : ℝ | 0 < r ∧ eVarWBV p (fun _ ↦ c / r) a b ≤ 1} = Ioi 0 := by
    ext r; simp only [mem_ofPred_eq, mem_Ioi, and_iff_left_iff_imp]
    intro _; rw [eVarWBV_const hp hp1 (c / r)]; exact zero_le_one
  rw [wbvNorm_def, hset, csInf_Ioi]

/-- The zero function has zero Luxemburg gauge when `p` is measurable and `1 ≤ p` a.e. on
`[a, b]`. -/
theorem wbvNorm_zero {p : ℝ → ℝ} {a b : ℝ}
    (hp : Measurable p) (hp1 : ∀ᵐ t ∂(volume.restrict (Icc a b)), 1 ≤ p t) :
    wbvNorm p 0 a b = 0 :=
  wbvNorm_const hp hp1 0

/-- Pointwise negation preserves `wbvNorm`. -/
theorem wbvNorm_neg (p f : ℝ → ℝ) (a b : ℝ) : wbvNorm p (-f) a b = wbvNorm p f a b := by
  rw [wbvNorm_def, wbvNorm_def]; congr 1; ext r
  exact and_congr_right fun _ ↦ by
    rw [show (fun x ↦ (-f) x / r) = -(fun x ↦ f x / r) from by ext x; simp [neg_div],
      eVarWBV_neg]

/-- When `0 < wbvNorm p f a b` and `f` lies in the modular space, the unit modular ball bound
holds at `r = wbvNorm p f a b` by lower semicontinuity of `eVarWBV`. -/
theorem eVarWBV_div_wbvNorm_le_one {p f : ℝ → ℝ} {a b : ℝ}
    (hp : Measurable p) (hp1 : ∀ᵐ t ∂(volume.restrict (Icc a b)), 1 ≤ p t)
    (hf : ∃ r : ℝ, 0 < r ∧ eVarWBV p (fun x ↦ f x / r) a b ≤ 1)
    (hpos : 0 < wbvNorm p f a b) :
    eVarWBV p (fun x ↦ f x / wbvNorm p f a b) a b ≤ 1 := by
  let S : Set ℝ := {r : ℝ | 0 < r ∧ eVarWBV p (fun x ↦ f x / r) a b ≤ 1}
  have hbdd : BddBelow S := ⟨0, fun _ hr ↦ hr.1.le⟩
  have hex : ∀ n : ℕ, ∃ r ∈ S, r < wbvNorm p f a b + 1 / (n + 1 : ℝ) := fun n ↦
    exists_lt_of_csInf_lt hf (lt_add_of_pos_right _ Nat.one_div_pos_of_nat)
  choose r hrS hrlt using hex
  have hr_tend : Tendsto r atTop (𝓝 (wbvNorm p f a b)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
      (fun n ↦ csInf_le hbdd (hrS n)) (fun n ↦ (hrlt n).le)
    simpa only [add_zero] using
      tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  refine eVarWBV_le_of_tendsto (l := atTop) hp hp1 (fun x _ ↦ ?_)
    (Eventually.of_forall fun n ↦ (hrS n).2)
  exact tendsto_const_nhds.div hr_tend hpos.ne'

/-- Pointwise increment bound `|f y - f x| ≤ wbvNorm p f a b` for `a ≤ x ≤ y ≤ b` when `p` is
measurable, `1 ≤ p` a.e. on `[a, b]`, and `f` admits a positive parameter in the unit modular
ball. -/
theorem dist_le_wbvNorm {p f : ℝ → ℝ} {a b x y : ℝ}
    (hax : a ≤ x) (hxy : x ≤ y) (hyb : y ≤ b)
    (hp : Measurable p) (hp1 : ∀ᵐ t ∂(volume.restrict (Icc a b)), 1 ≤ p t)
    (hf : ∃ r : ℝ, 0 < r ∧ eVarWBV p (fun t ↦ f t / r) a b ≤ 1) :
    |f y - f x| ≤ wbvNorm p f a b := by
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · simp only [sub_self, abs_zero]; exact wbvNorm_nonneg p f a b
  · refine le_csInf hf ?_; rintro r ⟨hr, hmod⟩
    have hcell := rpow_dist_le_eVarWBV p (fun t ↦ f t / r) hax hlt hyb
    have hrpow1 : (|f y - f x| / r) ^ harmonicMeanExp p x y ≤ 1 := by
      have hreal : |f y / r - f x / r| ^ harmonicMeanExp p x y ≤ 1 :=
        ENNReal.ofReal_le_one.mp (hcell.trans hmod)
      rwa [← sub_div, abs_div, abs_of_pos hr] at hreal
    refine (div_le_one hr).mp ?_
    by_contra hgt; push Not at hgt
    exact not_lt_of_ge hrpow1
      (Real.one_lt_rpow hgt (zero_lt_one.trans_le (one_le_harmonicMeanExp hax hlt hyb hp hp1)))

/-- Symmetric pointwise oscillation bound `|f y - f x| ≤ wbvNorm p f a b` for all
`x, y ∈ Set.Icc a b`. -/
theorem abs_sub_le_wbvNorm {p f : ℝ → ℝ} {a b : ℝ}
    (hp : Measurable p) (hp1 : ∀ᵐ t ∂(volume.restrict (Icc a b)), 1 ≤ p t)
    (hf : ∃ r : ℝ, 0 < r ∧ eVarWBV p (fun t ↦ f t / r) a b ≤ 1)
    {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    |f y - f x| ≤ wbvNorm p f a b := by
  rcases le_total x y with hxy | hyx
  · exact dist_le_wbvNorm hx.1 hxy hy.2 hp hp1 hf
  · rw [abs_sub_comm]; exact dist_le_wbvNorm hy.1 hyx hx.2 hp hp1 hf

/-- Convex combination modular bound for scaled sums `(f + g) / (r₁ + r₂)`. -/
theorem eVarWBV_convex_comb_div_le_one {p : ℝ → ℝ} {a b : ℝ}
    (hp : Measurable p) (hp1 : ∀ᵐ t ∂(volume.restrict (Icc a b)), 1 ≤ p t)
    {f g : ℝ → ℝ} {r₁ r₂ : ℝ} (hr₁ : 0 < r₁)
    (hf₁ : eVarWBV p (fun x ↦ f x / r₁) a b ≤ 1) (hr₂ : 0 < r₂)
    (hg₂ : eVarWBV p (fun x ↦ g x / r₂) a b ≤ 1) :
    eVarWBV p (fun x ↦ (f x + g x) / (r₁ + r₂)) a b ≤ 1 := by
  have hr12 : 0 < r₁ + r₂ := add_pos hr₁ hr₂
  have hfun : (fun x ↦ (f x + g x) / (r₁ + r₂)) =
      fun x ↦ (r₁ / (r₁ + r₂)) * (f x / r₁) + (r₂ / (r₁ + r₂)) * (g x / r₂) := by
    ext x; field_simp
  have h1t : 1 - r₁ / (r₁ + r₂) = r₂ / (r₁ + r₂) := by field_simp; ring
  rw [hfun, ← h1t]
  refine (eVarWBV_convex_le (div_nonneg hr₁.le hr12.le)
    ((div_le_one hr12).mpr (le_add_of_nonneg_right hr₂.le)) hp hp1).trans ?_
  rw [h1t]
  refine (add_le_add (mul_le_mul_right hf₁ _) (mul_le_mul_right hg₂ _)).trans_eq ?_
  rw [mul_one, mul_one, ← ENNReal.ofReal_add (div_nonneg hr₁.le hr12.le)
    (div_nonneg hr₂.le hr12.le), show r₁ / (r₁ + r₂) + r₂ / (r₁ + r₂) = 1 by field_simp,
    ENNReal.ofReal_one]

/-- Triangle inequality (subadditivity) for `wbvNorm` on the modular space. -/
theorem wbvNorm_add_le {p f g : ℝ → ℝ} {a b : ℝ}
    (hp : Measurable p) (hp1 : ∀ᵐ t ∂(volume.restrict (Icc a b)), 1 ≤ p t)
    (hf : ∃ r : ℝ, 0 < r ∧ eVarWBV p (fun x ↦ f x / r) a b ≤ 1)
    (hg : ∃ r : ℝ, 0 < r ∧ eVarWBV p (fun x ↦ g x / r) a b ≤ 1) :
    wbvNorm p (fun x ↦ f x + g x) a b ≤ wbvNorm p f a b + wbvNorm p g a b := by
  suffices h : wbvNorm p (fun x ↦ f x + g x) a b - wbvNorm p g a b ≤ wbvNorm p f a b by linarith
  refine le_csInf hf ?_; rintro r₁ ⟨hr₁, hf₁⟩; rw [sub_le_comm]
  refine le_csInf hg ?_; rintro r₂ ⟨hr₂, hg₂⟩
  linarith [wbvNorm_le_of_eVarWBV_le (add_pos hr₁ hr₂)
    (eVarWBV_convex_comb_div_le_one hp hp1 hr₁ hf₁ hr₂ hg₂)]

/-- Scaling identity for `eVarWBV` under nonzero scalar multiplication. -/
theorem eVarWBV_smul_div_eq (p f : ℝ → ℝ) (a b : ℝ) {c : ℝ} (hc : c ≠ 0) (r : ℝ) :
    eVarWBV p (fun x ↦ (c * f x) / r) a b = eVarWBV p (fun x ↦ f x / (r / |c|)) a b := by
  rw [eVarWBV_def, eVarWBV_def]
  refine iSup_congr fun P ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  have hc0 : |c| ≠ 0 := abs_ne_zero.mpr hc
  have habs : |(c * f (P.right k)) / r - (c * f (P.left k)) / r| =
      |f (P.right k) / (r / |c|) - f (P.left k) / (r / |c|)| := by
    rw [← sub_div, ← mul_sub, abs_div, abs_mul, ← sub_div, abs_div, abs_div, abs_abs]
    field_simp
  rw [habs]

/-- Absolute homogeneity `wbvNorm p (fun x ↦ c * f x) a b = |c| * wbvNorm p f a b`. -/
theorem wbvNorm_smul {p : ℝ → ℝ} {a b : ℝ}
    (hp : Measurable p) (hp1 : ∀ᵐ t ∂(volume.restrict (Icc a b)), 1 ≤ p t)
    (c : ℝ) (f : ℝ → ℝ) :
    wbvNorm p (fun x ↦ c * f x) a b = |c| * wbvNorm p f a b := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp only [zero_mul, abs_zero]; exact wbvNorm_zero hp hp1
  · have hcpos : 0 < |c| := abs_pos.mpr hc
    let S : Set ℝ := {r : ℝ | 0 < r ∧ eVarWBV p (fun x ↦ f x / r) a b ≤ 1}
    have hSc_eq : {r : ℝ | 0 < r ∧ eVarWBV p (fun x ↦ (c * f x) / r) a b ≤ 1} =
        (fun s ↦ |c| * s) '' S := by
      ext r; simp only [S, mem_ofPred_eq, mem_image]
      refine ⟨fun ⟨hr, hmod⟩ ↦ ⟨r / |c|, ⟨div_pos hr hcpos, ?_⟩, mul_div_cancel₀ r hcpos.ne'⟩,
        fun ⟨s, ⟨hs, hmod⟩, hs_eq⟩ ↦ ?_⟩
      · rwa [← eVarWBV_smul_div_eq p f a b hc]
      · subst hs_eq; refine ⟨mul_pos hcpos hs, ?_⟩
        rw [eVarWBV_smul_div_eq p f a b hc, mul_div_cancel_left₀ s hcpos.ne']; exact hmod
    change sInf _ = |c| * sInf S; rw [hSc_eq]
    rcases S.eq_empty_or_nonempty with hS | hS
    · simp [hS]
    · have hS_bdd : BddBelow S := ⟨0, fun _ hx ↦ hx.1.le⟩
      refine le_antisymm
        (by rw [← div_le_iff₀' hcpos]; refine le_csInf hS fun s hs ↦ ?_; rw [div_le_iff₀' hcpos]
            exact csInf_le ⟨0, by rintro _ ⟨y, hy, rfl⟩; exact mul_nonneg hcpos.le hy.1.le⟩
              ⟨s, hs, rfl⟩)
        (le_csInf (hS.image _) <| by
          rintro _ ⟨s, hs, rfl⟩; exact mul_le_mul_of_nonneg_left (csInf_le hS_bdd hs) hcpos.le)

/-- Definiteness of `wbvNorm`: if `f a = 0` and `wbvNorm p f a b = 0` for `f` in the modular
space, then `f` vanishes identically on `Set.Icc a b`. -/
theorem eq_zero_on_Icc_of_wbvNorm_eq_zero {p f : ℝ → ℝ} {a b : ℝ}
    (hp : Measurable p) (hp1 : ∀ᵐ t ∂(volume.restrict (Icc a b)), 1 ≤ p t)
    (hf : ∃ r : ℝ, 0 < r ∧ eVarWBV p (fun x ↦ f x / r) a b ≤ 1)
    (ha : f a = 0) (h0 : wbvNorm p f a b = 0) : ∀ x ∈ Icc a b, f x = 0 := by
  intro x hx
  have hdist := dist_le_wbvNorm (left_mem_Icc.mpr (hx.1.trans hx.2)).1 hx.1 hx.2 hp hp1 hf
  rw [ha, sub_zero, h0] at hdist; exact abs_nonpos_iff.mp hdist

/-- Equivalence characterization of `wbvNorm p f a b = 0` for functions vanishing at `a`. -/
theorem wbvNorm_eq_zero_iff {p f : ℝ → ℝ} {a b : ℝ}
    (hp : Measurable p) (hp1 : ∀ᵐ t ∂(volume.restrict (Icc a b)), 1 ≤ p t)
    (hf : ∃ r : ℝ, 0 < r ∧ eVarWBV p (fun x ↦ f x / r) a b ≤ 1)
    (ha : a ≤ b → f a = 0) : wbvNorm p f a b = 0 ↔ ∀ x ∈ Icc a b, f x = 0 := by
  refine ⟨fun h0 x hx ↦ eq_zero_on_Icc_of_wbvNorm_eq_zero hp hp1 hf
    (ha (hx.1.trans hx.2)) h0 x hx, fun hzero ↦ ?_⟩
  rw [wbvNorm_congr_Icc (g := 0) hzero]; exact wbvNorm_zero hp hp1

/-- Pointwise a.e. exponent monotonicity of `eVarWBV` on the unit modular ball. -/
theorem eVarWBV_le_of_ae_le_of_le_one {p₁ p₂ f : ℝ → ℝ} {a b : ℝ}
    (hp₁ : Measurable p₁) (hp₂ : Measurable p₂)
    (hp₁1 : ∀ᵐ t ∂(volume.restrict (Icc a b)), 1 ≤ p₁ t)
    (hp₁₂ : ∀ᵐ t ∂(volume.restrict (Icc a b)), p₁ t ≤ p₂ t)
    (hf1 : eVarWBV p₁ f a b ≤ 1) : eVarWBV p₂ f a b ≤ eVarWBV p₁ f a b := by
  rw [eVarWBV_le_iff]; intro P
  refine (Finset.sum_le_sum fun k _ ↦ ?_).trans (sum_le_eVarWBV p₁ f P)
  have hq₁ := one_le_harmonicMeanExp (P.mem_Icc_left k).1 (P.left_lt_right k)
    (P.mem_Icc_right k).2 hp₁ hp₁1
  have hrpow1 : |f (P.right k) - f (P.left k)| ^ harmonicMeanExp p₁ (P.left k) (P.right k) ≤ 1 :=
    ENNReal.ofReal_le_one.mp ((rpow_dist_le_eVarWBV p₁ f (P.mem_Icc_left k).1
      (P.left_lt_right k) (P.mem_Icc_right k).2).trans hf1)
  have habs1 : |f (P.right k) - f (P.left k)| ≤ 1 := by
    by_contra hgt; push Not at hgt
    exact not_lt_of_ge hrpow1 (Real.one_lt_rpow hgt (zero_lt_one.trans_le hq₁))
  exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg _) habs1
    (zero_le_one.trans hq₁) (harmonicMeanExp_le_of_ae_le (P.mem_Icc_left k).1
      (P.left_lt_right k) (P.mem_Icc_right k).2 hp₁ hp₂ hp₁1 hp₁₂))

/-- Monotonicity of the Luxemburg gauge under pointwise a.e. exponent ordering `p₁ ≤ᵐ p₂`
on `[a, b]`. -/
theorem wbvNorm_le_of_ae_le {p₁ p₂ f : ℝ → ℝ} {a b : ℝ}
    (hp₁ : Measurable p₁) (hp₂ : Measurable p₂)
    (hp₁1 : ∀ᵐ t ∂(volume.restrict (Icc a b)), 1 ≤ p₁ t)
    (hp₁₂ : ∀ᵐ t ∂(volume.restrict (Icc a b)), p₁ t ≤ p₂ t)
    (hf : ∃ r : ℝ, 0 < r ∧ eVarWBV p₁ (fun x ↦ f x / r) a b ≤ 1) :
    wbvNorm p₂ f a b ≤ wbvNorm p₁ f a b := by
  refine le_csInf hf ?_; rintro r ⟨hr, hmod⟩
  exact wbvNorm_le_of_eVarWBV_le hr
    ((eVarWBV_le_of_ae_le_of_le_one hp₁ hp₂ hp₁1 hp₁₂ hmod).trans hmod)

/-! ### Bundled Banach Space `WBVSpace` -/

private noncomputable def extendIcc (a b : ℝ) (g : Set.Icc a b → ℝ) (x : ℝ) : ℝ :=
  if hx : x ∈ Set.Icc a b then g ⟨x, hx⟩ else 0

@[simp] private lemma extendIcc_of_mem {a b : ℝ} (g : Set.Icc a b → ℝ) {x : ℝ}
    (hx : x ∈ Set.Icc a b) : extendIcc a b g x = g ⟨x, hx⟩ := by simp [extendIcc, hx]

@[simp] private lemma extendIcc_zero (a b : ℝ) : extendIcc a b 0 = 0 := by
  ext x; by_cases hx : x ∈ Set.Icc a b <;> simp [extendIcc, hx]

@[simp] private lemma extendIcc_add (a b : ℝ) (g₁ g₂ : Set.Icc a b → ℝ) :
    extendIcc a b (g₁ + g₂) = extendIcc a b g₁ + extendIcc a b g₂ := by
  ext x; by_cases hx : x ∈ Set.Icc a b <;> simp [extendIcc, hx]

@[simp] private lemma extendIcc_smul (a b : ℝ) (c : ℝ) (g : Set.Icc a b → ℝ) :
    extendIcc a b (c • g) = fun x ↦ c * extendIcc a b g x := by
  ext x; by_cases hx : x ∈ Set.Icc a b <;> simp [extendIcc, hx]

/-- Generalized Wiener bounded variation space on `[a, b]` with variable exponent `p`, consisting
of functions `toFun : Set.Icc a b → ℝ` normalized by `toFun a = 0` with finite Luxemburg gauge. -/
@[ext]
structure WBVSpace (a b : ℝ) (p : ℝ → ℝ) where
  /-- Underlying function on `Set.Icc a b`. -/
  toFun : Set.Icc a b → ℝ
  /-- Left-endpoint normalization `toFun a = 0` whenever `a ≤ b`. -/
  map_left' : ∀ h : a ≤ b, toFun ⟨a, left_mem_Icc.mpr h⟩ = 0
  /-- Existence of an admissible positive scaling parameter in the unit modular ball. -/
  mem' : ∃ r : ℝ, 0 < r ∧
    eVarWBV p (fun x ↦ (if hx : x ∈ Set.Icc a b then toFun ⟨x, hx⟩ else 0) / r) a b ≤ 1

namespace WBVSpace

section Instances

variable {a b : ℝ} {p : ℝ → ℝ}

/-- `WBVSpace a b p` coerces to functions `Set.Icc a b → ℝ` via `FunLike`. -/
instance instFunLike : FunLike (WBVSpace a b p) (Set.Icc a b) ℝ where
  coe := WBVSpace.toFun
  coe_injective _ _ h := WBVSpace.ext h

/-- Pointwise extensionality for elements of `WBVSpace a b p`. -/
@[ext]
theorem ext_apply {f g : WBVSpace a b p} (h : ∀ x : Set.Icc a b, f x = g x) : f = g :=
  DFunLike.ext f g h

/-- Coercion to `Set.Icc a b → ℝ` coincides with `toFun`. -/
theorem coe_toFun (f : WBVSpace a b p) : (f : Set.Icc a b → ℝ) = f.toFun := rfl

/-- Left-endpoint vanishing `f a = 0` whenever `a ≤ b`. -/
@[simp, grind =]
theorem map_left (f : WBVSpace a b p) (h : a ≤ b) :
    f ⟨a, left_mem_Icc.mpr h⟩ = 0 := f.map_left' h

/-- Luxemburg norm on `WBVSpace a b p`. -/
noncomputable instance instNorm : Norm (WBVSpace a b p) :=
  ⟨fun f ↦ wbvNorm p (fun x ↦ if hx : x ∈ Set.Icc a b then f.toFun ⟨x, hx⟩ else 0) a b⟩

/-- Unfolding of the Luxemburg norm on `WBVSpace a b p`. -/
theorem norm_def (f : WBVSpace a b p) :
    ‖f‖ = wbvNorm p (fun x ↦ if hx : x ∈ Set.Icc a b then f ⟨x, hx⟩ else 0) a b := rfl

/-- Zero element of `WBVSpace a b p`. -/
noncomputable instance instZero
    [hp : Fact (Measurable p)] [hp1 : Fact (∀ᵐ t ∂(volume.restrict (Icc a b)), 1 ≤ p t)] :
    Zero (WBVSpace a b p) :=
  ⟨⟨0, fun _ ↦ rfl, ⟨1, zero_lt_one, by
    rw [show (fun x ↦ (if hx : x ∈ Set.Icc a b then (0 : Set.Icc a b → ℝ) ⟨x, hx⟩ else 0) / 1) =
      0 by ext x; split_ifs <;> simp, eVarWBV_zero p a b hp.out hp1.out]
    exact zero_le_one⟩⟩⟩

/-- Pointwise addition on `WBVSpace a b p`. -/
noncomputable instance instAdd
    [hp : Fact (Measurable p)] [hp1 : Fact (∀ᵐ t ∂(volume.restrict (Icc a b)), 1 ≤ p t)] :
    Add (WBVSpace a b p) :=
  ⟨fun f g ↦ ⟨f.toFun + g.toFun, fun h ↦ by simp [f.map_left' h, g.map_left' h], by
    rcases f.mem' with ⟨r₁, hr₁, hf₁⟩; rcases g.mem' with ⟨r₂, hr₂, hg₂⟩
    refine ⟨r₁ + r₂, add_pos hr₁ hr₂, ?_⟩
    rw [show (fun x ↦ (if hx : x ∈ Set.Icc a b then (f.toFun + g.toFun) ⟨x, hx⟩ else 0) /
        (r₁ + r₂)) = fun x ↦ ((if hx : x ∈ Set.Icc a b then f.toFun ⟨x, hx⟩ else 0) +
        (if hx : x ∈ Set.Icc a b then g.toFun ⟨x, hx⟩ else 0)) / (r₁ + r₂) from by
      ext x; by_cases hx : x ∈ Set.Icc a b <;> simp [hx]]
    exact eVarWBV_convex_comb_div_le_one hp.out hp1.out hr₁ hf₁ hr₂ hg₂⟩⟩

/-- Pointwise negation on `WBVSpace a b p`. -/
noncomputable instance instNeg : Neg (WBVSpace a b p) :=
  ⟨fun f ↦ ⟨-f.toFun, fun h ↦ by simp [f.map_left' h], by
    rcases f.mem' with ⟨r, hr, hf⟩; refine ⟨r, hr, ?_⟩
    rw [show (fun x ↦ (if hx : x ∈ Set.Icc a b then (-f.toFun) ⟨x, hx⟩ else 0) / r) =
        -(fun x ↦ (if hx : x ∈ Set.Icc a b then f.toFun ⟨x, hx⟩ else 0) / r) from by
      ext x; by_cases hx : x ∈ Set.Icc a b
      · simp only [dite_eq_left hx, Pi.neg_apply, neg_div]
      · simp only [dite_eq_right hx, Pi.neg_apply, zero_div, neg_zero], eVarWBV_neg]
    exact hf⟩⟩

/-- Pointwise subtraction on `WBVSpace a b p`. -/
noncomputable instance instSub
    [Fact (Measurable p)] [Fact (∀ᵐ t ∂(volume.restrict (Icc a b)), 1 ≤ p t)] :
    Sub (WBVSpace a b p) :=
  ⟨fun f g ↦ f + -g⟩

/-- Scalar multiplication by `ℝ` on `WBVSpace a b p`. -/
noncomputable instance instSMul
    [hp : Fact (Measurable p)] [hp1 : Fact (∀ᵐ t ∂(volume.restrict (Icc a b)), 1 ≤ p t)] :
    SMul ℝ (WBVSpace a b p) :=
  ⟨fun c f ↦ ⟨c • f.toFun, fun h ↦ by simp [f.map_left' h], by
    rcases eq_or_ne c 0 with rfl | hc
    · rw [zero_smul]; exact (0 : WBVSpace a b p).mem'
    · rcases f.mem' with ⟨r, hr, hf⟩; refine ⟨|c| * r, mul_pos (abs_pos.mpr hc) hr, ?_⟩
      rw [show (fun x ↦ (if hx : x ∈ Set.Icc a b then (c • f.toFun) ⟨x, hx⟩ else 0) /
          (|c| * r)) = fun x ↦ (c * (if hx : x ∈ Set.Icc a b then f.toFun ⟨x, hx⟩ else 0)) /
          (|c| * r) from by ext x; by_cases hx : x ∈ Set.Icc a b <;> simp [hx],
        eVarWBV_smul_div_eq p _ a b hc, mul_div_cancel_left₀ r (abs_pos.mpr hc).ne']
      exact hf⟩⟩

/-- Additive commutative group structure on `WBVSpace a b p`. -/
noncomputable instance instAddCommGroup
    [Fact (Measurable p)] [Fact (∀ᵐ t ∂(volume.restrict (Icc a b)), 1 ≤ p t)] :
    AddCommGroup (WBVSpace a b p) where
  nsmul := nsmulRec; zsmul := zsmulRec
  add_assoc _ _ _ := by ext x; exact add_assoc _ _ _
  zero_add _ := by ext x; exact zero_add _
  add_zero _ := by ext x; exact add_zero _
  neg_add_cancel _ := by ext x; exact neg_add_cancel _
  add_comm _ _ := by ext x; exact add_comm _ _
  sub_eq_add_neg _ _ := rfl

/-- Real vector space structure on `WBVSpace a b p`. -/
noncomputable instance instModule
    [Fact (Measurable p)] [Fact (∀ᵐ t ∂(volume.restrict (Icc a b)), 1 ≤ p t)] :
    Module ℝ (WBVSpace a b p) where
  one_smul _ := by ext x; exact one_mul _
  mul_smul _ _ _ := by ext x; exact mul_assoc _ _ _
  smul_zero _ := by ext x; exact mul_zero _
  smul_add _ _ _ := by ext x; exact mul_add _ _ _
  add_smul _ _ _ := by ext x; exact add_mul _ _ _
  zero_smul _ := by ext x; exact zero_mul _

/-- `NormedSpace.Core` witness for `WBVSpace a b p` over `ℝ`. -/
theorem normedSpaceCore
    [hp : Fact (Measurable p)] [hp1 : Fact (∀ᵐ t ∂(volume.restrict (Icc a b)), 1 ≤ p t)] :
    NormedSpace.Core ℝ (WBVSpace a b p) where
  norm_nonneg f := wbvNorm_nonneg p _ a b
  norm_eq_zero_iff f := by
    change wbvNorm p (extendIcc a b f.toFun) a b = 0 ↔ f = 0
    refine ⟨fun h0 ↦ ?_, fun h0 ↦ ?_⟩
    · ext x
      have hz := eq_zero_on_Icc_of_wbvNorm_eq_zero hp.out hp1.out f.mem'
        (by rw [dite_eq_left (left_mem_Icc.mpr (x.property.1.trans x.property.2)),
          f.map_left' (x.property.1.trans x.property.2)]) h0 x.val x.property
      rwa [dite_eq_left x.property] at hz
    · rw [h0]; change wbvNorm p (extendIcc a b 0) a b = 0; rw [extendIcc_zero]
      exact wbvNorm_zero hp.out hp1.out
  norm_smul c f := by
    change wbvNorm p (extendIcc a b (c • f.toFun)) a b =
      ‖c‖ * wbvNorm p (extendIcc a b f.toFun) a b
    rw [extendIcc_smul, Real.norm_eq_abs]
    exact wbvNorm_smul hp.out hp1.out c (extendIcc a b f.toFun)
  norm_triangle f g := by
    change wbvNorm p (extendIcc a b (f.toFun + g.toFun)) a b ≤
      wbvNorm p (extendIcc a b f.toFun) a b + wbvNorm p (extendIcc a b g.toFun) a b
    rw [extendIcc_add]; exact wbvNorm_add_le hp.out hp1.out f.mem' g.mem'

/-- `NormedAddCommGroup` instance on `WBVSpace a b p`. -/
noncomputable instance instNormedAddCommGroup
    [Fact (Measurable p)] [Fact (∀ᵐ t ∂(volume.restrict (Icc a b)), 1 ≤ p t)] :
    NormedAddCommGroup (WBVSpace a b p) :=
  NormedAddCommGroup.ofCore normedSpaceCore

/-- `NormedSpace ℝ` instance on `WBVSpace a b p`. -/
noncomputable instance instNormedSpace
    [Fact (Measurable p)] [Fact (∀ᵐ t ∂(volume.restrict (Icc a b)), 1 ≤ p t)] :
    NormedSpace ℝ (WBVSpace a b p) :=
  NormedSpace.ofCore normedSpaceCore

end Instances

section API

variable {a b : ℝ} {p : ℝ → ℝ}

@[simp, grind =] theorem zero_apply
    [Fact (Measurable p)] [Fact (∀ᵐ t ∂(volume.restrict (Icc a b)), 1 ≤ p t)]
    (x : Set.Icc a b) : (0 : WBVSpace a b p) x = 0 := rfl

@[simp, grind =] theorem add_apply
    [Fact (Measurable p)] [Fact (∀ᵐ t ∂(volume.restrict (Icc a b)), 1 ≤ p t)]
    (f g : WBVSpace a b p) (x : Set.Icc a b) : (f + g) x = f x + g x := rfl

@[simp, grind =] theorem neg_apply (f : WBVSpace a b p) (x : Set.Icc a b) :
    (-f) x = -f x := rfl

@[simp, grind =] theorem sub_apply
    [Fact (Measurable p)] [Fact (∀ᵐ t ∂(volume.restrict (Icc a b)), 1 ≤ p t)]
    (f g : WBVSpace a b p) (x : Set.Icc a b) : (f - g) x = f x - g x :=
  (sub_eq_add_neg (f x) (g x)).symm

@[simp, grind =] theorem smul_apply
    [Fact (Measurable p)] [Fact (∀ᵐ t ∂(volume.restrict (Icc a b)), 1 ≤ p t)]
    (c : ℝ) (f : WBVSpace a b p) (x : Set.Icc a b) : (c • f) x = c * f x := rfl

/-- Pointwise oscillation bound `|f x - f y| ≤ ‖f‖` for `f : WBVSpace a b p`. -/
theorem abs_apply_sub_le_norm
    [hp : Fact (Measurable p)] [hp1 : Fact (∀ᵐ t ∂(volume.restrict (Icc a b)), 1 ≤ p t)]
    (f : WBVSpace a b p) (x y : Set.Icc a b) : |f x - f y| ≤ ‖f‖ := by
  rw [norm_def]
  have h := abs_sub_le_wbvNorm hp.out hp1.out f.mem' y.property x.property
  rw [dite_eq_left x.property, dite_eq_left y.property] at h; exact h

/-- Pointwise uniform bound `|f x| ≤ ‖f‖` for `f : WBVSpace a b p`. -/
theorem abs_apply_le_norm
    [Fact (Measurable p)] [Fact (∀ᵐ t ∂(volume.restrict (Icc a b)), 1 ≤ p t)]
    (f : WBVSpace a b p) (x : Set.Icc a b) : |f x| ≤ ‖f‖ := by
  simpa [map_left f (x.property.1.trans x.property.2)] using
    abs_apply_sub_le_norm f x ⟨a, left_mem_Icc.mpr (x.property.1.trans x.property.2)⟩

/-- Pointwise Lipschitz estimate `|f x - g x| ≤ dist f g` on `WBVSpace a b p`. -/
theorem abs_sub_apply_le_dist
    [Fact (Measurable p)] [Fact (∀ᵐ t ∂(volume.restrict (Icc a b)), 1 ≤ p t)]
    (f g : WBVSpace a b p) (x : Set.Icc a b) : |f x - g x| ≤ dist f g := by
  rw [dist_eq_norm]; simpa using abs_apply_le_norm (f - g) x

/-- Every `f : WBVSpace a b p` has bounded range above on `Set.Icc a b`. -/
theorem bddAbove_range
    [Fact (Measurable p)] [Fact (∀ᵐ t ∂(volume.restrict (Icc a b)), 1 ≤ p t)]
    (f : WBVSpace a b p) : BddAbove (Set.range f) :=
  ⟨‖f‖, by rintro _ ⟨x, rfl⟩; exact (le_abs_self (f x)).trans (abs_apply_le_norm f x)⟩

/-- Every `f : WBVSpace a b p` has bounded range below on `Set.Icc a b`. -/
theorem bddBelow_range
    [Fact (Measurable p)] [Fact (∀ᵐ t ∂(volume.restrict (Icc a b)), 1 ≤ p t)]
    (f : WBVSpace a b p) : BddBelow (Set.range f) :=
  ⟨-‖f‖, by rintro _ ⟨x, rfl⟩; linarith [abs_le.mp (abs_apply_le_norm f x)]⟩

/-- Every `f : WBVSpace a b p` has bounded absolute range `Set.range (fun x ↦ |f x|)`. -/
theorem bddAbove_range_abs
    [Fact (Measurable p)] [Fact (∀ᵐ t ∂(volume.restrict (Icc a b)), 1 ≤ p t)]
    (f : WBVSpace a b p) : BddAbove (Set.range fun x ↦ |f x|) :=
  ⟨‖f‖, by rintro _ ⟨x, rfl⟩; exact abs_apply_le_norm f x⟩

/-- Every `f : WBVSpace a b p` has metrically bounded range on `Set.Icc a b`. -/
theorem isBounded_range
    [Fact (Measurable p)] [Fact (∀ᵐ t ∂(volume.restrict (Icc a b)), 1 ≤ p t)]
    (f : WBVSpace a b p) : Bornology.IsBounded (Set.range f) :=
  isBounded_iff_forall_norm_le.mpr ⟨‖f‖, by rintro _ ⟨x, rfl⟩; exact abs_apply_le_norm f x⟩

/-- Continuous point-evaluation functional `f ↦ f x` on `WBVSpace a b p`. -/
noncomputable def evalCLM
    [Fact (Measurable p)] [Fact (∀ᵐ t ∂(volume.restrict (Icc a b)), 1 ≤ p t)]
    (x : Set.Icc a b) : WBVSpace a b p →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ f x
      map_add' := fun f g ↦ add_apply f g x
      map_smul' := fun c f ↦ smul_apply c f x }
    1
    (fun f ↦ by rw [one_mul]; exact abs_apply_le_norm f x)

/-- Pointwise evaluation of `evalCLM x` at `f` equals `f x`. -/
@[simp, grind =]
theorem evalCLM_apply
    [Fact (Measurable p)] [Fact (∀ᵐ t ∂(volume.restrict (Icc a b)), 1 ≤ p t)]
    (x : Set.Icc a b) (f : WBVSpace a b p) : evalCLM x f = f x := rfl

/-- Point-evaluation functional `evalCLM x` has operator norm at most `1`. -/
theorem norm_evalCLM_le
    [Fact (Measurable p)] [Fact (∀ᵐ t ∂(volume.restrict (Icc a b)), 1 ≤ p t)]
    (x : Set.Icc a b) : ‖evalCLM (p := p) x‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

private lemma eVarWBV_div_le_one_of_norm_lt
    [hp : Fact (Measurable p)] [hp1 : Fact (∀ᵐ t ∂(volume.restrict (Icc a b)), 1 ≤ p t)]
    (h : WBVSpace a b p) {ε : ℝ} (hε : ‖h‖ < ε) :
    eVarWBV p (fun y ↦ extendIcc a b h.toFun y / ε) a b ≤ 1 := by
  have hε_pos : 0 < ε := (norm_nonneg h).trans_lt hε
  obtain ⟨r, ⟨hr_pos, hr_mod⟩, hr_lt⟩ := exists_lt_of_csInf_lt
    (s := {r : ℝ | 0 < r ∧ eVarWBV p (fun y ↦ extendIcc a b h.toFun y / r) a b ≤ 1}) h.mem' hε
  rw [show (fun y ↦ extendIcc a b h.toFun y / ε) =
    fun y ↦ (r / ε) * (extendIcc a b h.toFun y / r) from by ext y; field_simp]
  refine (eVarWBV_smul_le (div_nonneg hr_pos.le hε_pos.le)
    ((div_le_one hε_pos).mpr hr_lt.le) hp.out hp1.out).trans ?_
  calc ENNReal.ofReal (r / ε) * eVarWBV p (fun y ↦ extendIcc a b h.toFun y / r) a b
      ≤ 1 * 1 := mul_le_mul' (ENNReal.ofReal_le_one.mpr ((div_le_one hε_pos).mpr hr_lt.le)) hr_mod
    _ = 1 := one_mul 1

/-- Completeness of `WBVSpace a b p`: every Cauchy sequence converges in norm, making
`WBVSpace a b p` a Banach space over `ℝ`. -/
noncomputable instance instCompleteSpace
    [hp : Fact (Measurable p)] [hp1 : Fact (∀ᵐ t ∂(volume.restrict (Icc a b)), 1 ≤ p t)] :
    CompleteSpace (WBVSpace a b p) := by
  refine Metric.complete_of_cauchySeq_tendsto fun f hf ↦ ?_
  have hcauchy_pt : ∀ x : Set.Icc a b, CauchySeq fun n ↦ f n x := by
    intro x; rw [Metric.cauchySeq_iff] at hf ⊢; intro ε hε
    obtain ⟨N, hN⟩ := hf ε hε
    exact ⟨N, fun m hm n hn ↦ (abs_sub_apply_le_dist (f m) (f n) x).trans_lt (hN m hm n hn)⟩
  choose g hg using fun x : Set.Icc a b ↦ cauchySeq_tendsto_of_complete (hcauchy_pt x)
  have hg_left : ∀ h : a ≤ b, g ⟨a, left_mem_Icc.mpr h⟩ = 0 := fun h ↦ by
    have ht : Tendsto (fun _ : ℕ ↦ (0 : ℝ)) atTop (𝓝 (g ⟨a, left_mem_Icc.mpr h⟩)) := by
      convert hg ⟨a, left_mem_Icc.mpr h⟩ using 2; exact ((f _).map_left h).symm
    exact tendsto_nhds_unique ht tendsto_const_nhds
  have htail : ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N,
      eVarWBV p (fun y ↦ extendIcc a b (fun x ↦ g x - f n x) y / ε) a b ≤ 1 := by
    intro ε hε; obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hf ε hε
    refine ⟨N, fun n hn ↦ ?_⟩
    refine eVarWBV_le_of_tendsto (l := (atTop : Filter ℕ))
      (F := fun m y ↦ extendIcc a b (fun x ↦ f m x - f n x) y / ε) hp.out hp1.out
      (fun y hy ↦ ?_) ?_
    · simp only [extendIcc_of_mem _ hy]
      exact ((hg ⟨y, hy⟩).sub_const (f n ⟨y, hy⟩)).div_const ε
    · rw [eventually_atTop]; refine ⟨N, fun m hm ↦ ?_⟩
      exact eVarWBV_div_le_one_of_norm_lt (f m - f n) (by rw [← dist_eq_norm]; exact hN m hm n hn)
  obtain ⟨N₀, hN₀⟩ := htail 1 zero_lt_one
  let g_sub : WBVSpace a b p :=
    ⟨fun x ↦ g x - f N₀ x, fun h ↦ by rw [hg_left h, (f N₀).map_left h, sub_zero],
      ⟨1, zero_lt_one, hN₀ N₀ le_rfl⟩⟩
  let g_wbv : WBVSpace a b p := g_sub + f N₀
  have hg_wbv_apply : ∀ x : Set.Icc a b, g_wbv x = g x := fun x ↦ by
    rw [add_apply]; exact sub_add_cancel (g x) (f N₀ x)
  refine ⟨g_wbv, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := htail (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [dist_comm, dist_eq_norm]
  change wbvNorm p (extendIcc a b (g_wbv - f n).toFun) a b < ε
  have htoFun : (g_wbv - f n).toFun = fun x ↦ g x - f n x := by
    ext x; change (g_wbv - f n) x = g x - f n x; rw [sub_apply, hg_wbv_apply]
  rw [htoFun]
  exact (wbvNorm_le_of_eVarWBV_le (half_pos hε) (hN n hn)).trans_lt (half_lt_self hε)

/-- Modular unit-ball bound for the affine ramp `x ↦ x - a` scaled by `b - a`. -/
theorem eVarWBV_ramp_div_le_one (a b : ℝ) (p : ℝ → ℝ) (hab : a < b)
    (hp : Measurable p) (hp1 : ∀ᵐ t ∂(volume.restrict (Icc a b)), 1 ≤ p t) :
    eVarWBV p (fun x ↦ (if hx : x ∈ Set.Icc a b then (⟨x, hx⟩ : Set.Icc a b).val - a else 0) /
      (b - a)) a b ≤ 1 := by
  have hba : 0 < b - a := sub_pos.mpr hab
  rw [eVarWBV_le_iff]; intro P
  have hterm : ∀ k : Fin P.n, ENNReal.ofReal
      (|(if hx : P.right k ∈ Set.Icc a b then P.right k - a else 0) / (b - a) -
        (if hx : P.left k ∈ Set.Icc a b then P.left k - a else 0) / (b - a)| ^
        harmonicMeanExp p (P.left k) (P.right k)) ≤
      ENNReal.ofReal ((P.right k - P.left k) / (b - a)) := by
    intro k; rw [dite_eq_left (P.mem_Icc_right k), dite_eq_left (P.mem_Icc_left k)]
    have hpos : 0 < (P.right k - P.left k) / (b - a) :=
      div_pos (sub_pos.mpr (P.left_lt_right k)) hba
    have hle1 : (P.right k - P.left k) / (b - a) ≤ 1 :=
      (div_le_one hba).mpr (by linarith [(P.mem_Icc_left k).1, (P.mem_Icc_right k).2])
    have hq := one_le_harmonicMeanExp (P.mem_Icc_left k).1 (P.left_lt_right k)
      (P.mem_Icc_right k).2 hp hp1
    rw [show (P.right k - a) / (b - a) - (P.left k - a) / (b - a) =
      (P.right k - P.left k) / (b - a) by ring, abs_of_pos hpos]
    exact ENNReal.ofReal_le_ofReal (by simpa using Real.rpow_le_rpow_of_exponent_ge hpos hle1 hq)
  refine (Finset.sum_le_sum fun k _ ↦ hterm k).trans ?_
  let u : ℕ → ℝ := fun k ↦ if hk : k < P.n + 1 then P.pts ⟨k, hk⟩ else b
  have htel : (∑ k : Fin P.n, (P.right k - P.left k)) = b - a := by
    have hcongr : (∑ k : Fin P.n, (P.right k - P.left k)) =
        ∑ k : Fin P.n, (u (k.val + 1) - u k.val) :=
      Finset.sum_congr rfl fun k _ ↦ by
        dsimp only [u]
        rw [dite_eq_left (Nat.succ_lt_succ k.isLt), dite_eq_left (Nat.lt_succ_of_lt k.isLt)]; rfl
    rw [hcongr, Fin.sum_univ_eq_sum_range (fun k ↦ u (k + 1) - u k), Finset.sum_range_sub u P.n]
    dsimp only [u]; rw [dite_eq_left (Nat.lt_succ_self P.n), dite_eq_left (Nat.succ_pos P.n)]
    change P.pts ⟨P.n, Nat.lt_succ_self P.n⟩ - P.pts 0 = b - a
    rw [P.right_eq, P.left_eq]
  rw [← ENNReal.ofReal_sum_of_nonneg fun k _ ↦
    div_nonneg (sub_nonneg.mpr (P.left_lt_right k).le) hba.le, ← Finset.sum_div,
    htel, div_self hba.ne', ENNReal.ofReal_one]

/-- Canonical affine ramp `x ↦ x - a` in `WBVSpace a b p` when `a < b`. -/
noncomputable def ramp (a b : ℝ) (p : ℝ → ℝ) (hab : a < b)
    (hp : Measurable p) (hp1 : ∀ᵐ t ∂(volume.restrict (Icc a b)), 1 ≤ p t) :
    WBVSpace a b p :=
  ⟨fun x ↦ x.val - a, fun _ ↦ sub_self a,
    ⟨b - a, sub_pos.mpr hab, eVarWBV_ramp_div_le_one a b p hab hp hp1⟩⟩

/-- Pointwise evaluation of `ramp a b p hab hp hp1` at `x` equals `x.1 - a`. -/
@[simp, grind =]
theorem ramp_apply (a b : ℝ) (p : ℝ → ℝ) (hab : a < b)
    (hp : Measurable p) (hp1 : ∀ᵐ t ∂(volume.restrict (Icc a b)), 1 ≤ p t)
    (x : Set.Icc a b) :
    ramp a b p hab hp hp1 x = x.val - a := rfl

/-- Exact norm evaluation `‖ramp a b p hab hp.out hp1.out‖ = b - a`. -/
theorem norm_ramp (a b : ℝ) (p : ℝ → ℝ) (hab : a < b)
    [hp : Fact (Measurable p)] [hp1 : Fact (∀ᵐ t ∂(volume.restrict (Icc a b)), 1 ≤ p t)] :
    ‖ramp a b p hab hp.out hp1.out‖ = b - a :=
  le_antisymm
    (wbvNorm_le_of_eVarWBV_le (sub_pos.mpr hab) (eVarWBV_ramp_div_le_one a b p hab hp.out hp1.out))
    (by simpa [abs_of_pos (sub_pos.mpr hab)] using
      abs_apply_le_norm (ramp a b p hab hp.out hp1.out) ⟨b, right_mem_Icc.mpr hab.le⟩)

/-- Nontriviality of `WBVSpace a b p` whenever `a < b`. -/
instance instNontrivial [hab : Fact (a < b)]
    [hp : Fact (Measurable p)] [hp1 : Fact (∀ᵐ t ∂(volume.restrict (Icc a b)), 1 ≤ p t)] :
    Nontrivial (WBVSpace a b p) :=
  ⟨⟨ramp a b p hab.out hp.out hp1.out, 0, fun h ↦ by
    have hn : ‖ramp a b p hab.out hp.out hp1.out‖ = 0 := by rw [h, norm_zero]
    rw [norm_ramp] at hn; linarith [hab.out]⟩⟩

/-- Contractive continuous linear embedding `WBVSpace a b p₁ →L[ℝ] WBVSpace a b p₂` under
pointwise a.e. exponent ordering `p₁ ≤ᵐ p₂` on `Set.Icc a b`. -/
noncomputable def embedOfAeLe {p₁ p₂ : ℝ → ℝ}
    [hp₁ : Fact (Measurable p₁)] [hp₂ : Fact (Measurable p₂)]
    [hp₁1 : Fact (∀ᵐ t ∂(volume.restrict (Icc a b)), 1 ≤ p₁ t)]
    [Fact (∀ᵐ t ∂(volume.restrict (Icc a b)), 1 ≤ p₂ t)]
    (hp₁₂ : ∀ᵐ t ∂(volume.restrict (Icc a b)), p₁ t ≤ p₂ t) :
    WBVSpace a b p₁ →L[ℝ] WBVSpace a b p₂ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ⟨f.toFun, f.map_left', by
        rcases f.mem' with ⟨r, hr, hmod⟩
        exact ⟨r, hr,
          (eVarWBV_le_of_ae_le_of_le_one hp₁.out hp₂.out hp₁1.out hp₁₂ hmod).trans hmod⟩⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 (fun f ↦ by rw [one_mul]; exact wbvNorm_le_of_ae_le hp₁.out hp₂.out hp₁1.out hp₁₂ f.mem')

/-- Pointwise evaluation of `embedOfAeLe hp₁₂ f` agrees with `f`. -/
@[simp, grind =]
theorem embedOfAeLe_apply {p₁ p₂ : ℝ → ℝ}
    [Fact (Measurable p₁)] [Fact (Measurable p₂)]
    [Fact (∀ᵐ t ∂(volume.restrict (Icc a b)), 1 ≤ p₁ t)]
    [Fact (∀ᵐ t ∂(volume.restrict (Icc a b)), 1 ≤ p₂ t)]
    (hp₁₂ : ∀ᵐ t ∂(volume.restrict (Icc a b)), p₁ t ≤ p₂ t)
    (f : WBVSpace a b p₁) (x : Set.Icc a b) : embedOfAeLe hp₁₂ f x = f x := rfl

/-- Norm contraction `‖embedOfAeLe hp₁₂ f‖ ≤ ‖f‖` under pointwise a.e. exponent ordering. -/
theorem norm_embedOfAeLe_le {p₁ p₂ : ℝ → ℝ}
    [hp₁ : Fact (Measurable p₁)] [hp₂ : Fact (Measurable p₂)]
    [hp₁1 : Fact (∀ᵐ t ∂(volume.restrict (Icc a b)), 1 ≤ p₁ t)]
    [Fact (∀ᵐ t ∂(volume.restrict (Icc a b)), 1 ≤ p₂ t)]
    (hp₁₂ : ∀ᵐ t ∂(volume.restrict (Icc a b)), p₁ t ≤ p₂ t)
    (f : WBVSpace a b p₁) : ‖embedOfAeLe hp₁₂ f‖ ≤ ‖f‖ :=
  wbvNorm_le_of_ae_le hp₁.out hp₂.out hp₁1.out hp₁₂ f.mem'

/-- Operator norm bound `‖embedOfAeLe hp₁₂‖ ≤ 1`. -/
theorem norm_embedOfAeLe_opNorm_le {p₁ p₂ : ℝ → ℝ}
    [Fact (Measurable p₁)] [Fact (Measurable p₂)]
    [Fact (∀ᵐ t ∂(volume.restrict (Icc a b)), 1 ≤ p₁ t)]
    [Fact (∀ᵐ t ∂(volume.restrict (Icc a b)), 1 ≤ p₂ t)]
    (hp₁₂ : ∀ᵐ t ∂(volume.restrict (Icc a b)), p₁ t ≤ p₂ t) :
    ‖embedOfAeLe (a := a) (b := b) hp₁₂‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ by
    simpa using norm_embedOfAeLe_le hp₁₂ f

/-- Injectivity of the scale embedding `embedOfAeLe hp₁₂`. -/
theorem embedOfAeLe_injective {p₁ p₂ : ℝ → ℝ}
    [Fact (Measurable p₁)] [Fact (Measurable p₂)]
    [Fact (∀ᵐ t ∂(volume.restrict (Icc a b)), 1 ≤ p₁ t)]
    [Fact (∀ᵐ t ∂(volume.restrict (Icc a b)), 1 ≤ p₂ t)]
    (hp₁₂ : ∀ᵐ t ∂(volume.restrict (Icc a b)), p₁ t ≤ p₂ t) :
    Function.Injective (embedOfAeLe (a := a) (b := b) hp₁₂) :=
  fun _ _ h ↦ by ext x; exact DFunLike.congr_fun h x

private lemma sum_ite_eq_le_of_injective {ι α : Type*} [DecidableEq α] [Fintype ι]
    (φ : ι → α) (hφ : Function.Injective φ) (x : α) (c : ℝ≥0∞) :
    (∑ k : ι, if φ k = x then c else 0) ≤ c := by
  have hcard : (Finset.univ.filter fun k : ι ↦ φ k = x).card ≤ 1 :=
    Finset.card_le_one.mpr fun k₁ hk₁ k₂ hk₂ ↦
      hφ ((Finset.mem_filter.mp hk₁).2.trans (Finset.mem_filter.mp hk₂).2.symm)
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  calc ((Finset.univ.filter fun k : ι ↦ φ k = x).card : ℝ≥0∞) * c
      ≤ (1 : ℕ) * c := by gcongr
    _ = c := by simp

/-- Modular unit-ball bound for a point indicator on `Set.Ioc a b` scaled by `2`. -/
theorem eVarWBV_pointIndicator_div_le_one (a b : ℝ) (p : ℝ → ℝ)
    (hp : Measurable p) (hp1 : ∀ᵐ t ∂(volume.restrict (Icc a b)), 1 ≤ p t) (x : ℝ) :
    eVarWBV p (fun y ↦ (if _ : y ∈ Set.Icc a b then if y = x then (1 : ℝ) else 0 else 0) / 2)
      a b ≤ 1 := by
  rw [eVarWBV_le_iff]; intro P
  let L : Fin P.n → ℝ≥0∞ := fun k ↦ if P.left k = x then ENNReal.ofReal (1 / 2) else 0
  let R : Fin P.n → ℝ≥0∞ := fun k ↦ if P.right k = x then ENNReal.ofReal (1 / 2) else 0
  have hrpow_half : ∀ u v : ℝ, a ≤ u → u < v → v ≤ b →
      (1 / 2 : ℝ) ^ harmonicMeanExp p u v ≤ 1 / 2 := fun u v hau huv hvb ↦ by
    simpa using Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num)
      (one_le_harmonicMeanExp hau huv hvb hp hp1)
  have hterm : ∀ k : Fin P.n, ENNReal.ofReal
      (|(if _ : P.right k ∈ Set.Icc a b then if P.right k = x then (1 : ℝ) else 0 else 0) / 2 -
        (if _ : P.left k ∈ Set.Icc a b then if P.left k = x then (1 : ℝ) else 0 else 0) / 2| ^
        harmonicMeanExp p (P.left k) (P.right k)) ≤ L k + R k := by
    intro k; rw [dite_eq_left (P.mem_Icc_right k), dite_eq_left (P.mem_Icc_left k)]
    have hq := one_le_harmonicMeanExp (P.mem_Icc_left k).1 (P.left_lt_right k)
      (P.mem_Icc_right k).2 hp hp1
    by_cases hL : P.left k = x <;> by_cases hR : P.right k = x
    · exact absurd (hL.trans hR.symm) (P.left_lt_right k).ne
    · simp only [L, R, hL, ↓reduceIte, hR, add_zero]
      rw [show |(0 : ℝ) / 2 - 1 / 2| = 1 / 2 by norm_num]
      exact ENNReal.ofReal_le_ofReal (hrpow_half x (P.right k)
        (hL ▸ (P.mem_Icc_left k).1) (hL ▸ P.left_lt_right k) (P.mem_Icc_right k).2)
    · simp only [L, R, hL, ↓reduceIte, hR, zero_add]
      rw [show |(1 : ℝ) / 2 - 0 / 2| = 1 / 2 by norm_num]
      exact ENNReal.ofReal_le_ofReal (hrpow_half (P.left k) x
        (P.mem_Icc_left k).1 (hR ▸ P.left_lt_right k) (hR ▸ (P.mem_Icc_right k).2))
    · simp only [L, R, hL, ↓reduceIte, hR, add_zero, sub_self, abs_zero,
        Real.zero_rpow (zero_lt_one.trans_le hq).ne', ENNReal.ofReal_zero, le_refl]
  refine (Finset.sum_le_sum fun k _ ↦ hterm k).trans ?_
  rw [Finset.sum_add_distrib]
  have hL_sum : (∑ k : Fin P.n, L k) ≤ ENNReal.ofReal (1 / 2) :=
    sum_ite_eq_le_of_injective P.left
      (P.strictMono.injective.comp (Fin.castSucc_injective (n := P.n))) x _
  have hR_sum : (∑ k : Fin P.n, R k) ≤ ENNReal.ofReal (1 / 2) :=
    sum_ite_eq_le_of_injective P.right
      (P.strictMono.injective.comp (Fin.succ_injective (n := P.n))) x _
  refine (add_le_add hL_sum hR_sum).trans_eq ?_
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
    show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, ENNReal.ofReal_one]

/-- Point indicator function `y ↦ if y = x then 1 else 0` in `WBVSpace a b p` for
`x ∈ Set.Ioc a b`. -/
noncomputable def pointIndicator (a b : ℝ) (p : ℝ → ℝ)
    (hp : Measurable p) (hp1 : ∀ᵐ t ∂(volume.restrict (Icc a b)), 1 ≤ p t)
    (x : ℝ) (hx : x ∈ Set.Ioc a b) : WBVSpace a b p :=
  ⟨fun y ↦ if y.val = x then 1 else 0,
    fun _ ↦ by rw [ite_eq_right]; exact fun h ↦ absurd h hx.1.ne,
    ⟨2, zero_lt_two, eVarWBV_pointIndicator_div_le_one a b p hp hp1 x⟩⟩

/-- Pointwise evaluation of `pointIndicator a b p hp hp1 x hx` at `y`. -/
@[simp, grind =]
theorem pointIndicator_apply (a b : ℝ) (p : ℝ → ℝ)
    (hp : Measurable p) (hp1 : ∀ᵐ t ∂(volume.restrict (Icc a b)), 1 ≤ p t)
    (x : ℝ) (hx : x ∈ Set.Ioc a b) (y : Set.Icc a b) :
    pointIndicator a b p hp hp1 x hx y = if y.val = x then 1 else 0 := rfl

/-- Norm upper bound `‖pointIndicator a b p hp.out hp1.out x hx‖ ≤ 2`. -/
theorem norm_pointIndicator_le (a b : ℝ) (p : ℝ → ℝ)
    [hp : Fact (Measurable p)] [hp1 : Fact (∀ᵐ t ∂(volume.restrict (Icc a b)), 1 ≤ p t)]
    (x : ℝ) (hx : x ∈ Set.Ioc a b) : ‖pointIndicator a b p hp.out hp1.out x hx‖ ≤ 2 :=
  wbvNorm_le_of_eVarWBV_le zero_lt_two (eVarWBV_pointIndicator_div_le_one a b p hp.out hp1.out x)

/-- Distinct point indicators in `Set.Ioc a b` are separated by norm at least `2`. -/
theorem two_le_norm_pointIndicator_sub (a b : ℝ) (p : ℝ → ℝ)
    [hp : Fact (Measurable p)] [hp1 : Fact (∀ᵐ t ∂(volume.restrict (Icc a b)), 1 ≤ p t)]
    {x y : ℝ} (hx : x ∈ Set.Ioc a b) (hy : y ∈ Set.Ioc a b) (hxy : x ≠ y) :
    2 ≤ ‖pointIndicator a b p hp.out hp1.out x hx -
      pointIndicator a b p hp.out hp1.out y hy‖ := by
  let fx := pointIndicator a b p hp.out hp1.out x hx
  let fy := pointIndicator a b p hp.out hp1.out y hy
  have hosc := abs_apply_sub_le_norm (fx - fy) ⟨y, hy.1.le, hy.2⟩ ⟨x, hx.1.le, hx.2⟩
  have hval : (fx - fy) ⟨y, hy.1.le, hy.2⟩ - (fx - fy) ⟨x, hx.1.le, hx.2⟩ = -2 := by
    simp only [fx, fy, sub_apply, pointIndicator_apply]; split_ifs <;> simp_all; norm_num
  rw [hval, show |(-2 : ℝ)| = 2 by norm_num] at hosc; exact hosc

/-- Non-separability of `WBVSpace a b p` whenever `a < b`. -/
theorem not_separableSpace (hab : a < b)
    [hp : Fact (Measurable p)] [hp1 : Fact (∀ᵐ t ∂(volume.restrict (Icc a b)), 1 ≤ p t)] :
    ¬ TopologicalSpace.SeparableSpace (WBVSpace a b p) := by
  intro hsep
  obtain ⟨u, hu⟩ := TopologicalSpace.exists_dense_seq (WBVSpace a b p)
  choose φ hφ using fun x : Set.Ioc a b ↦
    Metric.denseRange_iff.mp hu (pointIndicator a b p hp.out hp1.out x.val x.property) (1 / 2)
        (by norm_num)
  have hinj : Function.Injective φ := by
    intro x y heq; by_contra hne
    have hsep2 : 2 ≤ dist (pointIndicator a b p hp.out hp1.out x.val x.property)
        (pointIndicator a b p hp.out hp1.out y.val y.property) := by
      rw [dist_eq_norm]
      exact two_le_norm_pointIndicator_sub a b p x.property y.property (Subtype.coe_ne_coe.mpr hne)
    have htri := dist_triangle (pointIndicator a b p hp.out hp1.out x.val x.property) (u (φ x))
      (pointIndicator a b p hp.out hp1.out y.val y.property)
    have hy' : dist (u (φ x)) (pointIndicator a b p hp.out hp1.out y.val y.property) < 1 / 2 := by
      rw [heq, dist_comm]; exact hφ y
    linarith [hφ x]
  have hcard : Cardinal.continuum ≤ Cardinal.aleph0 := by
    calc Cardinal.continuum = Cardinal.mk (Set.Ioc a b) := (Cardinal.mk_Ioc_real hab).symm
      _ ≤ Cardinal.mk ℕ := Cardinal.mk_le_of_injective hinj
      _ = Cardinal.aleph0 := Cardinal.mk_nat
  exact (not_le_of_gt Cardinal.aleph0_lt_continuum) hcard

end API

end WBVSpace

end VariableWiener

end
