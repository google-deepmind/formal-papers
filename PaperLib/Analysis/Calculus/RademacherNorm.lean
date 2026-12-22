/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Function.EssSup
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.Analysis.Calculus.Rademacher

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Measure.Haar.Disintegration
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Minimal Global Lipschitz Constants and Essential-Supremum Rademacher Theorem

This module develops the minimal global Lipschitz constant `LipschitzNorm.eLipschitzConst` (valued
in `ℝ≥0∞`) and `LipschitzNorm.lipschitzConst` (valued in `ℝ`) for maps between pseudometric
spaces, together with Rademacher's theorem for locally Lipschitz maps between finite-dimensional
real normed spaces and the exact identification of the minimal Lipschitz constant with the
essential supremum of the Fréchet derivative operator norm.

## Main declarations

* `LipschitzNorm.eLipschitzConst`, `LipschitzNorm.eLipschitzConst_def`,
  `LipschitzNorm.eLipschitzConst_le_of_lipschitzWith`, `LipschitzNorm.eLipschitzConst_eq_top_iff`,
  `LipschitzNorm.eLipschitzConst_lt_top_iff`, `LipschitzNorm.eLipschitzConst_const`,
  `LipschitzNorm.eLipschitzConst_id_le_one`, `LipschitzNorm.eLipschitzConst_id`,
  `LipschitzNorm.coe_toNNReal_eLipschitzConst`,
  `LipschitzNorm.lipschitzWith_eLipschitzConst_toNNReal`,
  `LipschitzNorm.edist_le_eLipschitzConst_mul`, `LipschitzNorm.eLipschitzConst_comp_le`:
  extended-nonnegative-real minimal global Lipschitz constant and its attainment and composition
  calculus.
* `LipschitzNorm.lipschitzConst`, `LipschitzNorm.lipschitzConst_def`,
  `LipschitzNorm.lipschitzConst_nonneg`, `LipschitzNorm.lipschitzConst_eq_zero_of_not_lipschitz`,
  `LipschitzNorm.lipschitzConst_le_of_lipschitzWith`, `LipschitzNorm.lipschitzConst_const`,
  `LipschitzNorm.lipschitzConst_id_le_one`, `LipschitzNorm.lipschitzConst_id`,
  `LipschitzNorm.lipschitzWith_lipschitzConst`, `LipschitzNorm.dist_le_lipschitzConst_mul`,
  `LipschitzNorm.lipschitzConst_le_iff`, `LipschitzNorm.lipschitzConst_comp_le`: real-valued
  minimal global Lipschitz constant and its metric bounds.
* `LocallyLipschitz.ae_differentiableAt`: Rademacher's almost-everywhere differentiability
  theorem for locally Lipschitz maps between finite-dimensional real normed spaces with respect
  to any additive Haar measure.
* `LipschitzNorm.essSup_nnnorm_fderiv_le_eLipschitzConst`,
  `LipschitzNorm.eLipschitzConst_le_essSup_nnnorm_fderiv`,
  `LipschitzNorm.eLipschitzConst_eq_essSup_nnnorm_fderiv`,
  `LipschitzNorm.lipschitzConst_eq_essSup_norm_fderiv`: equality of the minimal global Lipschitz
  constant with the essential supremum of `‖fderiv ℝ f x‖₊` for locally Lipschitz and globally
  Lipschitz maps.
* `LipschitzNorm.euclidean_eLipschitzConst_eq_essSup_nnnorm_fderiv`,
  `LipschitzNorm.euclidean_lipschitzConst_eq_essSup_fderiv`: specializations to
  `EuclideanSpace ℝ (Fin n)` equipped with Lebesgue measure `volume`.
* `LipschitzNorm.lipschitzConst_abs_eq_one`, `LipschitzNorm.locallyLipschitz_sq`,
  `LipschitzNorm.eLipschitzConst_sq_eq_top`: nontrivial witnesses for `abs` (with
  `lipschitzConst abs = 1`) and `fun x : ℝ ↦ x ^ 2` (locally Lipschitz with
  `eLipschitzConst = ⊤`).

## References

* Maksym Shamrai, *Closed-Form Robustness Bounds for Second-Order Pruning of Neural Controller
  Policies*, arXiv:2507.02953 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Measure Metric Set
open scoped ContDiff ENNReal NNReal Topology

/-! ### Minimal Global Lipschitz Constants -/

namespace LipschitzNorm

section MinimalLipschitz

/-- The extended-nonnegative-real minimal global Lipschitz constant of a map `f : E → F`
between pseudoemetric spaces, defined as the infimum in `ℝ≥0∞` of all `K : ℝ≥0` such that
`LipschitzWith K f` (taking the value `⊤` when `f` is not globally Lipschitz). -/
@[expose] noncomputable def eLipschitzConst {E F : Type*}
    [PseudoEMetricSpace E] [PseudoEMetricSpace F] (f : E → F) : ℝ≥0∞ :=
  ⨅ (K : ℝ≥0) (_ : LipschitzWith K f), (K : ℝ≥0∞)

/-- Definitional unfolding of `LipschitzNorm.eLipschitzConst`. -/
theorem eLipschitzConst_def {E F : Type*} [PseudoEMetricSpace E] [PseudoEMetricSpace F]
    (f : E → F) :
    eLipschitzConst f = ⨅ (K : ℝ≥0) (_ : LipschitzWith K f), (K : ℝ≥0∞) :=
  rfl

/-- Any global `LipschitzWith K` bound dominates `LipschitzNorm.eLipschitzConst f`. -/
theorem eLipschitzConst_le_of_lipschitzWith {E F : Type*} [PseudoEMetricSpace E]
    [PseudoEMetricSpace F] {f : E → F} {K : ℝ≥0} (hf : LipschitzWith K f) :
    eLipschitzConst f ≤ K :=
  iInf₂_le K hf

/-- A map has `LipschitzNorm.eLipschitzConst f = ⊤` if and only if it is not globally
Lipschitz. -/
@[simp]
theorem eLipschitzConst_eq_top_iff {E F : Type*} [PseudoEMetricSpace E] [PseudoEMetricSpace F]
    {f : E → F} :
    eLipschitzConst f = ⊤ ↔ ¬ ∃ K : ℝ≥0, LipschitzWith K f := by
  constructor
  · rintro htop ⟨K, hK⟩
    exact absurd (htop ▸ eLipschitzConst_le_of_lipschitzWith hK) (not_le_of_gt ENNReal.coe_lt_top)
  · intro hnot
    rw [eLipschitzConst_def]
    refine iInf_eq_top.mpr fun K ↦ iInf_eq_top.mpr fun hK ↦ ?_
    exact False.elim (hnot ⟨K, hK⟩)

/-- A map has `LipschitzNorm.eLipschitzConst f < ⊤` if and only if it is globally Lipschitz. -/
@[simp]
theorem eLipschitzConst_lt_top_iff {E F : Type*} [PseudoEMetricSpace E] [PseudoEMetricSpace F]
    {f : E → F} :
    eLipschitzConst f < ⊤ ↔ ∃ K : ℝ≥0, LipschitzWith K f := by
  rw [lt_top_iff_ne_top, ne_eq, eLipschitzConst_eq_top_iff, not_not]

/-- Every constant map has `LipschitzNorm.eLipschitzConst` equal to `0`. -/
@[simp]
theorem eLipschitzConst_const {E F : Type*} [PseudoEMetricSpace E] [PseudoEMetricSpace F]
    (c : F) :
    eLipschitzConst (fun _ : E ↦ c) = 0 :=
  le_antisymm (by simpa using eLipschitzConst_le_of_lipschitzWith (LipschitzWith.const c)) bot_le

/-- On any pseudoemetric space, the identity map satisfies `eLipschitzConst id ≤ 1`. -/
theorem eLipschitzConst_id_le_one {E : Type*} [PseudoEMetricSpace E] :
    eLipschitzConst (id : E → E) ≤ 1 := by
  simpa using eLipschitzConst_le_of_lipschitzWith (LipschitzWith.id (α := E))

/-- On any nontrivial metric space, the identity map has `eLipschitzConst id = 1`. -/
@[simp]
theorem eLipschitzConst_id {E : Type*} [MetricSpace E] [Nontrivial E] :
    eLipschitzConst (id : E → E) = 1 := by
  refine le_antisymm eLipschitzConst_id_le_one (le_iInf₂ fun K hK ↦ ?_)
  obtain ⟨x, y, hxy⟩ := exists_pair_ne E
  have hpos : 0 < edist x y := edist_pos.mpr hxy
  have hne : edist x y ≠ ⊤ := edist_ne_top x y
  have hle : edist x y ≤ (K : ℝ≥0∞) * edist x y := hK x y
  have hdiv : edist x y / edist x y ≤ (K : ℝ≥0∞) :=
    ENNReal.div_le_of_le_mul' (by simpa [mul_comm] using hle)
  rwa [ENNReal.div_self hpos.ne' hne] at hdiv

/-- For a globally Lipschitz map, coercing `(eLipschitzConst f).toNNReal` back to `ℝ≥0∞`
recovers `eLipschitzConst f`. -/
theorem coe_toNNReal_eLipschitzConst {E F : Type*} [PseudoEMetricSpace E] [PseudoEMetricSpace F]
    {f : E → F} (hf : ∃ K : ℝ≥0, LipschitzWith K f) :
    ((eLipschitzConst f).toNNReal : ℝ≥0∞) = eLipschitzConst f :=
  ENNReal.coe_toNNReal (eLipschitzConst_lt_top_iff.mpr hf).ne

/-- Every globally Lipschitz map between pseudometric spaces attains its minimal Lipschitz
constant `(eLipschitzConst f).toNNReal`. -/
theorem lipschitzWith_eLipschitzConst_toNNReal {E F : Type*} [PseudoMetricSpace E]
    [PseudoMetricSpace F] {f : E → F} (hf : ∃ K : ℝ≥0, LipschitzWith K f) :
    LipschitzWith (eLipschitzConst f).toNNReal f := by
  intro x y
  rw [coe_toNNReal_eLipschitzConst hf]
  rcases eq_or_ne (edist x y) 0 with h0 | hpos
  · obtain ⟨K₀, hK₀⟩ := hf
    have hfx : edist (f x) (f y) ≤ 0 := by
      simpa [h0] using hK₀ x y
    rw [h0, mul_zero]
    exact hfx
  · have hdiv : edist (f x) (f y) / edist x y ≤ eLipschitzConst f := by
      refine le_iInf₂ fun K hK ↦ ENNReal.div_le_of_le_mul' ?_
      simpa [mul_comm] using hK x y
    exact (ENNReal.div_le_iff_le_mul (Or.inl hpos) (Or.inl (edist_lt_top x y).ne)).mp hdiv

/-- Extended-distance Lipschitz inequality with constant `eLipschitzConst f` for any globally
Lipschitz map between pseudometric spaces. -/
theorem edist_le_eLipschitzConst_mul {E F : Type*} [PseudoMetricSpace E] [PseudoMetricSpace F]
    {f : E → F} (hf : ∃ K : ℝ≥0, LipschitzWith K f) (x y : E) :
    edist (f x) (f y) ≤ eLipschitzConst f * edist x y := by
  have hlip := lipschitzWith_eLipschitzConst_toNNReal hf x y
  rwa [coe_toNNReal_eLipschitzConst hf] at hlip

/-- Submultiplicativity of `eLipschitzConst` under composition of globally Lipschitz maps. -/
theorem eLipschitzConst_comp_le {E F G : Type*} [PseudoMetricSpace E] [PseudoMetricSpace F]
    [PseudoMetricSpace G] {g : F → G} {f : E → F}
    (hg : ∃ K : ℝ≥0, LipschitzWith K g) (hf : ∃ K : ℝ≥0, LipschitzWith K f) :
    eLipschitzConst (g ∘ f) ≤ eLipschitzConst g * eLipschitzConst f := by
  have hcomp := (lipschitzWith_eLipschitzConst_toNNReal hg).comp
    (lipschitzWith_eLipschitzConst_toNNReal hf)
  have hle := eLipschitzConst_le_of_lipschitzWith hcomp
  rwa [ENNReal.coe_mul, coe_toNNReal_eLipschitzConst hg, coe_toNNReal_eLipschitzConst hf] at hle

/-- The real-valued minimal global Lipschitz constant of a map `f : E → F` between pseudoemetric
spaces, defined as `(eLipschitzConst f).toReal` (taking the totalized value `0` when `f` is not
globally Lipschitz). -/
@[expose] noncomputable def lipschitzConst {E F : Type*}
    [PseudoEMetricSpace E] [PseudoEMetricSpace F] (f : E → F) : ℝ :=
  (eLipschitzConst f).toReal

/-- Definitional unfolding of `LipschitzNorm.lipschitzConst`. -/
theorem lipschitzConst_def {E F : Type*} [PseudoEMetricSpace E] [PseudoEMetricSpace F]
    (f : E → F) :
    lipschitzConst f = (eLipschitzConst f).toReal :=
  rfl

/-- `LipschitzNorm.lipschitzConst f` is always nonnegative. -/
theorem lipschitzConst_nonneg {E F : Type*} [PseudoEMetricSpace E] [PseudoEMetricSpace F]
    (f : E → F) :
    0 ≤ lipschitzConst f :=
  ENNReal.toReal_nonneg

/-- If `f` is not globally Lipschitz, its totalized real constant `lipschitzConst f` equals `0`. -/
theorem lipschitzConst_eq_zero_of_not_lipschitz {E F : Type*} [PseudoEMetricSpace E]
    [PseudoEMetricSpace F] {f : E → F} (hf : ¬ ∃ K : ℝ≥0, LipschitzWith K f) :
    lipschitzConst f = 0 := by
  rw [lipschitzConst_def, eLipschitzConst_eq_top_iff.mpr hf, ENNReal.toReal_top]

/-- Any global `LipschitzWith K` bound dominates `LipschitzNorm.lipschitzConst f`. -/
theorem lipschitzConst_le_of_lipschitzWith {E F : Type*} [PseudoEMetricSpace E]
    [PseudoEMetricSpace F] {f : E → F} {K : ℝ≥0} (hf : LipschitzWith K f) :
    lipschitzConst f ≤ K := by
  rw [lipschitzConst_def, ← ENNReal.coe_toReal K]
  exact ENNReal.toReal_mono ENNReal.coe_ne_top (eLipschitzConst_le_of_lipschitzWith hf)

/-- Every constant map has `LipschitzNorm.lipschitzConst` equal to `0`. -/
@[simp]
theorem lipschitzConst_const {E F : Type*} [PseudoEMetricSpace E] [PseudoEMetricSpace F]
    (c : F) :
    lipschitzConst (fun _ : E ↦ c) = 0 := by
  simp [lipschitzConst_def]

/-- On any pseudoemetric space, the identity map satisfies `lipschitzConst id ≤ 1`. -/
theorem lipschitzConst_id_le_one {E : Type*} [PseudoEMetricSpace E] :
    lipschitzConst (id : E → E) ≤ 1 := by
  simpa using lipschitzConst_le_of_lipschitzWith (LipschitzWith.id (α := E))

/-- On any nontrivial metric space, the identity map has `lipschitzConst id = 1`. -/
@[simp]
theorem lipschitzConst_id {E : Type*} [MetricSpace E] [Nontrivial E] :
    lipschitzConst (id : E → E) = 1 := by
  simp [lipschitzConst_def]

/-- Every globally Lipschitz map between pseudometric spaces satisfies `LipschitzWith` with its
real minimal constant `⟨lipschitzConst f, lipschitzConst_nonneg f⟩`. -/
theorem lipschitzWith_lipschitzConst {E F : Type*} [PseudoMetricSpace E] [PseudoMetricSpace F]
    {f : E → F} (hf : ∃ K : ℝ≥0, LipschitzWith K f) :
    LipschitzWith ⟨lipschitzConst f, lipschitzConst_nonneg f⟩ f := by
  have hnn : (⟨lipschitzConst f, lipschitzConst_nonneg f⟩ : ℝ≥0) =
      (eLipschitzConst f).toNNReal := by
    ext
    rfl
  rw [hnn]
  exact lipschitzWith_eLipschitzConst_toNNReal hf

/-- Real distance inequality `dist (f x) (f y) ≤ lipschitzConst f * dist x y` for any globally
Lipschitz map between pseudometric spaces. -/
theorem dist_le_lipschitzConst_mul {E F : Type*} [PseudoMetricSpace E] [PseudoMetricSpace F]
    {f : E → F} (hf : ∃ K : ℝ≥0, LipschitzWith K f) (x y : E) :
    dist (f x) (f y) ≤ lipschitzConst f * dist x y :=
  (lipschitzWith_lipschitzConst hf).dist_le_mul x y

/-- Order characterization of `lipschitzConst`: for a globally Lipschitz map `f` and `0 ≤ C`,
`lipschitzConst f ≤ C` if and only if `dist (f x) (f y) ≤ C * dist x y` for all `x, y`. -/
theorem lipschitzConst_le_iff {E F : Type*} [PseudoMetricSpace E] [PseudoMetricSpace F]
    {f : E → F} (hf : ∃ K : ℝ≥0, LipschitzWith K f) {C : ℝ} (hC : 0 ≤ C) :
    lipschitzConst f ≤ C ↔ ∀ x y : E, dist (f x) (f y) ≤ C * dist x y := by
  refine ⟨fun h x y ↦ (dist_le_lipschitzConst_mul hf x y).trans
    (mul_le_mul_of_nonneg_right h dist_nonneg), fun h ↦ ?_⟩
  exact lipschitzConst_le_of_lipschitzWith (LipschitzWith.of_dist_le_mul (K := ⟨C, hC⟩) h)

/-- Submultiplicativity of `lipschitzConst` under composition of globally Lipschitz maps. -/
theorem lipschitzConst_comp_le {E F G : Type*} [PseudoMetricSpace E] [PseudoMetricSpace F]
    [PseudoMetricSpace G] {g : F → G} {f : E → F}
    (hg : ∃ K : ℝ≥0, LipschitzWith K g) (hf : ∃ K : ℝ≥0, LipschitzWith K f) :
    lipschitzConst (g ∘ f) ≤ lipschitzConst g * lipschitzConst f := by
  rw [lipschitzConst_def, lipschitzConst_def, lipschitzConst_def,
    ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono
    (ENNReal.mul_ne_top (eLipschitzConst_lt_top_iff.mpr hg).ne
      (eLipschitzConst_lt_top_iff.mpr hf).ne)
    (eLipschitzConst_comp_le hg hf)

end MinimalLipschitz

end LipschitzNorm

/-! ### Rademacher's Theorem and Essential-Supremum Derivative Equality -/

namespace LocallyLipschitz

section Rademacher

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- **Rademacher's theorem** for locally Lipschitz functions: a locally Lipschitz map between
finite-dimensional real normed spaces is Fréchet differentiable almost everywhere with respect to
any additive Haar measure. -/
theorem ae_differentiableAt {f : E → F} (hf : LocallyLipschitz f) :
    ∀ᵐ x ∂μ, DifferentiableAt ℝ f x := by
  filter_upwards [hf.locallyLipschitzOn.ae_differentiableAt_of_mem isOpen_univ] with x hx
  exact hx (mem_univ x)

end Rademacher

end LocallyLipschitz

namespace LipschitzNorm

section LocallyLipschitzRademacher

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- The essential supremum of `(‖fderiv ℝ f x‖₊ : ℝ≥0∞)` with respect to an additive Haar measure
is bounded above by `LipschitzNorm.eLipschitzConst f`. -/
theorem essSup_nnnorm_fderiv_le_eLipschitzConst {f : E → F} (hf : LocallyLipschitz f) :
    essSup (fun x ↦ (‖fderiv ℝ f x‖₊ : ℝ≥0∞)) μ ≤ eLipschitzConst f := by
  refine le_iInf₂ fun K hK ↦ essSup_le_of_ae_le (K : ℝ≥0∞) ?_
  filter_upwards [hf.ae_differentiableAt (μ := μ)] with x _
  exact ENNReal.coe_le_coe.mpr (norm_fderiv_le_of_lipschitz ℝ hK)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ F] in
private lemma norm_sub_le_of_ae_line_mem {f : E → F} (hf : LocallyLipschitz f) {M : ℝ≥0}
    {s : Set E} (hs : ∀ z ∈ s, DifferentiableAt ℝ f z ∧ ‖fderiv ℝ f z‖ ≤ (M : ℝ))
    {p v : E} (hp : ∀ᵐ t : ℝ ∂volume, p + t • v ∈ s) :
    ‖f (p + v) - f p‖ ≤ (M : ℝ) * ‖v‖ := by
  obtain ⟨ℓ, hℓ_norm, hℓ_apply⟩ := exists_dual_vector'' ℝ (f (p + v) - f p)
  let γ : ℝ → E := fun t ↦ p + t • v
  have hγ_lip : LipschitzWith ‖v‖₊ γ := by
    refine LipschitzWith.of_dist_le_mul fun t₁ t₂ ↦ ?_
    simp [γ, dist_eq_norm, ← sub_smul, norm_smul, mul_comm]
  have hφ_loc : LocallyLipschitz (fun t : ℝ ↦ ℓ (f (γ t))) :=
    (ℓ.lipschitzWith.locallyLipschitz.comp hf).comp hγ_lip.locallyLipschitz
  obtain ⟨Kφ, hφ_lip⟩ :=
    hφ_loc.locallyLipschitzOn.exists_lipschitzOnWith_of_compact isCompact_uIcc
  have hφ_int : ∫ t in (0 : ℝ)..1, deriv (fun u ↦ ℓ (f (γ u))) t = ℓ (f (γ 1)) - ℓ (f (γ 0)) :=
    hφ_lip.absolutelyContinuousOnInterval.integral_deriv_eq_sub
  have hφ_sub : ℓ (f (γ 1)) - ℓ (f (γ 0)) = ‖f (p + v) - f p‖ := by
    simp only [γ, one_smul, zero_smul, add_zero, ← map_sub, hℓ_apply,
      RCLike.ofReal_real_eq_id, id_eq]
  have hae_deriv : ∀ᵐ t : ℝ ∂volume, ‖deriv (fun u ↦ ℓ (f (γ u))) t‖ ≤ (M : ℝ) * ‖v‖ := by
    filter_upwards [hp] with t ht
    obtain ⟨hf_diff, hf_norm⟩ := hs (p + t • v) ht
    have hγ_deriv : HasDerivAt γ v t := by
      simpa [γ] using ((hasDerivAt_id t).smul_const v).const_add p
    have hf_diff' : DifferentiableAt ℝ f (γ t) := hf_diff
    have h_deriv : HasDerivAt (fun u ↦ ℓ (f (γ u))) ((ℓ.comp (fderiv ℝ f (p + t • v))) v) t :=
      ((ℓ.hasFDerivAt (x := f (γ t))).comp (γ t) hf_diff'.hasFDerivAt).comp_hasDerivAt t hγ_deriv
    rw [h_deriv.deriv]
    calc ‖(ℓ.comp (fderiv ℝ f (p + t • v))) v‖
      _ ≤ ‖ℓ‖ * ‖(fderiv ℝ f (p + t • v)) v‖ := ℓ.le_opNorm _
      _ ≤ 1 * (‖fderiv ℝ f (p + t • v)‖ * ‖v‖) :=
        mul_le_mul hℓ_norm ((fderiv ℝ f (p + t • v)).le_opNorm v) (norm_nonneg _) zero_le_one
      _ ≤ 1 * ((M : ℝ) * ‖v‖) := by gcongr
      _ = (M : ℝ) * ‖v‖ := one_mul _
  have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const_ae
    (a := (0 : ℝ)) (b := 1) (C := (M : ℝ) * ‖v‖) (hae_deriv.mono fun t ht _ ↦ ht)
  rw [hφ_int, hφ_sub, Real.norm_of_nonneg (norm_nonneg _)] at hint_le
  simpa using hint_le

/-- For any locally Lipschitz map between finite-dimensional real normed spaces,
`LipschitzNorm.eLipschitzConst f` is bounded above by the essential supremum of
`(‖fderiv ℝ f x‖₊ : ℝ≥0∞)` with respect to any additive Haar measure. -/
theorem eLipschitzConst_le_essSup_nnnorm_fderiv {f : E → F} (hf : LocallyLipschitz f) :
    eLipschitzConst f ≤ essSup (fun x ↦ (‖fderiv ℝ f x‖₊ : ℝ≥0∞)) μ := by
  cases hS : essSup (fun x ↦ (‖fderiv ℝ f x‖₊ : ℝ≥0∞)) μ using ENNReal.recTopCoe with
  | top => exact le_top
  | coe M =>
    refine eLipschitzConst_le_of_lipschitzWith ?_
    have hae_le : ∀ᵐ z ∂μ, (‖fderiv ℝ f z‖₊ : ℝ≥0∞) ≤ (M : ℝ≥0∞) := by
      simpa [← hS] using (ae_le_essSup :
        ∀ᵐ z ∂μ, (‖fderiv ℝ f z‖₊ : ℝ≥0∞) ≤ essSup (fun x ↦ (‖fderiv ℝ f x‖₊ : ℝ≥0∞)) μ)
    have hae : ∀ᵐ z ∂μ, DifferentiableAt ℝ f z ∧ ‖fderiv ℝ f z‖ ≤ (M : ℝ) := by
      filter_upwards [hf.ae_differentiableAt (μ := μ), hae_le] with z hzdiff hzle
      exact ⟨hzdiff, NNReal.coe_le_coe.mpr (ENNReal.coe_le_coe.mp hzle)⟩
    obtain ⟨N, hbadN, hNmeas, hNzero⟩ := exists_measurable_superset_of_null (ae_iff.mp hae)
    set s : Set E := Nᶜ
    have hs_spec : ∀ z ∈ s, DifferentiableAt ℝ f z ∧ ‖fderiv ℝ f z‖ ≤ (M : ℝ) := by
      intro z hz
      by_contra hnot
      exact hz (hbadN hnot)
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    set v : E := y - x
    let L : ℝ →ₗ[ℝ] E := LinearMap.toSpanSingleton ℝ E v
    have hdisint : ∀ᵐ p ∂μ, ∀ᵐ t : ℝ ∂volume, p + t • v ∈ s := by
      simpa [s, L, LinearMap.toSpanSingleton_apply] using
        (ae_ae_add_linearMap_mem_iff L volume μ hNmeas.compl).mpr (compl_mem_ae_iff.mpr hNzero)
    have hdense : Dense {p : E | ∀ᵐ t : ℝ ∂volume, p + t • v ∈ s} :=
      Measure.dense_of_ae hdisint
    have hclosed : IsClosed {p : E | ‖f (p + v) - f p‖ ≤ (M : ℝ) * ‖v‖} :=
      isClosed_le ((hf.continuous.comp (continuous_add_const v)).sub hf.continuous).norm
        continuous_const
    have huniv : univ ⊆ {p : E | ‖f (p + v) - f p‖ ≤ (M : ℝ) * ‖v‖} :=
      hdense.closure_eq ▸ closure_minimal (fun p hp ↦ norm_sub_le_of_ae_line_mem hf hs_spec hp)
        hclosed
    simpa [dist_eq_norm, norm_sub_rev, v] using huniv (mem_univ x)

/-- **Essential-supremum Rademacher theorem** (extended-nonnegative-real form): for every locally
Lipschitz map `f : E → F` between finite-dimensional real normed spaces and any additive Haar
measure `μ` on `E`, `LipschitzNorm.eLipschitzConst f` equals the essential supremum of
`(‖fderiv ℝ f x‖₊ : ℝ≥0∞)` with respect to `μ`. -/
theorem eLipschitzConst_eq_essSup_nnnorm_fderiv {f : E → F} (hf : LocallyLipschitz f) :
    eLipschitzConst f = essSup (fun x ↦ (‖fderiv ℝ f x‖₊ : ℝ≥0∞)) μ :=
  le_antisymm (eLipschitzConst_le_essSup_nnnorm_fderiv hf)
    (essSup_nnnorm_fderiv_le_eLipschitzConst hf)

/-- **Essential-supremum Rademacher theorem** (real-valued form): for every globally Lipschitz map
`f : E → F` between finite-dimensional real normed spaces and any additive Haar measure `μ` on `E`,
`LipschitzNorm.lipschitzConst f` equals `(essSup (fun x ↦ (‖fderiv ℝ f x‖₊ : ℝ≥0∞)) μ).toReal`.
-/
theorem lipschitzConst_eq_essSup_norm_fderiv {f : E → F}
    (hf : ∃ K : ℝ≥0, LipschitzWith K f) :
    lipschitzConst f = (essSup (fun x ↦ (‖fderiv ℝ f x‖₊ : ℝ≥0∞)) μ).toReal := by
  obtain ⟨K, hK⟩ := hf
  rw [lipschitzConst_def, eLipschitzConst_eq_essSup_nnnorm_fderiv (μ := μ) hK.locallyLipschitz]

/-- Specialization of `eLipschitzConst_eq_essSup_nnnorm_fderiv` to `EuclideanSpace ℝ (Fin n)`
equipped with Lebesgue measure `volume`. -/
theorem euclidean_eLipschitzConst_eq_essSup_nnnorm_fderiv {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → F} (hf : LocallyLipschitz f) :
    eLipschitzConst f =
      essSup (fun x : EuclideanSpace ℝ (Fin n) ↦ (‖fderiv ℝ f x‖₊ : ℝ≥0∞)) volume :=
  eLipschitzConst_eq_essSup_nnnorm_fderiv hf

/-- Specialization of `lipschitzConst_eq_essSup_norm_fderiv` to `EuclideanSpace ℝ (Fin n)`
equipped with Lebesgue measure `volume`. -/
theorem euclidean_lipschitzConst_eq_essSup_fderiv {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → F} (hf : ∃ K : ℝ≥0, LipschitzWith K f) :
    lipschitzConst f =
      (essSup (fun x : EuclideanSpace ℝ (Fin n) ↦ (‖fderiv ℝ f x‖₊ : ℝ≥0∞)) volume).toReal :=
  lipschitzConst_eq_essSup_norm_fderiv hf

end LocallyLipschitzRademacher

/-! ### Nontrivial Witnesses -/

section Witnesses

/-- The real absolute value function `abs : ℝ → ℝ` has minimal global Lipschitz constant `1`. -/
theorem lipschitzConst_abs_eq_one : lipschitzConst (abs : ℝ → ℝ) = 1 := by
  have hlip : LipschitzWith 1 (abs : ℝ → ℝ) :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      simpa [Real.dist_eq] using abs_abs_sub_abs_le_abs_sub x y
  refine le_antisymm (by simpa using lipschitzConst_le_of_lipschitzWith hlip) ?_
  have hdist := dist_le_lipschitzConst_mul ⟨1, hlip⟩ 1 0
  simpa using hdist

/-- The squaring map `fun x : ℝ ↦ x ^ 2` is locally Lipschitz on `ℝ`. -/
theorem locallyLipschitz_sq : LocallyLipschitz (fun x : ℝ ↦ x ^ 2) := by
  intro x
  refine ⟨⟨2 * |x| + 2, by positivity⟩, Metric.ball x 1, Metric.ball_mem_nhds x zero_lt_one, ?_⟩
  refine LipschitzOnWith.of_dist_le_mul fun y hy z hz ↦ ?_
  rw [Real.dist_eq, Real.dist_eq, sq_sub_sq, abs_mul]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg (y - z))
  have hyx : |y - x| < 1 := Real.dist_eq y x ▸ Metric.mem_ball.mp hy
  have hzx : |z - x| < 1 := Real.dist_eq z x ▸ Metric.mem_ball.mp hz
  have hid : y + z = (y - x) + (z - x) + 2 * x := by ring
  rw [hid]
  calc |(y - x) + (z - x) + 2 * x|
    _ ≤ |(y - x) + (z - x)| + |2 * x| := abs_add_le _ _
    _ ≤ (|y - x| + |z - x|) + 2 * |x| := by
      gcongr
      · exact abs_add_le _ _
      · rw [abs_mul, abs_of_pos zero_lt_two]
    _ ≤ 2 * |x| + 2 := by linarith

/-- The squaring map `fun x : ℝ ↦ x ^ 2` is locally Lipschitz yet not globally Lipschitz, so its
extended-nonnegative-real minimal global Lipschitz constant equals `⊤`. -/
theorem eLipschitzConst_sq_eq_top : eLipschitzConst (fun x : ℝ ↦ x ^ 2) = ⊤ := by
  rw [eLipschitzConst_eq_top_iff]
  rintro ⟨K, hK⟩
  have hle : dist (((K : ℝ) + 1) ^ 2) ((0 : ℝ) ^ 2) ≤ (K : ℝ) * dist ((K : ℝ) + 1) 0 :=
    hK.dist_le_mul ((K : ℝ) + 1) 0
  have hK0 : 0 ≤ (K : ℝ) := K.coe_nonneg
  have hpos1 : 0 ≤ ((K : ℝ) + 1) ^ 2 := sq_nonneg _
  have hpos2 : 0 ≤ (K : ℝ) + 1 := by linarith
  simp only [Real.dist_eq, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero,
    abs_of_nonneg hpos1, abs_of_nonneg hpos2] at hle
  nlinarith

end Witnesses

end LipschitzNorm
