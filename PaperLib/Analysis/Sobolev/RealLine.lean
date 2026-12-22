/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Sobolev.RealLineH2
public import PaperLib.Analysis.Sobolev.Stampacchia.Clamp
public import TauCeti.Analysis.Sobolev.W1p.Interval.Representative
public import TauCeti.Analysis.Sobolev.W1p.Translation

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# First-Order Hilbert Sobolev Theory on the Whole Real Line `ℝ`

This module develops the one-dimensional `H¹(ℝ)` toolkit directly on the canonical
Hilbert Sobolev carrier `TauCeti.W1p volume (⊤ : Opens ℝ) 2`:

1. The canonical continuous representative `TauCeti.W1p.realLineEval` on `ℝ` via Morrey's
   embedding, uniqueness among continuous representatives, injectivity, linearity, Stampacchia
   lattice compatibility, restriction bridge to `TauCeti.W1p.intervalRepresentativeL` on `[a, b]`,
   exact whole-line FTC, and global `1/2`-Hölder continuity.
2. Far-field vanishing as `x → +∞`, `x → -∞`, and along `cocompact ℝ`, the sharp two-sided
   Agmon inequality `(realLineEval u x)^2 ≤ ‖h1ValueL u‖ * ‖h1DerivL u‖` and
   `|realLineEval u x| ≤ (√2)⁻¹ * ‖u‖`, bounded point-evaluation functional
   `TauCeti.W1p.realLineEvalCLM`, and whole-line and half-line integration by parts.
3. The uniform supremum norm `TauCeti.W1p.realLineSupNorm`, equality with `‖h1ToLInftyL u‖`, and
   attainment of the supremum for every nonzero `u ∈ H¹(ℝ)`.
4. Constructive tools: the whole-line FTC constructor `TauCeti.W1p.ofRealLineFTC`, point gluing
   `TauCeti.W1p.glueAtPointRealLine`, and translation `TauCeti.W1p.realLineTranslate`.
5. Sharpness and non-membership witnesses: the two-sided exponential family
   `TauCeti.W1p.realLineExp` attaining the Agmon constants at `a = 0, c = 1`, and
   `TauCeti.W1p.not_memLp_const_one_realLine`.

## Main declarations

* `TauCeti.W1p.realLineEval`, `TauCeti.W1p.realLineEval_def`, `TauCeti.W1p.continuous_realLineEval`,
  `TauCeti.W1p.h1ValueL_ae_eq_realLineEval`, `TauCeti.W1p.value_ae_eq_realLineEval`,
  `TauCeti.W1p.realLineEval_eq_of_continuous_ae_eq`, `TauCeti.W1p.realLineEval_injective`,
  `TauCeti.W1p.realLineEval_eq_intervalRepresentativeL`,
  `TauCeti.W1p.realLineEval_sub_eq_integral_h1DerivL`, `TauCeti.W1p.abs_realLineEval_sub_le`
* `TauCeti.W1p.integral_realLineEval_mul_h1DerivL_Icc`,
  `TauCeti.W1p.realLineEval_sq_sub_eq_two_mul_integral`,
  `TauCeti.W1p.tendsto_realLineEval_atTop`, `TauCeti.W1p.tendsto_realLineEval_atBot`,
  `TauCeti.W1p.tendsto_realLineEval_cocompact`, `TauCeti.W1p.realLineEval_sq_le_norm_mul_deriv`,
  `TauCeti.W1p.abs_realLineEval_le_inv_sqrt_two_mul_norm`, `TauCeti.W1p.realLineEvalCLM`,
  `TauCeti.W1p.norm_realLineEvalCLM_le`, `TauCeti.W1p.integral_realLineEval_mul_h1DerivL`,
  `TauCeti.W1p.integral_Iic_realLineEval_mul_h1DerivL`,
  `TauCeti.W1p.integral_Ici_realLineEval_mul_h1DerivL`
* `TauCeti.W1p.realLineSupNorm`, `TauCeti.W1p.exists_abs_realLineEval_eq_realLineSupNorm`,
  `TauCeti.W1p.realLineSupNorm_eq_norm_h1ToLInftyL`
* `TauCeti.W1p.ofRealLineFTC`, `TauCeti.W1p.glueAtPointRealLine`,
  `TauCeti.W1p.realLineTranslate`
* `TauCeti.W1p.realLineExp`, `TauCeti.W1p.realLineEval_realLineExp_zero_one_sq_eq`,
  `TauCeti.W1p.abs_realLineEval_realLineExp_zero_one_eq`,
  `TauCeti.W1p.realLineSupNorm_realLineExp_zero_one_eq`,
  `TauCeti.W1p.not_memLp_const_one_realLine`

## References

* Vina Apriliani, Masato Kimura, Hiroshi Ohtsuka, *Two-step minimization approach to
  Sobolev-type inequality with bounded potential in 1D*, arXiv:2311.00708 (2023) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Set TopologicalSpace intervalIntegral
open scoped Distributions ENNReal InnerProductSpace Interval NNReal Topology

namespace TauCeti.W1p

local instance instFactOneLeTwoRealLine : Fact (1 ≤ ((2 : ℝ≥0) : ℝ≥0∞)) := ⟨by norm_num⟩

private lemma restrict_top_volume_eq :
    (volume : Measure ℝ).restrict ((⊤ : Opens ℝ) : Set ℝ) = (volume : Measure ℝ) := by
  rw [Opens.coe_top, Measure.restrict_univ]

private lemma intervalIntegrable_of_memLp_volume {g : ℝ → ℝ}
    (hg : MemLp g 2 (volume : Measure ℝ)) (a b : ℝ) : IntervalIntegrable g volume a b := by
  rcases le_total a b with hab | hba
  · have hfin : IsFiniteMeasure (volume.restrict (Ioc a b)) :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr
      ((hg.mono_measure (Measure.restrict_le_self : volume.restrict (Ioc a b) ≤ volume)).integrable
        Fact.out)
  · have hfin : IsFiniteMeasure (volume.restrict (Ioc b a)) :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hba).mpr
      ((hg.mono_measure (Measure.restrict_le_self : volume.restrict (Ioc b a) ≤ volume)).integrable
        Fact.out)).symm

/-! ### Continuous representative `realLineEval`, lattice calculus, and FTC -/

/-- The canonical continuous representative of `u ∈ H¹(ℝ)` via Morrey's embedding. -/
def realLineEval (u : W1p volume (⊤ : Opens ℝ) 2) (x : ℝ) : ℝ :=
  W1p.morreyEmbedding (mu := volume) (p := (2 : ℝ≥0)) (by simp) u x

/-- Definitional formula for `TauCeti.W1p.realLineEval`. -/
theorem realLineEval_def (u : W1p volume (⊤ : Opens ℝ) 2) (x : ℝ) :
    realLineEval u x =
      W1p.morreyEmbedding (mu := volume) (p := (2 : ℝ≥0)) (by simp) u x := by rfl

/-- The canonical representative `realLineEval u` is continuous on `ℝ`. -/
theorem continuous_realLineEval (u : W1p volume (⊤ : Opens ℝ) 2) :
    Continuous (realLineEval u) := by
  let u' : W1p volume (⊤ : Opens ℝ) ((2 : ℝ≥0) : ℝ≥0∞) := u
  have h : realLineEval u =
      W1p.morreyRepresentative (mu := volume) (p := (2 : ℝ≥0)) u' (by simp) := by
    ext x
    rw [realLineEval_def]
    exact W1p.morreyEmbedding_apply_apply (mu := volume) (p := (2 : ℝ≥0)) (by simp) u' x
  rw [h]
  exact W1p.continuous_morreyRepresentative _ _

/-- Almost everywhere on `ℝ`, `h1ValueL u` agrees with `realLineEval u`. -/
theorem h1ValueL_ae_eq_realLineEval (u : W1p volume (⊤ : Opens ℝ) 2) :
    (h1ValueL u : ℝ → ℝ) =ᵐ[volume] realLineEval u := by
  let u' : W1p volume (⊤ : Opens ℝ) ((2 : ℝ≥0) : ℝ≥0∞) := u
  have hv := W1p.value_ae_eq_morreyEmbedding (mu := volume) (p := (2 : ℝ≥0)) (by simp) u'
  filter_upwards [hv] with x hx
  rw [coeFn_h1ValueL, realLineEval_def]
  exact hx

/-- Almost everywhere on `ℝ`, `W1p.value u` agrees with `realLineEval u`. -/
theorem value_ae_eq_realLineEval (u : W1p volume (⊤ : Opens ℝ) 2) :
    (value u : ℝ → ℝ) =ᵐ[volume] realLineEval u := by
  filter_upwards [h1ValueL_ae_eq_realLineEval u] with x hx
  rwa [← coeFn_h1ValueL u x]

/-- Any continuous function agreeing a.e. on `ℝ` with `W1p.value u` coincides pointwise with
`realLineEval u`. -/
theorem realLineEval_eq_of_continuous_ae_eq (u : W1p volume (⊤ : Opens ℝ) 2) {f : ℝ → ℝ}
    (hf : Continuous f) (hae : (value u : ℝ → ℝ) =ᵐ[volume] f) (x : ℝ) :
    realLineEval u x = f x :=
  congrFun ((Continuous.ae_eq_iff_eq volume (continuous_realLineEval u) hf).mp
    ((value_ae_eq_realLineEval u).symm.trans hae)) x

/-- The continuous representative determines an element of `H¹(ℝ)` uniquely. -/
theorem realLineEval_injective : Function.Injective realLineEval := fun u v h ↦
  h1ValueL_injective <| Lp.ext <|
    (h1ValueL_ae_eq_realLineEval u).trans (h ▸ (h1ValueL_ae_eq_realLineEval v).symm)

@[simp, grind =] theorem realLineEval_zero (x : ℝ) : realLineEval 0 x = 0 := by
  refine realLineEval_eq_of_continuous_ae_eq 0 continuous_zero ?_ x
  have h0 : value (0 : W1p volume (⊤ : Opens ℝ) 2) = 0 := map_zero value
  rw [h0]
  exact (Lp.coeFn_zero ℝ 2 (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))).filter_mono
    (ae_mono restrict_top_volume_eq.ge)

@[simp, grind =] theorem realLineEval_add (u v : W1p volume (⊤ : Opens ℝ) 2) (x : ℝ) :
    realLineEval (u + v) x = realLineEval u x + realLineEval v x := by
  refine realLineEval_eq_of_continuous_ae_eq (u + v)
    ((continuous_realLineEval u).add (continuous_realLineEval v)) ?_ x
  exact ((value_add_ae u v).filter_mono (ae_mono restrict_top_volume_eq.ge)).trans
    ((value_ae_eq_realLineEval u).add (value_ae_eq_realLineEval v))

@[simp, grind =] theorem realLineEval_neg (u : W1p volume (⊤ : Opens ℝ) 2) (x : ℝ) :
    realLineEval (-u) x = -realLineEval u x := by
  refine realLineEval_eq_of_continuous_ae_eq (-u) (continuous_realLineEval u).neg ?_ x
  exact ((value_neg_ae u).filter_mono (ae_mono restrict_top_volume_eq.ge)).trans
    (value_ae_eq_realLineEval u).neg

@[simp, grind =] theorem realLineEval_sub (u v : W1p volume (⊤ : Opens ℝ) 2) (x : ℝ) :
    realLineEval (u - v) x = realLineEval u x - realLineEval v x := by
  rw [sub_eq_add_neg, realLineEval_add, realLineEval_neg, sub_eq_add_neg]

@[simp, grind =] theorem realLineEval_smul (c : ℝ) (u : W1p volume (⊤ : Opens ℝ) 2) (x : ℝ) :
    realLineEval (c • u) x = c * realLineEval u x := by
  refine realLineEval_eq_of_continuous_ae_eq (c • u)
    ((continuous_realLineEval u).const_smul c) ?_ x
  exact ((value_smul_ae c u).filter_mono (ae_mono restrict_top_volume_eq.ge)).trans
    ((value_ae_eq_realLineEval u).const_smul c)

@[simp, grind =] theorem realLineEval_posPart (u : W1p volume (⊤ : Opens ℝ) 2) (x : ℝ) :
    realLineEval (posPart ENNReal.ofNat_ne_top u) x = max (realLineEval u x) 0 := by
  refine realLineEval_eq_of_continuous_ae_eq _ ((continuous_realLineEval u).sup continuous_const)
    ?_ x
  have hvp := value_posPart ENNReal.ofNat_ne_top u ▸ Lp.coeFn_posPart (value u)
  filter_upwards [hvp.filter_mono (ae_mono restrict_top_volume_eq.ge),
    value_ae_eq_realLineEval u] with t ht hv
  rw [ht, hv]

@[simp, grind =] theorem realLineEval_negPart (u : W1p volume (⊤ : Opens ℝ) 2) (x : ℝ) :
    realLineEval (negPart ENNReal.ofNat_ne_top u) x = max (-realLineEval u x) 0 := by
  rw [negPart_def, realLineEval_posPart, realLineEval_neg]

@[simp, grind =] theorem realLineEval_abs (u : W1p volume (⊤ : Opens ℝ) 2) (x : ℝ) :
    realLineEval (abs ENNReal.ofNat_ne_top u) x = |realLineEval u x| := by
  rw [abs_def, realLineEval_add, realLineEval_posPart, realLineEval_negPart]
  rcases le_total 0 (realLineEval u x) with h | h
  · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), add_zero, abs_of_nonneg h]
  · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_add, abs_of_nonpos h]

@[simp, grind =] theorem realLineEval_sup (u v : W1p volume (⊤ : Opens ℝ) 2) (x : ℝ) :
    realLineEval (sup ENNReal.ofNat_ne_top u v) x = max (realLineEval u x) (realLineEval v x) := by
  rw [sup_def, realLineEval_add, realLineEval_posPart, realLineEval_sub]
  rcases le_total (realLineEval v x) (realLineEval u x) with h | h
  · rw [max_eq_left (sub_nonneg.mpr h), add_sub_cancel, max_eq_left h]
  · rw [max_eq_right (sub_nonpos.mpr h), add_zero, max_eq_right h]

@[simp, grind =] theorem realLineEval_inf (u v : W1p volume (⊤ : Opens ℝ) 2) (x : ℝ) :
    realLineEval (inf ENNReal.ofNat_ne_top u v) x = min (realLineEval u x) (realLineEval v x) := by
  rw [inf_def, realLineEval_sub, realLineEval_posPart, realLineEval_sub]
  rcases le_total (realLineEval u x) (realLineEval v x) with h | h
  · rw [max_eq_left (sub_nonneg.mpr h), sub_sub_cancel, min_eq_left h]
  · rw [max_eq_right (sub_nonpos.mpr h), sub_zero, min_eq_right h]

@[simp, grind =] theorem realLineEval_clamp {a b : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b)
    (u : W1p volume (⊤ : Opens ℝ) 2) (x : ℝ) :
    realLineEval (clamp ENNReal.ofNat_ne_top ha hb u) x = min (max (realLineEval u x) a) b := by
  refine realLineEval_eq_of_continuous_ae_eq _
    (((continuous_realLineEval u).sup continuous_const).inf continuous_const) ?_ x
  filter_upwards [(value_clamp_ae ENNReal.ofNat_ne_top ha hb u).filter_mono
      (ae_mono restrict_top_volume_eq.ge),
    value_ae_eq_realLineEval u] with t ht hv
  rw [ht, hv]

/-- On any bounded interval `[a, b]` (`a < b`), `realLineEval u` coincides with the continuous
interval representative `intervalRepresentativeL` of the restriction of `u` to `(a, b)`. -/
theorem realLineEval_eq_intervalRepresentativeL {a b : ℝ} (hab : a < b)
    (u : W1p volume (⊤ : Opens ℝ) 2) {x : ℝ} (hx : x ∈ Icc a b) :
    realLineEval u x =
      intervalRepresentativeL hab (restrictL (le_top : (⟨Ioo a b, isOpen_Ioo⟩ : Opens ℝ) ≤ ⊤) u)
        ⟨x, hx⟩ := by
  have hae : (fun t ↦ realLineEval u t) =ᵐ[volume.restrict (Ioo a b)]
      fun t ↦ intervalRepresentativeL hab
        (restrictL (le_top : (⟨Ioo a b, isOpen_Ioo⟩ : Opens ℝ) ≤ ⊤) u) (projIcc a b hab.le t) :=
    Filter.EventuallyEq.trans (ae_restrict_of_ae (value_ae_eq_realLineEval u).symm)
      ((value_restrictL_ae (le_top : (⟨Ioo a b, isOpen_Ioo⟩ : Opens ℝ) ≤ ⊤) u).symm.trans
        (value_ae_eq_intervalRepresentativeL hab _))
  rw [restrict_Ioo_eq_restrict_Icc] at hae
  have heq := Measure.eqOn_Icc_of_ae_eq volume hab.ne hae (continuous_realLineEval u).continuousOn
    ((intervalRepresentativeL hab _).continuous.comp continuous_projIcc).continuousOn hx
  simpa only [projIcc_of_mem hab.le hx] using heq

/-- **Exact fundamental theorem of calculus on `ℝ`** for `u ∈ H¹(ℝ)`:
`realLineEval u b - realLineEval u a = ∫ t in a..b, (h1DerivL u : ℝ → ℝ) t` for all `a, b : ℝ`. -/
theorem realLineEval_sub_eq_integral_h1DerivL (u : W1p volume (⊤ : Opens ℝ) 2) (a b : ℝ) :
    realLineEval u b - realLineEval u a = ∫ t in a..b, (h1DerivL u : ℝ → ℝ) t := by
  let m : ℝ := min a b - 1
  let M : ℝ := max a b + 1
  have hmM : m < M := by dsimp only [m, M]; linarith [(min_le_max : min a b ≤ max a b)]
  have haIcc : a ∈ Icc m M :=
    ⟨by dsimp only [m]; linarith [min_le_left a b], by dsimp only [M]; linarith [le_max_left a b]⟩
  have hbIcc : b ∈ Icc m M :=
    ⟨by dsimp only [m]; linarith [min_le_right a b], by dsimp only [M]; linarith [le_max_right a b]⟩
  rw [realLineEval_eq_intervalRepresentativeL hmM u hbIcc,
    realLineEval_eq_intervalRepresentativeL hmM u haIcc,
    ← integral_gradient_eq_intervalRepresentativeL_sub hmM
      (restrictL (le_top : (⟨Ioo m M, isOpen_Ioo⟩ : Opens ℝ) ≤ ⊤) u) ⟨a, haIcc⟩ ⟨b, hbIcc⟩]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp
    (gradient_restrictL_ae (le_top : (⟨Ioo m M, isOpen_Ioo⟩ : Opens ℝ) ≤ ⊤) u)] with t ht hmem
  rw [coeFn_h1DerivL]
  have hmem' := uIoc_subset_uIcc hmem
  exact ht ⟨by dsimp only [m]; linarith [hmem'.1], by dsimp only [M]; linarith [hmem'.2]⟩

/-- **Global `1/2`-Hölder continuity on `ℝ`**: for every `u ∈ H¹(ℝ)` and all `a, b : ℝ`,
`|realLineEval u b - realLineEval u a| ≤ √|b - a| * ‖h1DerivL u‖`. -/
theorem abs_realLineEval_sub_le (u : W1p volume (⊤ : Opens ℝ) 2) (a b : ℝ) :
    |realLineEval u b - realLineEval u a| ≤ Real.sqrt |b - a| * ‖h1DerivL u‖ := by
  rw [realLineEval_sub_eq_integral_h1DerivL u a b]
  have : IsFiniteMeasure (volume.restrict (Ι a b)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_uIoc]; exact ENNReal.ofReal_lt_top⟩
  have hcs := sq_integral_mul_le_integral_sq_mul_integral_sq
    (memLp_const (1 : ℝ) (μ := volume.restrict (Ι a b)))
    (((Lp.memLp (h1DerivL u)).mono_measure Measure.restrict_le_self).norm)
  simp only [one_mul, one_pow, setIntegral_const, smul_eq_mul, mul_one, Measure.real,
    Real.volume_uIoc, ENNReal.toReal_ofReal (abs_nonneg _)] at hcs
  have hg_int : Integrable (fun t ↦ ‖(h1DerivL u : ℝ → ℝ) t‖ ^ 2) volume :=
    (Lp.memLp (h1DerivL u)).norm.integrable_sq
  have hbound : (∫ t in Ι a b, ‖(h1DerivL u : ℝ → ℝ) t‖) ^ 2 ≤
      (Real.sqrt |b - a| * ‖h1DerivL u‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (abs_nonneg _)]
    refine hcs.trans (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _))
    rw [← Lp.integral_norm_sq_eq_norm_sq (h1DerivL u)]
    exact setIntegral_le_integral hg_int (Eventually.of_forall fun _ ↦ sq_nonneg _)
  refine (show |∫ t in a..b, (h1DerivL u : ℝ → ℝ) t| ≤ ∫ t in Ι a b, ‖(h1DerivL u : ℝ → ℝ) t‖ by
    simpa only [Real.norm_eq_abs] using
      intervalIntegral.norm_integral_le_integral_norm_uIoc (f := (h1DerivL u : ℝ → ℝ))).trans ?_
  rwa [sq_le_sq, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _),
    abs_of_nonneg (by positivity)] at hbound

/-! ### Far-field vanishing, sharp Agmon inequality, and integration by parts -/

private lemma integrable_realLineEval_mul_h1DerivL (u v : W1p volume (⊤ : Opens ℝ) 2) :
    Integrable (fun t ↦ realLineEval u t * (h1DerivL v : ℝ → ℝ) t) volume :=
  ((Lp.memLp (h1ValueL u)).ae_eq (h1ValueL_ae_eq_realLineEval u)).integrable_mul
    (Lp.memLp (h1DerivL v))

private lemma integrable_realLineEval_sq (u : W1p volume (⊤ : Opens ℝ) 2) :
    Integrable (fun x ↦ (realLineEval u x) ^ 2) volume := by
  have hsq : Integrable (fun x ↦ ‖(h1ValueL u : ℝ → ℝ) x‖ ^ 2) volume :=
    (Lp.memLp (h1ValueL u)).norm.integrable_sq
  refine hsq.congr ?_
  filter_upwards [h1ValueL_ae_eq_realLineEval u] with x hx
  rw [hx, Real.norm_eq_abs, sq_abs]

private lemma integral_realLineEval_sq_eq (u : W1p volume (⊤ : Opens ℝ) 2) :
    ∫ x, (realLineEval u x) ^ 2 = ‖h1ValueL u‖ ^ 2 := by
  rw [← Lp.integral_norm_sq_eq_norm_sq (h1ValueL u)]
  refine integral_congr_ae ?_
  filter_upwards [h1ValueL_ae_eq_realLineEval u] with x hx
  rw [Real.norm_eq_abs, sq_abs, hx]

private theorem integral_realLineEval_mul_h1DerivL_congr {a b : ℝ} (hlt : a < b)
    (u v : W1p volume (⊤ : Opens ℝ) 2) :
    ∫ t in a..b, realLineEval u t * (h1DerivL v : ℝ → ℝ) t =
      ∫ t in a..b,
        intervalRepresentativeL hlt
          (restrictL (le_top : (⟨Ioo a b, isOpen_Ioo⟩ : Opens ℝ) ≤ ⊤) u) (projIcc a b hlt.le t) *
        gradient (restrictL (le_top : (⟨Ioo a b, isOpen_Ioo⟩ : Opens ℝ) ≤ ⊤) v) t := by
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp
      (gradient_restrictL_ae (le_top : (⟨Ioo a b, isOpen_Ioo⟩ : Opens ℝ) ≤ ⊤) v),
    volume.ae_ne b] with t ht htb hmem
  rw [uIoc_of_le hlt.le] at hmem
  have htIoo : t ∈ Ioo a b := ⟨hmem.1, lt_of_le_of_ne hmem.2 htb⟩
  rw [projIcc_of_mem hlt.le (Ioo_subset_Icc_self htIoo),
    ← realLineEval_eq_intervalRepresentativeL hlt u (Ioo_subset_Icc_self htIoo),
    coeFn_h1DerivL, ht htIoo]

/-- Finite-interval integration by parts for `H¹(ℝ)` representatives on `[a, b]` (`a ≤ b`). -/
theorem integral_realLineEval_mul_h1DerivL_Icc (u v : W1p volume (⊤ : Opens ℝ) 2)
    {a b : ℝ} (hab : a ≤ b) :
    ∫ t in a..b, realLineEval u t * (h1DerivL v : ℝ → ℝ) t =
      realLineEval u b * realLineEval v b - realLineEval u a * realLineEval v a -
        ∫ t in a..b, (h1DerivL u : ℝ → ℝ) t * realLineEval v t := by
  rcases hab.eq_or_lt with rfl | hlt
  · simp
  have hibp := integral_intervalRepresentativeL_mul_gradient_eq_sub hlt
    (restrictL (le_top : (⟨Ioo a b, isOpen_Ioo⟩ : Opens ℝ) ≤ ⊤) u)
    (restrictL (le_top : (⟨Ioo a b, isOpen_Ioo⟩ : Opens ℝ) ≤ ⊤) v)
  simp only [intervalTraceL_apply] at hibp
  rw [← realLineEval_eq_intervalRepresentativeL hlt u (left_mem_Icc.mpr hab),
    ← realLineEval_eq_intervalRepresentativeL hlt u (right_mem_Icc.mpr hab),
    ← realLineEval_eq_intervalRepresentativeL hlt v (left_mem_Icc.mpr hab),
    ← realLineEval_eq_intervalRepresentativeL hlt v (right_mem_Icc.mpr hab),
    ← integral_realLineEval_mul_h1DerivL_congr hlt u v] at hibp
  rwa [(intervalIntegral.integral_congr fun _ _ ↦ mul_comm _ _).trans
    ((integral_realLineEval_mul_h1DerivL_congr hlt v u).trans
      (intervalIntegral.integral_congr fun _ _ ↦ mul_comm _ _))]

/-- Exact quadratic FTC identity on `ℝ`:
`(realLineEval u b)^2 - (realLineEval u a)^2 = 2 * ∫ t in a..b, realLineEval u t * h1DerivL u t`. -/
theorem realLineEval_sq_sub_eq_two_mul_integral (u : W1p volume (⊤ : Opens ℝ) 2) (a b : ℝ) :
    (realLineEval u b) ^ 2 - (realLineEval u a) ^ 2 =
      2 * ∫ t in a..b, realLineEval u t * (h1DerivL u : ℝ → ℝ) t := by
  have hle : ∀ {c d : ℝ}, c ≤ d →
      (realLineEval u d) ^ 2 - (realLineEval u c) ^ 2 =
        2 * ∫ t in c..d, realLineEval u t * (h1DerivL u : ℝ → ℝ) t := fun {c d} hcd ↦ by
    have h := integral_realLineEval_mul_h1DerivL_Icc u u hcd
    have hcomm : ∫ t in c..d, (h1DerivL u : ℝ → ℝ) t * realLineEval u t =
        ∫ t in c..d, realLineEval u t * (h1DerivL u : ℝ → ℝ) t :=
      intervalIntegral.integral_congr fun _ _ ↦ mul_comm _ _
    rw [hcomm, ← sq, ← sq] at h; linarith
  rcases le_total a b with hab | hba
  · exact hle hab
  · rw [intervalIntegral.integral_symm]; linarith [hle hba]

/-- Every `u ∈ H¹(ℝ)` vanishes at `+∞`: `realLineEval u x → 0` as `x → ∞`. -/
theorem tendsto_realLineEval_atTop (u : W1p volume (⊤ : Opens ℝ) 2) :
    Tendsto (realLineEval u) atTop (𝓝 0) := by
  let L : ℝ := (realLineEval u 0) ^ 2 +
    2 * ∫ t in Ioi (0 : ℝ), realLineEval u t * (h1DerivL u : ℝ → ℝ) t
  have hsq : Tendsto (fun x ↦ (realLineEval u x) ^ 2) atTop (𝓝 L) := by
    refine (tendsto_const_nhds.add ((intervalIntegral_tendsto_integral_Ioi 0
      (integrable_realLineEval_mul_h1DerivL u u).integrableOn tendsto_id).const_mul 2)).congr' ?_
    filter_upwards with x
    dsimp only [id_eq]; linarith [realLineEval_sq_sub_eq_two_mul_integral u 0 x]
  have hL0 : L = 0 := by
    by_contra hne
    have hL_pos : 0 < L := lt_of_le_of_ne (ge_of_tendsto' hsq fun _ ↦ sq_nonneg _) (Ne.symm hne)
    obtain ⟨M, hM⟩ := eventually_atTop.mp (hsq.eventually (Ioi_mem_nhds (half_lt_self hL_pos)))
    have hconst_int : IntegrableOn (fun _ : ℝ ↦ L / 2) (Ioi M) volume := by
      refine ((integrable_realLineEval_sq u).integrableOn).mono' aestronglyMeasurable_const ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      rw [Real.norm_of_nonneg (half_pos hL_pos).le]
      exact (hM x hx.le).le
    have hlt := ((integrable_const_iff.mp hconst_int).resolve_left
      (half_pos hL_pos).ne').measure_univ_lt_top
    rw [Measure.restrict_apply_univ] at hlt; exact hlt.ne (by simp)
  rw [hL0] at hsq
  exact tendsto_zero_iff_norm_tendsto_zero.mpr <| by
    simpa only [Function.comp_def, Real.sqrt_sq_eq_abs, Real.sqrt_zero, ← Real.norm_eq_abs] using
      (Real.continuous_sqrt.tendsto 0).comp hsq

/-- Every `u ∈ H¹(ℝ)` vanishes at `-∞`: `realLineEval u x → 0` as `x → -∞`. -/
theorem tendsto_realLineEval_atBot (u : W1p volume (⊤ : Opens ℝ) 2) :
    Tendsto (realLineEval u) atBot (𝓝 0) := by
  let L : ℝ := (realLineEval u 0) ^ 2 -
    2 * ∫ t in Iic (0 : ℝ), realLineEval u t * (h1DerivL u : ℝ → ℝ) t
  have hsq : Tendsto (fun x ↦ (realLineEval u x) ^ 2) atBot (𝓝 L) := by
    refine (tendsto_const_nhds.sub ((intervalIntegral_tendsto_integral_Iic 0
      (integrable_realLineEval_mul_h1DerivL u u).integrableOn tendsto_id).const_mul 2)).congr' ?_
    filter_upwards with x
    dsimp only [id_eq]; linarith [realLineEval_sq_sub_eq_two_mul_integral u x 0]
  have hL0 : L = 0 := by
    by_contra hne
    have hL_pos : 0 < L := lt_of_le_of_ne (ge_of_tendsto' hsq fun _ ↦ sq_nonneg _) (Ne.symm hne)
    obtain ⟨M, hM⟩ := eventually_atBot.mp (hsq.eventually (Ioi_mem_nhds (half_lt_self hL_pos)))
    have hconst_int : IntegrableOn (fun _ : ℝ ↦ L / 2) (Iic M) volume := by
      refine ((integrable_realLineEval_sq u).integrableOn).mono' aestronglyMeasurable_const ?_
      filter_upwards [ae_restrict_mem measurableSet_Iic] with x hx
      rw [Real.norm_of_nonneg (half_pos hL_pos).le]
      exact (hM x hx).le
    have hlt := ((integrable_const_iff.mp hconst_int).resolve_left
      (half_pos hL_pos).ne').measure_univ_lt_top
    rw [Measure.restrict_apply_univ] at hlt; exact hlt.ne (by simp)
  rw [hL0] at hsq
  exact tendsto_zero_iff_norm_tendsto_zero.mpr <| by
    simpa only [Function.comp_def, Real.sqrt_sq_eq_abs, Real.sqrt_zero, ← Real.norm_eq_abs] using
      (Real.continuous_sqrt.tendsto 0).comp hsq

/-- Every `u ∈ H¹(ℝ)` vanishes along the cocompact filter on `ℝ`. -/
theorem tendsto_realLineEval_cocompact (u : W1p volume (⊤ : Opens ℝ) 2) :
    Tendsto (realLineEval u) (cocompact ℝ) (𝓝 0) := by
  rw [cocompact_eq_atBot_atTop]
  exact (tendsto_realLineEval_atBot u).sup (tendsto_realLineEval_atTop u)

/-- **Sharp Agmon / Gagliardo–Nirenberg inequality on `ℝ`**: for every `u ∈ H¹(ℝ)` and `x : ℝ`,
`(realLineEval u x)^2 ≤ ‖h1ValueL u‖ * ‖h1DerivL u‖`. -/
theorem realLineEval_sq_le_norm_mul_deriv (u : W1p volume (⊤ : Opens ℝ) 2) (x : ℝ) :
    (realLineEval u x) ^ 2 ≤ ‖h1ValueL u‖ * ‖h1DerivL u‖ := by
  let f : ℝ → ℝ := fun t ↦ realLineEval u t * (h1DerivL u : ℝ → ℝ) t
  have hf_int : Integrable f volume := integrable_realLineEval_mul_h1DerivL u u
  have hleft_eq : (realLineEval u x) ^ 2 = 2 * ∫ t in Iic x, f t := by
    have hlim : Tendsto (fun a ↦ (realLineEval u x) ^ 2 - (realLineEval u a) ^ 2) atBot
        (𝓝 ((realLineEval u x) ^ 2)) := by
      simpa only [zero_pow two_ne_zero, sub_zero] using
        tendsto_const_nhds.sub ((tendsto_realLineEval_atBot u).pow 2)
    have hint := (intervalIntegral_tendsto_integral_Iic x hf_int.integrableOn
      tendsto_id).const_mul 2
    refine tendsto_nhds_unique hlim (hint.congr' ?_)
    filter_upwards with a
    exact (realLineEval_sq_sub_eq_two_mul_integral u a x).symm
  have hright_eq : (realLineEval u x) ^ 2 = -2 * ∫ t in Ici x, f t := by
    have hlim : Tendsto (fun b ↦ -((realLineEval u b) ^ 2 - (realLineEval u x) ^ 2)) atTop
        (𝓝 ((realLineEval u x) ^ 2)) := by
      simpa only [zero_pow two_ne_zero, zero_sub, neg_neg] using
        (((tendsto_realLineEval_atTop u).pow 2).sub_const _).neg
    have hIci : ∫ t in Ioi x, f t = ∫ t in Ici x, f t :=
      (integral_Ici_eq_integral_Ioi (μ := volume) (f := f)).symm
    have hint := ((intervalIntegral_tendsto_integral_Ioi x hf_int.integrableOn tendsto_id).const_mul
      (-2 : ℝ))
    rw [hIci] at hint
    refine tendsto_nhds_unique hlim (hint.congr' ?_)
    filter_upwards with b
    have hftc := realLineEval_sq_sub_eq_two_mul_integral u x b
    dsimp only [id_eq]
    linarith
  have hleft_le : (realLineEval u x) ^ 2 ≤ 2 * ∫ t in Iic x, |f t| := by
    rw [hleft_eq]
    exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (by
      simpa only [Real.norm_eq_abs] using MeasureTheory.norm_integral_le_integral_norm f))
      (by norm_num)
  have hright_le : (realLineEval u x) ^ 2 ≤ 2 * ∫ t in Ici x, |f t| := by
    rw [hright_eq, neg_mul]
    calc -(2 * ∫ t in Ici x, f t) ≤ |2 * ∫ t in Ici x, f t| := neg_le_abs _
      _ = 2 * |∫ t in Ici x, f t| := by rw [abs_mul, abs_of_nonneg (by norm_num)]
      _ ≤ 2 * ∫ t in Ici x, |f t| :=
        mul_le_mul_of_nonneg_left
          (by simpa only [Real.norm_eq_abs] using MeasureTheory.norm_integral_le_integral_norm f)
          (by norm_num)
  have hIci_eq : ∫ t in Ici x, |f t| = ∫ t in Ioi x, |f t| := integral_Ici_eq_integral_Ioi
  have hunion : (∫ t in Iic x, |f t|) + ∫ t in Ioi x, |f t| = ∫ t, |f t| := by
    rw [← setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
      hf_int.abs.integrableOn hf_int.abs.integrableOn, Iic_union_Ioi, setIntegral_univ]
  have hcs : ∫ t, |f t| ≤ ‖h1ValueL u‖ * ‖h1DerivL u‖ := by
    have hsq := sq_integral_mul_le_integral_sq_mul_integral_sq
      (((Lp.memLp (h1ValueL u)).ae_eq (h1ValueL_ae_eq_realLineEval u)).norm)
      (Lp.memLp (h1DerivL u)).norm
    simp only [Real.norm_eq_abs, sq_abs] at hsq
    have hg_eq : ∫ t, (h1DerivL u : ℝ → ℝ) t ^ 2 = ‖h1DerivL u‖ ^ 2 := by
      simpa only [Real.norm_eq_abs, sq_abs] using Lp.integral_norm_sq_eq_norm_sq (h1DerivL u)
    rw [integral_realLineEval_sq_eq u, hg_eq, ← mul_pow] at hsq
    have hsq' : (∫ t, |f t|) ^ 2 ≤ (‖h1ValueL u‖ * ‖h1DerivL u‖) ^ 2 := by
      simpa only [f, abs_mul] using hsq
    rwa [sq_le_sq, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _),
      abs_of_nonneg (by positivity)] at hsq'
  linarith

/-- **Sharp `L^∞` embedding bound on `ℝ`**: for every `u ∈ H¹(ℝ)` and `x : ℝ`,
`|realLineEval u x| ≤ (Real.sqrt 2)⁻¹ * ‖u‖` (attained by `realLineExp 0 1` at `x = 0`). -/
theorem abs_realLineEval_le_inv_sqrt_two_mul_norm (u : W1p volume (⊤ : Opens ℝ) 2) (x : ℝ) :
    |realLineEval u x| ≤ (Real.sqrt 2)⁻¹ * ‖u‖ := by
  have hsq : |realLineEval u x| ^ 2 ≤ ((Real.sqrt 2)⁻¹ * ‖u‖) ^ 2 := by
    rw [sq_abs, mul_pow, inv_pow, Real.sq_sqrt (by norm_num)]
    have h2 : 2 * ‖h1ValueL u‖ * ‖h1DerivL u‖ ≤ ‖u‖ ^ 2 := by
      rw [norm_sq_h1_eq u]
      nlinarith [sq_nonneg (‖h1ValueL u‖ - ‖h1DerivL u‖)]
    linarith [realLineEval_sq_le_norm_mul_deriv u x]
  exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp hsq

/-- Point evaluation at `x : ℝ` as a bounded linear functional `H¹(ℝ) →L[ℝ] ℝ` of norm
at most `(Real.sqrt 2)⁻¹`. -/
@[expose] def realLineEvalCLM (x : ℝ) : W1p volume (⊤ : Opens ℝ) 2 →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ realLineEval u x
      map_add' := fun u v ↦ realLineEval_add u v x
      map_smul' := fun c u ↦ by simp only [RingHom.id_apply, smul_eq_mul, realLineEval_smul] }
    (Real.sqrt 2)⁻¹ (fun u ↦ by
      simpa only [LinearMap.coe_mk, AddHom.coe_mk, Real.norm_eq_abs] using
        abs_realLineEval_le_inv_sqrt_two_mul_norm u x)

/-- Pointwise evaluation formula for `TauCeti.W1p.realLineEvalCLM`. -/
@[grind =] theorem realLineEvalCLM_apply (x : ℝ) (u : W1p volume (⊤ : Opens ℝ) 2) :
    realLineEvalCLM x u = realLineEval u x := rfl

/-- The point-evaluation functional `realLineEvalCLM x` has operator norm at most
`(Real.sqrt 2)⁻¹`. -/
theorem norm_realLineEvalCLM_le (x : ℝ) : ‖realLineEvalCLM x‖ ≤ (Real.sqrt 2)⁻¹ :=
  LinearMap.mkContinuous_norm_le _ (by positivity) _

/-- **Whole-line integration by parts in `H¹(ℝ)`**: for all `u, v ∈ H¹(ℝ)`,
`∫ x, realLineEval u x * h1DerivL v x = -∫ x, h1DerivL u x * realLineEval v x`. -/
theorem integral_realLineEval_mul_h1DerivL (u v : W1p volume (⊤ : Opens ℝ) 2) :
    ∫ x, realLineEval u x * (h1DerivL v : ℝ → ℝ) x =
      -∫ x, (h1DerivL u : ℝ → ℝ) x * realLineEval v x := by
  have h := inner_h1DerivL_eq_neg_inner u v
  rw [L2.inner_def, L2.inner_def] at h
  have h1 : ∫ x, inner ℝ ((h1DerivL u : ℝ → ℝ) x) ((h1ValueL v : ℝ → ℝ) x) =
      ∫ x, (h1DerivL u : ℝ → ℝ) x * realLineEval v x :=
    integral_congr_ae ((h1ValueL_ae_eq_realLineEval v).mono fun x hx ↦ by
      simp only [RCLike.inner_apply, conj_trivial, hx, mul_comm])
  have h2 : ∫ x, inner ℝ ((h1ValueL u : ℝ → ℝ) x) ((h1DerivL v : ℝ → ℝ) x) =
      ∫ x, realLineEval u x * (h1DerivL v : ℝ → ℝ) x :=
    integral_congr_ae ((h1ValueL_ae_eq_realLineEval u).mono fun x hx ↦ by
      simp only [RCLike.inner_apply, conj_trivial, hx, mul_comm])
  rw [h1, h2] at h; linarith

/-- **Left half-line integration by parts in `H¹(ℝ)`**: for all `u, v ∈ H¹(ℝ)` and `a : ℝ`,
`∫ x in Iic a, realLineEval u x * h1DerivL v x =
  realLineEval u a * realLineEval v a - ∫ x in Iic a, h1DerivL u x * realLineEval v x`. -/
theorem integral_Iic_realLineEval_mul_h1DerivL (u v : W1p volume (⊤ : Opens ℝ) 2) (a : ℝ) :
    ∫ x in Iic a, realLineEval u x * (h1DerivL v : ℝ → ℝ) x =
      realLineEval u a * realLineEval v a -
        ∫ x in Iic a, (h1DerivL u : ℝ → ℝ) x * realLineEval v x := by
  have h1 := intervalIntegral_tendsto_integral_Iic a
    (integrable_realLineEval_mul_h1DerivL u v).integrableOn tendsto_id
  have h2 := intervalIntegral_tendsto_integral_Iic a
    ((integrable_realLineEval_mul_h1DerivL v u).congr
      (Eventually.of_forall fun _ ↦ mul_comm _ _)).integrableOn tendsto_id
  refine tendsto_nhds_unique (h1.congr' ?_) (by
    simpa only [mul_zero, sub_zero] using
      (tendsto_const_nhds.sub ((tendsto_realLineEval_atBot u).mul
        (tendsto_realLineEval_atBot v))).sub h2)
  filter_upwards [eventually_le_atBot a] with b hb
  dsimp only [id_eq]
  exact integral_realLineEval_mul_h1DerivL_Icc u v hb

/-- **Right half-line integration by parts in `H¹(ℝ)`**: for all `u, v ∈ H¹(ℝ)` and `a : ℝ`,
`∫ x in Ici a, realLineEval u x * h1DerivL v x =
  -realLineEval u a * realLineEval v a - ∫ x in Ici a, h1DerivL u x * realLineEval v x`. -/
theorem integral_Ici_realLineEval_mul_h1DerivL (u v : W1p volume (⊤ : Opens ℝ) 2) (a : ℝ) :
    ∫ x in Ici a, realLineEval u x * (h1DerivL v : ℝ → ℝ) x =
      -realLineEval u a * realLineEval v a -
        ∫ x in Ici a, (h1DerivL u : ℝ → ℝ) x * realLineEval v x := by
  have h1 := intervalIntegral_tendsto_integral_Ioi a
    (integrable_realLineEval_mul_h1DerivL u v).integrableOn tendsto_id
  have h2 := intervalIntegral_tendsto_integral_Ioi a
    ((integrable_realLineEval_mul_h1DerivL v u).congr
      (Eventually.of_forall fun _ ↦ mul_comm _ _)).integrableOn tendsto_id
  rw [integral_Ici_eq_integral_Ioi, integral_Ici_eq_integral_Ioi]
  refine tendsto_nhds_unique (h1.congr' ?_) (by
    simpa only [mul_zero, zero_sub, neg_mul] using
      (((tendsto_realLineEval_atTop u).mul (tendsto_realLineEval_atTop v)).sub_const
        (realLineEval u a * realLineEval v a)).sub h2)
  filter_upwards [eventually_ge_atTop a] with b hb
  dsimp only [id_eq]
  exact integral_realLineEval_mul_h1DerivL_Icc u v hb

/-! ### Uniform supremum norm `realLineSupNorm` and attainment -/

/-- The uniform supremum norm `sup_{x ∈ ℝ} |realLineEval u x|` on `H¹(ℝ)`. -/
def realLineSupNorm (u : W1p volume (⊤ : Opens ℝ) 2) : ℝ :=
  sSup (Set.range fun x ↦ |realLineEval u x|)

/-- Definitional formula for `TauCeti.W1p.realLineSupNorm`. -/
theorem realLineSupNorm_def (u : W1p volume (⊤ : Opens ℝ) 2) :
    realLineSupNorm u = sSup (Set.range fun x ↦ |realLineEval u x|) := by rfl

/-- The uniform supremum norm `realLineSupNorm u` is nonnegative. -/
theorem realLineSupNorm_nonneg (u : W1p volume (⊤ : Opens ℝ) 2) : 0 ≤ realLineSupNorm u :=
  Real.sSup_nonneg fun _ ⟨_, hx⟩ ↦ hx ▸ abs_nonneg _

/-- For every `u ∈ H¹(ℝ)`, the range of `x ↦ |realLineEval u x|` is bounded above. -/
theorem bddAbove_range_abs_realLineEval (u : W1p volume (⊤ : Opens ℝ) 2) :
    BddAbove (Set.range fun x ↦ |realLineEval u x|) :=
  ⟨(Real.sqrt 2)⁻¹ * ‖u‖, fun _ ⟨x, hx⟩ ↦ hx ▸ abs_realLineEval_le_inv_sqrt_two_mul_norm u x⟩

/-- Pointwise bound `|realLineEval u x| ≤ realLineSupNorm u` for all `x : ℝ`. -/
theorem abs_realLineEval_le_realLineSupNorm (u : W1p volume (⊤ : Opens ℝ) 2) (x : ℝ) :
    |realLineEval u x| ≤ realLineSupNorm u :=
  le_csSup (bddAbove_range_abs_realLineEval u) ⟨x, rfl⟩

/-- Characterization `realLineSupNorm u ≤ C ↔ ∀ x, |realLineEval u x| ≤ C`. -/
theorem realLineSupNorm_le_iff (u : W1p volume (⊤ : Opens ℝ) 2) {C : ℝ} :
    realLineSupNorm u ≤ C ↔ ∀ x : ℝ, |realLineEval u x| ≤ C :=
  ⟨fun h x ↦ (abs_realLineEval_le_realLineSupNorm u x).trans h,
    fun h ↦ csSup_le (Set.range_nonempty _) fun _ ⟨x, hx⟩ ↦ hx ▸ h x⟩

@[simp, grind =] theorem realLineSupNorm_zero : realLineSupNorm 0 = 0 :=
  le_antisymm (realLineSupNorm_le_iff _ |>.mpr fun _ ↦ by simp) (realLineSupNorm_nonneg _)

@[simp, grind =] theorem realLineSupNorm_neg (u : W1p volume (⊤ : Opens ℝ) 2) :
    realLineSupNorm (-u) = realLineSupNorm u := by
  simp only [realLineSupNorm_def, realLineEval_neg, _root_.abs_neg]

@[simp, grind =] theorem realLineSupNorm_smul (c : ℝ) (u : W1p volume (⊤ : Opens ℝ) 2) :
    realLineSupNorm (c • u) = |c| * realLineSupNorm u := by
  by_cases hc : c = 0
  · subst hc; simp
  · have hcpos : 0 < |c| := abs_pos.mpr hc
    refine le_antisymm ((realLineSupNorm_le_iff _).mpr fun x ↦ ?_) ?_
    · rw [realLineEval_smul, abs_mul]
      exact mul_le_mul_of_nonneg_left (abs_realLineEval_le_realLineSupNorm u x) (abs_nonneg c)
    · rw [← le_div_iff₀' hcpos, realLineSupNorm_le_iff]
      intro x
      rw [le_div_iff₀' hcpos, ← abs_mul, ← realLineEval_smul]
      exact abs_realLineEval_le_realLineSupNorm (c • u) x

/-- Uniform Agmon bound `realLineSupNorm u ≤ (Real.sqrt 2)⁻¹ * ‖u‖` on `H¹(ℝ)`. -/
theorem realLineSupNorm_le_inv_sqrt_two_mul_norm (u : W1p volume (⊤ : Opens ℝ) 2) :
    realLineSupNorm u ≤ (Real.sqrt 2)⁻¹ * ‖u‖ :=
  (realLineSupNorm_le_iff u).mpr (abs_realLineEval_le_inv_sqrt_two_mul_norm u)

/-- Definiteness of `realLineSupNorm`: `realLineSupNorm u = 0 ↔ u = 0`. -/
theorem realLineSupNorm_eq_zero_iff (u : W1p volume (⊤ : Opens ℝ) 2) :
    realLineSupNorm u = 0 ↔ u = 0 := by
  refine ⟨fun h ↦ realLineEval_injective (funext fun x ↦ ?_), fun h ↦ by simp [h]⟩
  have hx := (realLineSupNorm_le_iff u).mp h.le x
  rw [realLineEval_zero]; exact abs_nonpos_iff.mp hx

/-- Strict positivity characterization `0 < realLineSupNorm u ↔ u ≠ 0`. -/
theorem realLineSupNorm_pos_iff (u : W1p volume (⊤ : Opens ℝ) 2) :
    0 < realLineSupNorm u ↔ u ≠ 0 := by
  rw [← not_iff_not, not_lt, not_ne_iff]
  exact ⟨fun h ↦ (realLineSupNorm_eq_zero_iff u).mp (le_antisymm h (realLineSupNorm_nonneg u)),
    fun h ↦ by simp [h]⟩

/-- **Attainment of the supremum norm**: every nonzero `u ∈ H¹(ℝ)` attains `|realLineEval u a| =
realLineSupNorm u` at some point `a ∈ ℝ`. -/
theorem exists_abs_realLineEval_eq_realLineSupNorm {u : W1p volume (⊤ : Opens ℝ) 2}
    (hu : u ≠ 0) : ∃ a : ℝ, |realLineEval u a| = realLineSupNorm u := by
  have hM : 0 < realLineSupNorm u := (realLineSupNorm_pos_iff u).mpr hu
  have hcoc := (tendsto_realLineEval_cocompact u).eventually
    (Metric.ball_mem_nhds 0 (half_pos hM))
  rw [cocompact_eq_atBot_atTop, eventually_sup, eventually_atBot, eventually_atTop] at hcoc
  obtain ⟨⟨R₁, hR₁⟩, ⟨R₂, hR₂⟩⟩ := hcoc
  let R : ℝ := max (max (-R₁) R₂) 1
  have hR_pos : 0 < R := by dsimp only [R]; linarith [le_max_right (max (-R₁) R₂) 1]
  have h0_mem : (0 : ℝ) ∈ Icc (-R) R := ⟨by linarith, by linarith⟩
  have hcomp : IsCompact (Icc (-R) R) := isCompact_Icc
  obtain ⟨a, _, ha_max⟩ := hcomp.exists_isMaxOn ⟨0, h0_mem⟩
    (continuous_realLineEval u).abs.continuousOn
  have hex : ∃ x₀ : ℝ, realLineSupNorm u / 2 < |realLineEval u x₀| := by
    by_contra hno
    push Not at hno
    have hle := (realLineSupNorm_le_iff u).mpr hno
    linarith
  obtain ⟨x₀, hx₀⟩ := hex
  have hx₀_mem : x₀ ∈ Icc (-R) R := by
    refine ⟨?_, ?_⟩
    · by_contra hlt
      have hlt' : x₀ ≤ R₁ := by
        dsimp only [R] at hlt
        linarith [le_max_left (-R₁) R₂, le_max_left (max (-R₁) R₂) 1]
      have hb := hR₁ x₀ hlt'
      simp only [Real.dist_eq, sub_zero] at hb
      linarith
    · by_contra hlt
      have hlt' : R₂ ≤ x₀ := by
        dsimp only [R] at hlt
        linarith [le_max_right (-R₁) R₂, le_max_left (max (-R₁) R₂) 1]
      have hb := hR₂ x₀ hlt'
      simp only [Real.dist_eq, sub_zero] at hb
      linarith
  have hle_all : ∀ x : ℝ, |realLineEval u x| ≤ |realLineEval u a| := fun x ↦ by
    by_cases hx : x ∈ Icc (-R) R
    · exact ha_max hx
    · have hhalf : |realLineEval u x| < realLineSupNorm u / 2 := by
        simp only [mem_Icc, not_and, not_le] at hx
        rcases lt_or_ge x (-R) with hlt | hge
        · have hb := hR₁ x (by
            dsimp only [R] at hlt
            linarith [le_max_left (-R₁) R₂, le_max_left (max (-R₁) R₂) 1])
          simpa only [Real.dist_eq, sub_zero] using hb
        · have hb := hR₂ x (by
            have := hx hge
            dsimp only [R] at this
            linarith [le_max_right (-R₁) R₂, le_max_left (max (-R₁) R₂) 1])
          simpa only [Real.dist_eq, sub_zero] using hb
      exact hhalf.le.trans (hx₀.le.trans (ha_max hx₀_mem))
  exact ⟨a, le_antisymm (abs_realLineEval_le_realLineSupNorm u a)
    ((realLineSupNorm_le_iff u).mpr hle_all)⟩

/-- Exact equality between the continuous supremum norm `realLineSupNorm u` and the `L^∞(ℝ)` norm
`‖h1ToLInftyL u‖`. -/
theorem realLineSupNorm_eq_norm_h1ToLInftyL (u : W1p volume (⊤ : Opens ℝ) 2) :
    realLineSupNorm u = ‖h1ToLInftyL u‖ := by
  have hae_eq : (h1ToLInftyL u : ℝ → ℝ) =ᵐ[volume] realLineEval u :=
    (h1ToLInftyL_ae_eq u).trans (h1ValueL_ae_eq_realLineEval u)
  have hle1 : ‖h1ToLInftyL u‖ ≤ realLineSupNorm u := by
    refine Lp.norm_le_of_ae_bound_top (realLineSupNorm_nonneg u) ?_
    filter_upwards [hae_eq] with x hx
    rw [hx, Real.norm_eq_abs]
    exact abs_realLineEval_le_realLineSupNorm u x
  have hle2 : realLineSupNorm u ≤ ‖h1ToLInftyL u‖ := by
    rw [realLineSupNorm_le_iff]
    have hae : ∀ᵐ x ∂volume, |realLineEval u x| ≤ ‖h1ToLInftyL u‖ := by
      filter_upwards [hae_eq, Lp.ae_norm_le_norm_top (h1ToLInftyL u)] with x hx hn
      rw [← Real.norm_eq_abs, ← hx]; exact hn
    have hclosed : IsClosed {x : ℝ | |realLineEval u x| ≤ ‖h1ToLInftyL u‖} :=
      isClosed_le (continuous_realLineEval u).abs continuous_const
    exact Set.eq_univ_iff_forall.mp (hclosed.ae_eq_univ_iff_eq.mp (ae_eq_univ.mpr hae))
  exact le_antisymm hle2 hle1

/-! ### FTC constructor, point gluing, and translation on `H¹(ℝ)` -/

private theorem hasWeakFDerivOn_of_realLineFTC {f g : ℝ → ℝ} (hf_cont : Continuous f)
    (hg_lp : MemLp g 2 (volume : Measure ℝ))
    (hftc : ∀ a b, a ≤ b → f b - f a = ∫ t in a..b, g t) :
    HasWeakFDerivOn volume (⊤ : Opens ℝ) f (fun x ↦ innerSL ℝ (g x)) := by
  have hline : HasWeakLineDerivOn volume (⊤ : Opens ℝ) f g 1 := by
    have hg_lp' : MemLp g 2 (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)) := by
      rwa [restrict_top_volume_eq]
    refine hasWeakLineDerivOn_iff_testFunction.mpr
      ⟨inferInstance, hf_cont.locallyIntegrable.locallyIntegrableOn _,
        (Lp.locallyIntegrableOn (hg_lp'.toLp g) Fact.out).congr hg_lp'.coeFn_toLp, fun φ ↦ ?_⟩
    obtain ⟨m, hm⟩ := φ.hasCompactSupport.bddBelow
    obtain ⟨M, hM⟩ := φ.hasCompactSupport.bddAbove
    let A : ℝ := m - 1
    let B : ℝ := M + 1
    have hweakAB : HasWeakLineDerivOn volume ⟨Ioo A B, isOpen_Ioo⟩ f g 1 := by
      have hg_int : IntegrableOn g (Ioo A B) volume := by
        have hfin : IsFiniteMeasure (volume.restrict (Ioo A B)) :=
          ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
        exact (hg_lp.mono_measure Measure.restrict_le_self).integrable Fact.out
      refine (((hasWeakLineDerivOn_const (μ := volume) (Ω := ⟨Ioo A B, isOpen_Ioo⟩) (v := 1)
          (f A)).add (hasWeakLineDerivOn_intervalIntegral_left hg_int)).congr_ae ?_).congr_ae_deriv
        (EventuallyEq.of_eq (zero_add g))
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      dsimp only [Pi.add_apply]; linarith [hftc A t ht.1.le]
    exact hweakAB.integral_lineDeriv_smul_eq_neg_integral_smul
      ⟨φ, φ.contDiff, φ.hasCompactSupport, fun x hx ↦
        ⟨by dsimp only [A]; linarith [hm hx], by dsimp only [B]; linarith [hM hx]⟩⟩
  refine hasWeakFDerivOn_iff.mpr fun v ↦ ?_
  simpa [Pi.smul_def, smul_eq_mul, real_inner_comm, mul_comm] using hline.smul_direction v

section OfRealLineFTC

variable {f g : ℝ → ℝ} (hf_cont : Continuous f) (hf_lp : MemLp f 2 (volume : Measure ℝ))
  (hg_lp : MemLp g 2 (volume : Measure ℝ)) (hftc : ∀ a b, a ≤ b → f b - f a = ∫ t in a..b, g t)

include hf_cont hf_lp hg_lp hftc

/-- **Whole-line FTC constructor for `H¹(ℝ)`**: given continuous `f ∈ L²(ℝ)` and `g ∈ L²(ℝ)`
satisfying `f b - f a = ∫ t in a..b, g t` for all `a ≤ b`, produce the unique `u ∈ H¹(ℝ)` with
`realLineEval u = f` everywhere and `h1DerivL u =ᵐ g`. -/
def ofRealLineFTC : W1p volume (⊤ : Opens ℝ) 2 :=
  have hf_lp' : MemLp f 2 (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)) := by
    rwa [restrict_top_volume_eq]
  have hg_lp' : MemLp g 2 (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)) := by
    rwa [restrict_top_volume_eq]
  W1p.mk (hf_lp'.toLp f) (hg_lp'.toLp g)
    (((hasWeakFDerivOn_of_realLineFTC hf_cont hg_lp hftc).congr_ae
      hf_lp'.coeFn_toLp.symm).congr_ae_deriv (hg_lp'.coeFn_toLp.mono fun _ hx ↦ by
        dsimp only; rw [hx]))

/-- Almost everywhere on `ℝ`, `h1ValueL` of `ofRealLineFTC` agrees with `f`. -/
theorem h1ValueL_ofRealLineFTC_ae :
    (h1ValueL (ofRealLineFTC hf_cont hf_lp hg_lp hftc) : ℝ → ℝ) =ᵐ[volume] f := by
  have hf_lp' : MemLp f 2 (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)) := by
    rwa [restrict_top_volume_eq]
  filter_upwards [hf_lp'.coeFn_toLp.filter_mono (ae_mono restrict_top_volume_eq.ge)] with x hx
  rw [coeFn_h1ValueL, ofRealLineFTC, value_mk]; exact hx

/-- The canonical continuous representative of `ofRealLineFTC` equals `f` everywhere on `ℝ`. -/
theorem realLineEval_ofRealLineFTC (x : ℝ) :
    realLineEval (ofRealLineFTC hf_cont hf_lp hg_lp hftc) x = f x :=
  realLineEval_eq_of_continuous_ae_eq _ hf_cont
    ((h1ValueL_ofRealLineFTC_ae hf_cont hf_lp hg_lp hftc).filter_mono
      (ae_mono (le_refl _)) |>.mono fun t ht ↦ by rw [← coeFn_h1ValueL]; exact ht) x

/-- Almost everywhere on `ℝ`, `h1DerivL` of `ofRealLineFTC` agrees with `g`. -/
theorem h1DerivL_ofRealLineFTC_ae :
    (h1DerivL (ofRealLineFTC hf_cont hf_lp hg_lp hftc) : ℝ → ℝ) =ᵐ[volume] g := by
  have hg_lp' : MemLp g 2 (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)) := by
    rwa [restrict_top_volume_eq]
  filter_upwards [hg_lp'.coeFn_toLp.filter_mono (ae_mono restrict_top_volume_eq.ge)] with x hx
  rw [coeFn_h1DerivL, ofRealLineFTC, gradient_mk]; exact hx

end OfRealLineFTC

private theorem memLp_piecewise_realLine (x₀ : ℝ) {h₁ h₂ : ℝ → ℝ}
    (h₁_lp : MemLp h₁ 2 (volume.restrict (Iio x₀)))
    (h₂_lp : MemLp h₂ 2 (volume.restrict (Ioi x₀))) :
    MemLp (fun x ↦ if x ≤ x₀ then h₁ x else h₂ x) 2 (volume : Measure ℝ) := by
  have h12 : MemLp (fun x ↦ if x ≤ x₀ then h₁ x else h₂ x) 2
      (volume.restrict (Iio x₀ ∪ Ioi x₀)) := by
    rw [Measure.restrict_union (Set.disjoint_iff.mpr fun _ ⟨a, b⟩ ↦ not_lt_of_ge b.le a)
      measurableSet_Ioi]
    exact (h₁_lp.ae_eq (by
        filter_upwards [ae_restrict_mem measurableSet_Iio] with x hx; simp [hx.le])).add_measure
      (h₂_lp.ae_eq (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx; simp [not_le.mpr hx]))
  have hmeas : (volume : Measure ℝ) = volume.restrict (Iio x₀ ∪ Ioi x₀) := by
    have hcongr : (volume : Measure ℝ).restrict univ =
        (volume : Measure ℝ).restrict (Iio x₀ ∪ Ioi x₀) := by
      refine Measure.restrict_congr_set (ae_eq_set.mpr ⟨?_, ?_⟩)
      · refine measure_mono_null (fun x hx ↦ ?_) (measure_singleton x₀)
        simp only [Set.mem_sdiff, mem_univ, mem_union, mem_Iio, mem_Ioi, not_or, not_lt,
          true_and] at hx
        exact mem_singleton_iff.mpr (le_antisymm hx.2 hx.1)
      · simp
    rwa [Measure.restrict_univ] at hcongr
  rwa [hmeas]

section GlueAtPointRealLine

variable {x₀ : ℝ} {f₁ g₁ f₂ g₂ : ℝ → ℝ}
  (hf₁_cont : ContinuousOn f₁ (Iic x₀)) (hf₂_cont : ContinuousOn f₂ (Ici x₀))
  (hmatch : f₁ x₀ = f₂ x₀)
  (hf₁_lp : MemLp f₁ 2 (volume.restrict (Iio x₀)))
  (hg₁_lp : MemLp g₁ 2 (volume.restrict (Iio x₀)))
  (hf₂_lp : MemLp f₂ 2 (volume.restrict (Ioi x₀)))
  (hg₂_lp : MemLp g₂ 2 (volume.restrict (Ioi x₀)))
  (hftc₁ : ∀ a b, a ≤ b → b ≤ x₀ → f₁ b - f₁ a = ∫ t in a..b, g₁ t)
  (hftc₂ : ∀ a b, x₀ ≤ a → a ≤ b → f₂ b - f₂ a = ∫ t in a..b, g₂ t)

include hf₁_cont hf₂_cont hmatch hf₁_lp hg₁_lp hf₂_lp hg₂_lp hftc₁ hftc₂

/-- **Point-gluing constructor for `H¹(ℝ)`**: glue a left `L²` FTC piece `(f₁, g₁)` on `(-∞, x₀]`
and a right `L²` FTC piece `(f₂, g₂)` on `[x₀, ∞)` matching at `x₀` into a single `u ∈ H¹(ℝ)`. -/
def glueAtPointRealLine : W1p volume (⊤ : Opens ℝ) 2 :=
  let f : ℝ → ℝ := fun x ↦ if x ≤ x₀ then f₁ x else f₂ x
  let g : ℝ → ℝ := fun x ↦ if x ≤ x₀ then g₁ x else g₂ x
  have hf_cont : Continuous f := by
    rw [continuousOn_univ.symm, show (univ : Set ℝ) = Iic x₀ ∪ Ici x₀ from Iic_union_Ici.symm,
      continuousOn_union_iff_of_isClosed isClosed_Iic isClosed_Ici]
    refine ⟨hf₁_cont.congr fun _ hx ↦ by simp [f, mem_Iic.mp hx], hf₂_cont.congr fun x hx ↦ ?_⟩
    by_cases hle : x ≤ x₀
    · simp [f, le_antisymm hle hx, hmatch]
    · simp [f, hle]
  have hf_lp : MemLp f 2 (volume : Measure ℝ) := memLp_piecewise_realLine x₀ hf₁_lp hf₂_lp
  have hg_lp : MemLp g 2 (volume : Measure ℝ) := memLp_piecewise_realLine x₀ hg₁_lp hg₂_lp
  have hftc : ∀ a b, a ≤ b → f b - f a = ∫ t in a..b, g t := by
    intro a b hab
    have hp1 : ∀ c d, c ≤ d → d ≤ x₀ → ∫ t in c..d, g₁ t = ∫ t in c..d, g t :=
      fun c d hcd hdx ↦ intervalIntegral.integral_congr fun t ht ↦ by
        rw [uIcc_of_le hcd] at ht; simp [g, ht.2.trans hdx]
    have hp2 : ∀ c d, x₀ ≤ c → c ≤ d → ∫ t in c..d, g₂ t = ∫ t in c..d, g t :=
      fun c d hxc hcd ↦ intervalIntegral.integral_congr_ae <| by
        filter_upwards with t ht
        rw [uIoc_of_le hcd] at ht; simp [g, not_le.mpr (hxc.trans_lt ht.1)]
    rcases le_or_gt b x₀ with hbx | hxb
    · simp only [f, hbx, hab.trans hbx, ite_true]
      exact (hftc₁ a b hab hbx).trans (hp1 a b hab hbx)
    · rcases le_or_gt x₀ a with hxa | hax
      · rw [show f b = f₂ b by simp [f, not_le.mpr hxb],
          show f a = f₂ a from hxa.eq_or_lt.elim (fun h ↦ by simp [f, ← h, hmatch])
            (fun h ↦ by simp [f, not_le.mpr h])]
        exact (hftc₂ a b hxa hab).trans (hp2 a b hxa hab)
      · rw [show f b = f₂ b by simp [f, not_le.mpr hxb], show f a = f₁ a by simp [f, hax.le],
          ← intervalIntegral.integral_add_adjacent_intervals
            (intervalIntegrable_of_memLp_volume hg_lp a x₀)
            (intervalIntegrable_of_memLp_volume hg_lp x₀ b),
          ← hp1 a x₀ hax.le le_rfl, ← hp2 x₀ b le_rfl hxb.le,
          ← hftc₁ a x₀ hax.le le_rfl, ← hftc₂ x₀ b le_rfl hxb.le, hmatch]; ring
  ofRealLineFTC hf_cont hf_lp hg_lp hftc

/-- On `(-∞, x₀]`, `realLineEval` of `glueAtPointRealLine` equals `f₁`. -/
theorem realLineEval_glueAtPointRealLine_of_le {x : ℝ} (hx : x ≤ x₀) :
    realLineEval (glueAtPointRealLine hf₁_cont hf₂_cont hmatch hf₁_lp hg₁_lp hf₂_lp hg₂_lp
      hftc₁ hftc₂) x = f₁ x := by
  unfold glueAtPointRealLine; rw [realLineEval_ofRealLineFTC]; simp [hx]

/-- On `[x₀, ∞)`, `realLineEval` of `glueAtPointRealLine` equals `f₂`. -/
theorem realLineEval_glueAtPointRealLine_of_ge {x : ℝ} (hx : x₀ ≤ x) :
    realLineEval (glueAtPointRealLine hf₁_cont hf₂_cont hmatch hf₁_lp hg₁_lp hf₂_lp hg₂_lp
      hftc₁ hftc₂) x = f₂ x := by
  unfold glueAtPointRealLine; rw [realLineEval_ofRealLineFTC]
  rcases hx.eq_or_lt with rfl | hlt
  · simp [hmatch]
  · simp [not_le.mpr hlt]

private theorem h1DerivL_glueAtPointRealLine_ae :
    (h1DerivL (glueAtPointRealLine hf₁_cont hf₂_cont hmatch hf₁_lp hg₁_lp hf₂_lp hg₂_lp
      hftc₁ hftc₂) : ℝ → ℝ) =ᵐ[volume] fun x ↦ if x ≤ x₀ then g₁ x else g₂ x := by
  unfold glueAtPointRealLine; exact h1DerivL_ofRealLineFTC_ae _ _ _ _

/-- On `(-∞, x₀)`, `h1DerivL` of `glueAtPointRealLine` agrees almost everywhere with `g₁`. -/
theorem h1DerivL_glueAtPointRealLine_Iio_ae :
    (h1DerivL (glueAtPointRealLine hf₁_cont hf₂_cont hmatch hf₁_lp hg₁_lp hf₂_lp hg₂_lp
      hftc₁ hftc₂) : ℝ → ℝ) =ᵐ[volume.restrict (Iio x₀)] g₁ := by
  filter_upwards [ae_restrict_of_ae
      (h1DerivL_glueAtPointRealLine_ae hf₁_cont hf₂_cont hmatch hf₁_lp hg₁_lp hf₂_lp hg₂_lp
        hftc₁ hftc₂),
    ae_restrict_mem measurableSet_Iio] with x hx hmem
  simpa [hmem.le] using hx

/-- On `(x₀, ∞)`, `h1DerivL` of `glueAtPointRealLine` agrees almost everywhere with `g₂`. -/
theorem h1DerivL_glueAtPointRealLine_Ioi_ae :
    (h1DerivL (glueAtPointRealLine hf₁_cont hf₂_cont hmatch hf₁_lp hg₁_lp hf₂_lp hg₂_lp
      hftc₁ hftc₂) : ℝ → ℝ) =ᵐ[volume.restrict (Ioi x₀)] g₂ := by
  filter_upwards [ae_restrict_of_ae
      (h1DerivL_glueAtPointRealLine_ae hf₁_cont hf₂_cont hmatch hf₁_lp hg₁_lp hf₂_lp hg₂_lp
        hftc₁ hftc₂),
    ae_restrict_mem measurableSet_Ioi] with x hx hmem
  simpa [not_le.mpr hmem] using hx

end GlueAtPointRealLine

/-- Translation of `u ∈ H¹(ℝ)` by `h : ℝ`, representing `x ↦ u (x + h)`. -/
def realLineTranslate (h : ℝ) (u : W1p volume (⊤ : Opens ℝ) 2) :
    W1p volume (⊤ : Opens ℝ) 2 :=
  W1p.translate (mapsTo_univ (· + h) _) u

/-- Definitional formula for `TauCeti.W1p.realLineTranslate`. -/
theorem realLineTranslate_def (h : ℝ) (u : W1p volume (⊤ : Opens ℝ) 2) :
    realLineTranslate h u = W1p.translate (mapsTo_univ (· + h) _) u := by rfl

@[simp, grind =] theorem realLineEval_realLineTranslate (h : ℝ)
    (u : W1p volume (⊤ : Opens ℝ) 2) (x : ℝ) :
    realLineEval (realLineTranslate h u) x = realLineEval u (x + h) := by
  refine realLineEval_eq_of_continuous_ae_eq _
    ((continuous_realLineEval u).comp (continuous_add_const h)) ?_ x
  have htr := (W1p.value_translate_ae (mapsTo_univ (· + h)
    ((⊤ : Opens ℝ) : Set ℝ)) u).filter_mono (ae_mono restrict_top_volume_eq.ge)
  have hcomp : (fun t ↦ (value u : ℝ → ℝ) (t + h)) =ᵐ[volume] fun t ↦ realLineEval u (t + h) :=
    (measurePreserving_add_right (volume : Measure ℝ) h).quasiMeasurePreserving.ae
      (value_ae_eq_realLineEval u)
  exact htr.trans hcomp

/-- Almost everywhere on `ℝ`, `h1ValueL (realLineTranslate h u)` equals
`fun x ↦ h1ValueL u (x + h)`. -/
theorem h1ValueL_realLineTranslate_ae (h : ℝ) (u : W1p volume (⊤ : Opens ℝ) 2) :
    (h1ValueL (realLineTranslate h u) : ℝ → ℝ) =ᵐ[volume] fun x ↦ h1ValueL u (x + h) := by
  have htr := (W1p.value_translate_ae (mapsTo_univ (· + h)
    ((⊤ : Opens ℝ) : Set ℝ)) u).filter_mono (ae_mono restrict_top_volume_eq.ge)
  filter_upwards [htr] with x hx
  rw [coeFn_h1ValueL, realLineTranslate_def, hx, coeFn_h1ValueL]

/-- Almost everywhere on `ℝ`, `h1DerivL (realLineTranslate h u)` equals
`fun x ↦ h1DerivL u (x + h)`. -/
theorem h1DerivL_realLineTranslate_ae (h : ℝ) (u : W1p volume (⊤ : Opens ℝ) 2) :
    (h1DerivL (realLineTranslate h u) : ℝ → ℝ) =ᵐ[volume] fun x ↦ h1DerivL u (x + h) := by
  have htr := (W1p.gradient_translate_ae (mapsTo_univ (· + h)
    ((⊤ : Opens ℝ) : Set ℝ)) u).filter_mono (ae_mono restrict_top_volume_eq.ge)
  filter_upwards [htr] with x hx
  rw [coeFn_h1DerivL, realLineTranslate_def, hx, coeFn_h1DerivL]

@[simp, grind =] theorem realLineSupNorm_realLineTranslate (h : ℝ)
    (u : W1p volume (⊤ : Opens ℝ) 2) :
    realLineSupNorm (realLineTranslate h u) = realLineSupNorm u := by
  refine le_antisymm ((realLineSupNorm_le_iff _).mpr fun x ↦ ?_)
    ((realLineSupNorm_le_iff _).mpr fun x ↦ ?_)
  · rw [realLineEval_realLineTranslate]; exact abs_realLineEval_le_realLineSupNorm u (x + h)
  · rw [show x = (x - h) + h by ring, ← realLineEval_realLineTranslate h u (x - h)]
    exact abs_realLineEval_le_realLineSupNorm (realLineTranslate h u) (x - h)

/-! ### Two-sided exponential family, Agmon sharpness, and non-membership witness -/

private lemma memLp_exp_left (a c : ℝ) (hc : 0 < c) :
    MemLp (fun x ↦ Real.exp (c * (x - a))) 2 (volume.restrict (Iio a)) := by
  rw [memLp_two_iff_integrable_sq (by fun_prop)]
  have hInt : IntegrableOn (fun x ↦ Real.exp (-2 * c * a) * Real.exp (2 * c * x)) (Iic a) volume :=
    (integrableOn_exp_mul_Iic (by linarith : 0 < 2 * c) a).const_mul _
  refine (hInt.mono_set Iio_subset_Iic_self).congr_fun (fun x _ ↦ ?_) measurableSet_Iio
  dsimp only; rw [sq, ← Real.exp_add, ← Real.exp_add]; ring_nf

private lemma memLp_exp_right (a c : ℝ) (hc : 0 < c) :
    MemLp (fun x ↦ Real.exp (-c * (x - a))) 2 (volume.restrict (Ioi a)) := by
  rw [memLp_two_iff_integrable_sq (by fun_prop)]
  have hInt : IntegrableOn (fun x ↦ Real.exp (2 * c * a) * Real.exp (-2 * c * x)) (Ioi a) volume :=
    (integrableOn_exp_mul_Ioi (by linarith : -2 * c < 0) a).const_mul _
  refine hInt.congr_fun (fun x _ ↦ ?_) measurableSet_Ioi
  dsimp only; rw [sq, ← Real.exp_add, ← Real.exp_add]; ring_nf

/-- Explicit two-sided exponential element `x ↦ exp (-c * |x - a|)` in `H¹(ℝ)` (`c > 0`).
At `a = 0, c = 1`, it attains both forms of the sharp whole-line Agmon inequality. -/
def realLineExp (a c : ℝ) (hc : 0 < c) : W1p volume (⊤ : Opens ℝ) 2 :=
  glueAtPointRealLine (x₀ := a)
    (f₁ := fun x ↦ Real.exp (c * (x - a))) (g₁ := fun x ↦ c * Real.exp (c * (x - a)))
    (f₂ := fun x ↦ Real.exp (-c * (x - a))) (g₂ := fun x ↦ -c * Real.exp (-c * (x - a)))
    (by fun_prop) (by fun_prop) (by simp)
    (memLp_exp_left a c hc) ((memLp_exp_left a c hc).const_mul c)
    (memLp_exp_right a c hc) ((memLp_exp_right a c hc).const_mul (-c))
    (fun s t _ _ ↦ (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x ↦ Real.exp (c * (x - a))) (f' := fun x ↦ c * Real.exp (c * (x - a)))
      (fun x _ ↦ by
        have hd := (((hasDerivAt_id' x).sub_const a).const_mul c).exp
        simpa [mul_comm] using hd)
      (Continuous.intervalIntegrable (by fun_prop) s t)).symm)
    (fun s t _ _ ↦ (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x ↦ Real.exp (-c * (x - a))) (f' := fun x ↦ -c * Real.exp (-c * (x - a)))
      (fun x _ ↦ by
        have hd := (((hasDerivAt_id' x).sub_const a).const_mul (-c)).exp
        simpa [mul_comm] using hd)
      (Continuous.intervalIntegrable (by fun_prop) s t)).symm)

/-- For every `x : ℝ`, `realLineEval (realLineExp a c hc) x = Real.exp (-c * |x - a|)`. -/
theorem realLineEval_realLineExp (a c : ℝ) (hc : 0 < c) (x : ℝ) :
    realLineEval (realLineExp a c hc) x = Real.exp (-c * |x - a|) := by
  unfold realLineExp
  rcases le_or_gt x a with hle | hgt
  · rw [realLineEval_glueAtPointRealLine_of_le (hx := hle), abs_of_nonpos (sub_nonpos.mpr hle)]
    ring_nf
  · rw [realLineEval_glueAtPointRealLine_of_ge (hx := hgt.le), abs_of_pos (sub_pos.mpr hgt)]

/-- Almost everywhere on `ℝ`, `h1DerivL (realLineExp a c hc)` equals `±c * exp (-c * |x - a|)`. -/
theorem h1DerivL_realLineExp_ae (a c : ℝ) (hc : 0 < c) :
    (h1DerivL (realLineExp a c hc) : ℝ → ℝ) =ᵐ[volume]
      fun x ↦ if x < a then c * Real.exp (-c * |x - a|) else -c * Real.exp (-c * |x - a|) := by
  have hmeas : (volume : Measure ℝ) = volume.restrict (Iio a) + volume.restrict (Ioi a) := by
    have hvol : (volume : Measure ℝ) = volume.restrict (Iio a ∪ Ioi a) := by
      have hcongr : (volume : Measure ℝ).restrict univ =
          (volume : Measure ℝ).restrict (Iio a ∪ Ioi a) := by
        refine Measure.restrict_congr_set (ae_eq_set.mpr ⟨?_, ?_⟩)
        · refine measure_mono_null (fun x hx ↦ ?_) (measure_singleton a)
          simp only [Set.mem_sdiff, mem_univ, mem_union, mem_Iio, mem_Ioi, not_or, not_lt,
            true_and] at hx
          exact mem_singleton_iff.mpr (le_antisymm hx.2 hx.1)
        · simp
      rwa [Measure.restrict_univ] at hcongr
    rw [Measure.restrict_union (Set.disjoint_iff.mpr fun _ ⟨h1, h2⟩ ↦ not_lt_of_ge h2.le h1)
      measurableSet_Ioi] at hvol
    exact hvol
  have hsum : (h1DerivL (realLineExp a c hc) : ℝ → ℝ) =ᵐ[
      volume.restrict (Iio a) + volume.restrict (Ioi a)]
      fun x ↦ if x < a then c * Real.exp (-c * |x - a|) else -c * Real.exp (-c * |x - a|) := by
    refine (ae_add_measure_iff (μ := volume.restrict (Iio a))
      (ν := volume.restrict (Ioi a))).mpr ⟨?_, ?_⟩
    · have hIio : (h1DerivL (realLineExp a c hc) : ℝ → ℝ) =ᵐ[volume.restrict (Iio a)]
          fun x ↦ c * Real.exp (c * (x - a)) := by
        unfold realLineExp; exact h1DerivL_glueAtPointRealLine_Iio_ae _ _ _ _ _ _ _ _ _
      filter_upwards [hIio, ae_restrict_mem measurableSet_Iio] with x hx hmem
      simp only [hx, mem_Iio.mp hmem, ↓reduceIte, abs_of_neg (sub_neg.mpr hmem)]
      ring_nf
    · have hIoi : (h1DerivL (realLineExp a c hc) : ℝ → ℝ) =ᵐ[volume.restrict (Ioi a)]
          fun x ↦ -c * Real.exp (-c * (x - a)) := by
        unfold realLineExp; exact h1DerivL_glueAtPointRealLine_Ioi_ae _ _ _ _ _ _ _ _ _
      filter_upwards [hIoi, ae_restrict_mem measurableSet_Ioi] with x hx hmem
      simp only [hx, not_lt_of_gt (mem_Ioi.mp hmem), ↓reduceIte, abs_of_pos (sub_pos.mpr hmem)]
  exact hsum.filter_mono (ae_mono hmeas.le)

private lemma integral_exp_neg_abs_sq (a c : ℝ) (hc : 0 < c) :
    ∫ x : ℝ, (Real.exp (-c * |x - a|)) ^ 2 = c⁻¹ := by
  have hint : Integrable (fun x : ℝ ↦ (Real.exp (-c * |x - a|)) ^ 2) volume := by
    refine (integrable_realLineEval_sq (realLineExp a c hc)).congr
      (Eventually.of_forall fun x ↦ ?_)
    dsimp only; rw [realLineEval_realLineExp]
  rw [← setIntegral_univ, ← Iic_union_Ioi (a := a),
    setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hint.integrableOn
      hint.integrableOn]
  have hL : ∫ x in Iic a, (Real.exp (-c * |x - a|)) ^ 2 = (2 * c)⁻¹ := by
    have heq : ∫ x in Iic a, (Real.exp (-c * |x - a|)) ^ 2 =
        ∫ x in Iic a, Real.exp (-2 * c * a) * Real.exp (2 * c * x) := by
      refine setIntegral_congr_fun measurableSet_Iic fun x hx ↦ ?_
      rw [abs_of_nonpos (sub_nonpos.mpr (mem_Iic.mp hx)), sq, ← Real.exp_add, ← Real.exp_add]
      ring_nf
    rw [heq, MeasureTheory.integral_const_mul, integral_exp_mul_Iic (by linarith : 0 < 2 * c) a]
    calc Real.exp (-2 * c * a) * (Real.exp (2 * c * a) / (2 * c))
        = (Real.exp (-2 * c * a) * Real.exp (2 * c * a)) / (2 * c) := by ring
      _ = Real.exp (-2 * c * a + 2 * c * a) / (2 * c) := by rw [← Real.exp_add]
      _ = (2 * c)⁻¹ := by simp [div_eq_mul_inv]
  have hR : ∫ x in Ioi a, (Real.exp (-c * |x - a|)) ^ 2 = (2 * c)⁻¹ := by
    have heq : ∫ x in Ioi a, (Real.exp (-c * |x - a|)) ^ 2 =
        ∫ x in Ioi a, Real.exp (2 * c * a) * Real.exp (-2 * c * x) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
      rw [abs_of_pos (sub_pos.mpr (mem_Ioi.mp hx)), sq, ← Real.exp_add, ← Real.exp_add]
      ring_nf
    rw [heq, MeasureTheory.integral_const_mul, integral_exp_mul_Ioi (by linarith : -2 * c < 0) a]
    calc Real.exp (2 * c * a) * (-Real.exp (-2 * c * a) / (-2 * c))
        = (Real.exp (2 * c * a) * Real.exp (-2 * c * a)) / (2 * c) := by ring
      _ = Real.exp (2 * c * a + -2 * c * a) / (2 * c) := by rw [← Real.exp_add]
      _ = (2 * c)⁻¹ := by simp [div_eq_mul_inv]
  rw [hL, hR]
  field_simp [hc.ne']
  ring

/-- Squared `L²(ℝ)` value norm of `realLineExp a c hc`:
`‖h1ValueL (realLineExp a c hc)‖ ^ 2 = c⁻¹`. -/
theorem norm_h1ValueL_realLineExp_sq (a c : ℝ) (hc : 0 < c) :
    ‖h1ValueL (realLineExp a c hc)‖ ^ 2 = c⁻¹ := by
  rw [← integral_realLineEval_sq_eq]
  simp_rw [realLineEval_realLineExp]
  exact integral_exp_neg_abs_sq a c hc

/-- Squared `L²(ℝ)` derivative norm of `realLineExp a c hc`:
`‖h1DerivL (realLineExp a c hc)‖ ^ 2 = c`. -/
theorem norm_h1DerivL_realLineExp_sq (a c : ℝ) (hc : 0 < c) :
    ‖h1DerivL (realLineExp a c hc)‖ ^ 2 = c := by
  rw [← Lp.integral_norm_sq_eq_norm_sq (h1DerivL (realLineExp a c hc))]
  have hcongr : ∫ x, ‖(h1DerivL (realLineExp a c hc) : ℝ → ℝ) x‖ ^ 2 =
      ∫ x, c ^ 2 * (Real.exp (-c * |x - a|)) ^ 2 := by
    refine integral_congr_ae ?_
    filter_upwards [h1DerivL_realLineExp_ae a c hc] with x hx
    rw [hx, Real.norm_eq_abs, sq_abs]
    split_ifs <;> ring
  rw [hcongr, MeasureTheory.integral_const_mul, integral_exp_neg_abs_sq a c hc]
  field_simp [hc.ne']

/-- Squared `H¹(ℝ)` norm of `realLineExp a c hc`: `‖realLineExp a c hc‖ ^ 2 = c⁻¹ + c`. -/
theorem norm_realLineExp_sq (a c : ℝ) (hc : 0 < c) :
    ‖realLineExp a c hc‖ ^ 2 = c⁻¹ + c := by
  rw [norm_sq_h1_eq, norm_h1ValueL_realLineExp_sq a c hc, norm_h1DerivL_realLineExp_sq a c hc]

/-- Uniform supremum norm of `realLineExp a c hc` equals `1`. -/
theorem realLineSupNorm_realLineExp (a c : ℝ) (hc : 0 < c) :
    realLineSupNorm (realLineExp a c hc) = 1 := by
  refine le_antisymm ((realLineSupNorm_le_iff _).mpr fun x ↦ ?_) ?_
  · rw [realLineEval_realLineExp, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    nlinarith [abs_nonneg (x - a), hc]
  · have ha := abs_realLineEval_le_realLineSupNorm (realLineExp a c hc) a
    simpa [realLineEval_realLineExp] using ha

/-- Every two-sided exponential witness `realLineExp a c hc` is nonzero in `H¹(ℝ)`. -/
theorem realLineExp_ne_zero (a c : ℝ) (hc : 0 < c) : realLineExp a c hc ≠ 0 := by
  rw [← realLineSupNorm_pos_iff, realLineSupNorm_realLineExp a c hc]
  exact zero_lt_one

/-- Sharpness witness for the multiplicative whole-line Agmon inequality at `a = 0, c = 1`. -/
theorem realLineEval_realLineExp_zero_one_sq_eq :
    (realLineEval (realLineExp 0 1 zero_lt_one) 0) ^ 2 =
      ‖h1ValueL (realLineExp 0 1 zero_lt_one)‖ * ‖h1DerivL (realLineExp 0 1 zero_lt_one)‖ := by
  have hv : ‖h1ValueL (realLineExp 0 1 zero_lt_one)‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, norm_h1ValueL_realLineExp_sq]
    norm_num
  have hd : ‖h1DerivL (realLineExp 0 1 zero_lt_one)‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, norm_h1DerivL_realLineExp_sq]
    norm_num
  rw [hv, hd, realLineEval_realLineExp]
  norm_num

/-- Sharpness witness for the `H¹(ℝ) ↪ L^∞(ℝ)` Agmon constant `(√2)⁻¹` at `a = 0, c = 1`. -/
theorem abs_realLineEval_realLineExp_zero_one_eq :
    |realLineEval (realLineExp 0 1 zero_lt_one) 0| =
      (Real.sqrt 2)⁻¹ * ‖realLineExp 0 1 zero_lt_one‖ := by
  have hn : ‖realLineExp 0 1 zero_lt_one‖ = Real.sqrt 2 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _), norm_realLineExp_sq,
      Real.sq_sqrt (by norm_num)]
    norm_num
  rw [hn, inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr (by norm_num)), realLineEval_realLineExp]
  norm_num

/-- Sharpness witness for the supremum norm Agmon bound `realLineSupNorm u = (√2)⁻¹ * ‖u‖`
at `a = 0, c = 1`. -/
theorem realLineSupNorm_realLineExp_zero_one_eq :
    realLineSupNorm (realLineExp 0 1 zero_lt_one) =
      (Real.sqrt 2)⁻¹ * ‖realLineExp 0 1 zero_lt_one‖ := by
  rw [realLineSupNorm_realLineExp, ← abs_realLineEval_realLineExp_zero_one_eq,
    realLineEval_realLineExp]
  norm_num

/-- The constant function `1` does not belong to `L²(ℝ)` (and hence not to `H¹(ℝ)`). -/
theorem not_memLp_const_one_realLine : ¬ MemLp (fun _ : ℝ ↦ (1 : ℝ)) 2 (volume : Measure ℝ) := by
  intro h
  have hint : Integrable (fun _ : ℝ ↦ (1 : ℝ)) (volume : Measure ℝ) := by
    simpa only [one_pow] using (memLp_two_iff_integrable_sq aestronglyMeasurable_const).mp h
  have hlt := ((integrable_const_iff.mp hint).resolve_left one_ne_zero).measure_univ_lt_top
  exact hlt.ne (by simp)

end TauCeti.W1p
