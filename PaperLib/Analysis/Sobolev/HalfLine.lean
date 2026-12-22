/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Sobolev.Stampacchia.Clamp
public import Mathlib.Analysis.LocallyConvex.WeakSpace

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Analysis.Sobolev.W1p.Interval.Representative
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz
import TauCeti.Topology.Algebra.Module.WeakSpace.Basic
import TauCeti.Topology.Algebra.Module.WeakSpace.DiagonalNet
import TauCeti.Topology.Algebra.Module.WeakSpace.GammaConvergence
import TauCeti.Topology.Algebra.Module.WeakSpace.Semicontinuity

/-!
# First-Order Hilbert Sobolev Theory on the Half-Line `(0, ∞)`

This module develops the one-dimensional `H¹(0, ∞)` toolkit directly on the canonical Layer 2
Hilbert Sobolev carrier `TauCeti.W1p volume TauCeti.W1p.halfLineOpens 2` (`Ω = (0, ∞)`): the
continuous representative `TauCeti.W1p.halfLineEval` on `[0, ∞)` with bounded point evaluation,
linear/Stampacchia lattice compatibility, exact FTC, and `1/2`-Hölder continuity; decay at `+∞`,
the sharp Agmon inequality `(u x)^2 ≤ 2 ‖value u‖ ‖gradient u‖`, and sharp `|u x| ≤ ‖u‖`; the FTC
constructor `ofHalfLineFTC`, point gluing `glueAtPoint`, and unit-norm witness `halfLineExp`;
Banach-algebra multiplication `halfLineMul`, `halfLineCube`, and Gagliardo–Nirenberg `L⁴` bounds;
weak-to-local-uniform/`L²` convergence, weak l.s.c. of energy, and half-line integration by parts.

## Main declarations

* `TauCeti.W1p.halfLineOpens`, `TauCeti.W1p.halfLineEval`, `TauCeti.W1p.halfLineEvalCLM`,
  `TauCeti.W1p.halfLineEval_sub_eq_integral_gradient`, `TauCeti.W1p.abs_halfLineEval_sub_le`
* `TauCeti.W1p.tendsto_halfLineEval_atTop`, `TauCeti.W1p.halfLineEval_sq_le`,
  `TauCeti.W1p.abs_halfLineEval_le_norm`, `TauCeti.W1p.ofHalfLineFTC`, `TauCeti.W1p.glueAtPoint`,
  `TauCeti.W1p.halfLineExp`
* `TauCeti.W1p.halfLineMul`, `TauCeti.W1p.norm_halfLineMul_le`, `TauCeti.W1p.halfLineCube`,
  `TauCeti.W1p.integrableOn_halfLineEval_pow_four`, `TauCeti.W1p.integral_halfLineEval_pow_four_le`
* `TauCeti.W1p.tendstoUniformlyOn_halfLineEval_of_tendsto_toWeakSpace`,
  `TauCeti.W1p.tendsto_integral_sq_sub_of_tendsto_toWeakSpace`,
  `TauCeti.W1p.norm_gradient_sq_le_liminf_of_tendsto_toWeakSpace`,
  `TauCeti.W1p.integral_halfLineEval_mul_gradient`,
  `TauCeti.W1p.integral_mul_gradient_of_halfLineFTC`
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Set TopologicalSpace intervalIntegral
open scoped Distributions ENNReal InnerProductSpace Interval Topology

namespace TauCeti.W1p

/-! ### Canonical half-line domain -/

/-- The canonical open half-line `(0, ∞)` as an element of `TopologicalSpace.Opens ℝ`. -/
@[expose] def halfLineOpens : Opens ℝ := ⟨Ioi (0 : ℝ), isOpen_Ioi⟩

/-- Definitional formula for `TauCeti.W1p.halfLineOpens`. -/
theorem halfLineOpens_def : halfLineOpens = ⟨Ioi (0 : ℝ), isOpen_Ioi⟩ := rfl

@[grind =] theorem coe_halfLineOpens : (halfLineOpens : Set ℝ) = Ioi (0 : ℝ) := rfl

@[simp, grind =] theorem mem_halfLineOpens_iff {x : ℝ} : x ∈ halfLineOpens ↔ 0 < x := Iff.rfl

/-! ### Private helpers and continuous representative on `[0, ∞)` -/

private lemma Ioo_le_halfLineOpens {a b : ℝ} (ha : 0 ≤ a) :
    (⟨Ioo a b, isOpen_Ioo⟩ : Opens ℝ) ≤ halfLineOpens := fun _ hx ↦ ha.trans_lt hx.1

private def restrictToIoo {a b : ℝ} (ha : 0 ≤ a) :
    W1p volume halfLineOpens 2 →L[ℝ] W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2 :=
  restrictL (Ioo_le_halfLineOpens ha)

private lemma integrableOn_Ioo_of_memLp_Ioi {g : ℝ → ℝ}
    (hg : MemLp g 2 (volume.restrict (Ioi 0))) {a b : ℝ} (ha : 0 ≤ a) :
    IntegrableOn g (Ioo a b) volume := by
  have : IsFiniteMeasure (volume.restrict (Ioo a b)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  exact (hg.mono_measure (Measure.restrict_mono (fun _ (ht : _ ∈ Ioo a b) ↦ ha.trans_lt ht.1)
    le_rfl)).integrable Fact.out

private lemma intervalIntegrable_of_memLp_Ioi {g : ℝ → ℝ}
    (hg : MemLp g 2 (volume.restrict (Ioi 0))) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable g volume a b :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).mpr (integrableOn_Ioo_of_memLp_Ioi hg ha)

private lemma integrableOn_value_sq (u : W1p volume halfLineOpens 2) :
    IntegrableOn (fun x ↦ (value u x) ^ 2) (Ioi 0) volume := by
  simpa only [IntegrableOn, coe_halfLineOpens, Real.norm_eq_abs, sq_abs] using
    (memLp_two_iff_integrable_sq_norm (Lp.memLp (value u)).aestronglyMeasurable).mp
      (Lp.memLp (value u))

private lemma integrable_norm_gradient_sq (u : W1p volume halfLineOpens 2) :
    Integrable (fun x ↦ ‖gradient u x‖ ^ 2) (volume.restrict halfLineOpens) :=
  (Lp.memLp (gradient u)).norm.integrable_sq

private theorem intervalRepresentativeL_restrictToIoo_eq_zero_R {a b R : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hbR : b ≤ R) (u : W1p volume halfLineOpens 2)
    {x : ℝ} (hx : x ∈ Icc a b) :
    intervalRepresentativeL hab (restrictToIoo ha u) ⟨x, hx⟩ =
      intervalRepresentativeL ((ha.trans_lt hab).trans_le hbR) (restrictToIoo le_rfl u)
        ⟨x, ha.trans hx.1, hx.2.trans hbR⟩ := by
  have hR : 0 < R := (ha.trans_lt hab).trans_le hbR
  have hsub : Ioo a b ⊆ Ioo 0 R := fun _ ht ↦ ⟨ha.trans_lt ht.1, ht.2.trans_le hbR⟩
  have hae := ((value_ae_eq_intervalRepresentativeL hab (restrictToIoo ha u)).symm.trans
      (value_restrictL_ae (Ioo_le_halfLineOpens ha) u)).trans
    (ae_restrict_of_ae_restrict_of_subset hsub
      ((value_restrictL_ae (Ioo_le_halfLineOpens le_rfl) u).symm.trans
        (value_ae_eq_intervalRepresentativeL hR (restrictToIoo le_rfl u))))
  rw [restrict_Ioo_eq_restrict_Icc] at hae
  have heq := Measure.eqOn_Icc_of_ae_eq volume hab.ne hae
    ((intervalRepresentativeL hab _).continuous.comp continuous_projIcc).continuousOn
    ((intervalRepresentativeL hR _).continuous.comp continuous_projIcc).continuousOn hx
  simpa only [projIcc_of_mem hab.le hx,
    projIcc_of_mem hR.le (show x ∈ Icc 0 R from ⟨ha.trans hx.1, hx.2.trans hbR⟩)] using heq

/-- The canonical continuous representative on `[0, ∞)` of `u ∈ H¹(0, ∞)`, extended by `0` on
`(-∞, 0)`. -/
def halfLineEval (u : W1p volume halfLineOpens 2) (x : ℝ) : ℝ :=
  if hx : 0 ≤ x then
    intervalRepresentativeL (by linarith : (0 : ℝ) < x + 1)
      (restrictToIoo le_rfl u) ⟨x, hx, by linarith⟩
  else 0

@[simp, grind =] theorem halfLineEval_of_neg (u : W1p volume halfLineOpens 2)
    {x : ℝ} (hx : x < 0) : halfLineEval u x = 0 := by simp [halfLineEval, not_le.mpr hx]

private theorem halfLineEval_eq_intervalRepresentativeL {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (u : W1p volume halfLineOpens 2) {x : ℝ} (hx : x ∈ Icc a b) :
    halfLineEval u x = intervalRepresentativeL hab (restrictToIoo ha u) ⟨x, hx⟩ := by
  have hx0 : 0 ≤ x := ha.trans hx.1
  simp only [halfLineEval, hx0, ↓reduceDIte]
  exact (intervalRepresentativeL_restrictToIoo_eq_zero_R le_rfl (by linarith)
      (le_max_left (x + 1) b) u ⟨hx0, by linarith⟩).trans
    (intervalRepresentativeL_restrictToIoo_eq_zero_R ha hab (le_max_right (x + 1) b) u hx).symm

/-- The canonical representative `halfLineEval u` is continuous on `[0, ∞)`. -/
theorem continuousOn_halfLineEval (u : W1p volume halfLineOpens 2) :
    ContinuousOn (halfLineEval u) (Ici 0) := by
  intro x hx
  have hR : (0 : ℝ) < x + 1 := by linarith [mem_Ici.mp hx]
  have hEq : ∀ t ∈ Icc 0 (x + 1), halfLineEval u t =
      (intervalRepresentativeL hR (restrictToIoo le_rfl u) ∘ projIcc 0 (x + 1) hR.le) t :=
    fun t ht ↦ by
      rw [halfLineEval_eq_intervalRepresentativeL le_rfl hR u ht, Function.comp_apply,
        projIcc_of_mem hR.le ht]
  refine (((intervalRepresentativeL hR (restrictToIoo le_rfl u)).continuous.comp
      (continuous_projIcc (h := hR.le))).continuousOn x hx).congr_of_eventuallyEq ?_
    (hEq x ⟨mem_Ici.mp hx, by linarith⟩)
  filter_upwards [inter_mem_nhdsWithin (Ici (0 : ℝ)) (Iio_mem_nhds (lt_add_one x))] with t ht
  exact hEq t ⟨ht.1, ht.2.le⟩

/-- The canonical representative `halfLineEval u` agrees almost everywhere on `(0, ∞)` with
`W1p.value u`. -/
theorem value_ae_eq_halfLineEval (u : W1p volume halfLineOpens 2) :
    (value u : ℝ → ℝ) =ᵐ[volume.restrict (Ioi 0)] halfLineEval u := by
  rw [show Ioi (0 : ℝ) = ⋃ n : ℕ, Ioo (0 : ℝ) (n + 1 : ℝ) by
    ext x; simp only [mem_Ioi, mem_iUnion, mem_Ioo]
    exact ⟨fun hx ↦ let ⟨n, hn⟩ := exists_nat_gt x; ⟨n, hx, hn.trans (lt_add_one _)⟩,
      fun ⟨_, hx, _⟩ ↦ hx⟩]
  refine (ae_restrict_iUnion_iff (fun n : ℕ ↦ Ioo (0 : ℝ) (n + 1 : ℝ)) _).2 fun n ↦ ?_
  have hR : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  filter_upwards [(value_restrictL_ae (Ioo_le_halfLineOpens le_rfl) u).symm.trans
      (value_ae_eq_intervalRepresentativeL hR (restrictToIoo le_rfl u)),
    ae_restrict_mem measurableSet_Ioo] with t ht hmem
  rw [ht, projIcc_of_mem hR.le (Ioo_subset_Icc_self hmem),
    ← halfLineEval_eq_intervalRepresentativeL le_rfl hR u (Ioo_subset_Icc_self hmem)]

private lemma integrableOn_halfLineEval_sq (u : W1p volume halfLineOpens 2) :
    IntegrableOn (fun x ↦ (halfLineEval u x) ^ 2) (Ioi 0) volume :=
  (integrableOn_value_sq u).congr_fun_ae ((value_ae_eq_halfLineEval u).mono fun _ ↦ congrArg (·^2))

private lemma integral_halfLineEval_sq_eq (u : W1p volume halfLineOpens 2) :
    ∫ x in Ioi (0 : ℝ), (halfLineEval u x) ^ 2 = ‖value u‖ ^ 2 := by
  rw [← integral_value_sq_eq_norm_value_sq u]
  exact MeasureTheory.integral_congr_ae
    ((value_ae_eq_halfLineEval u).symm.mono fun _ ↦ congrArg (· ^ 2))

/-- Any function continuous on `[0, ∞)` agreeing a.e. on `(0, ∞)` with `W1p.value u` coincides
pointwise on `[0, ∞)` with `halfLineEval u`. -/
theorem halfLineEval_eq_of_continuousOn_ae_eq (u : W1p volume halfLineOpens 2) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Ici 0))
    (hae : (value u : ℝ → ℝ) =ᵐ[volume.restrict (Ioi 0)] f) {x : ℝ} (hx : 0 ≤ x) :
    halfLineEval u x = f x := by
  have hIcc : Icc 0 (x + 1) ⊆ Ici 0 := fun _ ht ↦ ht.1
  refine Measure.eqOn_Icc_of_ae_eq volume (by linarith : (0 : ℝ) ≠ x + 1) ?_
    ((continuousOn_halfLineEval u).mono hIcc) (hf.mono hIcc) ⟨hx, by linarith⟩
  rw [← restrict_Ioo_eq_restrict_Icc]
  exact ae_restrict_of_ae_restrict_of_subset (fun _ ht ↦ ht.1)
    ((value_ae_eq_halfLineEval u).symm.trans hae)

/-- The continuous representative determines the Sobolev element uniquely. -/
theorem halfLineEval_injective : Function.Injective halfLineEval := fun u v h ↦
  ext_value (Lp.ext ((value_ae_eq_halfLineEval u).trans (h ▸ (value_ae_eq_halfLineEval v).symm)))

@[simp, grind =] theorem halfLineEval_zero (x : ℝ) : halfLineEval 0 x = 0 := by
  simp only [halfLineEval, map_zero, FunLike.coe_zero, Pi.zero_apply, dite_eq_ite, ite_self]

@[simp, grind =] theorem halfLineEval_add (u v : W1p volume halfLineOpens 2) (x : ℝ) :
    halfLineEval (u + v) x = halfLineEval u x + halfLineEval v x := by
  simp only [halfLineEval, map_add, add_apply]; split_ifs <;> simp

@[simp, grind =] theorem halfLineEval_neg (u : W1p volume halfLineOpens 2) (x : ℝ) :
    halfLineEval (-u) x = -halfLineEval u x := by
  simp only [halfLineEval, map_neg, neg_apply]; split_ifs <;> simp

@[simp, grind =] theorem halfLineEval_sub (u v : W1p volume halfLineOpens 2) (x : ℝ) :
    halfLineEval (u - v) x = halfLineEval u x - halfLineEval v x := by
  rw [sub_eq_add_neg, halfLineEval_add, halfLineEval_neg, sub_eq_add_neg]

@[simp, grind =] theorem halfLineEval_smul (c : ℝ) (u : W1p volume halfLineOpens 2) (x : ℝ) :
    halfLineEval (c • u) x = c * halfLineEval u x := by
  simp only [halfLineEval, map_smul, smul_apply, smul_eq_mul]; split_ifs <;> simp

@[simp, grind =] theorem halfLineEval_posPart (u : W1p volume halfLineOpens 2) (x : ℝ) :
    halfLineEval (posPart ENNReal.ofNat_ne_top u) x = max (halfLineEval u x) 0 := by
  by_cases hx : 0 ≤ x
  · refine halfLineEval_eq_of_continuousOn_ae_eq _
      ((continuousOn_halfLineEval u).sup continuousOn_const) ?_ hx
    filter_upwards [value_posPart ENNReal.ofNat_ne_top u ▸ Lp.coeFn_posPart (value u),
      value_ae_eq_halfLineEval u] with t ht hvt; rw [ht, hvt]
  · simp [not_le.mp hx]

@[simp, grind =] theorem halfLineEval_negPart (u : W1p volume halfLineOpens 2) (x : ℝ) :
    halfLineEval (negPart ENNReal.ofNat_ne_top u) x = max (-halfLineEval u x) 0 := by
  rw [negPart_def, halfLineEval_posPart, halfLineEval_neg]

@[simp, grind =] theorem halfLineEval_abs (u : W1p volume halfLineOpens 2) (x : ℝ) :
    halfLineEval (abs ENNReal.ofNat_ne_top u) x = |halfLineEval u x| := by
  rw [abs_def, halfLineEval_add, halfLineEval_posPart, halfLineEval_negPart]
  rcases le_total 0 (halfLineEval u x) with h | h
  · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), add_zero, abs_of_nonneg h]
  · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_add, abs_of_nonpos h]

@[simp, grind =] theorem halfLineEval_clamp {a b : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b)
    (u : W1p volume halfLineOpens 2) (x : ℝ) :
    halfLineEval (clamp ENNReal.ofNat_ne_top ha hb u) x = min (max (halfLineEval u x) a) b := by
  by_cases hx : 0 ≤ x
  · refine halfLineEval_eq_of_continuousOn_ae_eq _
      (((continuousOn_halfLineEval u).sup continuousOn_const).inf continuousOn_const) ?_ hx
    filter_upwards [value_clamp_ae ENNReal.ofNat_ne_top ha hb u,
      value_ae_eq_halfLineEval u] with t ht hvt; rw [ht, hvt]
  · simp [not_le.mp hx, max_eq_left ha, min_eq_left hb]

/-- **Exact fundamental theorem of calculus on `[0, ∞)`** for `u ∈ H¹(0, ∞)`:
`halfLineEval u b - halfLineEval u a = ∫ t in a..b, gradient u t` for all `a, b ≥ 0`. -/
theorem halfLineEval_sub_eq_integral_gradient (u : W1p volume halfLineOpens 2)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    halfLineEval u b - halfLineEval u a = ∫ t in a..b, (gradient u : ℝ → ℝ) t := by
  let R := max a b + 1
  have hR : 0 < R := by linarith [le_max_left a b]
  have haIcc : a ∈ Icc 0 R := ⟨ha, (le_max_left a b).trans (le_add_of_nonneg_right zero_le_one)⟩
  have hbIcc : b ∈ Icc 0 R := ⟨hb, (le_max_right a b).trans (le_add_of_nonneg_right zero_le_one)⟩
  rw [halfLineEval_eq_intervalRepresentativeL le_rfl hR u hbIcc,
    halfLineEval_eq_intervalRepresentativeL le_rfl hR u haIcc,
    ← integral_gradient_eq_intervalRepresentativeL_sub hR (restrictToIoo le_rfl u)
      ⟨a, haIcc⟩ ⟨b, hbIcc⟩]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp
    (gradient_restrictL_ae (Ioo_le_halfLineOpens (b := R) le_rfl) u)] with t ht hmem
  exact ht ((mem_uIoc.mp hmem).elim
    (fun ⟨h1, h2⟩ ↦ ⟨ha.trans_lt h1, h2.trans_lt (by linarith [le_max_right a b])⟩)
    (fun ⟨h1, h2⟩ ↦ ⟨hb.trans_lt h1, h2.trans_lt (by linarith [le_max_left a b])⟩))

/-- **Global `1/2`-Hölder continuity on `[0, ∞)`**: for every `u ∈ H¹(0, ∞)` and `a, b ≥ 0`,
`|halfLineEval u b - halfLineEval u a| ≤ √|b - a| * ‖gradient u‖`. -/
theorem abs_halfLineEval_sub_le (u : W1p volume halfLineOpens 2)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |halfLineEval u b - halfLineEval u a| ≤ Real.sqrt |b - a| * ‖gradient u‖ := by
  rw [halfLineEval_sub_eq_integral_gradient u ha hb]
  have hsub : Ι a b ⊆ Ioi 0 := fun _ ht ↦
    (mem_uIoc.mp ht).elim (fun h ↦ ha.trans_lt h.1) (fun h ↦ hb.trans_lt h.1)
  have : IsFiniteMeasure (volume.restrict (Ι a b)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_uIoc]; exact ENNReal.ofReal_lt_top⟩
  have hcs := sq_integral_mul_le_integral_sq_mul_integral_sq (memLp_const (1 : ℝ))
    (((Lp.memLp (gradient u)).mono_measure (Measure.restrict_mono hsub le_rfl)).norm)
  simp only [one_mul, one_pow, setIntegral_const, smul_eq_mul, mul_one, Measure.real,
    Real.volume_uIoc, ENNReal.toReal_ofReal (abs_nonneg _)] at hcs
  have hbound : (∫ t in Ι a b, ‖(gradient u : ℝ → ℝ) t‖) ^ 2 ≤
      (Real.sqrt |b - a| * ‖gradient u‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (abs_nonneg _)]
    refine hcs.trans (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _))
    rw [← integral_norm_gradient_sq_eq_norm_gradient_sq u]
    exact setIntegral_mono_set (integrable_norm_gradient_sq u)
      (Eventually.of_forall fun _ ↦ sq_nonneg _) (Eventually.of_forall fun _ ht ↦ hsub ht)
  refine (show |∫ t in a..b, (gradient u : ℝ → ℝ) t| ≤ ∫ t in Ι a b, ‖(gradient u : ℝ → ℝ) t‖ by
    simpa only [Real.norm_eq_abs] using
      intervalIntegral.norm_integral_le_integral_norm_uIoc (f := (gradient u : ℝ → ℝ))).trans ?_
  rwa [sq_le_sq, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _),
    abs_of_nonneg (by positivity)] at hbound

/-! ### Sharp Agmon inequality, decay at infinity, and bounded point evaluation -/

private theorem integrableOn_halfLineEval_mul_gradient (u v : W1p volume halfLineOpens 2) :
    IntegrableOn (fun t ↦ halfLineEval u t * (gradient v : ℝ → ℝ) t) (Ioi 0) volume :=
  ((Lp.memLp (value u)).ae_eq (value_ae_eq_halfLineEval u)).integrable_mul (Lp.memLp (gradient v))

private theorem integral_halfLineEval_mul_gradient_congr {a b : ℝ} (ha : 0 ≤ a) (hlt : a < b)
    (u v : W1p volume halfLineOpens 2) :
    ∫ t in a..b, halfLineEval u t * (gradient v : ℝ → ℝ) t =
      ∫ t in a..b, intervalRepresentativeL hlt (restrictToIoo (b := b) ha u)
        (projIcc a b hlt.le t) * gradient (restrictToIoo (b := b) ha v) t := by
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp
      (gradient_restrictL_ae (Ioo_le_halfLineOpens (b := b) ha) v),
    volume.ae_ne b] with t ht htb hmem
  rw [uIoc_of_le hlt.le] at hmem
  have htIoo : t ∈ Ioo a b := ⟨hmem.1, lt_of_le_of_ne hmem.2 htb⟩
  rw [projIcc_of_mem hlt.le (Ioo_subset_Icc_self htIoo),
    ← halfLineEval_eq_intervalRepresentativeL ha hlt u (Ioo_subset_Icc_self htIoo)]
  dsimp only [restrictToIoo]; rw [ht htIoo]

private theorem integral_halfLineEval_mul_gradient_Icc (u v : W1p volume halfLineOpens 2)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    ∫ t in a..b, halfLineEval u t * (gradient v : ℝ → ℝ) t =
      halfLineEval u b * halfLineEval v b - halfLineEval u a * halfLineEval v a -
        ∫ t in a..b, (gradient u : ℝ → ℝ) t * halfLineEval v t := by
  rcases hab.eq_or_lt with rfl | hlt
  · simp
  have hibp := integral_intervalRepresentativeL_mul_gradient_eq_sub hlt
    (restrictToIoo (b := b) ha u) (restrictToIoo (b := b) ha v)
  simp only [intervalTraceL_apply] at hibp
  rw [← halfLineEval_eq_intervalRepresentativeL ha hlt u (left_mem_Icc.mpr hab),
    ← halfLineEval_eq_intervalRepresentativeL ha hlt u (right_mem_Icc.mpr hab),
    ← halfLineEval_eq_intervalRepresentativeL ha hlt v (left_mem_Icc.mpr hab),
    ← halfLineEval_eq_intervalRepresentativeL ha hlt v (right_mem_Icc.mpr hab),
    ← integral_halfLineEval_mul_gradient_congr ha hlt u v] at hibp
  rwa [(intervalIntegral.integral_congr fun _ _ ↦ mul_comm _ _).trans
    ((integral_halfLineEval_mul_gradient_congr ha hlt v u).trans
      (intervalIntegral.integral_congr fun _ _ ↦ mul_comm _ _))]

/-- Exact quadratic FTC identity on `[0, ∞)`:
`(halfLineEval u b)^2 - (halfLineEval u a)^2 = 2 * ∫ t in a..b, halfLineEval u t * gradient u t`. -/
theorem halfLineEval_sq_sub_eq_two_mul_integral (u : W1p volume halfLineOpens 2)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    (halfLineEval u b) ^ 2 - (halfLineEval u a) ^ 2 =
      2 * ∫ t in a..b, halfLineEval u t * (gradient u : ℝ → ℝ) t := by
  have h := integral_halfLineEval_mul_gradient_Icc u u ha hab
  have hcomm : ∫ t in a..b, (gradient u : ℝ → ℝ) t * halfLineEval u t =
      ∫ t in a..b, halfLineEval u t * (gradient u : ℝ → ℝ) t :=
    intervalIntegral.integral_congr fun _ _ ↦ mul_comm _ _
  rw [hcomm, ← sq, ← sq] at h; linarith

/-- **Decay at infinity**: every Sobolev function `u ∈ H¹(0, ∞)` vanishes at `+∞`. -/
theorem tendsto_halfLineEval_atTop (u : W1p volume halfLineOpens 2) :
    Tendsto (halfLineEval u) atTop (𝓝 0) := by
  let L : ℝ := (halfLineEval u 0) ^ 2 +
    2 * ∫ t in Ioi (0 : ℝ), halfLineEval u t * (gradient u : ℝ → ℝ) t
  have hsq : Tendsto (fun x ↦ (halfLineEval u x) ^ 2) atTop (𝓝 L) := by
    refine (tendsto_const_nhds.add ((intervalIntegral_tendsto_integral_Ioi 0
      (integrableOn_halfLineEval_mul_gradient u u) tendsto_id).const_mul 2)).congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    dsimp only [id_eq]; linarith [halfLineEval_sq_sub_eq_two_mul_integral u le_rfl hx]
  have hL0 : L = 0 := by
    by_contra hne
    have hL_pos : 0 < L := lt_of_le_of_ne (ge_of_tendsto' hsq fun _ ↦ sq_nonneg _) (Ne.symm hne)
    obtain ⟨M, hM⟩ := eventually_atTop.mp (hsq.eventually (Ioi_mem_nhds (half_lt_self hL_pos)))
    have hconst_int : IntegrableOn (fun _ : ℝ ↦ L / 2) (Ioi (max M 0)) volume := by
      refine ((integrableOn_halfLineEval_sq u).mono_set
        (Ioi_subset_Ioi (le_max_right M 0))).mono' aestronglyMeasurable_const ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      rw [Real.norm_of_nonneg (half_pos hL_pos).le]
      exact (hM x ((le_max_left M 0).trans hx.le)).le
    have hlt := ((integrable_const_iff.mp hconst_int).resolve_left
      (half_pos hL_pos).ne').measure_univ_lt_top
    rw [Measure.restrict_apply_univ] at hlt; exact hlt.ne (by simp)
  rw [hL0] at hsq
  exact tendsto_zero_iff_norm_tendsto_zero.mpr <| by
    simpa only [Function.comp_def, Real.sqrt_sq_eq_abs, Real.sqrt_zero, ← Real.norm_eq_abs] using
      (Real.continuous_sqrt.tendsto 0).comp hsq

/-- **Sharp Agmon / Gagliardo–Nirenberg inequality on `(0, ∞)`**: for every `u ∈ H¹(0, ∞)` and
`x ≥ 0`, `(halfLineEval u x)^2 ≤ 2 ‖value u‖ ‖gradient u‖`. -/
theorem halfLineEval_sq_le (u : W1p volume halfLineOpens 2) {x : ℝ} (hx : 0 ≤ x) :
    (halfLineEval u x) ^ 2 ≤ 2 * ‖value u‖ * ‖gradient u‖ := by
  have hcs : ∫ t in Ioi (0 : ℝ), |halfLineEval u t * (gradient u : ℝ → ℝ) t| ≤
      ‖value u‖ * ‖gradient u‖ := by
    have hsq := sq_integral_mul_le_integral_sq_mul_integral_sq
      (((Lp.memLp (value u)).ae_eq (value_ae_eq_halfLineEval u)).norm)
      (Lp.memLp (gradient u)).norm
    simp only [Real.norm_eq_abs, sq_abs] at hsq
    have hg_eq : ∫ t in Ioi (0 : ℝ), (gradient u : ℝ → ℝ) t ^ 2 = ‖gradient u‖ ^ 2 := by
      simpa only [coe_halfLineOpens, Real.norm_eq_abs, sq_abs] using
        integral_norm_gradient_sq_eq_norm_gradient_sq u
    rw [integral_halfLineEval_sq_eq u, hg_eq, ← mul_pow] at hsq
    simpa only [abs_mul] using (sq_le_sq.mp hsq |> fun h ↦ by
      rwa [abs_of_nonneg (integral_nonneg fun _ ↦ by positivity),
        abs_of_nonneg (by positivity)] at h)
  refine le_of_tendsto (by
    simpa only [zero_pow two_ne_zero, sub_zero] using
      tendsto_const_nhds.sub ((tendsto_halfLineEval_atTop u).pow 2)) ?_
  filter_upwards [eventually_ge_atTop x] with b hb
  have hftc := halfLineEval_sq_sub_eq_two_mul_integral u hx hb
  have hni : |∫ t in x..b, halfLineEval u t * (gradient u : ℝ → ℝ) t| ≤
      ∫ t in Ioi (0 : ℝ), |halfLineEval u t * (gradient u : ℝ → ℝ) t| :=
    (show |∫ t in x..b, halfLineEval u t * (gradient u : ℝ → ℝ) t| ≤
        ∫ t in Ioc x b, |halfLineEval u t * (gradient u : ℝ → ℝ) t| by
      simpa only [Real.norm_eq_abs, uIoc_of_le hb] using
        intervalIntegral.norm_integral_le_integral_norm_uIoc
          (a := x) (b := b) (μ := volume)
          (f := fun t ↦ halfLineEval u t * (gradient u : ℝ → ℝ) t)).trans
      (by
        simpa only [Real.norm_eq_abs] using
          setIntegral_mono_set (integrableOn_halfLineEval_mul_gradient u u).norm
            (Eventually.of_forall fun _ ↦ norm_nonneg _)
            (Eventually.of_forall fun _ (ht : _ ∈ Ioc x b) ↦ hx.trans_lt ht.1))
  nlinarith [neg_abs_le (∫ t in x..b, halfLineEval u t * (gradient u : ℝ → ℝ) t), hni.trans hcs]

/-- **Sharp `L^∞` embedding bound on `(0, ∞)`**: for every `u ∈ H¹(0, ∞)` and `x ≥ 0`,
`|halfLineEval u x| ≤ ‖u‖` (attained by `halfLineExp` at `x = 0`). -/
theorem abs_halfLineEval_le_norm (u : W1p volume halfLineOpens 2) {x : ℝ} (hx : 0 ≤ x) :
    |halfLineEval u x| ≤ ‖u‖ := by
  have hsq : |halfLineEval u x| ^ 2 ≤ ‖u‖ ^ 2 := by
    rw [sq_abs, norm_sq_eq_norm_value_sq_add_norm_gradient_sq u]
    linarith [halfLineEval_sq_le u hx, sq_nonneg (‖value u‖ - ‖gradient u‖)]
  rwa [sq_le_sq, abs_of_nonneg (abs_nonneg _), abs_of_nonneg (norm_nonneg _)] at hsq

private lemma halfLineEval_sq_le_norm_sq (u : W1p volume halfLineOpens 2) {x : ℝ} (hx : 0 ≤ x) :
    (halfLineEval u x) ^ 2 ≤ ‖u‖ ^ 2 := by
  rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_halfLineEval_le_norm u hx) 2

/-- Uniform `L^∞` bound `|halfLineEval u x| ≤ √2 * ‖u‖` on `[0, ∞)` for `u ∈ H¹(0, ∞)`. -/
theorem abs_halfLineEval_le_sqrt_two_mul_norm (u : W1p volume halfLineOpens 2)
    {x : ℝ} (hx : 0 ≤ x) : |halfLineEval u x| ≤ Real.sqrt 2 * ‖u‖ :=
  (abs_halfLineEval_le_norm u hx).trans (le_mul_of_one_le_left (norm_nonneg _)
    (by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)))

/-- Point evaluation at `x ≥ 0` as a bounded linear functional `H¹(0, ∞) →L[ℝ] ℝ` of norm `≤ 1`. -/
@[expose] def halfLineEvalCLM (x : ℝ) (hx : 0 ≤ x) : W1p volume halfLineOpens 2 →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ halfLineEval u x
      map_add' := fun u v ↦ halfLineEval_add u v x
      map_smul' := fun c u ↦ by simp only [RingHom.id_apply, smul_eq_mul, halfLineEval_smul] }
    1 (fun u ↦ by
      simpa only [LinearMap.coe_mk, AddHom.coe_mk, Real.norm_eq_abs, one_mul] using
        abs_halfLineEval_le_norm u hx)

@[simp, grind =] theorem halfLineEvalCLM_apply (x : ℝ) (hx : 0 ≤ x)
    (u : W1p volume halfLineOpens 2) : halfLineEvalCLM x hx u = halfLineEval u x := rfl

/-- The point-evaluation functional `halfLineEvalCLM x hx` has operator norm at most `1`. -/
theorem norm_halfLineEvalCLM_le_one (x : ℝ) (hx : 0 ≤ x) : ‖halfLineEvalCLM x hx‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-! ### Constructing `H¹(0, ∞)` from FTC and gluing across a point -/

private theorem hasWeakFDerivOn_of_halfLineFTC {f g : ℝ → ℝ} (hf_cont : ContinuousOn f (Ici 0))
    (hg_lp : MemLp g 2 (volume.restrict (Ioi 0)))
    (hftc : ∀ a b, 0 ≤ a → a ≤ b → f b - f a = ∫ t in a..b, g t) :
    HasWeakFDerivOn volume halfLineOpens f (fun x ↦ innerSL ℝ (g x)) := by
  have hline : HasWeakLineDerivOn volume halfLineOpens f g 1 := by
    refine hasWeakLineDerivOn_iff_testFunction.mpr
      ⟨inferInstance, (hf_cont.mono Ioi_subset_Ici_self).locallyIntegrableOn measurableSet_Ioi,
        (Lp.locallyIntegrableOn (hg_lp.toLp g) Fact.out).congr hg_lp.coeFn_toLp, fun φ ↦ ?_⟩
    obtain ⟨M, hM⟩ := φ.hasCompactSupport.bddAbove
    let R : ℝ := max M 0 + 1
    have hweakR : HasWeakLineDerivOn volume ⟨Ioo 0 R, isOpen_Ioo⟩ f g 1 := by
      refine (((hasWeakLineDerivOn_const (μ := volume) (Ω := ⟨Ioo 0 R, isOpen_Ioo⟩) (v := 1)
          (f 0)).add (hasWeakLineDerivOn_intervalIntegral_left
            (integrableOn_Ioo_of_memLp_Ioi hg_lp le_rfl))).congr_ae ?_).congr_ae_deriv
        (EventuallyEq.of_eq (zero_add g))
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      dsimp only [Pi.add_apply]; linarith [hftc 0 t le_rfl ht.1.le]
    exact hweakR.integral_lineDeriv_smul_eq_neg_integral_smul
      ⟨φ, φ.contDiff, φ.hasCompactSupport, fun x hx ↦
        ⟨φ.tsupport_subset hx, (hM hx).trans_lt ((le_max_left M 0).trans_lt (lt_add_one _))⟩⟩
  refine hasWeakFDerivOn_iff.mpr fun v ↦ ?_
  simpa [Pi.smul_def, smul_eq_mul, real_inner_comm, mul_comm] using hline.smul_direction v

section OfHalfLineFTC

variable {f g : ℝ → ℝ} (hf_cont : ContinuousOn f (Ici 0))
  (hf_lp : MemLp f 2 (volume.restrict (Ioi 0)))
  (hg_lp : MemLp g 2 (volume.restrict (Ioi 0)))
  (hftc : ∀ a b, 0 ≤ a → a ≤ b → f b - f a = ∫ t in a..b, g t)

include hf_cont hf_lp hg_lp hftc

/-- **FTC constructor for `H¹(0, ∞)`**: given `f, g ∈ L²(0, ∞)` with `f` continuous on `[0, ∞)`
and `f b - f a = ∫ t in a..b, g t` for all `0 ≤ a ≤ b`, produce the unique `u ∈ H¹(0, ∞)` with
`halfLineEval u = f` on `[0, ∞)` and `gradient u =ᵐ g` on `(0, ∞)`. -/
def ofHalfLineFTC : W1p volume halfLineOpens 2 :=
  have hf_lp' : MemLp f 2 (volume.restrict (halfLineOpens : Set ℝ)) := hf_lp
  have hg_lp' : MemLp g 2 (volume.restrict (halfLineOpens : Set ℝ)) := hg_lp
  W1p.mk (hf_lp'.toLp f) (hg_lp'.toLp g)
    (((hasWeakFDerivOn_of_halfLineFTC hf_cont hg_lp hftc).congr_ae
      hf_lp'.coeFn_toLp.symm).congr_ae_deriv (hg_lp'.coeFn_toLp.mono fun _ hx ↦ by
        dsimp only; rw [hx]))

/-- The Sobolev value of `ofHalfLineFTC` agrees almost everywhere on `(0, ∞)` with `f`. -/
theorem value_ofHalfLineFTC_ae :
    (value (ofHalfLineFTC hf_cont hf_lp hg_lp hftc) : ℝ → ℝ) =ᵐ[volume.restrict (Ioi 0)] f := by
  have hf_lp' : MemLp f 2 (volume.restrict (halfLineOpens : Set ℝ)) := hf_lp
  rw [ofHalfLineFTC, value_mk]; exact hf_lp'.coeFn_toLp

/-- The canonical continuous representative of `ofHalfLineFTC` agrees with `f` on `[0, ∞)`. -/
theorem halfLineEval_ofHalfLineFTC {x : ℝ} (hx : 0 ≤ x) :
    halfLineEval (ofHalfLineFTC hf_cont hf_lp hg_lp hftc) x = f x :=
  halfLineEval_eq_of_continuousOn_ae_eq _ hf_cont (value_ofHalfLineFTC_ae hf_cont hf_lp hg_lp hftc)
    hx

/-- The weak gradient of `ofHalfLineFTC` agrees almost everywhere on `(0, ∞)` with `g`. -/
theorem gradient_ofHalfLineFTC_ae :
    (gradient (ofHalfLineFTC hf_cont hf_lp hg_lp hftc) : ℝ → ℝ) =ᵐ[volume.restrict (Ioi 0)] g := by
  have hg_lp' : MemLp g 2 (volume.restrict (halfLineOpens : Set ℝ)) := hg_lp
  rw [ofHalfLineFTC, gradient_mk]; exact hg_lp'.coeFn_toLp

end OfHalfLineFTC

private theorem memLp_piecewise_Ioi {x₀ : ℝ} (hx₀ : 0 < x₀) {h₁ h₂ : ℝ → ℝ}
    (h₁_lp : MemLp h₁ 2 (volume.restrict (Ioo 0 x₀)))
    (h₂_lp : MemLp h₂ 2 (volume.restrict (Ioi x₀))) :
    MemLp (fun x ↦ if x ≤ x₀ then h₁ x else h₂ x) 2 (volume.restrict (Ioi 0)) := by
  have h12 : MemLp (fun x ↦ if x ≤ x₀ then h₁ x else h₂ x) 2
      (volume.restrict (Ioo 0 x₀ ∪ Ioi x₀)) := by
    rw [Measure.restrict_union (Set.disjoint_iff.mpr fun _ ⟨a, b⟩ ↦ not_lt_of_ge a.2.le b)
      measurableSet_Ioi]
    exact (h₁_lp.ae_eq (by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx; simp [hx.2.le])).add_measure
      (h₂_lp.ae_eq (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx; simp [not_le.mpr hx]))
  have hmeas : volume.restrict (Ioi (0 : ℝ)) = volume.restrict (Ioo 0 x₀ ∪ Ioi x₀) := by
    refine Measure.restrict_congr_set (ae_eq_set.mpr ⟨?_, ?_⟩)
    · refine measure_mono_null (fun x hx ↦ ?_) (measure_singleton x₀)
      simp only [Set.mem_sdiff, mem_Ioi, mem_union, mem_Ioo, not_or, not_and, not_lt] at hx
      exact mem_singleton_iff.mpr (le_antisymm hx.2.2 (hx.2.1 hx.1))
    · refine measure_mono_null (fun x hx ↦ ?_) measure_empty
      simp only [Set.mem_sdiff, mem_union, mem_Ioo, mem_Ioi, not_lt] at hx
      rcases hx.1 with h | h <;> linarith [hx.2]
  rwa [hmeas]

section GlueAtPoint

variable {x₀ : ℝ} (hx₀ : 0 < x₀) {f₁ g₁ f₂ g₂ : ℝ → ℝ}
  (hf₁_cont : ContinuousOn f₁ (Icc 0 x₀)) (hf₂_cont : ContinuousOn f₂ (Ici x₀))
  (hmatch : f₁ x₀ = f₂ x₀)
  (hg₁_lp : MemLp g₁ 2 (volume.restrict (Ioo 0 x₀)))
  (hf₂_lp : MemLp f₂ 2 (volume.restrict (Ioi x₀)))
  (hg₂_lp : MemLp g₂ 2 (volume.restrict (Ioi x₀)))
  (hftc₁ : ∀ a b, 0 ≤ a → a ≤ b → b ≤ x₀ → f₁ b - f₁ a = ∫ t in a..b, g₁ t)
  (hftc₂ : ∀ a b, x₀ ≤ a → a ≤ b → f₂ b - f₂ a = ∫ t in a..b, g₂ t)

include hx₀ hf₁_cont hf₂_cont hmatch hg₁_lp hf₂_lp hg₂_lp hftc₁ hftc₂

/-- **Gluing across an interior point `x₀ > 0`**: glue a continuous FTC piece `(f₁, g₁)` on
`[0, x₀]` and a continuous `L²` FTC piece `(f₂, g₂)` on `[x₀, ∞)` matching at `x₀` into a single
element of `H¹(0, ∞)`. -/
def glueAtPoint : W1p volume halfLineOpens 2 :=
  let f : ℝ → ℝ := fun x ↦ if x ≤ x₀ then f₁ x else f₂ x
  let g : ℝ → ℝ := fun x ↦ if x ≤ x₀ then g₁ x else g₂ x
  have hf_cont : ContinuousOn f (Ici 0) := by
    rw [show Ici (0 : ℝ) = Icc 0 x₀ ∪ Ici x₀ from (Icc_union_Ici_eq_Ici hx₀.le).symm,
      continuousOn_union_iff_of_isClosed isClosed_Icc isClosed_Ici]
    refine ⟨hf₁_cont.congr fun _ hx ↦ by simp [f, hx.2], hf₂_cont.congr fun x hx ↦ ?_⟩
    by_cases hle : x ≤ x₀
    · simp [f, le_antisymm hle hx, hmatch]
    · simp [f, hle]
  have hf₁_lp : MemLp f₁ 2 (volume.restrict (Ioo 0 x₀)) :=
    hf₁_cont.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo
      Ioo_subset_Icc_self 2
  have hg_lp : MemLp g 2 (volume.restrict (Ioi 0)) := memLp_piecewise_Ioi hx₀ hg₁_lp hg₂_lp
  have hftc : ∀ a b, 0 ≤ a → a ≤ b → f b - f a = ∫ t in a..b, g t := by
    intro a b ha hab
    have hp1 : ∀ c d, 0 ≤ c → c ≤ d → d ≤ x₀ → ∫ t in c..d, g₁ t = ∫ t in c..d, g t :=
      fun c d _ hcd hdx ↦ intervalIntegral.integral_congr fun t ht ↦ by
        rw [uIcc_of_le hcd] at ht; simp [g, ht.2.trans hdx]
    have hp2 : ∀ c d, x₀ ≤ c → c ≤ d → ∫ t in c..d, g₂ t = ∫ t in c..d, g t :=
      fun c d hxc hcd ↦ intervalIntegral.integral_congr_ae <| by
        filter_upwards with t ht
        rw [uIoc_of_le hcd] at ht; simp [g, not_le.mpr (hxc.trans_lt ht.1)]
    rcases le_or_gt b x₀ with hbx | hxb
    · simp only [f, hbx, hab.trans hbx, ite_true]
      exact (hftc₁ a b ha hab hbx).trans (hp1 a b ha hab hbx)
    · rcases le_or_gt x₀ a with hxa | hax
      · rw [show f b = f₂ b by simp [f, not_le.mpr hxb],
          show f a = f₂ a from hxa.eq_or_lt.elim (fun h ↦ by simp [f, ← h, hmatch])
            (fun h ↦ by simp [f, not_le.mpr h])]
        exact (hftc₂ a b hxa hab).trans (hp2 a b hxa hab)
      · rw [show f b = f₂ b by simp [f, not_le.mpr hxb], show f a = f₁ a by simp [f, hax.le],
          ← intervalIntegral.integral_add_adjacent_intervals
            (intervalIntegrable_of_memLp_Ioi hg_lp ha hax.le)
            (intervalIntegrable_of_memLp_Ioi hg_lp hx₀.le hxb.le),
          ← hp1 a x₀ ha hax.le le_rfl, ← hp2 x₀ b le_rfl hxb.le,
          ← hftc₁ a x₀ ha hax.le le_rfl, ← hftc₂ x₀ b le_rfl hxb.le, hmatch]; ring
  ofHalfLineFTC hf_cont (memLp_piecewise_Ioi hx₀ hf₁_lp hf₂_lp) hg_lp hftc

/-- On `[0, x₀]`, the continuous representative of `glueAtPoint` equals `f₁`. -/
theorem halfLineEval_glueAtPoint_of_le {x : ℝ} (hx : x ∈ Icc 0 x₀) :
    halfLineEval (glueAtPoint hx₀ hf₁_cont hf₂_cont hmatch hg₁_lp hf₂_lp hg₂_lp hftc₁ hftc₂) x =
      f₁ x := by
  unfold glueAtPoint; rw [halfLineEval_ofHalfLineFTC _ _ _ _ hx.1]; simp [hx.2]

/-- On `[x₀, ∞)`, the continuous representative of `glueAtPoint` equals `f₂`. -/
theorem halfLineEval_glueAtPoint_of_ge {x : ℝ} (hx : x₀ ≤ x) :
    halfLineEval (glueAtPoint hx₀ hf₁_cont hf₂_cont hmatch hg₁_lp hf₂_lp hg₂_lp hftc₁ hftc₂) x =
      f₂ x := by
  unfold glueAtPoint; rw [halfLineEval_ofHalfLineFTC _ _ _ _ (hx₀.le.trans hx)]
  rcases hx.eq_or_lt with rfl | hlt
  · simp [hmatch]
  · simp [not_le.mpr hlt]

private theorem gradient_glueAtPoint_ae :
    (gradient (glueAtPoint hx₀ hf₁_cont hf₂_cont hmatch hg₁_lp hf₂_lp hg₂_lp hftc₁ hftc₂) :
      ℝ → ℝ) =ᵐ[volume.restrict (Ioi 0)] fun x ↦ if x ≤ x₀ then g₁ x else g₂ x := by
  unfold glueAtPoint; exact gradient_ofHalfLineFTC_ae _ _ _ _

/-- On `(0, x₀)`, the weak gradient of `glueAtPoint` agrees almost everywhere with `g₁`. -/
theorem gradient_glueAtPoint_Ioo_ae :
    (gradient (glueAtPoint hx₀ hf₁_cont hf₂_cont hmatch hg₁_lp hf₂_lp hg₂_lp hftc₁ hftc₂) :
      ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 x₀)] g₁ := by
  filter_upwards [ae_restrict_of_ae_restrict_of_subset (fun _ ht ↦ ht.1)
      (gradient_glueAtPoint_ae hx₀ hf₁_cont hf₂_cont hmatch hg₁_lp hf₂_lp hg₂_lp hftc₁ hftc₂),
    ae_restrict_mem measurableSet_Ioo] with x hx hmem
  simpa [hmem.2.le] using hx

/-- On `(x₀, ∞)`, the weak gradient of `glueAtPoint` agrees almost everywhere with `g₂`. -/
theorem gradient_glueAtPoint_Ioi_ae :
    (gradient (glueAtPoint hx₀ hf₁_cont hf₂_cont hmatch hg₁_lp hf₂_lp hg₂_lp hftc₁ hftc₂) :
      ℝ → ℝ) =ᵐ[volume.restrict (Ioi x₀)] g₂ := by
  filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioi_subset_Ioi hx₀.le)
      (gradient_glueAtPoint_ae hx₀ hf₁_cont hf₂_cont hmatch hg₁_lp hf₂_lp hg₂_lp hftc₁ hftc₂),
    ae_restrict_mem measurableSet_Ioi] with x hx hmem
  simpa [not_le.mpr hmem] using hx

end GlueAtPoint

/-! ### Explicit exponential witness `exp (-x)` -/

private lemma exp_neg_sq :
    (fun x : ℝ ↦ (Real.exp (-x)) ^ 2) = fun x : ℝ ↦ Real.exp (-2 * x) := by
  ext x; rw [sq, ← Real.exp_add]; ring_nf

private theorem memLp_exp_neg_Ioi :
    MemLp (fun x : ℝ ↦ Real.exp (-x)) 2 (volume.restrict (Ioi 0)) := by
  rw [memLp_two_iff_integrable_sq (by fun_prop), exp_neg_sq]
  exact integrableOn_exp_mul_Ioi (by norm_num : (-2 : ℝ) < 0) 0

/-- The explicit unit-norm Sobolev witness `x ↦ exp (-x)` in `H¹(0, ∞)`. It attains the sharp
embedding constant `|u(0)| = ‖u‖ = 1` and exhibits nontrivial right-hand trace at `0⁺`. -/
def halfLineExp : W1p volume halfLineOpens 2 :=
  ofHalfLineFTC (f := fun x ↦ Real.exp (-x)) (g := fun x ↦ -Real.exp (-x))
    (by fun_prop) memLp_exp_neg_Ioi memLp_exp_neg_Ioi.neg fun a b _ _ ↦
      (intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun x : ℝ ↦ Real.exp (-x)) (f' := fun x : ℝ ↦ -Real.exp (-x))
        (fun x _ ↦ by simpa using (hasDerivAt_neg x).exp)
        (Continuous.intervalIntegrable (by fun_prop) a b)).symm

/-- For every `x ≥ 0`, `halfLineEval halfLineExp x = Real.exp (-x)`. -/
theorem halfLineEval_halfLineExp {x : ℝ} (hx : 0 ≤ x) :
    halfLineEval halfLineExp x = Real.exp (-x) := halfLineEval_ofHalfLineFTC _ _ _ _ hx

@[simp, grind =] theorem halfLineEval_halfLineExp_zero : halfLineEval halfLineExp 0 = 1 := by
  rw [halfLineEval_halfLineExp le_rfl, neg_zero, Real.exp_zero]

/-- The weak gradient of `halfLineExp` is `-exp (-x)` almost everywhere on `(0, ∞)`. -/
theorem gradient_halfLineExp_ae :
    (gradient halfLineExp : ℝ → ℝ) =ᵐ[volume.restrict (Ioi 0)] fun x ↦ -Real.exp (-x) :=
  gradient_ofHalfLineFTC_ae _ _ _ _

/-- The `H¹(0, ∞)` norm of `halfLineExp` equals `1`. -/
theorem norm_halfLineExp : ‖halfLineExp‖ = 1 := by
  have hint : ∫ x in Ioi (0 : ℝ), (Real.exp (-x)) ^ 2 = 1 / 2 := by
    rw [exp_neg_sq, integral_exp_mul_Ioi (by norm_num : (-2 : ℝ) < 0) 0]; norm_num
  have hval : ‖value halfLineExp‖ ^ 2 = 1 / 2 := by
    have hv : (value halfLineExp : ℝ → ℝ) =ᵐ[volume.restrict (Ioi 0)] fun x ↦ Real.exp (-x) :=
      value_ofHalfLineFTC_ae _ _ _ _
    rw [← integral_value_sq_eq_norm_value_sq halfLineExp]
    exact (MeasureTheory.integral_congr_ae (hv.mono fun _ hx ↦ by rw [hx])).trans hint
  have hgrad : ‖gradient halfLineExp‖ ^ 2 = 1 / 2 := by
    rw [← integral_norm_gradient_sq_eq_norm_gradient_sq halfLineExp]
    exact (MeasureTheory.integral_congr_ae (gradient_halfLineExp_ae.mono fun _ hx ↦ by
      rw [hx, norm_neg, Real.norm_eq_abs, sq_abs])).trans hint
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp <| by
    rw [norm_sq_eq_norm_value_sq_add_norm_gradient_sq, hval, hgrad]; norm_num

/-- `halfLineExp` is nonzero, witnessing nontriviality of `H¹(0, ∞)`. -/
theorem halfLineExp_ne_zero : halfLineExp ≠ 0 := fun h ↦ by
  have := congrArg (fun u ↦ halfLineEval u 0) h; simp at this

/-- As `x → 0⁺`, `halfLineEval halfLineExp x → 1` (so general `u ∈ H¹(0, ∞)` need not vanish at
`0⁺`). -/
theorem tendsto_halfLineEval_halfLineExp_nhdsGT_zero :
    Tendsto (halfLineEval halfLineExp) (𝓝[>] 0) (𝓝 1) := by
  refine (show Tendsto (fun x : ℝ ↦ Real.exp (-x)) (𝓝[>] 0) (𝓝 1) by
    simpa only [neg_zero, Real.exp_zero] using
      (show ContinuousAt (fun x : ℝ ↦ Real.exp (-x)) 0 by fun_prop).tendsto.mono_left
        nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact (halfLineEval_halfLineExp (mem_Ioi.mp hx).le).symm

/-! ### Banach algebra product, cube, and `L⁴` integrability -/

private lemma memLp_halfLineEval_mul {g : ℝ → ℝ} (u : W1p volume halfLineOpens 2)
    (hg : MemLp g 2 (volume.restrict (Ioi 0))) :
    MemLp (fun x ↦ halfLineEval u x * g x) 2 (volume.restrict (Ioi 0)) := by
  refine (hg.const_mul ‖u‖).of_le ((((continuousOn_halfLineEval u).mono
    Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi).mul hg.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx0
  simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (norm_nonneg u)]
  exact mul_le_mul_of_nonneg_right (abs_halfLineEval_le_norm u (mem_Ioi.mp hx0).le) (abs_nonneg _)

/-- Pointwise multiplication in `H¹(0, ∞)`, satisfying the weak Leibniz rule. -/
def halfLineMul (u v : W1p volume halfLineOpens 2) : W1p volume halfLineOpens 2 :=
  have hg1 : MemLp (fun x ↦ (gradient u : ℝ → ℝ) x * halfLineEval v x) 2
      (volume.restrict (Ioi 0)) :=
    (memLp_halfLineEval_mul v (Lp.memLp (gradient u))).ae_eq
      (Eventually.of_forall fun _ ↦ mul_comm _ _)
  have hg2 : MemLp (fun x ↦ halfLineEval u x * (gradient v : ℝ → ℝ) x) 2
      (volume.restrict (Ioi 0)) := memLp_halfLineEval_mul u (Lp.memLp (gradient v))
  ofHalfLineFTC ((continuousOn_halfLineEval u).mul (continuousOn_halfLineEval v))
    (memLp_halfLineEval_mul u ((Lp.memLp (value v)).ae_eq (value_ae_eq_halfLineEval v)))
    (hg1.add hg2) fun a b ha hab ↦ by
      dsimp only [Pi.mul_apply, Pi.add_apply]
      rw [intervalIntegral.integral_add (intervalIntegrable_of_memLp_Ioi hg1 ha hab)
        (intervalIntegrable_of_memLp_Ioi hg2 ha hab)]
      linarith [integral_halfLineEval_mul_gradient_Icc u v ha hab]

@[simp, grind =] theorem halfLineEval_halfLineMul (u v : W1p volume halfLineOpens 2) (x : ℝ) :
    halfLineEval (halfLineMul u v) x = halfLineEval u x * halfLineEval v x := by
  by_cases hx : 0 ≤ x
  · unfold halfLineMul; exact halfLineEval_ofHalfLineFTC _ _ _ _ hx
  · simp [not_le.mp hx]

/-- Weak Leibniz rule for `halfLineMul`:
`gradient (halfLineMul u v) =ᵐ gradient u * halfLineEval v + halfLineEval u * gradient v`. -/
theorem gradient_halfLineMul_ae (u v : W1p volume halfLineOpens 2) :
    (gradient (halfLineMul u v) : ℝ → ℝ) =ᵐ[volume.restrict (Ioi 0)]
      fun x ↦ (gradient u : ℝ → ℝ) x * halfLineEval v x +
        halfLineEval u x * (gradient v : ℝ → ℝ) x := by
  unfold halfLineMul; exact gradient_ofHalfLineFTC_ae _ _ _ _

/-- **Banach algebra norm bound**: `‖halfLineMul u v‖ ≤ 2 ‖u‖ ‖v‖` for all `u, v ∈ H¹(0, ∞)`. -/
theorem norm_halfLineMul_le (u v : W1p volume halfLineOpens 2) :
    ‖halfLineMul u v‖ ≤ 2 * ‖u‖ * ‖v‖ := by
  have hval_le : ‖value (halfLineMul u v)‖ ^ 2 ≤ ‖u‖ ^ 2 * ‖value v‖ ^ 2 := by
    rw [← integral_value_sq_eq_norm_value_sq, ← integral_value_sq_eq_norm_value_sq,
      ← MeasureTheory.integral_const_mul]
    refine integral_mono_ae (integrableOn_value_sq _) ((integrableOn_value_sq v).const_mul _) ?_
    filter_upwards [value_ae_eq_halfLineEval (halfLineMul u v), value_ae_eq_halfLineEval v,
      ae_restrict_mem measurableSet_Ioi] with x hmul hv hx0
    rw [hmul, halfLineEval_halfLineMul, hv, mul_pow]
    exact mul_le_mul_of_nonneg_right (halfLineEval_sq_le_norm_sq u (mem_Ioi.mp hx0).le)
      (sq_nonneg _)
  have hgrad_le : ‖gradient (halfLineMul u v)‖ ^ 2 ≤
      2 * ‖v‖ ^ 2 * ‖gradient u‖ ^ 2 + 2 * ‖u‖ ^ 2 * ‖gradient v‖ ^ 2 := by
    rw [← integral_norm_gradient_sq_eq_norm_gradient_sq,
      ← integral_norm_gradient_sq_eq_norm_gradient_sq u,
      ← integral_norm_gradient_sq_eq_norm_gradient_sq v,
      ← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_const_mul,
      ← integral_add ((integrable_norm_gradient_sq u).const_mul _)
        ((integrable_norm_gradient_sq v).const_mul _)]
    refine integral_mono_ae (integrable_norm_gradient_sq _)
      (((integrable_norm_gradient_sq u).const_mul _).add
        ((integrable_norm_gradient_sq v).const_mul _)) ?_
    filter_upwards [gradient_halfLineMul_ae u v, ae_restrict_mem measurableSet_Ioi] with x hg hx0
    rw [hg]; simp only [Real.norm_eq_abs, sq_abs]
    nlinarith [halfLineEval_sq_le_norm_sq u (mem_Ioi.mp hx0).le,
      halfLineEval_sq_le_norm_sq v (mem_Ioi.mp hx0).le,
      sq_nonneg ((gradient u : ℝ → ℝ) x * halfLineEval v x -
        halfLineEval u x * (gradient v : ℝ → ℝ) x),
      sq_nonneg ((gradient u : ℝ → ℝ) x), sq_nonneg ((gradient v : ℝ → ℝ) x)]
  have hsq : ‖halfLineMul u v‖ ^ 2 ≤ (2 * ‖u‖ * ‖v‖) ^ 2 := by
    rw [norm_sq_eq_norm_value_sq_add_norm_gradient_sq]
    nlinarith [norm_sq_eq_norm_value_sq_add_norm_gradient_sq u,
      norm_sq_eq_norm_value_sq_add_norm_gradient_sq v,
      sq_nonneg ‖u‖, sq_nonneg ‖v‖, sq_nonneg ‖value u‖, sq_nonneg ‖value v‖,
      sq_nonneg ‖gradient u‖, sq_nonneg ‖gradient v‖]
  rwa [sq_le_sq, abs_of_nonneg (norm_nonneg _), abs_of_nonneg (by positivity)] at hsq

/-- Companion Banach algebra bound `‖halfLineMul u v‖ ≤ √5 * ‖u‖ * ‖v‖`. -/
theorem norm_halfLineMul_le_sqrt_five (u v : W1p volume halfLineOpens 2) :
    ‖halfLineMul u v‖ ≤ Real.sqrt 5 * ‖u‖ * ‖v‖ := by
  have h2 : (2 : ℝ) ≤ Real.sqrt 5 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]; exact Real.sqrt_le_sqrt (by norm_num)
  nlinarith [norm_halfLineMul_le u v, mul_nonneg (norm_nonneg u) (norm_nonneg v)]

/-- Pointwise cubing `u ↦ u³` in `H¹(0, ∞)`. -/
@[expose] def halfLineCube (u : W1p volume halfLineOpens 2) : W1p volume halfLineOpens 2 :=
  halfLineMul u (halfLineMul u u)

/-- Definitional expansion of `TauCeti.W1p.halfLineCube`. -/
theorem halfLineCube_def (u : W1p volume halfLineOpens 2) :
    halfLineCube u = halfLineMul u (halfLineMul u u) := rfl

@[simp, grind =] theorem halfLineEval_halfLineCube (u : W1p volume halfLineOpens 2) (x : ℝ) :
    halfLineEval (halfLineCube u) x = (halfLineEval u x) ^ 3 := by
  rw [halfLineCube_def, halfLineEval_halfLineMul, halfLineEval_halfLineMul]; ring

/-- Weak gradient of `halfLineCube u`: `3 * (halfLineEval u)^2 * gradient u` a.e. on `(0, ∞)`. -/
theorem gradient_halfLineCube_ae (u : W1p volume halfLineOpens 2) :
    (gradient (halfLineCube u) : ℝ → ℝ) =ᵐ[volume.restrict (Ioi 0)]
      fun x ↦ 3 * (halfLineEval u x) ^ 2 * (gradient u : ℝ → ℝ) x := by
  rw [halfLineCube_def]
  filter_upwards [gradient_halfLineMul_ae u (halfLineMul u u),
    gradient_halfLineMul_ae u u] with x h1 h2
  rw [h1, h2, halfLineEval_halfLineMul]; ring

/-- Every `u ∈ H¹(0, ∞)` belongs to `L⁴(0, ∞)`: `(halfLineEval u) ^ 4` is integrable on `(0, ∞)`. -/
theorem integrableOn_halfLineEval_pow_four (u : W1p volume halfLineOpens 2) :
    IntegrableOn (fun x ↦ (halfLineEval u x) ^ 4) (Ioi 0) volume := by
  refine ((integrableOn_halfLineEval_sq u).const_mul (‖u‖ ^ 2)).mono'
    ((((continuousOn_halfLineEval u).pow 4).mono Ioi_subset_Ici_self).aestronglyMeasurable
      measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx0
  rw [Real.norm_of_nonneg (by positivity),
    show (halfLineEval u x) ^ 4 = (halfLineEval u x) ^ 2 * (halfLineEval u x) ^ 2 by ring]
  exact mul_le_mul_of_nonneg_right (halfLineEval_sq_le_norm_sq u (mem_Ioi.mp hx0).le) (sq_nonneg _)

/-- **One-dimensional Gagliardo–Nirenberg `L⁴` bound on `(0, ∞)`**:
`∫ x in Ioi 0, (halfLineEval u x)^4 ≤ 2 ‖value u‖^3 ‖gradient u‖`. -/
theorem integral_halfLineEval_pow_four_le (u : W1p volume halfLineOpens 2) :
    ∫ x in Ioi (0 : ℝ), (halfLineEval u x) ^ 4 ≤ 2 * ‖value u‖ ^ 3 * ‖gradient u‖ := by
  calc ∫ x in Ioi (0 : ℝ), (halfLineEval u x) ^ 4
      ≤ ∫ x in Ioi (0 : ℝ), (2 * ‖value u‖ * ‖gradient u‖) * (halfLineEval u x) ^ 2 := by
        refine integral_mono_ae (integrableOn_halfLineEval_pow_four u)
          ((integrableOn_halfLineEval_sq u).const_mul _) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx0
        rw [show (halfLineEval u x) ^ 4 = (halfLineEval u x) ^ 2 * (halfLineEval u x) ^ 2 by ring]
        exact mul_le_mul_of_nonneg_right (halfLineEval_sq_le u (mem_Ioi.mp hx0).le) (sq_nonneg _)
    _ = (2 * ‖value u‖ * ‖gradient u‖) * ∫ x in Ioi (0 : ℝ), (halfLineEval u x) ^ 2 :=
        MeasureTheory.integral_const_mul _ _
    _ = 2 * ‖value u‖ ^ 3 * ‖gradient u‖ := by rw [integral_halfLineEval_sq_eq u]; ring

/-! ### Weak convergence, local uniform & `L²(0, a)` convergence, and weak l.s.c. -/

section WeakConvergence

variable {u : ℕ → W1p volume halfLineOpens 2} {u₀ : W1p volume halfLineOpens 2}
  (hu : Tendsto (fun n ↦ toWeakSpace ℝ (W1p volume halfLineOpens 2) (u n)) atTop
    (𝓝 (toWeakSpace ℝ (W1p volume halfLineOpens 2) u₀)))

include hu

/-- Weak convergence in `H¹(0, ∞)` implies pointwise convergence of `halfLineEval` on `[0, ∞)`. -/
theorem tendsto_halfLineEval_of_tendsto_toWeakSpace {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun n ↦ halfLineEval (u n) x) atTop (𝓝 (halfLineEval u₀ x)) :=
  tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hu (halfLineEvalCLM x hx)

/-- **Local uniform convergence from weak convergence**: if `uₙ ⇀ u₀` weakly in `H¹(0, ∞)`, then
`halfLineEval (u n)` converges uniformly to `halfLineEval u₀` on `[0, a]` for every `a : ℝ`. -/
theorem tendstoUniformlyOn_halfLineEval_of_tendsto_toWeakSpace (a : ℝ) :
    TendstoUniformlyOn (fun n ↦ halfLineEval (u n)) (halfLineEval u₀) atTop (Icc 0 a) := by
  obtain ⟨C₀, hC₀⟩ := isBounded_iff_forall_norm_le.mp (hu.isBounded_range_of_toWeakSpace (𝕜 := ℝ))
  let C : ℝ := max C₀ ‖u₀‖ + 1
  have hC_pos : 0 < C := by positivity
  have hnorm_sub (n : ℕ) : ‖gradient (u n - u₀)‖ ≤ 2 * C := by
    have := (norm_gradient_le (u n - u₀)).trans (norm_sub_le (u n) u₀)
    have hn := hC₀ _ (mem_range_self n)
    dsimp only [C]; linarith [le_max_left C₀ ‖u₀‖, le_max_right C₀ ‖u₀‖]
  rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
  let δ : ℝ := (ε / (4 * C)) ^ 2
  obtain ⟨s, hs_sub, hs_cov⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := a)).elim_nhds_subcover
    (fun y ↦ ball y δ) (fun y _ ↦ ball_mem_nhds y (by positivity))
  have hfin : ∀ᶠ n in atTop, ∀ y ∈ s, |halfLineEval (u n) y - halfLineEval u₀ y| < ε / 2 := by
    rw [Finset.eventually_all]; intro y hy
    filter_upwards [(tendsto_halfLineEval_of_tendsto_toWeakSpace hu (hs_sub y hy).1).eventually
      (Metric.ball_mem_nhds _ (half_pos hε))] with n hn
    simpa only [mem_ball, Real.dist_eq] using hn
  filter_upwards [hfin] with n hn x hx
  obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp (hs_cov hx)
  have hxy_abs : |x - y| < δ := by simpa only [mem_ball, Real.dist_eq] using hxy
  have hosc : |halfLineEval (u n - u₀) x - halfLineEval (u n - u₀) y| < ε / 2 :=
    calc |halfLineEval (u n - u₀) x - halfLineEval (u n - u₀) y|
        ≤ Real.sqrt |x - y| * ‖gradient (u n - u₀)‖ :=
          abs_halfLineEval_sub_le (u n - u₀) (hs_sub y hy).1 hx.1
      _ ≤ Real.sqrt |x - y| * (2 * C) :=
          mul_le_mul_of_nonneg_left (hnorm_sub n) (Real.sqrt_nonneg _)
      _ < Real.sqrt δ * (2 * C) := by gcongr
      _ = ε / 2 := by dsimp only [δ]; rw [Real.sqrt_sq (by positivity)]; field_simp; ring
  rw [Real.dist_eq, show halfLineEval u₀ x - halfLineEval (u n) x =
      -(halfLineEval (u n - u₀) x - halfLineEval (u n - u₀) y) -
        (halfLineEval (u n) y - halfLineEval u₀ y) by simp only [halfLineEval_sub]; ring]
  have habs := abs_sub (-(halfLineEval (u n - u₀) x - halfLineEval (u n - u₀) y))
    (halfLineEval (u n) y - halfLineEval u₀ y)
  rw [_root_.abs_neg] at habs; linarith [hn y hy]

/-- **Local `L²(0, a)` convergence from weak convergence**: if `uₙ ⇀ u₀` weakly in `H¹(0, ∞)`,
then `∫ x in Ioo 0 a, (halfLineEval (u n) x - halfLineEval u₀ x)^2 → 0` for every `a : ℝ`. -/
theorem tendsto_integral_sq_sub_of_tendsto_toWeakSpace (a : ℝ) :
    Tendsto (fun n ↦ ∫ x in Ioo 0 a, (halfLineEval (u n) x - halfLineEval u₀ x) ^ 2) atTop
      (𝓝 0) := by
  rcases le_or_gt a 0 with ha | ha
  · simp [Ioo_eq_empty_of_le ha]
  rw [Metric.tendsto_atTop]; intro ε hε
  let η : ℝ := Real.sqrt (ε / (2 * a))
  obtain ⟨N, hN⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp
    (tendstoUniformlyOn_halfLineEval_of_tendsto_toWeakSpace hu a) η (Real.sqrt_pos.mpr
      (by positivity)))
  refine ⟨N, fun n hn ↦ ?_⟩
  have hle : ∫ x in Ioo 0 a, (halfLineEval (u n) x - halfLineEval u₀ x) ^ 2 ≤
      ∫ _ in Ioo 0 a, η ^ 2 :=
    setIntegral_mono_on (((((continuousOn_halfLineEval (u n)).sub
        (continuousOn_halfLineEval u₀)).pow 2).mono (fun _ (hx : _ ∈ Icc 0 a) ↦ hx.1))
      |>.integrableOn_compact isCompact_Icc |>.mono_set Ioo_subset_Icc_self)
      (integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top))
      measurableSet_Ioo fun x hx ↦ by
        have hlt := hN n hn x (Ioo_subset_Icc_self hx)
        rw [Real.dist_eq, abs_sub_comm] at hlt
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hlt.le 2
  have hr : ∫ _ in Ioo 0 a, η ^ 2 = ε / 2 := by
    rw [setIntegral_const, Measure.real, Real.volume_Ioo, sub_zero,
      ENNReal.toReal_ofReal ha.le, smul_eq_mul, Real.sq_sqrt (by positivity)]; field_simp
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]; linarith

private theorem norm_map_sq_le_liminf_of_tendsto_toWeakSpace
    (T : W1p volume halfLineOpens 2 →L[ℝ] Lp ℝ 2 (volume.restrict (halfLineOpens : Set ℝ))) :
    ‖T u₀‖ ^ 2 ≤ Filter.liminf (fun n ↦ ‖T (u n)‖ ^ 2) atTop := by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp (hu.isBounded_range_of_toWeakSpace (𝕜 := ℝ))
  have hinner : Tendsto (fun n ↦ ⟪T u₀, T (u n)⟫_ℝ) atTop (𝓝 (‖T u₀‖ ^ 2)) := by
    simpa only [ContinuousLinearMap.comp_apply, innerSL_apply_apply, real_inner_self_eq_norm_sq]
      using tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hu ((innerSL ℝ (T u₀)).comp T)
  have hlhs : Tendsto (fun n ↦ 2 * ⟪T u₀, T (u n)⟫_ℝ - ‖T u₀‖ ^ 2) atTop (𝓝 (‖T u₀‖ ^ 2)) := by
    convert (hinner.const_mul 2).sub_const (‖T u₀‖ ^ 2) using 1; congr 1; ring
  have hbdd : IsBoundedUnder (· ≤ ·) atTop (fun n ↦ ‖T (u n)‖ ^ 2) :=
    ⟨(‖T‖ * max C 0) ^ 2, eventually_map.mpr (Eventually.of_forall fun n ↦
      pow_le_pow_left₀ (norm_nonneg _) ((T.le_opNorm (u n)).trans (mul_le_mul_of_nonneg_left
        ((hC _ (mem_range_self n)).trans (le_max_left C 0)) (norm_nonneg T))) 2)⟩
  rw [← hlhs.liminf_eq]
  refine liminf_le_liminf (Eventually.of_forall fun n ↦ ?_) hlhs.isBoundedUnder_ge
    hbdd.isCoboundedUnder_ge
  have hsq := norm_sub_sq_real (T (u n)) (T u₀)
  rw [real_inner_comm] at hsq; linarith [sq_nonneg ‖T (u n) - T u₀‖]

/-- **Weak lower semicontinuity of the Dirichlet energy** on `H¹(0, ∞)`: if `uₙ ⇀ u₀` weakly, then
`‖gradient u₀‖^2 ≤ liminf ‖gradient (u n)‖^2`. -/
theorem norm_gradient_sq_le_liminf_of_tendsto_toWeakSpace :
    ‖gradient u₀‖ ^ 2 ≤ Filter.liminf (fun n ↦ ‖gradient (u n)‖ ^ 2) atTop :=
  norm_map_sq_le_liminf_of_tendsto_toWeakSpace hu gradient

/-- **Weak lower semicontinuity of the `L²` norm** on `H¹(0, ∞)`: if `uₙ ⇀ u₀` weakly, then
`‖value u₀‖^2 ≤ liminf ‖value (u n)‖^2`. -/
theorem norm_value_sq_le_liminf_of_tendsto_toWeakSpace :
    ‖value u₀‖ ^ 2 ≤ Filter.liminf (fun n ↦ ‖value (u n)‖ ^ 2) atTop :=
  norm_map_sq_le_liminf_of_tendsto_toWeakSpace hu value

/-- If `uₙ ⇀ u₀` weakly in `H¹(0, ∞)` and `‖gradient (u n)‖^2 → L`, then `‖gradient u₀‖^2 ≤ L`. -/
theorem norm_gradient_sq_le_of_tendsto_toWeakSpace_of_tendsto {L : ℝ}
    (hL : Tendsto (fun n ↦ ‖gradient (u n)‖ ^ 2) atTop (𝓝 L)) : ‖gradient u₀‖ ^ 2 ≤ L :=
  (norm_gradient_sq_le_liminf_of_tendsto_toWeakSpace hu).trans_eq hL.liminf_eq

/-- If `uₙ ⇀ u₀` weakly in `H¹(0, ∞)` and `‖value (u n)‖^2 → L`, then `‖value u₀‖^2 ≤ L`. -/
theorem norm_value_sq_le_of_tendsto_toWeakSpace_of_tendsto {L : ℝ}
    (hL : Tendsto (fun n ↦ ‖value (u n)‖ ^ 2) atTop (𝓝 L)) : ‖value u₀‖ ^ 2 ≤ L :=
  (norm_value_sq_le_liminf_of_tendsto_toWeakSpace hu).trans_eq hL.liminf_eq

end WeakConvergence

/-! ### Half-line integration by parts -/

/-- **Half-line integration by parts in `H¹(0, ∞)`**: for every `u, φ ∈ H¹(0, ∞)`,
`∫_{Ioi 0} u φ' = -u(0) φ(0) - ∫_{Ioi 0} u' φ`. -/
theorem integral_halfLineEval_mul_gradient (u φ : W1p volume halfLineOpens 2) :
    ∫ x in Ioi (0 : ℝ), halfLineEval u x * (gradient φ : ℝ → ℝ) x =
      -halfLineEval u 0 * halfLineEval φ 0 -
        ∫ x in Ioi (0 : ℝ), (gradient u : ℝ → ℝ) x * halfLineEval φ x := by
  have h1 := intervalIntegral_tendsto_integral_Ioi 0
    (integrableOn_halfLineEval_mul_gradient u φ) tendsto_id
  have h2 := intervalIntegral_tendsto_integral_Ioi 0
    ((integrableOn_halfLineEval_mul_gradient φ u).congr_fun (fun _ _ ↦ mul_comm _ _)
      measurableSet_Ioi) tendsto_id
  refine tendsto_nhds_unique (h1.congr' ?_) (by
    simpa only [mul_zero, zero_sub, neg_mul] using
      (((tendsto_halfLineEval_atTop u).mul (tendsto_halfLineEval_atTop φ)).sub_const
        (halfLineEval u 0 * halfLineEval φ 0)).sub h2)
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
  exact integral_halfLineEval_mul_gradient_Icc u φ le_rfl hR

/-- **Decay at infinity from FTC and `L²` integrability**: any continuous `w ∈ L²(0, ∞)` with
`L²(0, ∞)` FTC derivative `w'` satisfies `w(x) → 0` as `x → ∞`. -/
theorem tendsto_atTop_of_halfLineFTC {w w' : ℝ → ℝ} (hw_cont : ContinuousOn w (Ici 0))
    (hw_lp : MemLp w 2 (volume.restrict (Ioi 0))) (hw'_lp : MemLp w' 2 (volume.restrict (Ioi 0)))
    (hftc : ∀ a b, 0 ≤ a → a ≤ b → w b - w a = ∫ t in a..b, w' t) : Tendsto w atTop (𝓝 0) := by
  refine (tendsto_halfLineEval_atTop (ofHalfLineFTC hw_cont hw_lp hw'_lp hftc)).congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
  exact halfLineEval_ofHalfLineFTC hw_cont hw_lp hw'_lp hftc hx

/-- **Higher-order half-line integration by parts**: if `w, w' ∈ L²(0, ∞)` with `w` continuous on
`[0, ∞)` and `w b - w a = ∫ t in a..b, w' t` for all `0 ≤ a ≤ b` (for instance `w = v'`, `w' = v''`
for `v ∈ H²(0, ∞)`), then for every `φ ∈ H¹(0, ∞)`,
`∫_{Ioi 0} w φ' = -w(0) φ(0) - ∫_{Ioi 0} w' φ`. -/
theorem integral_mul_gradient_of_halfLineFTC {w w' : ℝ → ℝ} (hw_cont : ContinuousOn w (Ici 0))
    (hw_lp : MemLp w 2 (volume.restrict (Ioi 0))) (hw'_lp : MemLp w' 2 (volume.restrict (Ioi 0)))
    (hftc : ∀ a b, 0 ≤ a → a ≤ b → w b - w a = ∫ t in a..b, w' t)
    (φ : W1p volume halfLineOpens 2) :
    ∫ x in Ioi (0 : ℝ), w x * (gradient φ : ℝ → ℝ) x =
      -w 0 * halfLineEval φ 0 - ∫ x in Ioi (0 : ℝ), w' x * halfLineEval φ x := by
  let u := ofHalfLineFTC hw_cont hw_lp hw'_lp hftc
  have h := integral_halfLineEval_mul_gradient u φ
  have hR : ∫ x in Ioi (0 : ℝ), (gradient u : ℝ → ℝ) x * halfLineEval φ x =
      ∫ x in Ioi (0 : ℝ), w' x * halfLineEval φ x :=
    MeasureTheory.integral_congr_ae ((gradient_ofHalfLineFTC_ae hw_cont hw_lp hw'_lp hftc).mono
      fun _ hx ↦ by dsimp only [u]; rw [hx])
  rw [halfLineEval_ofHalfLineFTC hw_cont hw_lp hw'_lp hftc le_rfl,
    setIntegral_congr_fun measurableSet_Ioi (fun x hx ↦ by
      rw [halfLineEval_ofHalfLineFTC hw_cont hw_lp hw'_lp hftc (mem_Ioi.mp hx).le]), hR] at h
  exact h

end TauCeti.W1p
