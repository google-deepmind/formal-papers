/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NonlinearKineticDecoupling.SepC2.LoomisWhitney
public import PaperLib.Analysis.Sobolev.AnisotropicW1p.Basic

import PaperLib.Analysis.Sobolev.Stampacchia.Clamp
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Critical-Borderline Troisi–Ven-Tuan Anisotropic Sobolev Embedding

This module formalizes the critical-borderline Troisi–Ven-Tuan anisotropic Sobolev
embedding on arbitrary bounded open subsets $E \subseteq \mathbb{R}^N$ (`N ≥ 2`,
`∑ i, (p i)⁻¹ = 1`, `∀ i, 1 < p i`) with an explicit $q$-dependent constant `Sobolev.troisiConst`,
requiring no boundary regularity on `E`.

## Main declarations

* `Sobolev.troisiExponent`, `Sobolev.troisiExponent_def`, `Sobolev.troisiExponent_zero`,
  `Sobolev.troisiExponent_succ`: bootstrap exponent sequence `1 + k * (N / (N - 1))`.
* `Sobolev.troisiIterConst`, `Sobolev.troisiIterConst_def`, `Sobolev.troisiIterConst_zero`,
  `Sobolev.troisiIterConst_succ`, `Sobolev.troisiIterConst_pos`: recursive sequence of constants
  in the iterative `L^{R_k}` bootstrap.
* `Sobolev.troisiConst`, `Sobolev.troisiConst_def`, `Sobolev.troisiConst_pos`: explicit
  $q$-dependent embedding constant `C(N, p, q)`.
* `Sobolev.lintegral_prod_loomisProj_le_eLpNorm`: `L^{d + 1}` seminorm Loomis–Whitney inequality
  over coordinate-dropping projections `MeasureTheory.loomisProj`.
* `Sobolev.MemAnisotropicW1p0.memLp_and_eLpNorm_le`,
  `Sobolev.MemAnisotropicW1p0.memLp_value_of_critical`,
  `Sobolev.MemAnisotropicW1p0.eLpNorm_value_le`: critical-borderline Troisi–Ven-Tuan
  anisotropic Sobolev embedding `W^{1,p}_0(E) ↪ L^q(E)` for every `1 ≤ q < ∞` on any bounded open
  `E ⊆ ℝ^N` without boundary regularity.
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Convolution Distributions ENNReal NNReal Topology

namespace Sobolev

open TauCeti

/-! ### Explicit Constants in the Troisi Bootstrap -/

section TroisiConstants

/-- Bootstrap exponent sequence `R_k = 1 + k * (N / (N - 1))` for Troisi's anisotropic Sobolev
embedding. -/
@[expose] def troisiExponent (N k : ℕ) : ℝ :=
  1 + (k : ℝ) * ((N : ℝ) / ((N : ℝ) - 1))

/-- Definitional formula for `Sobolev.troisiExponent`. -/
theorem troisiExponent_def (N k : ℕ) :
    troisiExponent N k = 1 + (k : ℝ) * ((N : ℝ) / ((N : ℝ) - 1)) := rfl

/-- Initial bootstrap exponent `R_0 = 1`. -/
@[simp, grind =]
theorem troisiExponent_zero (N : ℕ) : troisiExponent N 0 = 1 := by
  simp [troisiExponent_def]

/-- Step relation `R_{k + 1} = R_k + N / (N - 1)` for `Sobolev.troisiExponent`. -/
theorem troisiExponent_succ (N k : ℕ) :
    troisiExponent N (k + 1) = troisiExponent N k + (N : ℝ) / ((N : ℝ) - 1) := by
  rw [troisiExponent_def, troisiExponent_def, Nat.cast_add, Nat.cast_one]
  ring

/-- Recursive sequence of constants `C_k(N, p)` in the iterative `L^{R_k}` bootstrap of Troisi's
anisotropic Sobolev embedding. -/
@[expose] def troisiIterConst (N : ℕ) (p : Fin N → ℝ) : ℕ → ℝ
  | 0 => 1 / 2
  | k + 1 =>
    (((∏ i : Fin N, (1 + troisiExponent N k * (1 - (p i)⁻¹)) / 2) ^
        (1 / ((N : ℝ) - 1))) *
      troisiIterConst N p k ^ troisiExponent N k) ^
      (1 / troisiExponent N (k + 1))

/-- Definitional unfolding of `Sobolev.troisiIterConst`. -/
theorem troisiIterConst_def (N : ℕ) (p : Fin N → ℝ) :
    ∀ k : ℕ, troisiIterConst N p k =
      match k with
      | 0 => 1 / 2
      | k + 1 =>
        (((∏ i : Fin N, (1 + troisiExponent N k * (1 - (p i)⁻¹)) / 2) ^
            (1 / ((N : ℝ) - 1))) *
          troisiIterConst N p k ^ troisiExponent N k) ^
          (1 / troisiExponent N (k + 1))
  | 0 => rfl
  | _ + 1 => rfl

/-- Base value `C_0(N, p) = 1 / 2` of `Sobolev.troisiIterConst`. -/
@[simp, grind =]
theorem troisiIterConst_zero (N : ℕ) (p : Fin N → ℝ) :
    troisiIterConst N p 0 = 1 / 2 := rfl

/-- Recursive step formula for `Sobolev.troisiIterConst`. -/
theorem troisiIterConst_succ (N : ℕ) (p : Fin N → ℝ) (k : ℕ) :
    troisiIterConst N p (k + 1) =
      (((∏ i : Fin N, (1 + troisiExponent N k * (1 - (p i)⁻¹)) / 2) ^
          (1 / ((N : ℝ) - 1))) *
        troisiIterConst N p k ^ troisiExponent N k) ^
        (1 / troisiExponent N (k + 1)) := rfl

/-- Explicit embedding constant `C(N, p, q) := C_{⌈q⌉₊}(N, p)` in the Troisi–Ven-Tuan
anisotropic Sobolev embedding. -/
@[expose] def troisiConst (N : ℕ) (p : Fin N → ℝ) (q : ℝ) : ℝ :=
  troisiIterConst N p ⌈q⌉₊

/-- Definitional formula for `Sobolev.troisiConst`. -/
theorem troisiConst_def (N : ℕ) (p : Fin N → ℝ) (q : ℝ) :
    troisiConst N p q = troisiIterConst N p ⌈q⌉₊ := rfl

private lemma one_le_troisiExponent {N : ℕ} (hN : 2 ≤ N) (k : ℕ) :
    1 ≤ troisiExponent N k := by
  rw [troisiExponent_def]
  have hN1 : (0 : ℝ) < (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hdiv : 0 ≤ (k : ℝ) * ((N : ℝ) / ((N : ℝ) - 1)) := by positivity
  linarith

private lemma le_troisiExponent_ceil {N : ℕ} (hN : 2 ≤ N) (q : ℝ) :
    q ≤ troisiExponent N ⌈q⌉₊ := by
  rw [troisiExponent_def]
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN1 : (0 : ℝ) < (N : ℝ) - 1 := by linarith
  have hge1 : 1 ≤ (N : ℝ) / ((N : ℝ) - 1) := (one_le_div hN1).2 (by linarith)
  calc q ≤ (⌈q⌉₊ : ℝ) := Nat.le_ceil q
    _ = (⌈q⌉₊ : ℝ) * 1 := (mul_one _).symm
    _ ≤ (⌈q⌉₊ : ℝ) * ((N : ℝ) / ((N : ℝ) - 1)) :=
        mul_le_mul_of_nonneg_left hge1 (Nat.cast_nonneg _)
    _ ≤ 1 + (⌈q⌉₊ : ℝ) * ((N : ℝ) / ((N : ℝ) - 1)) := by linarith

/-- Positivity of every iterate `Sobolev.troisiIterConst N p k` for `2 ≤ N` and `∀ i, 1 < p i`. -/
theorem troisiIterConst_pos {N : ℕ} (hN : 2 ≤ N) {p : Fin N → ℝ} (hp : ∀ i, 1 < p i) (k : ℕ) :
    0 < troisiIterConst N p k := by
  induction k with
  | zero => rw [troisiIterConst_zero]; positivity
  | succ k ih =>
    rw [troisiIterConst_succ]
    refine Real.rpow_pos_of_pos (mul_pos (Real.rpow_pos_of_pos ?_ _) (Real.rpow_pos_of_pos ih _)) _
    refine Finset.prod_pos fun i _ ↦ ?_
    have hRk : 0 < troisiExponent N k := zero_lt_one.trans_le (one_le_troisiExponent hN k)
    have hpi : 0 < 1 - (p i)⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ (hp i))
    positivity

/-- Positivity of `Sobolev.troisiConst N p q` for `2 ≤ N` and `∀ i, 1 < p i`. -/
theorem troisiConst_pos {N : ℕ} (hN : 2 ≤ N) {p : Fin N → ℝ} (hp : ∀ i, 1 < p i) (q : ℝ) :
    0 < troisiConst N p q := by
  rw [troisiConst_def]
  exact troisiIterConst_pos hN hp ⌈q⌉₊

end TroisiConstants

/-! ### Critical-Borderline Troisi–Ven-Tuan Anisotropic Sobolev Embedding -/

section TroisiEmbedding

private lemma loomisInsert_eq_add_single {d : ℕ} (i : Fin (d + 2))
    (y : EuclideanSpace ℝ (Fin (d + 1))) (s : ℝ) :
    loomisInsert i (y, s) =
      loomisInsert i (y, 0) + s • EuclideanSpace.single i (1 : ℝ) := by
  ext k
  refine Fin.succAboveCases i ?_ ?_ k
  · simp [loomisInsert_def]
  · intro j
    simp [loomisInsert_def]

private lemma quasiMeasurePreserving_loomisProj {d : ℕ} (i : Fin (d + 2)) :
    QuasiMeasurePreserving (loomisProj (d := d) i) volume volume := by
  refine ⟨(measurable_loomisProj i).aemeasurable, Measure.AbsolutelyContinuous.mk fun s hs hs0 ↦ ?_⟩
  have hmp := measurePreserving_loomisInsert (d := d) i
  have hpre : loomisInsert i ⁻¹' (loomisProj i ⁻¹' s) = s ×ˢ Set.univ := by
    ext ⟨y, t⟩; simp
  rw [Measure.map_apply (measurable_loomisProj i) hs,
    ← hmp.measure_preimage ((measurable_loomisProj i hs).nullMeasurableSet), hpre,
    Measure.prod_prod, hs0, zero_mul]

/-- **Multilinear Loomis–Whitney inequality in `ℝ^{d + 2}`** (`L^{d + 1}` seminorm form):
for Lebesgue measurable functions `g : Fin (d + 2) → EuclideanSpace ℝ (Fin (d + 1)) → ℝ`,
`∫⁻ x, ∏ i, ‖g i (loomisProj i x)‖ₑ ≤ ∏ i, eLpNorm (g i) (d + 1) volume`. -/
theorem lintegral_prod_loomisProj_le_eLpNorm {d : ℕ}
    {g : Fin (d + 2) → EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    (hg : ∀ i, AEMeasurable (g i) volume) :
    ∫⁻ x : EuclideanSpace ℝ (Fin (d + 2)),
      ∏ i : Fin (d + 2), ‖g i (loomisProj i x)‖ₑ ≤
    ∏ i : Fin (d + 2),
      eLpNorm (g i) (d + 1 : ℝ≥0∞) volume := by
  let gm : Fin (d + 2) → EuclideanSpace ℝ (Fin (d + 1)) → ℝ := fun i ↦ (hg i).mk (g i)
  let f : Fin (d + 2) → EuclideanSpace ℝ (Fin (d + 1)) → ℝ≥0∞ :=
    fun i y ↦ ‖gm i y‖ₑ ^ (d + 1 : ℝ)
  have hf_meas : ∀ i, Measurable (f i) := fun i ↦
    ((hg i).measurable_mk.eNorm).pow_const (d + 1 : ℝ)
  have hd_pos : (0 : ℝ) < (d + 1 : ℝ) := by positivity
  have hae_comp : ∀ i : Fin (d + 2),
      ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin (d + 2)))),
        ‖g i (loomisProj i x)‖ₑ = f i (loomisProj i x) ^ (1 / (d + 1 : ℝ)) := fun i ↦ by
    have hcomp := QuasiMeasurePreserving.ae_eq_comp (quasiMeasurePreserving_loomisProj i)
      (hg i).ae_eq_mk
    filter_upwards [hcomp] with x hx
    change ‖g i (loomisProj i x)‖ₑ =
      (‖gm i (loomisProj i x)‖ₑ ^ (d + 1 : ℝ)) ^ (1 / (d + 1 : ℝ))
    have hx' : g i (loomisProj i x) = gm i (loomisProj i x) := hx
    rw [hx', ← ENNReal.rpow_mul, mul_one_div_cancel hd_pos.ne', ENNReal.rpow_one]
  have hlhs : ∫⁻ x : EuclideanSpace ℝ (Fin (d + 2)),
        ∏ i : Fin (d + 2), ‖g i (loomisProj i x)‖ₑ =
      ∫⁻ x : EuclideanSpace ℝ (Fin (d + 2)),
        ∏ i : Fin (d + 2), f i (loomisProj i x) ^ (1 / (d + 1 : ℝ)) := by
    refine lintegral_congr_ae ?_
    filter_upwards [ae_all_iff.2 hae_comp] with x hx
    exact Finset.prod_congr rfl fun i _ ↦ hx i
  rw [hlhs]
  refine (loomisWhitney_lintegral d f hf_meas).trans_eq ?_
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hp0 : (d + 1 : ℝ≥0∞) ≠ 0 := by positivity
  have hptop : (d + 1 : ℝ≥0∞) ≠ ⊤ :=
    ENNReal.add_ne_top.2 ⟨ENNReal.natCast_ne_top d, ENNReal.one_ne_top⟩
  have htoReal : ((d + 1 : ℝ≥0∞)).toReal = (d + 1 : ℝ) := by
    rw [ENNReal.toReal_add (ENNReal.natCast_ne_top d) ENNReal.one_ne_top,
      ENNReal.toReal_natCast, ENNReal.toReal_one]
  rw [eLpNorm_congr_ae (hg i).ae_eq_mk,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop
      (hg i).measurable_mk.aestronglyMeasurable,
    htoReal]

private lemma hasDerivAt_comp_loomisInsert {d : ℕ}
    {v : EuclideanSpace ℝ (Fin (d + 2)) → ℝ} (hv : Differentiable ℝ v) (i : Fin (d + 2))
    (y : EuclideanSpace ℝ (Fin (d + 1))) (s : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ v (loomisInsert i (y, τ)))
      (fderiv ℝ v (loomisInsert i (y, s)) (EuclideanSpace.single i 1)) s := by
  have hline : HasDerivAt (fun τ : ℝ ↦ loomisInsert i (y, τ))
      (EuclideanSpace.single i (1 : ℝ)) s := by
    have heq : (fun τ : ℝ ↦ loomisInsert i (y, τ)) =
        fun τ : ℝ ↦ loomisInsert i (y, 0) + τ • EuclideanSpace.single i (1 : ℝ) :=
      funext (loomisInsert_eq_add_single i y)
    rw [heq]
    simpa using ((hasDerivAt_id s).smul_const (EuclideanSpace.single i (1 : ℝ))).const_add
      (loomisInsert i (y, 0))
  exact (hv (loomisInsert i (y, s))).hasFDerivAt.comp_hasDerivAt s hline

private lemma smoothAbsPow_props {t δ : ℝ} (ht : 1 ≤ t) (hδ : 0 < δ) :
    ((0 : ℝ) ^ 2 + δ ^ 2) ^ (t / 2) - δ ^ t = 0 ∧
      (∀ u : ℝ, HasDerivAt (fun z : ℝ ↦ (z ^ 2 + δ ^ 2) ^ (t / 2) - δ ^ t)
        (t * u * (u ^ 2 + δ ^ 2) ^ ((t - 2) / 2)) u) ∧
      ∀ u : ℝ, |t * u * (u ^ 2 + δ ^ 2) ^ ((t - 2) / 2)| ≤
        t * (u ^ 2 + δ ^ 2) ^ ((t - 1) / 2) := by
  refine ⟨?_, fun u ↦ ?_, fun u ↦ ?_⟩
  · rw [sq (0 : ℝ), zero_mul, zero_add, ← Real.rpow_two δ, ← Real.rpow_mul hδ.le,
      mul_div_cancel₀ _ two_ne_zero, sub_self]
  · have huδ : 0 < u ^ 2 + δ ^ 2 := by positivity
    have hd1 : HasDerivAt (fun z : ℝ ↦ z ^ 2 + δ ^ 2) (2 * u) u := by
      convert (hasDerivAt_pow 2 u).add_const (δ ^ 2) using 1
      ring
    have hd2 : HasDerivAt (fun z : ℝ ↦ (z ^ 2 + δ ^ 2) ^ (t / 2) - δ ^ t)
        ((t / 2) * (u ^ 2 + δ ^ 2) ^ (t / 2 - 1) * (2 * u)) u :=
      (((Real.hasDerivAt_rpow_const (Or.inl huδ.ne') :
        HasDerivAt (fun y : ℝ ↦ y ^ (t / 2)) _ _)).comp u hd1).sub_const (δ ^ t)
    refine hd2.congr_deriv ?_
    have hexp : t / 2 - 1 = (t - 2) / 2 := by ring
    rw [hexp]; ring
  · have huδ : 0 < u ^ 2 + δ ^ 2 := by positivity
    have habs_u : |u| ≤ (u ^ 2 + δ ^ 2) ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_eq_rpow]
      exact Real.sqrt_le_sqrt (by linarith [sq_nonneg δ])
    rw [abs_mul, abs_mul, abs_of_nonneg (zero_le_one.trans ht),
      abs_of_nonneg (Real.rpow_nonneg huδ.le _)]
    calc t * |u| * (u ^ 2 + δ ^ 2) ^ ((t - 2) / 2)
        ≤ t * (u ^ 2 + δ ^ 2) ^ (1 / 2 : ℝ) * (u ^ 2 + δ ^ 2) ^ ((t - 2) / 2) := by gcongr
      _ = t * ((u ^ 2 + δ ^ 2) ^ (1 / 2 : ℝ) * (u ^ 2 + δ ^ 2) ^ ((t - 2) / 2)) := by ring
      _ = t * (u ^ 2 + δ ^ 2) ^ ((t - 1) / 2) := by
          rw [← Real.rpow_add huδ]; congr 2; ring

private lemma rpow_enorm_le_lintegral_loomisInsert {d : ℕ}
    {v : EuclideanSpace ℝ (Fin (d + 2)) → ℝ} (hv : ContDiff ℝ 1 v) (hcpt : HasCompactSupport v)
    {t : ℝ} (ht : 1 ≤ t) (i : Fin (d + 2)) (x : EuclideanSpace ℝ (Fin (d + 2))) :
    ‖v x‖ₑ ^ t ≤
      ENNReal.ofReal (t / 2) *
        ∫⁻ s : ℝ,
          ‖v (loomisInsert i (loomisProj i x, s))‖ₑ ^ (t - 1) *
            ‖fderiv ℝ v (loomisInsert i (loomisProj i x, s))
              (EuclideanSpace.single i 1)‖ₑ := by
  set y := loomisProj i x
  set xi : ℝ := x i
  let g : ℝ → ℝ := fun s ↦ v (loomisInsert i (y, s))
  let dg : ℝ → ℝ := fun s ↦
    fderiv ℝ v (loomisInsert i (y, s)) (EuclideanSpace.single i 1)
  have hcont_ins : Continuous fun s : ℝ ↦ loomisInsert i (y, s) := by
    have heq : (fun s : ℝ ↦ loomisInsert i (y, s)) =
        fun s : ℝ ↦ loomisInsert i (y, 0) + s • EuclideanSpace.single i (1 : ℝ) :=
      funext (loomisInsert_eq_add_single i y)
    rw [heq]
    exact continuous_const.add (continuous_id.smul continuous_const)
  have hcont_g : Continuous g := hv.continuous.comp hcont_ins
  have hcont_dg : Continuous dg :=
    ((hv.continuous_fderiv one_ne_zero).clm_apply continuous_const).comp hcont_ins
  obtain ⟨R₀, hR₀⟩ := hcpt.isCompact.isBounded.subset_ball (0 : EuclideanSpace ℝ (Fin (d + 2)))
  set R : ℝ := max 1 (max R₀ |xi|) + 1
  have hR_pos : 0 < R := by positivity
  have hxi_abs : |xi| ≤ max 1 (max R₀ |xi|) := (le_max_right _ _).trans (le_max_right _ _)
  have hxR_lo : -R ≤ xi := by linarith [neg_abs_le xi]
  have hxR_hi : xi ≤ R := by linarith [le_abs_self xi]
  have hg_end : ∀ s : ℝ, |s| = R → g s = 0 := fun s hs ↦ by
    change v (loomisInsert i (y, s)) = 0
    refine image_eq_zero_of_notMem_tsupport fun hmem ↦ ?_
    have hlt : ‖loomisInsert i (y, s)‖ < R₀ := by simpa using hR₀ hmem
    have hge : R ≤ ‖loomisInsert i (y, s)‖ := by
      simpa [Real.norm_eq_abs, hs] using PiLp.norm_apply_le (loomisInsert i (y, s)) i
    have hR₀_le : R₀ ≤ max 1 (max R₀ |xi|) := (le_max_left _ _).trans (le_max_right _ _)
    linarith
  have hg_negR : g (-R) = 0 := hg_end (-R) (by rw [abs_neg, abs_of_pos hR_pos])
  have hg_posR : g R = 0 := hg_end R (abs_of_pos hR_pos)
  have hg_xi : g xi = v x := congrArg v (loomisInsert_loomisProj i x)
  have hstep_δ : ∀ δ : ℝ, 0 < δ →
      ENNReal.ofReal (((v x) ^ 2 + δ ^ 2) ^ (t / 2) - δ ^ t) ≤
        ENNReal.ofReal (t / 2) *
          ∫⁻ s in Set.Ioc (-R) R,
            ENNReal.ofReal (((g s) ^ 2 + δ ^ 2) ^ ((t - 1) / 2) * |dg s|) := fun δ hδ ↦ by
    obtain ⟨hψ0, hψd, hψb⟩ := smoothAbsPow_props ht hδ
    let G : ℝ → ℝ := fun s ↦ ((g s) ^ 2 + δ ^ 2) ^ (t / 2) - δ ^ t
    let G' : ℝ → ℝ := fun s ↦ (t * g s * ((g s) ^ 2 + δ ^ 2) ^ ((t - 2) / 2)) * dg s
    have hGd : ∀ s : ℝ, HasDerivAt G (G' s) s := fun s ↦
      (hψd (g s)).comp s (hasDerivAt_comp_loomisInsert (hv.differentiable one_ne_zero) i y s)
    have hG'_cont : Continuous G' :=
      ((continuous_const.mul hcont_g).mul
        (Continuous.rpow_const ((hcont_g.pow 2).add continuous_const) fun s ↦
          Or.inl (by positivity : (g s) ^ 2 + δ ^ 2 ≠ 0))).mul hcont_dg
    have hftc1 := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ ↦ hGd s) (hG'_cont.intervalIntegrable (-R) xi)
    have hftc2 := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ ↦ hGd s) (hG'_cont.intervalIntegrable xi R)
    rw [intervalIntegral.integral_of_le hxR_lo] at hftc1
    rw [intervalIntegral.integral_of_le hxR_hi] at hftc2
    have hG_negR : G (-R) = 0 := by dsimp only [G]; rw [hg_negR, hψ0]
    have hG_posR : G R = 0 := by dsimp only [G]; rw [hg_posR, hψ0]
    have hle1 : G xi ≤ ∫ s in Set.Ioc (-R) xi, ‖G' s‖ := by
      calc G xi = G xi - G (-R) := by rw [hG_negR, sub_zero]
        _ ≤ |G xi - G (-R)| := le_abs_self _
        _ = ‖∫ s in Set.Ioc (-R) xi, G' s‖ := by rw [← Real.norm_eq_abs, hftc1]
        _ ≤ ∫ s in Set.Ioc (-R) xi, ‖G' s‖ := norm_integral_le_integral_norm _
    have hle2 : G xi ≤ ∫ s in Set.Ioc xi R, ‖G' s‖ := by
      calc G xi = -(G R - G xi) := by rw [hG_posR]; ring
        _ ≤ |G R - G xi| := by rw [← abs_neg]; exact le_abs_self _
        _ = ‖∫ s in Set.Ioc xi R, G' s‖ := by rw [← Real.norm_eq_abs, hftc2]
        _ ≤ ∫ s in Set.Ioc xi R, ‖G' s‖ := norm_integral_le_integral_norm _
    have hint_all : IntegrableOn (fun s ↦ ‖G' s‖) (Set.Ioc (-R) R) volume :=
      hG'_cont.norm.integrableOn_Ioc
    have hunion : (∫ s in Set.Ioc (-R) xi, ‖G' s‖) + (∫ s in Set.Ioc xi R, ‖G' s‖) =
        ∫ s in Set.Ioc (-R) R, ‖G' s‖ := by
      rw [← setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        (hint_all.mono_set (Ioc_subset_Ioc_right hxR_hi))
        (hint_all.mono_set (Ioc_subset_Ioc_left hxR_lo)),
        Ioc_union_Ioc_eq_Ioc hxR_lo hxR_hi]
    let H : ℝ → ℝ := fun s ↦ ((g s) ^ 2 + δ ^ 2) ^ ((t - 1) / 2) * |dg s|
    have hH_cont : Continuous H :=
      (Continuous.rpow_const ((hcont_g.pow 2).add continuous_const) fun s ↦
        Or.inl (by positivity : (g s) ^ 2 + δ ^ 2 ≠ 0)).mul hcont_dg.abs
    have hH_nonneg : ∀ s, 0 ≤ H s := fun s ↦
      mul_nonneg (Real.rpow_nonneg (by positivity) _) (abs_nonneg _)
    have hG'_le : ∀ s, ‖G' s‖ ≤ t * H s := fun s ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      exact (mul_le_mul_of_nonneg_right (hψb (g s)) (abs_nonneg _)).trans_eq (by dsimp [H]; ring)
    have hreal : G xi ≤ (t / 2) * ∫ s in Set.Ioc (-R) R, H s := by
      have hsum : 2 * G xi ≤ ∫ s in Set.Ioc (-R) R, (t * H s) :=
        (by linarith [hle1, hle2, hunion] : 2 * G xi ≤ ∫ s in Set.Ioc (-R) R, ‖G' s‖).trans
          (integral_mono hint_all ((hH_cont.const_mul t).integrableOn_Ioc) hG'_le)
      rw [integral_const_mul] at hsum
      linarith
    calc ENNReal.ofReal (((v x) ^ 2 + δ ^ 2) ^ (t / 2) - δ ^ t)
        = ENNReal.ofReal (G xi) := by dsimp only [G]; rw [hg_xi]
      _ ≤ ENNReal.ofReal ((t / 2) * ∫ s in Set.Ioc (-R) R, H s) :=
          ENNReal.ofReal_le_ofReal hreal
      _ = ENNReal.ofReal (t / 2) * ENNReal.ofReal (∫ s in Set.Ioc (-R) R, H s) :=
          ENNReal.ofReal_mul (by positivity)
      _ = ENNReal.ofReal (t / 2) * ∫⁻ s in Set.Ioc (-R) R, ENNReal.ofReal (H s) := by
          rw [ofReal_integral_eq_lintegral_ofReal hH_cont.integrableOn_Ioc
            (Filter.Eventually.of_forall hH_nonneg)]
  let δseq : ℕ → ℝ := fun m ↦ 1 / (m + 1 : ℝ)
  have hδ_pos : ∀ m, 0 < δseq m := fun m ↦ by dsimp [δseq]; positivity
  have hδ_le1 : ∀ m, δseq m ≤ 1 := fun m ↦ div_le_one_of_le₀ (by linarith) (by positivity)
  have hδ_lim : Tendsto δseq atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have htm1_nonneg : 0 ≤ (t - 1) / 2 := by linarith
  have ht2_pos : 0 < t / 2 := by positivity
  have ht_pos : 0 < t := zero_lt_one.trans_le ht
  have sq_rpow : ∀ u q : ℝ, (u ^ 2) ^ q = |u| ^ (2 * q) := fun u q ↦ by
    rw [← sq_abs u, ← Real.rpow_two |u|, ← Real.rpow_mul (abs_nonneg u)]
  have hlhs_lim : Tendsto
      (fun m ↦ ENNReal.ofReal (((v x) ^ 2 + (δseq m) ^ 2) ^ (t / 2) - (δseq m) ^ t))
      atTop (𝓝 (‖v x‖ₑ ^ t)) := by
    have h1 : Tendsto (fun m ↦ (v x) ^ 2 + (δseq m) ^ 2) atTop (𝓝 ((v x) ^ 2)) := by
      simpa using tendsto_const_nhds.add (hδ_lim.pow 2)
    have h2 : Tendsto (fun m ↦ ((v x) ^ 2 + (δseq m) ^ 2) ^ (t / 2)) atTop (𝓝 (|v x| ^ t)) := by
      have hc := (Real.continuousAt_rpow_const ((v x) ^ 2) (t / 2) (Or.inr ht2_pos.le)).tendsto.comp
        h1
      rwa [sq_rpow (v x) (t / 2), mul_div_cancel₀ _ two_ne_zero] at hc
    have h3 : Tendsto (fun m ↦ (δseq m) ^ t) atTop (𝓝 0) := by
      have hc : Tendsto (fun m ↦ (δseq m) ^ t) atTop (𝓝 ((0 : ℝ) ^ t)) :=
        (Real.continuousAt_rpow_const 0 t (Or.inr ht_pos.le)).tendsto.comp hδ_lim
      rwa [Real.zero_rpow ht_pos.ne'] at hc
    have hsub := ENNReal.continuous_ofReal.continuousAt.tendsto.comp (h2.sub h3)
    have heq : ENNReal.ofReal (|v x| ^ t - 0) = ‖v x‖ₑ ^ t := by
      rw [sub_zero, ← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) ht_pos.le,
        Real.eNorm_eq_ofReal_abs]
    simpa only [Function.comp_def, heq] using hsub
  let Fseq : ℕ → ℝ → ℝ≥0∞ := fun m s ↦
    ENNReal.ofReal (((g s) ^ 2 + (δseq m) ^ 2) ^ ((t - 1) / 2) * |dg s|)
  let Flim : ℝ → ℝ≥0∞ := fun s ↦ ‖g s‖ₑ ^ (t - 1) * ‖dg s‖ₑ
  let Fdom : ℝ → ℝ≥0∞ := fun s ↦ ENNReal.ofReal (((g s) ^ 2 + 1) ^ ((t - 1) / 2) * |dg s|)
  have hF_meas : ∀ m, Measurable (Fseq m) := fun m ↦
    ENNReal.measurable_ofReal.comp
      (((Continuous.rpow_const ((hcont_g.pow 2).add continuous_const) fun s ↦
        Or.inl (by positivity : (g s) ^ 2 + (δseq m) ^ 2 ≠ 0)).mul hcont_dg.abs).measurable)
  have hF_bound : ∀ m, Fseq m ≤ᵐ[volume.restrict (Set.Ioc (-R) R)] Fdom := fun m ↦
    Filter.Eventually.of_forall fun s ↦
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow (by positivity) (by nlinarith [hδ_pos m, hδ_le1 m]) htm1_nonneg)
        (abs_nonneg _))
  have hdom_fin : ∫⁻ s in Set.Ioc (-R) R, Fdom s ≠ ⊤ := by
    have hcont_dom : Continuous fun s ↦ ((g s) ^ 2 + 1) ^ ((t - 1) / 2) * |dg s| :=
      (Continuous.rpow_const ((hcont_g.pow 2).add continuous_const) fun s ↦
        Or.inl (by positivity : (g s) ^ 2 + 1 ≠ 0)).mul hcont_dg.abs
    exact (hcont_dom.integrableOn_Ioc.lintegral_lt_top).ne
  have hF_ptwise : ∀ s : ℝ, Tendsto (fun m ↦ Fseq m s) atTop (𝓝 (Flim s)) := fun s ↦ by
    have h1 : Tendsto (fun m ↦ (g s) ^ 2 + (δseq m) ^ 2) atTop (𝓝 ((g s) ^ 2)) := by
      simpa using tendsto_const_nhds.add (hδ_lim.pow 2)
    have h2 : Tendsto (fun m ↦ ((g s) ^ 2 + (δseq m) ^ 2) ^ ((t - 1) / 2)) atTop
        (𝓝 (|g s| ^ (t - 1))) := by
      have hc := (Real.continuousAt_rpow_const ((g s) ^ 2) ((t - 1) / 2)
        (Or.inr htm1_nonneg)).tendsto.comp h1
      rwa [sq_rpow (g s) ((t - 1) / 2), mul_div_cancel₀ _ two_ne_zero] at hc
    have h3 : Tendsto (fun m ↦ ENNReal.ofReal (((g s) ^ 2 + (δseq m) ^ 2) ^ ((t - 1) / 2) * |dg s|))
        atTop (𝓝 (ENNReal.ofReal (|g s| ^ (t - 1) * |dg s|))) :=
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp (h2.mul_const |dg s|)
    have heq : ENNReal.ofReal (|g s| ^ (t - 1) * |dg s|) = Flim s := by
      rw [ENNReal.ofReal_mul (Real.rpow_nonneg (abs_nonneg _) _),
        ← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by linarith)]
      simp only [Flim, Real.eNorm_eq_ofReal_abs]
    rwa [heq] at h3
  have hrhs_lim : Tendsto
      (fun m ↦ ENNReal.ofReal (t / 2) * ∫⁻ s in Set.Ioc (-R) R, Fseq m s)
      atTop (𝓝 (ENNReal.ofReal (t / 2) * ∫⁻ s in Set.Ioc (-R) R, Flim s)) :=
    ENNReal.Tendsto.const_mul
      (tendsto_lintegral_of_dominated_convergence Fdom hF_meas hF_bound hdom_fin
        (Filter.Eventually.of_forall hF_ptwise))
      (Or.inr ENNReal.ofReal_ne_top)
  have hlim_le := le_of_tendsto_of_tendsto hlhs_lim hrhs_lim
    (Filter.Eventually.of_forall fun m ↦ hstep_δ (δseq m) (hδ_pos m))
  exact hlim_le.trans (mul_le_mul_of_nonneg_left
    (setLIntegral_le_lintegral (Set.Ioc (-R) R) Flim) (by positivity))

private lemma ennreal_rpow_sum_pos {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (a : ℝ≥0∞)
    (ha_top : a ≠ ⊤) {r : ι → ℝ} (hr : ∀ i ∈ s, 0 < r i) :
    a ^ (∑ i ∈ s, r i) = ∏ i ∈ s, a ^ r i := by
  classical
  induction s using Finset.cons_induction with
  | empty => exact (Finset.not_nonempty_empty hs).elim
  | cons i₀ t hi₀ ih =>
    rcases t.eq_empty_or_nonempty with rfl | ht_ne
    · simp
    · rw [Finset.sum_cons, Finset.prod_cons]
      have hr₀ : 0 < r i₀ := hr i₀ (Finset.mem_cons_self i₀ t)
      have hrt : 0 < ∑ j ∈ t, r j :=
        Finset.sum_pos (fun j hj ↦ hr j (Finset.mem_cons_of_mem hj)) ht_ne
      rcases eq_or_ne a 0 with rfl | ha0
      · rw [ENNReal.zero_rpow_of_pos (add_pos hr₀ hrt), ENNReal.zero_rpow_of_pos hr₀, zero_mul]
      · rw [ENNReal.rpow_add _ _ ha0 ha_top,
          ih ht_ne (fun j hj ↦ hr j (Finset.mem_cons_of_mem hj))]

private lemma lintegral_rpow_smooth_loomisWhitney_le {d : ℕ}
    {v : EuclideanSpace ℝ (Fin (d + 2)) → ℝ} (hv : ContDiff ℝ 1 v) (hcpt : HasCompactSupport v)
    {p : Fin (d + 2) → ℝ} (hp1 : ∀ i, 1 < p i) (hpsum : ∑ i : Fin (d + 2), (p i)⁻¹ = 1)
    {R : ℝ} (hR : 0 ≤ R) :
    let Q : ℝ := R + (d + 2 : ℝ) / (d + 1 : ℝ)
    let t : Fin (d + 2) → ℝ := fun i ↦ 1 + R * (1 - (p i)⁻¹)
    ∫⁻ x : EuclideanSpace ℝ (Fin (d + 2)), ‖v x‖ₑ ^ Q ≤
      (∏ i : Fin (d + 2), ENNReal.ofReal (t i / 2)) ^ (1 / (d + 1 : ℝ)) *
        ∏ i : Fin (d + 2),
          (∫⁻ x : EuclideanSpace ℝ (Fin (d + 2)),
            ‖v x‖ₑ ^ (t i - 1) *
              ‖fderiv ℝ v x (EuclideanSpace.single i 1)‖ₑ) ^ (1 / (d + 1 : ℝ)) := by
  intro Q t
  have ht_ge1 : ∀ i, 1 ≤ t i := fun i ↦ by
    have : 0 < 1 - (p i)⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ (hp1 i))
    dsimp [t]; nlinarith
  have hd1_pos : (0 : ℝ) < (d + 1 : ℝ) := by positivity
  have hsum_t : ∑ i : Fin (d + 2), t i / (d + 1 : ℝ) = Q := by
    rw [← Finset.sum_div]
    have hsum1 : ∑ i : Fin (d + 2), t i = (d + 2 : ℝ) + R * (d + 1 : ℝ) := by
      calc ∑ i : Fin (d + 2), (1 + R * (1 - (p i)⁻¹))
          = (∑ _ : Fin (d + 2), (1 : ℝ)) + R * ∑ i : Fin (d + 2), (1 - (p i)⁻¹) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        _ = (d + 2 : ℝ) + R * ((d + 2 : ℝ) - ∑ i : Fin (d + 2), (p i)⁻¹) := by
            simp [Finset.sum_sub_distrib]
        _ = (d + 2 : ℝ) + R * (d + 1 : ℝ) := by rw [hpsum]; ring
    rw [hsum1]; dsimp [Q]; field_simp [hd1_pos.ne']; ring
  let F : Fin (d + 2) → EuclideanSpace ℝ (Fin (d + 1)) → ℝ≥0∞ := fun i y ↦
    ∫⁻ s : ℝ, ‖v (loomisInsert i (y, s))‖ₑ ^ (t i - 1) *
      ‖fderiv ℝ v (loomisInsert i (y, s)) (EuclideanSpace.single i 1)‖ₑ
  have hmeas_ins : ∀ i : Fin (d + 2), Measurable (loomisInsert (d := d) i) := fun i ↦
    (measurePreserving_loomisInsert (d := d) i).measurable
  have hmeas_dv : ∀ i : Fin (d + 2),
      Measurable fun x : EuclideanSpace ℝ (Fin (d + 2)) ↦
        fderiv ℝ v x (EuclideanSpace.single i 1) := fun i ↦
    ((hv.continuous_fderiv one_ne_zero).clm_apply continuous_const).measurable
  have hF_meas : ∀ i : Fin (d + 2), Measurable (F i) := fun i ↦
    Measurable.lintegral_prod_right
      (((hv.continuous.measurable.comp (hmeas_ins i)).eNorm.pow_const (t i - 1)).mul
        (((hmeas_dv i).comp (hmeas_ins i)).eNorm))
  have hF_int : ∀ i : Fin (d + 2),
      ∫⁻ y : EuclideanSpace ℝ (Fin (d + 1)), F i y =
        ∫⁻ x : EuclideanSpace ℝ (Fin (d + 2)),
          ‖v x‖ₑ ^ (t i - 1) * ‖fderiv ℝ v x (EuclideanSpace.single i 1)‖ₑ := fun i ↦ by
    have hmp := measurePreserving_loomisInsert (d := d) i
    have hmeas_integrand : Measurable fun x : EuclideanSpace ℝ (Fin (d + 2)) ↦
        ‖v x‖ₑ ^ (t i - 1) * ‖fderiv ℝ v x (EuclideanSpace.single i 1)‖ₑ :=
      (hv.continuous.measurable.eNorm.pow_const (t i - 1)).mul (hmeas_dv i).eNorm
    rw [← hmp.lintegral_comp hmeas_integrand]
    exact (lintegral_prod _ (hmeas_integrand.comp hmp.measurable).aemeasurable).symm
  have hpt : ∀ x : EuclideanSpace ℝ (Fin (d + 2)),
      ‖v x‖ₑ ^ Q ≤
        (∏ i : Fin (d + 2), ENNReal.ofReal (t i / 2)) ^ (1 / (d + 1 : ℝ)) *
          ∏ i : Fin (d + 2), F i (loomisProj i x) ^ (1 / (d + 1 : ℝ)) := fun x ↦ by
    have hdecomp : ‖v x‖ₑ ^ Q =
        (∏ i : Fin (d + 2), ‖v x‖ₑ ^ t i) ^ (1 / (d + 1 : ℝ)) := by
      rw [← ENNReal.prod_rpow_of_nonneg (by positivity),
        ← hsum_t, ennreal_rpow_sum_pos Finset.univ Finset.univ_nonempty ‖v x‖ₑ
        eNorm_ne_top (fun i _ ↦ div_pos (zero_lt_one.trans_le (ht_ge1 i)) hd1_pos)]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [← ENNReal.rpow_mul, mul_one_div]
    rw [hdecomp]
    have hprod_le : ∏ i : Fin (d + 2), ‖v x‖ₑ ^ t i ≤
        (∏ i : Fin (d + 2), ENNReal.ofReal (t i / 2)) *
          ∏ i : Fin (d + 2), F i (loomisProj i x) := by
      calc ∏ i : Fin (d + 2), ‖v x‖ₑ ^ t i
          ≤ ∏ i : Fin (d + 2), ENNReal.ofReal (t i / 2) * F i (loomisProj i x) :=
            Finset.prod_le_prod fun i _ ↦
              rpow_enorm_le_lintegral_loomisInsert hv hcpt (ht_ge1 i) i x
        _ = (∏ i : Fin (d + 2), ENNReal.ofReal (t i / 2)) *
              ∏ i : Fin (d + 2), F i (loomisProj i x) := Finset.prod_mul_distrib
    have hpow := ENNReal.rpow_le_rpow hprod_le (div_nonneg zero_le_one hd1_pos.le)
    rw [ENNReal.mul_rpow_of_nonneg _ _ (div_nonneg zero_le_one hd1_pos.le)] at hpow
    have hrhs_eq : (∏ i : Fin (d + 2), F i (loomisProj i x)) ^ (1 / (d + 1 : ℝ)) =
        ∏ i : Fin (d + 2), F i (loomisProj i x) ^ (1 / (d + 1 : ℝ)) :=
      (ENNReal.prod_rpow_of_nonneg (div_nonneg zero_le_one hd1_pos.le)).symm
    exact hpow.trans_eq (by rw [hrhs_eq])
  have hmeas_rhs : Measurable fun x : EuclideanSpace ℝ (Fin (d + 2)) ↦
      ∏ i : Fin (d + 2), F i (loomisProj i x) ^ (1 / (d + 1 : ℝ)) :=
    Finset.measurable_prod _ fun i _ ↦
      ((hF_meas i).comp (measurable_loomisProj i)).pow_const _
  calc ∫⁻ x, ‖v x‖ₑ ^ Q
      ≤ ∫⁻ x, (∏ i, ENNReal.ofReal (t i / 2)) ^ (1 / (d + 1 : ℝ)) *
          ∏ i, F i (loomisProj i x) ^ (1 / (d + 1 : ℝ)) := lintegral_mono hpt
    _ = (∏ i, ENNReal.ofReal (t i / 2)) ^ (1 / (d + 1 : ℝ)) *
          ∫⁻ x, ∏ i, F i (loomisProj i x) ^ (1 / (d + 1 : ℝ)) :=
        lintegral_const_mul _ hmeas_rhs
    _ ≤ (∏ i, ENNReal.ofReal (t i / 2)) ^ (1 / (d + 1 : ℝ)) *
          ∏ i, (∫⁻ y, F i y) ^ (1 / (d + 1 : ℝ)) := by
        gcongr; exact loomisWhitney_lintegral d F hF_meas
    _ = (∏ i, ENNReal.ofReal (t i / 2)) ^ (1 / (d + 1 : ℝ)) *
          ∏ i, (∫⁻ x, ‖v x‖ₑ ^ (t i - 1) *
            ‖fderiv ℝ v x (EuclideanSpace.single i 1)‖ₑ) ^ (1 / (d + 1 : ℝ)) :=
        congrArg (_ * ·) (Finset.prod_congr rfl fun i _ ↦ by rw [hF_int i])

private lemma smooth_base_eLpNorm_le {d : ℕ}
    {v : EuclideanSpace ℝ (Fin (d + 2)) → ℝ} (hv : ContDiff ℝ 1 v) (hcpt : HasCompactSupport v)
    {p : Fin (d + 2) → ℝ} (hp1 : ∀ i, 1 < p i) (hpsum : ∑ i : Fin (d + 2), (p i)⁻¹ = 1) :
    eLpNorm v (ENNReal.ofReal ((d + 2 : ℝ) / (d + 1 : ℝ))) volume ≤
      ENNReal.ofReal (1 / 2) *
        ∏ i : Fin (d + 2),
          eLpNorm (fun x ↦ fderiv ℝ v x (EuclideanSpace.single i 1)) 1 volume ^
            ((d + 2 : ℝ)⁻¹) := by
  let Q : ℝ := (d + 2 : ℝ) / (d + 1 : ℝ)
  have hQ_pos : 0 < Q := by dsimp [Q]; positivity
  have hlw := lintegral_rpow_smooth_loomisWhitney_le hv hcpt hp1 hpsum (le_refl (0 : ℝ))
  simp only [zero_add, zero_mul, add_zero, sub_self, ENNReal.rpow_zero, one_mul] at hlw
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 hQ_pos).ne'
    ENNReal.ofReal_ne_top hv.continuous.aestronglyMeasurable, ENNReal.toReal_ofReal hQ_pos.le,
    one_div]
  calc (∫⁻ x, ‖v x‖ₑ ^ Q) ^ Q⁻¹
      ≤ ((∏ _i : Fin (d + 2), ENNReal.ofReal (1 / 2)) ^ (1 / (d + 1 : ℝ)) *
          ∏ i : Fin (d + 2),
            (∫⁻ x, ‖fderiv ℝ v x (EuclideanSpace.single i 1)‖ₑ) ^
              (1 / (d + 1 : ℝ))) ^ Q⁻¹ :=
        ENNReal.rpow_le_rpow hlw (by positivity)
    _ = ENNReal.ofReal (1 / 2) *
          ∏ i : Fin (d + 2),
            eLpNorm (fun x ↦ fderiv ℝ v x (EuclideanSpace.single i 1)) 1 volume ^
              ((d + 2 : ℝ)⁻¹) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
          Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
          ← ENNReal.prod_rpow_of_nonneg (by positivity)]
        have hexp1 : ((d + 2 : ℕ) : ℝ) * ((1 / (d + 1 : ℝ)) * Q⁻¹) = 1 := by
          dsimp [Q]; push_cast; field_simp
        rw [hexp1, ENNReal.rpow_one]
        congr 1
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        have hmeas_dv : AEStronglyMeasurable
            (fun x ↦ fderiv ℝ v x (EuclideanSpace.single i 1)) volume :=
          ((hv.continuous_fderiv one_ne_zero).clm_apply continuous_const).aestronglyMeasurable
        rw [← eLpNorm_one_eq_lintegral_eNorm hmeas_dv, ← ENNReal.rpow_mul]
        congr 1; dsimp [Q]; field_simp

private lemma smooth_step_eLpNorm_rpow_le {d : ℕ}
    {v : EuclideanSpace ℝ (Fin (d + 2)) → ℝ} (hv : ContDiff ℝ 1 v) (hcpt : HasCompactSupport v)
    {p : Fin (d + 2) → ℝ} (hp1 : ∀ i, 1 < p i) (hpsum : ∑ i : Fin (d + 2), (p i)⁻¹ = 1)
    {R : ℝ} (hR : 1 ≤ R) :
    let Q : ℝ := R + (d + 2 : ℝ) / (d + 1 : ℝ)
    let t : Fin (d + 2) → ℝ := fun i ↦ 1 + R * (1 - (p i)⁻¹)
    eLpNorm v (ENNReal.ofReal Q) volume ^ Q ≤
      ENNReal.ofReal ((∏ i : Fin (d + 2), t i / 2) ^ (1 / (d + 1 : ℝ))) *
        (∏ i : Fin (d + 2),
          eLpNorm (fun x ↦ fderiv ℝ v x (EuclideanSpace.single i 1)) (ENNReal.ofReal (p i))
            volume ^ ((d + 2 : ℝ)⁻¹)) ^ ((d + 2 : ℝ) / (d + 1 : ℝ)) *
        eLpNorm v (ENNReal.ofReal R) volume ^ R := by
  intro Q t
  have hR_pos : 0 < R := zero_lt_one.trans_le hR
  have hQ_pos : 0 < Q := by dsimp [Q]; positivity
  have hd1_pos : (0 : ℝ) < (d + 1 : ℝ) := by positivity
  have hd2_pos : (0 : ℝ) < (d + 2 : ℝ) := by positivity
  have hlw := lintegral_rpow_smooth_loomisWhitney_le hv hcpt hp1 hpsum hR_pos.le
  have hlhs_eq : eLpNorm v (ENNReal.ofReal Q) volume ^ Q = ∫⁻ x, ‖v x‖ₑ ^ Q := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 hQ_pos).ne'
      ENNReal.ofReal_ne_top hv.continuous.aestronglyMeasurable,
      ENNReal.toReal_ofReal hQ_pos.le, ← ENNReal.rpow_mul,
      one_div_mul_cancel hQ_pos.ne', ENNReal.rpow_one]
  have hrhs_R_eq : eLpNorm v (ENNReal.ofReal R) volume ^ R = ∫⁻ x, ‖v x‖ₑ ^ R := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 hR_pos).ne'
      ENNReal.ofReal_ne_top hv.continuous.aestronglyMeasurable,
      ENNReal.toReal_ofReal hR_pos.le, ← ENNReal.rpow_mul,
      one_div_mul_cancel hR_pos.ne', ENNReal.rpow_one]
  have hIR_fin : ∫⁻ x, ‖v x‖ₑ ^ R ≠ ⊤ := by
    rw [← hrhs_R_eq]
    exact ENNReal.rpow_ne_top_of_nonneg hR_pos.le
      (hv.continuous.memLp_of_hasCompactSupport hcpt).eLpNorm_lt_top.ne
  have hholder_i : ∀ i : Fin (d + 2),
      ∫⁻ x, ‖v x‖ₑ ^ (t i - 1) * ‖fderiv ℝ v x (EuclideanSpace.single i 1)‖ₑ ≤
        (∫⁻ x, ‖v x‖ₑ ^ R) ^ (1 - (p i)⁻¹) *
          eLpNorm (fun x ↦ fderiv ℝ v x (EuclideanSpace.single i 1)) (ENNReal.ofReal (p i))
            volume := fun i ↦ by
    have hpi_pos : 0 < p i := zero_lt_one.trans (hp1 i)
    have h1m : 0 < 1 - (p i)⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ (hp1 i))
    have hmeas1 : AEMeasurable (fun x ↦ ‖v x‖ₑ ^ R) volume :=
      (hv.continuous.measurable.eNorm.pow_const R).aemeasurable
    have hmeas2_s : AEStronglyMeasurable
        (fun x ↦ fderiv ℝ v x (EuclideanSpace.single i 1)) volume :=
      ((hv.continuous_fderiv one_ne_zero).clm_apply continuous_const).aestronglyMeasurable
    have hh := ENNReal.lintegral_mul_norm_pow_le hmeas1 (hmeas2_s.eNorm.pow_const (p i))
      h1m.le (inv_nonneg.2 hpi_pos.le) (sub_add_cancel 1 (p i)⁻¹)
    have hcongr : ∀ x, (‖v x‖ₑ ^ R) ^ (1 - (p i)⁻¹) *
        (‖fderiv ℝ v x (EuclideanSpace.single i 1)‖ₑ ^ p i) ^ (p i)⁻¹ =
        ‖v x‖ₑ ^ (t i - 1) * ‖fderiv ℝ v x (EuclideanSpace.single i 1)‖ₑ := fun x ↦ by
      rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul, mul_inv_cancel₀ hpi_pos.ne', ENNReal.rpow_one]
      congr 2; dsimp [t]; ring
    simp_rw [hcongr] at hh
    have heq2 : (∫⁻ x, ‖fderiv ℝ v x (EuclideanSpace.single i 1)‖ₑ ^ p i) ^ (p i)⁻¹ =
        eLpNorm (fun x ↦ fderiv ℝ v x (EuclideanSpace.single i 1)) (ENNReal.ofReal (p i))
          volume := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 hpi_pos).ne'
        ENNReal.ofReal_ne_top hmeas2_s, ENNReal.toReal_ofReal hpi_pos.le, one_div]
    rwa [heq2] at hh
  have hconst_eq : (∏ i : Fin (d + 2), ENNReal.ofReal (t i / 2)) ^ (1 / (d + 1 : ℝ)) =
      ENNReal.ofReal ((∏ i : Fin (d + 2), t i / 2) ^ (1 / (d + 1 : ℝ))) := by
    have ht_pos : ∀ i : Fin (d + 2), 0 ≤ t i / 2 := fun i ↦ by
      have : 0 ≤ 1 - (p i)⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ (hp1 i).le)
      dsimp [t]; positivity
    rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ ht_pos i),
      ENNReal.ofReal_rpow_of_nonneg (Finset.prod_nonneg fun i _ ↦ ht_pos i) (by positivity)]
  have hprod_IR : ∏ i : Fin (d + 2),
      ((∫⁻ x, ‖v x‖ₑ ^ R) ^ (1 - (p i)⁻¹)) ^ (1 / (d + 1 : ℝ)) = ∫⁻ x, ‖v x‖ₑ ^ R := by
    have hpos_i : ∀ i : Fin (d + 2), 0 < (1 - (p i)⁻¹) * (1 / (d + 1 : ℝ)) := fun i ↦
      mul_pos (sub_pos.mpr (inv_lt_one_of_one_lt₀ (hp1 i))) (by positivity)
    have hsum_i : ∑ i : Fin (d + 2), (1 - (p i)⁻¹) * (1 / (d + 1 : ℝ)) = 1 := by
      rw [← Finset.sum_mul, Finset.sum_sub_distrib]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
        hpsum]
      push_cast; field_simp [hd1_pos.ne']; ring
    conv_rhs => rw [← ENNReal.rpow_one (∫⁻ x, ‖v x‖ₑ ^ R), ← hsum_i,
      ennreal_rpow_sum_pos Finset.univ Finset.univ_nonempty _ hIR_fin (fun i _ ↦ hpos_i i)]
    exact Finset.prod_congr rfl fun i _ ↦ (ENNReal.rpow_mul _ _ _).symm
  have hprod_dv : ∏ i : Fin (d + 2),
      eLpNorm (fun x ↦ fderiv ℝ v x (EuclideanSpace.single i 1)) (ENNReal.ofReal (p i)) volume ^
        (1 / (d + 1 : ℝ)) =
      (∏ i : Fin (d + 2),
        eLpNorm (fun x ↦ fderiv ℝ v x (EuclideanSpace.single i 1)) (ENNReal.ofReal (p i)) volume ^
          ((d + 2 : ℝ)⁻¹)) ^ ((d + 2 : ℝ) / (d + 1 : ℝ)) := by
    rw [← ENNReal.prod_rpow_of_nonneg (by positivity)]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← ENNReal.rpow_mul]; congr 1; field_simp [hd1_pos.ne', hd2_pos.ne']
  rw [hlhs_eq, hrhs_R_eq]
  calc ∫⁻ x, ‖v x‖ₑ ^ Q
      ≤ (∏ i, ENNReal.ofReal (t i / 2)) ^ (1 / (d + 1 : ℝ)) *
          ∏ i, ((∫⁻ x, ‖v x‖ₑ ^ R) ^ (1 - (p i)⁻¹) *
            eLpNorm (fun x ↦ fderiv ℝ v x (EuclideanSpace.single i 1)) (ENNReal.ofReal (p i))
              volume) ^ (1 / (d + 1 : ℝ)) := by
        refine hlw.trans ?_
        gcongr with i
        exact hholder_i i
    _ = ENNReal.ofReal ((∏ i, t i / 2) ^ (1 / (d + 1 : ℝ))) *
          (∏ i, eLpNorm (fun x ↦ fderiv ℝ v x (EuclideanSpace.single i 1)) (ENNReal.ofReal (p i))
            volume ^ ((d + 2 : ℝ)⁻¹)) ^ ((d + 2 : ℝ) / (d + 1 : ℝ)) *
          ∫⁻ x, ‖v x‖ₑ ^ R := by
        have hmul_rpow : ∀ i : Fin (d + 2),
            ((∫⁻ x, ‖v x‖ₑ ^ R) ^ (1 - (p i)⁻¹) *
              eLpNorm (fun x ↦ fderiv ℝ v x (EuclideanSpace.single i 1)) (ENNReal.ofReal (p i))
                volume) ^ (1 / (d + 1 : ℝ)) =
              ((∫⁻ x, ‖v x‖ₑ ^ R) ^ (1 - (p i)⁻¹)) ^ (1 / (d + 1 : ℝ)) *
                eLpNorm (fun x ↦ fderiv ℝ v x (EuclideanSpace.single i 1)) (ENNReal.ofReal (p i))
                  volume ^ (1 / (d + 1 : ℝ)) := fun i ↦
          ENNReal.mul_rpow_of_nonneg _ _ (by positivity)
        simp_rw [hmul_rpow]
        rw [Finset.prod_mul_distrib, hconst_eq, hprod_IR, hprod_dv]; ring

private lemma clamped_mollified_approx {d : ℕ}
    {E : Opens (EuclideanSpace ℝ (Fin (d + 2)))}
    (hEb : Bornology.IsBounded (E : Set (EuclideanSpace ℝ (Fin (d + 2)))))
    {p : Fin (d + 2) → ℝ} (hp1 : ∀ i, 1 < p i)
    {u : W1p (volume : Measure (EuclideanSpace ℝ (Fin (d + 2)))) E 1}
    (hu : MemAnisotropicW1p0 E p u) {B : ℝ} (hB : 0 ≤ B) :
    ∃ Φ : ℕ → 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin (d + 2)))), ℝ),
      (∀ {r : ℝ}, 1 ≤ r →
        Tendsto (fun m ↦ eLpNorm (Φ m : EuclideanSpace ℝ (Fin (d + 2)) → ℝ)
            (ENNReal.ofReal r) volume) atTop
          (𝓝 (eLpNorm
            (W1p.value (W1p.clamp ENNReal.one_ne_top (neg_nonpos.mpr hB) hB u))
            (ENNReal.ofReal r) (volume.restrict E)))) ∧
      (∀ m (i : Fin (d + 2)),
        eLpNorm (fun x ↦ fderiv ℝ (Φ m : EuclideanSpace ℝ (Fin (d + 2)) → ℝ) x
            (EuclideanSpace.single i 1)) 1 volume ≤
          eLpNorm (partialDeriv i u) 1 (volume.restrict E)) ∧
      (∀ m (i : Fin (d + 2)),
        eLpNorm (fun x ↦ fderiv ℝ (Φ m : EuclideanSpace ℝ (Fin (d + 2)) → ℝ) x
            (EuclideanSpace.single i 1)) (ENNReal.ofReal (p i)) volume ≤
          eLpNorm (partialDeriv i u) (ENNReal.ofReal (p i)) (volume.restrict E)) := by
  classical
  set uM := W1p.clamp ENNReal.one_ne_top (neg_nonpos.mpr hB) hB u
  have huM_0 : uM ∈ w1p0Submodule volume E 1 :=
    W1p.clamp_mem_w1p0Submodule ENNReal.one_ne_top (neg_nonpos.mpr hB) hB hu.mem_w1p0Submodule
  let wM : W1p (volume : Measure (EuclideanSpace ℝ (Fin (d + 2)))) ⊤ 1 :=
    ((W1p0.extendByZeroL (le_top : E ≤ ⊤) ⟨uM, huM_0⟩ :
      W1p0 (volume : Measure (EuclideanSpace ℝ (Fin (d + 2)))) ⊤ 1) :
      W1p (volume : Measure (EuclideanSpace ℝ (Fin (d + 2)))) ⊤ 1)
  have hμ_top : (volume : Measure (EuclideanSpace ℝ (Fin (d + 2)))).restrict
      ((⊤ : Opens (EuclideanSpace ℝ (Fin (d + 2)))) : Set _) = volume := by simp
  have hae_top : ae (volume : Measure (EuclideanSpace ℝ (Fin (d + 2)))) ≤
      ae ((volume : Measure (EuclideanSpace ℝ (Fin (d + 2)))).restrict
        ((⊤ : Opens (EuclideanSpace ℝ (Fin (d + 2)))) : Set _)) := by rw [hμ_top]
  have hwM_supp : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin (d + 2)))).restrict
      ((⊤ : Opens (EuclideanSpace ℝ (Fin (d + 2)))) : Set _),
      x ∉ closure (E : Set (EuclideanSpace ℝ (Fin (d + 2)))) →
        (wM : Sobolev1JetLp volume ⊤ 1) x = 0 := by
    have hjet := Sobolev1JetLp.coeFn_extendByZeroₗᵢ (mu := volume) (p := 1)
      (le_top : E ≤ ⊤) ((⟨uM, huM_0⟩ : W1p0 volume E 1) : Sobolev1JetLp volume E 1)
    filter_upwards [hjet] with x hx hxK
    rw [W1p0.coe_extendByZeroL, hx]
    exact Set.indicator_of_notMem (fun hxE ↦ hxK (subset_closure hxE)) _
  let φ : ℕ → ContDiffBump (0 : EuclideanSpace ℝ (Fin (d + 2))) := fun m ↦
    ⟨1 / (m + 2 : ℝ), 1 / (m + 1 : ℝ), by positivity,
      one_div_lt_one_div_of_lt (by positivity) (by linarith)⟩
  have hφ_lim : Tendsto (fun m ↦ (φ m).rOut) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hex : ∀ m : ℕ, ∃ ψ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin (d + 2)))), ℝ),
      W1p.ofTestFunctionₗ volume ⊤ 1 ψ = W1p.normedBumpL ENNReal.one_ne_top (φ m) wM := fun m ↦
    W1p.normedBumpL_mem_range_of_ae_eq_zero ENNReal.one_ne_top (φ m) hEb.isCompact_closure hwM_supp
  choose Φ hΦ using hex
  have hval_wM : (W1p.value wM : EuclideanSpace ℝ (Fin (d + 2)) → ℝ) =ᵐ[volume]
      (E : Set _).indicator (W1p.value uM) := by
    have h := coeFn_extendByZeroLpₗᵢ ℝ (μ := volume) E.isOpen.measurableSet.nullMeasurableSet
      (SetLike.coe_subset_coe.mpr (le_top : E ≤ ⊤)) (W1p.value uM)
    have h' : (W1p.value wM : EuclideanSpace ℝ (Fin (d + 2)) → ℝ) =ᵐ[volume.restrict
        ((⊤ : Opens (EuclideanSpace ℝ (Fin (d + 2)))) : Set _)]
        (E : Set _).indicator (W1p.value uM) := by
      simpa only [wM, W1p0.value_extendByZeroL] using h
    exact h'.filter_mono hae_top
  have hpd_uM_le : ∀ i : Fin (d + 2),
      ∀ᵐ x ∂volume.restrict E,
        |partialDeriv i uM x| ≤ |partialDeriv i u x| := fun i ↦ by
    filter_upwards [partialDeriv_ae i uM, partialDeriv_ae i u,
      W1p.gradient_clamp_ae ENNReal.one_ne_top (neg_nonpos.mpr hB) hB u] with x h1 h2 h3
    rw [h1, h3]
    let S : Set (EuclideanSpace ℝ (Fin (d + 2))) := {z | -B < W1p.value u z ∧ W1p.value u z < B}
    change |S.indicator (W1p.gradient u) x i| ≤ |partialDeriv i u x|
    by_cases hc : x ∈ S
    · rw [Set.indicator_of_mem hc, h2]
    · rw [Set.indicator_of_notMem hc, PiLp.zero_apply, abs_zero]
      exact abs_nonneg _
  have hpd_wM : ∀ i : Fin (d + 2),
      (partialDeriv i wM : EuclideanSpace ℝ (Fin (d + 2)) → ℝ) =ᵐ[volume]
        (E : Set _).indicator (partialDeriv i uM) := fun i ↦
    (partialDeriv_extendByZeroL_ae (le_top : E ≤ ⊤) i ⟨uM, huM_0⟩).filter_mono hae_top
  have hpd_Φ : ∀ m (i : Fin (d + 2)),
      (partialDeriv i (W1p.normedBumpL ENNReal.one_ne_top (φ m) wM) :
          EuclideanSpace ℝ (Fin (d + 2)) → ℝ) =ᵐ[volume]
        fun x ↦ fderiv ℝ (Φ m : EuclideanSpace ℝ (Fin (d + 2)) → ℝ) x
          (EuclideanSpace.single i 1) := fun m i ↦ by
    rw [← hΦ m]
    exact (ofTestFunctionₗ_partialDeriv_ae (q := 1) (Φ m) i).filter_mono hae_top
  refine ⟨Φ, ?_, ?_, ?_⟩
  · intro r hr
    let pr : ℝ≥0∞ := ENNReal.ofReal r
    have hpr1 : 1 ≤ pr := ENNReal.one_le_ofReal.2 hr
    have : Fact (1 ≤ pr) := ⟨hpr1⟩
    have : IsFiniteMeasure (volume.restrict (E : Set (EuclideanSpace ℝ (Fin (d + 2))))) :=
      isFiniteMeasure_restrict.2 hEb.measure_lt_top.ne
    have huM_bdd : MemLp (W1p.value uM) pr (volume.restrict E) := by
      refine MemLp.of_bound (Lp.aestronglyMeasurable _) B ?_
      filter_upwards [W1p.value_clamp_ae ENNReal.one_ne_top (neg_nonpos.mpr hB) hB u] with x hx
      rw [hx, Real.norm_eq_abs, abs_le]
      exact ⟨le_min (le_max_right _ _) (by linarith), min_le_right _ _⟩
    have hwM_mem : MemLp (W1p.value wM) pr volume := by
      have hind : MemLp ((E : Set _).indicator (W1p.value uM : _ → ℝ)) pr volume := by
        rw [memLp_indicator_iff_restrict E.isOpen.measurableSet.nullMeasurableSet]
        exact huM_bdd
      exact hind.ae_eq hval_wM.symm
    have hΦ_conv : ∀ m : ℕ, (Φ m : EuclideanSpace ℝ (Fin (d + 2)) → ℝ) =ᵐ[volume]
        (φ m).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (W1p.value wM : _ → ℝ) :=
      fun m ↦ by
        have hv1 : (W1p.value (W1p.normedBumpL ENNReal.one_ne_top (φ m) wM) : _ → ℝ) =ᵐ[volume]
            (Φ m : _ → ℝ) := by
          rw [← hΦ m]
          exact W1p.value_ofTestFunctionₗ_top_ae (p := 1) (Φ m)
        have hv2 := normedBumpLp_ae_eq_convolution (F := ℝ)
          (mu := volume.restrict ((⊤ : Opens (EuclideanSpace ℝ (Fin (d + 2)))) : Set _))
          ENNReal.one_ne_top (φ m) (Lp.memLp (W1p.value wM))
        rw [Lp.toLp_coeFn] at hv2
        have hv3 : (W1p.value (W1p.normedBumpL ENNReal.one_ne_top (φ m) wM) : _ → ℝ) =ᵐ[volume]
            (φ m).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
              (W1p.value wM : _ → ℝ) := by
          rw [W1p.value_normedBumpL]
          filter_upwards [hv2.filter_mono hae_top] with x hx
          simpa [hμ_top] using hx
        exact hv1.symm.trans hv3
    have hsub := tendsto_eLpNorm_normed_convolution_sub (p := pr) ENNReal.ofReal_ne_top
      hφ_lim hwM_mem
    have hΦ_mem : ∀ m : ℕ, MemLp (Φ m : EuclideanSpace ℝ (Fin (d + 2)) → ℝ) pr volume := fun m ↦
      (Φ m).contDiff.continuous.memLp_of_hasCompactSupport (Φ m).hasCompactSupport
    have hLp_lim : Tendsto (fun m ↦ (hΦ_mem m).toLp (Φ m : _ → ℝ)) atTop
        (𝓝 (hwM_mem.toLp (W1p.value wM))) := by
      rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
      refine hsub.congr' (Filter.Eventually.of_forall fun m ↦ eLpNorm_congr_ae ?_)
      filter_upwards [hΦ_conv m, (hΦ_mem m).coeFn_toLp, hwM_mem.coeFn_toLp] with x h1 h2 h3
      change ((φ m).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
          (W1p.value wM : _ → ℝ)) x - (W1p.value wM : _ → ℝ) x =
        ((hΦ_mem m).toLp (Φ m : _ → ℝ)) x - (hwM_mem.toLp (W1p.value wM)) x
      rw [← h1, h2, h3]
    have henorm_lim := (continuous_eNorm.tendsto _).comp hLp_lim
    have heq_target : ‖hwM_mem.toLp (W1p.value wM)‖ₑ =
        eLpNorm (W1p.value uM) pr (volume.restrict E) := by
      rw [Lp.eNorm_toLp, eLpNorm_congr_ae hval_wM,
        eLpNorm_indicator_eq_eLpNorm_restrict E.isOpen.measurableSet.nullMeasurableSet]
    exact Filter.Tendsto.congr'
      (Filter.Eventually.of_forall fun m ↦ Lp.eNorm_toLp (hΦ_mem m))
      (heq_target ▸ henorm_lim)
  · intro m i
    have hwM_pd1 : MemLp (partialDeriv i wM) 1 volume := by
      have h := Lp.memLp (partialDeriv i wM)
      exact h.mono_measure (le_of_eq hμ_top.symm)
    calc eLpNorm (fun x ↦ fderiv ℝ (Φ m : _ → ℝ) x (EuclideanSpace.single i 1)) 1 volume
        = eLpNorm (partialDeriv i (W1p.normedBumpL ENNReal.one_ne_top (φ m) wM)) 1 volume :=
          eLpNorm_congr_ae (hpd_Φ m i).symm
      _ ≤ eLpNorm (partialDeriv i wM) 1 volume :=
          eLpNorm_partialDeriv_normedBumpL_le (φ m) i le_rfl ENNReal.one_ne_top wM hwM_pd1
      _ = eLpNorm (partialDeriv i uM) 1 (volume.restrict E) := by
          rw [eLpNorm_congr_ae (hpd_wM i),
            eLpNorm_indicator_eq_eLpNorm_restrict E.isOpen.measurableSet.nullMeasurableSet]
      _ ≤ eLpNorm (partialDeriv i u) 1 (volume.restrict E) :=
          eLpNorm_mono_ae (Lp.aestronglyMeasurable _)
            ((hpd_uM_le i).mono fun _ hx ↦ by simpa [Real.norm_eq_abs] using hx)
  · intro m i
    let pri : ℝ≥0∞ := ENNReal.ofReal (p i)
    have hpri1 : 1 ≤ pri := ENNReal.one_le_ofReal.2 (hp1 i).le
    have huM_pdi : MemLp (partialDeriv i uM) pri (volume.restrict E) :=
      (hu.memLp_partialDeriv i).of_le (Lp.aestronglyMeasurable _)
        ((hpd_uM_le i).mono fun _ hx ↦ by simpa [Real.norm_eq_abs] using hx)
    have hwM_pdi : MemLp (partialDeriv i wM) pri volume := by
      have hind : MemLp ((E : Set _).indicator (partialDeriv i uM : _ → ℝ)) pri volume := by
        rw [memLp_indicator_iff_restrict E.isOpen.measurableSet.nullMeasurableSet]
        exact huM_pdi
      exact hind.ae_eq (hpd_wM i).symm
    calc eLpNorm (fun x ↦ fderiv ℝ (Φ m : _ → ℝ) x (EuclideanSpace.single i 1)) pri volume
        = eLpNorm (partialDeriv i (W1p.normedBumpL ENNReal.one_ne_top (φ m) wM)) pri volume :=
          eLpNorm_congr_ae (hpd_Φ m i).symm
      _ ≤ eLpNorm (partialDeriv i wM) pri volume :=
          eLpNorm_partialDeriv_normedBumpL_le (φ m) i hpri1 ENNReal.ofReal_ne_top wM hwM_pdi
      _ = eLpNorm (partialDeriv i uM) pri (volume.restrict E) := by
          rw [eLpNorm_congr_ae (hpd_wM i),
            eLpNorm_indicator_eq_eLpNorm_restrict E.isOpen.measurableSet.nullMeasurableSet]
      _ ≤ eLpNorm (partialDeriv i u) pri (volume.restrict E) :=
          eLpNorm_mono_ae (Lp.aestronglyMeasurable _)
            ((hpd_uM_le i).mono fun _ hx ↦ by simpa [Real.norm_eq_abs] using hx)

private lemma clamp_eLpNorm_troisiExponent_le {d : ℕ}
    {E : Opens (EuclideanSpace ℝ (Fin (d + 2)))}
    (hEne : (E : Set (EuclideanSpace ℝ (Fin (d + 2)))).Nonempty)
    (hEb : Bornology.IsBounded (E : Set (EuclideanSpace ℝ (Fin (d + 2)))))
    {p : Fin (d + 2) → ℝ} (hp1 : ∀ i, 1 < p i) (hpsum : ∑ i : Fin (d + 2), (p i)⁻¹ = 1)
    {u : W1p (volume : Measure (EuclideanSpace ℝ (Fin (d + 2)))) E 1}
    (hu : MemAnisotropicW1p0 E p u) {B : ℝ} (hB : 0 ≤ B) (k : ℕ) :
    eLpNorm (W1p.value (W1p.clamp ENNReal.one_ne_top (neg_nonpos.mpr hB) hB u))
        (ENNReal.ofReal (troisiExponent (d + 2) k)) (volume.restrict E) ≤
      ENNReal.ofReal (troisiIterConst (d + 2) p k) *
        (volume (E : Set (EuclideanSpace ℝ (Fin (d + 2))))) ^
          (1 / troisiExponent (d + 2) k) *
        ∏ i : Fin (d + 2),
          eLpNorm (partialDeriv i u) (ENNReal.ofReal (p i)) (volume.restrict E) ^
            (((d + 2 : ℕ) : ℝ)⁻¹) := by
  set uM := W1p.clamp ENNReal.one_ne_top (neg_nonpos.mpr hB) hB u
  have hN : 2 ≤ d + 2 := by omega
  have hvol_pos : 0 < volume (E : Set (EuclideanSpace ℝ (Fin (d + 2)))) :=
    E.isOpen.measure_pos volume hEne
  have hvol_top : volume (E : Set (EuclideanSpace ℝ (Fin (d + 2)))) ≠ ⊤ := hEb.measure_lt_top.ne
  have hrestr_univ : (volume.restrict (E : Set (EuclideanSpace ℝ (Fin (d + 2))))) Set.univ =
      volume (E : Set (EuclideanSpace ℝ (Fin (d + 2)))) :=
    Measure.restrict_apply_univ (E : Set (EuclideanSpace ℝ (Fin (d + 2))))
  let A : ℝ≥0∞ := ∏ i : Fin (d + 2),
    eLpNorm (partialDeriv i u) (ENNReal.ofReal (p i)) (volume.restrict E) ^
      (((d + 2 : ℕ) : ℝ)⁻¹)
  have hA_top : A ≠ ⊤ := ENNReal.prod_ne_top fun i _ ↦
    ENNReal.rpow_ne_top_of_nonneg (by positivity) (hu.memLp_partialDeriv i).eLpNorm_lt_top.ne
  obtain ⟨Φ, hΦ_lim, hΦ_pd1, hΦ_pdp⟩ := clamped_mollified_approx hEb hp1 hu hB
  induction k with
  | zero =>
    rw [troisiExponent_zero, ENNReal.ofReal_one, troisiIterConst_zero, div_one, ENNReal.rpow_one]
    let q0 : ℝ := (d + 2 : ℝ) / (d + 1 : ℝ)
    have hq0_ge1 : 1 ≤ q0 := by dsimp [q0]; rw [one_le_div (by positivity)]; linarith
    have hm_bound : ∀ m : ℕ, eLpNorm (Φ m : _ → ℝ) (ENNReal.ofReal q0) volume ≤
        ENNReal.ofReal (1 / 2) *
          ∏ i : Fin (d + 2),
            eLpNorm (partialDeriv i u) 1 (volume.restrict E) ^ (((d + 2 : ℕ) : ℝ)⁻¹) :=
      fun m ↦ by
        have hb := smooth_base_eLpNorm_le ((Φ m).contDiff.of_le (by simp))
          (Φ m).hasCompactSupport hp1 hpsum
        have hcast : ((d + 2 : ℕ) : ℝ) = (d + 2 : ℝ) := by push_cast; ring
        rw [hcast]
        refine hb.trans ?_
        gcongr with i
        exact hΦ_pd1 m i
    have huM_q0 : eLpNorm (W1p.value uM) (ENNReal.ofReal q0) (volume.restrict E) ≤
        ENNReal.ofReal (1 / 2) *
          ∏ i : Fin (d + 2),
            eLpNorm (partialDeriv i u) 1 (volume.restrict E) ^ (((d + 2 : ℕ) : ℝ)⁻¹) :=
      le_of_tendsto (hΦ_lim hq0_ge1) (Filter.Eventually.of_forall hm_bound)
    have hhold_uM := eLpNorm_le_eLpNorm_mul_rpow_measure_univ
      (ENNReal.one_le_ofReal.2 hq0_ge1) (Lp.aestronglyMeasurable (W1p.value uM))
    rw [hrestr_univ, ENNReal.toReal_one, ENNReal.toReal_ofReal (zero_lt_one.trans_le hq0_ge1).le]
      at hhold_uM
    have hexp_uM : 1 / (1 : ℝ) - 1 / q0 = (((d + 2 : ℕ) : ℝ)⁻¹) := by
      dsimp [q0]; push_cast; field_simp; ring
    rw [hexp_uM] at hhold_uM
    have hpd_hold : ∏ i : Fin (d + 2),
          eLpNorm (partialDeriv i u) 1 (volume.restrict E) ^ (((d + 2 : ℕ) : ℝ)⁻¹) ≤
        A * volume (E : Set (EuclideanSpace ℝ (Fin (d + 2)))) ^
          ((d + 1 : ℝ) / ((d + 2 : ℕ) : ℝ)) := by
      have hi : ∀ i : Fin (d + 2),
          eLpNorm (partialDeriv i u) 1 (volume.restrict E) ^ (((d + 2 : ℕ) : ℝ)⁻¹) ≤
            eLpNorm (partialDeriv i u) (ENNReal.ofReal (p i)) (volume.restrict E) ^
                (((d + 2 : ℕ) : ℝ)⁻¹) *
              volume (E : Set (EuclideanSpace ℝ (Fin (d + 2)))) ^
                ((1 - (p i)⁻¹) * (((d + 2 : ℕ) : ℝ)⁻¹)) := fun i ↦ by
        have hpi_pos : 0 < p i := zero_lt_one.trans (hp1 i)
        have hh := eLpNorm_le_eLpNorm_mul_rpow_measure_univ
          (ENNReal.one_le_ofReal.2 (hp1 i).le) (Lp.aestronglyMeasurable (partialDeriv i u))
        rw [hrestr_univ, ENNReal.toReal_one, ENNReal.toReal_ofReal hpi_pos.le, div_one,
          one_div] at hh
        exact (ENNReal.rpow_le_rpow hh (by positivity)).trans_eq
          (by rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul])
      calc ∏ i : Fin (d + 2),
              eLpNorm (partialDeriv i u) 1 (volume.restrict E) ^ (((d + 2 : ℕ) : ℝ)⁻¹)
          ≤ ∏ i : Fin (d + 2),
              (eLpNorm (partialDeriv i u) (ENNReal.ofReal (p i)) (volume.restrict E) ^
                  (((d + 2 : ℕ) : ℝ)⁻¹) *
                volume (E : Set (EuclideanSpace ℝ (Fin (d + 2)))) ^
                  ((1 - (p i)⁻¹) * (((d + 2 : ℕ) : ℝ)⁻¹))) :=
            Finset.prod_le_prod fun i _ ↦ hi i
        _ = A * ∏ i : Fin (d + 2),
              volume (E : Set (EuclideanSpace ℝ (Fin (d + 2)))) ^
                ((1 - (p i)⁻¹) * (((d + 2 : ℕ) : ℝ)⁻¹)) :=
            Finset.prod_mul_distrib
        _ = A * volume (E : Set (EuclideanSpace ℝ (Fin (d + 2)))) ^
              ((d + 1 : ℝ) / ((d + 2 : ℕ) : ℝ)) := by
            congr 1
            rw [← ennreal_rpow_sum_pos Finset.univ Finset.univ_nonempty _ hvol_top
              (fun i _ ↦ mul_pos (sub_pos.mpr (inv_lt_one_of_one_lt₀ (hp1 i))) (by positivity))]
            congr 1
            rw [← Finset.sum_mul, Finset.sum_sub_distrib]
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              mul_one, hpsum]
            push_cast; ring
    calc eLpNorm (W1p.value uM) 1 (volume.restrict E)
        ≤ eLpNorm (W1p.value uM) (ENNReal.ofReal q0) (volume.restrict E) *
            volume (E : Set (EuclideanSpace ℝ (Fin (d + 2)))) ^ (((d + 2 : ℕ) : ℝ)⁻¹) := hhold_uM
      _ ≤ (ENNReal.ofReal (1 / 2) * (A * volume (E : Set (EuclideanSpace ℝ (Fin (d + 2)))) ^
            (((d + 1 : ℝ) / ((d + 2 : ℕ) : ℝ))))) *
            volume (E : Set (EuclideanSpace ℝ (Fin (d + 2)))) ^ (((d + 2 : ℕ) : ℝ)⁻¹) :=
          mul_le_mul_left (huM_q0.trans (mul_le_mul_right hpd_hold _)) _
      _ = ENNReal.ofReal (1 / 2) *
            (volume (E : Set (EuclideanSpace ℝ (Fin (d + 2)))) ^
                (((d + 1 : ℝ) / ((d + 2 : ℕ) : ℝ))) *
              volume (E : Set (EuclideanSpace ℝ (Fin (d + 2)))) ^ (((d + 2 : ℕ) : ℝ)⁻¹)) *
            A := by ring
      _ = ENNReal.ofReal (1 / 2) * volume (E : Set (EuclideanSpace ℝ (Fin (d + 2)))) * A := by
          rw [← ENNReal.rpow_add _ _ hvol_pos.ne' hvol_top]
          have hexp : (d + 1 : ℝ) / ((d + 2 : ℕ) : ℝ) + (((d + 2 : ℕ) : ℝ)⁻¹) = 1 := by
            push_cast; field_simp; ring
          rw [hexp, ENNReal.rpow_one]
  | succ k ih =>
    let R : ℝ := troisiExponent (d + 2) k
    let Q : ℝ := troisiExponent (d + 2) (k + 1)
    have hR_ge1 : 1 ≤ R := one_le_troisiExponent hN k
    have hR_pos : 0 < R := zero_lt_one.trans_le hR_ge1
    have hQ_ge1 : 1 ≤ Q := one_le_troisiExponent hN (k + 1)
    have hQ_pos : 0 < Q := zero_lt_one.trans_le hQ_ge1
    have hQ_eq : Q = R + (d + 2 : ℝ) / (d + 1 : ℝ) := by
      dsimp [Q, R]; rw [troisiExponent_succ]; congr 2 <;> push_cast <;> ring
    let t : Fin (d + 2) → ℝ := fun i ↦ 1 + R * (1 - (p i)⁻¹)
    let Kconst : ℝ := (∏ i : Fin (d + 2), t i / 2) ^ (1 / (d + 1 : ℝ))
    have hK_pos : 0 < Kconst := by
      refine Real.rpow_pos_of_pos (Finset.prod_pos fun i _ ↦ ?_) _
      have : 0 < 1 - (p i)⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ (hp1 i))
      dsimp [t]; positivity
    have hm_step : ∀ m : ℕ, eLpNorm (Φ m : _ → ℝ) (ENNReal.ofReal Q) volume ^ Q ≤
        (ENNReal.ofReal Kconst * A ^ ((d + 2 : ℝ) / (d + 1 : ℝ))) *
          eLpNorm (Φ m : _ → ℝ) (ENNReal.ofReal R) volume ^ R := fun m ↦ by
      have hs := smooth_step_eLpNorm_rpow_le ((Φ m).contDiff.of_le (by simp))
        (Φ m).hasCompactSupport hp1 hpsum hR_ge1
      rw [← hQ_eq] at hs
      refine hs.trans ?_
      have hcast : ((d + 2 : ℝ)⁻¹) = (((d + 2 : ℕ) : ℝ)⁻¹) := by push_cast; ring
      have hprod_le : ∏ j : Fin (d + 2),
            eLpNorm (fun x ↦ fderiv ℝ (Φ m : _ → ℝ) x (EuclideanSpace.single j 1))
              (ENNReal.ofReal (p j)) volume ^ ((d + 2 : ℝ)⁻¹) ≤ A :=
        Finset.prod_le_prod fun j _ ↦ by
          rw [hcast]
          exact ENNReal.rpow_le_rpow (hΦ_pdp m j) (by positivity)
      have hpow_le : (∏ j : Fin (d + 2),
            eLpNorm (fun x ↦ fderiv ℝ (Φ m : _ → ℝ) x (EuclideanSpace.single j 1))
              (ENNReal.ofReal (p j)) volume ^ ((d + 2 : ℝ)⁻¹)) ^ ((d + 2 : ℝ) / (d + 1 : ℝ)) ≤
          A ^ ((d + 2 : ℝ) / (d + 1 : ℝ)) :=
        ENNReal.rpow_le_rpow hprod_le (div_nonneg (by positivity) (by positivity))
      exact mul_le_mul_left (mul_le_mul_right hpow_le _) _
    have hcoef_top : ENNReal.ofReal Kconst * A ^ ((d + 2 : ℝ) / (d + 1 : ℝ)) ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.rpow_ne_top_of_nonneg (by positivity) hA_top)
    have hlhs_m : Tendsto (fun m ↦ eLpNorm (Φ m : _ → ℝ) (ENNReal.ofReal Q) volume ^ Q) atTop
        (𝓝 (eLpNorm (W1p.value uM) (ENNReal.ofReal Q) (volume.restrict E) ^ Q)) :=
      (ENNReal.continuous_rpow_const.tendsto _).comp (hΦ_lim hQ_ge1)
    have hrhs_m : Tendsto
        (fun m ↦ (ENNReal.ofReal Kconst * A ^ ((d + 2 : ℝ) / (d + 1 : ℝ))) *
          eLpNorm (Φ m : _ → ℝ) (ENNReal.ofReal R) volume ^ R) atTop
        (𝓝 ((ENNReal.ofReal Kconst * A ^ ((d + 2 : ℝ) / (d + 1 : ℝ))) *
          eLpNorm (W1p.value uM) (ENNReal.ofReal R) (volume.restrict E) ^ R)) :=
      ENNReal.Tendsto.const_mul
        ((ENNReal.continuous_rpow_const.tendsto _).comp (hΦ_lim hR_ge1))
        (Or.inr hcoef_top)
    have huM_step : eLpNorm (W1p.value uM) (ENNReal.ofReal Q) (volume.restrict E) ^ Q ≤
        (ENNReal.ofReal Kconst * A ^ ((d + 2 : ℝ) / (d + 1 : ℝ))) *
          eLpNorm (W1p.value uM) (ENNReal.ofReal R) (volume.restrict E) ^ R :=
      le_of_tendsto_of_tendsto hlhs_m hrhs_m (Filter.Eventually.of_forall hm_step)
    have hCk_pos : 0 < troisiIterConst (d + 2) p k := troisiIterConst_pos hN hp1 k
    have hA_combine : A ^ ((d + 2 : ℝ) / (d + 1 : ℝ)) * A ^ R = A ^ Q := by
      rcases eq_or_ne A 0 with hA0 | hA0
      · rw [hA0, ENNReal.zero_rpow_of_pos (by positivity), zero_mul,
          ENNReal.zero_rpow_of_pos hQ_pos]
      · rw [← ENNReal.rpow_add _ _ hA0 hA_top, hQ_eq, add_comm]
    have hC_combine : ENNReal.ofReal Kconst * ENNReal.ofReal (troisiIterConst (d + 2) p k) ^ R =
        ENNReal.ofReal (troisiIterConst (d + 2) p (k + 1)) ^ Q := by
      have hr1 : ENNReal.ofReal (troisiIterConst (d + 2) p k) ^ R =
          ENNReal.ofReal (troisiIterConst (d + 2) p k ^ R) := by
        rw [← ENNReal.ofReal_rpow_of_pos hCk_pos]
      have hr2 : ENNReal.ofReal (troisiIterConst (d + 2) p (k + 1)) ^ Q =
          ENNReal.ofReal (troisiIterConst (d + 2) p (k + 1) ^ Q) := by
        rw [← ENNReal.ofReal_rpow_of_pos (troisiIterConst_pos hN hp1 (k + 1))]
      rw [hr1, hr2, ← ENNReal.ofReal_mul hK_pos.le]
      congr 1
      have hNsub : (((d + 2 : ℕ) : ℝ) - 1) = (d + 1 : ℝ) := by push_cast; ring
      have hprod_nonneg : 0 ≤ (∏ i : Fin (d + 2), t i / 2) ^ (1 / (d + 1 : ℝ)) *
          troisiIterConst (d + 2) p k ^ R :=
        mul_nonneg (Real.rpow_nonneg (Finset.prod_nonneg fun i _ ↦ by
          have : 0 ≤ 1 - (p i)⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ (hp1 i).le)
          dsimp [t]; positivity) _) (Real.rpow_nonneg hCk_pos.le _)
      change Kconst * troisiIterConst (d + 2) p k ^ R = troisiIterConst (d + 2) p (k + 1) ^ Q
      rw [troisiIterConst_succ]
      dsimp only [Kconst, t, R]
      rw [← hNsub, ← Real.rpow_mul (by
        refine mul_nonneg (Real.rpow_nonneg (Finset.prod_nonneg fun i _ ↦ ?_) _)
          (Real.rpow_nonneg hCk_pos.le _)
        have : 0 ≤ 1 - (p i)⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ (hp1 i).le)
        positivity)]
      have hmul : 1 / troisiExponent (d + 2) (k + 1) * Q = 1 := one_div_mul_cancel hQ_pos.ne'
      rw [hmul, Real.rpow_one]
    have hQ_pow : eLpNorm (W1p.value uM) (ENNReal.ofReal Q) (volume.restrict E) ^ Q ≤
        (ENNReal.ofReal (troisiIterConst (d + 2) p (k + 1)) *
          volume (E : Set (EuclideanSpace ℝ (Fin (d + 2)))) ^ (1 / Q) * A) ^ Q := by
      have hih_pow : eLpNorm (W1p.value uM) (ENNReal.ofReal R) (volume.restrict E) ^ R ≤
          (ENNReal.ofReal (troisiIterConst (d + 2) p k) *
            volume (E : Set (EuclideanSpace ℝ (Fin (d + 2)))) ^ (1 / R) * A) ^ R :=
        ENNReal.rpow_le_rpow ih hR_pos.le
      calc eLpNorm (W1p.value uM) (ENNReal.ofReal Q) (volume.restrict E) ^ Q
          ≤ (ENNReal.ofReal Kconst * A ^ ((d + 2 : ℝ) / (d + 1 : ℝ))) *
              (ENNReal.ofReal (troisiIterConst (d + 2) p k) *
                volume (E : Set (EuclideanSpace ℝ (Fin (d + 2)))) ^ (1 / R) * A) ^ R :=
            huM_step.trans (mul_le_mul_right hih_pow _)
        _ = (ENNReal.ofReal Kconst * ENNReal.ofReal (troisiIterConst (d + 2) p k) ^ R) *
              volume (E : Set (EuclideanSpace ℝ (Fin (d + 2)))) *
              (A ^ ((d + 2 : ℝ) / (d + 1 : ℝ)) * A ^ R) := by
            rw [ENNReal.mul_rpow_of_nonneg _ _ hR_pos.le,
              ENNReal.mul_rpow_of_nonneg _ _ hR_pos.le, ← ENNReal.rpow_mul,
              one_div_mul_cancel hR_pos.ne', ENNReal.rpow_one]
            ring
        _ = ENNReal.ofReal (troisiIterConst (d + 2) p (k + 1)) ^ Q *
              (volume (E : Set (EuclideanSpace ℝ (Fin (d + 2)))) ^ (1 / Q)) ^ Q * A ^ Q := by
            rw [hC_combine, hA_combine, ← ENNReal.rpow_mul, one_div_mul_cancel hQ_pos.ne',
              ENNReal.rpow_one]
        _ = (ENNReal.ofReal (troisiIterConst (d + 2) p (k + 1)) *
              volume (E : Set (EuclideanSpace ℝ (Fin (d + 2)))) ^ (1 / Q) * A) ^ Q := by
            rw [ENNReal.mul_rpow_of_nonneg _ _ hQ_pos.le,
              ENNReal.mul_rpow_of_nonneg _ _ hQ_pos.le]
    calc eLpNorm (W1p.value uM) (ENNReal.ofReal Q) (volume.restrict E)
        = (eLpNorm (W1p.value uM) (ENNReal.ofReal Q) (volume.restrict E) ^ Q) ^ (1 / Q) := by
          rw [← ENNReal.rpow_mul, mul_one_div_cancel hQ_pos.ne', ENNReal.rpow_one]
      _ ≤ ((ENNReal.ofReal (troisiIterConst (d + 2) p (k + 1)) *
            volume (E : Set (EuclideanSpace ℝ (Fin (d + 2)))) ^ (1 / Q) * A) ^ Q) ^ (1 / Q) :=
          ENNReal.rpow_le_rpow hQ_pow (div_nonneg zero_le_one hQ_pos.le)
      _ = ENNReal.ofReal (troisiIterConst (d + 2) p (k + 1)) *
            volume (E : Set (EuclideanSpace ℝ (Fin (d + 2)))) ^ (1 / Q) * A := by
          rw [← ENNReal.rpow_mul, mul_one_div_cancel hQ_pos.ne', ENNReal.rpow_one]

/-- **Repaired Troisi–Ven-Tuan anisotropic Sobolev embedding** at the critical borderline
`∑ i, (p i)⁻¹ = 1` (`2 ≤ N`, `∀ i, 1 < p i`, `1 ≤ q`): on any bounded open set
`E ⊆ EuclideanSpace ℝ (Fin N)` (with no boundary regularity assumed), every
`u ∈ W^{1,p}_0(E)` belongs to `L^q(E)` and satisfies
`‖u‖_{L^q(E)} ≤ troisiConst N p q * |E|^{1 / q} * ∏ i, ‖∂_i u‖_{L^{p_i}(E)}^{1 / N}`. -/
theorem MemAnisotropicW1p0.memLp_and_eLpNorm_le {N : ℕ} (hN : 2 ≤ N)
    {E : Opens (EuclideanSpace ℝ (Fin N))}
    (hEb : Bornology.IsBounded (E : Set (EuclideanSpace ℝ (Fin N))))
    {p : Fin N → ℝ} (hp1 : ∀ i, 1 < p i) (hpsum : ∑ i : Fin N, (p i)⁻¹ = 1)
    {q : ℝ} (hq : 1 ≤ q)
    {u : W1p (volume : Measure (EuclideanSpace ℝ (Fin N))) E 1}
    (hu : MemAnisotropicW1p0 E p u) :
    MemLp (W1p.value u) (ENNReal.ofReal q)
      ((volume : Measure (EuclideanSpace ℝ (Fin N))).restrict E) ∧
    eLpNorm (W1p.value u) (ENNReal.ofReal q)
        ((volume : Measure (EuclideanSpace ℝ (Fin N))).restrict E) ≤
      ENNReal.ofReal (troisiConst N p q) *
        (volume (E : Set (EuclideanSpace ℝ (Fin N)))) ^ (1 / q) *
        ∏ i : Fin N,
          eLpNorm (partialDeriv i u) (ENNReal.ofReal (p i))
            ((volume : Measure (EuclideanSpace ℝ (Fin N))).restrict E) ^ ((N : ℝ)⁻¹) := by
  rcases (E : Set (EuclideanSpace ℝ (Fin N))).eq_empty_or_nonempty with hE0 | hEne
  · have hμ0 : (volume : Measure (EuclideanSpace ℝ (Fin N))).restrict (E : Set _) = 0 := by
      rw [hE0, Measure.restrict_empty]
    have h0 : eLpNorm (W1p.value u : _ → ℝ) (ENNReal.ofReal q) (volume.restrict E) = 0 := by
      simp [hμ0]
    exact ⟨(memLp_iff_eLpNorm_of_ne_zero
      (ENNReal.ofReal_pos.mpr (zero_lt_one.trans_le hq)).ne').2
      (h0.symm ▸ ENNReal.zero_lt_top), h0.symm ▸ bot_le⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hN
  have hvol_pos : 0 < volume (E : Set (EuclideanSpace ℝ (Fin (d + 2)))) :=
    E.isOpen.measure_pos volume hEne
  have hvol_top : volume (E : Set (EuclideanSpace ℝ (Fin (d + 2)))) ≠ ⊤ := hEb.measure_lt_top.ne
  have hq_pos : 0 < q := zero_lt_one.trans_le hq
  let k : ℕ := ⌈q⌉₊
  let Rk : ℝ := troisiExponent (d + 2) k
  have hq_le_Rk : q ≤ Rk := le_troisiExponent_ceil hN q
  have hRk_pos : 0 < Rk := hq_pos.trans_le hq_le_Rk
  let A : ℝ≥0∞ := ∏ i : Fin (d + 2),
    eLpNorm (partialDeriv i u) (ENNReal.ofReal (p i)) (volume.restrict E) ^
      (((d + 2 : ℕ) : ℝ)⁻¹)
  let Bnd : ℝ≥0∞ :=
    ENNReal.ofReal (troisiConst (d + 2) p q) *
      volume (E : Set (EuclideanSpace ℝ (Fin (d + 2)))) ^ (1 / q) * A
  let uClamp : ℕ → W1p volume E 1 := fun M ↦
    W1p.clamp ENNReal.one_ne_top (neg_nonpos.mpr (by positivity : (0 : ℝ) ≤ (M + 1 : ℝ)))
      (by positivity : (0 : ℝ) ≤ (M + 1 : ℝ)) u
  have huM_q : ∀ M : ℕ,
      eLpNorm (W1p.value (uClamp M)) (ENNReal.ofReal q) (volume.restrict E) ≤ Bnd := fun M ↦ by
    have hRk_bound := clamp_eLpNorm_troisiExponent_le hEne hEb hp1 hpsum hu
      (by positivity : (0 : ℝ) ≤ (M + 1 : ℝ)) k
    have hhold := eLpNorm_le_eLpNorm_mul_rpow_measure_univ
      (ENNReal.ofReal_le_ofReal hq_le_Rk) (Lp.aestronglyMeasurable (W1p.value (uClamp M)))
    rw [Measure.restrict_apply_univ (E : Set (EuclideanSpace ℝ (Fin (d + 2)))),
      ENNReal.toReal_ofReal hq_pos.le, ENNReal.toReal_ofReal hRk_pos.le] at hhold
    have h1 : eLpNorm (W1p.value (uClamp M)) (ENNReal.ofReal Rk) (volume.restrict E) *
          volume (E : Set (EuclideanSpace ℝ (Fin (d + 2)))) ^ (1 / q - 1 / Rk) ≤
        (ENNReal.ofReal (troisiIterConst (d + 2) p k) *
          volume (E : Set (EuclideanSpace ℝ (Fin (d + 2)))) ^ (1 / Rk) * A) *
            volume (E : Set (EuclideanSpace ℝ (Fin (d + 2)))) ^ (1 / q - 1 / Rk) :=
      mul_le_mul_left hRk_bound _
    have h2 : (ENNReal.ofReal (troisiIterConst (d + 2) p k) *
          volume (E : Set (EuclideanSpace ℝ (Fin (d + 2)))) ^ (1 / Rk) * A) *
            volume (E : Set (EuclideanSpace ℝ (Fin (d + 2)))) ^ (1 / q - 1 / Rk) = Bnd := by
      calc (ENNReal.ofReal (troisiIterConst (d + 2) p k) *
              volume (E : Set (EuclideanSpace ℝ (Fin (d + 2)))) ^ (1 / Rk) * A) *
                volume (E : Set (EuclideanSpace ℝ (Fin (d + 2)))) ^ (1 / q - 1 / Rk)
          = ENNReal.ofReal (troisiConst (d + 2) p q) *
              (volume (E : Set (EuclideanSpace ℝ (Fin (d + 2)))) ^ (1 / Rk) *
                volume (E : Set (EuclideanSpace ℝ (Fin (d + 2)))) ^ (1 / q - 1 / Rk)) * A := by
              rw [troisiConst_def]; ring
        _ = Bnd := by
            dsimp [Bnd]; rw [← ENNReal.rpow_add _ _ hvol_pos.ne' hvol_top, add_sub_cancel]
    exact hhold.trans (h1.trans_eq h2)
  have hae_lim : ∀ᵐ x ∂volume.restrict E,
      ‖W1p.value u x‖ₑ ^ q = liminf (fun M : ℕ ↦ ‖W1p.value (uClamp M) x‖ₑ ^ q) atTop := by
    filter_upwards [ae_all_iff.2 fun M : ℕ ↦
      W1p.value_clamp_ae ENNReal.one_ne_top
        (neg_nonpos.mpr (by positivity : (0 : ℝ) ≤ (M + 1 : ℝ)))
        (by positivity : (0 : ℝ) ≤ (M + 1 : ℝ)) u] with x hx
    symm
    refine Tendsto.liminf_eq (tendsto_const_nhds.congr' ?_)
    filter_upwards [eventually_ge_atTop ⌈|W1p.value u x|⌉₊] with M hM
    have hle : |W1p.value u x| ≤ (M + 1 : ℝ) := by
      have : |W1p.value u x| ≤ (M : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hM)
      linarith
    have heq : min (max (W1p.value u x) (-(M + 1 : ℝ))) (M + 1 : ℝ) = W1p.value u x := by
      rw [max_eq_left (by linarith [neg_abs_le (W1p.value u x)]),
        min_eq_left (by linarith [le_abs_self (W1p.value u x)])]
    rw [hx M, heq]
  have hmeas_M : ∀ M : ℕ,
      AEMeasurable (fun x ↦ ‖W1p.value (uClamp M) x‖ₑ ^ q) (volume.restrict E) := fun M ↦
    (Lp.aestronglyMeasurable (W1p.value (uClamp M))).eNorm.pow_const q
  have hfatou : ∫⁻ x, ‖W1p.value u x‖ₑ ^ q ∂(volume.restrict E) ≤ Bnd ^ q := by
    calc ∫⁻ x, ‖W1p.value u x‖ₑ ^ q ∂(volume.restrict E)
        = ∫⁻ x, liminf (fun M : ℕ ↦ ‖W1p.value (uClamp M) x‖ₑ ^ q) atTop ∂(volume.restrict E) :=
          lintegral_congr_ae hae_lim
      _ ≤ liminf (fun M : ℕ ↦ ∫⁻ x, ‖W1p.value (uClamp M) x‖ₑ ^ q ∂(volume.restrict E)) atTop :=
          lintegral_liminf_le' hmeas_M
      _ ≤ Bnd ^ q := by
          refine liminf_le_of_frequently_le' (Frequently.of_forall fun M ↦ ?_)
          have hM_eq : ∫⁻ x, ‖W1p.value (uClamp M) x‖ₑ ^ q ∂(volume.restrict E) =
              eLpNorm (W1p.value (uClamp M)) (ENNReal.ofReal q) (volume.restrict E) ^ q := by
            rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 hq_pos).ne'
              ENNReal.ofReal_ne_top (Lp.aestronglyMeasurable _),
              ENNReal.toReal_ofReal hq_pos.le, ← ENNReal.rpow_mul,
              one_div_mul_cancel hq_pos.ne', ENNReal.rpow_one]
          rw [hM_eq]
          exact ENNReal.rpow_le_rpow (huM_q M) hq_pos.le
  have hnorm_le : eLpNorm (W1p.value u) (ENNReal.ofReal q) (volume.restrict E) ≤ Bnd := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 hq_pos).ne'
      ENNReal.ofReal_ne_top (Lp.aestronglyMeasurable _), ENNReal.toReal_ofReal hq_pos.le]
    calc (∫⁻ x, ‖W1p.value u x‖ₑ ^ q ∂(volume.restrict E)) ^ (1 / q)
        ≤ (Bnd ^ q) ^ (1 / q) := ENNReal.rpow_le_rpow hfatou (by positivity)
      _ = Bnd := by rw [← ENNReal.rpow_mul, mul_one_div_cancel hq_pos.ne', ENNReal.rpow_one]
  have hBnd_lt_top : Bnd < ⊤ := by
    dsimp [Bnd, A]
    refine ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_) ?_
    · exact ENNReal.rpow_lt_top_of_nonneg (by positivity) hvol_top
    · rw [lt_top_iff_ne_top]
      exact ENNReal.prod_ne_top fun i _ ↦ ENNReal.rpow_ne_top_of_nonneg (by positivity)
        (hu.memLp_partialDeriv i).eLpNorm_lt_top.ne
  exact ⟨(memLp_iff_eLpNorm_of_ne_zero (ENNReal.ofReal_pos.mpr hq_pos).ne').2
    (hnorm_le.trans_lt hBnd_lt_top), hnorm_le⟩

/-- Critical-borderline integrability projection of
`Sobolev.MemAnisotropicW1p0.memLp_and_eLpNorm_le`: every `u ∈ W^{1,p}_0(E)` belongs to `L^q(E)`
for all `1 ≤ q < ∞`. -/
theorem MemAnisotropicW1p0.memLp_value_of_critical {N : ℕ} (hN : 2 ≤ N)
    {E : Opens (EuclideanSpace ℝ (Fin N))}
    (hEb : Bornology.IsBounded (E : Set (EuclideanSpace ℝ (Fin N))))
    {p : Fin N → ℝ} (hp1 : ∀ i, 1 < p i) (hpsum : ∑ i : Fin N, (p i)⁻¹ = 1)
    {q : ℝ} (hq : 1 ≤ q)
    {u : W1p (volume : Measure (EuclideanSpace ℝ (Fin N))) E 1}
    (hu : MemAnisotropicW1p0 E p u) :
    MemLp (W1p.value u) (ENNReal.ofReal q)
      ((volume : Measure (EuclideanSpace ℝ (Fin N))).restrict E) :=
  (hu.memLp_and_eLpNorm_le hN hEb hp1 hpsum hq).1

/-- Critical-borderline norm estimate projection of
`Sobolev.MemAnisotropicW1p0.memLp_and_eLpNorm_le`. -/
theorem MemAnisotropicW1p0.eLpNorm_value_le {N : ℕ} (hN : 2 ≤ N)
    {E : Opens (EuclideanSpace ℝ (Fin N))}
    (hEb : Bornology.IsBounded (E : Set (EuclideanSpace ℝ (Fin N))))
    {p : Fin N → ℝ} (hp1 : ∀ i, 1 < p i) (hpsum : ∑ i : Fin N, (p i)⁻¹ = 1)
    {q : ℝ} (hq : 1 ≤ q)
    {u : W1p (volume : Measure (EuclideanSpace ℝ (Fin N))) E 1}
    (hu : MemAnisotropicW1p0 E p u) :
    eLpNorm (W1p.value u) (ENNReal.ofReal q)
        ((volume : Measure (EuclideanSpace ℝ (Fin N))).restrict E) ≤
      ENNReal.ofReal (troisiConst N p q) *
        (volume (E : Set (EuclideanSpace ℝ (Fin N)))) ^ (1 / q) *
        ∏ i : Fin N,
          eLpNorm (partialDeriv i u) (ENNReal.ofReal (p i))
            ((volume : Measure (EuclideanSpace ℝ (Fin N))).restrict E) ^ ((N : ℝ)⁻¹) :=
  (hu.memLp_and_eLpNorm_le hN hEb hp1 hpsum hq).2

end TroisiEmbedding

end Sobolev

end
