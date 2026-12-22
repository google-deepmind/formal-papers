/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.HardySpace.Beurling
public import PaperLib.Analysis.CoronaCauchyBeltrami.FrostmanBlaschke.Defs
public import Mathlib.Analysis.Complex.Poisson

import PaperLib.Analysis.CoronaCauchyBeltrami.BlaschkeFactor
import Mathlib.Analysis.Normed.Module.Connected
import TauCeti.Analysis.Complex.BranchLogRoot
import TauCeti.Analysis.Complex.Herglotz.Basic
import TauCeti.Analysis.Complex.Herglotz.WeakConvergence
import TauCeti.Analysis.Complex.Poisson.Integral

/-!
# Canonical Inner–Outer Factorization and Atomic Singular Inner Characterization

Outer functions, Blaschke and singular inner multipliers, canonical inner–outer factorization, and
punctured-circle localization of singular inner factors on `TauCeti.HardySpace` ($H^2(\mathbb{T})$
on `UnitAddCircle`),

## References

* João Carmo, Ben-Hur Eidt, Waleed Noor, *Universal operators: topology and consequences of ISP
  failure*, arXiv:2610.22694 (2026) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open Filter MeasureTheory Metric Set Submodule Topology
open scoped ENNReal InnerProductSpace NNReal

namespace TauCeti

/-! ### Private circle, radial, and Toeplitz helpers -/

private abbrev μT : Measure UnitAddCircle := AddCircle.haarAddCircle (T := 1)

private abbrev L2T := Lp ℂ 2 μT

private abbrev LinfT := Lp ℂ ∞ μT

private abbrev toC (t : UnitAddCircle) : ℂ := (AddCircle.toCircle t : ℂ)

private abbrev pk (w : ℂ) (t : UnitAddCircle) : ℝ := poissonKernel 0 w (toC t)

private lemma haar_vol : (volume : Measure UnitAddCircle) = μT := by
  simp [μT, AddCircle.volume_eq_smul_haarAddCircle]

private lemma cont_toC : Continuous toC := continuous_subtypeVal.comp AddCircle.continuous_toCircle

private lemma cont_int {α E : Type*} [TopologicalSpace α] [CompactSpace α] [MeasurableSpace α]
    [OpensMeasurableSpace α] [NormedAddCommGroup E] (μ : Measure α)
    [IsFiniteMeasure μ] {f : α → E} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private def radialSeq (n : ℕ) : ℝ := 1 - 1 / ((n : ℝ) + 2)

private lemma radialSeq_pos (n : ℕ) : 0 < radialSeq n := by
  have : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  dsimp [radialSeq]; linarith

private lemma radialSeq_lt_one (n : ℕ) : radialSeq n < 1 := sub_lt_self 1 (by positivity)

private lemma tendsto_radialSeq : Tendsto radialSeq atTop (𝓝 1) := by
  have h1 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
    ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)).congr
      fun n ↦ by simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring
  change Tendsto (fun n : ℕ ↦ 1 - 1 / ((n : ℝ) + 2)) atTop (𝓝 1)
  simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub h1

private lemma tendsto_radialSeq_nhdsLT : Tendsto radialSeq atTop (𝓝[<] (1 : ℝ)) :=
  tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ tendsto_radialSeq
    (Eventually.of_forall radialSeq_lt_one)

private lemma mul_circle_mem_ball {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (z : Circle) :
    (r : ℂ) * (z : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
  rwa [mem_ball_zero_iff, norm_mul, Circle.norm_coe, mul_one, Complex.norm_of_nonneg hr0.le]

private lemma dist_mul_circle_self {r : ℝ} (hr1 : r ≤ 1) (z : Circle) :
    dist ((r : ℂ) * (z : ℂ)) (z : ℂ) = 1 - r := by
  rw [dist_eq_norm, show (r : ℂ) * (z : ℂ) - (z : ℂ) = -(((1 - r : ℝ) : ℂ) * (z : ℂ)) by
    push_cast; ring, norm_neg, norm_mul, Circle.norm_coe, mul_one,
    Complex.norm_of_nonneg (sub_nonneg.mpr hr1)]

private lemma exists_radialSeq_tendsto_ae (x : HardySpace) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧ ∀ᵐ t ∂μT,
      Tendsto (fun k ↦ x.diskFunction ((radialSeq (ns k) : ℂ) * toC t)) atTop (𝓝 ((x : L2T) t)) :=
  (tendstoInMeasure_of_tendsto_eLpNorm (p := 2) two_ne_zero
    (x.tendsto_eLpNorm_diskFunction_sub.comp tendsto_radialSeq_nhdsLT)).exists_seq_tendsto_ae

private lemma setIntegral_singleton_eq {α E : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (μ : Measure α) (a : α) (f : α → E) : ∫ x in ({a} : Set α), f x ∂μ = μ.real {a} • f a :=
  (setIntegral_congr_fun (measurableSet_singleton a) fun _ hx ↦ by
    rw [Set.mem_singleton_iff.mp hx]).trans (setIntegral_const _)

private lemma coe_toeplitz_hardyBasis_zero_ae {a : LinfT} (ha : a ∈ hardyMultiplierAlgebra) :
    ((toeplitz a (hardyBasis 0) : HardySpace) : L2T) =ᵐ[μT] (a : UnitAddCircle → ℂ) := by
  rw [coe_toeplitz_apply_of_mem_hardyMultiplierAlgebra ha]
  filter_upwards [Lp.multiplicationOperator_ae a ((hardyBasis 0 : HardySpace) : L2T),
    AddCircle.coeFn_fourierLp (T := 1) 2 0] with t ht h0
  rw [ht, coe_hardyBasis, AddCircle.coe_fourierBasis, Nat.cast_zero, h0, AddCircle.fourier_zero,
      smul_eq_mul, mul_one]

private lemma toeplitz_circle_smul_one (u : Circle) :
    toeplitz ((u : ℂ) • (1 : LinfT)) = (u : ℂ) • ContinuousLinearMap.id ℂ HardySpace := by
  rw [show ((u : ℂ) • (1 : LinfT)) = algebraMap ℂ _ (u : ℂ) from
    (Algebra.algebraMap_eq_smul_one (u : ℂ)).symm, toeplitz_algebraMap]

private lemma toeplitz_mul_analytic {a b : LinfT} (hb : b ∈ hardyMultiplierAlgebra)
    (f : HardySpace) : toeplitz (a * b) f = toeplitz a (toeplitz b f) := by
  rw [← ContinuousLinearMap.comp_apply,
    toeplitz_comp_of_analytic a b ((mem_hardyMultiplierAlgebra_iff b).mp hb)]

/-! ### Outer functions, Blaschke and singular inner multipliers, and canonical factorization -/

section CanonicalFactorization

/-- A Hardy function $f \in H^2(\mathbb{T})$ is *outer* if $f \ne 0$ and the shift-orbit
$\{S^n f : n \in \mathbb{N}\}$ spans a dense subspace of `TauCeti.HardySpace`. -/
def IsOuterHardy (f : HardySpace) : Prop :=
  f ≠ 0 ∧ (Submodule.span ℂ (Set.range fun n : ℕ ↦ (hardyShift ^ n) f)).topologicalClosure = ⊤

/-- Explicit propositional formula for `TauCeti.IsOuterHardy`. -/
theorem isOuterHardy_def (f : HardySpace) : IsOuterHardy f = (f ≠ 0 ∧
    (Submodule.span ℂ (Set.range fun n : ℕ ↦ (hardyShift ^ n) f)).topologicalClosure = ⊤) := (rfl)

/-- Definitional characterization of `TauCeti.IsOuterHardy`. -/
@[simp, grind =] theorem isOuterHardy_iff {f : HardySpace} : IsOuterHardy f ↔ f ≠ 0 ∧
    (Submodule.span ℂ (Set.range fun n : ℕ ↦ (hardyShift ^ n) f)).topologicalClosure = ⊤ := Iff.rfl

/-- Every outer Hardy function is nonzero. -/
theorem IsOuterHardy.ne_zero {f : HardySpace} (hf : IsOuterHardy f) : f ≠ 0 := hf.1

/-- The constant Hardy function `hardyBasis 0` ($1$) is outer. -/
theorem isOuterHardy_hardyBasis_zero : IsOuterHardy (hardyBasis 0) :=
  ⟨fun h ↦ by simpa [h] using hardyBasis.orthonormal.1 0, by
    rw [show (Set.range fun n : ℕ ↦ (hardyShift ^ n) (hardyBasis 0)) = Set.range hardyBasis by
      ext x; simp]; exact hardyBasis.dense_span⟩

/-- Negative witness: `0` is not outer in `TauCeti.HardySpace`. -/
theorem not_isOuterHardy_zero : ¬ IsOuterHardy (0 : HardySpace) := fun h ↦ h.1 rfl

/-- Every outer Hardy function has a nowhere-vanishing disk function on $B(0, 1)$. -/
theorem IsOuterHardy.diskFunction_ne_zero {f : HardySpace} (hf : IsOuterHardy f) {w : ℂ}
    (hw : w ∈ Metric.ball (0 : ℂ) 1) : f.diskFunction w ≠ 0 := fun hf0 ↦ by
  let kw := HardySpace.reproducingKernel ⟨w, hw⟩
  have htop : (⊤ : Submodule ℂ HardySpace) ≤ (innerSL ℂ kw).ker :=
    hf.2 ▸ Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr <| by
      rintro _ ⟨n, rfl⟩; change ⟪kw, (hardyShift ^ n) f⟫_ℂ = 0
      rw [HardySpace.inner_reproducingKernel,
        diskFunction_hardyShift_pow n f (mem_ball_zero_iff.mp hw), hf0, mul_zero])
      (innerSL ℂ kw).isClosed_ker
  exact HardySpace.reproducingKernel_ne_zero ⟨w, hw⟩
    (inner_self_eq_zero.mp (htop Submodule.mem_top))

/-- Negative witness: `hardyBasis 1` ($z$) is nonzero yet not outer. -/
theorem not_isOuterHardy_hardyBasis_one : ¬ IsOuterHardy (hardyBasis 1) := fun h ↦
  h.diskFunction_ne_zero (mem_ball_self zero_lt_one) (by
    rw [HardySpace.diskFunction_hardyBasis, pow_one])

/-- Scaling an outer Hardy function by a nonzero complex constant yields an outer function. -/
theorem IsOuterHardy.smul {f : HardySpace} (hf : IsOuterHardy f) {c : ℂ} (hc : c ≠ 0) :
    IsOuterHardy (c • f) := ⟨smul_ne_zero hc hf.1, by
  rw [show Submodule.span ℂ (Set.range fun n : ℕ ↦ (hardyShift ^ n) (c • f)) =
      Submodule.span ℂ (Set.range fun n : ℕ ↦ (hardyShift ^ n) f) from
    le_antisymm (Submodule.span_le.mpr <| by
      rintro _ ⟨n, rfl⟩; change (hardyShift ^ n) (c • f) ∈ _
      rw [map_smul]; exact Submodule.smul_mem _ c (Submodule.subset_span ⟨n, rfl⟩))
      (Submodule.span_le.mpr <| by
        rintro _ ⟨n, rfl⟩; change (hardyShift ^ n) f ∈ _
        rw [show (hardyShift ^ n) f = c⁻¹ • (hardyShift ^ n) (c • f) by
          rw [map_smul, smul_smul, inv_mul_cancel₀ hc, one_smul]]
        exact Submodule.smul_mem _ c⁻¹ (Submodule.subset_span ⟨n, rfl⟩))]
  exact hf.2⟩

/-- An inner multiplier $b \in L^\infty(\mathbb{T})$ is a *Blaschke multiplier* if its disk
function agrees on $B(0, 1)$ with a countable Blaschke product `Complex.blaschkeSeqMap u z`. -/
def IsBlaschkeMultiplier (b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) : Prop :=
  IsInnerMultiplier b ∧ ∃ (ι : Type) (_ : Countable ι) (u : Circle) (z : ι → ℂ),
    Complex.IsBlaschkeSeq z ∧ ∀ w ∈ Metric.ball (0 : ℂ) 1,
      (toeplitz b (hardyBasis 0)).diskFunction w = Complex.blaschkeSeqMap u z w

/-- Explicit propositional formula for `TauCeti.IsBlaschkeMultiplier`. -/
theorem isBlaschkeMultiplier_def (b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    IsBlaschkeMultiplier b = (IsInnerMultiplier b ∧
      ∃ (ι : Type) (_ : Countable ι) (u : Circle) (z : ι → ℂ), Complex.IsBlaschkeSeq z ∧
        ∀ w ∈ Metric.ball (0 : ℂ) 1,
          (toeplitz b (hardyBasis 0)).diskFunction w = Complex.blaschkeSeqMap u z w) := (rfl)

/-- Definitional characterization of `TauCeti.IsBlaschkeMultiplier`. -/
@[simp, grind =] theorem isBlaschkeMultiplier_iff
    {b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} :
    IsBlaschkeMultiplier b ↔ IsInnerMultiplier b ∧
      ∃ (ι : Type) (_ : Countable ι) (u : Circle) (z : ι → ℂ), Complex.IsBlaschkeSeq z ∧
        ∀ w ∈ Metric.ball (0 : ℂ) 1,
          (toeplitz b (hardyBasis 0)).diskFunction w = Complex.blaschkeSeqMap u z w := Iff.rfl

/-- The multiplicative unit `1` is a Blaschke multiplier (empty zero set). -/
theorem isBlaschkeMultiplier_one :
    IsBlaschkeMultiplier (1 : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :=
  ⟨isInnerMultiplier_one, PEmpty, inferInstance, 1, PEmpty.elim,
    ⟨fun k ↦ PEmpty.elim k, summable_empty⟩, fun _ _ ↦ by
      rw [show (1 : LinfT) = algebraMap ℂ _ 1 from (map_one _).symm, toeplitz_algebraMap]
      simp [Complex.blaschkeSeqMap_def]⟩

/-- The first Fourier monomial `fourierLp ∞ 1` ($z$) is a Blaschke multiplier. -/
theorem isBlaschkeMultiplier_fourierLp_one :
    IsBlaschkeMultiplier (AddCircle.fourierLp (T := 1) ∞ 1) :=
  ⟨isInnerMultiplier_fourierLp_natCast 1, Unit, inferInstance, 1, fun _ ↦ 0,
    Complex.isBlaschkeSeq_of_finite fun _ ↦ mem_ball_self zero_lt_one, fun _ _ ↦ by
      rw [toeplitz_fourierLp_one_hardyBasis, HardySpace.diskFunction_hardyBasis, pow_one,
        Complex.blaschkeSeqMap_def, tprod_fintype]; simp⟩

/-- Negative witness: `0` is not a Blaschke multiplier. -/
theorem not_isBlaschkeMultiplier_zero :
    ¬ IsBlaschkeMultiplier (0 : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :=
  fun h ↦ not_isInnerMultiplier_zero h.1

/-- Every Blaschke multiplier is an inner multiplier. -/
theorem IsBlaschkeMultiplier.isInnerMultiplier
    {b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hb : IsBlaschkeMultiplier b) :
    IsInnerMultiplier b := hb.1

/-- A Blaschke multiplier with no zeros in $B(0, 1)$ is a unimodular scalar multiple of `1`. -/
theorem IsBlaschkeMultiplier.eq_smul_one_of_forall_diskFunction_ne_zero
    {b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hb : IsBlaschkeMultiplier b)
    (hne : ∀ w ∈ Metric.ball (0 : ℂ) 1, (toeplitz b (hardyBasis 0)).diskFunction w ≠ 0) :
    ∃ u : Circle, b = (u : ℂ) • 1 := by
  rcases hb with ⟨hb_in, ι, _, u, z, hz, hmap⟩
  have hB := Complex.blaschkeSeqHInfty_eq_algebraMap_of_forall_ne_zero u hz fun w ↦ by
    rw [Complex.coe_blaschkeSeqHInfty_apply, ← hmap w.val w.property]; exact hne w.val w.property
  refine ⟨u, eq_of_eqOn_diskFunction_toeplitz hb_in.mem_hardyMultiplierAlgebra
    (Subalgebra.smul_mem hardyMultiplierAlgebra (one_mem _) (u : ℂ)) fun w hw ↦ ?_⟩
  have hval := congrArg (fun F : Complex.HInftyBanachAlg (Metric.ball (0 : ℂ) 1) ↦ F.val ⟨w, hw⟩) hB
  simp only [Complex.coe_blaschkeSeqHInfty_apply, Algebra.algebraMap_eq_smul_one] at hval
  rw [hmap w hw, hval, toeplitz_circle_smul_one, smul_apply, ContinuousLinearMap.id_apply,
    HardySpace.diskFunction_smul, HardySpace.diskFunction_hardyBasis, pow_zero, mul_one]
  change (u : ℂ) * (1 : ℂ) = (u : ℂ); rw [mul_one]

/-- An inner multiplier $s \in L^\infty(\mathbb{T})$ is a *singular inner multiplier* if its disk
function vanishes nowhere on $B(0, 1)$. -/
def IsSingularInnerMultiplier (s : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) : Prop :=
  IsInnerMultiplier s ∧
    ∀ w ∈ Metric.ball (0 : ℂ) 1, (toeplitz s (hardyBasis 0)).diskFunction w ≠ 0

/-- Explicit propositional formula for `TauCeti.IsSingularInnerMultiplier`. -/
theorem isSingularInnerMultiplier_def (s : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    IsSingularInnerMultiplier s = (IsInnerMultiplier s ∧
      ∀ w ∈ Metric.ball (0 : ℂ) 1, (toeplitz s (hardyBasis 0)).diskFunction w ≠ 0) := (rfl)

/-- Definitional characterization of `TauCeti.IsSingularInnerMultiplier`. -/
@[simp, grind =] theorem isSingularInnerMultiplier_iff
    {s : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} :
    IsSingularInnerMultiplier s ↔ IsInnerMultiplier s ∧
      ∀ w ∈ Metric.ball (0 : ℂ) 1, (toeplitz s (hardyBasis 0)).diskFunction w ≠ 0 := Iff.rfl

/-- Every singular inner multiplier is an inner multiplier. -/
theorem IsSingularInnerMultiplier.isInnerMultiplier
    {s : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hs : IsSingularInnerMultiplier s) :
    IsInnerMultiplier s := hs.1

/-- Every singular inner multiplier has a nowhere-vanishing disk function on $B(0, 1)$. -/
theorem IsSingularInnerMultiplier.diskFunction_ne_zero
    {s : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hs : IsSingularInnerMultiplier s)
    {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    (toeplitz s (hardyBasis 0)).diskFunction w ≠ 0 := hs.2 w hw

/-- The multiplicative unit `1` is a singular inner multiplier. -/
theorem isSingularInnerMultiplier_one :
    IsSingularInnerMultiplier (1 : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :=
  ⟨isInnerMultiplier_one, fun _ _ ↦ by
    rw [show (1 : LinfT) = algebraMap ℂ _ 1 from (map_one _).symm, toeplitz_algebraMap]; simp⟩

/-- Every atomic singular inner function `atomicSingularInner c` ($c \ge 0$) is singular inner. -/
theorem isSingularInnerMultiplier_atomicSingularInner (c : ℝ) (hc : 0 ≤ c) :
    IsSingularInnerMultiplier (atomicSingularInner c) :=
  ⟨isInnerMultiplier_atomicSingularInner c hc, fun w hw ↦ by
    rw [diskFunction_toeplitz_atomicSingularInner c hc (hardyBasis 0) (mem_ball_zero_iff.mp hw),
      HardySpace.diskFunction_hardyBasis, pow_zero, mul_one]
    exact Complex.exp_ne_zero _⟩

/-- Negative witness: `0` is not a singular inner multiplier. -/
theorem not_isSingularInnerMultiplier_zero :
    ¬ IsSingularInnerMultiplier (0 : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :=
  fun h ↦ not_isInnerMultiplier_zero h.1

/-- Negative witness: `fourierLp ∞ 1` ($z$) is inner yet not singular inner. -/
theorem not_isSingularInnerMultiplier_fourierLp_one :
    ¬ IsSingularInnerMultiplier (AddCircle.fourierLp (T := 1) ∞ 1) := fun h ↦
  h.2 0 (mem_ball_self zero_lt_one) (by
    rw [toeplitz_fourierLp_one_hardyBasis, HardySpace.diskFunction_hardyBasis, pow_one])

private def multiplierToHInfty {a : LinfT} (ha : a ∈ hardyMultiplierAlgebra) :
    Complex.HInftyBanachAlg (Metric.ball (0 : ℂ) 1) :=
  Complex.toHInftyBanachAlg ⟨(toeplitz a (hardyBasis 0)).differentiableOn_diskFunction, ‖a‖,
    norm_nonneg a, fun _ hw ↦ norm_diskFunction_toeplitz_hardyBasis_zero_le ha hw⟩

private lemma isInnerElement_multiplierToHInfty {θ : LinfT} (hθ : IsInnerMultiplier θ) :
    Complex.IsInnerElement (multiplierToHInfty hθ.mem_hardyMultiplierAlgebra) := by
  refine ⟨(BoundedContinuousFunction.norm_le zero_le_one).mpr fun w ↦
    (norm_diskFunction_toeplitz_hardyBasis_zero_le hθ.mem_hardyMultiplierAlgebra w.property).trans
      hθ.norm_eq_one.le, ?_⟩
  obtain ⟨ns, hns_mono, hae_seq⟩ := exists_radialSeq_tendsto_ae (toeplitz θ (hardyBasis 0))
  rw [haar_vol]
  filter_upwards [haar_vol ▸ Complex.fatouRadialLimitProperty
      (multiplierToHInfty hθ.mem_hardyMultiplierAlgebra),
    hae_seq, coe_toeplitz_hardyBasis_zero_ae hθ.mem_hardyMultiplierAlgebra, hθ.ae_norm_eq_one]
    with t ⟨L, hL⟩ hseq hct h1t
  refine ⟨L, hL, ?_⟩
  have hL_seq : Tendsto (fun k ↦ (toeplitz θ (hardyBasis 0)).diskFunction
      ((radialSeq (ns k) : ℂ) * toC t)) atTop (𝓝 L) :=
    ((Complex.hasRadialBoundaryLimitAt_iff.mp hL).comp
      (tendsto_radialSeq_nhdsLT.comp hns_mono.tendsto_atTop)).congr fun k ↦ by
        simp only [Function.comp_apply, Complex.bcfZeroExtend_of_mem _
          (mul_circle_mem_ball (radialSeq_pos _) (radialSeq_lt_one _) _)]; rfl
  rw [tendsto_nhds_unique hL_seq hseq, hct, h1t]

private lemma exists_multiplier_of_hInfty (F : Complex.HInftyBanachAlg (Metric.ball (0 : ℂ) 1)) :
    ∃ a : LinfT, a ∈ hardyMultiplierAlgebra ∧
      (∀ w ∈ Metric.ball (0 : ℂ) 1,
        (toeplitz a (hardyBasis 0)).diskFunction w = Complex.bcfZeroExtend F.val w) ∧
      (Complex.IsInnerElement F → IsInnerMultiplier a) := by
  have hmem : MemLp (Complex.radialBoundaryValue F) ∞ μT := memLp_top_of_bound
    (haar_vol ▸ (Complex.integrable_radialBoundaryValue_hInfty F).aestronglyMeasurable)
    ‖F‖ (Eventually.of_forall (Complex.norm_radialBoundaryValue_le_norm F))
  let a := hmem.toLp (Complex.radialBoundaryValue F)
  have hspec := mem_hardyMultiplierAlgebra_and_diskFunction_eq_of_tendsto_ae
    (Complex.isBoundedHolomorphicOn_bcfZeroExtend F).1
    (fun w _ ↦ Complex.norm_bcfZeroExtend_le_norm F w)
    radialSeq_pos radialSeq_lt_one tendsto_radialSeq (a := a) (by
      filter_upwards [haar_vol ▸ Complex.fatouRadialLimitProperty F, hmem.coeFn_toLp]
        with t ⟨L, hL⟩ ha
      rw [ha, hL.radialBoundaryValue_eq]
      exact (Complex.hasRadialBoundaryLimitAt_iff.mp hL).comp tendsto_radialSeq_nhdsLT)
  refine ⟨a, hspec.1, hspec.2, fun hF_in ↦ isInnerMultiplier_iff.mpr ⟨hspec.1, ?_⟩⟩
  filter_upwards [haar_vol ▸ hF_in.2, hmem.coeFn_toLp] with t ⟨L, hL, h1⟩ ha
  rw [ha, hL.radialBoundaryValue_eq, h1]

private def factorPhaseAux (a : ℂ) : Circle :=
  if ha0 : a = 0 then 1
  else ⟨-(starRingEnd ℂ a / (‖a‖ : ℂ)), mem_sphere_zero_iff_norm.mpr <| by
    rw [norm_neg, norm_div, Complex.norm_conj, Complex.norm_of_nonneg (norm_nonneg a),
      div_self (norm_pos_iff.mpr ha0).ne']⟩

private lemma list_map_prod_eq_fin_prod (f : ℂ → ℂ) (l : List ℂ) :
    (l.map f).prod = ∏ i : Fin l.length, f (l.get i) := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.map_cons, List.prod_cons, ih]
    exact (Fin.prod_univ_succ (f := fun i : Fin (t.length + 1) ↦ f ((a :: t).get i))).symm

private lemma isBlaschkeMultiplier_of_isBlaschkeElement {b : LinfT} (hb : IsInnerMultiplier b)
    {B : Complex.HInftyBanachAlg (Metric.ball (0 : ℂ) 1)} (hB : Complex.IsBlaschkeElement B)
    (heq : ∀ w ∈ Metric.ball (0 : ℂ) 1,
      (toeplitz b (hardyBasis 0)).diskFunction w = Complex.bcfZeroExtend B.val w) :
    IsBlaschkeMultiplier b := by
  refine ⟨hb, ?_⟩
  rcases hB with ⟨u, A, hA, rfl⟩ | ⟨u, z, hz, rfl⟩
  · obtain ⟨l, hl⟩ := Quotient.exists_rep A; have hA' : A = (l : Multiset ℂ) := hl.symm; subst hA'
    let z : Fin l.length → ℂ := fun i ↦ l.get i
    let P : Circle := ∏ i : Fin l.length, factorPhaseAux (z i)
    refine ⟨Fin l.length, inferInstance, u * P⁻¹, z,
      Complex.isBlaschkeSeq_of_finite fun i ↦ mem_ball_zero_iff.mpr (hA (l.get i) (by simp)),
      fun w hw ↦ ?_⟩
    rw [heq w hw, Complex.bcfZeroExtend_of_mem _ hw, Complex.coe_finiteBlaschkeHInfty_apply,
      Complex.blaschkeProduct_def, Complex.blaschkeSeqMap_def, tprod_fintype, Multiset.map_coe,
      Multiset.prod_coe, list_map_prod_eq_fin_prod, show ∏ i : Fin l.length,
        Complex.normalizedBlaschkeFactor (z i) w = (P : ℂ) * ∏ i : Fin l.length,
        Complex.blaschkeFactor (z i) w by
      rw [show (P : ℂ) = ∏ i : Fin l.length, (factorPhaseAux (z i) : ℂ) from
          map_prod (Submonoid.subtype (Submonoid.unitSphere ℂ)) _ Finset.univ,
        ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      by_cases hi : z i = 0
      · simp [Complex.normalizedBlaschkeFactor_def, factorPhaseAux, hi, Complex.blaschkeFactor_def]
      · simp only [Complex.normalizedBlaschkeFactor_def, factorPhaseAux, hi, ↓reduceIte,
          ↓reduceDIte, Complex.blaschkeFactor_def]; ring,
      Circle.coe_mul, Circle.coe_inv, mul_assoc, ← mul_assoc _ (P : ℂ),
      inv_mul_cancel₀ (Circle.coe_ne_zero P), one_mul]
  · exact ⟨ℕ, inferInstance, u, z, hz, fun w hw ↦ by
      rw [heq w hw, Complex.bcfZeroExtend_of_mem _ hw, Complex.coe_blaschkeSeqHInfty_apply]⟩

/-- **Canonical Inner–Outer Factorization in $H^2$.** Every nonzero $f \in H^2(\mathbb{T})$ factors
as $f = T_b (T_s g)$ with $b$ Blaschke, $s$ singular inner, and $g$ outer. -/
theorem exists_canonical_factorization {f : HardySpace} (hf : f ≠ 0) :
    ∃ (b s : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) (g : HardySpace),
      IsBlaschkeMultiplier b ∧ IsSingularInnerMultiplier s ∧ IsOuterHardy g ∧
        f = toeplitz b (toeplitz s g) := by
  let M : Submodule ℂ HardySpace :=
    (Submodule.span ℂ (Set.range fun n : ℕ ↦ (hardyShift ^ n) f)).topologicalClosure
  have hM_ne : M ≠ ⊥ := fun hbot ↦ hf <| by
    have hmem : f ∈ M := Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨0, by simp⟩)
    rwa [hbot, Submodule.mem_bot] at hmem
  have hM_inv : ∀ h ∈ M, hardyShift h ∈ M := by
    have hle : M ≤ M.comap hardyShift.toLinearMap :=
      Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr <| by
        rintro _ ⟨n, rfl⟩
        change hardyShift ((hardyShift ^ n) f) ∈ M
        exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨n + 1, by
          change (hardyShift ^ (n + 1)) f = hardyShift ((hardyShift ^ n) f)
          rw [pow_succ', mul_apply_eq_comp]⟩))
        ((Submodule.isClosed_topologicalClosure _).preimage hardyShift.continuous)
    exact fun h hh ↦ hle hh
  obtain ⟨θ, hθ_in, hθ_range⟩ := exists_isInnerMultiplier_range_eq_of_hardyShift_invariant M
    hM_ne (Submodule.isClosed_topologicalClosure _) hM_inv
  obtain ⟨g, hg_eq⟩ : f ∈ (toeplitz θ).range :=
    hθ_range.symm ▸ Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨0, by simp⟩)
  have hg_outer : IsOuterHardy g := by
    refine ⟨fun hg0 ↦ hf (by rw [← hg_eq, hg0, map_zero]), ?_⟩
    let G := (Submodule.span ℂ (Set.range fun n : ℕ ↦ (hardyShift ^ n) g)).topologicalClosure
    have hM_le : M ≤ G.map (toeplitz θ).toLinearMap :=
      Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr <| by
        rintro _ ⟨n, rfl⟩
        refine ⟨(hardyShift ^ n) g,
          Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨n, rfl⟩), ?_⟩
        change toeplitz θ ((hardyShift ^ n) g) = (hardyShift ^ n) f
        rw [← hg_eq, hardyShift_pow, ← toeplitz_mul_analytic
          ((fourierLp_mem_hardyMultiplierAlgebra_iff n).mpr (Int.natCast_nonneg n)),
          mul_comm, toeplitz_mul_analytic hθ_in.mem_hardyMultiplierAlgebra]; rfl)
        ((isometry_toeplitz_of_isInnerMultiplier hθ_in).isClosedEmbedding.isClosedMap _
          (Submodule.isClosed_topologicalClosure _))
    rw [eq_top_iff]; intro x _
    have hxM : toeplitz θ x ∈ M := hθ_range ▸ ⟨x, rfl⟩
    rcases hM_le hxM with ⟨y, hyG, hyx⟩
    rwa [← (isometry_toeplitz_of_isInnerMultiplier hθ_in).injective hyx]
  have hΘ_in := isInnerElement_multiplierToHInfty hθ_in
  obtain ⟨B, S, hB_bl, hΘ_fac, hS_nz, _, hS_in⟩ := Complex.exists_blaschke_mul_nonvanishing
    (fun h0 ↦ Complex.not_isInnerElement_zero (h0 ▸ hΘ_in))
  obtain ⟨b, hb_alg, hb_eq, hb_in⟩ := exists_multiplier_of_hInfty B
  obtain ⟨s, hs_alg, hs_eq, hs_in⟩ := exists_multiplier_of_hInfty S
  have hθ_mul : θ = b * s := eq_of_eqOn_diskFunction_toeplitz hθ_in.mem_hardyMultiplierAlgebra
    (mul_mem hb_alg hs_alg) fun w hw ↦ by
      rw [toeplitz_mul_analytic hs_alg,
        diskFunction_toeplitz_apply hb_alg _ (mem_ball_zero_iff.mp hw), hb_eq w hw,
        hs_eq w hw, Complex.bcfZeroExtend_of_mem _ hw, Complex.bcfZeroExtend_of_mem _ hw]
      exact congrArg (fun H : Complex.HInftyBanachAlg (Metric.ball
          (0 : ℂ) 1) ↦ H.val ⟨w, hw⟩) hΘ_fac
  exact ⟨b, s, g,
    isBlaschkeMultiplier_of_isBlaschkeElement (hb_in hB_bl.isInnerElement) hB_bl hb_eq,
    ⟨hs_in (hS_in hΘ_in), fun w hw ↦ by
      rw [hs_eq w hw, Complex.bcfZeroExtend_of_mem _ hw]; exact hS_nz ⟨w, hw⟩⟩, hg_outer, by
      rw [← hg_eq, hθ_mul]; exact toeplitz_mul_analytic hs_alg g⟩

/-- If $f = T_b(T_s g)$ ($b$ Blaschke, $g$ outer) has no zeros on $B(0, 1)$ and $s$ is a unimodular
constant, then $f$ is outer. -/
theorem isOuterHardy_of_canonical_factorization_const
    {f g : HardySpace} {b s : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (hb : IsBlaschkeMultiplier b) (hg : IsOuterHardy g)
    (hfac : f = toeplitz b (toeplitz s g))
    (hf_nz : ∀ w ∈ Metric.ball (0 : ℂ) 1, f.diskFunction w ≠ 0)
    (hs_const : ∃ u : Circle, s = (u : ℂ) • 1) : IsOuterHardy f := by
  rcases hs_const with ⟨u, rfl⟩
  obtain ⟨v, rfl⟩ := hb.eq_smul_one_of_forall_diskFunction_ne_zero fun w hw h0 ↦ by
    have hf0 := hf_nz w hw
    rw [hfac, diskFunction_toeplitz_apply hb.isInnerMultiplier.mem_hardyMultiplierAlgebra _
      (mem_ball_zero_iff.mp hw), h0, zero_mul] at hf0
    exact hf0 rfl
  rw [show f = ((v : ℂ) * (u : ℂ)) • g by
    rw [hfac, toeplitz_circle_smul_one v, toeplitz_circle_smul_one u]; simp [smul_smul, mul_comm]]
  exact hg.smul (mul_ne_zero (Circle.coe_ne_zero v) (Circle.coe_ne_zero u))

end CanonicalFactorization

/-! ### Singular inner characterization for functions analytic across punctured closed disc -/

section AnalyticAcrossPuncturedCircle

private lemma integral_pk_haar {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    ∫ s : UnitAddCircle, pk w s ∂μT = 1 := by
  have h := AddCircle.integral_haarAddCircle_comp_toCircle (T := 1) (poissonKernel 0 w) 0 1
  simp only [Complex.ofReal_one, one_mul, add_zero] at h
  rw [h]; exact TauCeti.circleAverage_poissonKernel (by simpa using hw)

private lemma cont_pk_haar {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) : Continuous (pk w) :=
  (TauCeti.continuousOn_poissonKernel (c := 0) (w := w) (s := sphere 0 1) fun h ↦
    (mem_ball_zero_iff.mp hw).ne (mem_sphere_zero_iff_norm.mp h)).comp_continuous cont_toC
    fun _ ↦ by rw [mem_sphere_zero_iff_norm, Circle.norm_coe]

private lemma pk_nonneg {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) (s : UnitAddCircle) :
    0 ≤ pk w s :=
  TauCeti.poissonKernel_nonneg (by simpa [Circle.norm_coe] using (mem_ball_zero_iff.mp hw).le)

private lemma int_pk_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : UnitAddCircle → E} (hg : Integrable g μT) {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    Integrable (fun s : UnitAddCircle ↦ pk w s • g s) μT := by
  have hK := cont_pk_haar hw
  obtain ⟨MK, hMK⟩ := isCompact_univ.exists_bound_of_continuousOn hK.continuousOn
  exact (hg.norm.const_mul MK).mono' (hK.aestronglyMeasurable.smul hg.aestronglyMeasurable)
    (Eventually.of_forall fun s ↦ by
      rw [norm_smul]; exact mul_le_mul_of_nonneg_right (hMK s (mem_univ s)) (norm_nonneg _))

private lemma int_pk_mul {g : UnitAddCircle → ℝ} (hg : Integrable g μT) {w : ℂ}
    (hw : w ∈ Metric.ball (0 : ℂ) 1) : Integrable (fun s : UnitAddCircle ↦ pk w s * g s) μT :=
  int_pk_smul hg hw

private lemma cont_herglotzKernel {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    Continuous fun z : Circle ↦ ((z : ℂ) + w) / ((z : ℂ) - w) :=
  (continuous_subtypeVal.add continuous_const).div (continuous_subtypeVal.sub continuous_const)
    fun z h0 ↦ by
      rw [sub_eq_zero] at h0; rw [← h0, mem_ball_zero_iff] at hw
      have hz1 : ‖(z : ℂ)‖ = 1 := Circle.norm_coe z; linarith

private lemma pk_tail_le {r δ : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hδ : 0 < δ) {z : Circle}
    {s : UnitAddCircle} (hdist : δ ≤ ‖toC s - (r : ℂ) * (z : ℂ)‖) :
    pk ((r : ℂ) * (z : ℂ)) s ≤ (1 - r ^ 2) / δ ^ 2 := by
  simp only [pk, poissonKernel_def, sub_zero, Circle.norm_coe, one_pow, norm_mul, mul_one,
    Complex.norm_of_nonneg hr0.le]
  exact div_le_div_of_nonneg_left (by nlinarith) (by positivity) (pow_le_pow_left₀ hδ.le hdist 2)

/-- Negation of Hardy disk functions at every point. -/
@[simp] theorem HardySpace.diskFunction_neg (x : HardySpace) (w : ℂ) :
    (-x).diskFunction w = -x.diskFunction w := by
  rw [← neg_one_smul ℂ x, HardySpace.diskFunction_smul]; ring

/-- Subtraction of Hardy disk functions on the open unit disc. -/
theorem HardySpace.diskFunction_sub (x y : HardySpace) {w : ℂ} (hw : ‖w‖ < 1) :
    (x - y).diskFunction w = x.diskFunction w - y.diskFunction w := by
  rw [sub_eq_add_neg, HardySpace.diskFunction_add x (-y) hw, HardySpace.diskFunction_neg]; ring

/-- Poisson integral representation of the holomorphic disk function of any $f \in H^2(\mathbb{T})$:
$F_f(w) = \int_{\mathbb{T}} P_w(e^{2\pi i s}) f(s)\,ds$ for every $w \in B(0, 1)$. -/
theorem HardySpace.diskFunction_eq_integral_poissonKernel (x : HardySpace) {w : ℂ}
    (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    x.diskFunction w =
      ∫ s : UnitAddCircle, poissonKernel 0 w (AddCircle.toCircle s) •
        (x : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) s ∂AddCircle.haarAddCircle := by
  let x₂ : L2T := x; let gρ (ρ : ℝ) (s : UnitAddCircle) : ℂ := x.diskFunction ((ρ : ℂ) * toC s)
  obtain ⟨MK, hMK⟩ := isCompact_univ.exists_bound_of_continuousOn (cont_pk_haar hw).continuousOn
  have hx_int : Integrable (x₂ : UnitAddCircle → ℂ) μT := (Lp.memLp x₂).integrable one_le_two
  have hlim_L : Tendsto (fun ρ : ℝ ↦ x.diskFunction ((ρ : ℂ) * w)) (𝓝[<] (1 : ℝ))
      (𝓝 (x.diskFunction w)) := by
    have hcont : ContinuousAt (fun ρ : ℝ ↦ x.diskFunction ((ρ : ℂ) * w)) 1 :=
      (x.analyticOnNhd_diskFunction w hw).continuousAt.comp_of_eq
        (Complex.continuous_ofReal.mul continuous_const).continuousAt (by simp)
    simpa only [Complex.ofReal_one, one_mul] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hlim_R : Tendsto (fun ρ : ℝ ↦ ∫ s : UnitAddCircle, pk w s • gρ ρ s ∂μT) (𝓝[<] (1 : ℝ))
      (𝓝 (∫ s : UnitAddCircle, pk w s • x₂ s ∂μT)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ (by
      simpa [Function.comp_def] using
        ((ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp
          x.tendsto_eLpNorm_diskFunction_sub).const_mul MK)
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with ρ ⟨hρ0, hρ1⟩
    have hcρ : Continuous (gρ ρ) := x.analyticOnNhd_diskFunction.continuousOn.comp_continuous
      (continuous_const.mul cont_toC) fun _ ↦ mul_circle_mem_ball hρ0 hρ1 _
    let d : UnitAddCircle → ℂ := fun s ↦ gρ ρ s - x₂ s
    have hd_int : Integrable d μT := (cont_int μT hcρ).sub hx_int
    rw [← integral_sub (int_pk_smul (cont_int μT hcρ) hw) (int_pk_smul hx_int hw),
      show (fun s ↦ pk w s • gρ ρ s - pk w s • x₂ s) = fun s ↦ pk w s • d s from
        funext fun s ↦ (smul_sub (pk w s) _ _).symm]
    refine ((norm_integral_le_integral_norm _).trans <| (integral_mono
        (int_pk_smul hd_int hw).norm (hd_int.norm.const_mul MK) fun s ↦ by
          rw [norm_smul]; exact mul_le_mul_of_nonneg_right (hMK s (mem_univ s)) (norm_nonneg _))
        |>.trans_eq (integral_const_mul _ _)).trans
      (mul_le_mul_of_nonneg_left ?_ ((norm_nonneg _).trans (hMK 0 (mem_univ _))))
    have hd_mem2 : MemLp d 2 μT := (MemLp.of_bound hcρ.aestronglyMeasurable _
      (Eventually.of_forall fun s ↦
        (isCompact_univ.exists_bound_of_continuousOn hcρ.continuousOn).choose_spec s
          (mem_univ s))).sub (Lp.memLp x₂)
    rw [integral_norm_eq_lintegral_eNorm hd_int.aestronglyMeasurable,
      ← eLpNorm_one_eq_lintegral_eNorm hd_int.aestronglyMeasurable]
    exact ENNReal.toReal_mono hd_mem2.eLpNorm_ne_top (eLpNorm_le_eLpNorm_of_exponent_le one_le_two)
  refine tendsto_nhds_unique hlim_L (hlim_R.congr' ?_)
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with ρ ⟨hρ0, hρ1⟩
  have hdiff : DiffContOnCl ℂ (fun z : ℂ ↦ x.diskFunction ((ρ : ℂ) * z)) (ball 0 1) :=
    DifferentiableOn.diffContOnCl (by
      rw [closure_ball 0 one_ne_zero]
      exact x.differentiableOn_diskFunction.comp (by fun_prop) fun z hz ↦ by
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hρ0.le]
        nlinarith [mem_closedBall_zero_iff.mp hz, norm_nonneg z])
  have htr := AddCircle.integral_haarAddCircle_comp_toCircle (T := 1)
    (fun z : ℂ ↦ poissonKernel 0 w z • x.diskFunction ((ρ : ℂ) * z)) 0 1
  simp only [Complex.ofReal_one, one_mul, add_zero] at htr
  rw [htr, ← hdiff.circleAverage_re_herglotzRieszKernel_smul hw]
  exact Real.circleAverage_congr_sphere fun z _ ↦ by simp [poissonKernel_eq_re_herglotzRieszKernel]

private lemma diskFunction_eq_integral_pk (x : HardySpace) {w : ℂ}
    (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    x.diskFunction w = ∫ s : UnitAddCircle, pk w s • (x : L2T) s ∂μT :=
  x.diskFunction_eq_integral_poissonKernel hw

private lemma norm_sq_diskFunction_le_pk_norm_sq (g : HardySpace) {w : ℂ}
    (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    ‖g.diskFunction w‖ ^ 2 ≤ ∫ s : UnitAddCircle, pk w s * ‖(g : L2T) s‖ ^ 2 ∂μT := by
  let g₂ : L2T := g; let c : ℝ := ∫ s : UnitAddCircle, pk w s * ‖g₂ s‖ ∂μT
  have h1 : Integrable (fun s : UnitAddCircle ↦ pk w s * ‖g₂ s‖ ^ 2) μT :=
    int_pk_mul (Lp.memLp g₂).norm.integrable_sq hw
  have h2 : Integrable (fun s : UnitAddCircle ↦ (2 * c) * (pk w s * ‖g₂ s‖)) μT :=
    (int_pk_mul ((Lp.memLp g₂).integrable one_le_two).norm hw).const_mul _
  have hgw_le : ‖g.diskFunction w‖ ≤ c := by
    rw [diskFunction_eq_integral_pk g hw]
    exact (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (Eventually.of_forall
      fun s ↦ by dsimp only; rw [norm_smul, Real.norm_of_nonneg (pk_nonneg hw s)]))
  have hvar : 0 ≤ ∫ s : UnitAddCircle, pk w s * (‖g₂ s‖ - c) ^ 2 ∂μT :=
    integral_nonneg fun s ↦ mul_nonneg (pk_nonneg hw s) (sq_nonneg _)
  have hexp : ∫ s : UnitAddCircle, pk w s * (‖g₂ s‖ - c) ^ 2 ∂μT =
      (∫ s : UnitAddCircle, pk w s * ‖g₂ s‖ ^ 2 ∂μT) - c ^ 2 := by
    have hsplit : (fun s : UnitAddCircle ↦ pk w s * (‖g₂ s‖ - c) ^ 2) =
        fun s ↦ (pk w s * ‖g₂ s‖ ^ 2 - (2 * c) * (pk w s * ‖g₂ s‖)) + pk w s * c ^ 2 :=
      funext fun _ ↦ by ring
    have h12 : Integrable (fun s : UnitAddCircle ↦
        pk w s * ‖g₂ s‖ ^ 2 - (2 * c) * (pk w s * ‖g₂ s‖)) μT := h1.sub h2
    rw [hsplit, integral_add h12 ((cont_int μT (cont_pk_haar hw)).mul_const (c ^ 2)),
      integral_sub h1 h2, integral_const_mul, integral_mul_const, integral_pk_haar hw, one_mul]
    change (∫ s, pk w s * ‖g₂ s‖ ^ 2 ∂μT) - 2 * c * c + c ^ 2 = _; ring
  exact (pow_le_pow_left₀ (norm_nonneg _) hgw_le 2).trans (by linarith)

private lemma re_herglotz_eq_int_pk (μ : Measure Circle) [IsFiniteMeasure μ] {w : ℂ}
    (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    (μ.herglotzTransform w).re = ∫ z : Circle, poissonKernel 0 w (z : ℂ) ∂μ := by
  rw [Measure.herglotzTransform_def, ← Complex.reCLM_apply,
    ← Complex.reCLM.integral_comp_comm (cont_int μ (cont_herglotzKernel hw))]
  exact integral_congr_ae (Eventually.of_forall fun z ↦ by
    change (((z : ℂ) + w) / ((z : ℂ) - w)).re = poissonKernel 0 w (z : ℂ)
    rw [poissonKernel_eq_re_herglotzRieszKernel]; simp [herglotzRieszKernel_def])

private lemma pk_circle_symm {r : ℝ} (z ζ : Circle) :
    poissonKernel 0 ((r : ℂ) * (ζ : ℂ)) (z : ℂ) = poissonKernel 0 ((r : ℂ) * (z : ℂ)) (ζ : ℂ) := by
  simp only [poissonKernel_def, sub_zero, norm_mul, Circle.norm_coe, mul_one]; congr 2
  have hfac (a b : Circle) :
      (a : ℂ) - (r : ℂ) * (b : ℂ) = (b : ℂ) * ((a : ℂ) * starRingEnd ℂ (b : ℂ) - (r : ℂ)) := by
    have hb : (b : ℂ) * starRingEnd ℂ (b : ℂ) = 1 := by
      rw [Complex.mul_conj', Circle.norm_coe]; norm_num
    linear_combination -(a : ℂ) * hb
  rw [hfac z ζ, hfac ζ z, norm_mul, norm_mul, Circle.norm_coe, Circle.norm_coe, one_mul, one_mul,
    ← Complex.norm_conj ((z : ℂ) * starRingEnd ℂ (ζ : ℂ) - (r : ℂ)), map_sub, map_mul,
    Complex.conj_ofReal, starRingEnd_self_apply, mul_comm]

private lemma measure_eq_zero_of_uniform_re_herglotzTransform_le
    {μ : Measure Circle} [IsFiniteMeasure μ] (ζ₁ : Circle) {δ : ℝ} (hδ : 0 < δ)
    (hunif : ∀ ε > 0, ∃ r₀ : ℝ, r₀ < 1 ∧ ∀ r ∈ Ioo r₀ 1, ∀ z : Circle,
      dist (z : ℂ) (ζ₁ : ℂ) ≤ δ → (μ.herglotzTransform ((r : ℂ) * (z : ℂ))).re ≤ ε) :
    μ {z : Circle | dist (z : ℂ) (ζ₁ : ℂ) < δ / 2} = 0 := by
  let K₀ : Set Circle := {z : Circle | dist (z : ℂ) (ζ₁ : ℂ) < δ / 2}
  let S : Set UnitAddCircle := {s : UnitAddCircle | dist (toC s) (ζ₁ : ℂ) ≤ δ}
  have hK₀_meas : MeasurableSet K₀ :=
    (isOpen_lt (continuous_subtypeVal.dist continuous_const : Continuous fun z : Circle ↦
      dist (z : ℂ) (ζ₁ : ℂ)) continuous_const).measurableSet
  have hS_meas : MeasurableSet S :=
    (isClosed_le (cont_toC.dist continuous_const) continuous_const).measurableSet
  suffices hreal : μ.real K₀ = 0 from (measureReal_eq_zero_iff (measure_ne_top μ K₀)).mp hreal
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) measureReal_nonneg; rw [zero_add]
  obtain ⟨r₀, hr₀, hr₀_bd⟩ := hunif (ε / 2) (by positivity)
  let r : ℝ := max (max r₀ 0) (1 - min (δ / 4) (δ ^ 2 / 64))
  have hr_lt1 : r < 1 :=
    max_lt (max_lt hr₀ zero_lt_one) (sub_lt_self 1 (lt_min (by positivity) (by positivity)))
  have hr_nn : 0 ≤ r := (le_max_right r₀ 0).trans (le_max_left (max r₀ 0) _)
  have hr_ge_r0 : r₀ ≤ r := (le_max_left r₀ 0).trans (le_max_left (max r₀ 0) _)
  have hr_ge_δ : 1 - min (δ / 4) (δ ^ 2 / 64) ≤ r := le_max_right (max r₀ 0) _
  let r' : ℝ := (r + 1) / 2
  have hr'_pos : 0 < r' := by dsimp [r']; linarith
  have hr'_lt1 : r' < 1 := by dsimp [r']; linarith
  have hr'_gt_r0 : r₀ < r' := by dsimp [r']; linarith
  have hr'_ge_δ : 1 - r' ≤ δ / 4 := by
    have : 1 - δ / 4 ≤ r := (sub_le_sub_left (min_le_left (δ / 4) (δ ^ 2 / 64)) 1).trans hr_ge_δ
    dsimp [r']; linarith
  have hr'_tail : (1 - r' ^ 2) / (δ / 4) ^ 2 ≤ 1 / 2 := by
    have h2 : 1 - r' ≤ δ ^ 2 / 64 := by
      have : 1 - δ ^ 2 / 64 ≤ r :=
        (sub_le_sub_left (min_le_right (δ / 4) (δ ^ 2 / 64)) 1).trans hr_ge_δ
      dsimp [r']; linarith
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have hReH_int : Integrable (fun s : UnitAddCircle ↦
      (μ.herglotzTransform ((r' : ℂ) * toC s)).re) μT :=
    cont_int μT (Complex.continuous_re.comp <|
      μ.differentiableOn_herglotzTransform.continuousOn.comp_continuous
        (continuous_const.mul cont_toC) fun _ ↦ mul_circle_mem_ball hr'_pos hr'_lt1 _)
  have hLHS_le : ∫ s in S, (μ.herglotzTransform ((r' : ℂ) * toC s)).re ∂μT ≤ ε / 2 := calc
    _ ≤ ∫ _ in S, (ε / 2) ∂μT := setIntegral_mono_on hReH_int.integrableOn integrableOn_const
          hS_meas fun s hs ↦ hr₀_bd r' ⟨hr'_gt_r0, hr'_lt1⟩ _ hs
    _ ≤ 1 * (ε / 2) := by
        rw [setIntegral_const, smul_eq_mul]
        exact mul_le_mul_of_nonneg_right
          (le_trans (measureReal_mono (μ := μT) (Set.subset_univ S)) (by simp [μT])) (by positivity)
    _ = ε / 2 := one_mul _
  let P : UnitAddCircle × Circle → ℝ := fun p ↦ poissonKernel 0 ((r' : ℂ) * toC p.1) (p.2 : ℂ)
  have hP_int : Integrable P ((μT.restrict S).prod μ) := cont_int _ (((by fun_prop :
      Continuous fun p : UnitAddCircle × Circle ↦
        ‖(p.2 : ℂ) - 0‖ ^ 2 - ‖(r' : ℂ) * toC p.1 - 0‖ ^ 2).div (by fun_prop) fun p ↦ by
      have htri := norm_sub_norm_le (p.2 : ℂ) ((r' : ℂ) * toC p.1)
      rw [Circle.norm_coe, norm_mul, Circle.norm_coe, mul_one,
        Complex.norm_of_nonneg hr'_pos.le] at htri
      simp only [sub_zero]; exact pow_ne_zero 2 (by linarith)).congr
        fun p ↦ (poissonKernel_def _ _ _).symm)
  have hswap : ∫ s in S, (μ.herglotzTransform ((r' : ℂ) * toC s)).re ∂μT =
      ∫ z : Circle, (∫ s in S, P (s, z) ∂μT) ∂μ :=
    (setIntegral_congr_fun hS_meas fun s _ ↦
      re_herglotz_eq_int_pk μ (mul_circle_mem_ball hr'_pos hr'_lt1 _)).trans
      (integral_integral_swap hP_int)
  have hinner_ge (z : Circle) (hz : z ∈ K₀) : (1 / 2 : ℝ) ≤ ∫ s in S, P (s, z) ∂μT := by
    rw [show (fun s : UnitAddCircle ↦ P (s, z)) = pk ((r' : ℂ) * (z : ℂ)) from
      funext fun s ↦ pk_circle_symm z (AddCircle.toCircle s)]
    have hw := mul_circle_mem_ball hr'_pos hr'_lt1 z; have hK_int := cont_int μT (cont_pk_haar hw)
    have hsplit := integral_add_compl hS_meas hK_int; rw [integral_pk_haar hw] at hsplit
    have hcompl_le : ∫ s in Sᶜ, pk ((r' : ℂ) * (z : ℂ)) s ∂μT ≤ 1 / 2 := calc
      _ ≤ ∫ _ in Sᶜ, (1 - r' ^ 2) / (δ / 4) ^ 2 ∂μT :=
          setIntegral_mono_on hK_int.integrableOn integrableOn_const hS_meas.compl fun s hs ↦ by
            have hs' : δ < dist (toC s) (ζ₁ : ℂ) := not_le.mp hs
            have hdz : δ / 2 < dist (toC s) (z : ℂ) := by
              linarith [dist_triangle (toC s) (z : ℂ) (ζ₁ : ℂ),
                show dist (z : ℂ) (ζ₁ : ℂ) < δ / 2 from hz]
            have htri := dist_triangle (toC s) ((r' : ℂ) * (z : ℂ)) (z : ℂ)
            rw [dist_mul_circle_self hr'_lt1.le z] at htri
            exact pk_tail_le hr'_pos hr'_lt1 (by positivity) (by rw [← dist_eq_norm]; linarith)
      _ ≤ 1 * (1 / 2) := by
          rw [setIntegral_const, smul_eq_mul]
          exact mul_le_mul (le_trans (measureReal_mono (μ := μT) (Set.subset_univ Sᶜ))
            (by simp [μT])) hr'_tail (div_nonneg (by nlinarith) (by positivity)) zero_le_one
      _ = 1 / 2 := one_mul _
    linarith
  have hRHS_ge : (1 / 2) * μ.real K₀ ≤ ∫ z : Circle, (∫ s in S, P (s, z) ∂μT) ∂μ := calc
    _ = ∫ _ in K₀, (1 / 2 : ℝ) ∂μ := by rw [setIntegral_const, smul_eq_mul, mul_comm]
    _ ≤ ∫ z in K₀, (∫ s in S, P (s, z) ∂μT) ∂μ := setIntegral_mono_on integrableOn_const
        hP_int.integral_prod_right.integrableOn hK₀_meas hinner_ge
    _ ≤ _ := setIntegral_le_integral hP_int.integral_prod_right (Eventually.of_forall fun z ↦
        integral_nonneg fun s ↦ TauCeti.poissonKernel_nonneg (by
          rw [sub_zero, sub_zero, Circle.norm_coe, norm_mul, Circle.norm_coe, mul_one,
            Complex.norm_of_nonneg hr'_pos.le]; exact hr'_lt1.le))
  linarith [hswap, hLHS_le, hRHS_ge]

private lemma measure_singleton_eq_zero_of_exp_decay_bound
    {μ : Measure Circle} [IsFiniteMeasure μ] (ζ₀ : Circle) {m : ℕ} {c_low C_g δ : ℝ}
    (hc_low : 0 < c_low) (hC_g : 0 ≤ C_g) (hδ : 0 < δ)
    (hbound : ∀ r ∈ Ioo (max 0 (1 - δ)) 1, c_low * (1 - r) ^ m ≤
      Real.exp (-(μ.herglotzTransform ((r : ℂ) * (ζ₀ : ℂ))).re) *
        (C_g / Real.sqrt (1 - r ^ 2))) : μ {ζ₀} = 0 := by
  by_contra hne; set c₀ : ℝ := μ.real {ζ₀}
  have hc₀ : 0 < c₀ := lt_of_le_of_ne measureReal_nonneg (Ne.symm fun h0 ↦
    hne ((measureReal_eq_zero_iff (measure_ne_top μ _)).mp h0))
  have hre_ge (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1) :
      c₀ / (1 - r) ≤ (μ.herglotzTransform ((r : ℂ) * (ζ₀ : ℂ))).re := by
    have hw := mul_circle_mem_ball hr0 hr1 ζ₀; rw [re_herglotz_eq_int_pk μ hw]
    have hK_c : Continuous fun z : Circle ↦ poissonKernel 0 ((r : ℂ) * (ζ₀ : ℂ)) (z : ℂ) :=
      (TauCeti.continuousOn_poissonKernel (c := 0) (w := (r : ℂ) * (ζ₀ : ℂ)) (s := sphere 0 1)
        fun h ↦ (mem_ball_zero_iff.mp hw).ne (mem_sphere_zero_iff_norm.mp h)).comp_continuous
        continuous_subtypeVal fun _ ↦ by rw [mem_sphere_zero_iff_norm, Circle.norm_coe]
    calc c₀ / (1 - r) ≤ c₀ * ((1 + r) / (1 - r)) := by
            rw [mul_div_assoc']; exact div_le_div_of_nonneg_right (by nlinarith) (by linarith)
      _ = ∫ z in ({ζ₀} : Set Circle), poissonKernel 0 ((r : ℂ) * (ζ₀ : ℂ)) (z : ℂ) ∂μ := by
            rw [setIntegral_singleton_eq, smul_eq_mul, show poissonKernel 0
              ((r : ℂ) * (ζ₀ : ℂ)) (ζ₀ : ℂ) = (1 + r) / (1 - r) by
              rw [poissonKernel_def, sub_zero, sub_zero, Circle.norm_coe, one_pow, norm_mul,
                Circle.norm_coe, mul_one, Complex.norm_of_nonneg hr0.le, ← dist_eq_norm, dist_comm,
                dist_mul_circle_self hr1.le ζ₀]; field_simp [(sub_pos.mpr hr1).ne']; ring]
      _ ≤ _ := setIntegral_le_integral (cont_int μ hK_c) (Eventually.of_forall fun _ ↦
            TauCeti.poissonKernel_nonneg (by
              simpa [Circle.norm_coe] using (mem_ball_zero_iff.mp hw).le))
  let N : ℕ := 2 * m + 1; let α : ℝ := c_low ^ 2 * (2 * c₀) ^ (N + 1) / ((N + 1).factorial : ℝ)
  have hα_pos : 0 < α := by positivity
  let t : ℝ := max (max 2 (2 / δ)) ((C_g ^ 2 + 1) / α + 1)
  have ht_pos : 0 < t := lt_of_lt_of_le (by norm_num) ((le_max_left _ _).trans (le_max_left _ _))
  let r : ℝ := 1 - 1 / t; have hr_1 : 1 - r = 1 / t := by dsimp [r]; ring
  have hr_pos : 0 < r := by
    have : 1 / t ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num)
      ((le_max_left _ _).trans (le_max_left _ _)); dsimp [r]; linarith
  have hr_lt1 : r < 1 := sub_lt_self 1 (by positivity)
  have hr_gt_δ : 1 - δ < r := by
    have h2δ : 2 / δ ≤ t := (le_max_right (2 : ℝ) (2 / δ)).trans (le_max_left _ _)
    have : 1 / t < δ := (div_lt_iff₀ ht_pos).mpr <| by linarith [(div_le_iff₀ hδ).mp h2δ]
    dsimp [r]; linarith
  have hexp_le : Real.exp (-(μ.herglotzTransform ((r : ℂ) * (ζ₀ : ℂ))).re) ≤
      Real.exp (-(c₀ * t)) := Real.exp_le_exp.mpr <| neg_le_neg <| by
    have h1 := hre_ge r hr_pos hr_lt1; rwa [hr_1, one_div, div_inv_eq_mul] at h1
  have hsq2 : c_low ^ 2 * (1 / t) ^ N ≤ C_g ^ 2 * Real.exp (-(2 * c₀ * t)) := by
    have h2 := pow_le_pow_left₀ (by positivity) ((hbound r ⟨max_lt hr_pos hr_gt_δ, hr_lt1⟩).trans
      (mul_le_mul_of_nonneg_right hexp_le (by positivity))) 2
    rw [mul_pow, ← pow_mul, mul_pow, ← Real.exp_natCast_mul, div_pow,
      Real.sq_sqrt (by nlinarith : 0 ≤ 1 - r ^ 2),
      show (2 : ℕ) * -(c₀ * t) = -(2 * c₀ * t) by push_cast; ring, mul_comm m 2] at h2
    have h1 := h2.trans (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left (sq_nonneg C_g) (sub_pos.mpr hr_lt1) (by nlinarith))
      (Real.exp_pos _).le)
    rw [hr_1, show C_g ^ 2 / (1 / t) = C_g ^ 2 * t by rw [one_div, div_inv_eq_mul]] at h1
    have h3 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ 1 / t)
    rw [show c_low ^ 2 * (1 / t) ^ (2 * m) * (1 / t) = c_low ^ 2 * (1 / t) ^ N by
          dsimp only [N]; rw [pow_succ]; ring,
      show Real.exp (-(2 * c₀ * t)) * (C_g ^ 2 * t) * (1 / t) =
        C_g ^ 2 * Real.exp (-(2 * c₀ * t)) by field_simp [ht_pos.ne']] at h3; exact h3
  have hcomb : α * t ≤ C_g ^ 2 := by
    have h1 := (mul_le_mul hsq2
      (Real.pow_div_factorial_le_exp (2 * c₀ * t) (by positivity) (N + 1))
      (by positivity) (by positivity)).trans_eq (by
        rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one])
    rwa [show c_low ^ 2 * (1 / t) ^ N * ((2 * c₀ * t) ^ (N + 1) / ((N + 1).factorial : ℝ)) =
        α * t by
      dsimp only [α]; rw [mul_pow, pow_succ t, one_div, inv_pow]
      field_simp [ht_pos.ne', (Nat.cast_pos (α := ℝ).mpr (Nat.factorial_pos (N + 1))).ne']] at h1
  have hlt : C_g ^ 2 + 1 < α * t := by
    rw [show C_g ^ 2 + 1 = α * ((C_g ^ 2 + 1) / α) from (mul_div_cancel₀ _ hα_pos.ne').symm]
    exact mul_lt_mul_of_pos_left (lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)) hα_pos
  linarith

private lemma measure_nhds_eq_zero_of_nonvanishing
    {f g : HardySpace} {μ : Measure Circle} [IsFiniteMeasure μ]
    (hfg_norm_ae : ∀ᵐ t ∂μT, ‖(g : L2T) t‖ = ‖(f : L2T) t‖)
    {Ω : Set ℂ} {F : ℂ → ℂ} (hΩ_open : IsOpen Ω) (hF_diff : DifferentiableOn ℂ F Ω)
    (hF_le : ∀ w ∈ Metric.ball (0 : ℂ) 1,
      ‖F w‖ ≤ Real.exp (-(μ.herglotzTransform w).re) * ‖g.diskFunction w‖)
    (hf_eq_F_ae : ∀ᵐ t : UnitAddCircle ∂μT, toC t ∈ Ω → (f : L2T) t = F (toC t))
    {ζ₁ : Circle} (hζ₁_mem : (ζ₁ : ℂ) ∈ Ω) (hF_ne : F (ζ₁ : ℂ) ≠ 0) :
    ∃ V ∈ 𝓝 ζ₁, μ V = 0 := by
  let f₂ : L2T := f; let u_f : UnitAddCircle → ℝ := fun s ↦ ‖f₂ s‖ ^ 2
  have hu_f_int : Integrable u_f μT := (Lp.memLp f₂).norm.integrable_sq
  have hF_pos : 0 < ‖F (ζ₁ : ℂ)‖ := norm_pos_iff.mpr hF_ne
  obtain ⟨ρ, hρ_pos, hρ_sub⟩ := Metric.eventually_nhds_iff.mp <|
    (Filter.eventually_mem_set.mpr (hΩ_open.mem_nhds hζ₁_mem)).and
      ((hF_diff.continuousOn.continuousAt (hΩ_open.mem_nhds hζ₁_mem)).norm.eventually
        (Ici_mem_nhds (half_lt_self hF_pos)))
  let η : ℝ := min (ρ / 4) (1 / 4); have hη_pos : 0 < η := lt_min (by positivity) (by norm_num)
  have hcb_sub : ∀ z ∈ closedBall (ζ₁ : ℂ) (2 * η), z ∈ Ω ∧ ‖F (ζ₁ : ℂ)‖ / 2 ≤ ‖F z‖ :=
    fun z hz ↦ hρ_sub (lt_of_le_of_lt (mem_closedBall.mp hz)
      (by linarith [min_le_left (ρ / 4) (1 / 4)]))
  let m₀ : ℝ := ‖F (ζ₁ : ℂ)‖ / 2; have hm₀_pos : 0 < m₀ := by positivity
  have hunif_sq := (isCompact_closedBall (ζ₁ : ℂ) (2 * η)).uniformContinuousOn_of_continuous
    (((hF_diff.continuousOn.mono fun w hw ↦ (hcb_sub w hw).1).norm).pow 2)
  refine ⟨{z : Circle | dist (z : ℂ) (ζ₁ : ℂ) < (η / 2) / 2},
    (isOpen_lt (continuous_subtypeVal.dist continuous_const) continuous_const).mem_nhds
      (by change dist (ζ₁ : ℂ) (ζ₁ : ℂ) < _; rw [dist_self]; positivity),
    measure_eq_zero_of_uniform_re_herglotzTransform_le ζ₁ (δ := η / 2) (by positivity) ?_⟩
  intro ε hε; let η_ε : ℝ := 2 * ε * m₀ ^ 2
  obtain ⟨δ₁, hδ₁_pos, hδ₁_unif⟩ :=
    Metric.uniformContinuousOn_iff.mp hunif_sq (η_ε / 2) (by positivity)
  let δ₂ : ℝ := min (δ₁ / 3) (η / 2)
  have hδ₂_pos : 0 < δ₂ := lt_min (by positivity) (by positivity)
  let I_tot : ℝ := ∫ s : UnitAddCircle, u_f s ∂μT
  have hI_nn : 0 ≤ I_tot := integral_nonneg fun _ ↦ sq_nonneg _
  let r₀ : ℝ := max (max (1 / 2) (1 - δ₂ / 2)) (1 - (η_ε / 2) * (δ₂ / 2) ^ 2 / (2 * (I_tot + 1)))
  refine ⟨r₀, max_lt (max_lt (by norm_num) (sub_lt_self 1 (by positivity)))
    (sub_lt_self 1 (by positivity)), fun r ⟨hr_lo, hr_hi⟩ z hz_dist ↦ ?_⟩
  have hr_pos : 0 < r := lt_of_lt_of_le (by norm_num)
    ((le_max_left _ _).trans ((le_max_left _ _).trans hr_lo.le))
  have h1r_lt : 1 - r < δ₂ / 2 := by
    linarith [((le_max_right (1 / 2 : ℝ) (1 - δ₂ / 2)).trans (le_max_left _ _)).trans_lt hr_lo]
  let w : ℂ := (r : ℂ) * (z : ℂ); have hw_ball := mul_circle_mem_ball hr_pos hr_hi z
  have hw_cb : w ∈ closedBall (ζ₁ : ℂ) (2 * η) := by
    rw [mem_closedBall]; linarith [dist_triangle w (z : ℂ) (ζ₁ : ℂ),
      dist_mul_circle_self hr_hi.le z, min_le_right (δ₁ / 3) (η / 2)]
  have hdiff_le : (∫ s : UnitAddCircle, pk w s * u_f s ∂μT) - ‖F w‖ ^ 2 ≤ η_ε := by
    let U_z : Set UnitAddCircle := {s : UnitAddCircle | dist (toC s) (z : ℂ) < δ₂}
    have hUz_meas : MeasurableSet U_z :=
      (isOpen_lt (cont_toC.dist continuous_const) continuous_const).measurableSet
    have hdiff_int : Integrable (fun s : UnitAddCircle ↦ pk w s * (u_f s - ‖F w‖ ^ 2)) μT :=
      int_pk_mul (hu_f_int.sub (integrable_const (‖F w‖ ^ 2))) hw_ball
    have hK_int := cont_int μT (cont_pk_haar hw_ball)
    rw [show (∫ s : UnitAddCircle, pk w s * u_f s ∂μT) - ‖F w‖ ^ 2 =
          ∫ s : UnitAddCircle, pk w s * (u_f s - ‖F w‖ ^ 2) ∂μT by
        conv_lhs => rw [show ‖F w‖ ^ 2 = ∫ s : UnitAddCircle, pk w s * ‖F w‖ ^ 2 ∂μT by
          rw [integral_mul_const, integral_pk_haar hw_ball, one_mul]]
        rw [← integral_sub (int_pk_mul hu_f_int hw_ball) (hK_int.mul_const _)]
        exact integral_congr_ae (Eventually.of_forall fun _ ↦ by ring),
      ← integral_add_compl hUz_meas hdiff_int]
    have hnear : ∫ s in U_z, pk w s * (u_f s - ‖F w‖ ^ 2) ∂μT ≤ η_ε / 2 := calc
      _ ≤ ∫ s in U_z, pk w s * (η_ε / 2) ∂μT := by
          refine setIntegral_mono_ae_restrict hdiff_int.integrableOn
            (hK_int.mul_const _).integrableOn ?_
          filter_upwards [ae_restrict_of_ae hf_eq_F_ae, ae_restrict_mem hUz_meas] with s hs_eq hs_m
          have hs_cb : toC s ∈ closedBall (ζ₁ : ℂ) (2 * η) := by
            rw [mem_closedBall]; linarith [dist_triangle (toC s) (z : ℂ) (ζ₁ : ℂ),
              min_le_right (δ₁ / 3) (η / 2), show dist (toC s) (z : ℂ) < δ₂ from hs_m]
          have hcl := hδ₁_unif _ hs_cb w hw_cb (by
            have htri := dist_triangle (toC s) (z : ℂ) w
            rw [dist_comm (z : ℂ) w, dist_mul_circle_self hr_hi.le z] at htri
            linarith [min_le_left (δ₁ / 3) (η / 2), show dist (toC s) (z : ℂ) < δ₂ from hs_m])
          rw [Real.dist_eq, abs_lt] at hcl
          rw [show u_f s = ‖F (toC s)‖ ^ 2 by dsimp only [u_f, f₂]; rw [hs_eq (hcb_sub _ hs_cb).1]]
          exact mul_le_mul_of_nonneg_left hcl.2.le (pk_nonneg hw_ball s)
      _ ≤ 1 * (η_ε / 2) := by
          rw [integral_mul_const]; exact mul_le_mul_of_nonneg_right
            ((setIntegral_le_integral hK_int (Eventually.of_forall (pk_nonneg hw_ball))).trans_eq
              (integral_pk_haar hw_ball)) (by positivity)
      _ = η_ε / 2 := one_mul _
    have hfar : ∫ s in U_zᶜ, pk w s * (u_f s - ‖F w‖ ^ 2) ∂μT ≤ η_ε / 2 := calc
      _ ≤ ∫ s in U_zᶜ, ((1 - r ^ 2) / (δ₂ / 2) ^ 2) * u_f s ∂μT :=
          setIntegral_mono_on hdiff_int.integrableOn (hu_f_int.const_mul _).integrableOn
            hUz_meas.compl fun s hs ↦ by
              have hs' : δ₂ ≤ dist (toC s) (z : ℂ) := not_lt.mp hs
              have htri := dist_triangle (toC s) w (z : ℂ)
              rw [dist_mul_circle_self hr_hi.le z] at htri
              exact (mul_le_mul_of_nonneg_left (by linarith [sq_nonneg ‖F w‖])
                (pk_nonneg hw_ball s)).trans (mul_le_mul_of_nonneg_right
                  (pk_tail_le hr_pos hr_hi (by positivity) (by rw [← dist_eq_norm]; linarith))
                  (sq_nonneg _))
      _ ≤ ((1 - r ^ 2) / (δ₂ / 2) ^ 2) * I_tot := by
          rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left
            (setIntegral_le_integral hu_f_int (Eventually.of_forall fun _ ↦ sq_nonneg _))
            (div_nonneg (by nlinarith) (by positivity))
      _ ≤ η_ε / 2 := by
          have h1 : 1 - r ≤ (η_ε / 2) * (δ₂ / 2) ^ 2 / (2 * (I_tot + 1)) := by
            linarith [(le_max_right (max (1 / 2) (1 - δ₂ / 2)) _).trans_lt hr_lo]
          rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
          have h3 := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (I_tot + 1))).mp h1
          have h1r2 : 1 - r ^ 2 ≤ 2 * (1 - r) := by nlinarith
          nlinarith [mul_le_mul_of_nonneg_right h1r2 hI_nn]
    linarith
  have hre_nn : 0 ≤ (μ.herglotzTransform w).re := μ.re_herglotzTransform_nonneg hw_ball
  have hsq_bd : ‖F w‖ ^ 2 * Real.exp (2 * (μ.herglotzTransform w).re) ≤
      ∫ s : UnitAddCircle, pk w s * u_f s ∂μT := by
    have h1 := pow_le_pow_left₀ (norm_nonneg _) (hF_le w hw_ball) 2
    rw [mul_pow, ← Real.exp_natCast_mul, show (2 : ℕ) * -(μ.herglotzTransform w).re =
      -(2 * (μ.herglotzTransform w).re) by push_cast; ring] at h1
    have h2 : ‖g.diskFunction w‖ ^ 2 ≤ ∫ s : UnitAddCircle, pk w s * u_f s ∂μT :=
      (norm_sq_diskFunction_le_pk_norm_sq g hw_ball).trans_eq <|
        integral_congr_ae (hfg_norm_ae.mono fun s hs ↦ by dsimp only [u_f, f₂]; rw [hs])
    have h3 := mul_le_mul_of_nonneg_right
      (h1.trans (mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le))
      (Real.exp_pos (2 * (μ.herglotzTransform w).re)).le
    rwa [mul_right_comm, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at h3
  have hlin : ‖F w‖ ^ 2 * (1 + 2 * (μ.herglotzTransform w).re) ≤ ‖F w‖ ^ 2 + η_ε :=
    (mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (2 * (μ.herglotzTransform w).re)])
      (sq_nonneg _)).trans (hsq_bd.trans (by linarith))
  have hm02 : m₀ ^ 2 ≤ ‖F w‖ ^ 2 := pow_le_pow_left₀ hm₀_pos.le (hcb_sub w hw_cb).2 2
  nlinarith [sq_pos_of_pos hm₀_pos]

private lemma countable_nhds_cover {S : Set Circle} {P : Circle → Set Circle → Prop}
    (h : ∀ z ∈ S, ∃ V ∈ 𝓝 z, P z V) :
    ∃ t ⊆ S, t.Countable ∧ ∃ W : Circle → Set Circle,
      (∀ z ∈ t, P z (W z)) ∧ S ⊆ ⋃ z ∈ t, W z := by
  have hcov : ∀ z : Circle, ∃ W : Set Circle, z ∈ S → W ∈ 𝓝[S] z ∧ P z W := fun z ↦ by
    by_cases hz : z ∈ S
    · obtain ⟨V, hVn, hVP⟩ := h z hz; exact ⟨V, fun _ ↦ ⟨nhdsWithin_le_nhds hVn, hVP⟩⟩
    · exact ⟨Set.univ, fun h ↦ absurd h hz⟩
  choose W hW using hcov
  obtain ⟨t, ht_sub, ht_ct, ht_cov⟩ :=
    TopologicalSpace.countable_cover_nhdsWithin (fun z hz ↦ (hW z hz).1)
  exact ⟨t, ht_sub, ht_ct, W, fun z hz ↦ (hW z (ht_sub hz)).2, ht_cov⟩

/-- **Singular-Inner Characterization for Functions Analytic Across $\mathbb{T} \setminus \{1\}$.**
Let $f \in H^2(\mathbb{T})$ ($f \ne 0$) factor as $f = T_b (T_s g)$ with $b$ inner, $s$ singular
inner, and $g \in H^2(\mathbb{T})$. If $F_f$ agrees on $B(0, 1)$ with a function $F$ holomorphic
on an open set $\Omega \supseteq \overline{B(0, 1)} \setminus \{1\}$, then $s$ is a unimodular
multiple of `atomicSingularInner c` for some $c \ge 0$. -/
theorem exists_atomicSingularInner_of_analytic_punctured_closedBall
    {f g : HardySpace} {b s : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (hf : f ≠ 0) (hb : IsInnerMultiplier b) (hs : IsSingularInnerMultiplier s)
    (hfac : f = toeplitz b (toeplitz s g))
    {Ω : Set ℂ} {F : ℂ → ℂ} (hΩ_open : IsOpen Ω)
    (hΩ_sub : Metric.closedBall (0 : ℂ) 1 \ {1} ⊆ Ω)
    (hF_diff : DifferentiableOn ℂ F Ω)
    (hF_eq : Set.EqOn f.diskFunction F (Metric.ball (0 : ℂ) 1)) :
    ∃ (u : Circle) (c : ℝ), 0 ≤ c ∧ s = (u : ℂ) • atomicSingularInner c := by
  let F_s : ℂ → ℂ := (toeplitz s (hardyBasis 0)).diskFunction
  have hsc : IsSimplyConnected (Metric.ball (0 : ℂ) 1) := by
    have : ContractibleSpace (Metric.ball (0 : ℂ) 1) := Metric.contractibleSpace_ball zero_lt_one
    exact SimplyConnectedSpace.ofContractible _
  obtain ⟨L, hL_diff, hL_exp⟩ := TauCeti.exists_differentiableOn_eqOn_exp_comp hsc isOpen_ball
    (toeplitz s (hardyBasis 0)).differentiableOn_diskFunction
    (by rintro ⟨w, hw, h0⟩; exact hs.2 w hw h0)
  have hH_re : ∀ w ∈ Metric.ball (0 : ℂ) 1, 0 ≤ (-L w).re := fun w hw ↦ by
    have hnorm : ‖F_s w‖ ≤ 1 :=
      (norm_diskFunction_toeplitz_hardyBasis_zero_le
        hs.isInnerMultiplier.mem_hardyMultiplierAlgebra hw).trans
        hs.isInnerMultiplier.norm_eq_one.le
    rw [← show Complex.exp (L w) = F_s w from hL_exp hw, Complex.norm_exp,
      Real.exp_le_one_iff] at hnorm; rw [Complex.neg_re]; linarith
  obtain ⟨μ, hμ_fin, hμ_rep⟩ :=
    TauCeti.exists_isFiniteMeasure_eq_herglotzTransform_add hL_diff.neg hH_re
  let u : Circle := Circle.exp (L 0).im
  have hFs_rep (w : ℂ) (hw : w ∈ Metric.ball (0 : ℂ) 1) :
      F_s w = (u : ℂ) * Complex.exp (-μ.herglotzTransform w) := by
    have h1 := hμ_rep w hw
    simp only [Pi.neg_apply, Complex.neg_im, Complex.ofReal_neg, neg_mul] at h1
    rw [← show Complex.exp (L w) = F_s w from hL_exp hw,
      show L w = -μ.herglotzTransform w + ((L 0).im : ℂ) * Complex.I by linear_combination -h1,
      Complex.exp_add, mul_comm, ← Circle.coe_exp (L 0).im]
  have hF_le (w : ℂ) (hw : w ∈ Metric.ball (0 : ℂ) 1) :
      ‖F w‖ ≤ Real.exp (-(μ.herglotzTransform w).re) * ‖g.diskFunction w‖ := by
    have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
    rw [← hF_eq hw, hfac, diskFunction_toeplitz_apply hb.mem_hardyMultiplierAlgebra _ hw1,
      diskFunction_toeplitz_apply hs.isInnerMultiplier.mem_hardyMultiplierAlgebra _ hw1,
      norm_mul, norm_mul,
      show ‖F_s w‖ = Real.exp (-(μ.herglotzTransform w).re) by
        rw [hFs_rep w hw, norm_mul, Circle.norm_coe, one_mul, Complex.norm_exp, Complex.neg_re]]
    exact (mul_le_mul_of_nonneg_right
      ((norm_diskFunction_toeplitz_hardyBasis_zero_le hb.mem_hardyMultiplierAlgebra hw).trans
        hb.norm_eq_one.le)
      (by positivity)).trans_eq (one_mul _)
  have hfg_norm_ae : ∀ᵐ t ∂μT, ‖(g : L2T) t‖ = ‖(f : L2T) t‖ := by
    let f₂ : L2T := f; let g₂ : L2T := g
    have h1_ae : (f₂ : UnitAddCircle → ℂ) =ᵐ[μT]
        (Lp.multiplicationOperator b (Lp.multiplicationOperator s g₂) : L2T) := by
      rw [show f₂ = Lp.multiplicationOperator b (Lp.multiplicationOperator s g₂) by
        change (f : L2T) = _
        rw [hfac, coe_toeplitz_apply_of_mem_hardyMultiplierAlgebra hb.mem_hardyMultiplierAlgebra,
          coe_toeplitz_apply_of_mem_hardyMultiplierAlgebra
            hs.isInnerMultiplier.mem_hardyMultiplierAlgebra]]
    filter_upwards [h1_ae, Lp.multiplicationOperator_ae b (Lp.multiplicationOperator s g₂),
      Lp.multiplicationOperator_ae s g₂, hb.ae_norm_eq_one,
      hs.isInnerMultiplier.ae_norm_eq_one] with t ht hmb hms hb1 hs1
    change ‖g₂ t‖ = ‖f₂ t‖; rw [ht, hmb, hms, norm_smul, norm_smul, hb1, hs1, one_mul, one_mul]
  obtain ⟨ns, hns_mono, hf_seq_ae⟩ := exists_radialSeq_tendsto_ae f
  have hf_eq_F_ae : ∀ᵐ t : UnitAddCircle ∂μT, toC t ∈ Ω → (f : L2T) t = F (toC t) :=
    hf_seq_ae.mono fun t ht hmem ↦ tendsto_nhds_unique ht ((((hF_diff.continuousOn.continuousAt
      (hΩ_open.mem_nhds hmem)).tendsto.comp (by
        simpa using (Complex.continuous_ofReal.tendsto 1 |>.comp
          (tendsto_radialSeq.comp hns_mono.tendsto_atTop)).mul_const _))).congr fun k ↦
      (hF_eq (mul_circle_mem_ball (radialSeq_pos _) (radialSeq_lt_one _) _)).symm)
  let S_nz : Set Circle := {z : Circle | z ≠ 1 ∧ F (z : ℂ) ≠ 0}
  have hμ_nz : μ S_nz = 0 := by
    obtain ⟨t, _, ht_ct, W, hW0, ht_cov⟩ := countable_nhds_cover (S := S_nz)
      (P := fun _ V ↦ μ V = 0) fun z hz ↦ measure_nhds_eq_zero_of_nonvanishing hfg_norm_ae
        hΩ_open hF_diff hF_le hf_eq_F_ae
        (hΩ_sub ⟨by rw [mem_closedBall_zero_iff, Circle.norm_coe],
          fun h ↦ hz.1 (Circle.ext h)⟩) hz.2
    exact measure_mono_null ht_cov ((measure_biUnion_null_iff ht_ct).mpr hW0)
  let S_zero : Set Circle := {z : Circle | z ≠ 1 ∧ F (z : ℂ) = 0}
  have hS_zero_data : ∀ ζ₀ ∈ S_zero, (∃ U ∈ 𝓝 ζ₀, U ∩ S_zero ⊆ {ζ₀}) ∧ μ {ζ₀} = 0 := by
    rintro ζ₀ ⟨hζ₀_ne1, _⟩
    have hζ₀_mem : (ζ₀ : ℂ) ∈ Ω :=
      hΩ_sub ⟨by rw [mem_closedBall_zero_iff, Circle.norm_coe], fun h ↦ hζ₀_ne1 (Circle.ext h)⟩
    obtain ⟨m, g₀, hg₀_an, hg₀_ne, hg₀_ev⟩ :=
      (hF_diff.analyticAt (hΩ_open.mem_nhds hζ₀_mem)).exists_eventuallyEq_pow_smul_ne_zero_iff.mpr
        fun hev ↦ by
          obtain ⟨ρ, hρ_pos, hρ⟩ := Metric.eventually_nhds_iff.mp hev
          let r₁ : ℝ := 1 - min (ρ / 2) (1 / 2)
          have hr₁_lt1 : r₁ < 1 := sub_lt_self 1 (lt_min (by positivity) (by norm_num))
          let w₀ : ℂ := (r₁ : ℂ) * (ζ₀ : ℂ)
          have hw₀_ball : w₀ ∈ Metric.ball (0 : ℂ) 1 :=
            mul_circle_mem_ball (by dsimp [r₁]; linarith [min_le_right (ρ / 2) (1 / 2)]) hr₁_lt1 ζ₀
          have hw₀_dist : dist w₀ (ζ₀ : ℂ) < ρ := by
            rw [dist_mul_circle_self hr₁_lt1.le ζ₀]; dsimp [r₁]
            linarith [min_le_left (ρ / 2) (1 / 2)]
          exact hf ((HardySpace.eqOn_diskFunction_zero_iff f).mp <|
            f.analyticOnNhd_diskFunction.eqOn_zero_of_preconnected_of_eventuallyEq_zero
              (convex_ball (0 : ℂ) 1).isPreconnected hw₀_ball (by
                filter_upwards [isOpen_ball.mem_nhds hw₀_ball,
                  isOpen_ball.mem_nhds (mem_ball.mpr hw₀_dist)] with z hz1 hz2
                rw [hF_eq hz1]; exact hρ hz2))
    have hg₀_pos : 0 < ‖g₀ (ζ₀ : ℂ)‖ := norm_pos_iff.mpr hg₀_ne
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp <|
      (hg₀_ev.mono fun z hz ↦ by simpa [smul_eq_mul] using hz).and
        (hg₀_an.continuousAt.norm.eventually (Ici_mem_nhds (half_lt_self hg₀_pos)))
    refine ⟨⟨{z : Circle | dist (z : ℂ) (ζ₀ : ℂ) < δ},
      (isOpen_lt (continuous_subtypeVal.dist continuous_const) continuous_const).mem_nhds
        (by change dist (ζ₀ : ℂ) (ζ₀ : ℂ) < δ; rwa [dist_self]), ?_⟩, ?_⟩
    · rintro z ⟨hz_dist, _, hz_F0⟩; by_contra hne
      obtain ⟨hfac_z, hge_z⟩ := hδ hz_dist
      exact mul_ne_zero (pow_ne_zero m (sub_ne_zero.mpr fun h ↦ hne (Circle.ext h)))
        (norm_pos_iff.mp (lt_of_lt_of_le (by positivity) hge_z)) (hz_F0 ▸ hfac_z).symm
    · refine measure_singleton_eq_zero_of_exp_decay_bound ζ₀ (m := m) (c_low := ‖g₀ (ζ₀ : ℂ)‖ / 2)
        (C_g := ‖g‖) (δ := δ) (by positivity) (norm_nonneg g) hδ_pos fun r ⟨hr_lo, hr_hi⟩ ↦ ?_
      have hr_pos : 0 < r := (le_max_left _ _).trans_lt hr_lo
      let w : ℂ := (r : ℂ) * (ζ₀ : ℂ); have hw_ball := mul_circle_mem_ball hr_pos hr_hi ζ₀
      obtain ⟨hfac_w, hge_w⟩ := hδ (by
        rw [dist_mul_circle_self hr_hi.le ζ₀]; linarith [(le_max_right _ _).trans_lt hr_lo])
      refine (show ‖g₀ (ζ₀ : ℂ)‖ / 2 * (1 - r) ^ m ≤ ‖F w‖ by
          rw [hfac_w, norm_mul, norm_pow, ← dist_eq_norm, dist_mul_circle_self hr_hi.le ζ₀,
            mul_comm]
          exact mul_le_mul_of_nonneg_left hge_w (pow_nonneg (sub_nonneg.mpr hr_hi.le) m)).trans
        ((hF_le w hw_ball).trans (mul_le_mul_of_nonneg_left (by
          have hwn : ‖w‖ = r := by
            dsimp [w]; rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_of_nonneg hr_pos.le]
          simpa [hwn] using g.norm_diskFunction_le (mem_ball_zero_iff.mp hw_ball))
          (Real.exp_pos _).le))
  have hS_zero_ct : S_zero.Countable := by
    obtain ⟨t, _, ht_ct, U, hUs, ht_cov⟩ := countable_nhds_cover (S := S_zero)
      (P := fun z U ↦ U ∩ S_zero ⊆ {z}) fun z hz ↦ (hS_zero_data z hz).1
    exact ht_ct.mono fun z hz ↦ by
      rcases Set.mem_iUnion₂.mp (ht_cov hz) with ⟨z₀, hz₀t, hz_in⟩
      rwa [Set.mem_singleton_iff.mp (hUs z₀ hz₀t ⟨hz_in, hz⟩)]
  have hμ_zero : μ S_zero = 0 := by
    rw [show S_zero = ⋃ z ∈ S_zero, ({z} : Set Circle) by ext z; simp]
    exact (measure_biUnion_null_iff hS_zero_ct).mpr fun z hz ↦ (hS_zero_data z hz).2
  have hμ_compl : μ ({1}ᶜ : Set Circle) = 0 :=
    measure_mono_null (show ({1}ᶜ : Set Circle) ⊆ S_nz ∪ S_zero from fun z (hz1 : z ≠ 1) ↦
      if h : F (z : ℂ) = 0 then Or.inr ⟨hz1, h⟩ else Or.inl ⟨hz1, h⟩)
      (measure_union_null hμ_nz hμ_zero)
  let c : ℝ := μ.real {1}
  refine ⟨u, c, measureReal_nonneg, eq_of_eqOn_diskFunction_toeplitz
    hs.isInnerMultiplier.mem_hardyMultiplierAlgebra
    (Subalgebra.smul_mem hardyMultiplierAlgebra
      (isInnerMultiplier_atomicSingularInner c measureReal_nonneg).mem_hardyMultiplierAlgebra
      (u : ℂ)) fun w hw ↦ ?_⟩
  have hherg : μ.herglotzTransform w = (c : ℂ) * ((1 + w) / (1 - w)) := by
    rw [Measure.herglotzTransform_def, ← integral_add_compl (measurableSet_singleton (1 : Circle))
      (cont_int μ (cont_herglotzKernel hw)), setIntegral_measure_zero _ hμ_compl, add_zero,
      setIntegral_singleton_eq, Complex.real_smul]; simp [c]
  rw [map_smul, smul_apply, HardySpace.diskFunction_smul,
    diskFunction_toeplitz_atomicSingularInner c measureReal_nonneg (hardyBasis 0)
      (mem_ball_zero_iff.mp hw),
    HardySpace.diskFunction_hardyBasis, pow_zero, mul_one]
  change F_s w = _; rw [hFs_rep w hw, hherg, neg_mul_eq_neg_mul, mul_div_assoc]

/-- Combined canonical factorization for nonzero Hardy functions extending holomorphically across
$\overline{B(0, 1)} \setminus \{1\}$. -/
theorem exists_canonical_factorization_atomic_of_analytic_punctured_closedBall
    {f : HardySpace} (hf : f ≠ 0) {Ω : Set ℂ} {F : ℂ → ℂ} (hΩ_open : IsOpen Ω)
    (hΩ_sub : Metric.closedBall (0 : ℂ) 1 \ {1} ⊆ Ω)
    (hF_diff : DifferentiableOn ℂ F Ω)
    (hF_eq : Set.EqOn f.diskFunction F (Metric.ball (0 : ℂ) 1)) :
    ∃ (b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) (u : Circle) (c : ℝ) (g : HardySpace),
      0 ≤ c ∧ IsBlaschkeMultiplier b ∧ IsOuterHardy g ∧
        f = toeplitz b (toeplitz ((u : ℂ) • atomicSingularInner c) g) := by
  obtain ⟨b, s, g, hb, hs, hg, hfac⟩ := exists_canonical_factorization hf
  obtain ⟨u, c, hc, rfl⟩ := exists_atomicSingularInner_of_analytic_punctured_closedBall
    hf hb.isInnerMultiplier hs hfac hΩ_open hΩ_sub hF_diff hF_eq
  exact ⟨b, u, c, g, hc, hb, hg, hfac⟩

/-- If a nonzero Hardy function $f$ vanishes nowhere on $B(0, 1)$ and extends holomorphically
across $\overline{B(0, 1)} \setminus \{1\}$, then $f = T_{S_c} g$ for some $c \ge 0$ and outer
$g \in H^2(\mathbb{T})$. -/
theorem exists_atomicSingularInner_mul_outer_of_analytic_punctured_closedBall_of_ne_zero
    {f : HardySpace} (hf : f ≠ 0) (hf_nz : ∀ w ∈ Metric.ball (0 : ℂ) 1, f.diskFunction w ≠ 0)
    {Ω : Set ℂ} {F : ℂ → ℂ} (hΩ_open : IsOpen Ω)
    (hΩ_sub : Metric.closedBall (0 : ℂ) 1 \ {1} ⊆ Ω)
    (hF_diff : DifferentiableOn ℂ F Ω)
    (hF_eq : Set.EqOn f.diskFunction F (Metric.ball (0 : ℂ) 1)) :
    ∃ (c : ℝ) (g : HardySpace),
      0 ≤ c ∧ IsOuterHardy g ∧ f = toeplitz (atomicSingularInner c) g := by
  obtain ⟨b, u, c, g, hc, hb, hg, hfac⟩ :=
    exists_canonical_factorization_atomic_of_analytic_punctured_closedBall
      hf hΩ_open hΩ_sub hF_diff hF_eq
  obtain ⟨v, rfl⟩ := hb.eq_smul_one_of_forall_diskFunction_ne_zero fun w hw h0 ↦ by
    have hf0 := hf_nz w hw
    rw [hfac, diskFunction_toeplitz_apply hb.isInnerMultiplier.mem_hardyMultiplierAlgebra _
      (mem_ball_zero_iff.mp hw), h0, zero_mul] at hf0
    exact hf0 rfl
  refine ⟨c, ((v : ℂ) * (u : ℂ)) • g, hc,
    hg.smul (mul_ne_zero (Circle.coe_ne_zero v) (Circle.coe_ne_zero u)), ?_⟩
  rw [hfac, toeplitz_circle_smul_one v, map_smul, smul_apply, smul_apply,
    ContinuousLinearMap.id_apply, smul_smul, map_smul]

end AnalyticAcrossPuncturedCircle

end TauCeti
