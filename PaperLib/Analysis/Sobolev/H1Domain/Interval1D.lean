/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Sobolev.H1Domain.Basic
public import PaperLib.Analysis.Sobolev.IntervalEmbedding
public import Mathlib.Topology.MetricSpace.Holder
public import TauCeti.Analysis.Sobolev.W1p.Interval.Representative
import PaperLib.Analysis.Sobolev.IntervalDirichlet
import PaperLib.Analysis.Sobolev.IntervalWirtinger
import TauCeti.Analysis.Sobolev.W1p.Interval.AbsolutelyContinuous
import TauCeti.Analysis.Sobolev.W1p.Interval.Trace
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.Topology.MetricSpace.Holder

/-!
# One-Dimensional Sobolev Spaces `H¹(a, b)` and `H¹₀(a, b)`

This module specializes the Hilbert-space domain API of
`PaperLib.Analysis.Sobolev.H1Domain.Basic` to bounded open intervals `(a, b) ⊆ ℝ` (`a < b`).
It packages the continuous representative, the fundamental theorem of calculus and absolute
continuity equivalences, the sharp `1/2`-Hölder Morrey embedding, the continuous `L^∞` embedding,
the boundary-vanishing characterization of `H¹₀(a, b)`, the sharp Wirtinger/Poincaré inequality
with its fundamental sine-mode extremizer, and integration by parts.

## Main definitions

* `SobolevH1.intervalOpen`: the open interval `(a, b)` as an element of `Opens ℝ`.
* `SobolevH1.IntervalH1`, `SobolevH1.intervalH1ZeroSubmodule`, `SobolevH1.IntervalH1Zero`:
  the Hilbert Sobolev spaces `H¹(a, b)` and `H¹₀(a, b)`.
* `SobolevH1.MemIntervalH1`, `SobolevH1.MemIntervalH1.toIntervalH1`, `SobolevH1.weakDeriv1D`:
  the raw-function membership predicate on `(a, b)`, its canonical lift to `IntervalH1 a b`,
  and its canonical weak derivative representative.
* `SobolevH1.intervalContRepL` and `SobolevH1.intervalContRep`: the continuous linear map
  `H¹(a, b) →L[ℝ] C([a, b], ℝ)` and its real-valued extension to `ℝ`.
* `SobolevH1.intervalTraceL`: the continuous endpoint trace `H¹(a, b) →L[ℝ] ℝ × ℝ`.
* `SobolevH1.intervalSineMode`: the fundamental Dirichlet sine mode in `H¹₀(a, b)`.

## Main theorems

* `SobolevH1.intervalContRep_sub_eq_integral_gradient`: fundamental theorem of calculus on `[a, b]`.
* `SobolevH1.memIntervalH1_iff_exists_continuousOn_ftc` and
  `SobolevH1.memIntervalH1_iff_exists_absolutelyContinuous`: full characterizations of
  `MemIntervalH1 a b u` via continuous FTC primitives and absolutely continuous representatives.
* `SobolevH1.abs_intervalContRep_sub_le`, `SobolevH1.holderOnWith_intervalContRep`, and
  `SobolevH1.uniformContinuousOn_intervalContRep`: sharp `1/2`-Hölder Morrey embedding.
* `SobolevH1.abs_intervalContRep_le_sobolevIntervalConst` and
  `SobolevH1.norm_intervalContRepL_le_sobolevIntervalConst`: continuous `L^∞` embedding.
* `SobolevH1.mem_intervalH1Zero_iff_endpoints_eq_zero`: `u ∈ H¹₀(a, b)` iff `u(a) = 0 ∧ u(b) = 0`.
* `SobolevH1.intervalH1Zero_integral_value_sq_le_wirtinger`,
  `SobolevH1.intervalH1Zero_norm_value_le_wirtinger`,
  `SobolevH1.exists_intervalH1Zero_wirtinger_eq`, and
  `SobolevH1.not_exists_interval_poincare_lt_wirtinger`: sharp Wirtinger/Poincaré inequality.
* `SobolevH1.intervalH1_integration_by_parts`,
  `SobolevH1.intervalH1_integration_by_parts_of_left_mem_zero`, and
  `SobolevH1.intervalH1_integration_by_parts_of_right_mem_zero`: integration by parts on `(a, b)`.
* `SobolevH1.memIntervalH1_id_unit`, `SobolevH1.dirichletEnergyOn_id_unit`,
  `SobolevH1.intervalContRep_id_unit`, and `SobolevH1.exists_unit_intervalH1Zero_sine_witness`:
  concrete non-vacuity witnesses on `(0, 1)`.

## References

* Ed Bueler, *The full approximation storage multigrid scheme: A 1D finite element example*,
  arXiv:2101.05408 (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace SobolevH1

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal Topology

/-! ### 1D Interval Sobolev Spaces and Membership Predicate -/

section Spaces

/-- The open interval `(a, b)` as an element of `Opens ℝ`. -/
def intervalOpen (a b : ℝ) : Opens ℝ :=
  ⟨Set.Ioo a b, isOpen_Ioo⟩

/-- The underlying set of `intervalOpen a b` is `Set.Ioo a b`. -/
@[simp]
theorem coe_intervalOpen (a b : ℝ) : (intervalOpen a b : Set ℝ) = Set.Ioo a b := by
  rfl

/-- The one-dimensional Hilbert Sobolev space `H¹(a, b)`. -/
abbrev IntervalH1 (a b : ℝ) :=
  DomainH1 (intervalOpen a b)

/-- The closed subspace `H¹₀(a, b) ⊆ H¹(a, b)`. -/
abbrev intervalH1ZeroSubmodule (a b : ℝ) : ClosedSubmodule ℝ (IntervalH1 a b) :=
  domainH1ZeroSubmodule (intervalOpen a b)

/-- The one-dimensional Hilbert Sobolev space `H¹₀(a, b)` with zero boundary traces. -/
abbrev IntervalH1Zero (a b : ℝ) :=
  DomainH1Zero (intervalOpen a b)

/-- Predicate asserting that `u : ℝ → ℝ` belongs to `H¹(a, b)`. -/
def MemIntervalH1 (a b : ℝ) (u : ℝ → ℝ) : Prop :=
  MemDomainH1 (intervalOpen a b) u

/-- Unfolding identity for `MemIntervalH1`. -/
theorem memIntervalH1_def (a b : ℝ) (u : ℝ → ℝ) :
    MemIntervalH1 a b u ↔ MemDomainH1 (intervalOpen a b) u := by
  rfl

/-- `MemIntervalH1 a b u` holds iff `u` agrees a.e. on `(a, b)` with the value of an element of
`IntervalH1 a b`. -/
theorem memIntervalH1_iff_exists_intervalH1 (a b : ℝ) (u : ℝ → ℝ) :
    MemIntervalH1 a b u ↔
      ∃ w : IntervalH1 a b, TauCeti.W1p.value w =ᵐ[volume.restrict (Ioo a b)] u := by
  simpa only [memIntervalH1_def, coe_intervalOpen] using
    memDomainH1_iff_exists_domainH1 (intervalOpen a b) u

/-- The value representative of every `w : IntervalH1 a b` satisfies `MemIntervalH1 a b`. -/
theorem memIntervalH1_value {a b : ℝ} (w : IntervalH1 a b) :
    MemIntervalH1 a b (TauCeti.W1p.value w) :=
  memDomainH1_value w

/-- `MemIntervalH1` is invariant under a.e. equality on `(a, b)`. -/
theorem MemIntervalH1.congr_ae {a b : ℝ} {u v : ℝ → ℝ} (hu : MemIntervalH1 a b u)
    (huv : u =ᵐ[volume.restrict (Ioo a b)] v) : MemIntervalH1 a b v :=
  MemDomainH1.congr_ae hu huv

/-- Canonical lift of a function satisfying `MemIntervalH1 a b u` to `IntervalH1 a b`. -/
def MemIntervalH1.toIntervalH1 {a b : ℝ} {u : ℝ → ℝ} (hu : MemIntervalH1 a b u) :
    IntervalH1 a b :=
  MemDomainH1.toDomainH1 hu

/-- The value of `hu.toIntervalH1` agrees with `u` almost everywhere on `(a, b)`. -/
theorem MemIntervalH1.value_toIntervalH1_ae {a b : ℝ} {u : ℝ → ℝ} (hu : MemIntervalH1 a b u) :
    TauCeti.W1p.value hu.toIntervalH1 =ᵐ[volume.restrict (Ioo a b)] u :=
  MemDomainH1.value_toDomainH1_ae hu

/-- Uniqueness of the `IntervalH1 a b` representative of `u`. -/
theorem MemIntervalH1.eq_toIntervalH1 {a b : ℝ} {u : ℝ → ℝ} (hu : MemIntervalH1 a b u)
    {w : IntervalH1 a b} (hw : TauCeti.W1p.value w =ᵐ[volume.restrict (Ioo a b)] u) :
    w = hu.toIntervalH1 :=
  MemDomainH1.eq_toDomainH1 hu hw

/-- Lifting the value representative of `w : IntervalH1 a b` recovers `w`. -/
@[simp]
theorem toIntervalH1_value {a b : ℝ} (w : IntervalH1 a b) :
    (memIntervalH1_value w).toIntervalH1 = w :=
  toDomainH1_value w

/-- Canonical one-dimensional weak derivative representative of `u` on `(a, b)` (totalized to `0`
when `¬ MemIntervalH1 a b u`). -/
def weakDeriv1D (a b : ℝ) (u : ℝ → ℝ) : ℝ → ℝ :=
  weakGrad (intervalOpen a b) u

/-- Unfolding identity for `weakDeriv1D`. -/
theorem weakDeriv1D_def (a b : ℝ) (u : ℝ → ℝ) :
    weakDeriv1D a b u = weakGrad (intervalOpen a b) u := by
  rfl

/-- For `hu : MemIntervalH1 a b u`, `weakDeriv1D a b u` is the gradient component of
`hu.toIntervalH1`. -/
theorem weakDeriv1D_eq_of_mem {a b : ℝ} {u : ℝ → ℝ} (hu : MemIntervalH1 a b u) :
    weakDeriv1D a b u = (TauCeti.W1p.gradient hu.toIntervalH1 : ℝ → ℝ) :=
  weakGrad_eq_of_mem hu

/-- `weakDeriv1D a b u` belongs to `L²(a, b)` whenever `MemIntervalH1 a b u`. -/
theorem memLp_weakDeriv1D {a b : ℝ} {u : ℝ → ℝ} (hu : MemIntervalH1 a b u) :
    MemLp (weakDeriv1D a b u) 2 (volume.restrict (Ioo a b)) :=
  memLp_weakGrad hu

/-- `weakDeriv1D a b (W1p.value w)` agrees with `W1p.gradient w` everywhere. -/
theorem weakDeriv1D_value {a b : ℝ} (w : IntervalH1 a b) :
    weakDeriv1D a b (TauCeti.W1p.value w) = (TauCeti.W1p.gradient w : ℝ → ℝ) :=
  weakGrad_value w

/-- `weakDeriv1D` respects a.e. equality on `(a, b)`. -/
theorem weakDeriv1D_congr_ae {a b : ℝ} {u v : ℝ → ℝ} (hu : MemIntervalH1 a b u)
    (huv : u =ᵐ[volume.restrict (Ioo a b)] v) :
    weakDeriv1D a b u =ᵐ[volume.restrict (Ioo a b)] weakDeriv1D a b v :=
  weakGrad_congr_ae hu huv

/-- Interval-integral formula for the squared Hilbert norm on `IntervalH1 a b` (`a ≤ b`). -/
theorem intervalH1_norm_sq_eq_intervalIntegral {a b : ℝ} (hab : a ≤ b) (u : IntervalH1 a b) :
    ‖u‖ ^ 2 = ∫ t in a..b, (TauCeti.W1p.value u t ^ 2 + TauCeti.W1p.gradient u t ^ 2) :=
  TauCeti.W1p.norm_sq_eq_intervalIntegral hab u

/-- Interval-integral formula for the Hilbert inner product on `IntervalH1 a b` (`a ≤ b`). -/
theorem intervalH1_inner_eq_intervalIntegral {a b : ℝ} (hab : a ≤ b) (u v : IntervalH1 a b) :
    ⟪u, v⟫_ℝ =
      (∫ t in a..b, TauCeti.W1p.value u t * TauCeti.W1p.value v t) +
        ∫ t in a..b, TauCeti.W1p.gradient u t * TauCeti.W1p.gradient v t := by
  rw [domainH1_inner_eq_setIntegral]
  change (∫ x in Ioo a b, TauCeti.W1p.value u x * TauCeti.W1p.value v x) +
      ∫ x in Ioo a b, ⟪TauCeti.W1p.gradient u x, TauCeti.W1p.gradient v x⟫_ℝ = _
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab,
    ← restrict_Ioo_eq_restrict_Ioc]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
  dsimp only
  rw [RCLike.inner_apply, starRingEnd_apply, star_trivial, mul_comm]

end Spaces

/-! ### Continuous Representative, FTC, and Full 1D Equivalence -/

section Representative

variable {a b : ℝ}

/-- Bounded linear map sending `u : IntervalH1 a b` to its unique continuous representative in
`C([a, b], ℝ)`. -/
def intervalContRepL (hab : a < b) : IntervalH1 a b →L[ℝ] C(Icc a b, ℝ) :=
  TauCeti.W1p.intervalRepresentativeL hab

/-- Real-valued extension of the continuous representative of `u : IntervalH1 a b` via projection
onto `[a, b]`. -/
def intervalContRep (hab : a < b) (u : IntervalH1 a b) : ℝ → ℝ :=
  fun t ↦ intervalContRepL hab u (projIcc a b hab.le t)

/-- Unfolding identity for `intervalContRep`. -/
theorem intervalContRep_def (hab : a < b) (u : IntervalH1 a b) :
    intervalContRep hab u = fun t ↦ intervalContRepL hab u (projIcc a b hab.le t) := by
  rfl

/-- Evaluation formula for `intervalContRep`. -/
@[simp]
theorem intervalContRep_apply (hab : a < b) (u : IntervalH1 a b) (t : ℝ) :
    intervalContRep hab u t = intervalContRepL hab u (projIcc a b hab.le t) := by
  rfl

/-- For `t ∈ [a, b]`, `intervalContRep hab u t` equals `intervalContRepL hab u ⟨t, ht⟩`. -/
theorem intervalContRep_of_mem_Icc (hab : a < b) (u : IntervalH1 a b) {t : ℝ}
    (ht : t ∈ Icc a b) :
    intervalContRep hab u t = intervalContRepL hab u ⟨t, ht⟩ := by
  rw [intervalContRep_apply, projIcc_of_mem hab.le ht]

/-- The continuous-representative map `intervalContRepL hab` is injective. -/
theorem intervalContRepL_injective (hab : a < b) :
    Function.Injective (intervalContRepL hab) :=
  TauCeti.W1p.intervalRepresentativeL_injective hab

/-- The continuous representative of `0` vanishes identically. -/
theorem intervalContRep_zero (hab : a < b) (t : ℝ) :
    intervalContRep hab 0 t = 0 := by
  simp [intervalContRep_apply]

/-- `intervalContRep` is additive in `u`. -/
theorem intervalContRep_add (hab : a < b) (u v : IntervalH1 a b) (t : ℝ) :
    intervalContRep hab (u + v) t = intervalContRep hab u t + intervalContRep hab v t := by
  simp [intervalContRep_apply]

/-- `intervalContRep` respects scalar multiplication. -/
theorem intervalContRep_smul (hab : a < b) (c : ℝ) (u : IntervalH1 a b) (t : ℝ) :
    intervalContRep hab (c • u) t = c * intervalContRep hab u t := by
  simp [intervalContRep_apply]

/-- The Sobolev value of `u : IntervalH1 a b` agrees a.e. on `(a, b)` with
`intervalContRep hab u`. -/
theorem value_ae_eq_intervalContRep (hab : a < b) (u : IntervalH1 a b) :
    TauCeti.W1p.value u =ᵐ[volume.restrict (Ioo a b)] intervalContRep hab u :=
  TauCeti.W1p.value_ae_eq_intervalRepresentativeL hab u

/-- `intervalContRep hab u` is continuous on all of `ℝ`. -/
theorem continuous_intervalContRep (hab : a < b) (u : IntervalH1 a b) :
    Continuous (intervalContRep hab u) :=
  (intervalContRepL hab u).continuous.comp continuous_projIcc

/-- `intervalContRep hab u` is continuous on the closed interval `[a, b]`. -/
theorem continuousOn_intervalContRep (hab : a < b) (u : IntervalH1 a b) :
    ContinuousOn (intervalContRep hab u) (Icc a b) :=
  (continuous_intervalContRep hab u).continuousOn

/-- `intervalContRep hab u` is absolutely continuous on `[a, b]`. -/
theorem absolutelyContinuousOnInterval_intervalContRep (hab : a < b) (u : IntervalH1 a b) :
    AbsolutelyContinuousOnInterval (intervalContRep hab u) a b :=
  TauCeti.W1p.absolutelyContinuousOnInterval_intervalRepresentativeL hab u

/-- The classical derivative of `intervalContRep hab u` exists almost everywhere on `(a, b]` and
equals `TauCeti.W1p.gradient u`. -/
theorem ae_hasDerivAt_intervalContRep (hab : a < b) (u : IntervalH1 a b) :
    ∀ᵐ t, t ∈ Set.uIoc a b → HasDerivAt (intervalContRep hab u) (TauCeti.W1p.gradient u t) t :=
  TauCeti.W1p.ae_hasDerivAt_intervalRepresentativeL hab u

/-- Any function continuous on `[a, b]` agreeing a.e. on `(a, b)` with `TauCeti.W1p.value u`
coincides with `intervalContRep hab u` at every point of `[a, b]`. -/
theorem intervalContRep_eq_of_continuousOn (hab : a < b) (u : IntervalH1 a b) {v : ℝ → ℝ}
    (hv : ContinuousOn v (Icc a b))
    (hae : (TauCeti.W1p.value u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] v)
    {x : ℝ} (hx : x ∈ Icc a b) :
    intervalContRep hab u x = v x := by
  rw [intervalContRep_of_mem_Icc hab u hx]
  exact TauCeti.W1p.intervalRepresentativeL_apply_eq_of_continuousOn hab u hv hae hx

/-- **Fundamental Theorem of Calculus for `H¹(a, b)`**: for all `x, y ∈ [a, b]`,
`intervalContRep hab u y - intervalContRep hab u x = ∫ t in x..y, TauCeti.W1p.gradient u t`. -/
theorem intervalContRep_sub_eq_integral_gradient (hab : a < b) (u : IntervalH1 a b)
    {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    intervalContRep hab u y - intervalContRep hab u x =
      ∫ t in x..y, TauCeti.W1p.gradient u t := by
  rw [intervalContRep_of_mem_Icc hab u hx, intervalContRep_of_mem_Icc hab u hy]
  exact (TauCeti.W1p.integral_gradient_eq_intervalRepresentativeL_sub hab u ⟨x, hx⟩ ⟨y, hy⟩).symm

/-- **Full FTC characterization of `H¹(a, b)`**: `u : ℝ → ℝ` belongs to `H¹(a, b)` if and only if
it agrees a.e. on `(a, b)` with a function `v` continuous on `[a, b]` admitting `g ∈ L²(a, b)` such
that `v y - v x = ∫ t in x..y, g t` for all `x, y ∈ [a, b]`. -/
theorem memIntervalH1_iff_exists_continuousOn_ftc (hab : a < b) (u : ℝ → ℝ) :
    MemIntervalH1 a b u ↔
      ∃ v : ℝ → ℝ, v =ᵐ[volume.restrict (Ioo a b)] u ∧ ContinuousOn v (Icc a b) ∧
        ∃ g : ℝ → ℝ, MemLp g 2 (volume.restrict (Ioo a b)) ∧
          ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, v y - v x = ∫ t in x..y, g t := by
  constructor
  · intro hu
    let w : IntervalH1 a b := hu.toIntervalH1
    refine ⟨intervalContRep hab w,
      (value_ae_eq_intervalContRep hab w).symm.trans hu.value_toIntervalH1_ae,
      continuousOn_intervalContRep hab w, TauCeti.W1p.gradient w, Lp.memLp _,
      fun x hx y hy ↦ intervalContRep_sub_eq_integral_gradient hab w hx hy⟩
  · rintro ⟨v, hvu, hvcont, g, hg, hftc⟩
    have hv_lp : MemLp v 2 (volume.restrict (Ioo a b)) :=
      hvcont.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo
        Ioo_subset_Icc_self 2
    have hu_lp : MemLp u 2 (volume.restrict (Ioo a b)) := hv_lp.ae_eq hvu
    have hg_int : IntegrableOn g (Ioo a b) volume := hg.integrable one_le_two
    have hline_prim : TauCeti.HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩
        (fun y ↦ v a + ∫ t in a..y, g t) g 1 := by
      have h := (TauCeti.hasWeakLineDerivOn_const
        (μ := volume) (Ω := ⟨Ioo a b, isOpen_Ioo⟩) (v := (1 : ℝ)) (v a)).add
        (TauCeti.hasWeakLineDerivOn_intervalIntegral_left hg_int)
      exact h.congr_ae_deriv (EventuallyEq.of_eq (zero_add _))
    have hline_u : TauCeti.HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ u g 1 := by
      refine hline_prim.congr_ae ?_
      have hprim_eq_v : (fun y ↦ v a + ∫ t in a..y, g t) =ᵐ[volume.restrict (Ioo a b)] v := by
        refine (ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun y hy ↦ ?_)
        dsimp only
        rw [← hftc a (left_mem_Icc.2 hab.le) y (Ioo_subset_Icc_self hy), add_sub_cancel]
      exact hprim_eq_v.trans hvu
    have hweak : TauCeti.HasWeakFDerivOn (volume : Measure ℝ) ⟨Ioo a b, isOpen_Ioo⟩ u
        (fun t ↦ innerSL ℝ (g t)) := by
      rw [TauCeti.hasWeakFDerivOn_iff]
      intro c
      simpa [Pi.smul_def, smul_eq_mul, real_inner_comm, mul_comm] using hline_u.smul_direction c
    rw [memIntervalH1_def, memDomainH1_def]
    exact ⟨hu_lp, g, hg, hweak⟩

/-- **Full absolute-continuity characterization of `H¹(a, b)`**: `u : ℝ → ℝ` belongs to `H¹(a, b)`
if and only if it agrees a.e. on `(a, b)` with an absolutely continuous function `v` on `[a, b]`
whose classical derivative `deriv v` belongs to `L²(a, b)`. -/
theorem memIntervalH1_iff_exists_absolutelyContinuous (hab : a < b) (u : ℝ → ℝ) :
    MemIntervalH1 a b u ↔
      ∃ v : ℝ → ℝ, v =ᵐ[volume.restrict (Ioo a b)] u ∧
        AbsolutelyContinuousOnInterval v a b ∧
        MemLp (deriv v) 2 (volume.restrict (Ioo a b)) := by
  constructor
  · intro hu
    let w : IntervalH1 a b := hu.toIntervalH1
    refine ⟨intervalContRep hab w,
      (value_ae_eq_intervalContRep hab w).symm.trans hu.value_toIntervalH1_ae,
      absolutelyContinuousOnInterval_intervalContRep hab w, ?_⟩
    refine (Lp.memLp (TauCeti.W1p.gradient w)).ae_eq ?_
    refine (ae_restrict_iff' measurableSet_Ioo).2 ?_
    filter_upwards [ae_hasDerivAt_intervalContRep hab w] with t ht hmem
    exact (ht (uIoc_of_le hab.le ▸ Ioo_subset_Ioc_self hmem)).deriv.symm
  · rintro ⟨v, hvu, hvac, hdv⟩
    obtain ⟨w, hwv, -⟩ := hvac.exists_w1p_value_gradient_ae_eq hdv
    exact (memIntervalH1_iff_exists_intervalH1 a b u).2 ⟨w, hwv.trans hvu⟩

end Representative

/-! ### Morrey `1/2`-Hölder and Continuous `L^∞` Embeddings -/

section Embeddings

variable {a b : ℝ}

/-- Cauchy–Schwarz inequality on a subinterval `I ⊆ (a, b]` for `g ∈ L²(a, b)`. -/
private theorem setIntegral_norm_le_sqrt_mul_norm_lp
    (g : Lp ℝ 2 (volume.restrict (Ioo a b))) {I : Set ℝ} (hsub : I ⊆ Ioc a b) :
    ∫ t in I, ‖g t‖ ≤ Real.sqrt (volume.real I) * ‖g‖ := by
  let fn : ℝ → ℝ := g
  have hg_Ioc : MemLp fn 2 (volume.restrict (Ioc a b)) := by
    rw [← restrict_Ioo_eq_restrict_Ioc]
    exact Lp.memLp g
  have hg_I : MemLp fn 2 (volume.restrict I) :=
    hg_Ioc.mono_measure (Measure.restrict_mono hsub le_rfl)
  have _ : IsFiniteMeasure (volume.restrict I) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (measure_mono hsub).trans_lt measure_Ioc_lt_top⟩
  let gI : Lp ℝ 2 (volume.restrict I) := hg_I.toLp fn
  have hgI_norm : ‖gI‖ ≤ ‖g‖ := by
    rw [Lp.norm_toLp]
    change (eLpNorm fn 2 (volume.restrict I)).toReal ≤ ‖g‖
    rw [Lp.norm_def]
    refine ENNReal.toReal_mono (Lp.memLp g).eLpNorm_ne_top ?_
    change eLpNorm fn 2 (volume.restrict I) ≤ eLpNorm fn 2 (volume.restrict (Ioo a b))
    rw [restrict_Ioo_eq_restrict_Ioc]
    exact eLpNorm_mono_measure _ (Measure.restrict_mono hsub le_rfl)
  have hcs := Lp.integral_norm_le_mul_norm gI
  rw [Measure.restrict_apply_univ, show 1 - 1 / (2 : ℝ≥0∞).toReal = (1 / 2 : ℝ) by norm_num,
    ← ENNReal.toReal_rpow, ← Real.sqrt_eq_rpow, ← measureReal_def] at hcs
  exact (integral_congr_ae (hg_I.coeFn_toLp.mono fun _ ht ↦ congrArg norm ht.symm)).trans_le
    (hcs.trans (mul_le_mul_of_nonneg_left hgI_norm (Real.sqrt_nonneg _)))

/-- **Sharp `1/2`-Hölder Morrey oscillation estimate**: for all `x, y ∈ [a, b]`,
`|intervalContRep hab u y - intervalContRep hab u x| ≤ √|y - x| * ‖W1p.gradient u‖`. -/
theorem abs_intervalContRep_sub_le (hab : a < b) (u : IntervalH1 a b)
    {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    |intervalContRep hab u y - intervalContRep hab u x| ≤
      Real.sqrt |y - x| * ‖TauCeti.W1p.gradient u‖ := by
  have hsub : Set.uIoc x y ⊆ Ioc a b := fun t ht ↦
    ⟨lt_of_le_of_lt (le_min hx.1 hy.1) ht.1, le_trans ht.2 (max_le hx.2 hy.2)⟩
  let g : Lp ℝ 2 (volume.restrict (Ioo a b)) := TauCeti.W1p.gradient u
  have hcs : ∫ t in Set.uIoc x y, ‖g t‖ ≤ Real.sqrt |y - x| * ‖g‖ := by
    have h := setIntegral_norm_le_sqrt_mul_norm_lp g hsub
    have hvol : volume.real (Set.uIoc x y) = |y - x| := by
      rw [measureReal_def, Real.volume_uIoc, ENNReal.toReal_ofReal (abs_nonneg _), abs_sub_comm]
    rwa [hvol] at h
  rw [intervalContRep_sub_eq_integral_gradient hab u hx hy, ← Real.norm_eq_abs]
  exact intervalIntegral.norm_integral_le_integral_norm_uIoc.trans hcs

/-- **Morrey `1/2`-Hölder continuity on `[a, b]`**: `intervalContRep hab u` is `1/2`-Hölder
continuous on `[a, b]` with Hölder constant `‖W1p.gradient u‖₊`. -/
theorem holderOnWith_intervalContRep (hab : a < b) (u : IntervalH1 a b) :
    HolderOnWith ‖TauCeti.W1p.gradient u‖₊ (1 / 2 : ℝ≥0) (intervalContRep hab u) (Icc a b) := by
  rw [holderOnWith_iff_dist_le]
  intro x hx y hy
  have h := abs_intervalContRep_sub_le hab u hy hx
  rw [Real.dist_eq, Real.dist_eq, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat,
    ← Real.sqrt_eq_rpow, coe_nnNorm, mul_comm]
  exact h

/-- `intervalContRep hab u` is uniformly continuous on `[a, b]`. -/
theorem uniformContinuousOn_intervalContRep (hab : a < b) (u : IntervalH1 a b) :
    UniformContinuousOn (intervalContRep hab u) (Icc a b) :=
  (holderOnWith_intervalContRep hab u).uniformContinuousOn (by norm_num)

/-- **Pointwise `L^∞` Sobolev embedding on `[a, b]`**:
`|intervalContRep hab u x| ≤ sobolevIntervalConst (b - a) * ‖u‖` for all `x ∈ [a, b]`, where
`sobolevIntervalConst (b - a) = √(1 + 1 / (b - a))`. -/
theorem abs_intervalContRep_le_sobolevIntervalConst (hab : a < b) (u : IntervalH1 a b)
    {x : ℝ} (hx : x ∈ Icc a b) :
    |intervalContRep hab u x| ≤ TauCeti.sobolevIntervalConst (b - a) * ‖u‖ := by
  rw [intervalContRep_of_mem_Icc hab u hx]
  exact TauCeti.W1p.abs_intervalRepresentativeL_le_sobolevIntervalConst hab u ⟨x, hx⟩

/-- **Supremum-norm `L^∞` Sobolev embedding on `[a, b]`**:
`‖intervalContRepL hab u‖ ≤ sobolevIntervalConst (b - a) * ‖u‖`. -/
theorem norm_intervalContRepL_le_sobolevIntervalConst (hab : a < b) (u : IntervalH1 a b) :
    ‖intervalContRepL hab u‖ ≤ TauCeti.sobolevIntervalConst (b - a) * ‖u‖ :=
  TauCeti.W1p.norm_intervalRepresentativeL_le_sobolevIntervalConst hab u

end Embeddings

/-! ### Endpoint Trace and Characterization of `H¹₀(a, b)` -/

section Trace

variable {a b : ℝ}

/-- Continuous linear endpoint trace `H¹(a, b) →L[ℝ] ℝ × ℝ` evaluating the continuous
representative at `a` and `b`. -/
def intervalTraceL (hab : a < b) : IntervalH1 a b →L[ℝ] ℝ × ℝ :=
  TauCeti.W1p.intervalTraceL hab

/-- Evaluation formula for `intervalTraceL`. -/
@[simp]
theorem intervalTraceL_apply (hab : a < b) (u : IntervalH1 a b) :
    intervalTraceL hab u = (intervalContRep hab u a, intervalContRep hab u b) := by
  let u' : TauCeti.W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2 := u
  have h := TauCeti.W1p.intervalTraceL_apply hab u'
  rw [intervalContRep_of_mem_Icc hab u (left_mem_Icc.2 hab.le),
    intervalContRep_of_mem_Icc hab u (right_mem_Icc.2 hab.le)]
  exact h

/-- **Boundary-vanishing characterization of `H¹₀(a, b)`**: `u ∈ H¹₀(a, b)` if and only if its
continuous representative vanishes at both endpoints `a` and `b`. -/
theorem mem_intervalH1Zero_iff_endpoints_eq_zero (hab : a < b) (u : IntervalH1 a b) :
    u ∈ intervalH1ZeroSubmodule a b ↔
      intervalContRep hab u a = 0 ∧ intervalContRep hab u b = 0 := by
  let u' : TauCeti.W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2 := u
  have h := TauCeti.W1p.mem_w1p0Submodule_iff_intervalTraceL_eq_zero (by norm_num) hab u'
  change u' ∈ TauCeti.w1p0Submodule volume ⟨Ioo a b, isOpen_Ioo⟩ 2 ↔ _
  rw [h]
  change intervalTraceL hab u = 0 ↔ _
  rw [intervalTraceL_apply hab u, Prod.ext_iff]
  rfl

/-- Every `u : IntervalH1Zero a b` vanishes at the left endpoint `a`. -/
theorem intervalContRep_left_eq_zero (hab : a < b) (u : IntervalH1Zero a b) :
    intervalContRep hab (u : IntervalH1 a b) a = 0 :=
  ((mem_intervalH1Zero_iff_endpoints_eq_zero hab (u : IntervalH1 a b)).1 u.property).1

/-- Every `u : IntervalH1Zero a b` vanishes at the right endpoint `b`. -/
theorem intervalContRep_right_eq_zero (hab : a < b) (u : IntervalH1Zero a b) :
    intervalContRep hab (u : IntervalH1 a b) b = 0 :=
  ((mem_intervalH1Zero_iff_endpoints_eq_zero hab (u : IntervalH1 a b)).1 u.property).2

/-- **Sharp `L^∞` bound on `H¹₀(a, b)`**: for `u ∈ H¹₀(a, b)` and `x ∈ [a, b]`,
`|intervalContRep hab u x| ≤ (√(b - a) / 2) * ‖W1p.gradient u‖`. -/
theorem abs_intervalContRep_le_of_mem_intervalH1Zero (hab : a < b) {u : IntervalH1 a b}
    (hu : u ∈ intervalH1ZeroSubmodule a b) {x : ℝ} (hx : x ∈ Icc a b) :
    |intervalContRep hab u x| ≤ (Real.sqrt (b - a) / 2) * ‖TauCeti.W1p.gradient u‖ := by
  let u' : TauCeti.W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2 := u
  let u₀ : TauCeti.W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2 := ⟨u', hu⟩
  let g : TauCeti.D1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2 :=
    TauCeti.W1p0.intervalGradientCLE (by norm_num) hab u₀
  have hrep : TauCeti.D1p0.intervalRepresentativeL hab g = intervalContRepL hab u := by
    rw [TauCeti.D1p0.intervalRepresentativeL_def]
    change TauCeti.W1p.intervalRepresentativeL hab
      (((TauCeti.W1p0.intervalGradientCLE (by norm_num) hab).symm g :
        TauCeti.W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2) :
        TauCeti.W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2) = _
    simp only [g, ContinuousLinearEquiv.symm_apply_apply]
    rfl
  have hnorm : ‖g‖ = ‖TauCeti.W1p.gradient u‖ := by
    have hcoe := TauCeti.W1p0.coe_intervalGradientCLE (by norm_num) hab u₀
    rw [← Submodule.norm_coe g]
    exact congrArg norm hcoe
  have hbound := TauCeti.D1p0.abs_intervalRepresentativeL_le hab g ⟨x, hx⟩
  rw [hrep, hnorm, ← intervalContRep_of_mem_Icc hab u hx] at hbound
  exact hbound

end Trace

/-! ### Sharp Wirtinger / Poincaré Inequality on `(a, b)` -/

section Wirtinger

variable {a b : ℝ}

/-- Helper converting `‖W1p.value u‖ ^ 2` into an interval integral on `[a, b]`. -/
private theorem norm_value_sq_eq_intervalIntegral (hab : a ≤ b) (u : IntervalH1 a b) :
    ‖TauCeti.W1p.value u‖ ^ 2 = ∫ t in a..b, (TauCeti.W1p.value u t) ^ 2 := by
  rw [← TauCeti.W1p.integral_value_sq_eq_norm_value_sq]
  change ∫ x in Ioo a b, (TauCeti.W1p.value u x) ^ 2 = _
  rw [intervalIntegral.integral_of_le hab, ← restrict_Ioo_eq_restrict_Ioc]

/-- Helper converting `‖W1p.gradient u‖ ^ 2` into an interval integral on `[a, b]`. -/
private theorem norm_gradient_sq_eq_intervalIntegral (hab : a ≤ b) (u : IntervalH1 a b) :
    ‖TauCeti.W1p.gradient u‖ ^ 2 = ∫ t in a..b, (TauCeti.W1p.gradient u t) ^ 2 := by
  rw [← TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq]
  change ∫ x in Ioo a b, ‖TauCeti.W1p.gradient u x‖ ^ 2 = _
  rw [intervalIntegral.integral_of_le hab, ← restrict_Ioo_eq_restrict_Ioc]
  refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
  dsimp only
  rw [Real.norm_eq_abs, sq_abs]

/-- **Sharp Wirtinger / Poincaré inequality on `H¹₀(a, b)` (integral form)**: for every
`u : IntervalH1Zero a b`,
`∫ t in a..b, (value u t)^2 ≤ ((b - a) / π)^2 * ∫ t in a..b, (gradient u t)^2`. -/
theorem intervalH1Zero_integral_value_sq_le_wirtinger (hab : a < b) (u : IntervalH1Zero a b) :
    ∫ t in a..b, (TauCeti.W1p.value (u : IntervalH1 a b) t) ^ 2 ≤
      ((b - a) / Real.pi) ^ 2 *
        ∫ t in a..b, (TauCeti.W1p.gradient (u : IntervalH1 a b) t) ^ 2 := by
  have htr : TauCeti.W1p.intervalTraceL hab (u : IntervalH1 a b) = (0, 0) :=
    TauCeti.W1p.intervalTraceL_eq_zero_of_mem_w1p0Submodule hab u.property
  exact TauCeti.W1p.integral_value_sq_le_wirtinger hab (u : IntervalH1 a b) htr

/-- **Sharp Wirtinger / Poincaré inequality on `H¹₀(a, b)` (norm form)**:
`‖W1p.value u‖ ≤ ((b - a) / π) * ‖W1p.gradient u‖`. -/
theorem intervalH1Zero_norm_value_le_wirtinger (hab : a < b) (u : IntervalH1Zero a b) :
    ‖TauCeti.W1p.value (u : IntervalH1 a b)‖ ≤
      ((b - a) / Real.pi) * ‖TauCeti.W1p.gradient (u : IntervalH1 a b)‖ := by
  have hconst_nn : 0 ≤ (b - a) / Real.pi := div_nonneg (sub_nonneg.2 hab.le) Real.pi_pos.le
  have hsq : ‖TauCeti.W1p.value (u : IntervalH1 a b)‖ ^ 2 ≤
      (((b - a) / Real.pi) * ‖TauCeti.W1p.gradient (u : IntervalH1 a b)‖) ^ 2 := by
    rw [mul_pow, norm_value_sq_eq_intervalIntegral hab.le,
      norm_gradient_sq_eq_intervalIntegral hab.le]
    exact intervalH1Zero_integral_value_sq_le_wirtinger hab u
  nlinarith [norm_nonneg (TauCeti.W1p.value (u : IntervalH1 a b)),
    mul_nonneg hconst_nn (norm_nonneg (TauCeti.W1p.gradient (u : IntervalH1 a b)))]

/-- Full `H¹`-norm equivalence bound on `H¹₀(a, b)` with the sharp Wirtinger constant:
`‖u‖ ^ 2 ≤ (((b - a) / π) ^ 2 + 1) * ‖W1p.gradient u‖ ^ 2`. -/
theorem intervalH1Zero_norm_sq_le_wirtinger (hab : a < b) (u : IntervalH1Zero a b) :
    ‖u‖ ^ 2 ≤ (((b - a) / Real.pi) ^ 2 + 1) * ‖TauCeti.W1p.gradient (u : IntervalH1 a b)‖ ^ 2 := by
  have hnorm : ‖u‖ ^ 2 = ‖TauCeti.W1p.value (u : IntervalH1 a b)‖ ^ 2 +
      ‖TauCeti.W1p.gradient (u : IntervalH1 a b)‖ ^ 2 := by
    change ‖(u : IntervalH1 a b)‖ ^ 2 = _
    exact TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq (u : IntervalH1 a b)
  rw [hnorm, norm_value_sq_eq_intervalIntegral hab.le,
    norm_gradient_sq_eq_intervalIntegral hab.le]
  linarith [intervalH1Zero_integral_value_sq_le_wirtinger hab u]

/-- **Fundamental Dirichlet sine mode** in `H¹₀(a, b)` (`a < b`), with continuous representative
`t ↦ sin (π * (t - a) / (b - a))`. -/
def intervalSineMode (hab : a < b) : IntervalH1Zero a b :=
  (TauCeti.W1p0.intervalGradientCLE (by norm_num) hab).symm (TauCeti.D1p0.dirichletSineMode hab)

/-- The fundamental sine mode `intervalSineMode hab` is nonzero. -/
theorem intervalSineMode_ne_zero (hab : a < b) : intervalSineMode hab ≠ 0 := by
  intro h0
  let s : TauCeti.W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2 := intervalSineMode hab
  have hs0 : s = 0 := h0
  have h : TauCeti.W1p0.intervalGradientCLE (by norm_num) hab s = 0 := by
    rw [hs0]
    exact map_zero _
  have hs : TauCeti.W1p0.intervalGradientCLE (by norm_num) hab s =
      TauCeti.D1p0.dirichletSineMode hab :=
    (TauCeti.W1p0.intervalGradientCLE (by norm_num) hab).apply_symm_apply _
  exact TauCeti.D1p0.dirichletSineMode_ne_zero hab (hs.symm.trans h)

/-- Pointwise formula for the continuous representative of `intervalSineMode hab` on `[a, b]`. -/
theorem intervalContRep_intervalSineMode (hab : a < b) {t : ℝ} (ht : t ∈ Icc a b) :
    intervalContRep hab (intervalSineMode hab : IntervalH1 a b) t =
      Real.sin (Real.pi * (t - a) / (b - a)) := by
  rw [intervalContRep_of_mem_Icc hab _ ht]
  have hrep : intervalContRepL hab (intervalSineMode hab : IntervalH1 a b) =
      TauCeti.D1p0.intervalRepresentativeL hab (TauCeti.D1p0.dirichletSineMode hab) := by
    rw [TauCeti.D1p0.intervalRepresentativeL_def]
    rfl
  rw [hrep]
  exact TauCeti.D1p0.intervalRepresentativeL_dirichletSineMode hab ⟨t, ht⟩

/-- Almost-everywhere weak derivative formula for `intervalSineMode hab`. -/
theorem gradient_intervalSineMode_ae (hab : a < b) :
    (TauCeti.W1p.gradient (intervalSineMode hab : IntervalH1 a b) : ℝ → ℝ)
      =ᵐ[volume.restrict (Ioo a b)]
        fun t ↦ (Real.pi / (b - a)) * Real.cos (Real.pi * (t - a) / (b - a)) := by
  have hgrad : TauCeti.W1p.gradient (intervalSineMode hab : IntervalH1 a b) =
      (TauCeti.D1p0.dirichletSineMode hab : Lp ℝ 2 (volume.restrict (Ioo a b))) :=
    TauCeti.W1p0.gradient_intervalGradientCLE_symm (by norm_num) hab
      (TauCeti.D1p0.dirichletSineMode hab)
  rw [hgrad]
  exact TauCeti.D1p0.coe_dirichletSineMode_ae hab

/-- `L²` integral `(b - a) / 2` of `intervalSineMode hab`. -/
theorem intervalSineMode_integral_value_sq_eq (hab : a < b) :
    ∫ t in a..b, (TauCeti.W1p.value (intervalSineMode hab : IntervalH1 a b) t) ^ 2 =
      (b - a) / 2 := by
  have hae : (fun t ↦ (TauCeti.W1p.value (intervalSineMode hab : IntervalH1 a b) t) ^ 2)
      =ᵐ[volume.restrict (Ioo a b)]
        fun t ↦ (TauCeti.D1p0.intervalRepresentativeL hab (TauCeti.D1p0.dirichletSineMode hab)
          (projIcc a b hab.le t)) ^ 2 := by
    filter_upwards [value_ae_eq_intervalContRep hab (intervalSineMode hab : IntervalH1 a b)]
      with t ht
    rw [ht, intervalContRep_apply]
    have hrep : intervalContRepL hab (intervalSineMode hab : IntervalH1 a b) =
        TauCeti.D1p0.intervalRepresentativeL hab (TauCeti.D1p0.dirichletSineMode hab) := by
      rw [TauCeti.D1p0.intervalRepresentativeL_def]
      rfl
    rw [hrep]
  rw [intervalIntegral.integral_of_le hab.le, ← restrict_Ioo_eq_restrict_Ioc,
    integral_congr_ae hae, restrict_Ioo_eq_restrict_Ioc, ← intervalIntegral.integral_of_le hab.le]
  exact TauCeti.D1p0.integral_intervalRepresentativeL_dirichletSineMode_sq hab

/-- Dirichlet energy `π ^ 2 / (2 * (b - a))` of `intervalSineMode hab`. -/
theorem intervalSineMode_integral_gradient_sq_eq (hab : a < b) :
    ∫ t in a..b, (TauCeti.W1p.gradient (intervalSineMode hab : IntervalH1 a b) t) ^ 2 =
      Real.pi ^ 2 / (2 * (b - a)) := by
  rw [← norm_gradient_sq_eq_intervalIntegral hab.le]
  let d := TauCeti.D1p0.dirichletSineMode hab
  let s : TauCeti.W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2 := intervalSineMode hab
  have hgrad : TauCeti.W1p.gradient (s : TauCeti.W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2) =
      (d : Lp ℝ 2 (volume.restrict (Ioo a b))) :=
    TauCeti.W1p0.gradient_intervalGradientCLE_symm (by norm_num) hab d
  have hnorm : ‖TauCeti.W1p.gradient (intervalSineMode hab : IntervalH1 a b)‖ = ‖d‖ :=
    (congrArg norm hgrad).trans (Submodule.norm_coe d)
  rw [hnorm]
  exact TauCeti.D1p0.norm_sq_dirichletSineMode hab

/-- `intervalSineMode hab` attains exact equality in the sharp Wirtinger inequality. -/
theorem intervalSineMode_wirtinger_eq (hab : a < b) :
    ∫ t in a..b, (TauCeti.W1p.value (intervalSineMode hab : IntervalH1 a b) t) ^ 2 =
      ((b - a) / Real.pi) ^ 2 *
        ∫ t in a..b, (TauCeti.W1p.gradient (intervalSineMode hab : IntervalH1 a b) t) ^ 2 := by
  have hba : b - a ≠ 0 := (sub_pos.2 hab).ne'
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  rw [intervalSineMode_integral_value_sq_eq hab, intervalSineMode_integral_gradient_sq_eq hab]
  field_simp [hba, hpi]

/-- **Sharpness witness**: there exists a nonzero `u : IntervalH1Zero a b` attaining exact equality
in the Wirtinger/Poincaré inequality. -/
theorem exists_intervalH1Zero_wirtinger_eq (hab : a < b) :
    ∃ u : IntervalH1Zero a b, u ≠ 0 ∧
      ∫ t in a..b, (TauCeti.W1p.value (u : IntervalH1 a b) t) ^ 2 =
        ((b - a) / Real.pi) ^ 2 *
          ∫ t in a..b, (TauCeti.W1p.gradient (u : IntervalH1 a b) t) ^ 2 :=
  ⟨intervalSineMode hab, intervalSineMode_ne_zero hab, intervalSineMode_wirtinger_eq hab⟩

/-- **Optimality of the Wirtinger constant**: no constant strictly smaller than
`((b - a) / π) ^ 2` satisfies the Poincaré inequality on `H¹₀(a, b)`. -/
theorem not_exists_interval_poincare_lt_wirtinger (hab : a < b) {C : ℝ}
    (hC : C < ((b - a) / Real.pi) ^ 2) :
    ¬ ∀ u : IntervalH1Zero a b,
      ∫ t in a..b, (TauCeti.W1p.value (u : IntervalH1 a b) t) ^ 2 ≤
        C * ∫ t in a..b, (TauCeti.W1p.gradient (u : IntervalH1 a b) t) ^ 2 := by
  intro hall
  have hle := hall (intervalSineMode hab)
  rw [intervalSineMode_wirtinger_eq hab] at hle
  have hgrad_pos : 0 < ∫ t in a..b,
      (TauCeti.W1p.gradient (intervalSineMode hab : IntervalH1 a b) t) ^ 2 := by
    rw [intervalSineMode_integral_gradient_sq_eq hab]
    have hba : 0 < b - a := sub_pos.2 hab
    positivity
  nlinarith

end Wirtinger

/-! ### Integration by Parts on `(a, b)` -/

section IntegrationByParts

variable {a b : ℝ}

/-- **Integration by parts on `H¹(a, b)`**: for any `u v : IntervalH1 a b`,
`(∫ t in a..b, u t * v' t) + (∫ t in a..b, u' t * v t) = u(b) v(b) - u(a) v(a)`. -/
theorem intervalH1_integration_by_parts (hab : a < b) (u v : IntervalH1 a b) :
    (∫ t in a..b, TauCeti.W1p.value u t * TauCeti.W1p.gradient v t) +
      (∫ t in a..b, TauCeti.W1p.gradient u t * TauCeti.W1p.value v t) =
      intervalContRep hab u b * intervalContRep hab v b -
        intervalContRep hab u a * intervalContRep hab v a := by
  let u' : TauCeti.W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2 := u
  let v' : TauCeti.W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2 := v
  have h1 : ∫ t in a..b, TauCeti.W1p.value u t * TauCeti.W1p.gradient v t =
      ∫ t in a..b, TauCeti.W1p.intervalRepresentativeL hab u' (projIcc a b hab.le t) *
        TauCeti.W1p.gradient v' t := by
    rw [intervalIntegral.integral_of_le hab.le, intervalIntegral.integral_of_le hab.le,
      ← restrict_Ioo_eq_restrict_Ioc]
    refine integral_congr_ae ?_
    filter_upwards [value_ae_eq_intervalContRep hab u] with t ht
    rw [ht]
    rfl
  have h2 : ∫ t in a..b, TauCeti.W1p.gradient u t * TauCeti.W1p.value v t =
      ∫ t in a..b, TauCeti.W1p.gradient u' t *
        TauCeti.W1p.intervalRepresentativeL hab v' (projIcc a b hab.le t) := by
    rw [intervalIntegral.integral_of_le hab.le, intervalIntegral.integral_of_le hab.le,
      ← restrict_Ioo_eq_restrict_Ioc]
    refine integral_congr_ae ?_
    filter_upwards [value_ae_eq_intervalContRep hab v] with t ht
    rw [ht]
    rfl
  have hibp := TauCeti.W1p.integral_intervalRepresentativeL_mul_gradient_eq_sub hab u' v'
  have hta : (TauCeti.W1p.intervalTraceL hab u').1 = intervalContRep hab u a := by
    exact congrArg Prod.fst (intervalTraceL_apply hab u)
  have htb : (TauCeti.W1p.intervalTraceL hab u').2 = intervalContRep hab u b := by
    exact congrArg Prod.snd (intervalTraceL_apply hab u)
  have hva : (TauCeti.W1p.intervalTraceL hab v').1 = intervalContRep hab v a := by
    exact congrArg Prod.fst (intervalTraceL_apply hab v)
  have hvb : (TauCeti.W1p.intervalTraceL hab v').2 = intervalContRep hab v b := by
    exact congrArg Prod.snd (intervalTraceL_apply hab v)
  rw [h1, h2, hibp, hta, htb, hva, hvb]
  ring

/-- Integration by parts with vanishing boundary term when the left factor lies in `H¹₀(a, b)`. -/
theorem intervalH1_integration_by_parts_of_left_mem_zero (hab : a < b)
    {u : IntervalH1 a b} (hu : u ∈ intervalH1ZeroSubmodule a b) (v : IntervalH1 a b) :
    ∫ t in a..b, TauCeti.W1p.value u t * TauCeti.W1p.gradient v t =
      - ∫ t in a..b, TauCeti.W1p.gradient u t * TauCeti.W1p.value v t := by
  obtain ⟨hua, hub⟩ := (mem_intervalH1Zero_iff_endpoints_eq_zero hab u).1 hu
  have hibp := intervalH1_integration_by_parts hab u v
  rw [hua, hub] at hibp
  linarith

/-- Integration by parts with vanishing boundary term when the right factor lies in `H¹₀(a, b)`. -/
theorem intervalH1_integration_by_parts_of_right_mem_zero (hab : a < b)
    (u : IntervalH1 a b) {v : IntervalH1 a b} (hv : v ∈ intervalH1ZeroSubmodule a b) :
    ∫ t in a..b, TauCeti.W1p.value u t * TauCeti.W1p.gradient v t =
      - ∫ t in a..b, TauCeti.W1p.gradient u t * TauCeti.W1p.value v t := by
  obtain ⟨hva, hvb⟩ := (mem_intervalH1Zero_iff_endpoints_eq_zero hab v).1 hv
  have hibp := intervalH1_integration_by_parts hab u v
  rw [hva, hvb] at hibp
  linarith

end IntegrationByParts

/-! ### Genuine Non-Vacuity Witnesses on `(0, 1)` -/

section Witnesses

/-- Non-vacuity witness on `(0, 1)`: the identity function `t ↦ t` belongs to `H¹(0, 1)`. -/
theorem memIntervalH1_id_unit : MemIntervalH1 0 1 id :=
  (memIntervalH1_iff_exists_intervalH1 0 1 id).2
    ⟨TauCeti.W1p.intervalCoord, TauCeti.W1p.value_intervalCoord⟩

/-- The Dirichlet energy of `id` on `(0, 1)` equals `1`. -/
theorem dirichletEnergyOn_id_unit : dirichletEnergyOn (intervalOpen 0 1) id = 1 := by
  let c : IntervalH1 0 1 := TauCeti.W1p.intervalCoord
  have hc_val : TauCeti.W1p.value c =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] id :=
    TauCeti.W1p.value_intervalCoord
  have heq : c = memIntervalH1_id_unit.toIntervalH1 :=
    memIntervalH1_id_unit.eq_toIntervalH1 hc_val
  have hmem : MemDomainH1 (intervalOpen 0 1) id :=
    (memIntervalH1_def 0 1 id).1 memIntervalH1_id_unit
  rw [dirichletEnergyOn_def, weakGrad_eq_of_mem hmem]
  change ∫ t in Ioo (0 : ℝ) 1, ‖TauCeti.W1p.gradient memIntervalH1_id_unit.toIntervalH1 t‖ ^ 2 = 1
  rw [← heq]
  have h1 : (fun t : ℝ ↦ ‖TauCeti.W1p.gradient c t‖ ^ 2)
      =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] fun _ ↦ (1 : ℝ) := by
    filter_upwards [TauCeti.W1p.gradient_intervalCoord (a := 0) (b := 1) (p := 2)] with t ht
    change ‖(TauCeti.W1p.gradient (TauCeti.W1p.intervalCoord (a := 0) (b := 1) (p := 2))) t‖ ^ 2 = 1
    rw [ht]
    norm_num
  rw [integral_congr_ae h1, setIntegral_const, smul_eq_mul, mul_one, measureReal_def,
    Real.volume_Ioo]
  norm_num

/-- The continuous representative of `id` on `[0, 1]` is `id`. -/
theorem intervalContRep_id_unit {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    intervalContRep (by norm_num : (0 : ℝ) < 1) memIntervalH1_id_unit.toIntervalH1 t = t := by
  let c : IntervalH1 0 1 := TauCeti.W1p.intervalCoord
  have hc_val : TauCeti.W1p.value c =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] id :=
    TauCeti.W1p.value_intervalCoord
  have heq : c = memIntervalH1_id_unit.toIntervalH1 :=
    memIntervalH1_id_unit.eq_toIntervalH1 hc_val
  rw [← heq, intervalContRep_of_mem_Icc (by norm_num : (0 : ℝ) < 1) c ht]
  exact TauCeti.W1p.intervalRepresentativeL_intervalCoord (by norm_num : (0 : ℝ) < 1) ⟨t, ht⟩

/-- Concrete nontrivial `H¹₀(0, 1)` witness: `sin (π t)` is a nonzero element of `H¹₀(0, 1)`
attaining exact equality in the Wirtinger inequality. -/
theorem exists_unit_intervalH1Zero_sine_witness :
    ∃ u : IntervalH1Zero 0 1, u ≠ 0 ∧
      (∀ t ∈ Icc (0 : ℝ) 1,
        intervalContRep (by norm_num : (0 : ℝ) < 1) (u : IntervalH1 0 1) t =
          Real.sin (Real.pi * t)) ∧
      ∫ t in (0 : ℝ)..1, (TauCeti.W1p.value (u : IntervalH1 0 1) t) ^ 2 =
        (1 / Real.pi) ^ 2 *
          ∫ t in (0 : ℝ)..1, (TauCeti.W1p.gradient (u : IntervalH1 0 1) t) ^ 2 := by
  have h01 : (0 : ℝ) < 1 := by norm_num
  refine ⟨intervalSineMode h01, intervalSineMode_ne_zero h01, ?_, ?_⟩
  · intro t ht
    simpa only [sub_zero, div_one] using intervalContRep_intervalSineMode h01 ht
  · simpa only [sub_zero] using intervalSineMode_wirtinger_eq h01

end Witnesses

end SobolevH1
