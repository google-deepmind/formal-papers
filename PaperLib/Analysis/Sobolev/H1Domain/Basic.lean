/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Sobolev.Stampacchia.Clamp
public import PaperLib.Analysis.Sobolev.Stampacchia.Lattice
public import TauCeti.Analysis.Sobolev.Poincare.W1p0
public import TauCeti.Analysis.Sobolev.W1p.Basic
public import TauCeti.Analysis.Sobolev.W1p.Zero
import PaperLib.Analysis.Sobolev.Duality.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Topology.UrysohnsLemma
import TauCeti.Analysis.Calculus.Rademacher
import TauCeti.Analysis.Sobolev.W1p.ContDiff
import TauCeti.Analysis.Sobolev.W1p.Interval.Representative

/-!
# Ergonomic Domain `H¹(Ω)` and `H¹₀(Ω)` Hilbert-Space Interface

This module wraps and extends `TauCeti.W1p` and `TauCeti.W1p0` at `p = 2` to provide a unified,
ergonomic Hilbert-space API for first-order Sobolev spaces `H¹(Ω)` and `H¹₀(Ω)` on an open set
`Ω` in a finite-dimensional real inner product space `E` equipped with an additive Haar measure
`volume` (covering both `EuclideanSpace ℝ (Fin d)` and `ℝ`).

## Main definitions

* `SobolevH1.DomainH1`: the Hilbert Sobolev space `H¹(Ω) = W^{1,2}(Ω)` on an open set `Ω`.
* `SobolevH1.domainH1ZeroSubmodule` and `SobolevH1.DomainH1Zero`: the closed subspace `H¹₀(Ω)`
  obtained as the closure of `C_c^∞(Ω)` inside `H¹(Ω)`.
* `SobolevH1.MemDomainH1`: predicate characterizing `u : E → ℝ` in `L²(Ω)` possessing an `L²(Ω; E)`
  distributional gradient on `Ω`.
* `SobolevH1.MemDomainH1.toDomainH1` and `SobolevH1.weakGrad`: canonical passage from
  `MemDomainH1 Ω u` to `DomainH1 Ω` and the canonical weak gradient representative `∇u : E → E`.
* `SobolevH1.dirichletEnergyOn` and `SobolevH1.domainH1NormSq`: the Dirichlet energy
  `∫_Ω ‖∇u‖²` and squared `H¹(Ω)` norm `∫_Ω u² + ∫_Ω ‖∇u‖²`.
* `SobolevH1.lipschitzComp`: general Lipschitz postcomposition `F ∘ u` (`LipschitzWith K F`,
  `F 0 = 0`) on `DomainH1 Ω`, preserving `DomainH1Zero Ω`.
* `SobolevH1.posPart`, `SobolevH1.negPart`, `SobolevH1.absPart`, `SobolevH1.truncUpper`, and
  `SobolevH1.clamp`: truncation operators on `DomainH1 Ω` (`u⁺`, `u⁻`, `|u|`, `min u M`,
  `min (max u a) b`).

## Main theorems

* `SobolevH1.memDomainH1_iff_exists_domainH1`: `MemDomainH1 Ω u` iff `u` agrees a.e. on `Ω` with
  the value of an element of `DomainH1 Ω`.
* `SobolevH1.domainH1_inner_eq_setIntegral` and `SobolevH1.domainH1_norm_sq_eq_setIntegral`:
  explicit integral formulas for the complete inner product and squared norm on `DomainH1 Ω`
  (and similarly on `DomainH1Zero Ω`).
* `SobolevH1.gradient_ae_eq_zero_of_mem_null`: Stampacchia/Marcus–Mizel null-set lemma
  (`volume N = 0 ⟹ ∇u = 0` a.e. on `u⁻¹(N)`).
* `SobolevH1.value_lipschitzComp_ae`, `SobolevH1.gradient_lipschitzComp_ae`,
  `SobolevH1.norm_gradient_lipschitzComp_le`, `SobolevH1.lipschitzComp_mem_domainH1Zero`:
  full Marcus–Mizel chain rule for globally Lipschitz compositions on `H¹(Ω)` and `H¹₀(Ω)`.
* `SobolevH1.norm_value_le_mul_norm_gradient_of_subset_ball`,
  `SobolevH1.exists_poincare_const_of_isBounded`: Poincaré inequality on bounded open domains
  `Ω ⊆ EuclideanSpace ℝ (Fin d)` (`[NeZero d]`).
-/

public section

noncomputable section

namespace SobolevH1

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped Distributions ENNReal InnerProductSpace NNReal Topology

/-! ### Hilbert Sobolev spaces `H¹(Ω)` and `H¹₀(Ω)` -/

section Spaces

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]

/-- The Hilbert Sobolev space `H¹(Ω) = W^{1,2}(Ω)` on an open set `Ω ⊆ E`. -/
abbrev DomainH1 (Ω : Opens E) :=
  TauCeti.W1p (volume : Measure E) Ω 2

/-- The closed subspace `H¹₀(Ω) ⊆ H¹(Ω)`, defined as the closure of `C_c^∞(Ω)`. -/
abbrev domainH1ZeroSubmodule (Ω : Opens E) : ClosedSubmodule ℝ (DomainH1 Ω) :=
  TauCeti.w1p0Submodule (volume : Measure E) Ω 2

/-- The Hilbert Sobolev space `H¹₀(Ω) = W^{1,2}_0(Ω)` of functions vanishing on `∂Ω`. -/
abbrev DomainH1Zero (Ω : Opens E) :=
  TauCeti.W1p0 (volume : Measure E) Ω 2

/-- `DomainH1 Ω` carries a complete real inner product space structure inherited from `W^{1,2}`. -/
theorem domainH1_completeSpace (Ω : Opens E) : CompleteSpace (DomainH1 Ω) :=
  inferInstance

/-- `DomainH1Zero Ω` carries a complete real inner product space structure. -/
theorem domainH1Zero_completeSpace (Ω : Opens E) : CompleteSpace (DomainH1Zero Ω) :=
  inferInstance

/-- Continuous linear inclusion `H¹₀(Ω) ↪ H¹(Ω)`. -/
def domainH1ZeroInclL (Ω : Opens E) : DomainH1Zero Ω →L[ℝ] DomainH1 Ω :=
  (domainH1ZeroSubmodule Ω).toSubmodule.subtypeL

@[simp]
theorem domainH1ZeroInclL_apply {Ω : Opens E} (u : DomainH1Zero Ω) :
    domainH1ZeroInclL Ω u = (u : DomainH1 Ω) := by
  rfl

/-- Canonical embedding of compactly supported smooth test functions `C_c^∞(Ω)` into `H¹(Ω)`. -/
def ofTestFunction (Ω : Opens E) : 𝓓(Ω, ℝ) →ₗ[ℝ] DomainH1 Ω :=
  TauCeti.W1p.ofTestFunctionₗ (volume : Measure E) Ω 2

/-- Every test function `φ ∈ C_c^∞(Ω)` lies in the closed subspace `H¹₀(Ω)`. -/
theorem ofTestFunction_mem_domainH1Zero (Ω : Opens E) (φ : 𝓓(Ω, ℝ)) :
    ofTestFunction Ω φ ∈ domainH1ZeroSubmodule Ω :=
  TauCeti.W1p.ofTestFunctionₗ_mem_w1p0Submodule φ

/-- `H¹₀(Ω)` equals the closure of the range of `C_c^∞(Ω)` inside `H¹(Ω)`. -/
theorem coe_domainH1ZeroSubmodule_eq_closure (Ω : Opens E) :
    (domainH1ZeroSubmodule Ω : Set (DomainH1 Ω)) = closure (Set.range (ofTestFunction Ω)) :=
  TauCeti.coe_w1p0Submodule

omit [FiniteDimensional ℝ E] in
/-- Explicit integral formula for the Hilbert inner product on `DomainH1 Ω`. -/
theorem domainH1_inner_eq_setIntegral {Ω : Opens E} (u v : DomainH1 Ω) :
    ⟪u, v⟫_ℝ =
      (∫ x in (Ω : Set E), TauCeti.W1p.value u x * TauCeti.W1p.value v x) +
        ∫ x in (Ω : Set E), ⟪TauCeti.W1p.gradient u x, TauCeti.W1p.gradient v x⟫_ℝ := by
  rw [TauCeti.W1p.inner_eq_inner_value_add_inner_gradient, TauCeti.W1p.inner_value_eq_setIntegral,
    L2.inner_def]

omit [FiniteDimensional ℝ E] in
/-- Explicit integral formula for the squared Hilbert norm on `DomainH1 Ω`. -/
theorem domainH1_norm_sq_eq_setIntegral {Ω : Opens E} (u : DomainH1 Ω) :
    ‖u‖ ^ 2 =
      (∫ x in (Ω : Set E), (TauCeti.W1p.value u x) ^ 2) +
        ∫ x in (Ω : Set E), ‖TauCeti.W1p.gradient u x‖ ^ 2 := by
  rw [TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq,
    TauCeti.W1p.integral_value_sq_eq_norm_value_sq,
    TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq]

/-- Explicit integral formula for the Hilbert inner product on `DomainH1Zero Ω`. -/
theorem domainH1Zero_inner_eq_setIntegral {Ω : Opens E} (u v : DomainH1Zero Ω) :
    ⟪u, v⟫_ℝ =
      (∫ x in (Ω : Set E),
        TauCeti.W1p.value (u : DomainH1 Ω) x * TauCeti.W1p.value (v : DomainH1 Ω) x) +
        ∫ x in (Ω : Set E),
          ⟪TauCeti.W1p.gradient (u : DomainH1 Ω) x, TauCeti.W1p.gradient (v : DomainH1 Ω) x⟫_ℝ :=
  by rw [Submodule.coe_inner, domainH1_inner_eq_setIntegral]

/-- Explicit integral formula for the squared Hilbert norm on `DomainH1Zero Ω`. -/
theorem domainH1Zero_norm_sq_eq_setIntegral {Ω : Opens E} (u : DomainH1Zero Ω) :
    ‖u‖ ^ 2 =
      (∫ x in (Ω : Set E), (TauCeti.W1p.value (u : DomainH1 Ω) x) ^ 2) +
        ∫ x in (Ω : Set E), ‖TauCeti.W1p.gradient (u : DomainH1 Ω) x‖ ^ 2 := by
  change ‖(u : DomainH1 Ω)‖ ^ 2 = _
  exact domainH1_norm_sq_eq_setIntegral (u : DomainH1 Ω)

/-! ### Raw-function membership predicate `MemDomainH1`, `weakGrad`, and energies -/

/-- Predicate asserting that `u : E → ℝ` belongs to `H¹(Ω)`: `u ∈ L²(Ω)` and there exists an
`L²(Ω; E)` vector field `g` serving as the distributional gradient of `u` on `Ω`. -/
def MemDomainH1 (Ω : Opens E) (u : E → ℝ) : Prop :=
  MemLp u 2 (volume.restrict (Ω : Set E)) ∧
    ∃ g : E → E, MemLp g 2 (volume.restrict (Ω : Set E)) ∧
      TauCeti.HasWeakFDerivOn (volume : Measure E) Ω u (fun x ↦ innerSL ℝ (g x))

omit [FiniteDimensional ℝ E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] in
/-- Unfolding characterization of `MemDomainH1`. -/
theorem memDomainH1_def (Ω : Opens E) (u : E → ℝ) :
    MemDomainH1 Ω u ↔
      MemLp u 2 (volume.restrict (Ω : Set E)) ∧
        ∃ g : E → E, MemLp g 2 (volume.restrict (Ω : Set E)) ∧
          TauCeti.HasWeakFDerivOn (volume : Measure E) Ω u (fun x ↦ innerSL ℝ (g x)) := by
  rfl

/-- `MemDomainH1 Ω u` holds iff `u` agrees a.e. on `Ω` with the value of an element of
`DomainH1 Ω`. -/
theorem memDomainH1_iff_exists_domainH1 (Ω : Opens E) (u : E → ℝ) :
    MemDomainH1 Ω u ↔
      ∃ w : DomainH1 Ω, TauCeti.W1p.value w =ᵐ[volume.restrict (Ω : Set E)] u := by
  constructor
  · rintro ⟨hu, g, hg, hweak⟩
    have hD : MemLp (fun x ↦ innerSL ℝ (g x)) 2 (volume.restrict (Ω : Set E)) :=
      (innerSL ℝ (E := E)).comp_memLp' hg
    obtain ⟨w, hw, -⟩ := TauCeti.W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn hu hD hweak
    exact ⟨w, hw⟩
  · rintro ⟨w, hw⟩
    refine ⟨(Lp.memLp (TauCeti.W1p.value w)).ae_eq hw, TauCeti.W1p.gradient w,
      Lp.memLp (TauCeti.W1p.gradient w), (TauCeti.W1p.hasWeakFDerivOn w).congr_ae hw⟩

/-- The value representative of every `w : DomainH1 Ω` satisfies `MemDomainH1 Ω`. -/
theorem memDomainH1_value {Ω : Opens E} (w : DomainH1 Ω) :
    MemDomainH1 Ω (TauCeti.W1p.value w) :=
  (memDomainH1_iff_exists_domainH1 Ω _).2 ⟨w, EventuallyEq.rfl⟩

/-- `MemDomainH1` is invariant under a.e. equality on `Ω`. -/
theorem MemDomainH1.congr_ae {Ω : Opens E} {u v : E → ℝ} (hu : MemDomainH1 Ω u)
    (huv : u =ᵐ[volume.restrict (Ω : Set E)] v) : MemDomainH1 Ω v := by
  rw [memDomainH1_iff_exists_domainH1] at hu ⊢
  obtain ⟨w, hw⟩ := hu
  exact ⟨w, hw.trans huv⟩

/-- Canonical lift of a function satisfying `MemDomainH1 Ω u` to `DomainH1 Ω`. -/
def MemDomainH1.toDomainH1 {Ω : Opens E} {u : E → ℝ} (hu : MemDomainH1 Ω u) : DomainH1 Ω :=
  ((memDomainH1_iff_exists_domainH1 Ω u).1 hu).choose

/-- The value of `hu.toDomainH1` agrees with `u` almost everywhere on `Ω`. -/
theorem MemDomainH1.value_toDomainH1_ae {Ω : Opens E} {u : E → ℝ} (hu : MemDomainH1 Ω u) :
    TauCeti.W1p.value hu.toDomainH1 =ᵐ[volume.restrict (Ω : Set E)] u :=
  ((memDomainH1_iff_exists_domainH1 Ω u).1 hu).choose_spec

/-- Uniqueness of the `DomainH1 Ω` representative of `u`. -/
theorem MemDomainH1.eq_toDomainH1 {Ω : Opens E} {u : E → ℝ} (hu : MemDomainH1 Ω u)
    {w : DomainH1 Ω} (hw : TauCeti.W1p.value w =ᵐ[volume.restrict (Ω : Set E)] u) :
    w = hu.toDomainH1 :=
  TauCeti.W1p.ext_value (Lp.ext (hw.trans hu.value_toDomainH1_ae.symm))

@[simp]
theorem toDomainH1_value {Ω : Opens E} (w : DomainH1 Ω) :
    (memDomainH1_value w).toDomainH1 = w :=
  ((memDomainH1_value w).eq_toDomainH1 EventuallyEq.rfl).symm

/-- `MemDomainH1` contains the zero function. -/
theorem memDomainH1_zero (Ω : Opens E) : MemDomainH1 Ω (0 : E → ℝ) :=
  (memDomainH1_iff_exists_domainH1 Ω 0).2 ⟨0, by
    rw [map_zero]
    exact Lp.coeFn_zero ℝ 2 (volume.restrict (Ω : Set E))⟩

/-- `MemDomainH1` is closed under addition. -/
theorem MemDomainH1.add {Ω : Opens E} {u v : E → ℝ}
    (hu : MemDomainH1 Ω u) (hv : MemDomainH1 Ω v) : MemDomainH1 Ω (u + v) := by
  rw [memDomainH1_iff_exists_domainH1]
  refine ⟨hu.toDomainH1 + hv.toDomainH1, ?_⟩
  exact (TauCeti.W1p.value_add_ae hu.toDomainH1 hv.toDomainH1).trans
    (hu.value_toDomainH1_ae.add hv.value_toDomainH1_ae)

/-- `MemDomainH1` is closed under negation. -/
theorem MemDomainH1.neg {Ω : Opens E} {u : E → ℝ} (hu : MemDomainH1 Ω u) : MemDomainH1 Ω (-u) := by
  rw [memDomainH1_iff_exists_domainH1]
  exact ⟨-hu.toDomainH1, (TauCeti.W1p.value_neg_ae hu.toDomainH1).trans hu.value_toDomainH1_ae.neg⟩

/-- `MemDomainH1` is closed under subtraction. -/
theorem MemDomainH1.sub {Ω : Opens E} {u v : E → ℝ}
    (hu : MemDomainH1 Ω u) (hv : MemDomainH1 Ω v) : MemDomainH1 Ω (u - v) := by
  simpa only [sub_eq_add_neg] using hu.add hv.neg

/-- `MemDomainH1` is closed under scalar multiplication. -/
theorem MemDomainH1.smul {Ω : Opens E} {u : E → ℝ} (c : ℝ) (hu : MemDomainH1 Ω u) :
    MemDomainH1 Ω (c • u) := by
  rw [memDomainH1_iff_exists_domainH1]
  refine ⟨c • hu.toDomainH1, ?_⟩
  exact (TauCeti.W1p.value_smul_ae c hu.toDomainH1).trans
    (hu.value_toDomainH1_ae.const_smul c)

/-- Every `C¹` function on `Ω` with `L²(Ω)` value and `L²(Ω)` gradient belongs to `H¹(Ω)`. -/
theorem memDomainH1_of_contDiffOn {Ω : Opens E} {u : E → ℝ} (hu : ContDiffOn ℝ 1 u Ω)
    (hv : MemLp u 2 (volume.restrict (Ω : Set E)))
    (hg : MemLp (gradient u) 2 (volume.restrict (Ω : Set E))) : MemDomainH1 Ω u := by
  obtain ⟨w, hw, -⟩ := TauCeti.W1p.exists_value_gradient_ae_eq_of_contDiffOn hu hv hg
  exact (memDomainH1_iff_exists_domainH1 Ω u).2 ⟨w, hw⟩

/-- Canonical weak gradient representative `∇u : E → E` on `Ω` (totalized to `0` when
`¬ MemDomainH1 Ω u`). -/
def weakGrad (Ω : Opens E) (u : E → ℝ) : E → E := by
  classical
  exact if h : MemDomainH1 Ω u then (TauCeti.W1p.gradient h.toDomainH1 : E → E) else 0

/-- For `hu : MemDomainH1 Ω u`, `weakGrad Ω u` is the gradient component of `hu.toDomainH1`. -/
theorem weakGrad_eq_of_mem {Ω : Opens E} {u : E → ℝ} (hu : MemDomainH1 Ω u) :
    weakGrad Ω u = (TauCeti.W1p.gradient hu.toDomainH1 : E → E) := by
  classical simp [weakGrad, hu]

/-- `weakGrad Ω u` belongs to `L²(Ω; E)` whenever `MemDomainH1 Ω u`. -/
theorem memLp_weakGrad {Ω : Opens E} {u : E → ℝ} (hu : MemDomainH1 Ω u) :
    MemLp (weakGrad Ω u) 2 (volume.restrict (Ω : Set E)) := by
  rw [weakGrad_eq_of_mem hu]
  exact Lp.memLp _

/-- `weakGrad Ω u` is a distributional gradient of `u` on `Ω`. -/
theorem hasWeakFDerivOn_weakGrad {Ω : Opens E} {u : E → ℝ} (hu : MemDomainH1 Ω u) :
    TauCeti.HasWeakFDerivOn (volume : Measure E) Ω u (fun x ↦ innerSL ℝ (weakGrad Ω u x)) := by
  rw [weakGrad_eq_of_mem hu]
  exact (TauCeti.W1p.hasWeakFDerivOn hu.toDomainH1).congr_ae hu.value_toDomainH1_ae

/-- Any `L²(Ω; E)` distributional gradient of `u` agrees a.e. on `Ω` with `weakGrad Ω u`. -/
theorem weakGrad_ae_eq_of_hasWeakFDerivOn {Ω : Opens E} {u : E → ℝ} {g : E → E}
    (hu : MemLp u 2 (volume.restrict (Ω : Set E)))
    (hg : MemLp g 2 (volume.restrict (Ω : Set E)))
    (hweak : TauCeti.HasWeakFDerivOn (volume : Measure E) Ω u (fun x ↦ innerSL ℝ (g x))) :
    weakGrad Ω u =ᵐ[volume.restrict (Ω : Set E)] g := by
  have hmem : MemDomainH1 Ω u := ⟨hu, g, hg, hweak⟩
  have hD : MemLp (fun x ↦ innerSL ℝ (g x)) 2 (volume.restrict (Ω : Set E)) :=
    (innerSL ℝ (E := E)).comp_memLp' hg
  obtain ⟨w, hwv, hwg⟩ := TauCeti.W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn hu hD hweak
  have heq : w = hmem.toDomainH1 := hmem.eq_toDomainH1 hwv
  rw [weakGrad_eq_of_mem hmem, ← heq]
  filter_upwards [hwg] with x hx
  have hx' : (InnerProductSpace.toDual ℝ E).symm (innerSL ℝ (g x)) = g x := by
    apply (InnerProductSpace.toDual ℝ E).injective
    ext y
    simp [InnerProductSpace.toDual_apply_apply]
  simpa only [hx'] using hx

/-- `weakGrad Ω (W1p.value w)` agrees with `W1p.gradient w` everywhere. -/
theorem weakGrad_value {Ω : Opens E} (w : DomainH1 Ω) :
    weakGrad Ω (TauCeti.W1p.value w) = (TauCeti.W1p.gradient w : E → E) := by
  rw [weakGrad_eq_of_mem (memDomainH1_value w), toDomainH1_value]

/-- `weakGrad` respects a.e. equality on `Ω`. -/
theorem weakGrad_congr_ae {Ω : Opens E} {u v : E → ℝ} (hu : MemDomainH1 Ω u)
    (huv : u =ᵐ[volume.restrict (Ω : Set E)] v) :
    weakGrad Ω u =ᵐ[volume.restrict (Ω : Set E)] weakGrad Ω v := by
  have hv : MemDomainH1 Ω v := hu.congr_ae huv
  have heq : hu.toDomainH1 = hv.toDomainH1 :=
    hv.eq_toDomainH1 (hu.value_toDomainH1_ae.trans huv)
  rw [weakGrad_eq_of_mem hu, weakGrad_eq_of_mem hv, heq]

/-- `weakGrad Ω 0 =ᵐ 0` on `Ω`. -/
theorem weakGrad_zero_ae (Ω : Opens E) :
    weakGrad Ω (0 : E → ℝ) =ᵐ[volume.restrict (Ω : Set E)] 0 := by
  have h0 := memDomainH1_zero Ω
  have heq : h0.toDomainH1 = 0 :=
    (h0.eq_toDomainH1 (by
      rw [map_zero]
      exact Lp.coeFn_zero ℝ 2 (volume.restrict (Ω : Set E)))).symm
  rw [weakGrad_eq_of_mem h0, heq, map_zero]
  exact Lp.coeFn_zero E 2 (volume.restrict (Ω : Set E))

/-- The **Dirichlet energy** `∫_Ω ‖∇u(x)‖² dx` of a function `u : E → ℝ` on `Ω`. -/
def dirichletEnergyOn (Ω : Opens E) (u : E → ℝ) : ℝ :=
  ∫ x in (Ω : Set E), ‖weakGrad Ω u x‖ ^ 2

/-- Unfolding identity for `dirichletEnergyOn`. -/
theorem dirichletEnergyOn_def (Ω : Opens E) (u : E → ℝ) :
    dirichletEnergyOn Ω u = ∫ x in (Ω : Set E), ‖weakGrad Ω u x‖ ^ 2 := by
  rfl

/-- The Dirichlet energy is always nonnegative. -/
theorem dirichletEnergyOn_nonneg (Ω : Opens E) (u : E → ℝ) :
    0 ≤ dirichletEnergyOn Ω u :=
  integral_nonneg fun _ ↦ sq_nonneg _

/-- For `hu : MemDomainH1 Ω u`, `dirichletEnergyOn Ω u = ‖∇(hu.toDomainH1)‖²`. -/
theorem dirichletEnergyOn_eq_norm_gradient_sq {Ω : Opens E} {u : E → ℝ} (hu : MemDomainH1 Ω u) :
    dirichletEnergyOn Ω u = ‖TauCeti.W1p.gradient hu.toDomainH1‖ ^ 2 := by
  rw [dirichletEnergyOn, weakGrad_eq_of_mem hu,
    TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq]

/-- For `w : DomainH1 Ω`, `dirichletEnergyOn Ω (W1p.value w) = ‖W1p.gradient w‖²`. -/
@[simp]
theorem dirichletEnergyOn_value {Ω : Opens E} (w : DomainH1 Ω) :
    dirichletEnergyOn Ω (TauCeti.W1p.value w) = ‖TauCeti.W1p.gradient w‖ ^ 2 := by
  rw [dirichletEnergyOn_eq_norm_gradient_sq (memDomainH1_value w), toDomainH1_value]

/-- `dirichletEnergyOn` vanishes on the zero function. -/
@[simp]
theorem dirichletEnergyOn_zero (Ω : Opens E) : dirichletEnergyOn Ω (0 : E → ℝ) = 0 := by
  rw [dirichletEnergyOn_def]
  have h : (fun x ↦ ‖weakGrad Ω (0 : E → ℝ) x‖ ^ 2) =ᵐ[volume.restrict (Ω : Set E)] 0 := by
    filter_upwards [weakGrad_zero_ae Ω] with x hx
    simp [hx]
  rw [integral_congr_ae h]
  simp

/-- `dirichletEnergyOn` is invariant under a.e. equality on `Ω`. -/
theorem dirichletEnergyOn_congr_ae {Ω : Opens E} {u v : E → ℝ} (hu : MemDomainH1 Ω u)
    (huv : u =ᵐ[volume.restrict (Ω : Set E)] v) :
    dirichletEnergyOn Ω u = dirichletEnergyOn Ω v := by
  rw [dirichletEnergyOn_def, dirichletEnergyOn_def]
  refine integral_congr_ae ?_
  filter_upwards [weakGrad_congr_ae hu huv] with x hx
  rw [hx]

/-- `dirichletEnergyOn` scales quadratically under scalar multiplication. -/
theorem dirichletEnergyOn_smul {Ω : Opens E} (c : ℝ) {u : E → ℝ} (hu : MemDomainH1 Ω u) :
    dirichletEnergyOn Ω (c • u) = c ^ 2 * dirichletEnergyOn Ω u := by
  have hcu := hu.smul c
  have heq : hcu.toDomainH1 = c • hu.toDomainH1 :=
    (hcu.eq_toDomainH1 ((TauCeti.W1p.value_smul_ae c hu.toDomainH1).trans
      (hu.value_toDomainH1_ae.const_smul c))).symm
  rw [dirichletEnergyOn_eq_norm_gradient_sq hcu, dirichletEnergyOn_eq_norm_gradient_sq hu, heq]
  have hgrad : TauCeti.W1p.gradient (c • hu.toDomainH1) =
      c • TauCeti.W1p.gradient hu.toDomainH1 :=
    map_smul TauCeti.W1p.gradient c hu.toDomainH1
  rw [hgrad, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]

/-- The squared `H¹(Ω)` norm `∫_Ω u(x)² dx + ∫_Ω ‖∇u(x)‖² dx` of a function `u : E → ℝ` on `Ω`. -/
def domainH1NormSq (Ω : Opens E) (u : E → ℝ) : ℝ :=
  (∫ x in (Ω : Set E), u x ^ 2) + dirichletEnergyOn Ω u

/-- Unfolding identity for `domainH1NormSq`. -/
theorem domainH1NormSq_def (Ω : Opens E) (u : E → ℝ) :
    domainH1NormSq Ω u = (∫ x in (Ω : Set E), u x ^ 2) + dirichletEnergyOn Ω u := by
  rfl

/-- `domainH1NormSq` is always nonnegative. -/
theorem domainH1NormSq_nonneg (Ω : Opens E) (u : E → ℝ) : 0 ≤ domainH1NormSq Ω u :=
  add_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (dirichletEnergyOn_nonneg Ω u)

/-- For `hu : MemDomainH1 Ω u`, `domainH1NormSq Ω u = ‖hu.toDomainH1‖²`. -/
theorem domainH1NormSq_eq_norm_sq {Ω : Opens E} {u : E → ℝ} (hu : MemDomainH1 Ω u) :
    domainH1NormSq Ω u = ‖hu.toDomainH1‖ ^ 2 := by
  rw [domainH1NormSq_def, dirichletEnergyOn_eq_norm_gradient_sq hu,
    TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq,
    ← TauCeti.W1p.integral_value_sq_eq_norm_value_sq]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [hu.value_toDomainH1_ae] with x hx
  rw [hx]

/-- For `w : DomainH1 Ω`, `domainH1NormSq Ω (W1p.value w) = ‖w‖²`. -/
@[simp]
theorem domainH1NormSq_value {Ω : Opens E} (w : DomainH1 Ω) :
    domainH1NormSq Ω (TauCeti.W1p.value w) = ‖w‖ ^ 2 := by
  rw [domainH1NormSq_eq_norm_sq (memDomainH1_value w), toDomainH1_value]

/-- `domainH1NormSq` vanishes on the zero function. -/
@[simp]
theorem domainH1NormSq_zero (Ω : Opens E) : domainH1NormSq Ω (0 : E → ℝ) = 0 := by
  simp [domainH1NormSq_def]

/-- `domainH1NormSq` is invariant under a.e. equality on `Ω`. -/
theorem domainH1NormSq_congr_ae {Ω : Opens E} {u v : E → ℝ} (hu : MemDomainH1 Ω u)
    (huv : u =ᵐ[volume.restrict (Ω : Set E)] v) :
    domainH1NormSq Ω u = domainH1NormSq Ω v := by
  rw [domainH1NormSq_def, domainH1NormSq_def, dirichletEnergyOn_congr_ae hu huv]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [huv] with x hx
  rw [hx]

/-- `domainH1NormSq` scales quadratically under scalar multiplication. -/
theorem domainH1NormSq_smul {Ω : Opens E} (c : ℝ) {u : E → ℝ} (hu : MemDomainH1 Ω u) :
    domainH1NormSq Ω (c • u) = c ^ 2 * domainH1NormSq Ω u := by
  rw [domainH1NormSq_def, domainH1NormSq_def, dirichletEnergyOn_smul c hu, mul_add]
  congr 1
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, integral_const_mul]

/-! ### Marcus–Mizel / Stampacchia Chain Rule for Lipschitz Compositions -/

/-- Null-set lemma for compact subsets `K ⊆ ℝ` with `volume K = 0`: the weak gradient vanishes
a.e. on `u⁻¹(K)`. -/
private theorem lintegral_indicator_compact_gradient_sq_eq_zero {Ω : Opens E} (u : DomainH1 Ω)
    {K : Set ℝ} (hK : IsCompact K) (hKvol : volume K = 0) :
    ∫⁻ x in (Ω : Set E), (K.indicator (fun _ ↦ (1 : ℝ≥0∞)) (TauCeti.W1p.value u x)) *
      ‖TauCeti.W1p.gradient u x‖ₑ ^ 2 = 0 := by
  -- For each `k : ℕ`, choose an open set `U_k ⊇ K` with `volume U_k < 1 / (k + 1)` and a
  -- Urysohn function `φ_k ∈ C(ℝ, [0, 1])` equal to `1` on `K` and `0` outside `U_k`.
  have hex : ∀ k : ℕ, ∃ φ : ℝ → ℝ, Continuous φ ∧ (∀ t, φ t ∈ Icc (0 : ℝ) 1) ∧
      (∀ t ∈ K, φ t = 1) ∧ Integrable φ volume ∧ ∫ t, φ t ≤ (1 : ℝ) / (k + 1) := by
    intro k
    have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal ((1 : ℝ) / (k + 1)) := by
      rw [ENNReal.ofReal_pos]; positivity
    obtain ⟨U, hKU, hUopen, hUfin, hUvol⟩ :=
      hK.measurableSet.exists_isOpen_sdiff_lt (by rw [hKvol]; exact ENNReal.zero_ne_top) hpos.ne'
    have hUlt : volume U < ENNReal.ofReal ((1 : ℝ) / (k + 1)) := by
      have hsub : U = (U \ K) ∪ K := (Set.sdiff_union_of_subset hKU).symm
      calc volume U = volume ((U \ K) ∪ K) := congrArg volume hsub
        _ ≤ volume (U \ K) + volume K := measure_union_le _ _
        _ = volume (U \ K) := by rw [hKvol, add_zero]
        _ < ENNReal.ofReal ((1 : ℝ) / (k + 1)) := hUvol
    obtain ⟨φ, hφUc, hφK, hφrange⟩ :=
      exists_continuous_zero_one_of_isClosed hUopen.isClosed_compl hK.isClosed
        (Set.disjoint_compl_left_iff_subset.mpr hKU)
    have hφ_le_ind : ∀ t, φ t ≤ U.indicator (fun _ ↦ (1 : ℝ)) t := by
      intro t
      by_cases ht : t ∈ U
      · simp [ht, (hφrange t).2]
      · simp [ht, hφUc ht]
    have hintU : Integrable (U.indicator (fun _ ↦ (1 : ℝ))) volume :=
      (integrableOn_const hUfin.ne).integrable_indicator hUopen.measurableSet
    have hintφ : Integrable φ volume :=
      hintU.mono' φ.continuous.aestronglyMeasurable
        (Eventually.of_forall fun t ↦ by
          rw [Real.norm_of_nonneg (hφrange t).1]; exact hφ_le_ind t)
    have hint_le : ∫ t, φ t ≤ (1 : ℝ) / (k + 1) := by
      calc ∫ t, φ t ≤ ∫ t, U.indicator (fun _ ↦ (1 : ℝ)) t :=
            integral_mono hintφ hintU hφ_le_ind
        _ = volume.real U := by
            rw [integral_indicator_const _ hUopen.measurableSet, smul_eq_mul, mul_one]
        _ ≤ (1 : ℝ) / (k + 1) := by
            rw [Measure.real, ← ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ 1 / (k + 1))]
            exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hUlt.le
    exact ⟨φ, φ.continuous, hφrange, hφK, hintφ, hint_le⟩
  choose φ hφcont hφrange hφK hφint hφle using hex
  -- Define `G k t := ∫ s in 0..t, φ k s`, which is `C¹` with `deriv (G k) = φ k`, `G k 0 = 0`.
  let G : ℕ → ℝ → ℝ := fun k t ↦ ∫ s in (0 : ℝ)..t, φ k s
  have hG_deriv : ∀ k t, HasDerivAt (G k) (φ k t) t := fun k t ↦
    intervalIntegral.integral_hasDerivAt_right
      ((hφcont k).intervalIntegrable 0 t)
      ((hφcont k).stronglyMeasurableAtFilter volume (𝓝 t))
      (hφcont k).continuousAt
  have hG_cd : ∀ k, ContDiff ℝ 1 (G k) := fun k ↦
    contDiff_one_iff_deriv.2 ⟨fun t ↦ (hG_deriv k t).differentiableAt,
      by simpa only [show deriv (G k) = φ k from funext fun t ↦ (hG_deriv k t).deriv] using
        hφcont k⟩
  have hG_bound : ∀ k t, ‖deriv (G k) t‖₊ ≤ (1 : ℝ≥0) := fun k t ↦ by
    rw [(hG_deriv k t).deriv, ← NNReal.coe_le_coe, coe_nnNorm, Real.norm_of_nonneg (hφrange k t).1]
    exact (hφrange k t).2
  have hG_zero : ∀ k, G k 0 = 0 := fun k ↦ intervalIntegral.integral_same
  have hG_abs_le_eps : ∀ k t, |G k t| ≤ (1 : ℝ) / (k + 1) := by
    intro k t
    have hnonneg : ∀ s, 0 ≤ φ k s := fun s ↦ (hφrange k s).1
    have hle_full : |∫ s in (0 : ℝ)..t, φ k s| ≤ ∫ s, φ k s := by
      rcases le_total 0 t with ht | ht
      · rw [intervalIntegral.integral_of_le ht,
          abs_of_nonneg (setIntegral_nonneg measurableSet_Ioc fun s _ ↦ hnonneg s)]
        exact setIntegral_le_integral (hφint k) (Eventually.of_forall hnonneg)
      · rw [intervalIntegral.integral_symm, abs_neg, intervalIntegral.integral_of_le ht,
          abs_of_nonneg (setIntegral_nonneg measurableSet_Ioc fun s _ ↦ hnonneg s)]
        exact setIntegral_le_integral (hφint k) (Eventually.of_forall hnonneg)
    exact hle_full.trans (hφle k)
  have hG_abs_le_id : ∀ k t, |G k t| ≤ |t| := by
    intro k t
    have hlip : LipschitzWith 1 (G k) :=
      lipschitzWith_of_nnNorm_deriv_le (fun s ↦ (hG_deriv k s).differentiableAt) (hG_bound k)
    simpa only [hG_zero k, sub_zero, Real.dist_eq, NNReal.coe_one, one_mul] using
      hlip.dist_le_mul t 0
  -- Apply `TauCeti.W1p.contDiffComp` to obtain `w k : DomainH1 Ω`.
  let w : ℕ → DomainH1 Ω := fun k ↦
    TauCeti.W1p.contDiffComp (by norm_num) (hG_cd k) (hG_bound k) (hG_zero k) u
  have hw_bdd : Bornology.IsBounded (Set.range w) := by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨‖u‖, ?_⟩
    rintro _ ⟨k, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    refine TauCeti.W1p.norm_le_of_value_gradient_le (w k) u ?_ ?_
    · filter_upwards [TauCeti.W1p.value_contDiffComp_ae (by norm_num) (hG_cd k)
        (hG_bound k) (hG_zero k) u] with x hx
      rw [hx, Real.norm_eq_abs, Real.norm_eq_abs]
      exact hG_abs_le_id k _
    · filter_upwards [TauCeti.W1p.gradient_contDiffComp_ae (by norm_num) (hG_cd k)
        (hG_bound k) (hG_zero k) u] with x hx
      rw [hx, norm_smul, (hG_deriv k _).deriv, Real.norm_of_nonneg (hφrange k _).1]
      exact mul_le_of_le_one_left (norm_nonneg _) (hφrange k _).2
  -- Extract a weakly convergent subsequence `w (ψ n) ⇀ w₀` in `DomainH1 Ω`.
  obtain ⟨w₀, ψ, hψ_mono, hψ_weak⟩ :=
    TauCeti.W1p.exists_subseq_tendsto_toWeakSpace (by norm_num) (by norm_num) hw_bdd
  -- Show `W1p.value (w k) → 0` strongly in `L²(Ω)` by dominated convergence.
  have hval_tendsto : Tendsto (fun k ↦ TauCeti.W1p.value (w k)) atTop (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hsq : Tendsto (fun k ↦ ∫ x in (Ω : Set E), (TauCeti.W1p.value (w k) x) ^ 2)
        atTop (𝓝 0) := by
      have hdom : Integrable (fun x ↦ (TauCeti.W1p.value u x) ^ 2)
          (volume.restrict (Ω : Set E)) := by
        simpa only [Real.norm_eq_abs, sq_abs] using (Lp.memLp (TauCeti.W1p.value u)).integrable_sq
      have hconv : Tendsto (fun k ↦ ∫ x in (Ω : Set E), (G k (TauCeti.W1p.value u x)) ^ 2)
          atTop (𝓝 (∫ x in (Ω : Set E), (0 : ℝ))) := by
        refine tendsto_integral_of_dominated_convergence (fun x ↦ (TauCeti.W1p.value u x) ^ 2)
          (fun k ↦ ((hG_cd k).continuous.comp_aestronglyMeasurable
            (Lp.aestronglyMeasurable (TauCeti.W1p.value u))).pow 2) hdom (fun k ↦ ?_) ?_
        · exact Eventually.of_forall fun x ↦ by
            rw [Real.norm_of_nonneg (sq_nonneg _)]
            simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hG_abs_le_id k _) 2
        · refine Eventually.of_forall fun x ↦ ?_
          have h0 : Tendsto (fun k : ℕ ↦ ((1 : ℝ) / (k + 1)) ^ 2) atTop (𝓝 0) := by
            have h1 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / (k + 1)) atTop (𝓝 0) :=
              tendsto_one_div_add_atTop_nhds_zero_nat
            simpa using h1.pow 2
          refine squeeze_zero (fun k ↦ sq_nonneg _) (fun k ↦ ?_) h0
          simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hG_abs_le_eps k _) 2
      simp only [integral_zero] at hconv
      refine hconv.congr fun k ↦ integral_congr_ae ?_
      filter_upwards [TauCeti.W1p.value_contDiffComp_ae (by norm_num) (hG_cd k)
        (hG_bound k) (hG_zero k) u] with x hx
      rw [hx]
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq
    simp only [Real.sqrt_zero, Function.comp_def] at hsqrt
    refine hsqrt.congr fun k ↦ ?_
    rw [sub_zero, TauCeti.W1p.integral_value_sq_eq_norm_value_sq,
      Real.sqrt_sq (norm_nonneg _)]
  -- Helper: weak convergence in `WeakSpace` implies convergence against every `StrongDual`.
  have hweak_eval : ∀ L : StrongDual ℝ (DomainH1 Ω),
      Tendsto (fun n ↦ L (w (ψ n))) atTop (𝓝 (L w₀)) := fun L ↦ by
    have hcont : Continuous (fun x : WeakSpace ℝ (DomainH1 Ω) ↦
        WeakSpace.pairing ℝ (DomainH1 Ω) x L) :=
      LinearMap.IsWeak.continuous_eval (hB := WeakSpace.isWeak)
        (WeakSpace.pairing ℝ (DomainH1 Ω)) L
    have heq : ∀ x : DomainH1 Ω,
        WeakSpace.pairing ℝ (DomainH1 Ω) (toWeakSpace ℝ (DomainH1 Ω) x) L = L x := by
      intro x
      rfl
    simpa only [Function.comp_def, heq] using (hcont.tendsto _).comp hψ_weak
  -- Therefore `W1p.value w₀ = 0`, hence `w₀ = 0` by `TauCeti.W1p.ext_value`.
  have hw₀ : w₀ = 0 := by
    apply TauCeti.W1p.ext_value
    rw [map_zero]
    have hval_weak : Tendsto (fun n ↦ TauCeti.W1p.value (w (ψ n))) atTop (𝓝 0) :=
      hval_tendsto.comp hψ_mono.tendsto_atTop
    have hinner_zero : ⟪TauCeti.W1p.value w₀, TauCeti.W1p.value w₀⟫_ℝ = 0 := by
      let L : StrongDual ℝ (DomainH1 Ω) :=
        (innerSL ℝ (TauCeti.W1p.value w₀)).comp TauCeti.W1p.value
      have h1 : Tendsto (fun n ↦ L (w (ψ n))) atTop (𝓝 (L w₀)) := hweak_eval L
      have h2 : Tendsto (fun n ↦ L (w (ψ n))) atTop (𝓝 0) := by
        have hcont := (innerSL ℝ (TauCeti.W1p.value w₀)).continuous.tendsto 0 |>.comp hval_weak
        simpa only [Function.comp_def, map_zero, L, ContinuousLinearMap.comp_apply] using hcont
      have heq := tendsto_nhds_unique h1 h2
      simpa only [L, ContinuousLinearMap.comp_apply, innerSL_apply_apply] using heq
    exact inner_self_eq_zero.1 hinner_zero
  -- Pair `W1p.gradient (w (ψ n))` against `W1p.gradient u`: this tends to `0`.
  let G_dual : StrongDual ℝ (DomainH1 Ω) :=
    (innerSL ℝ (TauCeti.W1p.gradient u)).comp TauCeti.W1p.gradient
  have hG_tendsto : Tendsto (fun n ↦ G_dual (w (ψ n))) atTop (𝓝 0) := by
    simpa only [hw₀, map_zero] using hweak_eval G_dual
  -- Lower bound `G_dual (w k)` by `∫_Ω 1_K(u) ‖∇u‖²`.
  have hK_ind_nonneg : ∀ x, 0 ≤ K.indicator (fun _ ↦ (1 : ℝ)) (TauCeti.W1p.value u x) := fun x ↦
    Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
  have hK_int_nonpos :
      ∫ x in (Ω : Set E), (K.indicator (fun _ ↦ (1 : ℝ)) (TauCeti.W1p.value u x)) *
        ‖TauCeti.W1p.gradient u x‖ ^ 2 ≤ 0 := by
    refine ge_of_tendsto' hG_tendsto fun n ↦ ?_
    have hGeval : G_dual (w (ψ n)) =
        ∫ x in (Ω : Set E), φ (ψ n) (TauCeti.W1p.value u x) *
          ‖TauCeti.W1p.gradient u x‖ ^ 2 := by
      simp only [G_dual, ContinuousLinearMap.comp_apply, innerSL_apply_apply]
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [TauCeti.W1p.gradient_contDiffComp_ae (by norm_num) (hG_cd (ψ n))
        (hG_bound (ψ n)) (hG_zero (ψ n)) u] with x hx
      rw [hx, (hG_deriv (ψ n) _).deriv, inner_smul_right, real_inner_self_eq_norm_sq]
    rw [hGeval]
    have hgrad_sq : Integrable (fun x ↦ ‖TauCeti.W1p.gradient u x‖ ^ 2)
        (volume.restrict (Ω : Set E)) := (Lp.memLp (TauCeti.W1p.gradient u)).norm.integrable_sq
    have h1 : Integrable
        (fun x ↦ (K.indicator (fun _ ↦ (1 : ℝ)) (TauCeti.W1p.value u x)) *
          ‖TauCeti.W1p.gradient u x‖ ^ 2) (volume.restrict (Ω : Set E)) := by
      refine hgrad_sq.mono' ?_ (Eventually.of_forall fun x ↦ ?_)
      · exact ((measurable_const.indicator hK.measurableSet).comp_aemeasurable
          (Lp.aestronglyMeasurable (TauCeti.W1p.value u)).aemeasurable).aestronglyMeasurable.mul
          hgrad_sq.aestronglyMeasurable
      · rw [Real.norm_of_nonneg (mul_nonneg (hK_ind_nonneg x) (sq_nonneg _))]
        by_cases h : TauCeti.W1p.value u x ∈ K <;> simp [h]
    have h2 : Integrable (fun x ↦ φ (ψ n) (TauCeti.W1p.value u x) *
        ‖TauCeti.W1p.gradient u x‖ ^ 2) (volume.restrict (Ω : Set E)) := by
      refine hgrad_sq.mono' (((hφcont (ψ n)).comp_aestronglyMeasurable
        (Lp.aestronglyMeasurable (TauCeti.W1p.value u))).mul hgrad_sq.aestronglyMeasurable)
        (Eventually.of_forall fun x ↦ ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (hφrange (ψ n) _).1 (sq_nonneg _))]
      exact mul_le_of_le_one_left (sq_nonneg _) (hφrange (ψ n) _).2
    refine integral_mono h1 h2 fun x ↦ ?_
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    by_cases hx : TauCeti.W1p.value u x ∈ K
    · simp [hx, hφK (ψ n) _ hx]
    · simp [hx, (hφrange (ψ n) _).1]
  have hK_int_zero :
      ∫ x in (Ω : Set E), (K.indicator (fun _ ↦ (1 : ℝ)) (TauCeti.W1p.value u x)) *
        ‖TauCeti.W1p.gradient u x‖ ^ 2 = 0 :=
    le_antisymm hK_int_nonpos
      (integral_nonneg fun x ↦ mul_nonneg (hK_ind_nonneg x) (sq_nonneg _))
  have hgrad_sq : Integrable (fun x ↦ ‖TauCeti.W1p.gradient u x‖ ^ 2)
      (volume.restrict (Ω : Set E)) := (Lp.memLp (TauCeti.W1p.gradient u)).norm.integrable_sq
  have h1 : Integrable
      (fun x ↦ (K.indicator (fun _ ↦ (1 : ℝ)) (TauCeti.W1p.value u x)) *
        ‖TauCeti.W1p.gradient u x‖ ^ 2) (volume.restrict (Ω : Set E)) := by
    refine hgrad_sq.mono' ?_ (Eventually.of_forall fun x ↦ ?_)
    · exact ((measurable_const.indicator hK.measurableSet).comp_aemeasurable
        (Lp.aestronglyMeasurable (TauCeti.W1p.value u)).aemeasurable).aestronglyMeasurable.mul
        hgrad_sq.aestronglyMeasurable
    · rw [Real.norm_of_nonneg (mul_nonneg (hK_ind_nonneg x) (sq_nonneg _))]
      by_cases h : TauCeti.W1p.value u x ∈ K <;> simp [h]
  have hae_zero :
      (fun x ↦ (K.indicator (fun _ ↦ (1 : ℝ)) (TauCeti.W1p.value u x)) *
        ‖TauCeti.W1p.gradient u x‖ ^ 2) =ᵐ[volume.restrict (Ω : Set E)] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun x ↦ mul_nonneg
      (hK_ind_nonneg x) (sq_nonneg _)) h1).1 hK_int_zero
  rw [lintegral_eq_zero_iff']
  · filter_upwards [hae_zero] with x hx
    by_cases h : TauCeti.W1p.value u x ∈ K
    · simp only [indicator_of_mem h, one_mul, Pi.zero_apply] at hx ⊢
      have h0 : ‖TauCeti.W1p.gradient u x‖ = 0 := by nlinarith
      simp [norm_eq_zero.1 h0]
    · simp [h]
  · exact ((measurable_const.indicator hK.measurableSet).comp_aemeasurable
      (Lp.aestronglyMeasurable (TauCeti.W1p.value u)).aemeasurable).mul
      (((Lp.aestronglyMeasurable (TauCeti.W1p.gradient u)).eNorm).pow_const 2)

/-- **Stampacchia / Marcus–Mizel null-set lemma**: if `N ⊆ ℝ` has Lebesgue measure `0`, then
for every `u ∈ H¹(Ω)` the weak gradient vanishes a.e. on `u⁻¹(N)`. -/
theorem gradient_ae_eq_zero_of_mem_null {Ω : Opens E} (u : DomainH1 Ω) {N : Set ℝ}
    (hN : volume N = 0) :
    ∀ᵐ x ∂volume.restrict (Ω : Set E),
      TauCeti.W1p.value u x ∈ N → TauCeti.W1p.gradient u x = 0 := by
  -- Replace `N` by a measurable superset `M ⊇ N` of measure `0`.
  obtain ⟨M, hNM, hMmeas, hMvol⟩ := exists_measurable_superset_of_null hN
  -- Choose a measurable representative `u₀` of `W1p.value u`.
  let u₀ : E → ℝ := (Lp.aestronglyMeasurable (TauCeti.W1p.value u)).mk (TauCeti.W1p.value u)
  have hu₀_meas : Measurable u₀ :=
    (Lp.aestronglyMeasurable (TauCeti.W1p.value u)).stronglyMeasurable_mk.measurable
  have hu₀_ae : (TauCeti.W1p.value u : E → ℝ) =ᵐ[volume.restrict (Ω : Set E)] u₀ :=
    (Lp.aestronglyMeasurable (TauCeti.W1p.value u)).ae_eq_mk
  -- Define the finite Borel measure `ν = u₀_* (‖∇u‖² dμ_Ω)` on `ℝ`.
  let μ_grad : Measure E :=
    (volume.restrict (Ω : Set E)).withDensity (fun x ↦ ‖TauCeti.W1p.gradient u x‖ₑ ^ 2)
  have hμ_fin : IsFiniteMeasure μ_grad := by
    constructor
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have hgrad_sq : Integrable (fun x ↦ ‖TauCeti.W1p.gradient u x‖ ^ 2)
        (volume.restrict (Ω : Set E)) := (Lp.memLp (TauCeti.W1p.gradient u)).norm.integrable_sq
    have heq : (∫⁻ x in (Ω : Set E), ‖TauCeti.W1p.gradient u x‖ₑ ^ 2) =
        ∫⁻ x in (Ω : Set E), ‖‖TauCeti.W1p.gradient u x‖ ^ 2‖ₑ := by
      refine lintegral_congr fun x ↦ ?_
      rw [Real.eNorm_eq_ofReal (sq_nonneg _), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    rw [heq]
    exact hgrad_sq.2
  let ν : Measure ℝ := Measure.map u₀ μ_grad
  have hν_fin : IsFiniteMeasure ν := Measure.isFiniteMeasure_map μ_grad u₀
  -- For every compact `K ⊆ M`, `ν K = 0`.
  have hν_compact : ∀ K ⊆ M, IsCompact K → ν K = 0 := by
    intro K hKM hK
    have hKvol : volume K = 0 := measure_mono_null hKM hMvol
    rw [Measure.map_apply hu₀_meas hK.measurableSet,
      withDensity_apply _ (hu₀_meas hK.measurableSet),
      ← lintegral_indicator (hu₀_meas hK.measurableSet)]
    have heq :
        ∫⁻ x in (Ω : Set E), (u₀ ⁻¹' K).indicator (fun x ↦ ‖TauCeti.W1p.gradient u x‖ₑ ^ 2) x =
          ∫⁻ x in (Ω : Set E),
            (K.indicator (fun _ ↦ (1 : ℝ≥0∞)) (TauCeti.W1p.value u x)) *
              ‖TauCeti.W1p.gradient u x‖ₑ ^ 2 := by
      refine lintegral_congr_ae ?_
      filter_upwards [hu₀_ae] with x hx
      rw [hx]
      by_cases h : u₀ x ∈ K <;> simp [h]
    rw [heq]
    exact lintegral_indicator_compact_gradient_sq_eq_zero u hK hKvol
  -- By inner regularity of finite Borel measures on `ℝ`, `ν M = 0`.
  have hν_M : ν M = 0 := by
    rw [hMmeas.measure_eq_iSup_isCompact_of_ne_top (measure_ne_top ν M)]
    simp only [ENNReal.iSup_eq_zero]
    intro K hKM hK
    exact hν_compact K hKM hK
  -- Unpack `ν M = 0` to `∀ᵐ x, u₀ x ∈ M → ∇u x = 0`.
  rw [Measure.map_apply hu₀_meas hMmeas, withDensity_apply _ (hu₀_meas hMmeas),
    ← lintegral_indicator (hu₀_meas hMmeas)] at hν_M
  have hae_grad :
      (u₀ ⁻¹' M).indicator (fun x ↦ ‖TauCeti.W1p.gradient u x‖ₑ ^ 2) =ᵐ[volume.restrict (Ω : Set E)]
        0 :=
    (lintegral_eq_zero_iff'
      ((((Lp.aestronglyMeasurable (TauCeti.W1p.gradient u)).eNorm).pow_const 2).indicator
        (hu₀_meas hMmeas))).1 hν_M
  filter_upwards [hu₀_ae, hae_grad] with x hx hzero hmem
  have hmem' : x ∈ u₀ ⁻¹' M := by
    change u₀ x ∈ M
    rw [← hx]
    exact hNM hmem
  simp only [indicator_of_mem hmem', Pi.zero_apply, pow_eq_zero_iff (by norm_num : 2 ≠ 0),
    eNorm_eq_zero] at hzero
  exact hzero

private theorem norm_deriv_le_of_lipschitzWith {F : ℝ → ℝ} {K : ℝ≥0}
    (hF : LipschitzWith K F) (t : ℝ) : ‖deriv F t‖ ≤ K := by
  by_cases hd : DifferentiableAt ℝ F t
  · have hlim := (hd.hasDerivAt.tendsto_slope_zero_right).norm
    have hle : ∀ᶠ s in 𝓝[>] (0 : ℝ), ‖s⁻¹ • (F (t + s) - F t)‖ ≤ K := by
      filter_upwards [self_mem_nhdsWithin] with s hs
      have hpos : 0 < s := hs
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hpos.le), Real.norm_eq_abs]
      have hdist := hF.dist_le_mul (t + s) t
      rw [Real.dist_eq, Real.dist_eq, add_sub_cancel_left, abs_of_pos hpos] at hdist
      calc s⁻¹ * |F (t + s) - F t| ≤ s⁻¹ * (K * s) :=
            mul_le_mul_of_nonneg_left hdist (inv_nonneg.2 hpos.le)
        _ = K := by field_simp [hpos.ne']
    exact le_of_tendsto hlim hle
  · rw [deriv_zero_of_not_differentiableAt hd, norm_zero]
    exact K.coe_nonneg

/-- **General Lipschitz postcomposition** `F ∘ u ∈ H¹(Ω)` for any globally Lipschitz `F : ℝ → ℝ`
with `F 0 = 0`, proved via Steklov `C¹` regularization and the Marcus–Mizel null-set lemma. -/
theorem exists_lipschitzComp {Ω : Opens E} {F : ℝ → ℝ} {K : ℝ≥0}
    (hF : LipschitzWith K F) (hF0 : F 0 = 0) (u : DomainH1 Ω) :
    ∃ v : DomainH1 Ω,
      TauCeti.W1p.value v =ᵐ[volume.restrict (Ω : Set E)] (fun x ↦ F (TauCeti.W1p.value u x)) ∧
      TauCeti.W1p.gradient v =ᵐ[volume.restrict (Ω : Set E)]
        (fun x ↦ deriv F (TauCeti.W1p.value u x) • TauCeti.W1p.gradient u x) ∧
      (u ∈ domainH1ZeroSubmodule Ω → v ∈ domainH1ZeroSubmodule Ω) := by
  -- Define Steklov averages `F_n(t) = (n + 1) ∫_0^{1/(n+1)} (F (t + s) - F s) ds`.
  let ε : ℕ → ℝ := fun n ↦ (1 : ℝ) / (n + 1)
  have hε_pos : ∀ n, 0 < ε n := fun n ↦ by positivity
  let Fn : ℕ → ℝ → ℝ := fun n t ↦
    (ε n)⁻¹ * ((∫ r in t..(t + ε n), F r) - ∫ r in (0 : ℝ)..(ε n), F r)
  have hFn_deriv : ∀ n t, HasDerivAt (Fn n) ((F (t + ε n) - F t) / ε n) t := by
    intro n t
    have h1 : HasDerivAt (fun x ↦ ∫ r in (0 : ℝ)..(x + ε n), F r) (F (t + ε n)) t := by
      have hsub := intervalIntegral.integral_hasDerivAt_right
        (hF.continuous.intervalIntegrable 0 (t + ε n))
        (hF.continuous.stronglyMeasurableAtFilter volume (𝓝 (t + ε n)))
        hF.continuous.continuousAt
      have hshift : HasDerivAt (fun x ↦ x + ε n) 1 t := (hasDerivAt_id t).add_const (ε n)
      have hcomp := hsub.comp t hshift
      simpa only [Function.comp_def, mul_one] using hcomp
    have h2 : HasDerivAt (fun x ↦ ∫ r in (0 : ℝ)..x, F r) (F t) t :=
      intervalIntegral.integral_hasDerivAt_right
        (hF.continuous.intervalIntegrable 0 t)
        (hF.continuous.stronglyMeasurableAtFilter volume (𝓝 t))
        hF.continuous.continuousAt
    have hsub_eq : (fun x ↦ (∫ r in x..(x + ε n), F r) - ∫ r in (0 : ℝ)..(ε n), F r) =
        fun x ↦ ((∫ r in (0 : ℝ)..(x + ε n), F r) - ∫ r in (0 : ℝ)..x, F r) -
          ∫ r in (0 : ℝ)..(ε n), F r := by
      ext x
      have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (hF.continuous.intervalIntegrable 0 x)
        (hF.continuous.intervalIntegrable x (x + ε n))
      linarith
    have h3 : HasDerivAt (fun x ↦ (∫ r in x..(x + ε n), F r) - ∫ r in (0 : ℝ)..(ε n), F r)
        (F (t + ε n) - F t) t := by
      rw [hsub_eq]
      exact (h1.sub h2).sub_const _
    simpa only [Fn, div_eq_inv_mul] using h3.const_mul (ε n)⁻¹
  have hFn_cd : ∀ n, ContDiff ℝ 1 (Fn n) := fun n ↦
    contDiff_one_iff_deriv.2 ⟨fun t ↦ (hFn_deriv n t).differentiableAt, by
      have hderiv_eq : deriv (Fn n) = fun t ↦ (F (t + ε n) - F t) / ε n :=
        funext fun t ↦ (hFn_deriv n t).deriv
      rw [hderiv_eq]
      exact ((hF.continuous.comp (continuous_id.add continuous_const)).sub hF.continuous).div_const
        _⟩
  have hFn_bound : ∀ n t, ‖deriv (Fn n) t‖₊ ≤ K := by
    intro n t
    rw [(hFn_deriv n t).deriv, ← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs, abs_div,
      abs_of_pos (hε_pos n), div_le_iff₀ (hε_pos n)]
    have hd := hF.dist_le_mul (t + ε n) t
    rw [Real.dist_eq, Real.dist_eq, add_sub_cancel_left, abs_of_pos (hε_pos n)] at hd
    exact hd
  have hFn_zero : ∀ n, Fn n 0 = 0 := fun n ↦ by simp [Fn]
  have hFn_abs_le : ∀ n t, |Fn n t| ≤ K * |t| := by
    intro n t
    have hlip : LipschitzWith K (Fn n) :=
      lipschitzWith_of_nnNorm_deriv_le (fun s ↦ (hFn_deriv n s).differentiableAt) (hFn_bound n)
    simpa only [hFn_zero n, sub_zero, Real.dist_eq] using hlip.dist_le_mul t 0
  have hFn_tendsto : ∀ t, Tendsto (fun n ↦ Fn n t) atTop (𝓝 (F t)) := by
    intro t
    have hdiff : ∀ n, |Fn n t - F t| ≤ 2 * (K : ℝ) * ε n := by
      intro n
      have hshift : ∫ r in t..(t + ε n), F r = ∫ s in (0 : ℝ)..(ε n), F (s + t) := by
        rw [intervalIntegral.integral_comp_add_right (f := F) (a := 0) (b := ε n) t]
        simp [add_comm]
      have hF_const : F t = (ε n)⁻¹ * ∫ _s in (0 : ℝ)..(ε n), F t := by
        rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, inv_mul_cancel_left₀
          (hε_pos n).ne']
      have hsub : Fn n t - F t =
          (ε n)⁻¹ * ∫ s in (0 : ℝ)..(ε n), ((F (s + t) - F t) - (F s - F 0)) := by
        have hi1 : IntervalIntegrable (fun s ↦ F (s + t)) volume 0 (ε n) :=
          (hF.continuous.comp (continuous_id.add continuous_const)).intervalIntegrable _ _
        have hi2 : IntervalIntegrable (fun _s : ℝ ↦ F t) volume 0 (ε n) := intervalIntegrable_const
        have hi3 : IntervalIntegrable F volume 0 (ε n) := hF.continuous.intervalIntegrable _ _
        have hrhs : ∫ s in (0 : ℝ)..(ε n), ((F (s + t) - F t) - (F s - F 0)) =
            ((∫ s in (0 : ℝ)..(ε n), F (s + t)) - ∫ _s in (0 : ℝ)..(ε n), F t) -
              ∫ s in (0 : ℝ)..(ε n), F s := by
          simp only [hF0, sub_zero]
          rw [intervalIntegral.integral_sub (hi1.sub hi2) hi3,
            intervalIntegral.integral_sub hi1 hi2]
        rw [hrhs]
        dsimp only [Fn]
        rw [hshift]
        conv_lhs => rw [hF_const]
        ring
      rw [hsub, abs_mul, abs_of_pos (inv_pos.2 (hε_pos n))]
      have hint_bound : |∫ s in (0 : ℝ)..(ε n), ((F (s + t) - F t) - (F s - F 0))| ≤
          (2 * (K : ℝ) * ε n) * (ε n) := by
        have hle := intervalIntegral.abs_integral_le_integral_abs (μ := volume) (hε_pos n).le
          (f := fun s ↦ (F (s + t) - F t) - (F s - F 0))
        refine hle.trans ?_
        have hdom : ∫ s in (0 : ℝ)..(ε n), |(F (s + t) - F t) - (F s - F 0)| ≤
            ∫ _s in (0 : ℝ)..(ε n), (2 * (K : ℝ) * ε n) := by
          refine intervalIntegral.integral_mono_on (hε_pos n).le
            ((((hF.continuous.comp (continuous_id.add continuous_const)).sub
              continuous_const).sub
              (hF.continuous.sub continuous_const)).abs.intervalIntegrable _ _)
            intervalIntegrable_const fun s hs ↦ ?_
          have h1 : |F (s + t) - F t| ≤ K * ε n := by
            have hd := hF.dist_le_mul (s + t) t
            rw [Real.dist_eq, Real.dist_eq, add_sub_cancel_right, abs_of_nonneg hs.1] at hd
            exact hd.trans (mul_le_mul_of_nonneg_left hs.2 K.coe_nonneg)
          have h2 : |F s - F 0| ≤ K * ε n := by
            have hd := hF.dist_le_mul s 0
            rw [Real.dist_eq, Real.dist_eq, sub_zero, abs_of_nonneg hs.1] at hd
            exact hd.trans (mul_le_mul_of_nonneg_left hs.2 K.coe_nonneg)
          calc |(F (s + t) - F t) - (F s - F 0)| ≤ |F (s + t) - F t| + |F s - F 0| :=
                abs_sub _ _
            _ ≤ K * ε n + K * ε n := add_le_add h1 h2
            _ = 2 * K * ε n := by ring
        refine hdom.trans_eq ?_
        rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm]
      calc (ε n)⁻¹ * |∫ s in (0 : ℝ)..(ε n), ((F (s + t) - F t) - (F s - F 0))|
          ≤ (ε n)⁻¹ * ((2 * (K : ℝ) * ε n) * ε n) :=
            mul_le_mul_of_nonneg_left hint_bound (inv_nonneg.2 (hε_pos n).le)
        _ = 2 * K * ε n := by field_simp [(hε_pos n).ne']
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (g := fun n ↦ 2 * (K : ℝ) * ε n) (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) ?_
    · simpa only [Real.norm_eq_abs] using hdiff n
    · have h0 : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
      simpa using h0.const_mul (2 * (K : ℝ))
  -- Build the approximating sequence `v_n = contDiffComp (Fn n) u` in `DomainH1 Ω`.
  let v : ℕ → DomainH1 Ω := fun n ↦
    TauCeti.W1p.contDiffComp (by norm_num) (hFn_cd n) (hFn_bound n) (hFn_zero n) u
  -- Rademacher in 1D: `F` is differentiable a.e. on `ℝ`.
  have hRad : volume {t : ℝ | ¬ DifferentiableAt ℝ F t} = 0 := by
    have hloc : LocallyLipschitzOn (Set.univ : Set ℝ) F := by
      intro x _
      rw [nhdsWithin_univ]
      exact hF.locallyLipschitz x
    have hae := hloc.ae_differentiableAt_of_mem (μ := volume) isOpen_univ
    rw [ae_iff] at hae
    convert hae using 1
    congr 1
    ext t
    simp
  have hnull_grad := gradient_ae_eq_zero_of_mem_null u hRad
  -- Show `W1p.value (v n) → F ∘ u` and `W1p.gradient (v n) → (deriv F ∘ u) • ∇u` strongly in `L²`.
  have hval_memLp : MemLp (fun x ↦ F (TauCeti.W1p.value u x)) 2 (volume.restrict (Ω : Set E)) := by
    refine ((Lp.memLp (TauCeti.W1p.value u)).const_mul (K : ℝ)).mono
      (hF.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable _))
      (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, norm_mul, Real.norm_of_nonneg K.coe_nonneg, Real.norm_eq_abs]
    have hd := hF.dist_le_mul (TauCeti.W1p.value u x) 0
    simpa only [Real.dist_eq, hF0, sub_zero] using hd
  have hderivF_meas : Measurable (deriv F) := measurable_deriv F
  have hderivF_bound : ∀ t, ‖deriv F t‖ ≤ K := norm_deriv_le_of_lipschitzWith hF
  have hgrad_memLp : MemLp (fun x ↦ deriv F (TauCeti.W1p.value u x) • TauCeti.W1p.gradient u x) 2
      (volume.restrict (Ω : Set E)) := by
    refine ((Lp.memLp (TauCeti.W1p.gradient u)).const_smul (K : ℝ)).mono ?_
      (Eventually.of_forall fun x ↦ ?_)
    · exact ((hderivF_meas.comp_aemeasurable
        (Lp.aestronglyMeasurable (TauCeti.W1p.value u)).aemeasurable).aestronglyMeasurable).smul
        (Lp.aestronglyMeasurable (TauCeti.W1p.gradient u))
    · rw [Pi.smul_apply, norm_smul, norm_smul, Real.norm_of_nonneg K.coe_nonneg]
      exact mul_le_mul_of_nonneg_right (hderivF_bound _) (norm_nonneg _)
  let fLp : Lp ℝ 2 (volume.restrict (Ω : Set E)) := hval_memLp.toLp _
  let gLp : Lp E 2 (volume.restrict (Ω : Set E)) := hgrad_memLp.toLp _
  -- Value convergence in `L²(Ω)`.
  have hval_conv : Tendsto (fun n ↦ TauCeti.W1p.value (v n)) atTop (𝓝 fLp) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hsq : Tendsto (fun n ↦ ∫ x in (Ω : Set E),
        (TauCeti.W1p.value (v n) x - fLp x) ^ 2) atTop (𝓝 0) := by
      have hdom : Integrable (fun x ↦ (2 * (K : ℝ) * |TauCeti.W1p.value u x|) ^ 2)
          (volume.restrict (Ω : Set E)) := by
        have h1 := (Lp.memLp (TauCeti.W1p.value u)).integrable_sq
        have h2 : (fun x ↦ (2 * (K : ℝ) * |TauCeti.W1p.value u x|) ^ 2) =
            fun x ↦ (2 * (K : ℝ)) ^ 2 * (TauCeti.W1p.value u x) ^ 2 := by
          ext x; rw [mul_pow, sq_abs]
        rw [h2]; exact h1.const_mul _
      have hconv : Tendsto (fun n ↦ ∫ x in (Ω : Set E),
          (Fn n (TauCeti.W1p.value u x) - F (TauCeti.W1p.value u x)) ^ 2) atTop
          (𝓝 (∫ _x in (Ω : Set E), (0 : ℝ))) := by
        refine tendsto_integral_of_dominated_convergence
          (fun x ↦ (2 * (K : ℝ) * |TauCeti.W1p.value u x|) ^ 2)
          (fun n ↦ (((hFn_cd n).continuous.sub hF.continuous).comp_aestronglyMeasurable
            (Lp.aestronglyMeasurable (TauCeti.W1p.value u))).pow 2)
          hdom (fun n ↦ Eventually.of_forall fun x ↦ ?_) (Eventually.of_forall fun x ↦ ?_)
        · rw [Real.norm_of_nonneg (sq_nonneg _)]
          have h1 : |Fn n (TauCeti.W1p.value u x) - F (TauCeti.W1p.value u x)| ≤
              2 * (K : ℝ) * |TauCeti.W1p.value u x| := by
            have hFbd : |F (TauCeti.W1p.value u x)| ≤ K * |TauCeti.W1p.value u x| := by
              have hd := hF.dist_le_mul (TauCeti.W1p.value u x) 0
              simpa only [Real.dist_eq, hF0, sub_zero] using hd
            calc |Fn n (TauCeti.W1p.value u x) - F (TauCeti.W1p.value u x)|
                ≤ |Fn n (TauCeti.W1p.value u x)| + |F (TauCeti.W1p.value u x)| := abs_sub _ _
              _ ≤ K * |TauCeti.W1p.value u x| + K * |TauCeti.W1p.value u x| :=
                  add_le_add (hFn_abs_le n _) hFbd
              _ = 2 * K * |TauCeti.W1p.value u x| := by ring
          simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h1 2
        · have hsub0 := (hFn_tendsto (TauCeti.W1p.value u x)).sub
            (tendsto_const_nhds (x := F (TauCeti.W1p.value u x)))
          simpa only [sub_self, zero_pow (by norm_num : 2 ≠ 0)] using hsub0.pow 2
      simp only [integral_zero] at hconv
      refine hconv.congr fun n ↦ integral_congr_ae ?_
      filter_upwards [TauCeti.W1p.value_contDiffComp_ae (by norm_num) (hFn_cd n) (hFn_bound n)
        (hFn_zero n) u, hval_memLp.coeFn_toLp] with x hx1 hx2
      rw [hx1, hx2]
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq
    simp only [Real.sqrt_zero, Function.comp_def] at hsqrt
    refine hsqrt.congr fun n ↦ ?_
    have hint : ∫ x in (Ω : Set E), (TauCeti.W1p.value (v n) x - fLp x) ^ 2 =
        ‖TauCeti.W1p.value (v n) - fLp‖ ^ 2 := by
      have hsub_ae := Lp.coeFn_sub (TauCeti.W1p.value (v n)) fLp
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hsub_ae] with x hx
      rw [hx, Pi.sub_apply, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
    rw [hint, Real.sqrt_sq (norm_nonneg _)]
  -- Gradient convergence in `L²(Ω; E)`.
  have hgrad_conv : Tendsto (fun n ↦ TauCeti.W1p.gradient (v n)) atTop (𝓝 gLp) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hsq : Tendsto (fun n ↦ ∫ x in (Ω : Set E),
        ‖TauCeti.W1p.gradient (v n) x - gLp x‖ ^ 2) atTop (𝓝 0) := by
      have hdom : Integrable (fun x ↦ (2 * (K : ℝ) * ‖TauCeti.W1p.gradient u x‖) ^ 2)
          (volume.restrict (Ω : Set E)) := by
        have h1 := (Lp.memLp (TauCeti.W1p.gradient u)).norm.integrable_sq
        have h2 : (fun x ↦ (2 * (K : ℝ) * ‖TauCeti.W1p.gradient u x‖) ^ 2) =
            fun x ↦ (2 * (K : ℝ)) ^ 2 * ‖TauCeti.W1p.gradient u x‖ ^ 2 := by
          ext x; ring
        rw [h2]; exact h1.const_mul _
      have hconv : Tendsto (fun n ↦ ∫ x in (Ω : Set E),
          ‖deriv (Fn n) (TauCeti.W1p.value u x) • TauCeti.W1p.gradient u x -
            deriv F (TauCeti.W1p.value u x) • TauCeti.W1p.gradient u x‖ ^ 2) atTop
          (𝓝 (∫ _x in (Ω : Set E), (0 : ℝ))) := by
        refine tendsto_integral_of_dominated_convergence
          (fun x ↦ (2 * (K : ℝ) * ‖TauCeti.W1p.gradient u x‖) ^ 2) (fun n ↦ ?_) hdom
          (fun n ↦ Eventually.of_forall fun x ↦ ?_) ?_
        · have hm1 := ((hFn_cd n).continuous_deriv le_rfl).comp_aestronglyMeasurable
            (Lp.aestronglyMeasurable (TauCeti.W1p.value u))
          have hm2 := (hderivF_meas.comp_aemeasurable
            (Lp.aestronglyMeasurable (TauCeti.W1p.value u)).aemeasurable).aestronglyMeasurable
          exact (((hm1.smul (Lp.aestronglyMeasurable (TauCeti.W1p.gradient u))).sub
            (hm2.smul (Lp.aestronglyMeasurable (TauCeti.W1p.gradient u)))).norm).pow 2
        · rw [Real.norm_of_nonneg (sq_nonneg _), ← sub_smul, norm_smul, Real.norm_eq_abs]
          refine pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) (norm_nonneg _)) ?_ 2
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          have h1 : |deriv (Fn n) (TauCeti.W1p.value u x)| ≤ K := by
            simpa [Real.norm_eq_abs] using
              NNReal.coe_le_coe.2 (hFn_bound n (TauCeti.W1p.value u x))
          have h2 : |deriv F (TauCeti.W1p.value u x)| ≤ K := by
            simpa [Real.norm_eq_abs] using hderivF_bound (TauCeti.W1p.value u x)
          calc |deriv (Fn n) (TauCeti.W1p.value u x) - deriv F (TauCeti.W1p.value u x)|
              ≤ |deriv (Fn n) (TauCeti.W1p.value u x)| + |deriv F (TauCeti.W1p.value u x)| :=
                abs_sub _ _
            _ ≤ K + K := add_le_add h1 h2
            _ = 2 * K := by ring
        · filter_upwards [hnull_grad] with x hx
          by_cases hd : DifferentiableAt ℝ F (TauCeti.W1p.value u x)
          · have hslope : Tendsto (fun n ↦ deriv (Fn n) (TauCeti.W1p.value u x)) atTop
                (𝓝 (deriv F (TauCeti.W1p.value u x))) := by
              have hEq : (fun n ↦ deriv (Fn n) (TauCeti.W1p.value u x)) =
                  fun n ↦ (F (TauCeti.W1p.value u x + ε n) - F (TauCeti.W1p.value u x)) / ε n :=
                funext fun n ↦ (hFn_deriv n _).deriv
              rw [hEq]
              have hlim := hd.hasDerivAt.tendsto_slope_zero_right
              have hε0 : Tendsto ε atTop (𝓝[>] 0) :=
                tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
                  tendsto_one_div_add_atTop_nhds_zero_nat
                  (Eventually.of_forall fun n ↦ hε_pos n)
              simpa [Function.comp_def, div_eq_inv_mul, smul_eq_mul] using hlim.comp hε0
            have hvec : Tendsto (fun n ↦
                deriv (Fn n) (TauCeti.W1p.value u x) • TauCeti.W1p.gradient u x -
                  deriv F (TauCeti.W1p.value u x) • TauCeti.W1p.gradient u x) atTop (𝓝 0) := by
              have h0 := (hslope.smul_const (TauCeti.W1p.gradient u x)).sub
                (tendsto_const_nhds (x := deriv F (TauCeti.W1p.value u x) •
                  TauCeti.W1p.gradient u x))
              simpa only [sub_self] using h0
            simpa using (hvec.norm).pow 2
          · have hzero : TauCeti.W1p.gradient u x = 0 := hx hd
            simp [hzero]
      simp only [integral_zero] at hconv
      refine hconv.congr fun n ↦ integral_congr_ae ?_
      filter_upwards [TauCeti.W1p.gradient_contDiffComp_ae (by norm_num) (hFn_cd n) (hFn_bound n)
        (hFn_zero n) u, hgrad_memLp.coeFn_toLp] with x hx1 hx2
      rw [hx1, hx2]
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq
    simp only [Real.sqrt_zero, Function.comp_def] at hsqrt
    refine hsqrt.congr fun n ↦ ?_
    have hint : ∫ x in (Ω : Set E), ‖TauCeti.W1p.gradient (v n) x - gLp x‖ ^ 2 =
        ‖TauCeti.W1p.gradient (v n) - gLp‖ ^ 2 := by
      have hsub_ae := Lp.coeFn_sub (TauCeti.W1p.gradient (v n)) gLp
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hsub_ae] with x hx
      rw [hx, Pi.sub_apply, real_inner_self_eq_norm_sq]
    rw [hint, Real.sqrt_sq (norm_nonneg _)]
  -- Because `v n` is Cauchy in `DomainH1 Ω` (both value and gradient converge), it converges.
  have hv_cauchy : CauchySeq v := by
    rw [Metric.cauchySeq_iff]
    intro δ hδ
    have hc1 := hval_conv.cauchySeq
    have hc2 := hgrad_conv.cauchySeq
    rw [Metric.cauchySeq_iff] at hc1 hc2
    obtain ⟨N₁, hN₁⟩ := hc1 (δ / 2) (by positivity)
    obtain ⟨N₂, hN₂⟩ := hc2 (δ / 2) (by positivity)
    refine ⟨max N₁ N₂, fun m hm n hn ↦ ?_⟩
    rw [dist_eq_norm]
    calc ‖v m - v n‖ ≤ ‖TauCeti.W1p.value (v m - v n)‖ + ‖TauCeti.W1p.gradient (v m - v n)‖ :=
          TauCeti.W1p.norm_le_norm_value_add_norm_gradient _
      _ = dist (TauCeti.W1p.value (v m)) (TauCeti.W1p.value (v n)) +
            dist (TauCeti.W1p.gradient (v m)) (TauCeti.W1p.gradient (v n)) := by
          rw [map_sub, map_sub, dist_eq_norm, dist_eq_norm]
      _ < δ / 2 + δ / 2 := add_lt_add (hN₁ m (le_of_max_le_left hm) n (le_of_max_le_left hn))
            (hN₂ m (le_of_max_le_right hm) n (le_of_max_le_right hn))
      _ = δ := add_halves δ
  obtain ⟨v₀, hv₀⟩ := cauchySeq_tendsto_of_complete hv_cauchy
  have hv₀_val : TauCeti.W1p.value v₀ = fLp := by
    have hlim : Tendsto (fun n ↦ TauCeti.W1p.value (v n)) atTop (𝓝 (TauCeti.W1p.value v₀)) :=
      (TauCeti.W1p.value.continuous.tendsto v₀).comp hv₀
    exact tendsto_nhds_unique hlim hval_conv
  have hv₀_grad : TauCeti.W1p.gradient v₀ = gLp := by
    have hlim : Tendsto (fun n ↦ TauCeti.W1p.gradient (v n)) atTop
        (𝓝 (TauCeti.W1p.gradient v₀)) :=
      (TauCeti.W1p.gradient.continuous.tendsto v₀).comp hv₀
    exact tendsto_nhds_unique hlim hgrad_conv
  refine ⟨v₀, ?_, ?_, fun hu0 ↦ ?_⟩
  · rw [hv₀_val]; exact hval_memLp.coeFn_toLp
  · rw [hv₀_grad]; exact hgrad_memLp.coeFn_toLp
  · exact (domainH1ZeroSubmodule Ω).isClosed.mem_of_tendsto hv₀
      (Eventually.of_forall fun n ↦
        TauCeti.W1p.contDiffComp_mem_w1p0Submodule (by norm_num) (hFn_cd n) (hFn_bound n)
          (hFn_zero n) hu0)

/-- General Lipschitz postcomposition `F ∘ u` as an element of `DomainH1 Ω` for any
`F : ℝ → ℝ` satisfying `LipschitzWith K F` and `F 0 = 0`. -/
def lipschitzComp {Ω : Opens E} {F : ℝ → ℝ} {K : ℝ≥0}
    (hF : LipschitzWith K F) (hF0 : F 0 = 0) (u : DomainH1 Ω) : DomainH1 Ω :=
  (exists_lipschitzComp hF hF0 u).choose

/-- Value of `lipschitzComp hF hF0 u` agrees a.e. on `Ω` with `F ∘ u`. -/
theorem value_lipschitzComp_ae {Ω : Opens E} {F : ℝ → ℝ} {K : ℝ≥0}
    (hF : LipschitzWith K F) (hF0 : F 0 = 0) (u : DomainH1 Ω) :
    TauCeti.W1p.value (lipschitzComp hF hF0 u) =ᵐ[volume.restrict (Ω : Set E)]
      fun x ↦ F (TauCeti.W1p.value u x) :=
  (exists_lipschitzComp hF hF0 u).choose_spec.1

/-- **Marcus–Mizel chain rule**: weak gradient of `lipschitzComp hF hF0 u` equals
`(deriv F ∘ u) • ∇u` almost everywhere on `Ω`. -/
theorem gradient_lipschitzComp_ae {Ω : Opens E} {F : ℝ → ℝ} {K : ℝ≥0}
    (hF : LipschitzWith K F) (hF0 : F 0 = 0) (u : DomainH1 Ω) :
    TauCeti.W1p.gradient (lipschitzComp hF hF0 u) =ᵐ[volume.restrict (Ω : Set E)]
      fun x ↦ deriv F (TauCeti.W1p.value u x) • TauCeti.W1p.gradient u x :=
  (exists_lipschitzComp hF hF0 u).choose_spec.2.1

/-- Lipschitz postcomposition preserves `H¹₀(Ω)`. -/
theorem lipschitzComp_mem_domainH1Zero {Ω : Opens E} {F : ℝ → ℝ} {K : ℝ≥0}
    (hF : LipschitzWith K F) (hF0 : F 0 = 0) {u : DomainH1 Ω}
    (hu : u ∈ domainH1ZeroSubmodule Ω) :
    lipschitzComp hF hF0 u ∈ domainH1ZeroSubmodule Ω :=
  (exists_lipschitzComp hF hF0 u).choose_spec.2.2 hu

/-- Gradient norm contraction bound `‖∇(F ∘ u)‖_{L²} ≤ K ‖∇u‖_{L²}` for `K`-Lipschitz `F`. -/
theorem norm_gradient_lipschitzComp_le {Ω : Opens E} {F : ℝ → ℝ} {K : ℝ≥0}
    (hF : LipschitzWith K F) (hF0 : F 0 = 0) (u : DomainH1 Ω) :
    ‖TauCeti.W1p.gradient (lipschitzComp hF hF0 u)‖ ≤ K * ‖TauCeti.W1p.gradient u‖ := by
  have hsq : ‖TauCeti.W1p.gradient (lipschitzComp hF hF0 u)‖ ^ 2 ≤
      (K * ‖TauCeti.W1p.gradient u‖) ^ 2 := by
    rw [← TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq, mul_pow,
      ← TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq, ← integral_const_mul]
    have h1 := (Lp.memLp (TauCeti.W1p.gradient (lipschitzComp hF hF0 u))).norm.integrable_sq
    have h2 := ((Lp.memLp (TauCeti.W1p.gradient u)).norm.integrable_sq).const_mul ((K : ℝ) ^ 2)
    refine integral_mono_ae h1 h2 ?_
    filter_upwards [gradient_lipschitzComp_ae hF hF0 u] with x hx
    rw [hx, norm_smul, mul_pow]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_deriv_le_of_lipschitzWith hF _) 2
  nlinarith [norm_nonneg (TauCeti.W1p.gradient (lipschitzComp hF hF0 u)),
    mul_nonneg K.coe_nonneg (norm_nonneg (TauCeti.W1p.gradient u))]

/-- Predicate-level Lipschitz composition: `F ∘ u ∈ H¹(Ω)` with `dirichletEnergyOn` contraction. -/
theorem MemDomainH1.comp_lipschitz {Ω : Opens E} {F : ℝ → ℝ} {K : ℝ≥0}
    (hF : LipschitzWith K F) (hF0 : F 0 = 0) {u : E → ℝ} (hu : MemDomainH1 Ω u) :
    MemDomainH1 Ω (F ∘ u) ∧ dirichletEnergyOn Ω (F ∘ u) ≤ (K : ℝ) ^ 2 * dirichletEnergyOn Ω u := by
  set v := lipschitzComp hF hF0 hu.toDomainH1
  have hvae : TauCeti.W1p.value v =ᵐ[volume.restrict (Ω : Set E)] (F ∘ u) := by
    filter_upwards [value_lipschitzComp_ae hF hF0 hu.toDomainH1,
      hu.value_toDomainH1_ae] with x h1 h2
    dsimp only [v, Function.comp_apply]
    rw [h1, h2]
  have hmem : MemDomainH1 Ω (F ∘ u) := (memDomainH1_iff_exists_domainH1 Ω _).2 ⟨v, hvae⟩
  refine ⟨hmem, ?_⟩
  have heq : hmem.toDomainH1 = v := (hmem.eq_toDomainH1 hvae).symm
  rw [dirichletEnergyOn_eq_norm_gradient_sq hmem, dirichletEnergyOn_eq_norm_gradient_sq hu, heq]
  have hnorm := norm_gradient_lipschitzComp_le hF hF0 hu.toDomainH1
  calc ‖TauCeti.W1p.gradient v‖ ^ 2 ≤ (K * ‖TauCeti.W1p.gradient hu.toDomainH1‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    _ = (K : ℝ) ^ 2 * ‖TauCeti.W1p.gradient hu.toDomainH1‖ ^ 2 := by ring

/-! ### Truncations `u⁺`, `u⁻`, `|u|`, `min u M`, and `clamp` -/

/-- Positive part `u⁺ = max u 0` on `DomainH1 Ω`. -/
def posPart {Ω : Opens E} (u : DomainH1 Ω) : DomainH1 Ω :=
  TauCeti.W1p.posPart (by norm_num) u

/-- Negative part `u⁻ = max (-u) 0` on `DomainH1 Ω`. -/
def negPart {Ω : Opens E} (u : DomainH1 Ω) : DomainH1 Ω :=
  TauCeti.W1p.negPart (by norm_num) u

/-- Absolute value `|u|` on `DomainH1 Ω`. -/
def absPart {Ω : Opens E} (u : DomainH1 Ω) : DomainH1 Ω :=
  TauCeti.W1p.abs (by norm_num) u

/-- Upper truncation `min u M` (`M ≥ 0`) on `DomainH1 Ω`, built via `u - (u - M)⁺`. -/
def truncUpper {Ω : Opens E} {M : ℝ} (hM : 0 ≤ M) (u : DomainH1 Ω) : DomainH1 Ω :=
  u - TauCeti.W1p.posPartAbove (by norm_num) hM u

/-- Two-sided clamp `min (max u a) b` (`a ≤ 0 ≤ b`) on `DomainH1 Ω`. -/
def clamp {Ω : Opens E} {a b : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b) (u : DomainH1 Ω) : DomainH1 Ω :=
  TauCeti.W1p.clamp (by norm_num) ha hb u

theorem posPart_sub_negPart {Ω : Opens E} (u : DomainH1 Ω) :
    posPart u - negPart u = u :=
  TauCeti.W1p.posPart_sub_negPart (by norm_num) u

theorem value_posPart_ae {Ω : Opens E} (u : DomainH1 Ω) :
    TauCeti.W1p.value (posPart u) =ᵐ[volume.restrict (Ω : Set E)]
      fun x ↦ max (TauCeti.W1p.value u x) 0 := by
  simpa only [posPart, ← TauCeti.W1p.posPartAbove_zero, sub_zero] using
    TauCeti.W1p.value_posPartAbove_ae (by norm_num) (le_refl 0) u

theorem gradient_posPart_ae {Ω : Opens E} (u : DomainH1 Ω) :
    TauCeti.W1p.gradient (posPart u) =ᵐ[volume.restrict (Ω : Set E)]
      {x | 0 < TauCeti.W1p.value u x}.indicator (TauCeti.W1p.gradient u) :=
  TauCeti.W1p.gradient_posPart_ae (by norm_num) u

theorem value_negPart_ae {Ω : Opens E} (u : DomainH1 Ω) :
    TauCeti.W1p.value (negPart u) =ᵐ[volume.restrict (Ω : Set E)]
      fun x ↦ max (-TauCeti.W1p.value u x) 0 :=
  TauCeti.W1p.value_negPart_ae (by norm_num) u

theorem gradient_negPart_ae {Ω : Opens E} (u : DomainH1 Ω) :
    TauCeti.W1p.gradient (negPart u) =ᵐ[volume.restrict (Ω : Set E)]
      fun x ↦ -({y | TauCeti.W1p.value u y < 0}.indicator (TauCeti.W1p.gradient u) x) :=
  TauCeti.W1p.gradient_negPart_ae (by norm_num) u

theorem value_truncUpper_ae {Ω : Opens E} {M : ℝ} (hM : 0 ≤ M) (u : DomainH1 Ω) :
    TauCeti.W1p.value (truncUpper hM u) =ᵐ[volume.restrict (Ω : Set E)]
      fun x ↦ min (TauCeti.W1p.value u x) M := by
  rw [truncUpper]
  filter_upwards [TauCeti.W1p.value_sub_ae u (TauCeti.W1p.posPartAbove (by norm_num) hM u),
    TauCeti.W1p.value_posPartAbove_ae (by norm_num) hM u] with x hsub hpos
  rw [hsub, Pi.sub_apply, hpos]
  rcases le_total (TauCeti.W1p.value u x) M with h | h
  · rw [min_eq_left h, max_eq_right (sub_nonpos.2 h), sub_zero]
  · rw [min_eq_right h, max_eq_left (sub_nonneg.2 h)]; ring

theorem gradient_truncUpper_ae {Ω : Opens E} {M : ℝ} (hM : 0 ≤ M) (u : DomainH1 Ω) :
    TauCeti.W1p.gradient (truncUpper hM u) =ᵐ[volume.restrict (Ω : Set E)]
      {x | TauCeti.W1p.value u x < M}.indicator (TauCeti.W1p.gradient u) := by
  have hgsub : TauCeti.W1p.gradient (truncUpper hM u) =ᵐ[volume.restrict (Ω : Set E)]
      fun x ↦ TauCeti.W1p.gradient u x -
        TauCeti.W1p.gradient (TauCeti.W1p.posPartAbove (by norm_num) hM u) x := by
    rw [truncUpper, map_sub]
    exact Lp.coeFn_sub _ _
  filter_upwards [hgsub, TauCeti.W1p.gradient_posPartAbove_ae (by norm_num) hM u,
    TauCeti.W1p.gradient_ae_eq_zero_on_level_set (by norm_num) u M] with x h1 h2 hlev
  rw [h1, h2]
  rcases lt_trichotomy (TauCeti.W1p.value u x) M with hlt | heq | hgt
  · simp [hlt, not_lt.2 hlt.le]
  · simp [heq, hlev heq]
  · simp [hgt, not_lt.2 hgt.le]

theorem posPart_mem_domainH1Zero {Ω : Opens E} {u : DomainH1 Ω}
    (hu : u ∈ domainH1ZeroSubmodule Ω) : posPart u ∈ domainH1ZeroSubmodule Ω :=
  TauCeti.W1p.posPart_mem_w1p0Submodule (by norm_num) hu

theorem negPart_mem_domainH1Zero {Ω : Opens E} {u : DomainH1 Ω}
    (hu : u ∈ domainH1ZeroSubmodule Ω) : negPart u ∈ domainH1ZeroSubmodule Ω :=
  TauCeti.W1p.negPart_mem_w1p0Submodule (by norm_num) hu

theorem absPart_mem_domainH1Zero {Ω : Opens E} {u : DomainH1 Ω}
    (hu : u ∈ domainH1ZeroSubmodule Ω) : absPart u ∈ domainH1ZeroSubmodule Ω :=
  TauCeti.W1p.abs_mem_w1p0Submodule (by norm_num) hu

theorem truncUpper_mem_domainH1Zero {Ω : Opens E} {M : ℝ} (hM : 0 ≤ M) {u : DomainH1 Ω}
    (hu : u ∈ domainH1ZeroSubmodule Ω) : truncUpper hM u ∈ domainH1ZeroSubmodule Ω :=
  (domainH1ZeroSubmodule Ω).sub_mem hu
    (TauCeti.W1p.posPartAbove_mem_w1p0Submodule (by norm_num) hM hu)

theorem clamp_mem_domainH1Zero {Ω : Opens E} {a b : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b)
    {u : DomainH1 Ω} (hu : u ∈ domainH1ZeroSubmodule Ω) :
    clamp ha hb u ∈ domainH1ZeroSubmodule Ω :=
  TauCeti.W1p.clamp_mem_w1p0Submodule (by norm_num) ha hb hu

end Spaces

/-! ### Poincaré Inequality on Bounded Euclidean Domains -/

section Poincare

/-- **Poincaré inequality on a slab-contained domain `Ω ⊆ ℝ^{n+1}`**: if `x i ∈ [a, b]` for all
`x ∈ Ω`, then `‖u‖_{L²(Ω)} ≤ (b - a) ‖∇u‖_{L²(Ω)}` for every `u ∈ H¹₀(Ω)`. -/
theorem norm_value_le_mul_norm_gradient_of_subset_slab {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))} {i : Fin (n + 1)} {a b : ℝ}
    (hΩ : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))), x i ∈ Icc a b)
    (u : DomainH1Zero Ω) :
    ‖TauCeti.W1p.value (u : DomainH1 Ω)‖ ≤ (b - a) * ‖TauCeti.W1p.gradient (u : DomainH1 Ω)‖ :=
  TauCeti.W1p.norm_value_le_mul_norm_gradient_of_subset_slab hΩ u.property

/-- **Poincaré inequality on a ball-contained domain `Ω ⊆ B(c, R) ⊆ ℝ^{n+1}`**:
`‖u‖_{L²(Ω)} ≤ 2R ‖∇u‖_{L²(Ω)}` for every `u ∈ H¹₀(Ω)`. -/
theorem norm_value_le_mul_norm_gradient_of_subset_ball {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))} {c : EuclideanSpace ℝ (Fin (n + 1))} {R : ℝ}
    (hΩ : (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆ Metric.ball c R)
    (u : DomainH1Zero Ω) :
    ‖TauCeti.W1p.value (u : DomainH1 Ω)‖ ≤ 2 * R * ‖TauCeti.W1p.gradient (u : DomainH1 Ω)‖ :=
  TauCeti.W1p.norm_value_le_mul_norm_gradient_of_subset_ball hΩ u.property

/-- **Poincaré inequality on any bounded open domain `Ω ⊆ ℝ^d` (`d ≥ 1`)**: there exists `C > 0`
such that `‖u‖_{L²(Ω)} ≤ C ‖∇u‖_{L²(Ω)}` for every `u ∈ H¹₀(Ω)`. -/
theorem exists_poincare_const_of_isBounded {d : ℕ} [NeZero d]
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : DomainH1Zero Ω,
      ‖TauCeti.W1p.value (u : DomainH1 Ω)‖ ≤ C * ‖TauCeti.W1p.gradient (u : DomainH1 Ω)‖ := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne d)
  obtain ⟨R, hRpos, hball⟩ := hΩ.subset_ball_lt 0 0
  exact ⟨2 * R, by positivity, fun u ↦ norm_value_le_mul_norm_gradient_of_subset_ball hball u⟩

/-- Norm equivalence on `H¹₀(Ω)` induced by a Poincaré constant `C ≥ 0`:
`‖u‖_{H¹}² ≤ (C² + 1) ‖∇u‖_{L²}²`. -/
theorem norm_sq_le_mul_norm_gradient_sq_of_poincare {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
    [(volume : Measure E).IsAddHaarMeasure] {Ω : Opens E} {C : ℝ}
    {u : DomainH1Zero Ω}
    (hP : ‖TauCeti.W1p.value (u : DomainH1 Ω)‖ ≤ C * ‖TauCeti.W1p.gradient (u : DomainH1 Ω)‖) :
    ‖u‖ ^ 2 ≤ (C ^ 2 + 1) * ‖TauCeti.W1p.gradient (u : DomainH1 Ω)‖ ^ 2 := by
  change ‖(u : DomainH1 Ω)‖ ^ 2 ≤ _
  rw [TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq]
  have hsq : ‖TauCeti.W1p.value (u : DomainH1 Ω)‖ ^ 2 ≤
      C ^ 2 * ‖TauCeti.W1p.gradient (u : DomainH1 Ω)‖ ^ 2 := by
    have := pow_le_pow_left₀ (norm_nonneg _) hP 2
    simpa [mul_pow] using this
  linarith

end Poincare

/-! ### Non-Vacuity Witnesses -/

section Witnesses

/-- Every nonempty open domain `Ω` admits a nonzero element `w ∈ H¹₀(Ω)`. -/
theorem exists_nontrivial_domainH1Zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
    [(volume : Measure E).IsAddHaarMeasure] {Ω : Opens E} (hΩ : (Ω : Set E).Nonempty) :
    ∃ w : DomainH1Zero Ω, TauCeti.W1p.value (w : DomainH1 Ω) ≠ 0 :=
  TauCeti.W1p0.exists_value_ne_zero hΩ

/-- Concrete witness: the coordinate projection `x ↦ x 0` belongs to `MemDomainH1` on the unit
ball `B(0, 1) ⊆ ℝ^{n+1}` with strictly positive Dirichlet energy equal to `volume.real B(0, 1)`. -/
theorem memDomainH1_unitBall_witness (n : ℕ) :
    let Ω : Opens (EuclideanSpace ℝ (Fin (n + 1))) := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
    let u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun x ↦ x 0
    MemDomainH1 Ω u ∧
      dirichletEnergyOn Ω u = volume.real (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) ∧
      0 < dirichletEnergyOn Ω u := by
  intro Ω u
  let ℓ : StrongDual ℝ (EuclideanSpace ℝ (Fin (n + 1))) :=
    EuclideanSpace.proj (0 : Fin (n + 1))
  have hΩbdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) :=
    Metric.isBounded_ball
  obtain ⟨w, hwv, hwg⟩ := TauCeti.W1p.exists_value_gradient_ae_eq_continuousLinearMap
    (mu := volume) (Omega := Ω) (p := 2) hΩbdd ℓ
  have hmem : MemDomainH1 Ω u :=
    (memDomainH1_iff_exists_domainH1 Ω u).2 ⟨w, hwv⟩
  have heq : hmem.toDomainH1 = w := (hmem.eq_toDomainH1 hwv).symm
  have hdual_norm : ‖(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (n + 1)))).symm ℓ‖ = 1 := by
    rw [LinearIsometryEquiv.norm_map]
    have hle : ‖ℓ‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
      simpa [ℓ, Real.norm_eq_abs] using PiLp.norm_apply_le x (0 : Fin (n + 1))
    have hge : 1 ≤ ‖ℓ‖ := by
      let e₀ := EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ)
      have he₀ : ‖e₀‖ = 1 := by simp [e₀]
      have h1 : ‖ℓ e₀‖ ≤ ‖ℓ‖ * ‖e₀‖ := ℓ.le_opNorm e₀
      have h2 : ℓ e₀ = 1 := by simp [ℓ, e₀]
      rw [h2, he₀, norm_one, mul_one] at h1
      exact h1
    exact le_antisymm hle hge
  have henergy :
      dirichletEnergyOn Ω u = volume.real (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) := by
    rw [dirichletEnergyOn_eq_norm_gradient_sq hmem, heq,
      ← TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq]
    calc ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))), ‖TauCeti.W1p.gradient w x‖ ^ 2
        = ∫ _x in (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))), (1 : ℝ) := by
          refine integral_congr_ae ?_
          filter_upwards [hwg] with x hx
          rw [hx, hdual_norm, one_pow]
      _ = volume.real (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) := by simp
  refine ⟨hmem, henergy, ?_⟩
  rw [henergy, Measure.real]
  have hpos : 0 < volume (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
    Metric.measure_ball_pos volume 0 zero_lt_one
  have hfin : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) < ⊤ :=
    MeasureTheory.measure_ball_lt_top
  exact ENNReal.toReal_pos hpos.ne' hfin.ne

end Witnesses

end SobolevH1

end
end
