/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NormedSpace.QuasiNormedGroup
public import TauCeti.Analysis.Normed.Interpolation.RealMethod.Basic
public import TauCeti.Analysis.Normed.Interpolation.RealMethod.Contraction
public import TauCeti.Analysis.Normed.Interpolation.RealMethod.Density
public import TauCeti.Analysis.Normed.Interpolation.RealMethod.Lebesgue
public import TauCeti.Analysis.Normed.Interpolation.RealMethod.SecondMean.Basic
public import TauCeti.Analysis.Normed.Interpolation.RealMethod.SecondMean.Bochner
public import TauCeti.Analysis.Normed.Interpolation.RealMethod.SecondMean.ExponentialPartition
public import TauCeti.Analysis.Normed.Interpolation.RealMethod.SecondMean.FiniteSum
public import TauCeti.Analysis.Normed.Interpolation.RealMethod.SecondMean.KMethod
public import TauCeti.Analysis.Normed.Interpolation.RealMethod.SecondMean.Map
public import TauCeti.Analysis.Normed.Interpolation.RealMethod.SecondMean.Matrix
public import TauCeti.Analysis.Normed.Interpolation.RealMethod.SecondMean.PiLp
public import TauCeti.Analysis.Normed.Interpolation.RealMethod.SecondMean.Swap
public import TauCeti.Analysis.Normed.Interpolation.RealMethod.SimpleCore
public import TauCeti.MeasureTheory.Measure.Haar.MultHaar

import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Peetre–Sparr Approximation Scales and Lions–Peetre Real Interpolation for Quasi-Normed Groups

This module develops compatible couples of quasi-normed Abelian groups `(A₀, A₁)` inside an
ambient Abelian group `V`, their approximation `E`-functionals, Peetre `K_∞` and `K_2`
functionals, the Peetre–Sparr approximation scale `ℬ_τ^s(A₀, A₁)`, and its exact Tonelli
duality with the Lions–Peetre real interpolation scale `(A₀, A₁)_{θ, q}` across all secondary
exponents `0 < τ, q ≤ ∞`:

1. **Compatible couples of quasi-normed Abelian groups**: `Interpolation.GroupCouple`, sum and
   intersection subgroups `SumType` and `InterType`, symmetry, diagonal couples, and bridges
   from normed `TauCeti.CompatibleCouple`s together with the sequential separation condition
   `GroupCouple.IsSeparated`.
2. **Approximation `E`-functionals and Peetre `K_∞`, `K_2` functionals**: non-strict and strict
   `E`-functionals on `SumType`, quasi-subadditivity, countable-discontinuity `multHaar`-a.e.
   coincidence, and pointwise equivalence `K_∞ ≤ K_2 ≤ √2 K_∞`.
3. **Approximation and Lions–Peetre scales**: `approxScaleENorm`, `kInfMethodENorm`, and
   `kTwoMethodENorm` with respect to `TauCeti.multHaar`, and the exact Tonelli / layer-cake power
   identity `kInfMethodENorm_rpow_eq_approxScaleENorm` linking `(θ, q)` (`0 < θ < 1`, `0 < q < ∞`)
   and `(s = (1 - θ)/θ, τ = θ q)` (subgroup structure, `q = ∞`, `K_∞`/`K_2` equivalence, and
   reiteration follow in `PaperLib.Analysis.Interpolation.ApproxReiteration`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Interpolation.GroupCouple`, `Interpolation.GroupCouple.IsSeparated`,
  `Interpolation.GroupCouple.SumType`, `Interpolation.GroupCouple.InterType`
* `Interpolation.GroupCouple.eFunctional`, `Interpolation.GroupCouple.eFunctionalStrict`,
  `Interpolation.GroupCouple.kInfFunctional`, `Interpolation.GroupCouple.kTwoFunctional`
* `Interpolation.GroupCouple.approxScaleENorm`, `Interpolation.GroupCouple.kInfMethodENorm`,
  `Interpolation.GroupCouple.kTwoMethodENorm`
* `Interpolation.GroupCouple.kInfMethodENorm_rpow_eq_approxScaleENorm`

## References

* J. Bergh and J. Löfström, *Interpolation Spaces. An Introduction*, Grundlehren 223,
  Springer, 1976, §3.1, §3.11, and §7.1.
* J. Peetre and G. Sparr, *Interpolation of normed Abelian groups*, Ann. Mat. Pura Appl. (4)
  92 (1972), 217–262.
* H. Triebel, *Interpolation Theory, Function Spaces, Differential Operators*, North-Holland,
  1978, §1.3 and §1.10.
* Oleh Lopushansky, *Some exact constants for bilateral approximations in quasi-normed groups*,
  arXiv:2405.09775 (2024) (source licensed under CC BY 4.0).
-/

public noncomputable section

open Filter Function MeasureTheory Set
open scoped ENNReal Topology

namespace Interpolation

/-! ### 1. Compatible couples of quasi-normed Abelian groups -/

/-- A compatible couple of quasi-normed Abelian groups `(A₀, A₁)` injectively embedded via
additive homomorphisms into an ambient Abelian group `V`, with quasi-triangle moduli `K₀` and
`K₁`. -/
structure GroupCouple (A₀ A₁ V : Type*) [AddCommGroup A₀] [Norm A₀]
    [AddCommGroup A₁] [Norm A₁] [AddCommGroup V] where
  /-- Additive embedding of `A₀` into `V`. -/
  embed₀ : A₀ →+ V
  /-- Additive embedding of `A₁` into `V`. -/
  embed₁ : A₁ →+ V
  /-- Injectivity of `embed₀`. -/
  embed₀_injective : Function.Injective embed₀
  /-- Injectivity of `embed₁`. -/
  embed₁_injective : Function.Injective embed₁
  /-- Quasi-triangle modulus of `A₀`. -/
  K₀ : ℝ
  /-- Quasi-triangle modulus of `A₁`. -/
  K₁ : ℝ
  /-- Group quasi-norm structure on `A₀`. -/
  quasi₀ : NormedSpace.IsQuasiNormedGroup A₀ K₀
  /-- Group quasi-norm structure on `A₁`. -/
  quasi₁ : NormedSpace.IsQuasiNormedGroup A₁ K₁

namespace GroupCouple

section Basic

variable {A₀ A₁ V : Type*} [AddCommGroup A₀] [Norm A₀] [AddCommGroup A₁] [Norm A₁]
  [AddCommGroup V] (C : GroupCouple A₀ A₁ V)

theorem one_le_K₀ : 1 ≤ C.K₀ := C.quasi₀.one_le

theorem K₀_pos : 0 < C.K₀ := C.quasi₀.pos

theorem one_le_K₁ : 1 ≤ C.K₁ := C.quasi₁.one_le

theorem K₁_pos : 0 < C.K₁ := C.quasi₁.pos

/-- The swapped couple `(A₁, A₀)` in the same ambient Abelian group `V`. -/
def symm : GroupCouple A₁ A₀ V where
  embed₀ := C.embed₁
  embed₁ := C.embed₀
  embed₀_injective := C.embed₁_injective
  embed₁_injective := C.embed₀_injective
  K₀ := C.K₁
  K₁ := C.K₀
  quasi₀ := C.quasi₁
  quasi₁ := C.quasi₀

/-- The diagonal / reflexive couple `(A, A)` inside `A` for any quasi-normed Abelian group. -/
def refl (A : Type*) [AddCommGroup A] [Norm A] {K : ℝ}
    (hA : NormedSpace.IsQuasiNormedGroup A K) : GroupCouple A A A where
  embed₀ := AddMonoidHom.id A
  embed₁ := AddMonoidHom.id A
  embed₀_injective := injective_id
  embed₁_injective := injective_id
  K₀ := K
  K₁ := K
  quasi₀ := hA
  quasi₁ := hA

/-- Bridge converting any normed `TauCeti.CompatibleCouple 𝕜 X₀ X₁ V` into a `GroupCouple` with
moduli `K₀ = 1` and `K₁ = 1`. -/
def ofCompatibleCouple {𝕜 X₀ X₁ W : Type*} [NormedField 𝕜]
    [NormedAddCommGroup X₀] [NormedSpace 𝕜 X₀]
    [NormedAddCommGroup X₁] [NormedSpace 𝕜 X₁]
    [AddCommGroup W] [Module 𝕜 W] [TopologicalSpace W]
    (D : TauCeti.CompatibleCouple 𝕜 X₀ X₁ W) : GroupCouple X₀ X₁ W where
  embed₀ := D.embed₀.toLinearMap.toAddMonoidHom
  embed₁ := D.embed₁.toLinearMap.toAddMonoidHom
  embed₀_injective := D.embed₀_injective
  embed₁_injective := D.embed₁_injective
  K₀ := 1
  K₁ := 1
  quasi₀ := NormedSpace.IsQuasiNormedGroup.ofNormedAddCommGroup X₀
  quasi₁ := NormedSpace.IsQuasiNormedGroup.ofNormedAddCommGroup X₁

/-- Sequential separation of the couple `(A₀, A₁)` in `V`: if `embed₀ (a₀ n) + embed₁ (a₁ n) = v`
for all `n` and `‖a₀ n‖ → 0`, `‖a₁ n‖ → 0`, then `v = 0`. -/
def IsSeparated : Prop :=
  ∀ (a₀ : ℕ → A₀) (a₁ : ℕ → A₁) (v : V),
    (∀ n, C.embed₀ (a₀ n) + C.embed₁ (a₁ n) = v) →
    Tendsto (fun n ↦ ‖a₀ n‖) atTop (𝓝 0) →
    Tendsto (fun n ↦ ‖a₁ n‖) atTop (𝓝 0) → v = 0

theorem isSeparated_def :
    C.IsSeparated =
      (∀ (a₀ : ℕ → A₀) (a₁ : ℕ → A₁) (v : V),
        (∀ n, C.embed₀ (a₀ n) + C.embed₁ (a₁ n) = v) →
        Tendsto (fun n ↦ ‖a₀ n‖) atTop (𝓝 0) →
        Tendsto (fun n ↦ ‖a₁ n‖) atTop (𝓝 0) → v = 0) := by
  rfl

@[simp, grind =]
theorem isSeparated_iff :
    C.IsSeparated ↔
      ∀ (a₀ : ℕ → A₀) (a₁ : ℕ → A₁) (v : V),
        (∀ n, C.embed₀ (a₀ n) + C.embed₁ (a₁ n) = v) →
        Tendsto (fun n ↦ ‖a₀ n‖) atTop (𝓝 0) →
        Tendsto (fun n ↦ ‖a₁ n‖) atTop (𝓝 0) → v = 0 := by
  rfl

/-- Any couple whose embeddings send norm-null sequences to `0` in a Hausdorff topological
group with continuous addition is separated. -/
theorem IsSeparated.of_t2_tendsto [TopologicalSpace V] [T2Space V] [ContinuousAdd V]
    (h₀ : ∀ a₀ : ℕ → A₀, Tendsto (fun n ↦ ‖a₀ n‖) atTop (𝓝 0) →
      Tendsto (fun n ↦ C.embed₀ (a₀ n)) atTop (𝓝 0))
    (h₁ : ∀ a₁ : ℕ → A₁, Tendsto (fun n ↦ ‖a₁ n‖) atTop (𝓝 0) →
      Tendsto (fun n ↦ C.embed₁ (a₁ n)) atTop (𝓝 0)) :
    C.IsSeparated := by
  intro a₀ a₁ v hv ht₀ ht₁
  have hsum : Tendsto (fun n ↦ C.embed₀ (a₀ n) + C.embed₁ (a₁ n)) atTop (𝓝 0) := by
    simpa only [add_zero] using (h₀ a₀ ht₀).add (h₁ a₁ ht₁)
  have hconst : Tendsto (fun _ : ℕ ↦ v) atTop (𝓝 0) := by simpa only [hv] using hsum
  exact tendsto_nhds_unique tendsto_const_nhds hconst

/-- Every `TauCeti.CompatibleCouple` in a Hausdorff ambient space with continuous addition is
separated. -/
theorem isSeparated_ofCompatibleCouple {𝕜 X₀ X₁ W : Type*} [NormedField 𝕜]
    [NormedAddCommGroup X₀] [NormedSpace 𝕜 X₀]
    [NormedAddCommGroup X₁] [NormedSpace 𝕜 X₁]
    [AddCommGroup W] [Module 𝕜 W] [TopologicalSpace W] [T2Space W] [ContinuousAdd W]
    (D : TauCeti.CompatibleCouple 𝕜 X₀ X₁ W) :
    (ofCompatibleCouple D).IsSeparated := by
  refine IsSeparated.of_t2_tendsto (ofCompatibleCouple D) (fun a₀ ht₀ ↦ ?_) (fun a₁ ht₁ ↦ ?_)
  · have h := (D.embed₀.continuous.tendsto 0).comp (tendsto_zero_iff_norm_tendsto_zero.mpr ht₀)
    rwa [map_zero] at h
  · have h := (D.embed₁.continuous.tendsto 0).comp (tendsto_zero_iff_norm_tendsto_zero.mpr ht₁)
    rwa [map_zero] at h

/-- Every reflexive group couple `(A, A)` is separated without any ambient topology. -/
theorem isSeparated_refl (A : Type*) [AddCommGroup A] [Norm A] {K : ℝ}
    (hA : NormedSpace.IsQuasiNormedGroup A K) : (refl A hA).IsSeparated := by
  intro a₀ a₁ v hv ht₀ ht₁
  have hle : ∀ n, ‖v‖ ≤ K * (‖a₀ n‖ + ‖a₁ n‖) := fun n ↦ by
    have hn : a₀ n + a₁ n = v := hv n
    exact hn ▸ hA.norm_add_le (a₀ n) (a₁ n)
  have htend : Tendsto (fun n ↦ K * (‖a₀ n‖ + ‖a₁ n‖)) atTop (𝓝 0) := by
    simpa using (ht₀.add ht₁).const_mul K
  have hv0 : ‖v‖ = 0 :=
    le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds htend hle) (hA.norm_nonneg v)
  exact (hA.norm_eq_zero v).mp hv0

/-- The sum subgroup `embed₀(A₀) + embed₁(A₁) ≤ V`. -/
def sumSubgroup : AddSubgroup V := C.embed₀.range ⊔ C.embed₁.range

theorem sumSubgroup_def : C.sumSubgroup = C.embed₀.range ⊔ C.embed₁.range := by rfl

@[simp, grind =]
theorem mem_sumSubgroup_iff {v : V} :
    v ∈ C.sumSubgroup ↔ ∃ (a₀ : A₀) (a₁ : A₁), C.embed₀ a₀ + C.embed₁ a₁ = v := by
  rw [sumSubgroup_def, AddSubgroup.mem_sup]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨a₀, rfl⟩, _, ⟨a₁, rfl⟩, h⟩
    exact ⟨a₀, a₁, h⟩
  · rintro ⟨a₀, a₁, rfl⟩
    exact ⟨C.embed₀ a₀, ⟨a₀, rfl⟩, C.embed₁ a₁, ⟨a₁, rfl⟩, rfl⟩

/-- The sum group `A₀ + A₁` realized as the subgroup `C.sumSubgroup` of `V`. -/
abbrev SumType : Type _ := ↥C.sumSubgroup

/-- Canonical additive inclusion `A₀ →+ C.SumType`. -/
def fstToSum : A₀ →+ C.SumType where
  toFun a₀ := ⟨C.embed₀ a₀, C.mem_sumSubgroup_iff.mpr ⟨a₀, 0, by simp⟩⟩
  map_zero' := Subtype.ext (map_zero C.embed₀)
  map_add' x y := Subtype.ext (map_add C.embed₀ x y)

/-- Canonical additive inclusion `A₁ →+ C.SumType`. -/
def sndToSum : A₁ →+ C.SumType where
  toFun a₁ := ⟨C.embed₁ a₁, C.mem_sumSubgroup_iff.mpr ⟨0, a₁, by simp⟩⟩
  map_zero' := Subtype.ext (map_zero C.embed₁)
  map_add' x y := Subtype.ext (map_add C.embed₁ x y)

@[simp, grind =]
theorem coe_fstToSum (a₀ : A₀) : (C.fstToSum a₀ : V) = C.embed₀ a₀ := by rfl

@[simp, grind =]
theorem coe_sndToSum (a₁ : A₁) : (C.sndToSum a₁ : V) = C.embed₁ a₁ := by rfl

theorem fstToSum_injective : Function.Injective C.fstToSum := fun _ _ h ↦
  C.embed₀_injective (congrArg Subtype.val h)

theorem sndToSum_injective : Function.Injective C.sndToSum := fun _ _ h ↦
  C.embed₁_injective (congrArg Subtype.val h)

theorem exists_eq_fstToSum_add_sndToSum (u : C.SumType) :
    ∃ (a₀ : A₀) (a₁ : A₁), C.fstToSum a₀ + C.sndToSum a₁ = u := by
  obtain ⟨a₀, a₁, h⟩ := C.mem_sumSubgroup_iff.mp u.property
  exact ⟨a₀, a₁, Subtype.ext h⟩

/-- The intersection subgroup `{(a₀, a₁) ∈ A₀ × A₁ | embed₀ a₀ = embed₁ a₁}`. -/
def interSubgroup : AddSubgroup (A₀ × A₁) where
  carrier := {p : A₀ × A₁ | C.embed₀ p.1 = C.embed₁ p.2}
  zero_mem' := by simp
  add_mem' {p q} hp hq := by
    change C.embed₀ (p.1 + q.1) = C.embed₁ (p.2 + q.2)
    rw [map_add, map_add, hp, hq]
  neg_mem' {p} hp := by
    change C.embed₀ (-p.1) = C.embed₁ (-p.2)
    rw [map_neg, map_neg, hp]

@[simp, grind =]
theorem mem_interSubgroup_iff {p : A₀ × A₁} :
    p ∈ C.interSubgroup ↔ C.embed₀ p.1 = C.embed₁ p.2 := by rfl

/-- The intersection group `A₀ ∩ A₁` realized as `↥C.interSubgroup`. -/
abbrev InterType : Type _ := ↥C.interSubgroup

/-- First projection `C.InterType →+ A₀`. -/
def interFst : C.InterType →+ A₀ :=
  (AddMonoidHom.fst A₀ A₁).comp C.interSubgroup.subtype

/-- Second projection `C.InterType →+ A₁`. -/
def interSnd : C.InterType →+ A₁ :=
  (AddMonoidHom.snd A₀ A₁).comp C.interSubgroup.subtype

@[simp, grind =]
theorem interFst_apply (x : C.InterType) : C.interFst x = x.val.1 := by rfl

@[simp, grind =]
theorem interSnd_apply (x : C.InterType) : C.interSnd x = x.val.2 := by rfl

theorem embed₀_interFst (x : C.InterType) :
    C.embed₀ (C.interFst x) = C.embed₁ (C.interSnd x) := x.property

theorem fstToSum_interFst (x : C.InterType) :
    C.fstToSum (C.interFst x) = C.sndToSum (C.interSnd x) :=
  Subtype.ext (C.embed₀_interFst x)

/-- Canonical inclusion `C.InterType →+ C.SumType` of the intersection into the sum. -/
def interToSum : C.InterType →+ C.SumType := C.fstToSum.comp C.interFst

theorem interToSum_def : C.interToSum = C.fstToSum.comp C.interFst := by rfl

@[simp, grind =]
theorem interToSum_apply (x : C.InterType) : C.interToSum x = C.fstToSum (C.interFst x) := by rfl

theorem interToSum_eq_sndToSum (x : C.InterType) :
    C.interToSum x = C.sndToSum (C.interSnd x) :=
  C.fstToSum_interFst x

theorem coe_interToSum (x : C.InterType) :
    (C.interToSum x : V) = C.embed₀ (C.interFst x) := by rfl

end Basic

/-! ### 2. Approximation `E`-functionals and Peetre `K_∞`, `K_2` functionals -/

section Functionals

variable {A₀ A₁ V : Type*} [AddCommGroup A₀] [Norm A₀] [AddCommGroup A₁] [Norm A₁]
  [AddCommGroup V] (C : GroupCouple A₀ A₁ V)

/-- Non-strict approximation `E`-functional
`E(t, u) = inf { ‖a₁‖₁ : a₀ + a₁ = u, ‖a₀‖₀ ≤ t }` in `ℝ≥0∞`. -/
def eFunctional (t : ℝ) (u : C.SumType) : ℝ≥0∞ :=
  ⨅ (a₀ : A₀) (a₁ : A₁) (_ : C.fstToSum a₀ + C.sndToSum a₁ = u) (_ : ‖a₀‖ ≤ t),
    ENNReal.ofReal ‖a₁‖

theorem eFunctional_def (t : ℝ) (u : C.SumType) :
    C.eFunctional t u =
      ⨅ (a₀ : A₀) (a₁ : A₁) (_ : C.fstToSum a₀ + C.sndToSum a₁ = u) (_ : ‖a₀‖ ≤ t),
        ENNReal.ofReal ‖a₁‖ := by rfl

/-- Strict approximation `E`-functional
`E_<(t, u) = inf { ‖a₁‖₁ : a₀ + a₁ = u, ‖a₀‖₀ < t }` in `ℝ≥0∞`. -/
def eFunctionalStrict (t : ℝ) (u : C.SumType) : ℝ≥0∞ :=
  ⨅ (a₀ : A₀) (a₁ : A₁) (_ : C.fstToSum a₀ + C.sndToSum a₁ = u) (_ : ‖a₀‖ < t),
    ENNReal.ofReal ‖a₁‖

theorem eFunctionalStrict_def (t : ℝ) (u : C.SumType) :
    C.eFunctionalStrict t u =
      ⨅ (a₀ : A₀) (a₁ : A₁) (_ : C.fstToSum a₀ + C.sndToSum a₁ = u) (_ : ‖a₀‖ < t),
        ENNReal.ofReal ‖a₁‖ := by rfl

theorem eFunctional_le_of_decomp {t : ℝ} {u : C.SumType} {a₀ : A₀} {a₁ : A₁}
    (hu : C.fstToSum a₀ + C.sndToSum a₁ = u) (ha₀ : ‖a₀‖ ≤ t) :
    C.eFunctional t u ≤ ENNReal.ofReal ‖a₁‖ :=
  iInf_le_of_le a₀ (iInf_le_of_le a₁ (iInf_le_of_le hu (iInf_le _ ha₀)))

theorem eFunctionalStrict_le_of_decomp {t : ℝ} {u : C.SumType} {a₀ : A₀} {a₁ : A₁}
    (hu : C.fstToSum a₀ + C.sndToSum a₁ = u) (ha₀ : ‖a₀‖ < t) :
    C.eFunctionalStrict t u ≤ ENNReal.ofReal ‖a₁‖ :=
  iInf_le_of_le a₀ (iInf_le_of_le a₁ (iInf_le_of_le hu (iInf_le _ ha₀)))

theorem eFunctional_zero {t : ℝ} (ht : 0 ≤ t) : C.eFunctional t 0 = 0 := by
  rw [← nonpos_iff_eq_zero]
  simpa [C.quasi₁.norm_zero] using
    C.eFunctional_le_of_decomp (a₀ := 0) (a₁ := 0) (by simp) (by simpa [C.quasi₀.norm_zero])

theorem eFunctionalStrict_zero {t : ℝ} (ht : 0 < t) : C.eFunctionalStrict t 0 = 0 := by
  rw [← nonpos_iff_eq_zero]
  simpa [C.quasi₁.norm_zero] using C.eFunctionalStrict_le_of_decomp (a₀ := 0) (a₁ := 0)
    (by simp) (by simpa [C.quasi₀.norm_zero])

@[simp]
theorem eFunctional_neg (t : ℝ) (u : C.SumType) :
    C.eFunctional t (-u) = C.eFunctional t u := by
  have hle : ∀ w : C.SumType, C.eFunctional t (-w) ≤ C.eFunctional t w := fun w ↦
    le_iInf fun a₀ ↦ le_iInf fun a₁ ↦ le_iInf fun hw ↦ le_iInf fun ha₀ ↦ by
      have hw' : C.fstToSum (-a₀) + C.sndToSum (-a₁) = -w := by rw [map_neg, map_neg, ← neg_add, hw]
      simpa only [C.quasi₁.norm_neg] using C.eFunctional_le_of_decomp hw'
        (by simpa only [C.quasi₀.norm_neg] using ha₀)
  exact le_antisymm (hle u) (by simpa only [neg_neg] using hle (-u))

@[simp]
theorem eFunctionalStrict_neg (t : ℝ) (u : C.SumType) :
    C.eFunctionalStrict t (-u) = C.eFunctionalStrict t u := by
  have hle : ∀ w : C.SumType, C.eFunctionalStrict t (-w) ≤ C.eFunctionalStrict t w := fun w ↦
    le_iInf fun a₀ ↦ le_iInf fun a₁ ↦ le_iInf fun hw ↦ le_iInf fun ha₀ ↦ by
      have hw' : C.fstToSum (-a₀) + C.sndToSum (-a₁) = -w := by rw [map_neg, map_neg, ← neg_add, hw]
      simpa only [C.quasi₁.norm_neg] using C.eFunctionalStrict_le_of_decomp hw'
        (by simpa only [C.quasi₀.norm_neg] using ha₀)
  exact le_antisymm (hle u) (by simpa only [neg_neg] using hle (-u))

theorem antitone_eFunctional (u : C.SumType) : Antitone (fun t : ℝ ↦ C.eFunctional t u) :=
  fun _ _ ht ↦ le_iInf fun _ ↦ le_iInf fun _ ↦ le_iInf fun hu ↦ le_iInf fun ha₀ ↦
    C.eFunctional_le_of_decomp hu (ha₀.trans ht)

theorem antitoneOn_eFunctional (u : C.SumType) :
    AntitoneOn (fun t : ℝ ↦ C.eFunctional t u) (Ioi 0) :=
  (C.antitone_eFunctional u).antitoneOn (Ioi 0)

theorem antitone_eFunctionalStrict (u : C.SumType) :
    Antitone (fun t : ℝ ↦ C.eFunctionalStrict t u) :=
  fun _ _ ht ↦ le_iInf fun _ ↦ le_iInf fun _ ↦ le_iInf fun hu ↦ le_iInf fun ha₀ ↦
    C.eFunctionalStrict_le_of_decomp hu (ha₀.trans_le ht)

theorem measurable_eFunctional (u : C.SumType) : Measurable (fun t : ℝ ↦ C.eFunctional t u) :=
  (C.antitone_eFunctional u).measurable

theorem measurable_eFunctionalStrict (u : C.SumType) :
    Measurable (fun t : ℝ ↦ C.eFunctionalStrict t u) :=
  (C.antitone_eFunctionalStrict u).measurable

theorem eFunctional_le_eFunctionalStrict (t : ℝ) (u : C.SumType) :
    C.eFunctional t u ≤ C.eFunctionalStrict t u :=
  le_iInf fun _ ↦ le_iInf fun _ ↦ le_iInf fun hu ↦ le_iInf fun ha₀ ↦
    C.eFunctional_le_of_decomp hu ha₀.le

theorem eFunctionalStrict_le_eFunctional_of_lt {t₁ t₂ : ℝ} (hlt : t₁ < t₂) (u : C.SumType) :
    C.eFunctionalStrict t₂ u ≤ C.eFunctional t₁ u :=
  le_iInf fun _ ↦ le_iInf fun _ ↦ le_iInf fun hu ↦ le_iInf fun ha₀ ↦
    C.eFunctionalStrict_le_of_decomp hu (ha₀.trans_lt hlt)

/-- Quasi-subadditivity of the `E`-functional across `(A₀, K₀)` and `(A₁, K₁)`. -/
theorem eFunctional_add_le (t₁ t₂ : ℝ) (u v : C.SumType) :
    C.eFunctional (C.K₀ * (t₁ + t₂)) (u + v) ≤
      ENNReal.ofReal C.K₁ * (C.eFunctional t₁ u + C.eFunctional t₂ v) := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε htop ↦ ?_
  have hK0 : ENNReal.ofReal C.K₁ ≠ 0 := (ENNReal.ofReal_pos.mpr C.K₁_pos).ne'
  have hsum_top : C.eFunctional t₁ u + C.eFunctional t₂ v ≠ ∞ := fun h ↦
    htop.ne (by rw [h, ENNReal.mul_top hK0])
  have hu : C.eFunctional t₁ u ≠ ∞ := fun h ↦ hsum_top (by simp [h])
  have hv : C.eFunctional t₂ v ≠ ∞ := fun h ↦ hsum_top (by simp [h])
  have hε2 : (0 : ℝ≥0∞) < (ε : ℝ≥0∞) / (2 * ENNReal.ofReal C.K₁) :=
    ENNReal.div_pos (ENNReal.coe_pos.mpr hε).ne' (by finiteness)
  have hu' := ENNReal.lt_add_right hu hε2.ne'
  have hv' := ENNReal.lt_add_right hv hε2.ne'
  simp only [eFunctional_def, iInf_lt_iff] at hu' hv'
  obtain ⟨a₀, a₁, ha, ha₀, ha₁⟩ := hu'
  obtain ⟨b₀, b₁, hb, hb₀, hb₁⟩ := hv'
  have hab : C.fstToSum (a₀ + b₀) + C.sndToSum (a₁ + b₁) = u + v := by
    rw [map_add, map_add, add_add_add_comm, ha, hb]
  have hab₀ : ‖a₀ + b₀‖ ≤ C.K₀ * (t₁ + t₂) :=
    (C.quasi₀.norm_add_le a₀ b₀).trans (mul_le_mul_of_nonneg_left (add_le_add ha₀ hb₀) C.K₀_pos.le)
  have hab₁ : ENNReal.ofReal ‖a₁ + b₁‖ ≤
      ENNReal.ofReal C.K₁ * (ENNReal.ofReal ‖a₁‖ + ENNReal.ofReal ‖b₁‖) := by
    rw [← ENNReal.ofReal_add (C.quasi₁.norm_nonneg a₁) (C.quasi₁.norm_nonneg b₁),
      ← ENNReal.ofReal_mul C.K₁_pos.le]
    exact ENNReal.ofReal_le_ofReal (C.quasi₁.norm_add_le a₁ b₁)
  have hcancel : ENNReal.ofReal C.K₁ *
      ((ε : ℝ≥0∞) / (2 * ENNReal.ofReal C.K₁) + (ε : ℝ≥0∞) / (2 * ENNReal.ofReal C.K₁)) = ε := by
    calc ENNReal.ofReal C.K₁ *
          ((ε : ℝ≥0∞) / (2 * ENNReal.ofReal C.K₁) + (ε : ℝ≥0∞) / (2 * ENNReal.ofReal C.K₁))
        = (2 * ENNReal.ofReal C.K₁) * ((ε : ℝ≥0∞) / (2 * ENNReal.ofReal C.K₁)) := by ring
      _ = ε := ENNReal.mul_div_cancel (by positivity) (by finiteness)
  have ha₁_le : ENNReal.ofReal ‖a₁‖ ≤ C.eFunctional t₁ u + (ε : ℝ≥0∞) / (2 * ENNReal.ofReal C.K₁) :=
    ha₁.le
  have hb₁_le : ENNReal.ofReal ‖b₁‖ ≤ C.eFunctional t₂ v + (ε : ℝ≥0∞) / (2 * ENNReal.ofReal C.K₁) :=
    hb₁.le
  calc C.eFunctional (C.K₀ * (t₁ + t₂)) (u + v)
      ≤ ENNReal.ofReal ‖a₁ + b₁‖ := C.eFunctional_le_of_decomp hab hab₀
    _ ≤ ENNReal.ofReal C.K₁ * (ENNReal.ofReal ‖a₁‖ + ENNReal.ofReal ‖b₁‖) := hab₁
    _ ≤ ENNReal.ofReal C.K₁ *
          ((C.eFunctional t₁ u + (ε : ℝ≥0∞) / (2 * ENNReal.ofReal C.K₁)) +
           (C.eFunctional t₂ v + (ε : ℝ≥0∞) / (2 * ENNReal.ofReal C.K₁))) :=
        by gcongr
    _ = ENNReal.ofReal C.K₁ * (C.eFunctional t₁ u + C.eFunctional t₂ v) + ε := by
        rw [add_add_add_comm, mul_add, hcancel]

/-- Rescaled quasi-subadditivity of `eFunctional` at parameter `t`. -/
theorem eFunctional_add_le_div (t : ℝ) (u v : C.SumType) :
    C.eFunctional t (u + v) ≤
      ENNReal.ofReal C.K₁ *
        (C.eFunctional (t / (2 * C.K₀)) u + C.eFunctional (t / (2 * C.K₀)) v) := by
  have ht : C.K₀ * (t / (2 * C.K₀) + t / (2 * C.K₀)) = t := by
    have hK : C.K₀ ≠ 0 := C.K₀_pos.ne'
    field_simp [hK]; ring
  simpa only [ht] using C.eFunctional_add_le (t / (2 * C.K₀)) (t / (2 * C.K₀)) u v

theorem eFunctional_interToSum_le {t : ℝ} (ht : 0 ≤ t) (x : C.InterType) :
    C.eFunctional t (C.interToSum x) ≤ ENNReal.ofReal ‖C.interSnd x‖ :=
  C.eFunctional_le_of_decomp (a₀ := 0) (a₁ := C.interSnd x)
    (by simp [C.interToSum_eq_sndToSum x]) (by simpa [C.quasi₀.norm_zero] using ht)

theorem eFunctional_interToSum_eq_zero {t : ℝ} (x : C.InterType) (hx : ‖C.interFst x‖ ≤ t) :
    C.eFunctional t (C.interToSum x) = 0 := by
  rw [← nonpos_iff_eq_zero]
  simpa [C.quasi₁.norm_zero] using
    C.eFunctional_le_of_decomp (a₀ := C.interFst x) (a₁ := 0) (by simp) hx

private def ennrealSquash (x : ℝ≥0∞) : ℝ :=
  if x = ∞ then 1 else x.toReal / (1 + x.toReal)

private lemma ennrealSquash_strictMono : StrictMono ennrealSquash := by
  intro x y hxy
  unfold ennrealSquash
  split_ifs with hx hy hy
  · exact (not_top_lt (hx ▸ hxy)).elim
  · exact (not_top_lt (hx ▸ hxy)).elim
  · have hx0 : 0 ≤ x.toReal := ENNReal.toReal_nonneg
    exact (div_lt_one (by linarith)).mpr (by linarith)
  · have hx0 : 0 ≤ x.toReal := ENNReal.toReal_nonneg
    have hy0 : 0 ≤ y.toReal := ENNReal.toReal_nonneg
    have hlt : x.toReal < y.toReal := (ENNReal.toReal_lt_toReal hx hy).mpr hxy
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]
    nlinarith

/-- The set of parameters `t : ℝ` where `eFunctional t u ≠ eFunctionalStrict t u` is countable. -/
theorem countable_ne_eFunctionalStrict (u : C.SumType) :
    {t : ℝ | C.eFunctional t u ≠ C.eFunctionalStrict t u}.Countable := by
  classical
  let S : Set ℝ := {t : ℝ | C.eFunctional t u ≠ C.eFunctionalStrict t u}
  have hlt : ∀ t : S, ennrealSquash (C.eFunctional t.val u) <
      ennrealSquash (C.eFunctionalStrict t.val u) := fun ⟨t, ht⟩ ↦
    ennrealSquash_strictMono (lt_of_le_of_ne (C.eFunctional_le_eFunctionalStrict t u) ht)
  let q : S → ℚ := fun t ↦ (exists_rat_btwn (hlt t)).choose
  have hq : ∀ t : S, ennrealSquash (C.eFunctional t.val u) < (q t : ℝ) ∧
      (q t : ℝ) < ennrealSquash (C.eFunctionalStrict t.val u) :=
    fun t ↦ (exists_rat_btwn (hlt t)).choose_spec
  have hinj : Function.Injective q := by
    intro ⟨t₁, ht₁⟩ ⟨t₂, ht₂⟩ heq
    apply Subtype.ext
    rcases lt_trichotomy t₁ t₂ with h12 | rfl | h21
    · have hmid :=
        ennrealSquash_strictMono.monotone (C.eFunctionalStrict_le_eFunctional_of_lt h12 u)
      have h1 := (hq ⟨t₁, ht₁⟩).1; have h2 := (hq ⟨t₂, ht₂⟩).2
      rw [heq] at h1; linarith
    · rfl
    · have hmid :=
        ennrealSquash_strictMono.monotone (C.eFunctionalStrict_le_eFunctional_of_lt h21 u)
      have h1 := (hq ⟨t₂, ht₂⟩).1; have h2 := (hq ⟨t₁, ht₁⟩).2
      rw [heq] at h2; linarith
  exact Set.countable_coe_iff.mp hinj.countable

/-- `eFunctional` and `eFunctionalStrict` agree almost everywhere with respect to Lebesgue
measure on `ℝ`. -/
theorem eFunctional_eq_eFunctionalStrict_ae_volume (u : C.SumType) :
    (fun t : ℝ ↦ C.eFunctional t u) =ᵐ[volume] (fun t : ℝ ↦ C.eFunctionalStrict t u) := by
  rw [Filter.EventuallyEq, ae_iff]
  exact (C.countable_ne_eFunctionalStrict u).measure_zero volume

/-- `eFunctional` and `eFunctionalStrict` agree almost everywhere with respect to
`TauCeti.multHaar`. -/
theorem eFunctional_eq_eFunctionalStrict_ae_multHaar (u : C.SumType) :
    (fun t : ℝ ↦ C.eFunctional t u) =ᵐ[TauCeti.multHaar]
      (fun t : ℝ ↦ C.eFunctionalStrict t u) := by
  rw [Filter.EventuallyEq, ae_iff, TauCeti.multHaar_def]
  exact ((withDensity_absolutelyContinuous _ _).trans
    (Measure.absolutelyContinuous_of_le Measure.restrict_le_self))
    ((C.countable_ne_eFunctionalStrict u).measure_zero volume)

/-- Weighted suprema of `eFunctional` and `eFunctionalStrict` coincide on `(0, ∞)` for `0 < s`. -/
theorem iSup_rpow_mul_eFunctionalStrict_eq {s : ℝ} (hs : 0 < s) (u : C.SumType) :
    (⨆ t ∈ Ioi (0 : ℝ), ENNReal.ofReal (t ^ s) * C.eFunctionalStrict t u) =
      ⨆ t ∈ Ioi (0 : ℝ), ENNReal.ofReal (t ^ s) * C.eFunctional t u := by
  refine le_antisymm ?_
    (iSup₂_mono fun t _ ↦ by gcongr; exact C.eFunctional_le_eFunctionalStrict t u)
  set M := ⨆ t ∈ Ioi (0 : ℝ), ENNReal.ofReal (t ^ s) * C.eFunctional t u
  refine iSup₂_le fun t (ht : 0 < t) ↦ ?_
  have hbound : ∀ r : ℝ, 0 < r → r < 1 →
      ENNReal.ofReal (r ^ s) * (ENNReal.ofReal (t ^ s) * C.eFunctionalStrict t u) ≤ M := by
    intro r hr0 hr1
    have hrt : 0 < r * t := mul_pos hr0 ht
    have hlt : r * t < t := mul_lt_of_lt_one_left ht hr1
    calc ENNReal.ofReal (r ^ s) * (ENNReal.ofReal (t ^ s) * C.eFunctionalStrict t u)
        = ENNReal.ofReal ((r * t) ^ s) * C.eFunctionalStrict t u := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hr0.le s),
            ← Real.mul_rpow hr0.le ht.le]
      _ ≤ ENNReal.ofReal ((r * t) ^ s) * C.eFunctional (r * t) u := by
          gcongr; exact C.eFunctionalStrict_le_eFunctional_of_lt hlt u
      _ ≤ M := le_iSup₂_of_le (r * t) hrt le_rfl
  have hsup : (⨆ n : ℕ, ENNReal.ofReal (((n + 1 : ℝ) / (n + 2 : ℝ)) ^ s)) = 1 := by
    refine le_antisymm (iSup_le fun n ↦ ENNReal.ofReal_le_one.mpr
      (Real.rpow_le_one (by positivity) (div_le_one_of_le₀ (by linarith) (by positivity)) hs.le)) ?_
    have hdiv : Tendsto (fun n : ℕ ↦ (n + 1 : ℝ) / (n + 2 : ℝ)) atTop (𝓝 1) := by
      have hsub : Tendsto (fun n : ℕ ↦ (1 : ℝ) - 1 / (((n + 1 : ℕ) : ℝ) + 1)) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub
          ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1))
      rw [sub_zero] at hsub
      refine hsub.congr fun n ↦ ?_
      push_cast; field_simp; ring
    have hrpow : Tendsto (fun n : ℕ ↦ (((n + 1 : ℝ) / (n + 2 : ℝ)) ^ s)) atTop (𝓝 1) := by
      have h := (Real.continuousAt_rpow_const 1 s (Or.inl one_ne_zero)).tendsto.comp hdiv
      rwa [Real.one_rpow] at h
    have htend : Tendsto (fun n : ℕ ↦
        ENNReal.ofReal (((n + 1 : ℝ) / (n + 2 : ℝ)) ^ s)) atTop (𝓝 1) := by
      have h := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hrpow
      rwa [ENNReal.ofReal_one] at h
    exact le_of_tendsto' htend fun n ↦
      le_iSup (fun m : ℕ ↦ ENNReal.ofReal (((m + 1 : ℝ) / (m + 2 : ℝ)) ^ s)) n
  calc ENNReal.ofReal (t ^ s) * C.eFunctionalStrict t u
      = 1 * (ENNReal.ofReal (t ^ s) * C.eFunctionalStrict t u) := (one_mul _).symm
    _ = (⨆ n : ℕ, ENNReal.ofReal (((n + 1 : ℝ) / (n + 2 : ℝ)) ^ s) *
          (ENNReal.ofReal (t ^ s) * C.eFunctionalStrict t u)) := by rw [← hsup, ENNReal.iSup_mul]
    _ ≤ M := iSup_le fun n ↦ hbound _ (by positivity)
        ((div_lt_one (by positivity)).mpr (by linarith))

/-- Peetre `K_∞`-functional
`K_∞(t, u) = inf { max ‖a₀‖₀ (t ‖a₁‖₁) : a₀ + a₁ = u }` in `ℝ≥0∞`. -/
def kInfFunctional (t : ℝ) (u : C.SumType) : ℝ≥0∞ :=
  ⨅ (a₀ : A₀) (a₁ : A₁) (_ : C.fstToSum a₀ + C.sndToSum a₁ = u),
    max (ENNReal.ofReal ‖a₀‖) (ENNReal.ofReal t * ENNReal.ofReal ‖a₁‖)

theorem kInfFunctional_def (t : ℝ) (u : C.SumType) :
    C.kInfFunctional t u =
      ⨅ (a₀ : A₀) (a₁ : A₁) (_ : C.fstToSum a₀ + C.sndToSum a₁ = u),
        max (ENNReal.ofReal ‖a₀‖) (ENNReal.ofReal t * ENNReal.ofReal ‖a₁‖) := by rfl

/-- Peetre `K_2`-functional
`K_2(t, u) = inf { √(‖a₀‖₀² + (max t 0 · ‖a₁‖₁)²) : a₀ + a₁ = u }` in `ℝ≥0∞`. -/
def kTwoFunctional (t : ℝ) (u : C.SumType) : ℝ≥0∞ :=
  ⨅ (a₀ : A₀) (a₁ : A₁) (_ : C.fstToSum a₀ + C.sndToSum a₁ = u),
    ENNReal.ofReal (Real.sqrt (‖a₀‖ ^ 2 + (max t 0 * ‖a₁‖) ^ 2))

theorem kTwoFunctional_def (t : ℝ) (u : C.SumType) :
    C.kTwoFunctional t u =
      ⨅ (a₀ : A₀) (a₁ : A₁) (_ : C.fstToSum a₀ + C.sndToSum a₁ = u),
        ENNReal.ofReal (Real.sqrt (‖a₀‖ ^ 2 + (max t 0 * ‖a₁‖) ^ 2)) := by rfl

theorem kTwoFunctional_of_nonneg {t : ℝ} (ht : 0 ≤ t) (u : C.SumType) :
    C.kTwoFunctional t u =
      ⨅ (a₀ : A₀) (a₁ : A₁) (_ : C.fstToSum a₀ + C.sndToSum a₁ = u),
        ENNReal.ofReal (Real.sqrt (‖a₀‖ ^ 2 + (t * ‖a₁‖) ^ 2)) := by
  simp [kTwoFunctional_def, max_eq_left ht]

theorem kInfFunctional_le_of_decomp {t : ℝ} {u : C.SumType} {a₀ : A₀} {a₁ : A₁}
    (hu : C.fstToSum a₀ + C.sndToSum a₁ = u) :
    C.kInfFunctional t u ≤
      max (ENNReal.ofReal ‖a₀‖) (ENNReal.ofReal t * ENNReal.ofReal ‖a₁‖) :=
  iInf_le_of_le a₀ (iInf_le_of_le a₁ (iInf_le _ hu))

theorem kTwoFunctional_le_of_decomp {t : ℝ} {u : C.SumType} {a₀ : A₀} {a₁ : A₁}
    (hu : C.fstToSum a₀ + C.sndToSum a₁ = u) :
    C.kTwoFunctional t u ≤
      ENNReal.ofReal (Real.sqrt (‖a₀‖ ^ 2 + (max t 0 * ‖a₁‖) ^ 2)) :=
  iInf_le_of_le a₀ (iInf_le_of_le a₁ (iInf_le _ hu))

theorem kInfFunctional_lt_top (t : ℝ) (u : C.SumType) : C.kInfFunctional t u < ∞ := by
  obtain ⟨a₀, a₁, hu⟩ := C.exists_eq_fstToSum_add_sndToSum u
  exact (C.kInfFunctional_le_of_decomp hu).trans_lt (by finiteness)

theorem kTwoFunctional_lt_top (t : ℝ) (u : C.SumType) : C.kTwoFunctional t u < ∞ := by
  obtain ⟨a₀, a₁, hu⟩ := C.exists_eq_fstToSum_add_sndToSum u
  exact (C.kTwoFunctional_le_of_decomp hu).trans_lt ENNReal.ofReal_lt_top

@[simp]
theorem kInfFunctional_zero (t : ℝ) : C.kInfFunctional t 0 = 0 := by
  rw [← nonpos_iff_eq_zero]
  simpa [C.quasi₀.norm_zero, C.quasi₁.norm_zero] using
    C.kInfFunctional_le_of_decomp (t := t) (a₀ := 0) (a₁ := 0) (by simp)

@[simp]
theorem kTwoFunctional_zero (t : ℝ) : C.kTwoFunctional t 0 = 0 := by
  rw [← nonpos_iff_eq_zero]
  simpa [C.quasi₀.norm_zero, C.quasi₁.norm_zero] using
    C.kTwoFunctional_le_of_decomp (t := t) (a₀ := 0) (a₁ := 0) (by simp)

@[simp]
theorem kInfFunctional_neg (t : ℝ) (u : C.SumType) :
    C.kInfFunctional t (-u) = C.kInfFunctional t u := by
  have hle : ∀ w : C.SumType, C.kInfFunctional t (-w) ≤ C.kInfFunctional t w := fun w ↦
    le_iInf fun a₀ ↦ le_iInf fun a₁ ↦ le_iInf fun hw ↦ by
      have hw' : C.fstToSum (-a₀) + C.sndToSum (-a₁) = -w := by rw [map_neg, map_neg, ← neg_add, hw]
      simpa only [C.quasi₀.norm_neg, C.quasi₁.norm_neg] using C.kInfFunctional_le_of_decomp hw'
  exact le_antisymm (hle u) (by simpa only [neg_neg] using hle (-u))

@[simp]
theorem kTwoFunctional_neg (t : ℝ) (u : C.SumType) :
    C.kTwoFunctional t (-u) = C.kTwoFunctional t u := by
  have hle : ∀ w : C.SumType, C.kTwoFunctional t (-w) ≤ C.kTwoFunctional t w := fun w ↦
    le_iInf fun a₀ ↦ le_iInf fun a₁ ↦ le_iInf fun hw ↦ by
      have hw' : C.fstToSum (-a₀) + C.sndToSum (-a₁) = -w := by rw [map_neg, map_neg, ← neg_add, hw]
      simpa only [C.quasi₀.norm_neg, C.quasi₁.norm_neg] using C.kTwoFunctional_le_of_decomp hw'
  exact le_antisymm (hle u) (by simpa only [neg_neg] using hle (-u))

theorem monotone_kInfFunctional (u : C.SumType) : Monotone (fun t : ℝ ↦ C.kInfFunctional t u) :=
  fun _ _ ht ↦ le_iInf fun _ ↦ le_iInf fun _ ↦ le_iInf fun hu ↦
    (C.kInfFunctional_le_of_decomp hu).trans (by gcongr)

theorem monotone_kTwoFunctional (u : C.SumType) : Monotone (fun t : ℝ ↦ C.kTwoFunctional t u) := by
  intro t₁ t₂ ht
  refine le_iInf fun a₀ ↦ le_iInf fun a₁ ↦ le_iInf fun hu ↦
    (C.kTwoFunctional_le_of_decomp hu).trans (ENNReal.ofReal_le_ofReal ?_)
  apply Real.sqrt_le_sqrt
  have h1 : 0 ≤ max t₁ 0 * ‖a₁‖ := mul_nonneg (le_max_right _ _) (C.quasi₁.norm_nonneg _)
  have h2 : max t₁ 0 * ‖a₁‖ ≤ max t₂ 0 * ‖a₁‖ :=
    mul_le_mul_of_nonneg_right (max_le_max_right 0 ht) (C.quasi₁.norm_nonneg _)
  nlinarith

theorem measurable_kInfFunctional (u : C.SumType) :
    Measurable (fun t : ℝ ↦ C.kInfFunctional t u) :=
  (C.monotone_kInfFunctional u).measurable

theorem measurable_kTwoFunctional (u : C.SumType) :
    Measurable (fun t : ℝ ↦ C.kTwoFunctional t u) :=
  (C.monotone_kTwoFunctional u).measurable

/-- Pointwise lower equivalence `K_∞(t, u) ≤ K_2(t, u)`. -/
theorem kInfFunctional_le_kTwoFunctional (t : ℝ) (u : C.SumType) :
    C.kInfFunctional t u ≤ C.kTwoFunctional t u := by
  refine le_iInf fun a₀ ↦ le_iInf fun a₁ ↦ le_iInf fun hu ↦
    (C.kInfFunctional_le_of_decomp hu).trans ?_
  have hb_eq : ENNReal.ofReal t * ENNReal.ofReal ‖a₁‖ = ENNReal.ofReal (max t 0 * ‖a₁‖) := by
    rcases le_total 0 t with h0 | h0
    · rw [max_eq_left h0, ENNReal.ofReal_mul h0]
    · rw [max_eq_right h0, ENNReal.ofReal_of_nonpos h0, zero_mul, zero_mul, ENNReal.ofReal_zero]
  rw [hb_eq, ← ENNReal.ofReal_max]
  exact ENNReal.ofReal_le_ofReal
    (max_le (Real.le_sqrt_of_sq_le (by nlinarith)) (Real.le_sqrt_of_sq_le (by nlinarith)))

/-- Pointwise upper equivalence `K_2(t, u) ≤ √2 K_∞(t, u)`. -/
theorem kTwoFunctional_le_sqrt_two_mul_kInfFunctional (t : ℝ) (u : C.SumType) :
    C.kTwoFunctional t u ≤ ENNReal.ofReal (Real.sqrt 2) * C.kInfFunctional t u := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  have hε2 : (0 : ℝ≥0∞) < (ε : ℝ≥0∞) / ENNReal.ofReal (Real.sqrt 2) :=
    ENNReal.div_pos (ENNReal.coe_pos.mpr hε).ne' ENNReal.ofReal_ne_top
  have hu' := ENNReal.lt_add_right (C.kInfFunctional_lt_top t u).ne hε2.ne'
  simp only [kInfFunctional_def, iInf_lt_iff] at hu'
  obtain ⟨a₀, a₁, hu, hlt⟩ := hu'
  have hb_eq : ENNReal.ofReal t * ENNReal.ofReal ‖a₁‖ = ENNReal.ofReal (max t 0 * ‖a₁‖) := by
    rcases le_total 0 t with h0 | h0
    · rw [max_eq_left h0, ENNReal.ofReal_mul h0]
    · rw [max_eq_right h0, ENNReal.ofReal_of_nonpos h0, zero_mul, zero_mul, ENNReal.ofReal_zero]
  have hpt : ENNReal.ofReal (Real.sqrt (‖a₀‖ ^ 2 + (max t 0 * ‖a₁‖) ^ 2)) ≤
      ENNReal.ofReal (Real.sqrt 2) *
        max (ENNReal.ofReal ‖a₀‖) (ENNReal.ofReal t * ENNReal.ofReal ‖a₁‖) := by
    rw [hb_eq, ← ENNReal.ofReal_max, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    set m := max ‖a₀‖ (max t 0 * ‖a₁‖)
    have hm0 : 0 ≤ m := (C.quasi₀.norm_nonneg a₀).trans (le_max_left _ _)
    have h1 : ‖a₀‖ ≤ m := le_max_left _ _
    have h2 : max t 0 * ‖a₁‖ ≤ m := le_max_right _ _
    have ha0 : 0 ≤ ‖a₀‖ := C.quasi₀.norm_nonneg a₀
    have hb0 : 0 ≤ max t 0 * ‖a₁‖ := mul_nonneg (le_max_right _ _) (C.quasi₁.norm_nonneg a₁)
    rw [← Real.sqrt_sq hm0, ← Real.sqrt_mul zero_le_two]
    exact Real.sqrt_le_sqrt (by nlinarith)
  calc C.kTwoFunctional t u
      ≤ ENNReal.ofReal (Real.sqrt (‖a₀‖ ^ 2 + (max t 0 * ‖a₁‖) ^ 2)) :=
        C.kTwoFunctional_le_of_decomp hu
    _ ≤ ENNReal.ofReal (Real.sqrt 2) *
          max (ENNReal.ofReal ‖a₀‖) (ENNReal.ofReal t * ENNReal.ofReal ‖a₁‖) := hpt
    _ ≤ ENNReal.ofReal (Real.sqrt 2) *
          (C.kInfFunctional t u + (ε : ℝ≥0∞) / ENNReal.ofReal (Real.sqrt 2)) := by
        gcongr
        exact hlt.le
    _ = ENNReal.ofReal (Real.sqrt 2) * C.kInfFunctional t u + ε := by
        rw [mul_add, ENNReal.mul_div_cancel (by positivity) ENNReal.ofReal_ne_top]

/-- Quasi-subadditivity of `kTwoFunctional` with modulus `max C.K₀ C.K₁`. -/
theorem kTwoFunctional_add_le (t : ℝ) (u v : C.SumType) :
    C.kTwoFunctional t (u + v) ≤
      ENNReal.ofReal (max C.K₀ C.K₁) * (C.kTwoFunctional t u + C.kTwoFunctional t v) := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  have hKpos : 0 < max C.K₀ C.K₁ := C.K₀_pos.trans_le (le_max_left _ _)
  have hε2 : (0 : ℝ≥0∞) < (ε : ℝ≥0∞) / (2 * ENNReal.ofReal (max C.K₀ C.K₁)) :=
    ENNReal.div_pos (ENNReal.coe_pos.mpr hε).ne' (by finiteness)
  have hu' := ENNReal.lt_add_right (C.kTwoFunctional_lt_top t u).ne hε2.ne'
  have hv' := ENNReal.lt_add_right (C.kTwoFunctional_lt_top t v).ne hε2.ne'
  simp only [kTwoFunctional_def, iInf_lt_iff] at hu' hv'
  obtain ⟨a₀, a₁, ha, ha_lt⟩ := hu'
  obtain ⟨b₀, b₁, hb, hb_lt⟩ := hv'
  have hab : C.fstToSum (a₀ + b₀) + C.sndToSum (a₁ + b₁) = u + v := by
    rw [map_add, map_add, add_add_add_comm, ha, hb]
  have hmink : Real.sqrt (‖a₀ + b₀‖ ^ 2 + (max t 0 * ‖a₁ + b₁‖) ^ 2) ≤
      max C.K₀ C.K₁ * (Real.sqrt (‖a₀‖ ^ 2 + (max t 0 * ‖a₁‖) ^ 2) +
        Real.sqrt (‖b₀‖ ^ 2 + (max t 0 * ‖b₁‖) ^ 2)) := by
    set K := max C.K₀ C.K₁
    have h0 : ‖a₀ + b₀‖ ≤ K * (‖a₀‖ + ‖b₀‖) := (C.quasi₀.norm_add_le a₀ b₀).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (add_nonneg (C.quasi₀.norm_nonneg _) (C.quasi₀.norm_nonneg _)))
    have h1 : max t 0 * ‖a₁ + b₁‖ ≤ K * (max t 0 * ‖a₁‖ + max t 0 * ‖b₁‖) := by
      calc max t 0 * ‖a₁ + b₁‖
          ≤ max t 0 * (C.K₁ * (‖a₁‖ + ‖b₁‖)) :=
            mul_le_mul_of_nonneg_left (C.quasi₁.norm_add_le a₁ b₁) (le_max_right _ _)
        _ ≤ max t 0 * (K * (‖a₁‖ + ‖b₁‖)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_max_right _ _)
              (add_nonneg (C.quasi₁.norm_nonneg _) (C.quasi₁.norm_nonneg _))) (le_max_right _ _)
        _ = K * (max t 0 * ‖a₁‖ + max t 0 * ‖b₁‖) := by ring
    set x₀ := ‖a₀‖; set y₀ := ‖b₀‖
    set x₁ := max t 0 * ‖a₁‖; set y₁ := max t 0 * ‖b₁‖
    have hx₀ : 0 ≤ x₀ := C.quasi₀.norm_nonneg a₀
    have hy₀ : 0 ≤ y₀ := C.quasi₀.norm_nonneg b₀
    have hx₁ : 0 ≤ x₁ := mul_nonneg (le_max_right _ _) (C.quasi₁.norm_nonneg a₁)
    have hy₁ : 0 ≤ y₁ := mul_nonneg (le_max_right _ _) (C.quasi₁.norm_nonneg b₁)
    have htri : Real.sqrt ((x₀ + y₀) ^ 2 + (x₁ + y₁) ^ 2) ≤
        Real.sqrt (x₀ ^ 2 + x₁ ^ 2) + Real.sqrt (y₀ ^ 2 + y₁ ^ 2) := by
      rw [← Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
      apply Real.sqrt_le_sqrt
      have hcs : x₀ * y₀ + x₁ * y₁ ≤
          Real.sqrt (x₀ ^ 2 + x₁ ^ 2) * Real.sqrt (y₀ ^ 2 + y₁ ^ 2) := by
        by_cases hneg : x₀ * y₀ + x₁ * y₁ ≤ 0
        · exact hneg.trans (by positivity)
        · push Not at hneg
          rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_sq hneg.le]
          exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (x₀ * y₁ - x₁ * y₀)])
      nlinarith [Real.sq_sqrt (by positivity : 0 ≤ x₀ ^ 2 + x₁ ^ 2),
        Real.sq_sqrt (by positivity : 0 ≤ y₀ ^ 2 + y₁ ^ 2)]
    calc Real.sqrt (‖a₀ + b₀‖ ^ 2 + (max t 0 * ‖a₁ + b₁‖) ^ 2)
        ≤ Real.sqrt ((K * (x₀ + y₀)) ^ 2 + (K * (x₁ + y₁)) ^ 2) := by
          apply Real.sqrt_le_sqrt
          nlinarith [C.quasi₀.norm_nonneg (a₀ + b₀),
            mul_nonneg (le_max_right t 0) (C.quasi₁.norm_nonneg (a₁ + b₁))]
      _ = K * Real.sqrt ((x₀ + y₀) ^ 2 + (x₁ + y₁) ^ 2) := by
          rw [mul_pow, mul_pow, ← mul_add, Real.sqrt_mul (sq_nonneg K), Real.sqrt_sq hKpos.le]
      _ ≤ K * (Real.sqrt (x₀ ^ 2 + x₁ ^ 2) + Real.sqrt (y₀ ^ 2 + y₁ ^ 2)) :=
          mul_le_mul_of_nonneg_left htri hKpos.le
  have hcancel : ENNReal.ofReal (max C.K₀ C.K₁) *
      ((ε : ℝ≥0∞) / (2 * ENNReal.ofReal (max C.K₀ C.K₁)) +
       (ε : ℝ≥0∞) / (2 * ENNReal.ofReal (max C.K₀ C.K₁))) = ε := by
    calc ENNReal.ofReal (max C.K₀ C.K₁) *
          ((ε : ℝ≥0∞) / (2 * ENNReal.ofReal (max C.K₀ C.K₁)) +
           (ε : ℝ≥0∞) / (2 * ENNReal.ofReal (max C.K₀ C.K₁)))
        = (2 * ENNReal.ofReal (max C.K₀ C.K₁)) *
            ((ε : ℝ≥0∞) / (2 * ENNReal.ofReal (max C.K₀ C.K₁))) := by ring
      _ = ε := ENNReal.mul_div_cancel (by positivity) (by finiteness)
  have ha_le : ENNReal.ofReal (Real.sqrt (‖a₀‖ ^ 2 + (max t 0 * ‖a₁‖) ^ 2)) ≤
      C.kTwoFunctional t u + (ε : ℝ≥0∞) / (2 * ENNReal.ofReal (max C.K₀ C.K₁)) := ha_lt.le
  have hb_le : ENNReal.ofReal (Real.sqrt (‖b₀‖ ^ 2 + (max t 0 * ‖b₁‖) ^ 2)) ≤
      C.kTwoFunctional t v + (ε : ℝ≥0∞) / (2 * ENNReal.ofReal (max C.K₀ C.K₁)) := hb_lt.le
  calc C.kTwoFunctional t (u + v)
      ≤ ENNReal.ofReal (Real.sqrt (‖a₀ + b₀‖ ^ 2 + (max t 0 * ‖a₁ + b₁‖) ^ 2)) :=
        C.kTwoFunctional_le_of_decomp hab
    _ ≤ ENNReal.ofReal (max C.K₀ C.K₁) *
          (ENNReal.ofReal (Real.sqrt (‖a₀‖ ^ 2 + (max t 0 * ‖a₁‖) ^ 2)) +
           ENNReal.ofReal (Real.sqrt (‖b₀‖ ^ 2 + (max t 0 * ‖b₁‖) ^ 2))) := by
        rw [← ENNReal.ofReal_add (Real.sqrt_nonneg _) (Real.sqrt_nonneg _),
          ← ENNReal.ofReal_mul hKpos.le]
        exact ENNReal.ofReal_le_ofReal hmink
    _ ≤ ENNReal.ofReal (max C.K₀ C.K₁) *
          ((C.kTwoFunctional t u + (ε : ℝ≥0∞) / (2 * ENNReal.ofReal (max C.K₀ C.K₁))) +
           (C.kTwoFunctional t v + (ε : ℝ≥0∞) / (2 * ENNReal.ofReal (max C.K₀ C.K₁)))) := by
        gcongr
    _ = ENNReal.ofReal (max C.K₀ C.K₁) * (C.kTwoFunctional t u + C.kTwoFunctional t v) + ε := by
        rw [add_add_add_comm, mul_add, hcancel]

/-- Scaling lower bound `min 1 (t / s) * K_2(s, u) ≤ K_2(t, u)` for `0 < s` and `0 ≤ t`. -/
theorem min_mul_kTwoFunctional_le {s t : ℝ} (hs : 0 < s) (ht : 0 ≤ t) (u : C.SumType) :
    ENNReal.ofReal (min 1 (t / s)) * C.kTwoFunctional s u ≤ C.kTwoFunctional t u := by
  by_cases ht0 : t = 0
  · subst ht0; simp
  refine le_iInf fun a₀ ↦ le_iInf fun a₁ ↦ le_iInf fun hu ↦ ?_
  calc ENNReal.ofReal (min 1 (t / s)) * C.kTwoFunctional s u
      ≤ ENNReal.ofReal (min 1 (t / s)) *
          ENNReal.ofReal (Real.sqrt (‖a₀‖ ^ 2 + (max s 0 * ‖a₁‖) ^ 2)) := by
        gcongr; exact C.kTwoFunctional_le_of_decomp hu
    _ ≤ ENNReal.ofReal (Real.sqrt (‖a₀‖ ^ 2 + (max t 0 * ‖a₁‖) ^ 2)) := by
        rw [max_eq_left hs.le, max_eq_left ht, ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        set c := min 1 (t / s)
        have hc_nn : 0 ≤ c := by positivity
        have hc1 : c ≤ 1 := min_le_left _ _
        have hcs : c * s ≤ t :=
          (mul_le_mul_of_nonneg_right (min_le_right _ _) hs.le).trans_eq (div_mul_cancel₀ t hs.ne')
        rw [← Real.sqrt_sq hc_nn, ← Real.sqrt_mul (sq_nonneg c)]
        apply Real.sqrt_le_sqrt
        have ha1 : 0 ≤ ‖a₁‖ := C.quasi₁.norm_nonneg a₁
        have hmul : (c * s * ‖a₁‖) ^ 2 ≤ (t * ‖a₁‖) ^ 2 := by
          have : c * s * ‖a₁‖ ≤ t * ‖a₁‖ := mul_le_mul_of_nonneg_right hcs ha1
          nlinarith [mul_nonneg (mul_nonneg hc_nn hs.le) ha1]
        have hc_sq : c ^ 2 ≤ 1 := by nlinarith
        nlinarith [sq_nonneg ‖a₀‖]

theorem kTwoFunctional_fstToSum_le (t : ℝ) (a₀ : A₀) :
    C.kTwoFunctional t (C.fstToSum a₀) ≤ ENNReal.ofReal ‖a₀‖ := by
  refine (C.kTwoFunctional_le_of_decomp (a₀ := a₀) (a₁ := 0) (by simp)).trans ?_
  simp [C.quasi₁.norm_zero, Real.sqrt_sq (C.quasi₀.norm_nonneg a₀)]

theorem kTwoFunctional_sndToSum_le {t : ℝ} (ht : 0 ≤ t) (a₁ : A₁) :
    C.kTwoFunctional t (C.sndToSum a₁) ≤ ENNReal.ofReal (t * ‖a₁‖) := by
  refine (C.kTwoFunctional_le_of_decomp (a₀ := 0) (a₁ := a₁) (by simp)).trans ?_
  simp [C.quasi₀.norm_zero, max_eq_left ht,
    Real.sqrt_sq (mul_nonneg ht (C.quasi₁.norm_nonneg a₁))]

theorem kTwoFunctional_interToSum_le {t : ℝ} (ht : 0 ≤ t) (x : C.InterType) :
    C.kTwoFunctional t (C.interToSum x) ≤
      ENNReal.ofReal (min ‖C.interFst x‖ (t * ‖C.interSnd x‖)) := by
  rw [ENNReal.ofReal_min]
  exact le_min (C.kTwoFunctional_fstToSum_le t (C.interFst x))
    (C.interToSum_eq_sndToSum x ▸ C.kTwoFunctional_sndToSum_le ht (C.interSnd x))

/-- Under `C.IsSeparated`, `kInfFunctional t u = 0 ↔ u = 0` for every `0 < t`. -/
theorem kInfFunctional_eq_zero_iff (hsep : C.IsSeparated) {t : ℝ} (ht : 0 < t) {u : C.SumType} :
    C.kInfFunctional t u = 0 ↔ u = 0 := by
  refine ⟨fun h0 ↦ ?_, fun hu ↦ hu ▸ C.kInfFunctional_zero t⟩
  have hex : ∀ n : ℕ, ∃ (a₀ : A₀) (a₁ : A₁),
      C.fstToSum a₀ + C.sndToSum a₁ = u ∧
        ‖a₀‖ ≤ min 1 t / (n + 1 : ℝ) ∧ ‖a₁‖ ≤ 1 / (n + 1 : ℝ) := by
    intro n
    have hpos : C.kInfFunctional t u < ENNReal.ofReal (min 1 t / (n + 1 : ℝ)) :=
      h0 ▸ ENNReal.ofReal_pos.mpr (by positivity)
    simp only [kInfFunctional_def, iInf_lt_iff] at hpos
    obtain ⟨a₀, a₁, hu, hlt⟩ := hpos
    have hlt0 : ENNReal.ofReal ‖a₀‖ < ENNReal.ofReal (min 1 t / (n + 1 : ℝ)) :=
      (le_max_left _ _).trans_lt hlt
    have hlt1 : ENNReal.ofReal (t * ‖a₁‖) < ENNReal.ofReal (min 1 t / (n + 1 : ℝ)) := by
      rw [ENNReal.ofReal_mul ht.le]; exact (le_max_right _ _).trans_lt hlt
    have ha0 : ‖a₀‖ ≤ min 1 t / (n + 1 : ℝ) :=
      ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp hlt0).le
    have hta1 : t * ‖a₁‖ ≤ t / (n + 1 : ℝ) :=
      ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp hlt1).le.trans
        (div_le_div_of_nonneg_right (min_le_right 1 t) (by positivity))
    have ha1 : ‖a₁‖ ≤ 1 / (n + 1 : ℝ) :=
      le_of_mul_le_mul_left (hta1.trans_eq (mul_one_div t ((n : ℝ) + 1)).symm) ht
    exact ⟨a₀, a₁, hu, ha0, ha1⟩
  choose a₀ a₁ hu ha₀ ha₁ using hex
  have ht0 : Tendsto (fun n ↦ ‖a₀ n‖) atTop (𝓝 0) :=
    squeeze_zero (fun n ↦ C.quasi₀.norm_nonneg _)
      (fun n ↦ (ha₀ n).trans (div_le_div_of_nonneg_right (min_le_left 1 t) (by positivity)))
      tendsto_one_div_add_atTop_nhds_zero_nat
  have ht1 : Tendsto (fun n ↦ ‖a₁ n‖) atTop (𝓝 0) :=
    squeeze_zero (fun n ↦ C.quasi₁.norm_nonneg _) ha₁ tendsto_one_div_add_atTop_nhds_zero_nat
  exact Subtype.ext (hsep a₀ a₁ u.val (fun n ↦ congrArg Subtype.val (hu n)) ht0 ht1)

/-- Under `C.IsSeparated`, `kTwoFunctional t u = 0 ↔ u = 0` for every `0 < t`. -/
theorem kTwoFunctional_eq_zero_iff (hsep : C.IsSeparated) {t : ℝ} (ht : 0 < t) {u : C.SumType} :
    C.kTwoFunctional t u = 0 ↔ u = 0 := by
  refine ⟨fun h0 ↦ ?_, fun hu ↦ hu ▸ C.kTwoFunctional_zero t⟩
  exact (C.kInfFunctional_eq_zero_iff hsep ht).mp
    (nonpos_iff_eq_zero.mp ((C.kInfFunctional_le_kTwoFunctional t u).trans_eq h0))

/-! #### Pointwise sandwich between `kInfFunctional` and `eFunctional` -/

theorem ofReal_lt_mul_eFunctional_of_lt_kInfFunctional {v lam : ℝ} (hv : 0 < v) (_hlam : 0 < lam)
    {u : C.SumType} (hlt : ENNReal.ofReal lam < C.kInfFunctional v u) :
    ENNReal.ofReal lam < ENNReal.ofReal v * C.eFunctional lam u := by
  obtain ⟨r, hlr, hru⟩ := exists_between hlt
  have hv0 : ENNReal.ofReal v ≠ 0 := (ENNReal.ofReal_pos.mpr hv).ne'
  have hvtop : ENNReal.ofReal v ≠ ∞ := ENNReal.ofReal_ne_top
  refine hlr.trans_le ?_
  rw [mul_comm (ENNReal.ofReal v), ← ENNReal.div_le_iff_le_mul (Or.inl hv0) (Or.inl hvtop)]
  refine le_iInf fun a₀ ↦ le_iInf fun a₁ ↦ le_iInf fun hu ↦ le_iInf fun ha₀ ↦ ?_
  rw [ENNReal.div_le_iff_le_mul (Or.inl hv0) (Or.inl hvtop), mul_comm]
  have hmax := hru.trans_le (C.kInfFunctional_le_of_decomp (t := v) hu)
  rcases max_choice (ENNReal.ofReal ‖a₀‖) (ENNReal.ofReal v * ENNReal.ofReal ‖a₁‖) with h1 | h2
  · rw [h1] at hmax
    exact absurd (hmax.trans_le (ENNReal.ofReal_le_ofReal ha₀)) (not_lt_of_gt hlr)
  · rw [h2] at hmax; exact hmax.le

theorem ofReal_le_kInfFunctional_of_lt_mul_eFunctional {v lam : ℝ}
    {u : C.SumType} (hlt : ENNReal.ofReal lam < ENNReal.ofReal v * C.eFunctional lam u) :
    ENNReal.ofReal lam ≤ C.kInfFunctional v u := by
  refine le_iInf fun a₀ ↦ le_iInf fun a₁ ↦ le_iInf fun hu ↦ ?_
  rcases le_or_gt ‖a₀‖ lam with ha₀ | ha₀
  · refine (hlt.le.trans ?_).trans (le_max_right _ _)
    gcongr; exact C.eFunctional_le_of_decomp hu ha₀
  · exact (ENNReal.ofReal_le_ofReal ha₀.le).trans (le_max_left _ _)

theorem min_ofReal_le_kInfFunctional (v t : ℝ) (u : C.SumType) :
    min (ENNReal.ofReal t) (ENNReal.ofReal v * C.eFunctionalStrict t u) ≤ C.kInfFunctional v u := by
  refine le_iInf fun a₀ ↦ le_iInf fun a₁ ↦ le_iInf fun hu ↦ ?_
  rcases lt_or_ge ‖a₀‖ t with ha₀ | ha₀
  · refine (min_le_right _ _).trans ?_
    calc ENNReal.ofReal v * C.eFunctionalStrict t u
        ≤ ENNReal.ofReal v * ENNReal.ofReal ‖a₁‖ := by
          gcongr; exact C.eFunctionalStrict_le_of_decomp hu ha₀
      _ ≤ max (ENNReal.ofReal ‖a₀‖) (ENNReal.ofReal v * ENNReal.ofReal ‖a₁‖) := le_max_right _ _
  · exact (min_le_left _ _).trans ((ENNReal.ofReal_le_ofReal ha₀).trans (le_max_left _ _))

end Functionals

end GroupCouple

/-! ### 3. Multiplicative Haar power-integral lemmas -/

theorem multHaar_singleton (c : ℝ) : TauCeti.multHaar {c} = 0 := by
  rcases le_or_gt c 0 with hc | hc
  · exact measure_mono_null (singleton_subset_iff.mpr hc) TauCeti.multHaar_Iic_zero
  · rw [← nonpos_iff_eq_zero]
    calc TauCeti.multHaar {c} ≤ TauCeti.multHaar (Icc c c) :=
          measure_mono (singleton_subset_iff.mpr ⟨le_rfl, le_rfl⟩)
      _ = 0 := by rw [TauCeti.multHaar_Icc hc le_rfl, sub_self, ENNReal.ofReal_zero]

private lemma lintegral_Iic_rpow_multHaar {a α : ℝ} (ha : 0 < a) (hα : 0 < α) :
    ∫⁻ t in Iic a, ENNReal.ofReal (t ^ α) ∂TauCeti.multHaar =
      ENNReal.ofReal (a ^ α * α⁻¹) := by
  have h1 : ∫⁻ u in Iic (1 : ℝ), ENNReal.ofReal (u ^ α) ∂TauCeti.multHaar =
      ENNReal.ofReal α⁻¹ := by
    rw [← TauCeti.map_volume_exp,
      setLIntegral_map measurableSet_Iic (by fun_prop) Real.measurable_exp]
    have hpre : Real.exp ⁻¹' Iic (1 : ℝ) = Iic 0 := by
      ext x; simp [Real.exp_le_one_iff]
    rw [hpre]
    have hfun : ∀ x : ℝ, ENNReal.ofReal (Real.exp x ^ α) =
        ENNReal.ofReal (Real.exp (α * x)) := fun x ↦ by
      rw [← Real.exp_mul, mul_comm]
    simp_rw [hfun]
    exact TauCeti.lintegral_Iic_ofReal_exp_mul hα
  conv_lhs => rw [← TauCeti.map_multHaar_mul_left ha]
  rw [setLIntegral_map measurableSet_Iic (by fun_prop) (measurable_const_mul a)]
  have hpre : (a * ·) ⁻¹' Iic a = Iic 1 := by
    ext u; simp [mul_le_iff_le_one_right ha]
  rw [hpre]
  have hcongr : ∀ᵐ u ∂TauCeti.multHaar.restrict (Iic 1),
      ENNReal.ofReal ((a * u) ^ α) = ENNReal.ofReal (a ^ α) * ENNReal.ofReal (u ^ α) := by
    filter_upwards [ae_restrict_of_ae TauCeti.ae_pos_multHaar] with u hu
    rw [Real.mul_rpow ha.le hu.le, ENNReal.ofReal_mul (by positivity)]
  rw [lintegral_congr_ae hcongr, lintegral_const_mul _ (by fun_prop), h1,
    ← ENNReal.ofReal_mul (by positivity)]

private lemma lintegral_Iio_rpow_multHaar {a α : ℝ} (ha : 0 < a) (hα : 0 < α) :
    ∫⁻ t in Iio a, ENNReal.ofReal (t ^ α) ∂TauCeti.multHaar =
      ENNReal.ofReal (a ^ α * α⁻¹) := by
  have heq : (Iio a : Set ℝ) =ᵐ[TauCeti.multHaar] Iic a :=
    Iio_ae_eq_Iic' (multHaar_singleton a)
  rw [setLIntegral_congr heq]
  exact lintegral_Iic_rpow_multHaar ha hα

private lemma lintegral_Ioi_rpow_neg_multHaar {a α : ℝ} (ha : 0 < a) (hα : 0 < α) :
    ∫⁻ t in Ioi a, ENNReal.ofReal (t ^ (-α)) ∂TauCeti.multHaar =
      ENNReal.ofReal (a ^ (-α) * α⁻¹) := by
  have h1 : ∫⁻ u in Ioi (1 : ℝ), ENNReal.ofReal (u ^ (-α)) ∂TauCeti.multHaar =
      ENNReal.ofReal α⁻¹ := by
    rw [← TauCeti.map_volume_exp,
      setLIntegral_map measurableSet_Ioi (by fun_prop) Real.measurable_exp]
    have hpre : Real.exp ⁻¹' Ioi (1 : ℝ) = Ioi 0 := by
      ext x; simp [Real.one_lt_exp_iff]
    rw [hpre]
    have hfun : ∀ x : ℝ, ENNReal.ofReal (Real.exp x ^ (-α)) =
        ENNReal.ofReal (Real.exp (-α * x)) := fun x ↦ by
      rw [← Real.exp_mul, mul_comm]
    simp_rw [hfun]
    exact TauCeti.lintegral_Ioi_ofReal_exp_neg_mul hα
  conv_lhs => rw [← TauCeti.map_multHaar_mul_left ha]
  rw [setLIntegral_map measurableSet_Ioi (by fun_prop) (measurable_const_mul a)]
  have hpre : (a * ·) ⁻¹' Ioi a = Ioi 1 := by
    ext u; simp [lt_mul_iff_one_lt_right ha]
  rw [hpre]
  have hcongr : ∀ᵐ u ∂TauCeti.multHaar.restrict (Ioi 1),
      ENNReal.ofReal ((a * u) ^ (-α)) = ENNReal.ofReal (a ^ (-α)) * ENNReal.ofReal (u ^ (-α)) := by
    filter_upwards [ae_restrict_of_ae TauCeti.ae_pos_multHaar] with u hu
    rw [Real.mul_rpow ha.le hu.le, ENNReal.ofReal_mul (by positivity)]
  rw [lintegral_congr_ae hcongr, lintegral_const_mul _ (by fun_prop), h1,
    ← ENNReal.ofReal_mul (by positivity)]

private lemma layercake_multHaar_rpow {p : ℝ} (hp : 0 < p) (X : ℝ≥0∞) :
    ∫⁻ lam, ({lam : ℝ | ENNReal.ofReal lam < X}.indicator
      (fun lam ↦ ENNReal.ofReal (p * lam ^ p)) lam) ∂TauCeti.multHaar = X ^ p := by
  rcases eq_or_ne X 0 with rfl | hX0
  · simp [ENNReal.zero_rpow_of_pos hp]
  rcases eq_or_ne X ∞ with rfl | hXtop
  · rw [ENNReal.top_rpow_of_pos hp, eq_top_iff]
    by_contra! hlt
    have hrtop :
        ∫⁻ lam, ({lam : ℝ | ENNReal.ofReal lam < ∞}.indicator
          (fun lam ↦ ENNReal.ofReal (p * lam ^ p)) lam) ∂TauCeti.multHaar ≠ ∞ :=
      hlt.ne
    set X₀ := ∫⁻ lam, ({lam : ℝ | ENNReal.ofReal lam < ∞}.indicator
      (fun lam ↦ ENNReal.ofReal (p * lam ^ p)) lam) ∂TauCeti.multHaar
    set M := (X₀.toReal + 1) ^ (1 / p)
    have hM : 0 < M := by positivity
    have hsub : ∫⁻ lam in Iio M, ENNReal.ofReal (p * lam ^ p) ∂TauCeti.multHaar ≤ X₀ := by
      rw [← lintegral_indicator measurableSet_Iio]
      refine lintegral_mono fun lam ↦ ?_
      by_cases hm : lam ∈ Iio M <;> simp [hm, ENNReal.ofReal_lt_top]
    have heval : ∫⁻ lam in Iio M, ENNReal.ofReal (p * lam ^ p) ∂TauCeti.multHaar =
        ENNReal.ofReal (X₀.toReal + 1) := by
      have hcongr : ∀ᵐ lam ∂TauCeti.multHaar.restrict (Iio M),
          ENNReal.ofReal (p * lam ^ p) = ENNReal.ofReal p * ENNReal.ofReal (lam ^ p) := by
        filter_upwards [ae_restrict_of_ae TauCeti.ae_pos_multHaar] with lam _
        exact ENNReal.ofReal_mul hp.le
      rw [lintegral_congr_ae hcongr, lintegral_const_mul _ (by fun_prop),
        lintegral_Iio_rpow_multHaar hM hp, ← ENNReal.ofReal_mul hp.le]
      congr 1
      have hMp : M ^ p = X₀.toReal + 1 := by
        dsimp [M]; rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hp.ne', Real.rpow_one]
      rw [hMp]; field_simp [hp.ne']
    have hlt_x : X₀ < ENNReal.ofReal (X₀.toReal + 1) := by
      conv_lhs => rw [← ENNReal.ofReal_toReal hrtop]
      exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith)
    exact (hlt_x.trans_le (heval ▸ hsub)).false
  · set x := X.toReal
    have hx : 0 < x := ENNReal.toReal_pos hX0 hXtop
    have hX : X = ENNReal.ofReal x := (ENNReal.ofReal_toReal hXtop).symm
    have hae : ∀ᵐ lam ∂TauCeti.multHaar,
        {lam : ℝ | ENNReal.ofReal lam < X}.indicator
          (fun lam ↦ ENNReal.ofReal (p * lam ^ p)) lam =
        (Iio x).indicator (fun lam ↦ ENNReal.ofReal p * ENNReal.ofReal (lam ^ p)) lam := by
      filter_upwards [TauCeti.ae_pos_multHaar] with lam hlam
      have hiff : ENNReal.ofReal lam < X ↔ lam < x := by
        rw [hX, ENNReal.ofReal_lt_ofReal_iff hx]
      by_cases hm : lam < x
      · simp [mem_Iio, hm, hiff.mpr hm, ENNReal.ofReal_mul hp.le]
      · simp [mem_Iio, hm, mt hiff.mp hm]
    rw [lintegral_congr_ae hae, lintegral_indicator measurableSet_Iio,
      lintegral_const_mul _ (by fun_prop), lintegral_Iio_rpow_multHaar hx hp,
      ← ENNReal.ofReal_mul hp.le, hX, ENNReal.ofReal_rpow_of_pos hx]
    congr 1; field_simp [hp.ne']

/-! ### 4. Approximation scale `ℬ_τ^s` and Lions–Peetre scale `(A₀, A₁)_{θ, q}` -/

namespace GroupCouple

section Scales

variable {A₀ A₁ V : Type*} [AddCommGroup A₀] [Norm A₀] [AddCommGroup A₁] [Norm A₁]
  [AddCommGroup V] (C : GroupCouple A₀ A₁ V)

/-- Extended quasi-norm of the Peetre–Sparr approximation scale `ℬ_τ^s(A₀, A₁)` on `C.SumType`. -/
def approxScaleENorm (s : ℝ) (τ : ℝ≥0∞) (u : C.SumType) : ℝ≥0∞ :=
  if τ = 0 then 0
  else if τ = ∞ then ⨆ t ∈ Ioi (0 : ℝ), ENNReal.ofReal (t ^ s) * C.eFunctional t u
  else (∫⁻ t, (ENNReal.ofReal (t ^ s) * C.eFunctional t u) ^ τ.toReal
    ∂TauCeti.multHaar) ^ (1 / τ.toReal)

theorem approxScaleENorm_def (s : ℝ) (τ : ℝ≥0∞) (u : C.SumType) :
    C.approxScaleENorm s τ u =
      if τ = 0 then 0
      else if τ = ∞ then ⨆ t ∈ Ioi (0 : ℝ), ENNReal.ofReal (t ^ s) * C.eFunctional t u
      else (∫⁻ t, (ENNReal.ofReal (t ^ s) * C.eFunctional t u) ^ τ.toReal
        ∂TauCeti.multHaar) ^ (1 / τ.toReal) := by rfl

@[simp]
theorem approxScaleENorm_zero_left (s : ℝ) (u : C.SumType) :
    C.approxScaleENorm s 0 u = 0 := by simp [approxScaleENorm_def]

@[simp]
theorem approxScaleENorm_top (s : ℝ) (u : C.SumType) :
    C.approxScaleENorm s ∞ u =
      ⨆ t ∈ Ioi (0 : ℝ), ENNReal.ofReal (t ^ s) * C.eFunctional t u := by
  simp [approxScaleENorm_def]

theorem approxScaleENorm_of_ne_zero_ne_top (s : ℝ) {τ : ℝ≥0∞} (hτ0 : τ ≠ 0) (hτ : τ ≠ ∞)
    (u : C.SumType) :
    C.approxScaleENorm s τ u =
      (∫⁻ t, (ENNReal.ofReal (t ^ s) * C.eFunctional t u) ^ τ.toReal
        ∂TauCeti.multHaar) ^ (1 / τ.toReal) := by
  simp [approxScaleENorm_def, hτ0, hτ]

/-- Replacing `eFunctional` by `eFunctionalStrict` leaves `approxScaleENorm` unchanged (`0 < s`). -/
theorem approxScaleENorm_eq_strict {s : ℝ} (hs : 0 < s) (τ : ℝ≥0∞) (u : C.SumType) :
    C.approxScaleENorm s τ u =
      if τ = 0 then 0
      else if τ = ∞ then ⨆ t ∈ Ioi (0 : ℝ), ENNReal.ofReal (t ^ s) * C.eFunctionalStrict t u
      else (∫⁻ t, (ENNReal.ofReal (t ^ s) * C.eFunctionalStrict t u) ^ τ.toReal
        ∂TauCeti.multHaar) ^ (1 / τ.toReal) := by
  rcases eq_or_ne τ 0 with rfl | hτ0
  · simp
  rcases eq_or_ne τ ∞ with rfl | hτtop
  · simp only [approxScaleENorm_top, ENNReal.top_ne_zero, ↓reduceIte]
    exact (C.iSup_rpow_mul_eFunctionalStrict_eq hs u).symm
  · simp only [approxScaleENorm_def, hτ0, hτtop, ↓reduceIte]
    congr 1; refine lintegral_congr_ae ?_
    filter_upwards [C.eFunctional_eq_eFunctionalStrict_ae_multHaar u] with t ht
    rw [ht]

/-- Extended quasi-norm of the Lions–Peetre `K_∞`-scale `(A₀, A₁)_{θ, q}` on `C.SumType`. -/
def kInfMethodENorm (θ : ℝ) (q : ℝ≥0∞) (u : C.SumType) : ℝ≥0∞ :=
  if q = 0 then 0
  else if q = ∞ then ⨆ v ∈ Ioi (0 : ℝ), ENNReal.ofReal (v ^ (-θ)) * C.kInfFunctional v u
  else (∫⁻ v, (ENNReal.ofReal (v ^ (-θ)) * C.kInfFunctional v u) ^ q.toReal
    ∂TauCeti.multHaar) ^ (1 / q.toReal)

theorem kInfMethodENorm_def (θ : ℝ) (q : ℝ≥0∞) (u : C.SumType) :
    C.kInfMethodENorm θ q u =
      if q = 0 then 0
      else if q = ∞ then ⨆ v ∈ Ioi (0 : ℝ), ENNReal.ofReal (v ^ (-θ)) * C.kInfFunctional v u
      else (∫⁻ v, (ENNReal.ofReal (v ^ (-θ)) * C.kInfFunctional v u) ^ q.toReal
        ∂TauCeti.multHaar) ^ (1 / q.toReal) := by rfl

/-- Extended quasi-norm of the Lions–Peetre `K_2`-scale `(A₀, A₁)_{θ, q}` on `C.SumType`. -/
def kTwoMethodENorm (θ : ℝ) (q : ℝ≥0∞) (u : C.SumType) : ℝ≥0∞ :=
  if q = 0 then 0
  else if q = ∞ then ⨆ v ∈ Ioi (0 : ℝ), ENNReal.ofReal (v ^ (-θ)) * C.kTwoFunctional v u
  else (∫⁻ v, (ENNReal.ofReal (v ^ (-θ)) * C.kTwoFunctional v u) ^ q.toReal
    ∂TauCeti.multHaar) ^ (1 / q.toReal)

theorem kTwoMethodENorm_def (θ : ℝ) (q : ℝ≥0∞) (u : C.SumType) :
    C.kTwoMethodENorm θ q u =
      if q = 0 then 0
      else if q = ∞ then ⨆ v ∈ Ioi (0 : ℝ), ENNReal.ofReal (v ^ (-θ)) * C.kTwoFunctional v u
      else (∫⁻ v, (ENNReal.ofReal (v ^ (-θ)) * C.kTwoFunctional v u) ^ q.toReal
        ∂TauCeti.multHaar) ^ (1 / q.toReal) := by rfl

@[simp]
theorem approxScaleENorm_zero (s : ℝ) (τ : ℝ≥0∞) : C.approxScaleENorm s τ 0 = 0 := by
  rcases eq_or_ne τ 0 with rfl | hτ0
  · simp
  rcases eq_or_ne τ ∞ with rfl | hτtop
  · simp only [approxScaleENorm_top, ← nonpos_iff_eq_zero]
    refine iSup₂_le fun t ht ↦ ?_
    rw [C.eFunctional_zero ht.le, mul_zero]
  · rw [C.approxScaleENorm_of_ne_zero_ne_top s hτ0 hτtop]
    have hp : 0 < τ.toReal := ENNReal.toReal_pos hτ0 hτtop
    have hae : ∀ᵐ t ∂TauCeti.multHaar,
        (ENNReal.ofReal (t ^ s) * C.eFunctional t 0) ^ τ.toReal = 0 := by
      filter_upwards [TauCeti.ae_pos_multHaar] with t ht
      rw [C.eFunctional_zero ht.le, mul_zero, ENNReal.zero_rpow_of_pos hp]
    rw [lintegral_congr_ae hae, lintegral_zero, ENNReal.zero_rpow_of_pos (one_div_pos.mpr hp)]

@[simp]
theorem approxScaleENorm_neg (s : ℝ) (τ : ℝ≥0∞) (u : C.SumType) :
    C.approxScaleENorm s τ (-u) = C.approxScaleENorm s τ u := by
  simp [approxScaleENorm_def]

@[simp]
theorem kTwoMethodENorm_zero (θ : ℝ) (q : ℝ≥0∞) : C.kTwoMethodENorm θ q 0 = 0 := by
  rcases eq_or_ne q 0 with rfl | hq0
  · simp [kTwoMethodENorm_def]
  rcases eq_or_ne q ∞ with rfl | hqtop
  · simp [kTwoMethodENorm_def]
  · have hp : 0 < q.toReal := ENNReal.toReal_pos hq0 hqtop
    simp only [kTwoMethodENorm_def, hq0, hqtop, ↓reduceIte,
      C.kTwoFunctional_zero, mul_zero, ENNReal.zero_rpow_of_pos hp, lintegral_zero,
      ENNReal.zero_rpow_of_pos (one_div_pos.mpr hp)]

@[simp]
theorem kTwoMethodENorm_neg (θ : ℝ) (q : ℝ≥0∞) (u : C.SumType) :
    C.kTwoMethodENorm θ q (-u) = C.kTwoMethodENorm θ q u := by
  simp [kTwoMethodENorm_def]

/-! #### Exact Tonelli / layer-cake identity between `kInfMethodENorm` and `approxScaleENorm` -/

/-- **Exact Tonelli / layer-cake power identity (`0 < q < ∞`)**: for `0 < θ < 1`,
`s = (1 - θ) / θ`, and `τ = ENNReal.ofReal (θ * q.toReal)`,
`kInfMethodENorm θ q u ^ q.toReal = θ⁻¹ * approxScaleENorm s τ u ^ (θ * q.toReal)`. -/
theorem kInfMethodENorm_rpow_eq_approxScaleENorm {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    {q : ℝ≥0∞} (hq0 : q ≠ 0) (hqtop : q ≠ ∞) (u : C.SumType) :
    C.kInfMethodENorm θ q u ^ q.toReal =
      ENNReal.ofReal θ⁻¹ *
        C.approxScaleENorm ((1 - θ) / θ) (ENNReal.ofReal (θ * q.toReal)) u ^ (θ * q.toReal) := by
  set p := q.toReal
  have hp : 0 < p := ENNReal.toReal_pos hq0 hqtop
  set s := (1 - θ) / θ
  set τ := ENNReal.ofReal (θ * p)
  have hθp : 0 < θ * p := mul_pos hθ0 hp
  have hτ0 : τ ≠ 0 := (ENNReal.ofReal_pos.mpr hθp).ne'
  have hτtop : τ ≠ ∞ := ENNReal.ofReal_ne_top
  have hτ_toReal : τ.toReal = θ * p := ENNReal.toReal_ofReal hθp.le
  have hLHS : C.kInfMethodENorm θ q u ^ p =
      ∫⁻ v, (ENNReal.ofReal (v ^ (-θ)) * C.kInfFunctional v u) ^ p ∂TauCeti.multHaar := by
    simp only [kInfMethodENorm_def, hq0, hqtop, ↓reduceIte]
    rw [← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one]
  have hRHS : C.approxScaleENorm s τ u ^ (θ * p) =
      ∫⁻ lam, (ENNReal.ofReal (lam ^ s) * C.eFunctional lam u) ^ (θ * p) ∂TauCeti.multHaar := by
    rw [C.approxScaleENorm_of_ne_zero_ne_top s hτ0 hτtop, hτ_toReal,
      ← ENNReal.rpow_mul, one_div_mul_cancel hθp.ne', ENNReal.rpow_one]
  rw [hLHS, hRHS]
  let F : ℝ → ℝ → ℝ≥0∞ := fun v lam ↦
    {p' : ℝ × ℝ | ENNReal.ofReal p'.2 < ENNReal.ofReal p'.1 * C.eFunctional p'.2 u}.indicator
      (fun p' ↦ ENNReal.ofReal (p'.1 ^ (-θ * p)) * ENNReal.ofReal (p * p'.2 ^ p)) (v, lam)
  have hF_meas : Measurable (uncurry F) := by
    have hset : MeasurableSet
        {p' : ℝ × ℝ | ENNReal.ofReal p'.2 < ENNReal.ofReal p'.1 * C.eFunctional p'.2 u} :=
      measurableSet_lt (ENNReal.measurable_ofReal.comp measurable_snd)
        ((ENNReal.measurable_ofReal.comp measurable_fst).mul
          ((C.measurable_eFunctional u).comp measurable_snd))
    have hpow_lhs : Measurable (fun p' : ℝ × ℝ ↦ ENNReal.ofReal (p'.1 ^ (-θ * p))) :=
      ENNReal.measurable_ofReal.comp
        ((measurable_fst : Measurable (Prod.fst : ℝ × ℝ → ℝ)).pow_const (-θ * p))
    have hpow_rhs : Measurable (fun p' : ℝ × ℝ ↦ ENNReal.ofReal (p * p'.2 ^ p)) :=
      ENNReal.measurable_ofReal.comp
        (measurable_const.mul ((measurable_snd : Measurable (Prod.snd : ℝ × ℝ → ℝ)).pow_const p))
    exact (hpow_lhs.mul hpow_rhs).indicator hset
  have hstep1 : ∫⁻ v, (ENNReal.ofReal (v ^ (-θ)) * C.kInfFunctional v u) ^ p ∂TauCeti.multHaar =
      ∫⁻ v, ∫⁻ lam, F v lam ∂TauCeti.multHaar ∂TauCeti.multHaar := by
    refine lintegral_congr_ae ?_
    filter_upwards [TauCeti.ae_pos_multHaar] with v hv
    have hpow : (ENNReal.ofReal (v ^ (-θ))) ^ p = ENNReal.ofReal (v ^ (-θ * p)) := by
      rw [ENNReal.ofReal_rpow_of_pos (by positivity), ← Real.rpow_mul hv.le]
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le, hpow,
      ← layercake_multHaar_rpow hp (C.kInfFunctional v u),
      ← lintegral_const_mul _ (by
        exact (ENNReal.measurable_ofReal.comp (measurable_const.mul
          (measurable_id.pow_const p))).indicator
          (measurableSet_lt ENNReal.measurable_ofReal measurable_const))]
    refine lintegral_congr_ae ?_
    have hnull_eq :
        TauCeti.multHaar {lam : ℝ | ENNReal.ofReal lam = C.kInfFunctional v u} = 0 := by
      rcases eq_or_ne (C.kInfFunctional v u) 0 with hK0 | hK0
      · have hae_pos : ∀ᵐ lam ∂TauCeti.multHaar,
            lam ∉ {lam : ℝ | ENNReal.ofReal lam = C.kInfFunctional v u} := by
          filter_upwards [TauCeti.ae_pos_multHaar] with lam hlam
          change ENNReal.ofReal lam ≠ C.kInfFunctional v u
          rw [hK0]; exact (ENNReal.ofReal_pos.mpr hlam).ne'
        simpa [ae_iff] using hae_pos
      · refine measure_mono_null ?_ (multHaar_singleton (C.kInfFunctional v u).toReal)
        intro lam hlam
        change ENNReal.ofReal lam = C.kInfFunctional v u at hlam
        rcases le_or_gt lam 0 with hle | hgt
        · exfalso; apply hK0; rw [← hlam, ENNReal.ofReal_of_nonpos hle]
        · rw [mem_singleton_iff, ← hlam, ENNReal.toReal_ofReal hgt.le]
    filter_upwards [TauCeti.ae_pos_multHaar,
      (ae_iff.mpr (by simpa using hnull_eq :
        TauCeti.multHaar {lam : ℝ | ¬ (ENNReal.ofReal lam ≠ C.kInfFunctional v u)} = 0))]
      with lam hlam hne
    by_cases hlt : ENNReal.ofReal lam < C.kInfFunctional v u
    · have hlt2 := C.ofReal_lt_mul_eFunctional_of_lt_kInfFunctional hv hlam hlt
      simp [F, hlt, hlt2]
    · have hnot : ¬ (ENNReal.ofReal lam < ENNReal.ofReal v * C.eFunctional lam u) := by
        intro hlt2
        have hle := C.ofReal_le_kInfFunctional_of_lt_mul_eFunctional hlt2
        exact hlt (lt_of_le_of_ne hle hne)
      simp [F, hlt, hnot]
  have hton : ∫⁻ v, ∫⁻ lam, F v lam ∂TauCeti.multHaar ∂TauCeti.multHaar =
      ∫⁻ lam, ∫⁻ v, F v lam ∂TauCeti.multHaar ∂TauCeti.multHaar :=
    lintegral_lintegral_swap hF_meas.aemeasurable
  have hstep2 : ∫⁻ lam, ∫⁻ v, F v lam ∂TauCeti.multHaar ∂TauCeti.multHaar =
      ENNReal.ofReal θ⁻¹ *
        ∫⁻ lam, (ENNReal.ofReal (lam ^ s) * C.eFunctional lam u) ^ (θ * p) ∂TauCeti.multHaar := by
    have hmeas_int : Measurable
        (fun lam : ℝ ↦ (ENNReal.ofReal (lam ^ s) * C.eFunctional lam u) ^ (θ * p)) :=
      ((ENNReal.measurable_ofReal.comp (measurable_id.pow_const s)).mul
        (C.measurable_eFunctional u)).pow_const (θ * p)
    rw [← lintegral_const_mul _ hmeas_int]
    refine lintegral_congr_ae ?_
    filter_upwards [TauCeti.ae_pos_multHaar] with lam hlam
    set E := C.eFunctional lam u
    rcases eq_or_ne E 0 with hE0 | hE0
    · have hae : ∀ᵐ v ∂TauCeti.multHaar, F v lam = 0 := by
        filter_upwards [TauCeti.ae_pos_multHaar] with v _
        have hnot : ¬ (ENNReal.ofReal lam < ENNReal.ofReal v * C.eFunctional lam u) := by
          change ¬ (ENNReal.ofReal lam < ENNReal.ofReal v * E)
          rw [hE0, mul_zero]; exact not_lt_zero
        simp [F, hnot]
      rw [lintegral_congr_ae hae, lintegral_zero]
      change 0 = ENNReal.ofReal θ⁻¹ * (ENNReal.ofReal (lam ^ s) * E) ^ (θ * p)
      rw [hE0, mul_zero, ENNReal.zero_rpow_of_pos hθp, mul_zero]
    rcases eq_or_ne E ∞ with hEtop | hEtop
    · have hae : ∀ᵐ v ∂TauCeti.multHaar,
          F v lam = ENNReal.ofReal (p * lam ^ p) * ENNReal.ofReal (v ^ (-θ * p)) := by
        filter_upwards [TauCeti.ae_pos_multHaar] with v hv
        have hv0 : ENNReal.ofReal v ≠ 0 := (ENNReal.ofReal_pos.mpr hv).ne'
        have hlt : ENNReal.ofReal lam < ENNReal.ofReal v * C.eFunctional lam u := by
          change ENNReal.ofReal lam < ENNReal.ofReal v * E
          rw [hEtop, ENNReal.mul_top hv0]; exact ENNReal.ofReal_lt_top
        simp [F, hlt, mul_comm]
      have hdiv : ∫⁻ v, ENNReal.ofReal (v ^ (-θ * p)) ∂TauCeti.multHaar = ∞ := by
        rw [eq_top_iff]
        have hle_tot : ∫⁻ v in Ioc (0 : ℝ) 1, ENNReal.ofReal (v ^ (-θ * p)) ∂TauCeti.multHaar ≤
            ∫⁻ v, ENNReal.ofReal (v ^ (-θ * p)) ∂TauCeti.multHaar := setLIntegral_le_lintegral _ _
        refine le_trans ?_ hle_tot
        by_contra! hlt
        set Y := ∫⁻ v in Ioc (0 : ℝ) 1, ENNReal.ofReal (v ^ (-θ * p)) ∂TauCeti.multHaar
        have hYtop : Y ≠ ∞ := hlt.ne
        have hsub : ∀ δ : ℝ, 0 < δ → δ < 1 →
            ENNReal.ofReal ((δ ^ (-θ * p) - 1) * (θ * p)⁻¹) ≤ Y := by
          intro δ hδ0 hδ1
          have hIoi : Ioi δ ∩ Iic 1 ⊆ Ioc (0 : ℝ) 1 := fun x hx ↦ ⟨hδ0.trans hx.1, hx.2⟩
          have h1 := lintegral_Ioi_rpow_neg_multHaar hδ0 hθp
          have h2 := lintegral_Ioi_rpow_neg_multHaar one_pos hθp
          have hdisj : Disjoint (Ioi δ ∩ Iic 1) (Ioi 1) :=
            Set.disjoint_left.mpr fun _ hx h1 ↦ not_le_of_gt h1 hx.2
          have hunion : (Ioi δ ∩ Iic 1) ∪ Ioi 1 = Ioi δ := by
            ext x; simp only [mem_union, mem_inter_iff, mem_Ioi, mem_Iic]
            constructor
            · rintro (⟨hx, _⟩ | hx) <;> linarith
            · intro hx; rcases le_or_gt x 1 with h | h <;> [exact Or.inl ⟨hx, h⟩; exact Or.inr h]
          have hsplit : ∫⁻ v in Ioi δ, ENNReal.ofReal (v ^ (-(θ * p))) ∂TauCeti.multHaar =
              (∫⁻ v in Ioi δ ∩ Iic 1, ENNReal.ofReal (v ^ (-(θ * p))) ∂TauCeti.multHaar) +
                ∫⁻ v in Ioi 1, ENNReal.ofReal (v ^ (-(θ * p))) ∂TauCeti.multHaar := by
            have hlin := lintegral_union (μ := TauCeti.multHaar)
              (f := fun v ↦ ENNReal.ofReal (v ^ (-(θ * p)))) measurableSet_Ioi hdisj
            simpa [hunion] using hlin
          have hfin : ∫⁻ v in Ioi 1, ENNReal.ofReal (v ^ (-(θ * p))) ∂TauCeti.multHaar ≠ ∞ := by
            rw [h2]; exact ENNReal.ofReal_ne_top
          have heq_sub : ∫⁻ v in Ioi δ ∩ Iic 1, ENNReal.ofReal (v ^ (-θ * p)) ∂TauCeti.multHaar =
              ENNReal.ofReal ((δ ^ (-θ * p) - 1) * (θ * p)⁻¹) := by
            have hsub' := ENNReal.eq_sub_of_add_eq hfin hsplit.symm
            rw [h1, h2] at hsub'
            simp only [show -(θ * p) = -θ * p by ring] at hsub' ⊢
            rw [hsub', ← ENNReal.ofReal_sub _ (by positivity)]
            congr 1; simp only [Real.one_rpow, one_mul]; ring
          exact heq_sub.symm.le.trans (lintegral_mono_set hIoi)
        set A := (Y.toReal + 1) * (θ * p) + 1
        have hA1 : 1 < A := by
          dsimp [A]; nlinarith [(ENNReal.toReal_nonneg : 0 ≤ Y.toReal)]
        set δ := A ^ (-(1 / (θ * p)))
        have hδ0 : 0 < δ := by positivity
        have hδ1 : δ < 1 := Real.rpow_lt_one_of_one_lt_of_neg hA1 (neg_lt_zero.mpr (by positivity))
        have hδpow : δ ^ (-θ * p) = A := by
          dsimp [δ]; rw [← Real.rpow_mul (by positivity)]
          have hexp : -(1 / (θ * p)) * (-θ * p) = 1 := by field_simp [hθp.ne']
          rw [hexp, Real.rpow_one]
        have hval : (δ ^ (-θ * p) - 1) * (θ * p)⁻¹ = Y.toReal + 1 := by
          rw [hδpow]; dsimp [A]; field_simp [hθp.ne']; ring
        have hy_lt : Y < ENNReal.ofReal ((δ ^ (-θ * p) - 1) * (θ * p)⁻¹) := by
          rw [hval]; conv_lhs => rw [← ENNReal.ofReal_toReal hYtop]
          exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith)
        exact (hy_lt.trans_le (hsub δ hδ0 hδ1)).false
      have hLHS_top : ∫⁻ v, F v lam ∂TauCeti.multHaar = ∞ := by
        rw [lintegral_congr_ae hae, lintegral_const_mul _ (by fun_prop), hdiv,
          ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne']
      have hRHS_top : ENNReal.ofReal θ⁻¹ * (ENNReal.ofReal (lam ^ s) * E) ^ (θ * p) = ∞ := by
        rw [hEtop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne',
          ENNReal.top_rpow_of_pos hθp, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne']
      rw [hLHS_top, hRHS_top]
    · set e := E.toReal
      have he : 0 < e := ENNReal.toReal_pos hE0 hEtop
      have hE_eq : E = ENNReal.ofReal e := (ENNReal.ofReal_toReal hEtop).symm
      set c := lam / e
      have hc : 0 < c := div_pos hlam he
      have hae : ∀ᵐ v ∂TauCeti.multHaar,
          F v lam = (Ioi c).indicator
            (fun v ↦ ENNReal.ofReal (p * lam ^ p) * ENNReal.ofReal (v ^ (-(θ * p)))) v := by
        filter_upwards [TauCeti.ae_pos_multHaar] with v hv
        have hlt_iff : ENNReal.ofReal lam < ENNReal.ofReal v * E ↔ c < v := by
          rw [hE_eq, ← ENNReal.ofReal_mul hv.le, ENNReal.ofReal_lt_ofReal_iff (mul_pos hv he)]
          dsimp [c]; exact (div_lt_iff₀ he).symm
        by_cases hm : c < v
        · have hm' : ENNReal.ofReal lam < ENNReal.ofReal v * C.eFunctional lam u := hlt_iff.mpr hm
          simp [F, hm', hm, mul_comm]
        · have hm' : ¬ (ENNReal.ofReal lam < ENNReal.ofReal v * C.eFunctional lam u) :=
            mt hlt_iff.mp hm
          simp [F, hm', hm]
      rw [lintegral_congr_ae hae, lintegral_indicator measurableSet_Ioi,
        lintegral_const_mul _ (by fun_prop), lintegral_Ioi_rpow_neg_multHaar hc hθp,
        ← ENNReal.ofReal_mul (by positivity)]
      change ENNReal.ofReal ((p * lam ^ p) * (c ^ (-(θ * p)) * (θ * p)⁻¹)) =
        ENNReal.ofReal θ⁻¹ * (ENNReal.ofReal (lam ^ s) * E) ^ (θ * p)
      rw [hE_eq, ← ENNReal.ofReal_mul (Real.rpow_nonneg hlam.le s),
        ENNReal.ofReal_rpow_of_pos (mul_pos (Real.rpow_pos_of_pos hlam s) he),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      have hpow_c : c ^ (-(θ * p)) = lam ^ (-(θ * p)) * e ^ (θ * p) := by
        dsimp [c]; rw [div_eq_mul_inv, Real.mul_rpow hlam.le (inv_pos.mpr he).le,
          Real.inv_rpow he.le, Real.rpow_neg he.le, inv_inv]
      have hpow_lam : lam ^ p * lam ^ (-(θ * p)) = (lam ^ s) ^ (θ * p) := by
        rw [← Real.rpow_add hlam, ← Real.rpow_mul hlam.le]
        congr 1; dsimp [s]; field_simp [hθ0.ne']; ring
      rw [hpow_c, Real.mul_rpow (Real.rpow_pos_of_pos hlam s).le he.le]
      calc (p * lam ^ p) * (lam ^ (-(θ * p)) * e ^ (θ * p) * (θ * p)⁻¹)
          = (p * (θ * p)⁻¹) * ((lam ^ p * lam ^ (-(θ * p))) * e ^ (θ * p)) := by ring
        _ = θ⁻¹ * ((lam ^ s) ^ (θ * p) * e ^ (θ * p)) := by
            rw [hpow_lam]; congr 1; field_simp [hp.ne', hθ0.ne']
  exact hstep1.trans (hton.trans hstep2)

end Scales

end GroupCouple

end Interpolation
