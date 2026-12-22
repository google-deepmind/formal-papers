/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.MeasureTheory.Function.L2Space
public import PaperLib.Analysis.Sobolev.GagliardoWsp

import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Hilbertian Fractional Gagliardo--Slobodeckij Spaces `H^s(Ω)`: Carrier and Completeness

This module defines the Hilbertian fractional Sobolev (Gagliardo--Slobodeckij) space
`H^s(Ω) = W^{s,2}(Ω)` on arbitrary subsets `Ω` of a finite-dimensional real inner product space `E`
equipped with Lebesgue volume `volume` (`n = Module.finrank ℝ E`).

Using the finite-everywhere interaction weight `w_s(x, y) = ‖x - y‖ ^ (-(n + 2 * s))` and the
weighted product measure `gagliardoProdMeasure s Ω` on `E × E`, every equivalence class
`u ∈ H^s(Ω)` admits a well-defined pairwise difference class
`GagliardoH.diffLp u ∈ L²(gagliardoProdMeasure s Ω)`. Pulling back the Hilbertian norm and inner
product along the injective difference-graph map `u ↦ (u.toLp, GagliardoH.diffLp u)` into
`L²(Ω) ×₂ L²(gagliardoProdMeasure s Ω)` endows `GagliardoH s Ω` with an unconditional real Hilbert
space structure (`NormedAddCommGroup`, `InnerProductSpace ℝ`, `CompleteSpace`).

## Main declarations

* `MeasureTheory.gagliardoHSubmodule`, `MeasureTheory.GagliardoH`: submodule of `L²(Ω)` of finite
  quadratic Gagliardo energy and the bundled Hilbertian carrier `H^s(Ω)`.
* `MeasureTheory.gagliardoWeight`, `MeasureTheory.gagliardoProdMeasure`,
  `MeasureTheory.GagliardoH.diffLp`: diagonal-finite interaction weight, weighted product measure
  on `E × E`, and linear pairwise difference operator into `L²(gagliardoProdMeasure s Ω)`.
* `MeasureTheory.GagliardoH.jetₗ`, `MeasureTheory.GagliardoH.jetₗᵢ`,
  `MeasureTheory.GagliardoH.instNormedAddCommGroup`,
  `MeasureTheory.GagliardoH.instInnerProductSpace`, `MeasureTheory.GagliardoH.instCompleteSpace`:
  linear isometric difference-graph embedding and real Hilbert space structure on `H^s(Ω)`.

## References

* Hafida Abbas, Abdelhalim Azzouz, Gauhar Rahman, Khidir Shaib Mohamed, *A fractional
  variational problem on a continuous-discrete time scale: coercivity and weak solvability*,
  arXiv:2603.14178 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace MeasureTheory

open Filter Metric Module Set TauCeti TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal Topology

/-! ### Submodule and carrier `GagliardoH s Ω` -/

section Carrier

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The `ℝ`-submodule of `L²(Ω)` consisting of equivalence classes with finite quadratic Gagliardo
energy on `Ω`. -/
def gagliardoHSubmodule (s : ℝ) (Ω : Set E) : Submodule ℝ (Lp ℝ 2 (volume.restrict Ω)) where
  carrier := {v | gagliardoEnergy 2 s Ω v ≠ ⊤}
  zero_mem' := by
    change gagliardoEnergy 2 s Ω (0 : Lp ℝ 2 (volume.restrict Ω)) ≠ ⊤
    rw [gagliardoEnergy_congr_ae (Lp.coeFn_zero ℝ 2 (volume.restrict Ω)),
      gagliardoEnergy_zero two_pos]
    exact ENNReal.zero_ne_top
  add_mem' {u v} hu hv := by
    change gagliardoEnergy 2 s Ω (u + v : Lp ℝ 2 (volume.restrict Ω)) ≠ ⊤
    rw [gagliardoEnergy_congr_ae (Lp.coeFn_add u v)]
    refine ne_top_of_le_ne_top ?_
      (gagliardoEnergy_add_le one_le_two s Ω (Lp.aestronglyMeasurable u).aemeasurable)
    exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg zero_le_two (by norm_num))
      (ENNReal.add_ne_top.mpr ⟨hu, hv⟩)
  smul_mem' c {u} hu := by
    change gagliardoEnergy 2 s Ω (c • u : Lp ℝ 2 (volume.restrict Ω)) ≠ ⊤
    rw [gagliardoEnergy_congr_ae (Lp.coeFn_smul c u), gagliardoEnergy_smul zero_le_two]
    exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg zero_le_two eNorm_lt_top.ne) hu

/-- Unfolding lemma for membership in `MeasureTheory.gagliardoHSubmodule`. -/
theorem gagliardoHSubmodule_def (s : ℝ) (Ω : Set E) (v : Lp ℝ 2 (volume.restrict Ω)) :
    v ∈ gagliardoHSubmodule s Ω ↔ gagliardoEnergy 2 s Ω v ≠ ⊤ := by
  rfl

@[simp, grind =]
theorem mem_gagliardoHSubmodule_iff (s : ℝ) (Ω : Set E) (v : Lp ℝ 2 (volume.restrict Ω)) :
    v ∈ gagliardoHSubmodule s Ω ↔ gagliardoEnergy 2 s Ω v ≠ ⊤ := by
  rfl

/-- The Hilbertian fractional Gagliardo--Slobodeckij Sobolev space `H^s(Ω) = W^{s,2}(Ω)` on a
subset `Ω ⊆ E`, realized as equivalence classes in `L²(Ω)` with finite quadratic Gagliardo
energy. -/
@[ext]
structure GagliardoH (s : ℝ) (Ω : Set E) where
  /-- Underlying `L²(Ω)` equivalence class. -/
  toLp : Lp ℝ 2 (volume.restrict Ω)
  /-- Finiteness of the quadratic Gagliardo energy on `Ω`. -/
  gagliardoEnergy_ne_top' : gagliardoEnergy 2 s Ω toLp ≠ ⊤

namespace GagliardoH

/-- Injectivity of `MeasureTheory.GagliardoH.toLp`. -/
theorem toLp_injective {s : ℝ} {Ω : Set E} :
    Function.Injective (toLp : GagliardoH s Ω → Lp ℝ 2 (volume.restrict Ω)) :=
  fun _ _ h ↦ GagliardoH.ext h

@[simp, grind =]
theorem toLp_inj {s : ℝ} {Ω : Set E} {u v : GagliardoH s Ω} : u.toLp = v.toLp ↔ u = v :=
  toLp_injective.eq_iff

/-- Every `u : GagliardoH s Ω` has a representative belonging to `TauCeti.MemWsp 2 s Ω`. -/
theorem memWsp {s : ℝ} {Ω : Set E} (u : GagliardoH s Ω) : MemWsp 2 s Ω u.toLp := by
  rw [memWsp_iff, ENNReal.ofReal_ofNat]
  exact ⟨Lp.memLp u.toLp, u.gagliardoEnergy_ne_top'⟩

/-- Zero element of `GagliardoH s Ω`. -/
instance instZero {s : ℝ} {Ω : Set E} : Zero (GagliardoH s Ω) :=
  ⟨⟨0, (mem_gagliardoHSubmodule_iff s Ω 0).mp (gagliardoHSubmodule s Ω).zero_mem⟩⟩

/-- Default inhabitant of `GagliardoH s Ω`. -/
instance instInhabited {s : ℝ} {Ω : Set E} : Inhabited (GagliardoH s Ω) := ⟨0⟩

/-- Addition on `GagliardoH s Ω`. -/
instance instAdd {s : ℝ} {Ω : Set E} : Add (GagliardoH s Ω) :=
  ⟨fun u v ↦ ⟨u.toLp + v.toLp, (mem_gagliardoHSubmodule_iff s Ω _).mp
    ((gagliardoHSubmodule s Ω).add_mem
      ((mem_gagliardoHSubmodule_iff s Ω _).mpr u.gagliardoEnergy_ne_top')
      ((mem_gagliardoHSubmodule_iff s Ω _).mpr v.gagliardoEnergy_ne_top'))⟩⟩

/-- Negation on `GagliardoH s Ω`. -/
instance instNeg {s : ℝ} {Ω : Set E} : Neg (GagliardoH s Ω) :=
  ⟨fun u ↦ ⟨-u.toLp, (mem_gagliardoHSubmodule_iff s Ω _).mp
    ((gagliardoHSubmodule s Ω).neg_mem
        ((mem_gagliardoHSubmodule_iff s Ω _).mpr u.gagliardoEnergy_ne_top'))⟩⟩

/-- Subtraction on `GagliardoH s Ω`. -/
instance instSub {s : ℝ} {Ω : Set E} : Sub (GagliardoH s Ω) :=
  ⟨fun u v ↦ ⟨u.toLp - v.toLp, (mem_gagliardoHSubmodule_iff s Ω _).mp
    ((gagliardoHSubmodule s Ω).sub_mem
      ((mem_gagliardoHSubmodule_iff s Ω _).mpr u.gagliardoEnergy_ne_top')
      ((mem_gagliardoHSubmodule_iff s Ω _).mpr v.gagliardoEnergy_ne_top'))⟩⟩

/-- Natural-number scalar multiplication on `GagliardoH s Ω`. -/
instance instSMulNat {s : ℝ} {Ω : Set E} : SMul ℕ (GagliardoH s Ω) :=
  ⟨fun n u ↦ ⟨n • u.toLp, (mem_gagliardoHSubmodule_iff s Ω _).mp
    ((gagliardoHSubmodule s Ω).nsmul_mem
        ((mem_gagliardoHSubmodule_iff s Ω _).mpr u.gagliardoEnergy_ne_top') n)⟩⟩

/-- Integer scalar multiplication on `GagliardoH s Ω`. -/
instance instSMulInt {s : ℝ} {Ω : Set E} : SMul ℤ (GagliardoH s Ω) :=
  ⟨fun z u ↦ ⟨z • u.toLp, (mem_gagliardoHSubmodule_iff s Ω _).mp
    ((gagliardoHSubmodule s Ω).toAddSubgroup.zsmul_mem
      ((mem_gagliardoHSubmodule_iff s Ω _).mpr u.gagliardoEnergy_ne_top') z)⟩⟩

/-- Real scalar multiplication on `GagliardoH s Ω`. -/
instance instSMulReal {s : ℝ} {Ω : Set E} : SMul ℝ (GagliardoH s Ω) :=
  ⟨fun c u ↦ ⟨c • u.toLp, (mem_gagliardoHSubmodule_iff s Ω _).mp
    ((gagliardoHSubmodule s Ω).smul_mem c
        ((mem_gagliardoHSubmodule_iff s Ω _).mpr u.gagliardoEnergy_ne_top'))⟩⟩

@[simp, grind =] theorem toLp_zero {s : ℝ} {Ω : Set E} : (0 : GagliardoH s Ω).toLp = 0 := by rfl

@[simp, grind =] theorem toLp_add {s : ℝ} {Ω : Set E} (u v : GagliardoH s Ω) :
    (u + v).toLp = u.toLp + v.toLp := by rfl

@[simp, grind =] theorem toLp_neg {s : ℝ} {Ω : Set E} (u : GagliardoH s Ω) :
    (-u).toLp = -u.toLp := by rfl

@[simp, grind =] theorem toLp_sub {s : ℝ} {Ω : Set E} (u v : GagliardoH s Ω) :
    (u - v).toLp = u.toLp - v.toLp := by rfl

@[simp, grind =] theorem toLp_nsmul {s : ℝ} {Ω : Set E} (n : ℕ) (u : GagliardoH s Ω) :
    (n • u).toLp = n • u.toLp := by rfl

@[simp, grind =] theorem toLp_zsmul {s : ℝ} {Ω : Set E} (z : ℤ) (u : GagliardoH s Ω) :
    (z • u).toLp = z • u.toLp := by rfl

@[simp, grind =] theorem toLp_smul {s : ℝ} {Ω : Set E} (c : ℝ) (u : GagliardoH s Ω) :
    (c • u).toLp = c • u.toLp := by rfl

/-- Additive commutative group structure on `GagliardoH s Ω`. -/
instance instAddCommGroup {s : ℝ} {Ω : Set E} : AddCommGroup (GagliardoH s Ω) :=
  toLp_injective.addCommGroup toLp rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Real vector space structure on `GagliardoH s Ω`. -/
instance instModuleReal {s : ℝ} {Ω : Set E} : Module ℝ (GagliardoH s Ω) :=
  Function.Injective.module ℝ ⟨⟨toLp, rfl⟩, fun _ _ ↦ rfl⟩ toLp_injective (fun _ _ ↦ rfl)

/-- Linear projection `GagliardoH s Ω →ₗ[ℝ] Lp ℝ 2 (volume.restrict Ω)`. -/
def toLpₗ (s : ℝ) (Ω : Set E) : GagliardoH s Ω →ₗ[ℝ] Lp ℝ 2 (volume.restrict Ω) where
  toFun := toLp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp, grind =]
theorem toLpₗ_apply (s : ℝ) (Ω : Set E) (u : GagliardoH s Ω) : toLpₗ s Ω u = u.toLp := by rfl

/-- Canonical `ℝ`-linear equivalence between `GagliardoH s Ω` and `gagliardoHSubmodule s Ω`. -/
def equivSubmodule (s : ℝ) (Ω : Set E) : GagliardoH s Ω ≃ₗ[ℝ] gagliardoHSubmodule s Ω where
  toFun u := ⟨u.toLp, (mem_gagliardoHSubmodule_iff s Ω _).mpr u.gagliardoEnergy_ne_top'⟩
  invFun v := ⟨v.val, (mem_gagliardoHSubmodule_iff s Ω _).mp v.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp, grind =]
theorem coe_equivSubmodule (s : ℝ) (Ω : Set E) (u : GagliardoH s Ω) :
    (equivSubmodule s Ω u : Lp ℝ 2 (volume.restrict Ω)) = u.toLp := by rfl

@[simp, grind =]
theorem equivSubmodule_symm_toLp (s : ℝ) (Ω : Set E) (v : gagliardoHSubmodule s Ω) :
    ((equivSubmodule s Ω).symm v).toLp = v.val := by rfl

end GagliardoH

end Carrier

/-! ### Pairwise difference measure, `diffLp`, and Hilbert space structure -/

section Weight

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Diagonal-finite Gagliardo interaction weight on `E × E` of order `s`:
`ENNReal.ofReal (‖z.1 - z.2‖ ^ (-(finrank ℝ E + 2 * s)))`. -/
def gagliardoWeight (s : ℝ) (z : E × E) : ℝ≥0∞ :=
  ENNReal.ofReal (‖z.1 - z.2‖ ^ (-((Module.finrank ℝ E : ℝ) + 2 * s)))

/-- Unfolding lemma for `MeasureTheory.gagliardoWeight`. -/
theorem gagliardoWeight_def (s : ℝ) (z : E × E) :
    gagliardoWeight s z =
      ENNReal.ofReal (‖z.1 - z.2‖ ^ (-((Module.finrank ℝ E : ℝ) + 2 * s))) := by rfl

/-- `MeasureTheory.gagliardoWeight` is strictly less than `⊤` at every point of `E × E`. -/
theorem gagliardoWeight_lt_top (s : ℝ) (z : E × E) : gagliardoWeight s z < ⊤ :=
  ENNReal.ofReal_lt_top

@[simp, grind =]
theorem toReal_gagliardoWeight (s : ℝ) (z : E × E) :
    (gagliardoWeight s z).toReal = ‖z.1 - z.2‖ ^ (-((Module.finrank ℝ E : ℝ) + 2 * s)) :=
  ENNReal.toReal_ofReal (Real.rpow_nonneg (norm_nonneg _) _)

/-- Pointwise identity identifying the `ℝ≥0∞` Gagliardo integrand with multiplication by
`MeasureTheory.gagliardoWeight` everywhere on `E × E` (including the diagonal `x = y`). -/
private theorem enorm_sub_sq_div_eq_mul_gagliardoWeight (s : ℝ) (u : E → ℝ) (x y : E) :
    ‖u x - u y‖ₑ ^ (2 : ℝ) / ‖x - y‖ₑ ^ ((Module.finrank ℝ E : ℝ) + 2 * s) =
      gagliardoWeight s (x, y) * ‖u x - u y‖ₑ ^ (2 : ℝ) := by
  rcases eq_or_ne x y with rfl | hxy
  · simp [ENNReal.zero_rpow_of_pos two_pos]
  · have hpos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
    have hrpow_pos : 0 < ‖x - y‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s) :=
      Real.rpow_pos_of_pos hpos _
    rw [div_eq_mul_inv, mul_comm, gagliardoWeight_def, Real.rpow_neg hpos.le,
      ENNReal.ofReal_inv_of_pos hrpow_pos, ← ofReal_norm, ENNReal.ofReal_rpow_of_pos hpos]

end Weight

section HilbertStructure

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Borel measurability of `MeasureTheory.gagliardoWeight`. -/
theorem measurable_gagliardoWeight (s : ℝ) : Measurable (gagliardoWeight s : E × E → ℝ≥0∞) := by
  unfold gagliardoWeight
  fun_prop

/-- Symmetric Gagliardo product measure on `E × E`, obtained by weighting
`(volume.restrict Ω).prod (volume.restrict Ω)` by `MeasureTheory.gagliardoWeight s`. -/
def gagliardoProdMeasure (s : ℝ) (Ω : Set E) : Measure (E × E) :=
  ((volume.restrict Ω).prod (volume.restrict Ω)).withDensity (gagliardoWeight s)

/-- Unfolding lemma for `MeasureTheory.gagliardoProdMeasure`. -/
theorem gagliardoProdMeasure_def (s : ℝ) (Ω : Set E) :
    gagliardoProdMeasure s Ω =
      ((volume.restrict Ω).prod (volume.restrict Ω)).withDensity (gagliardoWeight s) := by rfl

/-- `MeasureTheory.gagliardoProdMeasure` is absolutely continuous with respect to
`(volume.restrict Ω).prod (volume.restrict Ω)`. -/
theorem gagliardoProdMeasure_absolutelyContinuous (s : ℝ) (Ω : Set E) :
    gagliardoProdMeasure s Ω ≪ (volume.restrict Ω).prod (volume.restrict Ω) :=
  withDensity_absolutelyContinuous _ _

/-- Lifting an `volume.restrict Ω`-a.e. predicate to both coordinates under
`gagliardoProdMeasure s Ω`. -/
theorem ae_gagliardoProdMeasure_of_ae_restrict {s : ℝ} {Ω : Set E} {P : E → Prop}
    (hP : ∀ᵐ x ∂volume.restrict Ω, P x) :
    ∀ᵐ z ∂gagliardoProdMeasure s Ω, P z.1 ∧ P z.2 :=
  gagliardoProdMeasure_absolutelyContinuous s Ω
    ((Measure.quasiMeasurePreserving_fst.ae hP).and (Measure.quasiMeasurePreserving_snd.ae hP))

/-- Lower Lebesgue integral of the squared pairwise difference against `gagliardoProdMeasure` equals
`TauCeti.gagliardoEnergy 2 s Ω u`. -/
theorem lintegral_enorm_sub_sq_gagliardoProdMeasure {s : ℝ} {Ω : Set E} {u : E → ℝ}
    (hu : AEMeasurable u (volume.restrict Ω)) :
    ∫⁻ z : E × E, ‖u z.1 - u z.2‖ₑ ^ (2 : ℝ) ∂gagliardoProdMeasure s Ω =
      gagliardoEnergy 2 s Ω u := by
  have hu_eq : u =ᵐ[volume.restrict Ω] hu.mk u := hu.ae_eq_mk
  have hcongr : ∫⁻ z : E × E, ‖u z.1 - u z.2‖ₑ ^ (2 : ℝ) ∂gagliardoProdMeasure s Ω =
      ∫⁻ z : E × E, ‖hu.mk u z.1 - hu.mk u z.2‖ₑ ^ (2 : ℝ) ∂gagliardoProdMeasure s Ω := by
    refine lintegral_congr_ae ?_
    filter_upwards [ae_gagliardoProdMeasure_of_ae_restrict hu_eq] with z ⟨hz1, hz2⟩
    rw [hz1, hz2]
  rw [hcongr, gagliardoEnergy_congr_ae hu_eq]
  generalize hu' : hu.mk u = u'
  have hu'_m : Measurable u' := hu' ▸ hu.measurable_mk
  have hg_m : Measurable (fun z : E × E ↦ ‖u' z.1 - u' z.2‖ₑ ^ (2 : ℝ)) :=
    (((hu'_m.comp measurable_fst).sub (hu'_m.comp measurable_snd)).eNorm).pow_const 2
  rw [gagliardoProdMeasure_def,
    lintegral_withDensity_eq_lintegral_mul₀ (measurable_gagliardoWeight s).aemeasurable
      hg_m.aemeasurable,
    lintegral_prod _ ((measurable_gagliardoWeight s).mul hg_m).aemeasurable,
    gagliardoEnergy_def]
  exact lintegral_congr fun x ↦ lintegral_congr fun y ↦
    (enorm_sub_sq_div_eq_mul_gagliardoWeight s u' x y).symm

namespace GagliardoH

/-- Strong measurability of `(x, y) ↦ u.toLp x - u.toLp y` under `gagliardoProdMeasure s Ω`. -/
theorem aestronglyMeasurable_diff {s : ℝ} {Ω : Set E} (u : GagliardoH s Ω) :
    AEStronglyMeasurable (fun z : E × E ↦ u.toLp z.1 - u.toLp z.2) (gagliardoProdMeasure s Ω) := by
  have hm := (Lp.aestronglyMeasurable u.toLp).aemeasurable
  have hmk : Measurable (fun z : E × E ↦ hm.mk u.toLp z.1 - hm.mk u.toLp z.2) :=
    (hm.measurable_mk.comp measurable_fst).sub (hm.measurable_mk.comp measurable_snd)
  refine hmk.aestronglyMeasurable.congr ?_
  filter_upwards [ae_gagliardoProdMeasure_of_ae_restrict hm.ae_eq_mk] with z ⟨hz1, hz2⟩
  rw [hz1, hz2]

/-- For every `u : GagliardoH s Ω`, the pairwise difference `(x, y) ↦ u.toLp x - u.toLp y` belongs
to `L²(gagliardoProdMeasure s Ω)`. -/
theorem memLp_diff {s : ℝ} {Ω : Set E} (u : GagliardoH s Ω) :
    MemLp (fun z : E × E ↦ u.toLp z.1 - u.toLp z.2) 2 (gagliardoProdMeasure s Ω) := by
  rw [memLp_iff_lintegral_rpow_eNorm_lt_top two_ne_zero ENNReal.ofNat_ne_top
      u.aestronglyMeasurable_diff,
    ENNReal.toReal_ofNat,
    lintegral_enorm_sub_sq_gagliardoProdMeasure (Lp.aestronglyMeasurable u.toLp).aemeasurable]
  exact u.gagliardoEnergy_ne_top'.lt_top

/-- The `ℝ`-linear pairwise difference operator
`GagliardoH s Ω →ₗ[ℝ] Lp ℝ 2 (gagliardoProdMeasure s Ω)` sending `u` to the equivalence class of
`(x, y) ↦ u.toLp x - u.toLp y`. -/
def diffLp {s : ℝ} {Ω : Set E} : GagliardoH s Ω →ₗ[ℝ] Lp ℝ 2 (gagliardoProdMeasure s Ω) where
  toFun u := u.memLp_diff.toLp (fun z ↦ u.toLp z.1 - u.toLp z.2)
  map_add' u v := by
    apply Lp.ext
    filter_upwards [(u + v).memLp_diff.coeFn_toLp,
      Lp.coeFn_add (u.memLp_diff.toLp _) (v.memLp_diff.toLp _),
      u.memLp_diff.coeFn_toLp, v.memLp_diff.coeFn_toLp,
      ae_gagliardoProdMeasure_of_ae_restrict (Lp.coeFn_add u.toLp v.toLp)]
      with z hzuv hadd hzu hzv ⟨hx, hy⟩
    rw [hzuv, hadd, Pi.add_apply, hzu, hzv, toLp_add, hx, hy]
    simp only [Pi.add_apply]
    ring
  map_smul' c u := by
    apply Lp.ext
    filter_upwards [(c • u).memLp_diff.coeFn_toLp,
      Lp.coeFn_smul c (u.memLp_diff.toLp _), u.memLp_diff.coeFn_toLp,
      ae_gagliardoProdMeasure_of_ae_restrict (Lp.coeFn_smul c u.toLp)]
      with z hzcu hsmul hzu ⟨hx, hy⟩
    rw [hzcu, RingHom.id_apply, hsmul, Pi.smul_apply, smul_eq_mul, hzu, toLp_smul, hx, hy]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring

/-- Almost-everywhere evaluation of `GagliardoH.diffLp u` on `gagliardoProdMeasure s Ω`. -/
theorem coeFn_diffLp {s : ℝ} {Ω : Set E} (u : GagliardoH s Ω) :
    (diffLp u : E × E → ℝ) =ᵐ[gagliardoProdMeasure s Ω] fun z ↦ u.toLp z.1 - u.toLp z.2 :=
  u.memLp_diff.coeFn_toLp

/-- The injective `ℝ`-linear difference-graph map embedding `GagliardoH s Ω` into
`WithLp 2 (Lp ℝ 2 (volume.restrict Ω) × Lp ℝ 2 (gagliardoProdMeasure s Ω))`. -/
def jetₗ (s : ℝ) (Ω : Set E) :
    GagliardoH s Ω →ₗ[ℝ]
      WithLp 2 (Lp ℝ 2 (volume.restrict Ω) × Lp ℝ 2 (gagliardoProdMeasure s Ω)) where
  toFun u := WithLp.toLp 2 (u.toLp, diffLp u)
  map_add' _ _ := WithLp.ofLp_injective 2 (by simp [map_add])
  map_smul' _ _ := WithLp.ofLp_injective 2 (by simp [map_smul])

@[simp, grind =]
theorem fst_jetₗ (s : ℝ) (Ω : Set E) (u : GagliardoH s Ω) :
    (jetₗ s Ω u).fst = u.toLp := by rfl

@[simp, grind =]
theorem snd_jetₗ (s : ℝ) (Ω : Set E) (u : GagliardoH s Ω) :
    (jetₗ s Ω u).snd = diffLp u := by rfl

/-- Injectivity of `MeasureTheory.GagliardoH.jetₗ`. -/
theorem jetₗ_injective (s : ℝ) (Ω : Set E) : Function.Injective (jetₗ s Ω) :=
  fun _ _ h ↦ toLp_injective (congrArg (fun p ↦ (WithLp.ofLp p).1) h)

/-- Normed additive commutative group structure on `GagliardoH s Ω` induced by `jetₗ`. -/
instance instNormedAddCommGroup {s : ℝ} {Ω : Set E} : NormedAddCommGroup (GagliardoH s Ω) :=
  NormedAddCommGroup.induced (GagliardoH s Ω)
    (WithLp 2 (Lp ℝ 2 (volume.restrict Ω) × Lp ℝ 2 (gagliardoProdMeasure s Ω)))
    (jetₗ s Ω) (jetₗ_injective s Ω)

/-- Normed real vector space structure on `GagliardoH s Ω`. -/
instance instNormedSpace {s : ℝ} {Ω : Set E} : NormedSpace ℝ (GagliardoH s Ω) :=
  NormedSpace.induced ℝ (GagliardoH s Ω)
    (WithLp 2 (Lp ℝ 2 (volume.restrict Ω) × Lp ℝ 2 (gagliardoProdMeasure s Ω)))
    (jetₗ s Ω)

/-- Real inner product on `GagliardoH s Ω`: `⟪u.toLp, v.toLp⟫_ℝ + ⟪diffLp u, diffLp v⟫_ℝ`. -/
instance instInner {s : ℝ} {Ω : Set E} : Inner ℝ (GagliardoH s Ω) :=
  ⟨fun u v ↦ ⟪jetₗ s Ω u, jetₗ s Ω v⟫_ℝ⟩

/-- The `GagliardoH s Ω` norm equals the `L²`-product norm of `jetₗ s Ω u`. -/
theorem norm_eq_jetₗ (s : ℝ) (Ω : Set E) (u : GagliardoH s Ω) :
    ‖u‖ = ‖jetₗ s Ω u‖ := rfl

/-- The `GagliardoH s Ω` inner product equals the inner product of `jetₗ` images. -/
theorem inner_eq_jetₗ (s : ℝ) (Ω : Set E) (u v : GagliardoH s Ω) :
    ⟪u, v⟫_ℝ = ⟪jetₗ s Ω u, jetₗ s Ω v⟫_ℝ := rfl

/-- Real inner product space structure on `GagliardoH s Ω`. -/
instance instInnerProductSpace {s : ℝ} {Ω : Set E} : InnerProductSpace ℝ (GagliardoH s Ω) where
  norm_sq_eq_re_inner u := norm_sq_eq_re_inner (jetₗ s Ω u)
  conj_inner_symm u v := inner_conj_symm (jetₗ s Ω u) (jetₗ s Ω v)
  add_left u v w := by simp only [inner_eq_jetₗ, map_add, inner_add_left]
  smul_left u v r := by simp only [inner_eq_jetₗ, map_smul, inner_smul_left]

/-- Bundled linear isometric difference-graph embedding into
`WithLp 2 (Lp ℝ 2 (volume.restrict Ω) × Lp ℝ 2 (gagliardoProdMeasure s Ω))`. -/
def jetₗᵢ (s : ℝ) (Ω : Set E) :
    GagliardoH s Ω →ₗᵢ[ℝ]
      WithLp 2 (Lp ℝ 2 (volume.restrict Ω) × Lp ℝ 2 (gagliardoProdMeasure s Ω)) where
  toLinearMap := jetₗ s Ω
  norm_map' _ := rfl

@[simp, grind =]
theorem coe_jetₗᵢ (s : ℝ) (Ω : Set E) (u : GagliardoH s Ω) :
    jetₗᵢ s Ω u = WithLp.toLp 2 (u.toLp, diffLp u) := by rfl

/-- `GagliardoH s Ω` is a complete real Hilbert space for every `s : ℝ` and every `Ω : Set E`. -/
instance instCompleteSpace {s : ℝ} {Ω : Set E} : CompleteSpace (GagliardoH s Ω) := by
  rw [completeSpace_iff_isComplete_range (jetₗᵢ s Ω).isometry.isUniformInducing]
  refine IsClosed.isComplete (isSeqClosed_iff_isClosed.mp fun x w hx hw ↦ ?_)
  choose u hu using hx
  have hconv : Tendsto (fun n ↦ jetₗᵢ s Ω (u n)) atTop (𝓝 w) := by simpa only [hu] using hw
  have h1 : Tendsto (fun n ↦ (u n).toLp) atTop (𝓝 (WithLp.ofLp w).1) :=
    (WithLp.continuous_fst 2 _ _).continuousAt.tendsto.comp hconv
  have h2 : Tendsto (fun n ↦ diffLp (u n)) atTop (𝓝 (WithLp.ofLp w).2) :=
    (WithLp.continuous_snd 2 _ _).continuousAt.tendsto.comp hconv
  obtain ⟨φ₁, hφ₁_mono, hφ₁_ae⟩ := (tendstoInMeasure_of_tendsto_Lp h1).exists_seq_tendsto_ae
  obtain ⟨φ₂, hφ₂_mono, hφ₂_ae⟩ :=
    (tendstoInMeasure_of_tendsto_Lp (h2.comp hφ₁_mono.tendsto_atTop)).exists_seq_tendsto_ae
  have hψ_ae : ∀ᵐ y ∂volume.restrict Ω,
      Tendsto (fun m ↦ (u (φ₁ (φ₂ m))).toLp y) atTop (𝓝 ((WithLp.ofLp w).1 y)) :=
    hφ₁_ae.mono fun y hy ↦ hy.comp hφ₂_mono.tendsto_atTop
  have hdiff_all : ∀ᵐ z ∂gagliardoProdMeasure s Ω, ∀ m : ℕ,
      (diffLp (u (φ₁ (φ₂ m))) : E × E → ℝ) z =
        (u (φ₁ (φ₂ m))).toLp z.1 - (u (φ₁ (φ₂ m))).toLp z.2 :=
    ae_all_iff.mpr fun m ↦ coeFn_diffLp (u (φ₁ (φ₂ m)))
  have hw_ae : ((WithLp.ofLp w).2 : E × E → ℝ) =ᵐ[gagliardoProdMeasure s Ω]
      fun z ↦ (WithLp.ofLp w).1 z.1 - (WithLp.ofLp w).1 z.2 := by
    filter_upwards [hφ₂_ae, hdiff_all, ae_gagliardoProdMeasure_of_ae_restrict hψ_ae]
      with z hz_w2 hz_eq ⟨hz1, hz2⟩
    exact tendsto_nhds_unique hz_w2 (by simpa only [Function.comp_apply, hz_eq] using hz1.sub hz2)
  have hw1_memLp : MemLp (fun z : E × E ↦ (WithLp.ofLp w).1 z.1 - (WithLp.ofLp w).1 z.2)
      2 (gagliardoProdMeasure s Ω) :=
    (Lp.memLp (WithLp.ofLp w).2).ae_eq hw_ae
  have hw1_energy : gagliardoEnergy 2 s Ω (WithLp.ofLp w).1 ≠ ⊤ := by
    rw [← lintegral_enorm_sub_sq_gagliardoProdMeasure
      (Lp.aestronglyMeasurable (WithLp.ofLp w).1).aemeasurable]
    have hlt := hw1_memLp.eLpNorm_lt_top
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
        hw1_memLp.aestronglyMeasurable,
      ENNReal.toReal_ofNat] at hlt
    intro htop
    rw [htop, ENNReal.top_rpow_of_pos (by positivity)] at hlt
    exact lt_irrefl ⊤ hlt
  refine ⟨⟨(WithLp.ofLp w).1, hw1_energy⟩, WithLp.ofLp_injective 2 (Prod.ext rfl ?_)⟩
  exact Lp.ext ((coeFn_diffLp ⟨(WithLp.ofLp w).1, hw1_energy⟩).trans hw_ae.symm)

end GagliardoH

end HilbertStructure

end MeasureTheory
