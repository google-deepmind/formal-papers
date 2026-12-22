/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.OperatorBV.Hypersurface
public import PaperLib.Analysis.OperatorBV.VariationMeasure
public import TauCeti.Analysis.Sobolev.W1p.Basic

import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Operator Sobolev Spaces $W^{\mathbb{A}, p}(\Omega)$ and One-Dimensional Korn Embedding

For finite-dimensional real inner product spaces `E`, `V`, `W`, an open set `Ω : Opens E`,
`μ : Measure E`, `1 ≤ p ≤ ∞`, and a constant-coefficient symbol `A : E →L[ℝ] (V →L[ℝ] W)`,
this module develops the operator Sobolev space
$$W^{\mathbb{A}, p}(\Omega) = \{ u \in L^p(\Omega; V) : \mathbb{A}(D) u \in L^p(\Omega; W) \}:$$

1. `OperatorBV.MemWAp`, `OperatorBV.wapSubmodule`, and the normed space `OperatorBV.WAp`
   equipped with the canonical weak $\mathbb{A}$-derivative `OperatorBV.WAp.weakDerivLp` and norm
   `‖u‖ = ‖u.toLp‖ + ‖u.weakDerivLp‖`.
2. Continuous linear embedding `OperatorBV.WAp.toBVACLM : WAp A μ Ω p →L[ℝ] BVA A μ Ω` on open
   sets of finite `μ`-measure.
3. Unconditional one-dimensional Korn-type embedding `OperatorBV.wap_korn_embedding_finOne` into
   componentwise `TauCeti.W1p` on open sets of finite Lebesgue measure for $1 \le p \le \infty$
   (proved under standard Lean axioms).

## Main declarations

* `OperatorBV.MemWAp`, `OperatorBV.memWAp_def`, `OperatorBV.memWAp_iff`,
  `OperatorBV.memWAp_zero`, `OperatorBV.MemWAp.add`, `OperatorBV.MemWAp.neg`,
  `OperatorBV.MemWAp.sub`, `OperatorBV.MemWAp.smul`, `OperatorBV.MemWAp.congr_ae`,
  `OperatorBV.MemWAp.of_contDiffOn`, `OperatorBV.MemWAp.memBVA`.
* `OperatorBV.wapSubmodule`, `OperatorBV.WAp`, `OperatorBV.WAp.ofFunction`,
  `OperatorBV.WAp.weakDerivLp`, `OperatorBV.WAp.toLpCLM`, `OperatorBV.WAp.weakDerivCLM`,
  `OperatorBV.WAp.toBVACLM`.
* `OperatorBV.wap_korn_embedding_finOne`.

## References

* Pascal Steinke, *Inequalities for $\mathrm{BV}^{\mathbb{A}} $-Functions*, arXiv:2112.06019
  (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace TauCeti
open scoped ContDiff Distributions ENNReal InnerProductSpace NNReal Topology

namespace OperatorBV

/-! ### Section 1: Weak Operator Sobolev Predicate `MemWAp` -/

section MemWAp

variable {E V W : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasurableSpace E]
  {A : E →L[ℝ] (V →L[ℝ] W)} {μ : Measure E} {Ω : Opens E} {p : ℝ≥0∞} {u v : E → V}

/-- A function `u : E → V` belongs to `MemWAp A μ Ω p` if `u ∈ L^p(Ω, μ; V)` and `u` admits a
weak $\mathbb{A}$-derivative `g ∈ L^p(Ω, μ; W)` on `Ω`. -/
def MemWAp (A : E →L[ℝ] (V →L[ℝ] W)) (μ : Measure E) (Ω : Opens E) (p : ℝ≥0∞)
    (u : E → V) : Prop :=
  MemLp u p (μ.restrict Ω) ∧
    ∃ g : E → W, HasWeakFirstOrderDerivOn A μ Ω u g ∧ MemLp g p (μ.restrict Ω)

/-- Definitional expansion of `MemWAp`. -/
theorem memWAp_def (A : E →L[ℝ] (V →L[ℝ] W)) (μ : Measure E) (Ω : Opens E) (p : ℝ≥0∞)
    (u : E → V) :
    MemWAp A μ Ω p u =
      (MemLp u p (μ.restrict Ω) ∧
        ∃ g : E → W, HasWeakFirstOrderDerivOn A μ Ω u g ∧ MemLp g p (μ.restrict Ω)) := (rfl)

/-- Characterization of `MemWAp`. -/
@[simp, grind =] theorem memWAp_iff (A : E →L[ℝ] (V →L[ℝ] W)) (μ : Measure E) (Ω : Opens E)
    (p : ℝ≥0∞) (u : E → V) :
    MemWAp A μ Ω p u ↔
      MemLp u p (μ.restrict Ω) ∧
        ∃ g : E → W, HasWeakFirstOrderDerivOn A μ Ω u g ∧ MemLp g p (μ.restrict Ω) := Iff.rfl

theorem MemWAp.memLp (hu : MemWAp A μ Ω p u) : MemLp u p (μ.restrict Ω) := hu.1

theorem memWAp_zero : MemWAp A μ Ω p (0 : E → V) :=
  ⟨MemLp.zero, 0, hasWeakFirstOrderDerivOn_zero (A := A) (μ := μ) (Ω := Ω), MemLp.zero⟩

theorem MemWAp.add [OpensMeasurableSpace E] (hu : MemWAp A μ Ω p u) (hv : MemWAp A μ Ω p v) :
    MemWAp A μ Ω p (u + v) := by
  obtain ⟨gu, hwu, hgu⟩ := hu.2
  obtain ⟨gv, hwv, hgv⟩ := hv.2
  exact ⟨hu.1.add hv.1, gu + gv, hwu.add hwv, hgu.add hgv⟩

theorem MemWAp.neg (hu : MemWAp A μ Ω p u) : MemWAp A μ Ω p (-u) := by
  obtain ⟨gu, hwu, hgu⟩ := hu.2
  exact ⟨hu.1.neg, -gu, hwu.neg, hgu.neg⟩

theorem MemWAp.sub [OpensMeasurableSpace E] (hu : MemWAp A μ Ω p u) (hv : MemWAp A μ Ω p v) :
    MemWAp A μ Ω p (u - v) := by
  simpa only [sub_eq_add_neg] using hu.add hv.neg

theorem MemWAp.smul (c : ℝ) (hu : MemWAp A μ Ω p u) : MemWAp A μ Ω p (c • u) := by
  obtain ⟨gu, hwu, hgu⟩ := hu.2
  exact ⟨hu.1.const_smul c, c • gu, hwu.smul c, hgu.const_smul c⟩

theorem MemWAp.congr_ae (hu : MemWAp A μ Ω p u) (huv : u =ᵐ[μ.restrict Ω] v) :
    MemWAp A μ Ω p v := by
  obtain ⟨gu, hwu, hgu⟩ := hu.2
  exact ⟨hu.1.ae_eq huv, gu, hwu.congr_ae huv EventuallyEq.rfl, hgu⟩

theorem MemWAp.of_contDiffOn [BorelSpace E] [μ.IsAddHaarMeasure] (hu : ContDiffOn ℝ 1 u Ω)
    (hup : MemLp u p (μ.restrict Ω)) (hAup : MemLp (firstOrderApply A u) p (μ.restrict Ω)) :
    MemWAp A μ Ω p u :=
  ⟨hup, firstOrderApply A u, hasWeakFirstOrderDerivOn_of_contDiffOn hu, hAup⟩

/-- For `1 ≤ p` on an open set `Ω` of finite `μ`-measure (with `μ` an additive Haar measure),
every `MemWAp` function belongs to `MemBVA`. -/
theorem MemWAp.memBVA [BorelSpace E] [μ.IsAddHaarMeasure] [Fact (1 ≤ p)]
    [IsFiniteMeasure (μ.restrict Ω)] (hu : MemWAp A μ Ω p u) : MemBVA A μ Ω u := by
  obtain ⟨g, hw, hg⟩ := hu.2
  have hu1 : IntegrableOn u Ω μ := hu.1.integrable Fact.out
  have hg1 : IntegrableOn g Ω μ := hg.integrable Fact.out
  refine memBVA_iff.mpr ⟨hu1, ?_⟩
  rw [hw.aTotalVariationOn_eq_setLIntegral_enorm]
  exact hg1.2

end MemWAp

/-! ### Section 2: The Operator Sobolev Space `WAp` -/

section WApSpace

variable {E V W : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasurableSpace E]

/-- The `ℝ`-submodule of `Lp V p (μ.restrict Ω)` consisting of equivalence classes admitting a
weak $\mathbb{A}$-derivative in `Lp W p (μ.restrict Ω)`. -/
def wapSubmodule (A : E →L[ℝ] (V →L[ℝ] W)) (μ : Measure E) (Ω : Opens E) (p : ℝ≥0∞)
    [OpensMeasurableSpace E] :
    Submodule ℝ (Lp V p (μ.restrict Ω)) where
  carrier := { u | MemWAp A μ Ω p u }
  zero_mem' := memWAp_zero.congr_ae (Lp.coeFn_zero V p (μ.restrict Ω)).symm
  add_mem' {u v} hu hv := (hu.add hv).congr_ae (Lp.coeFn_add u v).symm
  smul_mem' c {u} hu := (hu.smul c).congr_ae (Lp.coeFn_smul c u).symm

@[simp] theorem mem_wapSubmodule_iff {A : E →L[ℝ] (V →L[ℝ] W)} {μ : Measure E} {Ω : Opens E}
    {p : ℝ≥0∞} [OpensMeasurableSpace E] (u : Lp V p (μ.restrict Ω)) :
    u ∈ wapSubmodule A μ Ω p ↔ MemWAp A μ Ω p u := Iff.rfl

/-- The **operator Sobolev space** $W^{\mathbb{A}, p}(\Omega)$ of `L^p(Ω, μ; V)` functions
with weak $\mathbb{A}$-derivative in `L^p(Ω, μ; W)`. -/
structure WAp (A : E →L[ℝ] (V →L[ℝ] W)) (μ : Measure E) (Ω : Opens E) (p : ℝ≥0∞)
    [OpensMeasurableSpace E] where
  /-- Underlying `L^p(Ω, μ; V)` equivalence class. -/
  toSubmodule : wapSubmodule A μ Ω p

namespace WAp

variable {A : E →L[ℝ] (V →L[ℝ] W)} {μ : Measure E} {Ω : Opens E} {p : ℝ≥0∞}
  [OpensMeasurableSpace E]

/-- The underlying `Lp V p (μ.restrict Ω)` element. -/
def toLp (u : WAp A μ Ω p) : Lp V p (μ.restrict Ω) := u.toSubmodule.val

instance : CoeFun (WAp A μ Ω p) (fun _ ↦ E → V) := ⟨fun u ↦ (u.toLp : E → V)⟩

theorem toLp_injective : Function.Injective (toLp : WAp A μ Ω p → Lp V p (μ.restrict Ω)) :=
  fun ⟨⟨_, _⟩⟩ ⟨⟨_, _⟩⟩ h ↦ by cases h; rfl

@[ext] theorem ext {u v : WAp A μ Ω p} (h : (u : E → V) =ᵐ[μ.restrict Ω] v) : u = v :=
  toLp_injective (Lp.ext h)

theorem memLp (u : WAp A μ Ω p) : MemLp (u : E → V) p (μ.restrict Ω) := Lp.memLp u.toLp

theorem memWAp (u : WAp A μ Ω p) : MemWAp A μ Ω p u := u.toSubmodule.property

/-- Construct a `WAp` class from a function satisfying `MemWAp`. -/
def ofFunction (u : E → V) (hu : MemWAp A μ Ω p u) : WAp A μ Ω p :=
  ⟨⟨hu.memLp.toLp u, (mem_wapSubmodule_iff _).mpr (hu.congr_ae hu.memLp.coeFn_toLp.symm)⟩⟩

theorem coeFn_ofFunction (u : E → V) (hu : MemWAp A μ Ω p u) :
    (ofFunction u hu : E → V) =ᵐ[μ.restrict Ω] u := hu.memLp.coeFn_toLp

instance : Zero (WAp A μ Ω p) := ⟨⟨0⟩⟩

instance : Add (WAp A μ Ω p) := ⟨fun u v ↦ ⟨u.toSubmodule + v.toSubmodule⟩⟩

instance : Neg (WAp A μ Ω p) := ⟨fun u ↦ ⟨-u.toSubmodule⟩⟩

instance : Sub (WAp A μ Ω p) := ⟨fun u v ↦ ⟨u.toSubmodule - v.toSubmodule⟩⟩

instance : SMul ℝ (WAp A μ Ω p) := ⟨fun c u ↦ ⟨c • u.toSubmodule⟩⟩

instance : SMul ℕ (WAp A μ Ω p) := ⟨fun c u ↦ ⟨c • u.toSubmodule⟩⟩

instance : SMul ℤ (WAp A μ Ω p) := ⟨fun c u ↦ ⟨c • u.toSubmodule⟩⟩

@[simp] theorem toLp_zero : (0 : WAp A μ Ω p).toLp = 0 := (rfl)

@[simp] theorem toLp_add (u v : WAp A μ Ω p) : (u + v).toLp = u.toLp + v.toLp := (rfl)

@[simp] theorem toLp_neg (u : WAp A μ Ω p) : (-u).toLp = -u.toLp := (rfl)

@[simp] theorem toLp_sub (u v : WAp A μ Ω p) : (u - v).toLp = u.toLp - v.toLp := (rfl)

@[simp] theorem toLp_smul (c : ℝ) (u : WAp A μ Ω p) : (c • u).toLp = c • u.toLp := (rfl)

@[simp] theorem toLp_nsmul (c : ℕ) (u : WAp A μ Ω p) : (c • u).toLp = c • u.toLp := (rfl)

@[simp] theorem toLp_zsmul (c : ℤ) (u : WAp A μ Ω p) : (c • u).toLp = c • u.toLp := (rfl)

instance : AddCommGroup (WAp A μ Ω p) :=
  Function.Injective.addCommGroup toLp toLp_injective toLp_zero toLp_add toLp_neg toLp_sub
    (fun u n ↦ toLp_nsmul n u) (fun u n ↦ toLp_zsmul n u)

instance : Module ℝ (WAp A μ Ω p) :=
  Function.Injective.module ℝ ({ toFun := toLp, map_zero' := toLp_zero, map_add' := toLp_add } :
    WAp A μ Ω p →+ Lp V p (μ.restrict Ω)) toLp_injective toLp_smul

/-- The canonical weak $\mathbb{A}$-derivative of `u : WAp A μ Ω p` in `Lp W p (μ.restrict Ω)`. -/
def weakDerivLp (u : WAp A μ Ω p) : Lp W p (μ.restrict Ω) :=
  (Classical.choose_spec u.memWAp.2).2.toLp (Classical.choose u.memWAp.2)

theorem hasWeakFirstOrderDerivOn_weakDerivLp (u : WAp A μ Ω p) :
    HasWeakFirstOrderDerivOn A μ Ω u u.weakDerivLp :=
  (Classical.choose_spec u.memWAp.2).1.congr_ae EventuallyEq.rfl
    (Classical.choose_spec u.memWAp.2).2.coeFn_toLp.symm

/-- Uniqueness of the weak $\mathbb{A}$-derivative in `Lp W p (μ.restrict Ω)`. -/
theorem weakDerivLp_eq_of_hasWeakFirstOrderDerivOn [BorelSpace E] (u : WAp A μ Ω p) {g : E → W}
    (hw : HasWeakFirstOrderDerivOn A μ Ω u g) (hg : MemLp g p (μ.restrict Ω)) :
    u.weakDerivLp = hg.toLp g :=
  Lp.ext ((u.hasWeakFirstOrderDerivOn_weakDerivLp.ae_eq hw).trans hg.coeFn_toLp.symm)

@[simp] theorem weakDerivLp_zero [BorelSpace E] :
    (0 : WAp A μ Ω p).weakDerivLp = 0 := by
  have hw : HasWeakFirstOrderDerivOn A μ Ω ((0 : WAp A μ Ω p) : E → V) (0 : E → W) :=
    (hasWeakFirstOrderDerivOn_zero (A := A) (μ := μ) (Ω := Ω)).congr_ae
      (Lp.coeFn_zero V p (μ.restrict Ω)).symm EventuallyEq.rfl
  exact (weakDerivLp_eq_of_hasWeakFirstOrderDerivOn (0 : WAp A μ Ω p) hw MemLp.zero).trans
    (Lp.ext (MemLp.zero.coeFn_toLp.trans (Lp.coeFn_zero W p (μ.restrict Ω)).symm))

@[simp] theorem weakDerivLp_add [BorelSpace E] (u v : WAp A μ Ω p) :
    (u + v).weakDerivLp = u.weakDerivLp + v.weakDerivLp := by
  have hw : HasWeakFirstOrderDerivOn A μ Ω ((u + v : WAp A μ Ω p) : E → V)
      ((u.weakDerivLp : E → W) + v.weakDerivLp) :=
    (u.hasWeakFirstOrderDerivOn_weakDerivLp.add v.hasWeakFirstOrderDerivOn_weakDerivLp).congr_ae
      (Lp.coeFn_add u.toLp v.toLp).symm EventuallyEq.rfl
  have hmem := (Lp.memLp u.weakDerivLp).add (Lp.memLp v.weakDerivLp)
  exact (weakDerivLp_eq_of_hasWeakFirstOrderDerivOn (u + v) hw hmem).trans
    (Lp.ext (hmem.coeFn_toLp.trans (Lp.coeFn_add u.weakDerivLp v.weakDerivLp).symm))

@[simp] theorem weakDerivLp_neg [BorelSpace E] (u : WAp A μ Ω p) :
    (-u).weakDerivLp = -u.weakDerivLp := by
  have hw : HasWeakFirstOrderDerivOn A μ Ω ((-u : WAp A μ Ω p) : E → V)
      (-(u.weakDerivLp : E → W)) :=
    u.hasWeakFirstOrderDerivOn_weakDerivLp.neg.congr_ae
      (Lp.coeFn_neg u.toLp).symm EventuallyEq.rfl
  have hmem := (Lp.memLp u.weakDerivLp).neg
  exact (weakDerivLp_eq_of_hasWeakFirstOrderDerivOn (-u) hw hmem).trans
    (Lp.ext (hmem.coeFn_toLp.trans (Lp.coeFn_neg u.weakDerivLp).symm))

@[simp] theorem weakDerivLp_sub [BorelSpace E] (u v : WAp A μ Ω p) :
    (u - v).weakDerivLp = u.weakDerivLp - v.weakDerivLp := by
  rw [sub_eq_add_neg, weakDerivLp_add, weakDerivLp_neg, ← sub_eq_add_neg]

@[simp] theorem weakDerivLp_smul [BorelSpace E] (c : ℝ) (u : WAp A μ Ω p) :
    (c • u).weakDerivLp = c • u.weakDerivLp := by
  have hw : HasWeakFirstOrderDerivOn A μ Ω ((c • u : WAp A μ Ω p) : E → V)
      (c • (u.weakDerivLp : E → W)) :=
    (u.hasWeakFirstOrderDerivOn_weakDerivLp.smul c).congr_ae
      (Lp.coeFn_smul c u.toLp).symm EventuallyEq.rfl
  have hmem := (Lp.memLp u.weakDerivLp).const_smul c
  exact (weakDerivLp_eq_of_hasWeakFirstOrderDerivOn (c • u) hw hmem).trans
    (Lp.ext (hmem.coeFn_toLp.trans (Lp.coeFn_smul c u.weakDerivLp).symm))

/-- The `WAp` norm `‖u‖ = ‖u.toLp‖ + ‖u.weakDerivLp‖`. -/
instance instNorm : Norm (WAp A μ Ω p) where
  norm u := ‖u.toLp‖ + ‖u.weakDerivLp‖

/-- Characteristic formula for the `WAp` norm. -/
theorem norm_def (u : WAp A μ Ω p) : ‖u‖ = ‖u.toLp‖ + ‖u.weakDerivLp‖ := (rfl)

/-- The `L^p`-graph norm makes `WAp A μ Ω p` a normed additive commutative group for `1 ≤ p`. -/
instance instNormedAddCommGroup [BorelSpace E] [Fact (1 ≤ p)] :
    NormedAddCommGroup (WAp A μ Ω p) :=
  let core : NormedSpace.Core ℝ (WAp A μ Ω p) := {
    norm_nonneg u := add_nonneg (norm_nonneg u.toLp) (norm_nonneg u.weakDerivLp)
    norm_smul c u := by
      rw [norm_def, norm_def, toLp_smul, weakDerivLp_smul, norm_smul, norm_smul, mul_add]
    norm_triangle u v := by
      rw [norm_def, norm_def, norm_def, toLp_add, weakDerivLp_add]
      linarith [norm_add_le u.toLp v.toLp, norm_add_le u.weakDerivLp v.weakDerivLp]
    norm_eq_zero_iff u := ⟨fun h ↦ toLp_injective <| by
      rw [toLp_zero]; exact norm_eq_zero.mp (by
        rw [norm_def] at h; linarith [norm_nonneg u.toLp, norm_nonneg u.weakDerivLp]),
      by rintro rfl; rw [norm_def, toLp_zero, weakDerivLp_zero]; simp⟩ }
  NormedAddCommGroup.ofCore core

/-- `WAp A μ Ω p` is a normed real vector space for `1 ≤ p`. -/
instance instNormedSpace [BorelSpace E] [Fact (1 ≤ p)] : NormedSpace ℝ (WAp A μ Ω p) where
  norm_smul_le c u := by
    rw [norm_def, norm_def, toLp_smul, weakDerivLp_smul, norm_smul, norm_smul, mul_add]

theorem norm_toLp_le [Fact (1 ≤ p)] (u : WAp A μ Ω p) : ‖u.toLp‖ ≤ ‖u‖ :=
  le_add_of_nonneg_right (norm_nonneg u.weakDerivLp)

theorem norm_weakDerivLp_le [Fact (1 ≤ p)] (u : WAp A μ Ω p) : ‖u.weakDerivLp‖ ≤ ‖u‖ :=
  le_add_of_nonneg_left (norm_nonneg u.toLp)

/-- Continuous linear inclusion `WAp A μ Ω p →L[ℝ] Lp V p (μ.restrict Ω)`. -/
def toLpCLM [BorelSpace E] [Fact (1 ≤ p)] : WAp A μ Ω p →L[ℝ] Lp V p (μ.restrict Ω) :=
  ({ toFun := toLp, map_add' := toLp_add, map_smul' := toLp_smul } :
    WAp A μ Ω p →ₗ[ℝ] Lp V p (μ.restrict Ω)).mkContinuous 1 fun u ↦ by
      simpa using norm_toLp_le u

@[simp] theorem toLpCLM_apply [BorelSpace E] [Fact (1 ≤ p)] (u : WAp A μ Ω p) :
    toLpCLM u = u.toLp := (rfl)

/-- Continuous linear weak $\mathbb{A}$-derivative operator
`WAp A μ Ω p →L[ℝ] Lp W p (μ.restrict Ω)`. -/
def weakDerivCLM [BorelSpace E] [Fact (1 ≤ p)] : WAp A μ Ω p →L[ℝ] Lp W p (μ.restrict Ω) :=
  ({ toFun := weakDerivLp, map_add' := weakDerivLp_add, map_smul' := weakDerivLp_smul } :
    WAp A μ Ω p →ₗ[ℝ] Lp W p (μ.restrict Ω)).mkContinuous 1 fun u ↦ by
      simpa using norm_weakDerivLp_le u

@[simp] theorem weakDerivCLM_apply [BorelSpace E] [Fact (1 ≤ p)] (u : WAp A μ Ω p) :
    weakDerivCLM u = u.weakDerivLp := (rfl)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [OpensMeasurableSpace E] in
private theorem norm_toL1_le_of_lp {F : Type*} [NormedAddCommGroup F]
    [Fact (1 ≤ p)] [IsFiniteMeasure (μ.restrict Ω)] (f : Lp F p (μ.restrict Ω)) :
    ‖((Lp.memLp f).integrable Fact.out).toL1 f‖ ≤
      ((μ.restrict Ω Set.univ).toReal ^ (1 - 1 / p.toReal)) * ‖f‖ := by
  let r : ℝ := 1 - 1 / p.toReal
  have hr : 0 ≤ r := by
    rcases eq_or_ne p ⊤ with rfl | hp
    · simp [r]
    · have hp1 : (1 : ℝ) ≤ p.toReal := by
        simpa using ENNReal.toReal_mono hp (Fact.out : 1 ≤ p)
      have : 1 / p.toReal ≤ 1 := (div_le_one (by positivity)).mpr hp1
      linarith [show r = 1 - 1 / p.toReal from rfl]
  rw [Lp.norm_def, Lp.norm_def,
    ← ENNReal.toReal_ofReal (Real.rpow_nonneg ENNReal.toReal_nonneg r), ← ENNReal.toReal_mul]
  refine ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top f)) ?_
  rw [eLpNorm_congr_ae ((Lp.memLp f).integrable Fact.out).coeFn_toL1,
    ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hr,
    ENNReal.ofReal_toReal (measure_ne_top (μ.restrict Ω) Set.univ), mul_comm]
  simpa only [ENNReal.toReal_one, div_one] using
    eLpNorm_le_eLpNorm_mul_rpow_measure_univ (Fact.out : 1 ≤ p) (Lp.aestronglyMeasurable f)

/-- Continuous linear embedding `WAp A μ Ω p →L[ℝ] BVA A μ Ω` on open sets of finite `μ`-measure
for `1 ≤ p ≤ ∞`. -/
def toBVACLM [BorelSpace E] [μ.IsAddHaarMeasure] [Fact (1 ≤ p)]
    [IsFiniteMeasure (μ.restrict Ω)] :
    WAp A μ Ω p →L[ℝ] BVA A μ Ω :=
  let C : ℝ := (μ.restrict Ω Set.univ).toReal ^ (1 - 1 / p.toReal)
  ({ toFun := fun u ↦ BVA.ofFunction u u.memWAp.memBVA
     map_add' := fun u v ↦ BVA.ext <| by
       filter_upwards [BVA.coeFn_ofFunction ((u + v : WAp A μ Ω p) : E → V) (u + v).memWAp.memBVA,
         Lp.coeFn_add u.toLp v.toLp,
         Lp.coeFn_add (BVA.ofFunction (u : E → V) u.memWAp.memBVA).toLp
           (BVA.ofFunction (v : E → V) v.memWAp.memBVA).toLp,
         BVA.coeFn_ofFunction (u : E → V) u.memWAp.memBVA,
         BVA.coeFn_ofFunction (v : E → V) v.memWAp.memBVA] with x h1 h2 h3 h4 h5
       rw [BVA.toLp_add]
       exact h1.trans (h2.trans ((congrArg₂ (· + ·) h4.symm h5.symm).trans h3.symm))
     map_smul' := fun c u ↦ BVA.ext <| by
       filter_upwards [BVA.coeFn_ofFunction ((c • u : WAp A μ Ω p) : E → V) (c • u).memWAp.memBVA,
         Lp.coeFn_smul c u.toLp,
         Lp.coeFn_smul c (BVA.ofFunction (u : E → V) u.memWAp.memBVA).toLp,
         BVA.coeFn_ofFunction (u : E → V) u.memWAp.memBVA] with x h1 h2 h3 h4
       rw [BVA.toLp_smul]
       exact h1.trans (h2.trans ((congrArg (c • ·) h4.symm).trans h3.symm)) } :
     WAp A μ Ω p →ₗ[ℝ] BVA A μ Ω).mkContinuous C fun u ↦ by
    change ‖BVA.ofFunction u u.memWAp.memBVA‖ ≤ C * ‖u‖
    rw [BVA.norm_def, BVA.toLp_ofFunction,
      aTotalVariationOn_congr_ae (u.memWAp.memBVA.integrableOn.integrable.coeFn_toL1),
      u.hasWeakFirstOrderDerivOn_weakDerivLp.aTotalVariationOn_eq_setLIntegral_enorm,
      ← eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable u.weakDerivLp),
      ← eLpNorm_congr_ae ((Lp.memLp u.weakDerivLp).integrable Fact.out).coeFn_toL1,
      ← Lp.norm_def]
    have h1 := norm_toL1_le_of_lp u.toLp
    have h2 := norm_toL1_le_of_lp u.weakDerivLp
    have hto1 : (u.memWAp.memBVA).integrableOn.integrable.toL1 u =
        ((Lp.memLp u.toLp).integrable Fact.out).toL1 u.toLp := rfl
    rw [hto1, norm_def]
    linarith

theorem coeFn_toBVACLM [BorelSpace E] [μ.IsAddHaarMeasure] [Fact (1 ≤ p)]
    [IsFiniteMeasure (μ.restrict Ω)] (u : WAp A μ Ω p) :
    (toBVACLM u : E → V) =ᵐ[μ.restrict Ω] u := by
  change (BVA.ofFunction u u.memWAp.memBVA : E → V) =ᵐ[μ.restrict Ω] u
  exact BVA.coeFn_ofFunction u u.memWAp.memBVA

end WAp
end WApSpace

/-! ### Section 3: Unconditional One-Dimensional Korn-Type Embedding -/

section OneDimKorn

variable {V W : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

/-- **Unconditional 1D Korn-type embedding**: for `d = 1` and any elliptic symbol
`A : EuclideanSpace ℝ (Fin 1) →L[ℝ] (V →L[ℝ] W)` on an open set `Ω` of finite Lebesgue measure,
every `u : WAp A volume Ω p` (`1 ≤ p ≤ ∞`) has orthonormal-basis coordinate lifts in
`TauCeti.W1p volume Ω p` bounded linearly by `‖u‖` (proved under standard Lean axioms). -/
theorem wap_korn_embedding_finOne
    {A : EuclideanSpace ℝ (Fin 1) →L[ℝ] (V →L[ℝ] W)} (hA : IsEllipticSymbol A)
    (Ω : Opens (EuclideanSpace ℝ (Fin 1))) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    [IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 1))))] :
    ∃ C : ℝ, 0 < C ∧ ∀ u : WAp A volume Ω p,
      ∃ U : Fin (Module.finrank ℝ V) → TauCeti.W1p volume Ω p,
        (∀ j, (TauCeti.W1p.value (U j) : EuclideanSpace ℝ (Fin 1) → ℝ) =ᵐ[volume.restrict Ω]
          fun x ↦ ⟪stdOrthonormalBasis ℝ V j, u x⟫_ℝ) ∧
        ∀ j, ‖U j‖ ≤ C * ‖u‖ := by
  let E := EuclideanSpace ℝ (Fin 1)
  let bE := EuclideanSpace.basisFun (Fin 1) ℝ
  let e₀ : E := bE 0
  have he₀_norm : ‖e₀‖ = 1 := bE.orthonormal.1 0
  have he₀_ne : e₀ ≠ 0 := by intro h0; rw [h0, norm_zero] at he₀_norm; exact zero_ne_one he₀_norm
  have hinj : Function.Injective (A e₀).toLinearMap := (isEllipticSymbol_iff A).mp hA e₀ he₀_ne
  obtain ⟨L₀, hL₀⟩ := LinearMap.exists_leftInverse_of_injective (A e₀).toLinearMap
    (LinearMap.ker_eq_bot.mpr hinj)
  let L : W →L[ℝ] V := L₀.toContinuousLinearMap
  have hLA (v : V) : L (A e₀ v) = v := DFunLike.congr_fun hL₀ v
  let bV := stdOrthonormalBasis ℝ V
  let C : ℝ := 1 + ‖L‖
  refine ⟨C, by positivity, fun u ↦ ?_⟩
  let g : E → W := u.weakDerivLp
  have hcomp (j : Fin (Module.finrank ℝ V)) :
      ∃ Uj : TauCeti.W1p volume Ω p,
        (TauCeti.W1p.value Uj : E → ℝ) =ᵐ[volume.restrict Ω] (fun x ↦ ⟪bV j, u x⟫_ℝ) ∧
        (TauCeti.W1p.gradient Uj : E → E) =ᵐ[volume.restrict Ω]
          (fun x ↦ ⟪bV j, L (g x)⟫_ℝ • e₀) := by
    let uj : E → ℝ := fun x ↦ ⟪bV j, u x⟫_ℝ
    let gj : E → E := fun x ↦ ⟪bV j, L (g x)⟫_ℝ • e₀
    have huj_mem : MemLp uj p (volume.restrict Ω) :=
      (innerSL ℝ (bV j)).comp_memLp u.toLp
    let Tgj : W →L[ℝ] (E →L[ℝ] ℝ) :=
      (innerSL ℝ : E →L[ℝ] (E →L[ℝ] ℝ)).comp
        ((ContinuousLinearMap.toSpanSingleton ℝ e₀).comp ((innerSL ℝ (bV j)).comp L))
    have hgj_mem : MemLp (fun x ↦ innerSL ℝ (gj x)) p (volume.restrict Ω) :=
      Tgj.comp_memLp u.weakDerivLp
    have hweak : HasWeakFDerivOn volume Ω uj (fun x ↦ innerSL ℝ (gj x)) := by
      refine TauCeti.hasWeakFDerivOn_iff.mpr fun v ↦
        TauCeti.hasWeakLineDerivOn_iff_testFunction.mpr
          ⟨inferInstance, IntegrableOn.locallyIntegrableOn (huj_mem.integrable Fact.out),
            IntegrableOn.locallyIntegrableOn
              ((((ContinuousLinearMap.apply ℝ ℝ v).comp Tgj).comp_memLp u.weakDerivLp).integrable
                Fact.out),
            fun φ ↦ ?_⟩
      have hv_repr : v = ⟪e₀, v⟫_ℝ • e₀ := by
        conv_lhs => rw [← bE.sum_repr' v]
        simp [e₀]
      let ψ : 𝓓(Ω, W) :=
        TestFunction.postcompCLM (ContinuousLinearMap.toSpanSingleton ℝ (L.adjoint (bV j))) φ
      have hψ_eval (x : E) : ψ x = φ x • L.adjoint (bV j) := rfl
      have hadj_ψ (x : E) : firstOrderApply (adjointSymbolCLM A) ψ x =
          (adjointSymbolCLM A e₀) (lineDeriv ℝ (φ : E → ℝ) x e₀ • L.adjoint (bV j)) := by
        rw [firstOrderApply_eq_sum bE, Fin.sum_univ_one]
        have hfd : fderiv ℝ (ψ : E → W) x e₀ =
            lineDeriv ℝ (φ : E → ℝ) x e₀ • L.adjoint (bV j) := by
          have hd := ((φ.contDiff.differentiable (by simp) x).hasFDerivAt.smul_const
            (L.adjoint (bV j))).fderiv
          change fderiv ℝ (fun y ↦ φ y • L.adjoint (bV j)) x e₀ = _
          rw [hd]; simp [(φ.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv]
        dsimp only [e₀]; rw [hfd]
      have htest := (hasWeakFirstOrderDerivOn_iff_testFunction
        (IntegrableOn.locallyIntegrableOn ((Lp.memLp u.toLp).integrable Fact.out))
        (IntegrableOn.locallyIntegrableOn ((Lp.memLp u.weakDerivLp).integrable Fact.out))).mp
        u.hasWeakFirstOrderDerivOn_weakDerivLp ψ
      have h1 : ∀ x, ⟪u x, firstOrderApply (adjointSymbolCLM A) ψ x⟫_ℝ =
          lineDeriv ℝ (φ : E → ℝ) x e₀ * uj x := fun x ↦ by
        rw [hadj_ψ, adjointSymbolCLM_apply, adjointSymbol_def,
          ContinuousLinearMap.adjoint_inner_right, inner_smul_right,
          ContinuousLinearMap.adjoint_inner_right, hLA]
        simp only [uj, real_inner_comm (u x) (bV j)]
      have h2 : ∀ x, ⟪g x, ψ x⟫_ℝ = φ x * ⟪bV j, L (g x)⟫_ℝ := fun x ↦ by
        rw [hψ_eval, inner_smul_right, ContinuousLinearMap.adjoint_inner_right, real_inner_comm]
      have hψ_nhds_zero {x : E} (hx : x ∉ (Ω : Set E)) : (ψ : E → W) =ᶠ[𝓝 x] 0 :=
        Filter.eventuallyEq_iff_exists_mem.mpr
          ⟨(tsupport (ψ : E → W))ᶜ,
            (isClosed_tsupport _).isOpen_compl.mem_nhds fun hm ↦ hx (ψ.tsupport_subset hm),
            fun y hy ↦ image_eq_zero_of_notMem_tsupport hy⟩
      have hint_eq : ∫ x in Ω, (lineDeriv ℝ (φ : E → ℝ) x e₀ * uj x +
          φ x * ⟪bV j, L (g x)⟫_ℝ) = 0 := by
        simp_rw [← h1, ← h2]
        rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
          have hx0 : ψ x = 0 := ψ.zero_on_compl hx
          have hax0 : firstOrderApply (adjointSymbolCLM A) ψ x = 0 := by
            rw [firstOrderApply_eq_sum bE, Fin.sum_univ_one,
              (hψ_nhds_zero hx).fderiv_eq, fderiv_zero]; simp
          simp [hx0, hax0]]
        have hint_a : Integrable (fun x ↦ ⟪u x, firstOrderApply (adjointSymbolCLM A) ψ x⟫_ℝ)
            volume := by
          have hsupp : Function.support
              (fun x ↦ ⟪u x, firstOrderApply (adjointSymbolCLM A) ψ x⟫_ℝ) ⊆
                tsupport (φ : E → ℝ) := fun x hx ↦ by
            by_contra hm
            change ¬ ⟪u x, firstOrderApply (adjointSymbolCLM A) ψ x⟫_ℝ = 0 at hx
            apply hx
            have hxΩ : x ∉ (Ω : Set E) := fun hΩ ↦ by
              have h0 : (φ : E → ℝ) =ᶠ[𝓝 x] 0 :=
                Filter.eventuallyEq_iff_exists_mem.mpr
                  ⟨(tsupport (φ : E → ℝ))ᶜ, (isClosed_tsupport _).isOpen_compl.mem_nhds hm,
                    fun y hy ↦ image_eq_zero_of_notMem_tsupport hy⟩
              have hψ0 : (ψ : E → W) =ᶠ[𝓝 x] 0 := h0.mono fun y hy ↦ by simp [ψ, hy]
              apply hx
              rw [firstOrderApply_eq_sum bE, Fin.sum_univ_one, hψ0.fderiv_eq, fderiv_zero]; simp
            have hax0 : firstOrderApply (adjointSymbolCLM A) ψ x = 0 := by
              rw [firstOrderApply_eq_sum bE, Fin.sum_univ_one,
                (hψ_nhds_zero hxΩ).fderiv_eq, fderiv_zero]; simp
            simp [hax0]
          refine (integrableOn_iff_integrable_of_support_subset hsupp).mp ?_
          have hcont : Continuous (fun x ↦ firstOrderApply (adjointSymbolCLM A) ψ x) := by
            simp_rw [firstOrderApply_eq_sum bE, Fin.sum_univ_one]
            exact (adjointSymbolCLM A (bE 0)).continuous.comp
              ((ψ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const)
          obtain ⟨C, hC⟩ := φ.hasCompactSupport.isCompact.exists_bound_of_continuousOn
            hcont.continuousOn
          refine ((IntegrableOn.mono_set ((Lp.memLp u.toLp).integrable Fact.out)
            φ.tsupport_subset).norm.const_mul (max C 0)).mono'
            (continuous_inner.comp_aestronglyMeasurable₂
              ((Lp.memLp u.toLp).aestronglyMeasurable.mono_set φ.tsupport_subset)
              hcont.aestronglyMeasurable) ?_
          filter_upwards [ae_restrict_mem (isClosed_tsupport _).measurableSet] with x hx
          rw [Real.norm_eq_abs, mul_comm]
          exact (abs_real_inner_le_norm _ _).trans
            (mul_le_mul_of_nonneg_left ((hC x hx).trans (le_max_left C 0)) (norm_nonneg _))
        have hint_b : Integrable (fun x ↦ ⟪g x, ψ x⟫_ℝ) volume := by
          have hsupp : Function.support (fun x ↦ ⟪g x, ψ x⟫_ℝ) ⊆ tsupport (φ : E → ℝ) :=
            fun x hx ↦ by
              by_contra hm
              apply hx
              have h0 : (φ : E → ℝ) x = 0 := image_eq_zero_of_notMem_tsupport hm
              simp [ψ, h0]
          refine (integrableOn_iff_integrable_of_support_subset hsupp).mp ?_
          obtain ⟨C, hC⟩ := ψ.hasCompactSupport.exists_bound_of_continuous ψ.continuous
          refine ((IntegrableOn.mono_set ((Lp.memLp u.weakDerivLp).integrable Fact.out)
            φ.tsupport_subset).norm.const_mul C).mono'
            (continuous_inner.comp_aestronglyMeasurable₂
              ((Lp.memLp u.weakDerivLp).aestronglyMeasurable.mono_set φ.tsupport_subset)
              ψ.continuous.aestronglyMeasurable) ?_
          filter_upwards with x
          rw [Real.norm_eq_abs, mul_comm]
          exact (abs_real_inner_le_norm _ _).trans
            (mul_le_mul_of_nonneg_left (hC x) (norm_nonneg _))
        rw [integral_add hint_a hint_b, htest, neg_add_cancel]
      have hpt (x : E) : lineDeriv ℝ (φ : E → ℝ) x v * uj x + φ x * innerSL ℝ (gj x) v =
          ⟪e₀, v⟫_ℝ * (lineDeriv ℝ (φ : E → ℝ) x e₀ * uj x + φ x * ⟪bV j, L (g x)⟫_ℝ) := by
        have hdiff := φ.contDiff.differentiable (by simp) x
        have hld : lineDeriv ℝ (φ : E → ℝ) x v = ⟪e₀, v⟫_ℝ * lineDeriv ℝ (φ : E → ℝ) x e₀ := by
          rw [hdiff.lineDeriv_eq_fderiv, hdiff.lineDeriv_eq_fderiv]
          conv_lhs => rw [hv_repr]
          rw [map_smul, smul_eq_mul]
        have hin : innerSL ℝ (gj x) v = ⟪e₀, v⟫_ℝ * ⟪bV j, L (g x)⟫_ℝ := by
          simp only [innerSL_apply_apply, gj, real_inner_smul_left]; ring
        rw [hld, hin]; ring
      have hint1 : Integrable (fun x ↦ lineDeriv ℝ (φ : E → ℝ) x v • uj x) volume := by
        have hsupp : Function.support (fun x ↦ lineDeriv ℝ (φ : E → ℝ) x v • uj x) ⊆
            tsupport (φ : E → ℝ) := fun x hx ↦ by
          by_contra hm
          apply hx
          have h0 : (φ : E → ℝ) =ᶠ[𝓝 x] 0 :=
            Filter.eventuallyEq_iff_exists_mem.mpr
              ⟨(tsupport (φ : E → ℝ))ᶜ, (isClosed_tsupport _).isOpen_compl.mem_nhds hm,
                fun y hy ↦ image_eq_zero_of_notMem_tsupport hy⟩
          have hld0 : lineDeriv ℝ (φ : E → ℝ) x v = 0 := by
            rw [(φ.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv,
              h0.fderiv_eq, fderiv_zero]; simp
          simp [hld0]
        refine (integrableOn_iff_integrable_of_support_subset hsupp).mp ?_
        have hcont : Continuous (fun x ↦ lineDeriv ℝ (φ : E → ℝ) x v) := by
          have hcongr : (fun x ↦ lineDeriv ℝ (φ : E → ℝ) x v) =
              fun x ↦ fderiv ℝ (φ : E → ℝ) x v :=
            funext fun x ↦ (φ.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv
          rw [hcongr]
          exact ((φ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const)
        obtain ⟨C, hC⟩ := φ.hasCompactSupport.isCompact.exists_bound_of_continuousOn
          hcont.continuousOn
        refine ((IntegrableOn.mono_set (huj_mem.integrable Fact.out)
          φ.tsupport_subset).norm.const_mul (max C 0)).mono'
          (hcont.aestronglyMeasurable.smul
            ((huj_mem.aestronglyMeasurable).mono_set φ.tsupport_subset)) ?_
        filter_upwards [ae_restrict_mem (isClosed_tsupport _).measurableSet] with x hx
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_right ((hC x hx).trans (le_max_left C 0)) (norm_nonneg _)
      have hint2 : Integrable (fun x ↦ (φ : E → ℝ) x • innerSL ℝ (gj x) v) volume := by
        have hsupp : Function.support (fun x ↦ (φ : E → ℝ) x • innerSL ℝ (gj x) v) ⊆
            tsupport (φ : E → ℝ) := fun x hx ↦ by
          by_contra hm
          apply hx
          simp [image_eq_zero_of_notMem_tsupport hm]
        refine (integrableOn_iff_integrable_of_support_subset hsupp).mp ?_
        obtain ⟨C, hC⟩ := φ.hasCompactSupport.exists_bound_of_continuous φ.continuous
        have hgjv : IntegrableOn (fun x ↦ innerSL ℝ (gj x) v) Ω volume :=
          (((ContinuousLinearMap.apply ℝ ℝ v).comp Tgj).comp_memLp u.weakDerivLp).integrable
            Fact.out
        exact (IntegrableOn.mono_set hgjv φ.tsupport_subset).bdd_mul
          φ.continuous.aestronglyMeasurable (Filter.Eventually.of_forall hC)
      rw [eq_neg_iff_add_eq_zero, ← integral_add hint1 hint2]
      have hsmul (x : E) : lineDeriv ℝ (φ : E → ℝ) x v • uj x +
          (φ : E → ℝ) x • innerSL ℝ (gj x) v =
          lineDeriv ℝ (φ : E → ℝ) x v * uj x + (φ : E → ℝ) x * innerSL ℝ (gj x) v := rfl
      simp only [hsmul, hpt, integral_const_mul]
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        have hx0 : (φ : E → ℝ) x = 0 := φ.zero_on_compl hx
        have h0 : (φ : E → ℝ) =ᶠ[𝓝 x] 0 :=
          Filter.eventuallyEq_iff_exists_mem.mpr
            ⟨(tsupport (φ : E → ℝ))ᶜ,
              (isClosed_tsupport _).isOpen_compl.mem_nhds fun hm ↦ hx (φ.tsupport_subset hm),
              fun y hy ↦ image_eq_zero_of_notMem_tsupport hy⟩
        have hld0 : lineDeriv ℝ (φ : E → ℝ) x e₀ = 0 := by
          rw [(φ.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv,
            h0.fderiv_eq, fderiv_zero]; simp
        simp [hx0, hld0], hint_eq, mul_zero]
    obtain ⟨Uj, hUj_val, hUj_grad⟩ :=
      TauCeti.W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn huj_mem hgj_mem hweak
    refine ⟨Uj, hUj_val, hUj_grad.trans (.of_forall fun x ↦ ?_)⟩
    exact (InnerProductSpace.toDual ℝ E).symm_apply_apply (gj x)
  choose U hU_val hU_grad using hcomp
  refine ⟨U, hU_val, fun j ↦ ?_⟩
  have hval_norm : ‖TauCeti.W1p.value (U j)‖ ≤ ‖u.toLp‖ := by
    rw [Lp.norm_def, Lp.norm_def,
      ENNReal.toReal_le_toReal (Lp.eLpNorm_ne_top _) (Lp.eLpNorm_ne_top _),
      eLpNorm_congr_ae (hU_val j)]
    exact eLpNorm_mono
      ((innerSL ℝ (bV j)).continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable u.toLp))
      fun x ↦ by
        rw [Real.norm_eq_abs]; exact (abs_real_inner_le_norm _ _).trans <| by
          rw [bV.orthonormal.1 j, one_mul]
  have hgrad_norm : ‖TauCeti.W1p.gradient (U j)‖ ≤ ‖L‖ * ‖u.weakDerivLp‖ := by
    rw [Lp.norm_def, Lp.norm_def, ← ENNReal.toReal_ofReal (norm_nonneg L), ← ENNReal.toReal_mul]
    refine ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top _)) ?_
    rw [eLpNorm_congr_ae (hU_grad j), ← Real.eNorm_of_nonneg (norm_nonneg L),
      ← eLpNorm_const_smul ‖L‖ (u.weakDerivLp : E → W) p (volume.restrict Ω)]
    exact eLpNorm_mono
      (((ContinuousLinearMap.toSpanSingleton ℝ e₀).comp
        ((innerSL ℝ (bV j)).comp L)).continuous.comp_aestronglyMeasurable
        (Lp.aestronglyMeasurable u.weakDerivLp)) fun x ↦ by
      rw [norm_smul, he₀_norm, mul_one, Real.norm_eq_abs, Pi.smul_apply, norm_smul,
        Real.norm_of_nonneg (norm_nonneg L)]
      exact (abs_real_inner_le_norm _ _).trans <| by
        rw [bV.orthonormal.1 j, one_mul]; exact ContinuousLinearMap.le_opNorm L _
  calc ‖U j‖
      ≤ ‖TauCeti.W1p.value (U j)‖ + ‖TauCeti.W1p.gradient (U j)‖ :=
        TauCeti.W1p.norm_le_norm_value_add_norm_gradient (U j)
    _ ≤ ‖u.toLp‖ + ‖L‖ * ‖u.weakDerivLp‖ := add_le_add hval_norm hgrad_norm
    _ ≤ (1 + ‖L‖) * (‖u.toLp‖ + ‖u.weakDerivLp‖) := by
        nlinarith [norm_nonneg L, norm_nonneg u.toLp, norm_nonneg u.weakDerivLp]
    _ = C * ‖u‖ := rfl

end OneDimKorn

end OperatorBV
