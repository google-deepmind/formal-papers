/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Pow
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Weighted Spaces of Holomorphic Functions $H^\infty_v(\mathbb{D})$ and $H^0_v(\mathbb{D})$

Constructs the canonical Banach spaces `Complex.WeightedAnalytic.WeightedDiskInfty`
($H^\infty_v(\mathbb{D})$) and `Complex.WeightedAnalytic.WeightedDiskZero` ($H^0_v(\mathbb{D})$)
of weighted holomorphic functions on `Metric.ball (0 : ℂ) 1` for radial weights `v : ℝ → ℝ` on
`[0, 1)`, together with normalized and log-convex disk weights, comparison order, the shift
weight, continuous inclusions, and disk monomials.

## Main declarations

* `Complex.WeightedAnalytic.IsDiskWeight`, `IsNormalizedDiskWeight`, `IsLogConvexDiskWeight`,
  `DiskWeightPreceq`, `DiskWeightEquiv`, `diskShiftWeight`, `IsDiskWeight.shift`,
  `tendsto_pow_mul_iff_tendsto_zero`, `isLogConvexDiskWeight_one_sub`,
  `not_isDiskWeight_const_one`.
* `Complex.WeightedAnalytic.WeightedDiskInfty`, `WeightedDiskInfty.mkOfDifferentiableOn`,
  `WeightedDiskInfty.norm_eq_iSup`, `WeightedDiskInfty.tendsto_apply_of_tendsto`,
  `WeightedDiskInfty.inclusionCLM`.
* `Complex.WeightedAnalytic.WeightedDiskZero`, `WeightedDiskZero.mkOfDifferentiableOn`,
  `WeightedDiskZero.toInftyCLM`, `WeightedDiskZero.inclusionCLM`, `diskMonomialZero`,
  `diskMonomial`.

## References

* Gerhard Schindl, *The differentiation and integration operator on weighted spaces of analytic
  functions in the weight sequence setting*, arXiv:2610.11902 (2026) (source licensed under CC
  BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter Metric Set Topology

namespace Complex.WeightedAnalytic

/-! ### Section 1: Disk Radial Weights -/

section DiskWeights

/-- A radial weight on the unit disc: positive, continuous, antitone on `[0, 1)`, tending to `0`
as `t → 1⁻`. -/
def IsDiskWeight (v : ℝ → ℝ) : Prop :=
  (∀ t ∈ Set.Ico (0 : ℝ) 1, 0 < v t) ∧ ContinuousOn v (Set.Ico (0 : ℝ) 1) ∧
    AntitoneOn v (Set.Ico (0 : ℝ) 1) ∧ Tendsto v (𝓝[<] 1) (𝓝 0)

theorem isDiskWeight_iff (v : ℝ → ℝ) :
    IsDiskWeight v ↔ (∀ t ∈ Set.Ico (0 : ℝ) 1, 0 < v t) ∧ ContinuousOn v (Set.Ico (0 : ℝ) 1) ∧
      AntitoneOn v (Set.Ico (0 : ℝ) 1) ∧ Tendsto v (𝓝[<] 1) (𝓝 0) := Iff.rfl

theorem IsDiskWeight.pos {v : ℝ → ℝ} (hv : IsDiskWeight v) {t : ℝ}
    (ht : t ∈ Set.Ico (0 : ℝ) 1) : 0 < v t := hv.1 t ht

theorem IsDiskWeight.nonneg {v : ℝ → ℝ} (hv : IsDiskWeight v) {t : ℝ}
    (ht : t ∈ Set.Ico (0 : ℝ) 1) : 0 ≤ v t := (hv.pos ht).le

theorem IsDiskWeight.ne_zero {v : ℝ → ℝ} (hv : IsDiskWeight v) {t : ℝ}
    (ht : t ∈ Set.Ico (0 : ℝ) 1) : v t ≠ 0 := (hv.pos ht).ne'

theorem IsDiskWeight.continuousOn {v : ℝ → ℝ} (hv : IsDiskWeight v) :
    ContinuousOn v (Set.Ico (0 : ℝ) 1) := hv.2.1

theorem IsDiskWeight.antitoneOn {v : ℝ → ℝ} (hv : IsDiskWeight v) :
    AntitoneOn v (Set.Ico (0 : ℝ) 1) := hv.2.2.1

theorem IsDiskWeight.tendsto_zero {v : ℝ → ℝ} (hv : IsDiskWeight v) :
    Tendsto v (𝓝[<] 1) (𝓝 0) := hv.2.2.2

theorem IsDiskWeight.le_zero {v : ℝ → ℝ} (hv : IsDiskWeight v) {t : ℝ}
    (ht : t ∈ Set.Ico (0 : ℝ) 1) : v t ≤ v 0 :=
  hv.antitoneOn (left_mem_Ico.mpr zero_lt_one) ht ht.1

theorem IsDiskWeight.exists_radius_lt {v : ℝ → ℝ} (hv : IsDiskWeight v) {δ' : ℝ} (hδ' : 0 < δ') :
    ∃ r < (1 : ℝ), ∀ z ∈ Metric.ball (0 : ℂ) 1, r ≤ ‖z‖ → v ‖z‖ < δ' := by
  obtain ⟨U, hUopen, h1U, hUs⟩ := mem_nhdsWithin.mp (Metric.tendsto_nhds.mp hv.tendsto_zero δ' hδ')
  obtain ⟨δ, _, hball⟩ := Metric.isOpen_iff.mp hUopen 1 h1U
  refine ⟨1 - δ / 2, by linarith, fun z hz hrz ↦ ?_⟩
  have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hlt : dist (v ‖z‖) 0 < δ' := hUs ⟨hball (Metric.mem_ball.mpr
    (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)), hz_lt⟩
  rwa [Real.dist_eq, sub_zero, abs_of_nonneg (hv.nonneg ⟨norm_nonneg z, hz_lt⟩)] at hlt

theorem tendsto_pow_mul_iff_tendsto_zero (v : ℝ → ℝ) :
    (∀ k : ℕ, Tendsto (fun t : ℝ ↦ t ^ k * v t) (𝓝[<] 1) (𝓝 0)) ↔
      Tendsto v (𝓝[<] 1) (𝓝 0) :=
  ⟨fun h ↦ by simpa using h 0, fun hv k ↦ by
    simpa using (((continuous_pow k).tendsto (1 : ℝ)).mono_left nhdsWithin_le_nhds).mul hv⟩

/-- A normalized disk weight satisfies `IsDiskWeight v` and `v 0 = 1`. -/
def IsNormalizedDiskWeight (v : ℝ → ℝ) : Prop := IsDiskWeight v ∧ v 0 = 1

theorem isNormalizedDiskWeight_iff (v : ℝ → ℝ) :
    IsNormalizedDiskWeight v ↔ IsDiskWeight v ∧ v 0 = 1 := Iff.rfl

/-- A disk weight `v` is log-convex if `t ↦ -Real.log (v (Real.exp t))` is convex on `(-∞, 0)`. -/
def IsLogConvexDiskWeight (v : ℝ → ℝ) : Prop :=
  IsDiskWeight v ∧ ConvexOn ℝ (Set.Iio (0 : ℝ)) (fun t : ℝ ↦ -Real.log (v (Real.exp t)))

theorem isLogConvexDiskWeight_iff (v : ℝ → ℝ) : IsLogConvexDiskWeight v ↔
    IsDiskWeight v ∧ ConvexOn ℝ (Set.Iio (0 : ℝ)) (fun t : ℝ ↦ -Real.log (v (Real.exp t))) :=
  Iff.rfl

lemma IsLogConvexDiskWeight.isDiskWeight {v : ℝ → ℝ} (hv : IsLogConvexDiskWeight v) :
    IsDiskWeight v := hv.1

lemma IsLogConvexDiskWeight.convexOn {v : ℝ → ℝ} (hv : IsLogConvexDiskWeight v) :
    ConvexOn ℝ (Set.Iio (0 : ℝ)) (fun t : ℝ ↦ -Real.log (v (Real.exp t))) := hv.2

/-- Weight domination preorder `v₁ ⪯ v₂`: `∃ C ≥ 1, ∀ t ∈ [0, 1), v₂ t ≤ C * v₁ t`. -/
def DiskWeightPreceq (v₁ v₂ : ℝ → ℝ) : Prop :=
  ∃ C ≥ (1 : ℝ), ∀ t ∈ Set.Ico (0 : ℝ) 1, v₂ t ≤ C * v₁ t

theorem diskWeightPreceq_iff (v₁ v₂ : ℝ → ℝ) :
    DiskWeightPreceq v₁ v₂ ↔ ∃ C ≥ (1 : ℝ), ∀ t ∈ Set.Ico (0 : ℝ) 1, v₂ t ≤ C * v₁ t := Iff.rfl

theorem DiskWeightPreceq.refl (v : ℝ → ℝ) : DiskWeightPreceq v v :=
  ⟨1, le_rfl, fun _ _ ↦ by rw [one_mul]⟩

theorem DiskWeightPreceq.trans {v₁ v₂ v₃ : ℝ → ℝ}
    (h₁₂ : DiskWeightPreceq v₁ v₂) (h₂₃ : DiskWeightPreceq v₂ v₃) : DiskWeightPreceq v₁ v₃ := by
  rcases h₁₂ with ⟨C₁, hC₁, h₁⟩; rcases h₂₃ with ⟨C₂, hC₂, h₂⟩
  exact ⟨C₂ * C₁, one_le_mul_of_one_le_of_one_le hC₂ hC₁, fun t ht ↦
    (h₂ t ht).trans <| (mul_le_mul_of_nonneg_left (h₁ t ht) (by linarith)).trans_eq
      (mul_assoc _ _ _).symm⟩

/-- Mutual equivalence `v₁ ∼ v₂` of radial disk weights on `[0, 1)`. -/
def DiskWeightEquiv (v₁ v₂ : ℝ → ℝ) : Prop := DiskWeightPreceq v₁ v₂ ∧ DiskWeightPreceq v₂ v₁

theorem diskWeightEquiv_iff (v₁ v₂ : ℝ → ℝ) :
    DiskWeightEquiv v₁ v₂ ↔ DiskWeightPreceq v₁ v₂ ∧ DiskWeightPreceq v₂ v₁ := Iff.rfl

theorem DiskWeightEquiv.refl (v : ℝ → ℝ) : DiskWeightEquiv v v :=
  ⟨DiskWeightPreceq.refl v, DiskWeightPreceq.refl v⟩

theorem DiskWeightEquiv.symm {v₁ v₂ : ℝ → ℝ} (h : DiskWeightEquiv v₁ v₂) :
    DiskWeightEquiv v₂ v₁ := ⟨h.2, h.1⟩

theorem DiskWeightEquiv.trans {v₁ v₂ v₃ : ℝ → ℝ}
    (h₁₂ : DiskWeightEquiv v₁ v₂) (h₂₃ : DiskWeightEquiv v₂ v₃) :
    DiskWeightEquiv v₁ v₃ := ⟨h₁₂.1.trans h₂₃.1, h₂₃.2.trans h₁₂.2⟩

/-- The shifted radial weight `w(t) = (1 - t) * v(t)`. -/
def diskShiftWeight (v : ℝ → ℝ) (t : ℝ) : ℝ := (1 - t) * v t

theorem diskShiftWeight_def (v : ℝ → ℝ) : diskShiftWeight v = fun t : ℝ ↦ (1 - t) * v t := rfl

@[simp, grind =] theorem diskShiftWeight_apply (v : ℝ → ℝ) (t : ℝ) :
    diskShiftWeight v t = (1 - t) * v t := rfl

theorem IsDiskWeight.shift {v : ℝ → ℝ} (hv : IsDiskWeight v) :
    IsDiskWeight (diskShiftWeight v) := by
  refine ⟨fun t ht ↦ mul_pos (sub_pos.mpr ht.2) (hv.pos ht),
    (continuousOn_const.sub continuousOn_id).mul hv.continuousOn,
    fun a ha b hb hab ↦ mul_le_mul (sub_le_sub_left hab 1) (hv.antitoneOn ha hb hab)
      (hv.nonneg hb) (sub_nonneg.mpr ha.2.le), ?_⟩
  rw [diskShiftWeight_def]
  have h1 : Tendsto (fun t : ℝ ↦ 1 - t) (𝓝[<] 1) (𝓝 (1 - 1)) :=
    ((continuous_const.sub continuous_id).tendsto (1 : ℝ)).mono_left nhdsWithin_le_nhds
  simpa using h1.mul hv.tendsto_zero

theorem not_isDiskWeight_const_one : ¬ IsDiskWeight (fun _ : ℝ ↦ (1 : ℝ)) := fun h ↦
  one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h.tendsto_zero)

theorem isLogConvexDiskWeight_one_sub : IsLogConvexDiskWeight (fun t : ℝ ↦ 1 - t) := by
  have h1 : Tendsto (fun t : ℝ ↦ 1 - t) (𝓝[<] 1) (𝓝 (1 - 1)) :=
    ((continuous_const.sub continuous_id).tendsto (1 : ℝ)).mono_left nhdsWithin_le_nhds
  refine ⟨⟨fun _ ht ↦ sub_pos.mpr ht.2, continuousOn_const.sub continuousOn_id,
    fun _ _ _ _ hab ↦ sub_le_sub_left hab 1, by simpa using h1⟩, ?_⟩
  let φ : ℝ → ℝ := fun t ↦ -Real.log (1 - Real.exp t)
  have hderiv : ∀ t ∈ Set.Iio (0 : ℝ), HasDerivAt φ (Real.exp t / (1 - Real.exp t)) t := by
    intro t ht
    have hd1 : HasDerivAt (fun s : ℝ ↦ 1 - Real.exp s) (-Real.exp t) t := by
      simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (Real.hasDerivAt_exp t)
    have hd3 := (hd1.log (sub_pos.mpr (Real.exp_lt_one_iff.mpr ht)).ne').fun_neg
    rwa [neg_div, neg_neg] at hd3
  refine MonotoneOn.convexOn_of_deriv (convex_Iio 0)
    (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt)
    (by rw [isOpen_Iio.interior_eq]; exact fun t ht ↦
      (hderiv t ht).differentiableAt.differentiableWithinAt) ?_
  rw [isOpen_Iio.interior_eq]; intro a ha b hb hab
  rw [(hderiv a ha).deriv, (hderiv b hb).deriv,
    div_le_div_iff₀ (sub_pos.mpr (Real.exp_lt_one_iff.mpr ha))
      (sub_pos.mpr (Real.exp_lt_one_iff.mpr hb))]
  have hexp : Real.exp a ≤ Real.exp b := Real.exp_le_exp.mpr hab; nlinarith

end DiskWeights

/-! ### Section 2: The Banach Spaces `WeightedDiskInfty` and `WeightedDiskZero` -/

private lemma norm_mem_Ico {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) : ‖z‖ ∈ Set.Ico (0 : ℝ) 1 :=
  ⟨norm_nonneg z, mem_ball_zero_iff.mp hz⟩

/-- The weighted Banach space $H^\infty_v(\mathbb{D})$ of holomorphic functions on
`Metric.ball (0 : ℂ) 1` (extended by `0` outside) with bounded weighted supremum
`⨆ z : ball 0 1, ‖f z‖ * v ‖z‖`. -/
structure WeightedDiskInfty (v : ℝ → ℝ) (hv : IsDiskWeight v) where
  /-- The underlying function `ℂ → ℂ`, normalized to vanish outside `Metric.ball (0 : ℂ) 1`. -/
  toFun : ℂ → ℂ
  /-- Holomorphicity on `Metric.ball (0 : ℂ) 1`. -/
  differentiableOn' : DifferentiableOn ℂ toFun (Metric.ball (0 : ℂ) 1)
  /-- Uniform boundedness of `‖toFun z‖ * v ‖z‖` on `Metric.ball (0 : ℂ) 1`. -/
  bddAbove' : BddAbove (Set.range fun z : Metric.ball (0 : ℂ) 1 ↦ ‖toFun z.val‖ * v ‖z.val‖)
  /-- Normalization to `0` outside `Metric.ball (0 : ℂ) 1`. -/
  eq_zero_of_notMem' : ∀ z, z ∉ Metric.ball (0 : ℂ) 1 → toFun z = 0

namespace WeightedDiskInfty

section Core

variable {v : ℝ → ℝ} {hv : IsDiskWeight v}

instance instFunLike : FunLike (WeightedDiskInfty v hv) ℂ ℂ where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; cases h; rfl

theorem differentiableOn (f : WeightedDiskInfty v hv) :
    DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1) := f.differentiableOn'

theorem continuousOn (f : WeightedDiskInfty v hv) :
    ContinuousOn f (Metric.ball (0 : ℂ) 1) := f.differentiableOn.continuousOn

theorem bddAbove (f : WeightedDiskInfty v hv) :
    BddAbove (Set.range fun z : Metric.ball (0 : ℂ) 1 ↦ ‖f z.val‖ * v ‖z.val‖) := f.bddAbove'

theorem eq_zero_of_notMem (f : WeightedDiskInfty v hv) {z : ℂ}
    (hz : z ∉ Metric.ball (0 : ℂ) 1) : f z = 0 := f.eq_zero_of_notMem' z hz

@[ext] theorem ext {f g : WeightedDiskInfty v hv}
    (h : ∀ z ∈ Metric.ball (0 : ℂ) 1, f z = g z) : f = g :=
  DFunLike.ext f g fun z ↦ by
    by_cases hz : z ∈ Metric.ball (0 : ℂ) 1
    · exact h z hz
    · rw [f.eq_zero_of_notMem hz, g.eq_zero_of_notMem hz]

/-- Constructs an element of `WeightedDiskInfty v hv` from a bounded weighted holomorphic
function on `Metric.ball 0 1`, extended by `0` outside the unit disc. -/
def mkOfDifferentiableOn (f : ℂ → ℂ)
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1))
    (hb : BddAbove (Set.range fun z : Metric.ball (0 : ℂ) 1 ↦ ‖f z.val‖ * v ‖z.val‖)) :
    WeightedDiskInfty v hv where
  toFun := (Metric.ball (0 : ℂ) 1).indicator f
  differentiableOn' := hf.congr fun _ hz ↦ indicator_of_mem hz f
  bddAbove' := by
    rcases hb with ⟨M, hM⟩
    exact ⟨M, by rintro _ ⟨z, rfl⟩; dsimp only; rw [indicator_of_mem z.property]; exact hM ⟨z, rfl⟩⟩
  eq_zero_of_notMem' _ hz := indicator_of_notMem hz f

@[simp, grind =] theorem mkOfDifferentiableOn_apply_of_mem {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1))
    (hb : BddAbove (Set.range fun z : Metric.ball (0 : ℂ) 1 ↦ ‖f z.val‖ * v ‖z.val‖))
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    mkOfDifferentiableOn (hv := hv) f hf hb z = f z := indicator_of_mem hz f

@[simp, grind =] theorem mkOfDifferentiableOn_apply_of_notMem {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1))
    (hb : BddAbove (Set.range fun z : Metric.ball (0 : ℂ) 1 ↦ ‖f z.val‖ * v ‖z.val‖))
    {z : ℂ} (hz : z ∉ Metric.ball (0 : ℂ) 1) :
    mkOfDifferentiableOn (hv := hv) f hf hb z = 0 := indicator_of_notMem hz f

private lemma bddAbove_add_or_sub {f g : WeightedDiskInfty v hv} {op : ℂ → ℂ → ℂ}
    (hop : ∀ x y, ‖op x y‖ ≤ ‖x‖ + ‖y‖) :
    BddAbove (Set.range fun z : Metric.ball (0 : ℂ) 1 ↦ ‖op (f z.val) (g z.val)‖ * v ‖z.val‖) := by
  rcases f.bddAbove with ⟨M₁, hM₁⟩; rcases g.bddAbove with ⟨M₂, hM₂⟩
  refine ⟨M₁ + M₂, ?_⟩; rintro _ ⟨z, rfl⟩; dsimp only
  calc ‖op (f z.val) (g z.val)‖ * v ‖z.val‖ ≤ (‖f z.val‖ + ‖g z.val‖) * v ‖z.val‖ :=
        mul_le_mul_of_nonneg_right (hop _ _) (hv.nonneg (norm_mem_Ico z.property))
    _ = ‖f z.val‖ * v ‖z.val‖ + ‖g z.val‖ * v ‖z.val‖ := add_mul _ _ _
    _ ≤ M₁ + M₂ := add_le_add (hM₁ ⟨z, rfl⟩) (hM₂ ⟨z, rfl⟩)

instance instZero : Zero (WeightedDiskInfty v hv) where
  zero := ⟨0, differentiableOn_const 0, ⟨0, by rintro _ ⟨z, rfl⟩; simp⟩, fun _ _ ↦ rfl⟩

instance instAdd : Add (WeightedDiskInfty v hv) where
  add f g := ⟨fun z ↦ f z + g z, f.differentiableOn.add g.differentiableOn,
    by exact bddAbove_add_or_sub norm_add_le,
    fun z hz ↦ by rw [f.eq_zero_of_notMem hz, g.eq_zero_of_notMem hz, add_zero]⟩

instance instNeg : Neg (WeightedDiskInfty v hv) where
  neg f := ⟨fun z ↦ -f z, f.differentiableOn.neg,
    by rcases f.bddAbove with ⟨M, hM⟩; exact ⟨M, by rintro _ ⟨z, rfl⟩; simpa using hM ⟨z, rfl⟩⟩,
    fun z hz ↦ by rw [f.eq_zero_of_notMem hz, neg_zero]⟩

instance instSub : Sub (WeightedDiskInfty v hv) where
  sub f g := ⟨fun z ↦ f z - g z, f.differentiableOn.sub g.differentiableOn,
    by exact bddAbove_add_or_sub norm_sub_le,
    fun z hz ↦ by rw [f.eq_zero_of_notMem hz, g.eq_zero_of_notMem hz, sub_zero]⟩

instance instSMulComplex : SMul ℂ (WeightedDiskInfty v hv) where
  smul c f := ⟨fun z ↦ c * f z, (differentiableOn_const c).mul f.differentiableOn,
    by rcases f.bddAbove with ⟨M, hM⟩; refine ⟨‖c‖ * M, ?_⟩; rintro _ ⟨z, rfl⟩
       dsimp only; rw [norm_mul, mul_assoc]
       exact mul_le_mul_of_nonneg_left (hM ⟨z, rfl⟩) (norm_nonneg c),
    fun z hz ↦ by rw [f.eq_zero_of_notMem hz, mul_zero]⟩

@[simp, grind =] theorem zero_apply (z : ℂ) : (0 : WeightedDiskInfty v hv) z = 0 := rfl

@[simp, grind =] theorem add_apply (f g : WeightedDiskInfty v hv) (z : ℂ) :
    (f + g) z = f z + g z := rfl

@[simp, grind =] theorem neg_apply (f : WeightedDiskInfty v hv) (z : ℂ) : (-f) z = -f z := rfl

@[simp, grind =] theorem sub_apply (f g : WeightedDiskInfty v hv) (z : ℂ) :
    (f - g) z = f z - g z := rfl

@[simp, grind =] theorem smul_apply (c : ℂ) (f : WeightedDiskInfty v hv) (z : ℂ) :
    (c • f) z = c * f z := rfl

instance instAddCommGroup : AddCommGroup (WeightedDiskInfty v hv) where
  add_assoc _ _ _ := ext fun _ _ ↦ add_assoc _ _ _; zero_add _ := ext fun _ _ ↦ zero_add _
  add_zero _ := ext fun _ _ ↦ add_zero _; add_comm _ _ := ext fun _ _ ↦ add_comm _ _
  neg_add_cancel _ := ext fun _ _ ↦ neg_add_cancel _
  sub_eq_add_neg _ _ := ext fun _ _ ↦ sub_eq_add_neg _ _
  nsmul := nsmulRec; zsmul := zsmulRec

instance instModuleComplex : Module ℂ (WeightedDiskInfty v hv) where
  one_smul _ := ext fun _ _ ↦ one_mul _; mul_smul _ _ _ := ext fun _ _ ↦ mul_assoc _ _ _
  smul_zero _ := ext fun _ _ ↦ mul_zero _; smul_add _ _ _ := ext fun _ _ ↦ mul_add _ _ _
  add_smul _ _ _ := ext fun _ _ ↦ add_mul _ _ _; zero_smul _ := ext fun _ _ ↦ zero_mul _

noncomputable instance instNorm : Norm (WeightedDiskInfty v hv) where
  norm f := ⨆ z : Metric.ball (0 : ℂ) 1, ‖f z.val‖ * v ‖z.val‖

theorem norm_eq_iSup (f : WeightedDiskInfty v hv) :
    ‖f‖ = ⨆ z : Metric.ball (0 : ℂ) 1, ‖f z.val‖ * v ‖z.val‖ := rfl

theorem norm_apply_mul_le (f : WeightedDiskInfty v hv) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) : ‖f z‖ * v ‖z‖ ≤ ‖f‖ :=
  le_ciSup f.bddAbove ⟨z, hz⟩

theorem norm_le_of_forall_mul_le (f : WeightedDiskInfty v hv) {C : ℝ}
    (h : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖f z‖ * v ‖z‖ ≤ C) : ‖f‖ ≤ C :=
  have : Nonempty (Metric.ball (0 : ℂ) 1) := ⟨⟨0, mem_ball_self zero_lt_one⟩⟩
  ciSup_le fun z ↦ h z.val z.property

theorem norm_apply_le (f : WeightedDiskInfty v hv) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) : ‖f z‖ ≤ ‖f‖ / v ‖z‖ :=
  (le_div_iff₀ (hv.pos (norm_mem_Ico hz))).mpr (f.norm_apply_mul_le hz)

theorem normedCore : NormedSpace.Core ℂ (WeightedDiskInfty v hv) where
  norm_nonneg f :=
    (mul_nonneg (norm_nonneg (f 0)) (hv.nonneg (norm_mem_Ico (mem_ball_self zero_lt_one)))).trans
      (f.norm_apply_mul_le (mem_ball_self zero_lt_one))
  norm_eq_zero_iff f :=
    have : Nonempty (Metric.ball (0 : ℂ) 1) := ⟨⟨0, mem_ball_self zero_lt_one⟩⟩
    ⟨fun hf ↦ ext fun z hz ↦ norm_eq_zero.mp <|
      (mul_eq_zero.mp (le_antisymm (hf ▸ f.norm_apply_mul_le hz)
        (mul_nonneg (norm_nonneg _) (hv.nonneg (norm_mem_Ico hz))))).resolve_right
        (hv.ne_zero (norm_mem_Ico hz)),
      by rintro rfl; simp [norm_eq_iSup]⟩
  norm_smul c f := by
    have : Nonempty (Metric.ball (0 : ℂ) 1) := ⟨⟨0, mem_ball_self zero_lt_one⟩⟩
    by_cases hc : c = 0
    · subst hc; simp [norm_eq_iSup]
    · have hcpos : 0 < ‖c‖ := norm_pos_iff.mpr hc
      refine le_antisymm (norm_le_of_forall_mul_le (c • f) fun z hz ↦ by
        rw [smul_apply, norm_mul, mul_assoc]
        exact mul_le_mul_of_nonneg_left (f.norm_apply_mul_le hz) hcpos.le)
        ((le_div_iff₀' hcpos).mp <| norm_le_of_forall_mul_le f fun z hz ↦ by
          rw [le_div_iff₀' hcpos, ← mul_assoc, ← norm_mul]; exact (c • f).norm_apply_mul_le hz)
  norm_triangle f g := norm_le_of_forall_mul_le (f + g) fun z hz ↦ by
    have htri := mul_le_mul_of_nonneg_right (norm_add_le (f z) (g z)) (hv.nonneg (norm_mem_Ico hz))
    rw [add_mul] at htri
    exact htri.trans (add_le_add (f.norm_apply_mul_le hz) (g.norm_apply_mul_le hz))

instance instNormedAddCommGroup : NormedAddCommGroup (WeightedDiskInfty v hv) :=
  NormedAddCommGroup.ofCore normedCore

instance instNormedSpaceComplex : NormedSpace ℂ (WeightedDiskInfty v hv) :=
  NormedSpace.ofCore normedCore

theorem tendsto_apply_of_tendsto {u : ℕ → WeightedDiskInfty v hv} {x : WeightedDiskInfty v hv}
    (hu : Tendsto u atTop (𝓝 x)) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    Tendsto (fun n ↦ u n z) atTop (𝓝 (x z)) := by
  rw [Metric.tendsto_atTop] at hu ⊢; intro ε hε
  have hvpos : 0 < v ‖z‖ := hv.pos (norm_mem_Ico hz)
  obtain ⟨N, hN⟩ := hu (ε * v ‖z‖) (mul_pos hε hvpos)
  refine ⟨N, fun n hn ↦ ?_⟩; rw [dist_eq_norm]
  exact ((u n - x).norm_apply_le hz).trans_lt
    ((div_lt_iff₀ hvpos).mpr (by simpa [dist_eq_norm] using hN n hn))

/-- Completeness of the weighted Banach space `WeightedDiskInfty v hv`. -/
instance instCompleteSpace : CompleteSpace (WeightedDiskInfty v hv) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hpoint : ∀ z ∈ Metric.ball (0 : ℂ) 1, CauchySeq (fun n ↦ u n z) := fun z hz ↦ by
    rw [Metric.cauchySeq_iff] at hu ⊢; intro ε hε
    obtain ⟨N, hN⟩ := hu (ε * v ‖z‖) (mul_pos hε (hv.pos (norm_mem_Ico hz)))
    refine ⟨N, fun m hm n hn ↦ ?_⟩; rw [dist_eq_norm]
    exact ((u m - u n).norm_apply_le hz).trans_lt
      ((div_lt_iff₀ (hv.pos (norm_mem_Ico hz))).mpr (by simpa [dist_eq_norm] using hN m hm n hn))
  let g : ℂ → ℂ := (Metric.ball (0 : ℂ) 1).indicator fun z ↦ limUnder atTop (fun n ↦ u n z)
  have hpt : ∀ z ∈ Metric.ball (0 : ℂ) 1, Tendsto (fun n ↦ u n z) atTop (𝓝 (g z)) := fun z hz ↦ by
    dsimp only [g]; rw [indicator_of_mem hz]
    exact tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete (hpoint z hz))
  have htail : ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ z ∈ Metric.ball (0 : ℂ) 1,
      ‖u m z - g z‖ * v ‖z‖ ≤ ε := fun ε hε ↦ by
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu ε hε
    refine ⟨N, fun m hm z hz ↦ le_of_tendsto
      (((tendsto_const_nhds.sub (hpt z hz)).norm).mul_const (v ‖z‖))
      (eventually_atTop.mpr ⟨N, fun n hn ↦ ((u m - u n).norm_apply_mul_le hz).trans
        (by simpa [dist_eq_norm] using (hN m hm n hn).le)⟩)⟩
  have hloc : TendstoLocallyUniformlyOn (fun n z ↦ u n z) g atTop (Metric.ball (0 : ℂ) 1) := by
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball]; intro K hK hKcomp
    obtain ⟨r, hr_lt, hKr⟩ : ∃ r < (1 : ℝ), K ⊆ Metric.closedBall (0 : ℂ) r := by
      rcases K.eq_empty_or_nonempty with rfl | hKne
      · exact ⟨0, zero_lt_one, empty_subset _⟩
      · obtain ⟨z₀, hz₀K, hz₀max⟩ := hKcomp.exists_isMaxOn hKne continuous_norm.continuousOn
        exact ⟨‖z₀‖, mem_ball_zero_iff.mp (hK hz₀K),
          fun _ hz ↦ mem_closedBall_zero_iff.mpr (hz₀max hz)⟩
    let R : ℝ := max r 0
    have hR : R ∈ Set.Ico (0 : ℝ) 1 := ⟨le_max_right _ _, max_lt hr_lt zero_lt_one⟩
    rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
    obtain ⟨N, hN⟩ := htail (ε / 2 * v R) (mul_pos (half_pos hε) (hv.pos hR))
    filter_upwards [eventually_ge_atTop N] with m hm z hz
    have hzR : z ∈ Metric.closedBall (0 : ℂ) R :=
      closedBall_subset_closedBall (le_max_left r 0) (hKr hz)
    have hzB : z ∈ Metric.ball (0 : ℂ) 1 := closedBall_subset_ball hR.2 hzR
    have hvle : v R ≤ v ‖z‖ := hv.antitoneOn (norm_mem_Ico hzB) hR (mem_closedBall_zero_iff.mp hzR)
    rw [dist_comm, dist_eq_norm]
    exact (le_of_mul_le_mul_right ((mul_le_mul_of_nonneg_left hvle (norm_nonneg _)).trans
      (hN m hm z hzB)) (hv.pos hR)).trans_lt (half_lt_self hε)
  have hg_bdd : BddAbove (Set.range fun z : Metric.ball (0 : ℂ) 1 ↦ ‖g z.val‖ * v ‖z.val‖) := by
    obtain ⟨N, hN⟩ := htail 1 zero_lt_one; refine ⟨‖u N‖ + 1, ?_⟩; rintro _ ⟨z, rfl⟩; dsimp only
    have htri := mul_le_mul_of_nonneg_right
      (by simpa [sub_sub_cancel] using norm_sub_le (u N z.val) (u N z.val - g z.val))
      (hv.nonneg (norm_mem_Ico z.property))
    rw [add_mul] at htri
    exact htri.trans (add_le_add ((u N).norm_apply_mul_le z.property)
      (hN N le_rfl z.val z.property))
  let G : WeightedDiskInfty v hv :=
    ⟨g, hloc.differentiableOn (Eventually.of_forall fun n ↦ (u n).differentiableOn) isOpen_ball,
      hg_bdd, fun _ hz ↦ indicator_of_notMem hz _⟩
  refine ⟨G, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := htail (ε / 2) (half_pos hε)
  refine ⟨N, fun m hm ↦ ?_⟩; rw [dist_eq_norm]
  exact (norm_le_of_forall_mul_le (u m - G) fun z hz ↦ hN m hm z hz).trans_lt (half_lt_self hε)

end Core
end WeightedDiskInfty

/-- The little weighted Banach space $H^0_v(\mathbb{D})$ of functions in `WeightedDiskInfty v hv`
whose weighted modulus `‖f z‖ * v ‖z‖` vanishes as `‖z‖ → 1⁻`. -/
structure WeightedDiskZero (v : ℝ → ℝ) (hv : IsDiskWeight v) where
  /-- The underlying element of `WeightedDiskInfty v hv`. -/
  toInfty : WeightedDiskInfty v hv
  /-- Vanishing of `‖toInfty z‖ * v ‖z‖` as `‖z‖ → 1⁻`. -/
  tendsto_zero' :
    Tendsto (fun z : Metric.ball (0 : ℂ) 1 ↦ ‖toInfty z.val‖ * v ‖z.val‖)
      (Filter.comap (fun z : Metric.ball (0 : ℂ) 1 ↦ ‖z.val‖) (𝓝[<] 1)) (𝓝 0)

namespace WeightedDiskZero
section Core
variable {v : ℝ → ℝ} {hv : IsDiskWeight v}

theorem tendsto_zero_iff_forall_exists (hv : IsDiskWeight v) (f : ℂ → ℂ) :
    Tendsto (fun z : Metric.ball (0 : ℂ) 1 ↦ ‖f z.val‖ * v ‖z.val‖)
        (Filter.comap (fun z : Metric.ball (0 : ℂ) 1 ↦ ‖z.val‖) (𝓝[<] 1)) (𝓝 0) ↔
      ∀ ε > (0 : ℝ), ∃ r < (1 : ℝ),
        ∀ z ∈ Metric.ball (0 : ℂ) 1, r ≤ ‖z‖ → ‖f z‖ * v ‖z‖ < ε := by
  rw [Metric.tendsto_nhds]; refine ⟨fun h ε hε ↦ ?_, fun h ε hε ↦ ?_⟩
  · obtain ⟨s, hs, hsf⟩ := Filter.mem_comap.mp (h ε hε)
    obtain ⟨U, hUopen, h1U, hUs⟩ := mem_nhdsWithin.mp hs
    obtain ⟨δ, _, hball⟩ := Metric.isOpen_iff.mp hUopen 1 h1U
    refine ⟨1 - δ / 2, by linarith, fun z hz hrz ↦ ?_⟩
    have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have hlt := hsf (a := ⟨z, hz⟩) (hUs ⟨hball (Metric.mem_ball.mpr
      (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)), hz_lt⟩)
    change dist (‖f z‖ * v ‖z‖) 0 < ε at hlt
    rwa [Real.dist_eq, sub_zero,
      abs_of_nonneg (mul_nonneg (norm_nonneg _) (hv.nonneg (norm_mem_Ico hz)))] at hlt
  · obtain ⟨r, hr, hrf⟩ := h ε hε
    refine Filter.mem_comap.mpr ⟨Set.Ioo r 1, Ioo_mem_nhdsLT hr, fun z hz ↦ ?_⟩
    change dist (‖f z.val‖ * v ‖z.val‖) 0 < ε
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (mul_nonneg (norm_nonneg _) (hv.nonneg (norm_mem_Ico z.property)))]
    exact hrf z.val z.property hz.1.le

theorem bddAbove_of_tendsto_zero (hv : IsDiskWeight v) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1))
    (ht : Tendsto (fun z : Metric.ball (0 : ℂ) 1 ↦ ‖f z.val‖ * v ‖z.val‖)
      (Filter.comap (fun z : Metric.ball (0 : ℂ) 1 ↦ ‖z.val‖) (𝓝[<] 1)) (𝓝 0)) :
    BddAbove (Set.range fun z : Metric.ball (0 : ℂ) 1 ↦ ‖f z.val‖ * v ‖z.val‖) := by
  obtain ⟨r, hr, hrf⟩ := (tendsto_zero_iff_forall_exists hv f).mp ht 1 zero_lt_one
  have hK : Metric.closedBall (0 : ℂ) (max r 0) ⊆ Metric.ball (0 : ℂ) 1 :=
    closedBall_subset_ball (max_lt hr zero_lt_one)
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) (max r 0)).exists_bound_of_continuousOn
    ((hf.continuousOn.mono hK).norm.mul (hv.continuousOn.comp continuous_norm.continuousOn
      fun _ hz ↦ norm_mem_Ico (hK hz)))
  refine ⟨max M 1, ?_⟩; rintro _ ⟨z, rfl⟩; dsimp only
  by_cases hzr : r ≤ ‖z.val‖
  · exact (hrf z.val z.property hzr).le.trans (le_max_right M 1)
  · have hle : ‖f z.val‖ * v ‖z.val‖ ≤ M := by
      simpa [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (hv.nonneg
        (norm_mem_Ico z.property)))] using
        hM z.val (mem_closedBall_zero_iff.mpr ((le_of_not_ge hzr).trans (le_max_left r 0)))
    exact hle.trans (le_max_left M 1)

theorem toInfty_injective : Function.Injective (toInfty (v := v) (hv := hv)) := by
  intro f g h; cases f; cases g; cases h; rfl

instance instFunLike : FunLike (WeightedDiskZero v hv) ℂ ℂ where
  coe f z := f.toInfty z
  coe_injective _ _ h := toInfty_injective (DFunLike.coe_injective h)

@[simp, grind =] theorem toInfty_apply (f : WeightedDiskZero v hv) (z : ℂ) :
    f.toInfty z = f z := rfl

@[ext] theorem ext {f g : WeightedDiskZero v hv}
    (h : ∀ z ∈ Metric.ball (0 : ℂ) 1, f z = g z) : f = g :=
  toInfty_injective (WeightedDiskInfty.ext h)

theorem differentiableOn (f : WeightedDiskZero v hv) :
    DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1) := f.toInfty.differentiableOn

theorem eq_zero_of_notMem (f : WeightedDiskZero v hv) {z : ℂ}
    (hz : z ∉ Metric.ball (0 : ℂ) 1) : f z = 0 := f.toInfty.eq_zero_of_notMem hz

theorem tendsto_zero (f : WeightedDiskZero v hv) :
    Tendsto (fun z : Metric.ball (0 : ℂ) 1 ↦ ‖f z.val‖ * v ‖z.val‖)
      (Filter.comap (fun z : Metric.ball (0 : ℂ) 1 ↦ ‖z.val‖) (𝓝[<] 1)) (𝓝 0) := f.tendsto_zero'

/-- Constructs an element of `WeightedDiskZero v hv` from a holomorphic function on
`Metric.ball 0 1` whose weighted modulus vanishes as `‖z‖ → 1⁻`, extended by `0` outside. -/
def mkOfDifferentiableOn (f : ℂ → ℂ)
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1))
    (ht : Tendsto (fun z : Metric.ball (0 : ℂ) 1 ↦ ‖f z.val‖ * v ‖z.val‖)
      (Filter.comap (fun z : Metric.ball (0 : ℂ) 1 ↦ ‖z.val‖) (𝓝[<] 1)) (𝓝 0)) :
    WeightedDiskZero v hv where
  toInfty := WeightedDiskInfty.mkOfDifferentiableOn f hf (bddAbove_of_tendsto_zero hv hf ht)
  tendsto_zero' := ht.congr fun z ↦ by
    rw [WeightedDiskInfty.mkOfDifferentiableOn_apply_of_mem hf _ z.property]

@[simp, grind =] theorem mkOfDifferentiableOn_apply_of_mem {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1))
    (ht : Tendsto (fun z : Metric.ball (0 : ℂ) 1 ↦ ‖f z.val‖ * v ‖z.val‖)
      (Filter.comap (fun z : Metric.ball (0 : ℂ) 1 ↦ ‖z.val‖) (𝓝[<] 1)) (𝓝 0))
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    mkOfDifferentiableOn (hv := hv) f hf ht z = f z :=
  WeightedDiskInfty.mkOfDifferentiableOn_apply_of_mem hf (bddAbove_of_tendsto_zero hv hf ht) hz

@[simp, grind =] theorem mkOfDifferentiableOn_apply_of_notMem {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1))
    (ht : Tendsto (fun z : Metric.ball (0 : ℂ) 1 ↦ ‖f z.val‖ * v ‖z.val‖)
      (Filter.comap (fun z : Metric.ball (0 : ℂ) 1 ↦ ‖z.val‖) (𝓝[<] 1)) (𝓝 0))
    {z : ℂ} (hz : z ∉ Metric.ball (0 : ℂ) 1) :
    mkOfDifferentiableOn (hv := hv) f hf ht z = 0 :=
  WeightedDiskInfty.mkOfDifferentiableOn_apply_of_notMem hf (bddAbove_of_tendsto_zero hv hf ht) hz

private lemma tendsto_zero_add_or_sub {f g : WeightedDiskZero v hv} {op : ℂ → ℂ → ℂ}
    (hop : ∀ x y, ‖op x y‖ ≤ ‖x‖ + ‖y‖) :
    Tendsto (fun z : Metric.ball (0 : ℂ) 1 ↦ ‖op (f z.val) (g z.val)‖ * v ‖z.val‖)
      (Filter.comap (fun z : Metric.ball (0 : ℂ) 1 ↦ ‖z.val‖) (𝓝[<] 1)) (𝓝 0) :=
  (tendsto_zero_iff_forall_exists hv _).mpr fun ε hε ↦ by
    obtain ⟨r₁, hr₁, h₁⟩ := (tendsto_zero_iff_forall_exists hv _).mp f.tendsto_zero
      (ε / 2) (half_pos hε)
    obtain ⟨r₂, hr₂, h₂⟩ := (tendsto_zero_iff_forall_exists hv _).mp g.tendsto_zero
      (ε / 2) (half_pos hε)
    refine ⟨max r₁ r₂, max_lt hr₁ hr₂, fun z hz hrz ↦ ?_⟩
    have htri := mul_le_mul_of_nonneg_right (hop (f z) (g z)) (hv.nonneg (norm_mem_Ico hz))
    rw [add_mul] at htri
    exact htri.trans_lt ((add_lt_add (h₁ z hz ((le_max_left _ _).trans hrz))
      (h₂ z hz ((le_max_right _ _).trans hrz))).trans_eq (add_halves ε))

instance instZero : Zero (WeightedDiskZero v hv) where
  zero := ⟨0, (tendsto_zero_iff_forall_exists hv _).mpr fun ε hε ↦
    ⟨0, zero_lt_one, fun _ _ _ ↦ by simpa using hε⟩⟩

instance instAdd : Add (WeightedDiskZero v hv) where
  add f g := ⟨f.toInfty + g.toInfty, by exact tendsto_zero_add_or_sub norm_add_le⟩

instance instNeg : Neg (WeightedDiskZero v hv) where
  neg f := ⟨-f.toInfty, by simpa [WeightedDiskInfty.neg_apply, norm_neg] using f.tendsto_zero⟩

instance instSub : Sub (WeightedDiskZero v hv) where
  sub f g := ⟨f.toInfty - g.toInfty, by exact tendsto_zero_add_or_sub norm_sub_le⟩

instance instSMulComplex : SMul ℂ (WeightedDiskZero v hv) where
  smul c f := ⟨c • f.toInfty, by
    simpa [WeightedDiskInfty.smul_apply, norm_mul, mul_assoc] using f.tendsto_zero.const_mul ‖c‖⟩

@[simp, grind =] theorem zero_apply (z : ℂ) : (0 : WeightedDiskZero v hv) z = 0 := rfl

@[simp, grind =] theorem add_apply (f g : WeightedDiskZero v hv) (z : ℂ) :
    (f + g) z = f z + g z := rfl

@[simp, grind =] theorem neg_apply (f : WeightedDiskZero v hv) (z : ℂ) : (-f) z = -f z := rfl

@[simp, grind =] theorem sub_apply (f g : WeightedDiskZero v hv) (z : ℂ) :
    (f - g) z = f z - g z := rfl

@[simp, grind =] theorem smul_apply (c : ℂ) (f : WeightedDiskZero v hv) (z : ℂ) :
    (c • f) z = c * f z := rfl

@[simp, grind =] theorem toInfty_sub (f g : WeightedDiskZero v hv) :
    (f - g).toInfty = f.toInfty - g.toInfty := rfl

instance instAddCommGroup : AddCommGroup (WeightedDiskZero v hv) where
  add_assoc _ _ _ := ext fun _ _ ↦ add_assoc _ _ _; zero_add _ := ext fun _ _ ↦ zero_add _
  add_zero _ := ext fun _ _ ↦ add_zero _; add_comm _ _ := ext fun _ _ ↦ add_comm _ _
  neg_add_cancel _ := ext fun _ _ ↦ neg_add_cancel _
  sub_eq_add_neg _ _ := ext fun _ _ ↦ sub_eq_add_neg _ _
  nsmul := nsmulRec; zsmul := zsmulRec

instance instModuleComplex : Module ℂ (WeightedDiskZero v hv) where
  one_smul _ := ext fun _ _ ↦ one_mul _; mul_smul _ _ _ := ext fun _ _ ↦ mul_assoc _ _ _
  smul_zero _ := ext fun _ _ ↦ mul_zero _; smul_add _ _ _ := ext fun _ _ ↦ mul_add _ _ _
  add_smul _ _ _ := ext fun _ _ ↦ add_mul _ _ _; zero_smul _ := ext fun _ _ ↦ zero_mul _

/-- Underlying linear inclusion `WeightedDiskZero v hv →ₗ[ℂ] WeightedDiskInfty v hv`. -/
def toInftyLinMap : WeightedDiskZero v hv →ₗ[ℂ] WeightedDiskInfty v hv where
  toFun := toInfty; map_add' _ _ := rfl; map_smul' _ _ := rfl

@[simp, grind =] theorem toInftyLinMap_apply (f : WeightedDiskZero v hv) :
    toInftyLinMap f = f.toInfty := rfl

instance instNormedAddCommGroup : NormedAddCommGroup (WeightedDiskZero v hv) :=
  NormedAddCommGroup.induced (WeightedDiskZero v hv) (WeightedDiskInfty v hv)
    toInftyLinMap.toAddMonoidHom toInfty_injective

instance instNormedSpaceComplex : NormedSpace ℂ (WeightedDiskZero v hv) :=
  NormedSpace.induced ℂ (WeightedDiskZero v hv) (WeightedDiskInfty v hv) toInftyLinMap

lemma norm_eq_toInfty (f : WeightedDiskZero v hv) : ‖f‖ = ‖f.toInfty‖ := rfl

lemma norm_apply_mul_le (f : WeightedDiskZero v hv) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) : ‖f z‖ * v ‖z‖ ≤ ‖f‖ := f.toInfty.norm_apply_mul_le hz

lemma norm_apply_le (f : WeightedDiskZero v hv) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) : ‖f z‖ ≤ ‖f‖ / v ‖z‖ := f.toInfty.norm_apply_le hz

lemma norm_le_of_forall_mul_le (f : WeightedDiskZero v hv) {C : ℝ}
    (h : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖f z‖ * v ‖z‖ ≤ C) : ‖f‖ ≤ C :=
  f.toInfty.norm_le_of_forall_mul_le h

/-- Completeness of `WeightedDiskZero v hv` as a closed subspace of `WeightedDiskInfty v hv`. -/
instance instCompleteSpace : CompleteSpace (WeightedDiskZero v hv) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hu' : CauchySeq (fun n ↦ (u n).toInfty) := Metric.cauchySeq_iff.mpr fun ε hε ↦
    (Metric.cauchySeq_iff.mp hu ε hε).imp fun _ hN m hm n hn ↦ by
      simpa [dist_eq_norm, norm_eq_toInfty] using hN m hm n hn
  obtain ⟨G, hG⟩ := cauchySeq_tendsto_of_complete hu'
  have hG0 : Tendsto (fun z : Metric.ball (0 : ℂ) 1 ↦ ‖G z.val‖ * v ‖z.val‖)
      (Filter.comap (fun z : Metric.ball (0 : ℂ) 1 ↦ ‖z.val‖) (𝓝[<] 1)) (𝓝 0) :=
    (tendsto_zero_iff_forall_exists hv _).mpr fun ε hε ↦ by
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hG (ε / 2) (half_pos hε)
      obtain ⟨r, hr, hNr⟩ := (tendsto_zero_iff_forall_exists hv _).mp
        (u N).tendsto_zero (ε / 2) (half_pos hε)
      refine ⟨r, hr, fun z hz hrz ↦ ?_⟩
      have htri : ‖G z‖ * v ‖z‖ ≤ ‖(u N).toInfty z - G z‖ * v ‖z‖ + ‖u N z‖ * v ‖z‖ := by
        rw [← add_mul]; refine mul_le_mul_of_nonneg_right ?_ (hv.nonneg (norm_mem_Ico hz))
        have h := norm_add_le (G z - (u N).toInfty z) ((u N).toInfty z)
        rwa [sub_add_cancel, norm_sub_rev] at h
      have hdiff : ‖(u N).toInfty z - G z‖ * v ‖z‖ < ε / 2 := by
        have h1 := ((u N).toInfty - G).norm_apply_mul_le hz; rw [WeightedDiskInfty.sub_apply] at h1
        exact h1.trans_lt (by simpa [dist_eq_norm] using hN N le_rfl)
      exact htri.trans_lt ((add_lt_add hdiff (hNr z hz hrz)).trans_eq (add_halves ε))
  refine ⟨⟨G, hG0⟩, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  exact (Metric.tendsto_atTop.mp hG ε hε).imp fun _ hN n hn ↦ by
    simpa [dist_eq_norm, norm_eq_toInfty] using hN n hn

/-- Canonical isometric embedding `WeightedDiskZero v hv →L[ℂ] WeightedDiskInfty v hv`. -/
def toInftyCLM : WeightedDiskZero v hv →L[ℂ] WeightedDiskInfty v hv :=
  toInftyLinMap.mkContinuous 1 fun _ ↦ by simp [norm_eq_toInfty]

@[simp, grind =] theorem toInftyCLM_apply (f : WeightedDiskZero v hv) :
    toInftyCLM f = f.toInfty := rfl

lemma norm_toInftyCLM_apply (f : WeightedDiskZero v hv) : ‖toInftyCLM f‖ = ‖f‖ := rfl

end Core
end WeightedDiskZero

section MonomialsAndInclusions

/-- The monomial `z ↦ z ^ n` as an element of `WeightedDiskZero v hv`. -/
def diskMonomialZero {v : ℝ → ℝ} (hv : IsDiskWeight v) (n : ℕ) : WeightedDiskZero v hv :=
  WeightedDiskZero.mkOfDifferentiableOn (fun z : ℂ ↦ z ^ n)
    (differentiable_pow n).differentiableOn <|
    (WeightedDiskZero.tendsto_zero_iff_forall_exists hv _).mpr fun ε hε ↦ by
      obtain ⟨r, hr, hrv⟩ := hv.exists_radius_lt hε
      refine ⟨r, hr, fun z hz hrz ↦ ?_⟩; change ‖z ^ n‖ * v ‖z‖ < ε; rw [norm_pow]
      exact (mul_le_of_le_one_left (hv.nonneg (norm_mem_Ico hz))
        (pow_le_one₀ (norm_nonneg z) (mem_ball_zero_iff.mp hz).le)).trans_lt (hrv z hz hrz)

/-- The monomial `z ↦ z ^ n` as an element of `WeightedDiskInfty v hv`. -/
def diskMonomial {v : ℝ → ℝ} (hv : IsDiskWeight v) (n : ℕ) : WeightedDiskInfty v hv :=
  (diskMonomialZero hv n).toInfty

@[simp, grind =] theorem diskMonomialZero_toInfty {v : ℝ → ℝ} (hv : IsDiskWeight v) (n : ℕ) :
    (diskMonomialZero hv n).toInfty = diskMonomial hv n := rfl

@[simp, grind =] theorem diskMonomialZero_apply_of_mem {v : ℝ → ℝ} (hv : IsDiskWeight v) (n : ℕ)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) : diskMonomialZero hv n z = z ^ n :=
  WeightedDiskZero.mkOfDifferentiableOn_apply_of_mem _ _ hz

@[simp, grind =] theorem diskMonomialZero_apply_of_notMem {v : ℝ → ℝ} (hv : IsDiskWeight v)
    (n : ℕ) {z : ℂ} (hz : z ∉ Metric.ball (0 : ℂ) 1) : diskMonomialZero hv n z = 0 :=
  (diskMonomialZero hv n).eq_zero_of_notMem hz

@[simp, grind =] theorem diskMonomial_apply_of_mem {v : ℝ → ℝ} (hv : IsDiskWeight v) (n : ℕ)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) : diskMonomial hv n z = z ^ n :=
  diskMonomialZero_apply_of_mem hv n hz

@[simp, grind =] theorem diskMonomial_apply_of_notMem {v : ℝ → ℝ} (hv : IsDiskWeight v) (n : ℕ)
    {z : ℂ} (hz : z ∉ Metric.ball (0 : ℂ) 1) : diskMonomial hv n z = 0 :=
  (diskMonomial hv n).eq_zero_of_notMem hz

private lemma norm_disk_inclusion_bound {v₁ v₂ : ℝ → ℝ} {hv₁ : IsDiskWeight v₁} {C : ℝ}
    (hC : 0 ≤ C) (hle : ∀ t ∈ Set.Ico (0 : ℝ) 1, v₂ t ≤ C * v₁ t) (f : WeightedDiskInfty v₁ hv₁)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) : ‖f z‖ * v₂ ‖z‖ ≤ C * ‖f‖ :=
  (mul_le_mul_of_nonneg_left (hle _ (norm_mem_Ico hz)) (norm_nonneg _)).trans <|
    (mul_left_comm ‖f z‖ C (v₁ ‖z‖)).le.trans
      (mul_le_mul_of_nonneg_left (f.norm_apply_mul_le hz) hC)

/-- Continuous linear inclusion `H^∞_{v₁}(𝔻) →L[ℂ] H^∞_{v₂}(𝔻)` when `v₁ ⪯ v₂`. -/
def WeightedDiskInfty.inclusionCLM {v₁ v₂ : ℝ → ℝ}
    (hv₁ : IsDiskWeight v₁) (hv₂ : IsDiskWeight v₂) (h : DiskWeightPreceq v₁ v₂) :
    WeightedDiskInfty v₁ hv₁ →L[ℂ] WeightedDiskInfty v₂ hv₂ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ⟨f, f.differentiableOn, ⟨h.choose * ‖f‖, by
        rintro _ ⟨z, rfl⟩
        exact norm_disk_inclusion_bound (by linarith
          [h.choose_spec.1]) h.choose_spec.2 f z.property⟩,
        fun z hz ↦ f.eq_zero_of_notMem hz⟩
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    h.choose fun f ↦ by exact WeightedDiskInfty.norm_le_of_forall_mul_le _ fun _ hz ↦
      norm_disk_inclusion_bound (by linarith [h.choose_spec.1]) h.choose_spec.2 f hz

@[simp, grind =] theorem WeightedDiskInfty.inclusionCLM_apply {v₁ v₂ : ℝ → ℝ}
    (hv₁ : IsDiskWeight v₁) (hv₂ : IsDiskWeight v₂) (h : DiskWeightPreceq v₁ v₂)
    (f : WeightedDiskInfty v₁ hv₁) (z : ℂ) :
    WeightedDiskInfty.inclusionCLM hv₁ hv₂ h f z = f z := rfl

/-- Continuous linear inclusion `H^0_{v₁}(𝔻) →L[ℂ] H^0_{v₂}(𝔻)` when `v₁ ⪯ v₂`. -/
def WeightedDiskZero.inclusionCLM {v₁ v₂ : ℝ → ℝ}
    (hv₁ : IsDiskWeight v₁) (hv₂ : IsDiskWeight v₂) (h : DiskWeightPreceq v₁ v₂) :
    WeightedDiskZero v₁ hv₁ →L[ℂ] WeightedDiskZero v₂ hv₂ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦
        ⟨WeightedDiskInfty.inclusionCLM hv₁ hv₂ h f.toInfty,
          (WeightedDiskZero.tendsto_zero_iff_forall_exists hv₂ _).mpr fun ε hε ↦ by
            have hCpos : 0 < h.choose := by linarith [h.choose_spec.1]
            obtain ⟨r, hr, hrf⟩ := (WeightedDiskZero.tendsto_zero_iff_forall_exists hv₁ _).mp
              f.tendsto_zero (ε / h.choose) (div_pos hε hCpos)
            refine ⟨r, hr, fun z hz hrz ↦ ?_⟩
            have hb := mul_le_mul_of_nonneg_left (h.choose_spec.2 _ (norm_mem_Ico hz))
              (norm_nonneg (f z))
            rw [mul_left_comm] at hb
            exact hb.trans_lt ((mul_lt_mul_of_pos_left (hrf z hz hrz) hCpos).trans_eq
              (mul_div_cancel₀ ε hCpos.ne'))⟩
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    h.choose fun f ↦ by exact WeightedDiskInfty.norm_le_of_forall_mul_le _ fun _ hz ↦
      norm_disk_inclusion_bound (by linarith [h.choose_spec.1]) h.choose_spec.2 f.toInfty hz

@[simp, grind =] theorem WeightedDiskZero.inclusionCLM_apply {v₁ v₂ : ℝ → ℝ}
    (hv₁ : IsDiskWeight v₁) (hv₂ : IsDiskWeight v₂) (h : DiskWeightPreceq v₁ v₂)
    (f : WeightedDiskZero v₁ hv₁) (z : ℂ) :
    WeightedDiskZero.inclusionCLM hv₁ hv₂ h f z = f z := rfl

end MonomialsAndInclusions

end Complex.WeightedAnalytic
