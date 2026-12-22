module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.MetricSpace.Contracting

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Bielecki Spaces and Nonlinear Volterra Fixed-Point Theory on `[0, ∞)`

This module develops exponentially weighted Bielecki Banach spaces `MeasureTheory.BieleckiMap`
on `ℝ≥0` together with the nonlinear Picard–Volterra fixed-point theorem on closed nonempty
invariant subsets and closedness/embedding results for anchored Lipschitz subsets:

* `MeasureTheory.BieleckiMap`: continuous maps `x : ℝ≥0 → X` with finite Bielecki `γ`-norm
  `‖x‖ = ⨆ t : ℝ≥0, Real.exp (-γ * (t : ℝ)) * ‖x t‖`, equipped with `FunLike`,
  `ContinuousMapClass`, pointwise algebraic structure, `NormedAddCommGroup`, `NormedSpace ℝ`,
  the isometric linear equivalence `MeasureTheory.BieleckiMap.toBCF` onto `ℝ≥0 →ᵇ X`, and
  completeness `MeasureTheory.BieleckiMap.instCompleteSpace` when `[CompleteSpace X]`.
* `MeasureTheory.bieleckiPicardRaw`, `MeasureTheory.bieleckiPicardMap`,
  `MeasureTheory.contractingWith_of_bieleckiPicard_of_pos`,
  `MeasureTheory.exists_contractingWith_of_bieleckiPicard`,
  `MeasureTheory.existsUnique_fixedPoint_bieleckiPicard`: the nonlinear Picard–Volterra integral
  operator `F_*(q | x₀)(t) = x₀ + ∫ τ in 0..t, f (q τ, τ)` on a closed nonempty invariant
  subset `Y ⊆ BieleckiMap γ X` with `L < γ` is a strict contraction (with factor
  `Real.toNNReal (L / γ)` when `0 < γ`) and admits a unique fixed point in `Y`.
* `MeasureTheory.bieleckiLipZeroSet`, `MeasureTheory.isClosed_bieleckiLipZeroSet`,
  `MeasureTheory.BieleckiMap.ofLipZero`, `MeasureTheory.bieleckiCoordLipZeroSet`,
  `MeasureTheory.isClosed_bieleckiCoordLipZeroSet`, `MeasureTheory.BieleckiMap.ofCoordLipZero`:
  anchored `k`-Lipschitz subsets of `BieleckiMap γ ℝ` and coordinatewise anchored Lipschitz
  subsets of `BieleckiMap γ (EuclideanSpace ℝ (Fin n))` are closed (hence complete) and embed
  any anchored Lipschitz path for `γ > 0`.

## Main declarations

* `MeasureTheory.BieleckiMap`, `MeasureTheory.BieleckiMap.ext`, `MeasureTheory.BieleckiMap.coe_mk`,
  `MeasureTheory.BieleckiMap.zero_apply`, `MeasureTheory.BieleckiMap.add_apply`,
  `MeasureTheory.BieleckiMap.sub_apply`, `MeasureTheory.BieleckiMap.neg_apply`,
  `MeasureTheory.BieleckiMap.smul_apply`, `MeasureTheory.BieleckiMap.monoRate`,
  `MeasureTheory.BieleckiMap.norm_eq_iSup`, `MeasureTheory.BieleckiMap.exp_neg_mul_norm_le`,
  `MeasureTheory.BieleckiMap.norm_apply_le`, `MeasureTheory.BieleckiMap.norm_le_iff`,
  `MeasureTheory.BieleckiMap.continuous_eval`, `MeasureTheory.BieleckiMap.ofBCF`,
  `MeasureTheory.BieleckiMap.toBCF`, `MeasureTheory.BieleckiMap.instCompleteSpace`.
* `MeasureTheory.bieleckiPicardRaw`, `MeasureTheory.bieleckiPicardMap`,
  `MeasureTheory.exp_neg_mul_norm_bieleckiPicardRaw_sub_le`,
  `MeasureTheory.contractingWith_of_bieleckiPicard_of_pos`,
  `MeasureTheory.exists_contractingWith_of_bieleckiPicard`,
  `MeasureTheory.existsUnique_fixedPoint_bieleckiPicard`.
* `MeasureTheory.bieleckiLipZeroSet`, `MeasureTheory.isClosed_bieleckiLipZeroSet`,
  `MeasureTheory.BieleckiMap.ofLipZero`, `MeasureTheory.BieleckiMap.coord`,
  `MeasureTheory.bieleckiCoordLipZeroSet`, `MeasureTheory.isClosed_bieleckiCoordLipZeroSet`,
  `MeasureTheory.BieleckiMap.ofCoordLipZero`.

## References

* Lawrence Frolov, Samuel Leigh, Shadi Tahvildar-Zadeh, *Joint evolution of a Lorentz-covariant
  massless scalar field and its point-charge source in one space dimension*, arXiv:2307.03149
  (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set Topology
open scoped BoundedContinuousFunction NNReal

namespace MeasureTheory

/-! ### 1. Bielecki Spaces on `[0, ∞)` -/

section BieleckiMapDefs

/-- A continuous map `x : ℝ≥0 → X` with finite Bielecki `γ`-norm
`sup_{t ≥ 0} exp (-γ * t) * ‖x t‖ < ∞`. -/
structure BieleckiMap (γ : ℝ) (X : Type*) [NormedAddCommGroup X] where
  /-- The underlying function on `[0, ∞)`. -/
  toFun : ℝ≥0 → X
  /-- Continuity of the underlying function. -/
  continuous_toFun : Continuous toFun
  /-- Uniform boundedness of the `γ`-weighted pointwise norm on `[0, ∞)`. -/
  bdd_weighted : ∃ C : ℝ, ∀ t : ℝ≥0, Real.exp (-γ * (t : ℝ)) * ‖toFun t‖ ≤ C

namespace BieleckiMap

section Basic

variable {γ : ℝ} {X : Type*} [NormedAddCommGroup X]

/-- Function-like coercion from `MeasureTheory.BieleckiMap γ X` to `ℝ≥0 → X`. -/
instance instFunLike : FunLike (BieleckiMap γ X) ℝ≥0 X where
  coe x := x.toFun
  coe_injective x y h := by cases x; cases y; congr

/-- Every `MeasureTheory.BieleckiMap` is a continuous map on `ℝ≥0`. -/
instance instContinuousMapClass : ContinuousMapClass (BieleckiMap γ X) ℝ≥0 X where
  map_continuous x := x.continuous_toFun

/-- Extensionality for `MeasureTheory.BieleckiMap` via pointwise agreement on `ℝ≥0`. -/
@[ext]
theorem ext {x y : BieleckiMap γ X} (h : ∀ t : ℝ≥0, x t = y t) : x = y := DFunLike.ext x y h

@[simp]
theorem coe_mk (f : ℝ≥0 → X) (hf : Continuous f)
    (hb : ∃ C : ℝ, ∀ t : ℝ≥0, Real.exp (-γ * (t : ℝ)) * ‖f t‖ ≤ C) :
    ((⟨f, hf, hb⟩ : BieleckiMap γ X) : ℝ≥0 → X) = f := rfl

@[simp]
theorem toFun_eq_coe (x : BieleckiMap γ X) : x.toFun = x := rfl

/-- Continuity of the underlying function of a `MeasureTheory.BieleckiMap`. -/
protected theorem continuous (x : BieleckiMap γ X) : Continuous x := x.continuous_toFun

/-- Existence of a uniform bound on the exponentially weighted norm of `x : BieleckiMap γ X`. -/
theorem bdd_weighted_coe (x : BieleckiMap γ X) :
    ∃ C : ℝ, ∀ t : ℝ≥0, Real.exp (-γ * (t : ℝ)) * ‖x t‖ ≤ C := x.bdd_weighted

/-- Zero element of `MeasureTheory.BieleckiMap γ X`. -/
instance instZero : Zero (BieleckiMap γ X) where
  zero := ⟨0, continuous_zero, ⟨0, fun _ ↦ by simp⟩⟩

/-- Function-level definitional equation for `(0 : BieleckiMap γ X)`. -/
theorem zero_def : ((0 : BieleckiMap γ X) : ℝ≥0 → X) = 0 := rfl

@[simp, grind =]
theorem zero_apply (t : ℝ≥0) : (0 : BieleckiMap γ X) t = 0 := rfl

/-- Pointwise addition on `MeasureTheory.BieleckiMap γ X`. -/
instance instAdd : Add (BieleckiMap γ X) where
  add x y :=
    { toFun := x + y
      continuous_toFun := x.continuous.add y.continuous
      bdd_weighted := by
        obtain ⟨C₁, h₁⟩ := x.bdd_weighted
        obtain ⟨C₂, h₂⟩ := y.bdd_weighted
        refine ⟨C₁ + C₂, fun t ↦ ?_⟩
        calc
          Real.exp (-γ * (t : ℝ)) * ‖x t + y t‖
              ≤ Real.exp (-γ * (t : ℝ)) * (‖x t‖ + ‖y t‖) :=
            mul_le_mul_of_nonneg_left (norm_add_le _ _) (Real.exp_pos _).le
          _ = Real.exp (-γ * (t : ℝ)) * ‖x t‖ + Real.exp (-γ * (t : ℝ)) * ‖y t‖ := mul_add _ _ _
          _ ≤ C₁ + C₂ := add_le_add (h₁ t) (h₂ t) }

/-- Function-level definitional equation for `x + y` in `MeasureTheory.BieleckiMap`. -/
theorem add_def (x y : BieleckiMap γ X) : ((x + y : BieleckiMap γ X) : ℝ≥0 → X) = x + y := rfl

@[simp, grind =]
theorem add_apply (x y : BieleckiMap γ X) (t : ℝ≥0) : (x + y) t = x t + y t := rfl

/-- Pointwise negation on `MeasureTheory.BieleckiMap γ X`. -/
instance instNeg : Neg (BieleckiMap γ X) where
  neg x :=
    { toFun := -x
      continuous_toFun := x.continuous.neg
      bdd_weighted := by obtain ⟨C, h⟩ := x.bdd_weighted; exact ⟨C, fun t ↦ by simpa using h t⟩ }

/-- Function-level definitional equation for `-x` in `MeasureTheory.BieleckiMap`. -/
theorem neg_def (x : BieleckiMap γ X) : ((-x : BieleckiMap γ X) : ℝ≥0 → X) = -x := rfl

@[simp, grind =]
theorem neg_apply (x : BieleckiMap γ X) (t : ℝ≥0) : (-x) t = -x t := rfl

/-- Pointwise subtraction on `MeasureTheory.BieleckiMap γ X`. -/
instance instSub : Sub (BieleckiMap γ X) where
  sub x y :=
    { toFun := x - y
      continuous_toFun := x.continuous.sub y.continuous
      bdd_weighted := by
        obtain ⟨C₁, h₁⟩ := x.bdd_weighted
        obtain ⟨C₂, h₂⟩ := y.bdd_weighted
        refine ⟨C₁ + C₂, fun t ↦ ?_⟩
        calc
          Real.exp (-γ * (t : ℝ)) * ‖x t - y t‖
              ≤ Real.exp (-γ * (t : ℝ)) * (‖x t‖ + ‖y t‖) :=
            mul_le_mul_of_nonneg_left (norm_sub_le _ _) (Real.exp_pos _).le
          _ = Real.exp (-γ * (t : ℝ)) * ‖x t‖ + Real.exp (-γ * (t : ℝ)) * ‖y t‖ := mul_add _ _ _
          _ ≤ C₁ + C₂ := add_le_add (h₁ t) (h₂ t) }

/-- Function-level definitional equation for `x - y` in `MeasureTheory.BieleckiMap`. -/
theorem sub_def (x y : BieleckiMap γ X) : ((x - y : BieleckiMap γ X) : ℝ≥0 → X) = x - y := rfl

@[simp, grind =]
theorem sub_apply (x y : BieleckiMap γ X) (t : ℝ≥0) : (x - y) t = x t - y t := rfl

/-- Pointwise `ℕ`-scalar multiplication on `MeasureTheory.BieleckiMap γ X`. -/
instance instSMulNat : SMul ℕ (BieleckiMap γ X) where
  smul n x :=
    { toFun := n • (x : ℝ≥0 → X)
      continuous_toFun := x.continuous.nsmul n
      bdd_weighted := by
        obtain ⟨C, h⟩ := x.bdd_weighted
        refine ⟨(n : ℝ) * C, fun t ↦ ?_⟩
        calc
          Real.exp (-γ * (t : ℝ)) * ‖n • x t‖
              ≤ Real.exp (-γ * (t : ℝ)) * ((n : ℝ) * ‖x t‖) := by gcongr; exact norm_nsmul_le
          _ = (n : ℝ) * (Real.exp (-γ * (t : ℝ)) * ‖x t‖) := by ring
          _ ≤ (n : ℝ) * C := by gcongr; exact h t }

@[simp, grind =]
theorem nsmul_apply (n : ℕ) (x : BieleckiMap γ X) (t : ℝ≥0) : (n • x) t = n • x t := rfl

/-- Pointwise `ℤ`-scalar multiplication on `MeasureTheory.BieleckiMap γ X`. -/
instance instSMulInt : SMul ℤ (BieleckiMap γ X) where
  smul z x :=
    { toFun := z • (x : ℝ≥0 → X)
      continuous_toFun := x.continuous.zsmul z
      bdd_weighted := by
        obtain ⟨C, h⟩ := x.bdd_weighted
        refine ⟨|(z : ℝ)| * C, fun t ↦ ?_⟩
        calc
          Real.exp (-γ * (t : ℝ)) * ‖z • x t‖
              ≤ Real.exp (-γ * (t : ℝ)) * (‖z‖ * ‖x t‖) := by gcongr; exact norm_zsmul_le z (x t)
          _ = |(z : ℝ)| * (Real.exp (-γ * (t : ℝ)) * ‖x t‖) := by rw [Int.norm_eq_abs]; ring
          _ ≤ |(z : ℝ)| * C := by gcongr; exact h t }

@[simp, grind =]
theorem zsmul_apply (z : ℤ) (x : BieleckiMap γ X) (t : ℝ≥0) : (z • x) t = z • x t := rfl

/-- Additive commutative group structure on `MeasureTheory.BieleckiMap γ X`. -/
instance instAddCommGroup : AddCommGroup (BieleckiMap γ X) :=
  DFunLike.coe_injective.addCommGroup _ rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) fun _ _ ↦ rfl

/-- Monotonicity in the exponential weight `γ₁ ≤ γ₂`: embeds `BieleckiMap γ₁ X` into
`BieleckiMap γ₂ X` with the same underlying function. -/
def monoRate {γ₁ γ₂ : ℝ} (hγ : γ₁ ≤ γ₂) (x : BieleckiMap γ₁ X) : BieleckiMap γ₂ X where
  toFun := x
  continuous_toFun := x.continuous
  bdd_weighted := by
    obtain ⟨C, hC⟩ := x.bdd_weighted
    refine ⟨C, fun t ↦ ?_⟩
    have hexp : Real.exp (-γ₂ * (t : ℝ)) ≤ Real.exp (-γ₁ * (t : ℝ)) :=
      Real.exp_le_exp.2 (by nlinarith [t.coe_nonneg])
    exact (mul_le_mul_of_nonneg_right hexp (norm_nonneg _)).trans (hC t)

@[simp, grind =]
theorem monoRate_apply {γ₁ γ₂ : ℝ} (hγ : γ₁ ≤ γ₂) (x : BieleckiMap γ₁ X) (t : ℝ≥0) :
    x.monoRate hγ t = x t := rfl

end Basic

section Module

variable {γ : ℝ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Pointwise real scalar multiplication on `MeasureTheory.BieleckiMap γ X`. -/
instance instSMulReal : SMul ℝ (BieleckiMap γ X) where
  smul c x :=
    { toFun := fun t ↦ c • x t
      continuous_toFun := continuous_const.smul x.continuous
      bdd_weighted := by
        obtain ⟨C, h⟩ := x.bdd_weighted
        refine ⟨‖c‖ * C, fun t ↦ ?_⟩
        calc
          Real.exp (-γ * (t : ℝ)) * ‖c • x t‖
              = ‖c‖ * (Real.exp (-γ * (t : ℝ)) * ‖x t‖) := by rw [norm_smul]; ring
          _ ≤ ‖c‖ * C := by gcongr; exact h t }

/-- Function-level definitional equation for `c • x` in `MeasureTheory.BieleckiMap`. -/
theorem smul_def (c : ℝ) (x : BieleckiMap γ X) :
    ((c • x : BieleckiMap γ X) : ℝ≥0 → X) = c • (x : ℝ≥0 → X) := rfl

@[simp, grind =]
theorem smul_apply (c : ℝ) (x : BieleckiMap γ X) (t : ℝ≥0) : (c • x) t = c • x t := rfl

/-- Real vector space structure on `MeasureTheory.BieleckiMap γ X`. -/
instance instModule : Module ℝ (BieleckiMap γ X) :=
  Module.ofMinimalAxioms
    (fun c x y ↦ ext fun t ↦ smul_add c (x t) (y t))
    (fun c d x ↦ ext fun t ↦ add_smul c d (x t))
    (fun c d x ↦ ext fun t ↦ mul_smul c d (x t))
    (fun x ↦ ext fun t ↦ one_smul ℝ (x t))

end Module

/-! ### 2. Normed Structure, Isometric Equivalence with `ℝ≥0 →ᵇ X`, and Completeness -/

section Normed

variable {γ : ℝ} {X : Type*} [NormedAddCommGroup X]

private lemma bddAbove_weightedNorm (x : BieleckiMap γ X) :
    BddAbove (Set.range fun t : ℝ≥0 ↦ Real.exp (-γ * (t : ℝ)) * ‖x t‖) := by
  obtain ⟨C, hC⟩ := x.bdd_weighted
  exact ⟨C, forall_mem_range.2 hC⟩

/-- Normed additive commutative group structure on `MeasureTheory.BieleckiMap γ X` with
supremum Bielecki norm `‖x‖ = ⨆ t : ℝ≥0, Real.exp (-γ * (t : ℝ)) * ‖x t‖`. -/
noncomputable instance instNormedAddCommGroup : NormedAddCommGroup (BieleckiMap γ X) where
  norm x := ⨆ t : ℝ≥0, Real.exp (-γ * (t : ℝ)) * ‖x t‖
  dist x y := ⨆ t : ℝ≥0, Real.exp (-γ * (t : ℝ)) * ‖(-x + y) t‖
  dist_self x := by simp
  dist_comm x y := by
    refine congr_arg iSup (funext fun t ↦ ?_)
    have heq : (-x + y) t = -((-y + x) t) := by simp [add_comm]
    rw [heq, norm_neg]
  dist_triangle x y z := by
    refine ciSup_le fun t ↦ ?_
    have h1 := le_ciSup (bddAbove_weightedNorm (-x + y)) t
    have h2 := le_ciSup (bddAbove_weightedNorm (-y + z)) t
    have hsum : (-x + z) t = (-x + y) t + (-y + z) t := by simp [add_assoc]
    calc
      Real.exp (-γ * (t : ℝ)) * ‖(-x + z) t‖
          ≤ Real.exp (-γ * (t : ℝ)) * (‖(-x + y) t‖ + ‖(-y + z) t‖) := by
        rw [hsum]; exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (Real.exp_pos _).le
      _ = Real.exp (-γ * (t : ℝ)) * ‖(-x + y) t‖ + Real.exp (-γ * (t : ℝ)) * ‖(-y + z) t‖ :=
        mul_add _ _ _
      _ ≤ (⨆ s : ℝ≥0, Real.exp (-γ * (s : ℝ)) * ‖(-x + y) s‖) +
            ⨆ s : ℝ≥0, Real.exp (-γ * (s : ℝ)) * ‖(-y + z) s‖ := add_le_add h1 h2
  dist_eq _ _ := rfl
  eq_of_dist_eq_zero {x y} h := by
    ext t
    have hle : Real.exp (-γ * (t : ℝ)) * ‖(-x + y) t‖ ≤ 0 :=
      (le_ciSup (bddAbove_weightedNorm (-x + y)) t).trans_eq h
    have h0 : Real.exp (-γ * (t : ℝ)) * ‖(-x + y) t‖ = 0 :=
      le_antisymm hle (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))
    rcases mul_eq_zero.1 h0 with hexp | hn
    · exact absurd hexp (Real.exp_pos _).ne'
    · have ht := norm_eq_zero.1 hn
      simp only [add_apply, neg_apply, neg_add_eq_zero] at ht
      exact ht

/-- Supremum characterization of the Bielecki norm:
`‖x‖ = ⨆ t : ℝ≥0, Real.exp (-γ * (t : ℝ)) * ‖x t‖`. -/
theorem norm_eq_iSup (x : BieleckiMap γ X) :
    ‖x‖ = ⨆ t : ℝ≥0, Real.exp (-γ * (t : ℝ)) * ‖x t‖ := rfl

/-- Pointwise weighted norm bound by the Bielecki norm. -/
theorem exp_neg_mul_norm_le (x : BieleckiMap γ X) (t : ℝ≥0) :
    Real.exp (-γ * (t : ℝ)) * ‖x t‖ ≤ ‖x‖ :=
  le_ciSup (bddAbove_weightedNorm x) t

/-- Pointwise exponential growth bound from the Bielecki norm:
`‖x t‖ ≤ Real.exp (γ * (t : ℝ)) * ‖x‖`. -/
theorem norm_apply_le (x : BieleckiMap γ X) (t : ℝ≥0) :
    ‖x t‖ ≤ Real.exp (γ * (t : ℝ)) * ‖x‖ := by
  have h := mul_le_mul_of_nonneg_left (exp_neg_mul_norm_le x t) (Real.exp_pos (γ * (t : ℝ))).le
  rwa [← mul_assoc, ← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero, one_mul] at h

/-- Characterization of Bielecki norm bounds in terms of pointwise weighted bounds. -/
theorem norm_le_iff {x : BieleckiMap γ X} {M : ℝ} :
    ‖x‖ ≤ M ↔ ∀ t : ℝ≥0, Real.exp (-γ * (t : ℝ)) * ‖x t‖ ≤ M :=
  ⟨fun h t ↦ (exp_neg_mul_norm_le x t).trans h, fun h ↦ ciSup_le h⟩

/-- Pointwise distance bound in terms of the Bielecki distance. -/
theorem dist_apply_le (x y : BieleckiMap γ X) (t : ℝ≥0) :
    dist (x t) (y t) ≤ Real.exp (γ * (t : ℝ)) * dist x y := by
  rw [dist_eq_norm, dist_eq_norm]; exact norm_apply_le (x - y) t

/-- Evaluation at `t : ℝ≥0` is Lipschitz continuous on `MeasureTheory.BieleckiMap γ X`. -/
theorem lipschitzWith_eval (t : ℝ≥0) :
    LipschitzWith ⟨Real.exp (γ * (t : ℝ)), (Real.exp_pos _).le⟩
      (fun x : BieleckiMap γ X ↦ x t) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ dist_apply_le x y t

/-- Point evaluation `x ↦ x t` is continuous on `MeasureTheory.BieleckiMap γ X`. -/
theorem continuous_eval (t : ℝ≥0) : Continuous (fun x : BieleckiMap γ X ↦ x t) :=
  (lipschitzWith_eval t).continuous

/-- Monotonicity of the Bielecki norm under `γ₁ ≤ γ₂`. -/
theorem norm_monoRate_le {γ₁ γ₂ : ℝ} (hγ : γ₁ ≤ γ₂) (x : BieleckiMap γ₁ X) :
    ‖x.monoRate hγ‖ ≤ ‖x‖ := by
  refine norm_le_iff.2 fun t ↦ ?_
  have hexp : Real.exp (-γ₂ * (t : ℝ)) ≤ Real.exp (-γ₁ * (t : ℝ)) :=
    Real.exp_le_exp.2 (by nlinarith [t.coe_nonneg])
  exact (mul_le_mul_of_nonneg_right hexp (norm_nonneg _)).trans (exp_neg_mul_norm_le x t)

end Normed

section Banach

variable {γ : ℝ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Normed real vector space structure on `MeasureTheory.BieleckiMap γ X`. -/
noncomputable instance instNormedSpace : NormedSpace ℝ (BieleckiMap γ X) where
  norm_smul_le c x := by
    refine norm_le_iff.2 fun t ↦ ?_
    calc
      Real.exp (-γ * (t : ℝ)) * ‖(c • x) t‖
          = ‖c‖ * (Real.exp (-γ * (t : ℝ)) * ‖x t‖) := by rw [smul_apply, norm_smul]; ring
      _ ≤ ‖c‖ * ‖x‖ := by gcongr; exact exp_neg_mul_norm_le x t

variable (γ) in
/-- Inverse Bielecki reweighting map `φ ↦ (t ↦ exp (γ * t) • φ t)` sending `ℝ≥0 →ᵇ X` into
`MeasureTheory.BieleckiMap γ X`. -/
noncomputable def ofBCF (φ : ℝ≥0 →ᵇ X) : BieleckiMap γ X where
  toFun t := Real.exp (γ * (t : ℝ)) • φ t
  continuous_toFun :=
    (by fun_prop : Continuous fun t : ℝ≥0 ↦ Real.exp (γ * (t : ℝ))).smul φ.continuous
  bdd_weighted := by
    refine ⟨‖φ‖, fun t ↦ ?_⟩
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, ← mul_assoc, ← Real.exp_add,
      neg_mul, neg_add_cancel, Real.exp_zero, one_mul]
    exact φ.norm_coe_le_norm t

/-- Function-level definitional equation for `MeasureTheory.BieleckiMap.ofBCF`. -/
theorem ofBCF_def (γ : ℝ) (φ : ℝ≥0 →ᵇ X) :
    (ofBCF γ φ : ℝ≥0 → X) = fun t : ℝ≥0 ↦ Real.exp (γ * (t : ℝ)) • φ t := rfl

@[simp, grind =]
theorem ofBCF_apply (γ : ℝ) (φ : ℝ≥0 →ᵇ X) (t : ℝ≥0) :
    ofBCF γ φ t = Real.exp (γ * (t : ℝ)) • φ t := rfl

variable (γ) in
/-- Isometric linear equivalence `BieleckiMap γ X ≃ₗᵢ[ℝ] (ℝ≥0 →ᵇ X)` given by exponential
reweighting `x ↦ (t ↦ Real.exp (-γ * (t : ℝ)) • x t)`. -/
noncomputable def toBCF : BieleckiMap γ X ≃ₗᵢ[ℝ] (ℝ≥0 →ᵇ X) where
  toFun x :=
    BoundedContinuousFunction.ofNormedAddCommGroup
      (fun t : ℝ≥0 ↦ Real.exp (-γ * (t : ℝ)) • x t)
      ((by fun_prop : Continuous fun t : ℝ≥0 ↦ Real.exp (-γ * (t : ℝ))).smul x.continuous)
      ‖x‖
      (fun t ↦ by
        rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
        exact exp_neg_mul_norm_le x t)
  map_add' x y := by ext t; rw [_root_.add_apply]; simp [smul_add]
  map_smul' c x := by
    ext t
    rw [RingHom.id_apply, _root_.smul_apply,
      BoundedContinuousFunction.coe_ofNormedAddCommGroup,
      BoundedContinuousFunction.coe_ofNormedAddCommGroup, smul_apply, smul_comm]
  invFun := ofBCF γ
  left_inv x := by ext t; simp [smul_smul, ← Real.exp_add]
  right_inv φ := by ext t; simp [smul_smul, ← Real.exp_add]
  norm_map' x := by
    rw [BoundedContinuousFunction.norm_eq_iSup_norm, norm_eq_iSup]
    refine congr_arg iSup (funext fun t ↦ ?_)
    change ‖Real.exp (-γ * (t : ℝ)) • x t‖ = Real.exp (-γ * (t : ℝ)) * ‖x t‖
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]

@[simp, grind =]
theorem toBCF_apply (γ : ℝ) (x : BieleckiMap γ X) (t : ℝ≥0) :
    toBCF γ x t = Real.exp (-γ * (t : ℝ)) • x t := rfl

@[simp, grind =]
theorem toBCF_symm_apply (γ : ℝ) (φ : ℝ≥0 →ᵇ X) (t : ℝ≥0) :
    (toBCF γ).symm φ t = Real.exp (γ * (t : ℝ)) • φ t := rfl

/-- Banach completeness of `MeasureTheory.BieleckiMap γ X` when `X` is complete. -/
noncomputable instance instCompleteSpace [CompleteSpace X] : CompleteSpace (BieleckiMap γ X) :=
  (toBCF γ : BieleckiMap γ X ≃ₗᵢ[ℝ] (ℝ≥0 →ᵇ X)).toIsometryEquiv.completeSpace

end Banach

end BieleckiMap

end BieleckiMapDefs

/-! ### 3. Nonlinear Picard–Volterra Fixed-Point Theorem in Bielecki Spaces -/

section PicardVolterra

/-- Continuity of `τ ↦ f (q τ, τ)` on `ℝ≥0` guarantees interval integrability of the Picard
integrand on `[0, t]` for every `t : ℝ≥0`. -/
theorem intervalIntegrable_bieleckiPicardRaw_of_continuous {X : Type*} [NormedAddCommGroup X]
    {f : X × ℝ≥0 → X} {q : ℝ≥0 → X}
    (hq : Continuous fun τ : ℝ≥0 ↦ f (q τ, τ)) (t : ℝ≥0) :
    IntervalIntegrable (fun τ : ℝ ↦ f (q (Real.toNNReal τ), Real.toNNReal τ)) volume 0 (t : ℝ) :=
  (hq.comp continuous_real_toNNReal).intervalIntegrable 0 (t : ℝ)

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Pointwise nonlinear Volterra–Picard integral operator on `ℝ≥0`:
`bieleckiPicardRaw f x₀ q t = x₀ + ∫ τ in 0..t, f (q τ, τ)`. -/
noncomputable def bieleckiPicardRaw (f : X × ℝ≥0 → X) (x₀ : X) (q : ℝ≥0 → X) (t : ℝ≥0) : X :=
  x₀ + ∫ τ in (0 : ℝ)..(t : ℝ), f (q (Real.toNNReal τ), Real.toNNReal τ)

/-- Function-level definitional equation for `MeasureTheory.bieleckiPicardRaw`. -/
theorem bieleckiPicardRaw_def (f : X × ℝ≥0 → X) (x₀ : X) (q : ℝ≥0 → X) :
    bieleckiPicardRaw f x₀ q =
      fun t : ℝ≥0 ↦ x₀ + ∫ τ in (0 : ℝ)..(t : ℝ), f (q (Real.toNNReal τ), Real.toNNReal τ) :=
  rfl

/-- Pointwise evaluation equation for `MeasureTheory.bieleckiPicardRaw`. -/
theorem bieleckiPicardRaw_apply (f : X × ℝ≥0 → X) (x₀ : X) (q : ℝ≥0 → X) (t : ℝ≥0) :
    bieleckiPicardRaw f x₀ q t =
      x₀ + ∫ τ in (0 : ℝ)..(t : ℝ), f (q (Real.toNNReal τ), Real.toNNReal τ) := rfl

@[simp, grind =]
theorem bieleckiPicardRaw_zero (f : X × ℝ≥0 → X) (x₀ : X) (q : ℝ≥0 → X) :
    bieleckiPicardRaw f x₀ q 0 = x₀ := by simp [bieleckiPicardRaw]

/-- Whenever the Picard integrand is interval integrable on `[0, t]` for every `t : ℝ≥0`, the
Picard iterate `bieleckiPicardRaw f x₀ q` is continuous on `ℝ≥0`. -/
theorem continuous_bieleckiPicardRaw_of_intervalIntegrable {f : X × ℝ≥0 → X} (x₀ : X)
    {q : ℝ≥0 → X}
    (hInt : ∀ t : ℝ≥0, IntervalIntegrable
      (fun τ : ℝ ↦ f (q (Real.toNNReal τ), Real.toNNReal τ)) volume 0 (t : ℝ)) :
    Continuous (bieleckiPicardRaw f x₀ q) := by
  rw [continuous_iff_continuousAt]
  intro t₀
  let b : ℝ≥0 := t₀ + 1
  have hcontOn : ContinuousOn
      (fun u : ℝ ↦ x₀ + ∫ τ in (0 : ℝ)..u, f (q (Real.toNNReal τ), Real.toNNReal τ))
      (Icc 0 (b : ℝ)) := by
    have hprim := intervalIntegral.continuousOn_primitive_interval' (hInt b)
      (by simp [b] : (0 : ℝ) ∈ uIcc 0 (b : ℝ))
    rw [uIcc_of_le b.coe_nonneg] at hprim
    exact continuousOn_const.add hprim
  have hcompOn : ContinuousOn (bieleckiPicardRaw f x₀ q) (Iio b) :=
    hcontOn.comp NNReal.continuous_coe.continuousOn fun t ht ↦ ⟨t.coe_nonneg, le_of_lt ht⟩
  exact (hcompOn.continuousWithinAt (lt_add_one t₀)).continuousAt
    (isOpen_Iio.mem_nhds (lt_add_one t₀))

/-- Continuity of `bieleckiPicardRaw f x₀ q` when `τ ↦ f (q τ, τ)` is continuous on `ℝ≥0`. -/
theorem continuous_bieleckiPicardRaw {f : X × ℝ≥0 → X} (x₀ : X) {q : ℝ≥0 → X}
    (hq : Continuous fun τ : ℝ≥0 ↦ f (q τ, τ)) : Continuous (bieleckiPicardRaw f x₀ q) :=
  continuous_bieleckiPicardRaw_of_intervalIntegrable x₀
    (intervalIntegrable_bieleckiPicardRaw_of_continuous hq)

/-- Fundamental theorem of calculus for the real-line extension of `bieleckiPicardRaw` when
`τ ↦ f (q τ, τ)` is continuous on `ℝ≥0`. -/
theorem hasDerivAt_bieleckiPicardRaw_real [CompleteSpace X] {f : X × ℝ≥0 → X} (x₀ : X)
    {q : ℝ≥0 → X} (hq : Continuous fun τ : ℝ≥0 ↦ f (q τ, τ)) (t : ℝ) :
    HasDerivAt
      (fun u : ℝ ↦ x₀ + ∫ τ in (0 : ℝ)..u, f (q (Real.toNNReal τ), Real.toNNReal τ))
      (f (q (Real.toNNReal t), Real.toNNReal t)) t :=
  ((hq.comp continuous_real_toNNReal).integral_hasStrictDerivAt 0 t).hasDerivAt.const_add x₀

/-- Core weighted integral contraction estimate for `MeasureTheory.bieleckiPicardRaw`:
when `0 < γ` and `0 ≤ L`, the `γ`-weighted distance between `bieleckiPicardRaw f x₀ q₂` and
`bieleckiPicardRaw f x₀ q₁` is at most `(L / γ) * ‖q₂ - q₁‖`. -/
theorem exp_neg_mul_norm_bieleckiPicardRaw_sub_le {γ L : ℝ} (hγ : 0 < γ) (hL_nn : 0 ≤ L)
    {f : X × ℝ≥0 → X} (x₀ : X) {q₁ q₂ : BieleckiMap γ X}
    (hInt₁ : ∀ t : ℝ≥0, IntervalIntegrable
      (fun τ : ℝ ↦ f (q₁ (Real.toNNReal τ), Real.toNNReal τ)) volume 0 (t : ℝ))
    (hInt₂ : ∀ t : ℝ≥0, IntervalIntegrable
      (fun τ : ℝ ↦ f (q₂ (Real.toNNReal τ), Real.toNNReal τ)) volume 0 (t : ℝ))
    (hLip : ∀ τ : ℝ≥0, ‖f (q₂ τ, τ) - f (q₁ τ, τ)‖ ≤ L * ‖q₂ τ - q₁ τ‖) (t : ℝ≥0) :
    Real.exp (-γ * (t : ℝ)) * ‖bieleckiPicardRaw f x₀ q₂ t - bieleckiPicardRaw f x₀ q₁ t‖ ≤
      (L / γ) * ‖q₂ - q₁‖ := by
  have hsub :
      bieleckiPicardRaw f x₀ q₂ t - bieleckiPicardRaw f x₀ q₁ t =
        ∫ τ in (0 : ℝ)..(t : ℝ),
          (f (q₂ (Real.toNNReal τ), Real.toNNReal τ) -
            f (q₁ (Real.toNNReal τ), Real.toNNReal τ)) := by
    rw [bieleckiPicardRaw_apply, bieleckiPicardRaw_apply, add_sub_add_left_eq_sub,
      ← intervalIntegral.integral_sub (hInt₂ t) (hInt₁ t)]
  have hnorm_int :
      ‖bieleckiPicardRaw f x₀ q₂ t - bieleckiPicardRaw f x₀ q₁ t‖ ≤
        ∫ τ in (0 : ℝ)..(t : ℝ),
          ‖f (q₂ (Real.toNNReal τ), Real.toNNReal τ) -
            f (q₁ (Real.toNNReal τ), Real.toNNReal τ)‖ := by
    rw [hsub]; exact intervalIntegral.norm_integral_le_integral_norm t.coe_nonneg
  have hmono :
      (∫ τ in (0 : ℝ)..(t : ℝ),
        ‖f (q₂ (Real.toNNReal τ), Real.toNNReal τ) -
          f (q₁ (Real.toNNReal τ), Real.toNNReal τ)‖) ≤
      ∫ τ in (0 : ℝ)..(t : ℝ), (L * ‖q₂ - q₁‖) * Real.exp (γ * τ) := by
    refine intervalIntegral.integral_mono_on t.coe_nonneg ((hInt₂ t).sub (hInt₁ t)).norm
      ((by fun_prop : Continuous fun τ : ℝ ↦ (L * ‖q₂ - q₁‖) * Real.exp (γ * τ)).intervalIntegrable
        0 (t : ℝ)) fun τ hτ ↦ ?_
    let τ₀ : ℝ≥0 := Real.toNNReal τ
    have hτ_eq : (τ₀ : ℝ) = τ := Real.coe_toNNReal τ hτ.1
    have h2 : ‖q₂ τ₀ - q₁ τ₀‖ ≤ Real.exp (γ * τ) * ‖q₂ - q₁‖ := by
      simpa [BieleckiMap.sub_apply, hτ_eq] using BieleckiMap.norm_apply_le (q₂ - q₁) τ₀
    calc
      ‖f (q₂ τ₀, τ₀) - f (q₁ τ₀, τ₀)‖ ≤ L * ‖q₂ τ₀ - q₁ τ₀‖ := hLip τ₀
      _ ≤ L * (Real.exp (γ * τ) * ‖q₂ - q₁‖) := mul_le_mul_of_nonneg_left h2 hL_nn
      _ = (L * ‖q₂ - q₁‖) * Real.exp (γ * τ) := by ring
  have hint_exp :
      (∫ τ in (0 : ℝ)..(t : ℝ), Real.exp (γ * τ)) = (Real.exp (γ * (t : ℝ)) - 1) / γ := by
    have hderiv : ∀ τ : ℝ,
        HasDerivAt (fun u : ℝ ↦ γ⁻¹ * Real.exp (γ * u)) (Real.exp (γ * τ)) τ := fun τ ↦ by
      have hexp : HasDerivAt (fun u : ℝ ↦ Real.exp (γ * u)) (Real.exp (γ * τ) * γ) τ :=
        (Real.hasDerivAt_exp (γ * τ)).comp τ (by simpa using (hasDerivAt_id τ).const_mul γ)
      convert hexp.const_mul γ⁻¹ using 1
      rw [mul_left_comm, inv_mul_cancel₀ hγ.ne', mul_one]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ ↦ hderiv τ)
      ((by fun_prop : Continuous fun τ : ℝ ↦ Real.exp (γ * τ)).intervalIntegrable 0 (t : ℝ))]
    simp only [mul_zero, Real.exp_zero, mul_one]; ring
  have hcomb :
      Real.exp (-γ * (t : ℝ)) * ‖bieleckiPicardRaw f x₀ q₂ t - bieleckiPicardRaw f x₀ q₁ t‖ ≤
        (L / γ) * ‖q₂ - q₁‖ * (1 - Real.exp (-γ * (t : ℝ))) := by
    have hexp_mul : Real.exp (-γ * (t : ℝ)) * Real.exp (γ * (t : ℝ)) = 1 := by
      rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero]
    calc
      Real.exp (-γ * (t : ℝ)) * ‖bieleckiPicardRaw f x₀ q₂ t - bieleckiPicardRaw f x₀ q₁ t‖
          ≤ Real.exp (-γ * (t : ℝ)) *
              ∫ τ in (0 : ℝ)..(t : ℝ), (L * ‖q₂ - q₁‖) * Real.exp (γ * τ) :=
        mul_le_mul_of_nonneg_left (hnorm_int.trans hmono) (Real.exp_pos _).le
      _ = Real.exp (-γ * (t : ℝ)) * ((L * ‖q₂ - q₁‖) * ((Real.exp (γ * (t : ℝ)) - 1) / γ)) := by
        rw [intervalIntegral.integral_const_mul, hint_exp]
      _ = (L / γ) * ‖q₂ - q₁‖ *
            (Real.exp (-γ * (t : ℝ)) * Real.exp (γ * (t : ℝ)) - Real.exp (-γ * (t : ℝ))) := by
        ring
      _ = (L / γ) * ‖q₂ - q₁‖ * (1 - Real.exp (-γ * (t : ℝ))) := by rw [hexp_mul]
  have h1sub : 1 - Real.exp (-γ * (t : ℝ)) ≤ 1 := by linarith [Real.exp_pos (-γ * (t : ℝ))]
  have hLγ_nn : 0 ≤ (L / γ) * ‖q₂ - q₁‖ := mul_nonneg (div_nonneg hL_nn hγ.le) (norm_nonneg _)
  exact hcomb.trans (by simpa using mul_le_mul_of_nonneg_left h1sub hLγ_nn)

/-- Induced self-map `Y → Y` on an invariant subset `Y ⊆ BieleckiMap γ X` associated with
`bieleckiPicardRaw f x₀`. -/
noncomputable def bieleckiPicardMap {γ : ℝ} {f : X × ℝ≥0 → X} {x₀ : X}
    {Y : Set (BieleckiMap γ X)}
    (hMaps : ∀ q ∈ Y, ∃ Fq ∈ Y, ∀ t : ℝ≥0, Fq t = bieleckiPicardRaw f x₀ q t)
    (q : Y) : Y :=
  ⟨Classical.choose (hMaps q.val q.property), (Classical.choose_spec (hMaps q.val q.property)).1⟩

@[simp, grind =]
theorem bieleckiPicardMap_apply {γ : ℝ} {f : X × ℝ≥0 → X} {x₀ : X}
    {Y : Set (BieleckiMap γ X)}
    (hMaps : ∀ q ∈ Y, ∃ Fq ∈ Y, ∀ t : ℝ≥0, Fq t = bieleckiPicardRaw f x₀ q t)
    (q : Y) (t : ℝ≥0) :
    ((bieleckiPicardMap hMaps q : Y) : BieleckiMap γ X) t = bieleckiPicardRaw f x₀ q.val t :=
  (Classical.choose_spec (hMaps q.val q.property)).2 t

omit [NormedSpace ℝ X] in
private lemma nonneg_lipschitz_of_ne {γ L : ℝ} {f : X × ℝ≥0 → X} {Y : Set (BieleckiMap γ X)}
    (hLip : ∀ q₁ ∈ Y, ∀ q₂ ∈ Y, ∀ τ : ℝ≥0,
      ‖f (q₂ τ, τ) - f (q₁ τ, τ)‖ ≤ L * ‖q₂ τ - q₁ τ‖)
    {q₁ q₂ : Y} (hne : q₁ ≠ q₂) : 0 ≤ L := by
  have hne_map : (q₁ : BieleckiMap γ X) ≠ (q₂ : BieleckiMap γ X) := fun h ↦ hne (Subtype.ext h)
  have hex : ∃ τ : ℝ≥0, q₁.val τ ≠ q₂.val τ := by
    by_contra hall; push Not at hall; exact hne_map (BieleckiMap.ext hall)
  obtain ⟨τ, hτ⟩ := hex
  exact nonneg_of_mul_nonneg_left
    ((norm_nonneg (f (q₂.val τ, τ) -
      f (q₁.val τ, τ))).trans (hLip q₁.val q₁.property q₂.val q₂.property τ))
    (norm_pos_iff.2 (sub_ne_zero.2 hτ.symm))

/-- Explicit `ContractingWith (Real.toNNReal (L / γ))` estimate on `Y` when `0 < γ` and `L < γ`.
-/
theorem contractingWith_of_bieleckiPicard_of_pos {γ L : ℝ} (hγ : 0 < γ) (hL : L < γ)
    {f : X × ℝ≥0 → X} {x₀ : X} {Y : Set (BieleckiMap γ X)}
    (hInt : ∀ q ∈ Y, ∀ t : ℝ≥0, IntervalIntegrable
      (fun τ : ℝ ↦ f (q (Real.toNNReal τ), Real.toNNReal τ)) volume 0 (t : ℝ))
    (hLip : ∀ q₁ ∈ Y, ∀ q₂ ∈ Y, ∀ τ : ℝ≥0,
      ‖f (q₂ τ, τ) - f (q₁ τ, τ)‖ ≤ L * ‖q₂ τ - q₁ τ‖)
    {F : Y → Y}
    (hF : ∀ (q : Y) (t : ℝ≥0), (F q : BieleckiMap γ X) t = bieleckiPicardRaw f x₀ q.val t) :
    ContractingWith (Real.toNNReal (L / γ)) F := by
  refine ⟨?_, LipschitzWith.of_dist_le_mul fun q₂ q₁ ↦ ?_⟩
  · rw [← NNReal.coe_lt_coe, Real.coe_toNNReal', NNReal.coe_one]
    exact max_lt ((div_lt_one hγ).2 hL) zero_lt_one
  · by_cases hEq : q₁ = q₂
    · subst hEq; simp
    · have hL_nn : 0 ≤ L := nonneg_lipschitz_of_ne hLip hEq
      have hK_eq : (Real.toNNReal (L / γ) : ℝ) = L / γ :=
        Real.coe_toNNReal _ (div_nonneg hL_nn hγ.le)
      rw [hK_eq, Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
      refine BieleckiMap.norm_le_iff.2 fun t ↦ ?_
      have hval : ((F q₂ : BieleckiMap γ X) - (F q₁ : BieleckiMap γ X)) t =
          bieleckiPicardRaw f x₀ q₂.val t - bieleckiPicardRaw f x₀ q₁.val t := by
        rw [BieleckiMap.sub_apply, hF q₂ t, hF q₁ t]
      rw [hval]
      exact exp_neg_mul_norm_bieleckiPicardRaw_sub_le hγ hL_nn x₀
        (hInt q₁.val q₁.property) (hInt q₂.val q₂.property)
          (hLip q₁.val q₁.property q₂.val q₂.property) t

/-- General contraction witness on `Y` under the single assumption `L < γ`: when `Y` is a
subsingleton, `0` is a contraction constant; otherwise `0 ≤ L < γ` forces `0 < γ` and
`Real.toNNReal (L / γ)` is a contraction constant. -/
theorem exists_contractingWith_of_bieleckiPicard {γ L : ℝ} (hL : L < γ)
    {f : X × ℝ≥0 → X} {x₀ : X} {Y : Set (BieleckiMap γ X)}
    (hInt : ∀ q ∈ Y, ∀ t : ℝ≥0, IntervalIntegrable
      (fun τ : ℝ ↦ f (q (Real.toNNReal τ), Real.toNNReal τ)) volume 0 (t : ℝ))
    (hLip : ∀ q₁ ∈ Y, ∀ q₂ ∈ Y, ∀ τ : ℝ≥0,
      ‖f (q₂ τ, τ) - f (q₁ τ, τ)‖ ≤ L * ‖q₂ τ - q₁ τ‖)
    {F : Y → Y}
    (hF : ∀ (q : Y) (t : ℝ≥0), (F q : BieleckiMap γ X) t = bieleckiPicardRaw f x₀ q.val t) :
    ∃ K : ℝ≥0, ContractingWith K F := by
  rcases subsingleton_or_nontrivial Y with hsub | hnontriv
  · refine ⟨0, zero_lt_one, LipschitzWith.of_dist_le_mul fun q₁ q₂ ↦ ?_⟩
    rw [Subsingleton.elim q₁ q₂, dist_self, dist_self, mul_zero]
  · obtain ⟨q₁, q₂, hne⟩ := exists_pair_ne Y
    exact ⟨Real.toNNReal (L / γ), contractingWith_of_bieleckiPicard_of_pos
      ((nonneg_lipschitz_of_ne hLip hne).trans_lt hL) hL hInt hLip hF⟩

/-- **Nonlinear Picard–Volterra fixed-point theorem in Bielecki spaces**: on a Banach space `X`,
if `L < γ` and `Y ⊆ BieleckiMap γ X` is closed, nonempty, and preserved by the Picard–Volterra
integral operator `bieleckiPicardRaw f x₀` on which `f` is `L`-Lipschitz in its first argument,
then `bieleckiPicardRaw f x₀` admits a unique fixed point in `Y`. -/
theorem existsUnique_fixedPoint_bieleckiPicard [CompleteSpace X] {γ L : ℝ} {x₀ : X}
    {f : X × ℝ≥0 → X} {Y : Set (BieleckiMap γ X)}
    (hY_closed : IsClosed Y) (hY_nonempty : Y.Nonempty)
    (hInt : ∀ q ∈ Y, ∀ t : ℝ≥0, IntervalIntegrable
      (fun τ : ℝ ↦ f (q (Real.toNNReal τ), Real.toNNReal τ)) volume 0 (t : ℝ))
    (hMaps : ∀ q ∈ Y, ∃ Fq ∈ Y, ∀ t : ℝ≥0, Fq t = bieleckiPicardRaw f x₀ q t)
    (hL : L < γ)
    (hLip : ∀ q₁ ∈ Y, ∀ q₂ ∈ Y, ∀ τ : ℝ≥0,
      ‖f (q₂ τ, τ) - f (q₁ τ, τ)‖ ≤ L * ‖q₂ τ - q₁ τ‖) :
    ∃! q : BieleckiMap γ X, q ∈ Y ∧ ∀ t : ℝ≥0, q t = bieleckiPicardRaw f x₀ q t := by
  have : CompleteSpace Y := hY_closed.completeSpace_coe
  have : Nonempty Y := hY_nonempty.to_subtype
  let F : Y → Y := bieleckiPicardMap hMaps
  obtain ⟨K, hContract⟩ :=
    exists_contractingWith_of_bieleckiPicard hL hInt hLip (bieleckiPicardMap_apply hMaps)
  let qstar : Y := hContract.fixedPoint F
  refine ⟨qstar.val, ⟨qstar.property, fun t ↦ ?_⟩, fun q ⟨hqY, hq_eq⟩ ↦ ?_⟩
  · have hstep := congrArg (fun p : Y ↦ (p : BieleckiMap γ X) t) hContract.fixedPoint_isFixedPt.symm
    simpa [F, bieleckiPicardMap_apply] using hstep
  · have hpt : Function.IsFixedPt F ⟨q, hqY⟩ := by
      apply Subtype.ext; ext t; simpa [F, bieleckiPicardMap_apply] using (hq_eq t).symm
    exact congrArg Subtype.val (hContract.fixedPoint_unique hpt)

end PicardVolterra

/-! ### 4. Anchored Lipschitz Subsets in `BieleckiMap` -/

section AnchoredLipschitz

/-- The anchored `k`-Lipschitz subset of `BieleckiMap γ ℝ`, consisting of `l : BieleckiMap γ ℝ`
satisfying `l 0 = 0` and `|l t - l t'| ≤ k * |(t : ℝ) - (t' : ℝ)|` for all `t, t' : ℝ≥0`. -/
def bieleckiLipZeroSet (γ k : ℝ) : Set (BieleckiMap γ ℝ) :=
  {l | l 0 = 0 ∧ ∀ t t' : ℝ≥0, |l t - l t'| ≤ k * |(t : ℝ) - (t' : ℝ)|}

/-- Definitional unfolding of `MeasureTheory.bieleckiLipZeroSet`. -/
theorem bieleckiLipZeroSet_def (γ k : ℝ) :
    bieleckiLipZeroSet γ k =
      {l : BieleckiMap γ ℝ |
        l 0 = 0 ∧ ∀ t t' : ℝ≥0, |l t - l t'| ≤ k * |(t : ℝ) - (t' : ℝ)|} := rfl

@[simp, grind =]
theorem mem_bieleckiLipZeroSet_iff {γ k : ℝ} {l : BieleckiMap γ ℝ} :
    l ∈ bieleckiLipZeroSet γ k ↔
      l 0 = 0 ∧ ∀ t t' : ℝ≥0, |l t - l t'| ≤ k * |(t : ℝ) - (t' : ℝ)| := Iff.rfl

/-- For every `γ, k : ℝ`, `MeasureTheory.bieleckiLipZeroSet γ k` is closed in
`MeasureTheory.BieleckiMap γ ℝ`. -/
theorem isClosed_bieleckiLipZeroSet (γ k : ℝ) : IsClosed (bieleckiLipZeroSet γ k) := by
  have hset :
      bieleckiLipZeroSet γ k =
        {l : BieleckiMap γ ℝ | l 0 = 0} ∩
          ⋂ t : ℝ≥0, ⋂ t' : ℝ≥0,
            {l : BieleckiMap γ ℝ | |l t - l t'| ≤ k * |(t : ℝ) - (t' : ℝ)|} := by
    ext l; simp
  rw [hset]
  refine IsClosed.inter (isClosed_singleton.preimage (BieleckiMap.continuous_eval 0))
    (isClosed_iInter fun t ↦ isClosed_iInter fun t' ↦
      isClosed_Iic.preimage (((BieleckiMap.continuous_eval t).sub
        (BieleckiMap.continuous_eval t')).abs))

/-- Completeness of the anchored `k`-Lipschitz subset `MeasureTheory.bieleckiLipZeroSet γ k`. -/
instance instCompleteSpaceBieleckiLipZeroSet (γ k : ℝ) :
    CompleteSpace ↥(bieleckiLipZeroSet γ k) :=
  (isClosed_bieleckiLipZeroSet γ k).completeSpace_coe

/-- When `0 ≤ k`, the zero map belongs to `MeasureTheory.bieleckiLipZeroSet γ k`. -/
theorem zero_mem_bieleckiLipZeroSet {γ k : ℝ} (hk : 0 ≤ k) :
    (0 : BieleckiMap γ ℝ) ∈ bieleckiLipZeroSet γ k := by
  refine ⟨rfl, fun _ _ ↦ ?_⟩
  simp only [BieleckiMap.zero_apply, sub_zero, abs_zero]
  exact mul_nonneg hk (abs_nonneg _)

/-- When `0 ≤ k`, `MeasureTheory.bieleckiLipZeroSet γ k` is nonempty. -/
theorem nonempty_bieleckiLipZeroSet {γ k : ℝ} (hk : 0 ≤ k) : (bieleckiLipZeroSet γ k).Nonempty :=
  ⟨0, zero_mem_bieleckiLipZeroSet hk⟩

private lemma exp_neg_mul_coe_le_inv {γ : ℝ} (hγ : 0 < γ) (t : ℝ≥0) :
    Real.exp (-γ * (t : ℝ)) * (t : ℝ) ≤ 1 / γ := by
  have h1 : γ * (t : ℝ) ≤ Real.exp (γ * (t : ℝ)) := by linarith [Real.add_one_le_exp (γ * (t : ℝ))]
  have h2 : γ * (Real.exp (-γ * (t : ℝ)) * (t : ℝ)) ≤ 1 := by
    calc
      γ * (Real.exp (-γ * (t : ℝ)) * (t : ℝ)) = Real.exp (-γ * (t : ℝ)) * (γ * (t : ℝ)) := by ring
      _ ≤ Real.exp (-γ * (t : ℝ)) * Real.exp (γ * (t : ℝ)) :=
        mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero]
  exact (le_div_iff₀' hγ).2 h2

private lemma exp_neg_mul_norm_lipZero_le {γ k : ℝ} (hγ : 0 < γ) (hk : 0 ≤ k)
    {l : ℝ≥0 → ℝ} (hl0 : l 0 = 0)
    (hl : ∀ t t' : ℝ≥0, |l t - l t'| ≤ k * |(t : ℝ) - (t' : ℝ)|) (t : ℝ≥0) :
    Real.exp (-γ * (t : ℝ)) * ‖l t‖ ≤ k / γ := by
  have hlt : |l t| ≤ k * (t : ℝ) := by simpa [hl0, abs_of_nonneg t.coe_nonneg] using hl t 0
  calc
    Real.exp (-γ * (t : ℝ)) * ‖l t‖ = Real.exp (-γ * (t : ℝ)) * |l t| := by rw [Real.norm_eq_abs]
    _ ≤ Real.exp (-γ * (t : ℝ)) * (k * (t : ℝ)) :=
      mul_le_mul_of_nonneg_left hlt (Real.exp_pos _).le
    _ = k * (Real.exp (-γ * (t : ℝ)) * (t : ℝ)) := by ring
    _ ≤ k * (1 / γ) := mul_le_mul_of_nonneg_left (exp_neg_mul_coe_le_inv hγ t) hk
    _ = k / γ := by ring

/-- Embed any anchored `k`-Lipschitz function `l : ℝ≥0 → ℝ` (`l 0 = 0`, `0 ≤ k`) into
`MeasureTheory.BieleckiMap γ ℝ` for `γ > 0`, with Bielecki norm at most `k / γ`. -/
noncomputable def BieleckiMap.ofLipZero {γ k : ℝ} (hγ : 0 < γ) (hk : 0 ≤ k)
    (l : ℝ≥0 → ℝ) (hl0 : l 0 = 0)
    (hl : ∀ t t' : ℝ≥0, |l t - l t'| ≤ k * |(t : ℝ) - (t' : ℝ)|) : BieleckiMap γ ℝ where
  toFun := l
  continuous_toFun :=
    (LipschitzWith.of_dist_le_mul (K := Real.toNNReal k) fun t t' ↦ by
      rw [Real.coe_toNNReal k hk, Real.dist_eq, NNReal.dist_eq]; exact hl t t').continuous
  bdd_weighted := by
    refine ⟨k / γ, fun t ↦ exp_neg_mul_norm_lipZero_le hγ hk hl0 hl t⟩

@[simp, grind =]
theorem BieleckiMap.ofLipZero_apply {γ k : ℝ} (hγ : 0 < γ) (hk : 0 ≤ k)
    (l : ℝ≥0 → ℝ) (hl0 : l 0 = 0)
    (hl : ∀ t t' : ℝ≥0, |l t - l t'| ≤ k * |(t : ℝ) - (t' : ℝ)|) (t : ℝ≥0) :
    BieleckiMap.ofLipZero hγ hk l hl0 hl t = l t := rfl

/-- Bielecki norm bound for `MeasureTheory.BieleckiMap.ofLipZero`: `‖ofLipZero ...‖ ≤ k / γ`. -/
theorem BieleckiMap.norm_ofLipZero_le {γ k : ℝ} (hγ : 0 < γ) (hk : 0 ≤ k)
    (l : ℝ≥0 → ℝ) (hl0 : l 0 = 0)
    (hl : ∀ t t' : ℝ≥0, |l t - l t'| ≤ k * |(t : ℝ) - (t' : ℝ)|) :
    ‖BieleckiMap.ofLipZero hγ hk l hl0 hl‖ ≤ k / γ :=
  BieleckiMap.norm_le_iff.2 (exp_neg_mul_norm_lipZero_le hγ hk hl0 hl)

/-- Every embedded anchored Lipschitz map lies in `MeasureTheory.bieleckiLipZeroSet γ k`. -/
theorem BieleckiMap.ofLipZero_mem_bieleckiLipZeroSet {γ k : ℝ} (hγ : 0 < γ) (hk : 0 ≤ k)
    (l : ℝ≥0 → ℝ) (hl0 : l 0 = 0)
    (hl : ∀ t t' : ℝ≥0, |l t - l t'| ≤ k * |(t : ℝ) - (t' : ℝ)|) :
    BieleckiMap.ofLipZero hγ hk l hl0 hl ∈ bieleckiLipZeroSet γ k := ⟨hl0, hl⟩

/-- Coordinate projection `BieleckiMap γ (EuclideanSpace ℝ (Fin n)) → BieleckiMap γ ℝ`. -/
noncomputable def BieleckiMap.coord {n : ℕ} {γ : ℝ} (i : Fin n)
    (q : BieleckiMap γ (EuclideanSpace ℝ (Fin n))) : BieleckiMap γ ℝ where
  toFun t := q t i
  continuous_toFun := (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i).comp q.continuous
  bdd_weighted := by
    obtain ⟨C, hC⟩ := q.bdd_weighted
    exact ⟨C, fun t ↦ (mul_le_mul_of_nonneg_left (PiLp.norm_apply_le (q t) i)
      (Real.exp_pos _).le).trans (hC t)⟩

@[simp, grind =]
theorem BieleckiMap.coord_apply {n : ℕ} {γ : ℝ} (i : Fin n)
    (q : BieleckiMap γ (EuclideanSpace ℝ (Fin n))) (t : ℝ≥0) : q.coord i t = q t i := rfl

/-- Coordinate projections decrease the Bielecki norm: `‖q.coord i‖ ≤ ‖q‖`. -/
theorem BieleckiMap.norm_coord_le {n : ℕ} {γ : ℝ} (i : Fin n)
    (q : BieleckiMap γ (EuclideanSpace ℝ (Fin n))) : ‖q.coord i‖ ≤ ‖q‖ :=
  BieleckiMap.norm_le_iff.2 fun t ↦
    (mul_le_mul_of_nonneg_left (PiLp.norm_apply_le (q t) i) (Real.exp_pos _).le).trans
      (BieleckiMap.exp_neg_mul_norm_le q t)

/-- Coordinate projection `q ↦ q.coord i` is `1`-Lipschitz on `BieleckiMap`. -/
theorem BieleckiMap.lipschitzWith_coord {n : ℕ} {γ : ℝ} (i : Fin n) :
    LipschitzWith 1
      (BieleckiMap.coord i : BieleckiMap γ (EuclideanSpace ℝ (Fin n)) → BieleckiMap γ ℝ) := by
  refine LipschitzWith.of_dist_le_mul fun q₁ q₂ ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
  have hsub : q₁.coord i - q₂.coord i = (q₁ - q₂).coord i := by ext t; simp
  rw [hsub]
  exact BieleckiMap.norm_coord_le i (q₁ - q₂)

/-- Coordinate projection `q ↦ q.coord i` is continuous on
`MeasureTheory.BieleckiMap γ (EuclideanSpace ℝ (Fin n))`. -/
theorem BieleckiMap.continuous_coord {n : ℕ} {γ : ℝ} (i : Fin n) :
    Continuous
      (BieleckiMap.coord i : BieleckiMap γ (EuclideanSpace ℝ (Fin n)) → BieleckiMap γ ℝ) :=
  (BieleckiMap.lipschitzWith_coord i).continuous

/-- Coordinatewise anchored Lipschitz subset of `BieleckiMap γ (EuclideanSpace ℝ (Fin n))`
with per-coordinate Lipschitz constants `k : Fin n → ℝ`. -/
def bieleckiCoordLipZeroSet {n : ℕ} (γ : ℝ) (k : Fin n → ℝ) :
    Set (BieleckiMap γ (EuclideanSpace ℝ (Fin n))) :=
  {q | q 0 = 0 ∧ ∀ (i : Fin n) (t t' : ℝ≥0), |q t i - q t' i| ≤ k i * |(t : ℝ) - (t' : ℝ)|}

/-- Definitional unfolding of `MeasureTheory.bieleckiCoordLipZeroSet`. -/
theorem bieleckiCoordLipZeroSet_def {n : ℕ} (γ : ℝ) (k : Fin n → ℝ) :
    bieleckiCoordLipZeroSet γ k =
      {q : BieleckiMap γ (EuclideanSpace ℝ (Fin n)) |
        q 0 = 0 ∧ ∀ (i : Fin n) (t t' : ℝ≥0), |q t i - q t' i| ≤ k i * |(t : ℝ) - (t' : ℝ)|} :=
  rfl

@[simp, grind =]
theorem mem_bieleckiCoordLipZeroSet_iff {n : ℕ} {γ : ℝ} {k : Fin n → ℝ}
    {q : BieleckiMap γ (EuclideanSpace ℝ (Fin n))} :
    q ∈ bieleckiCoordLipZeroSet γ k ↔
      q 0 = 0 ∧ ∀ (i : Fin n) (t t' : ℝ≥0), |q t i - q t' i| ≤ k i * |(t : ℝ) - (t' : ℝ)| :=
  Iff.rfl

/-- Characterization of `MeasureTheory.bieleckiCoordLipZeroSet` via coordinate projections. -/
theorem mem_bieleckiCoordLipZeroSet_iff_coord {n : ℕ} {γ : ℝ} {k : Fin n → ℝ}
    {q : BieleckiMap γ (EuclideanSpace ℝ (Fin n))} :
    q ∈ bieleckiCoordLipZeroSet γ k ↔ ∀ i : Fin n, q.coord i ∈ bieleckiLipZeroSet γ (k i) :=
  ⟨fun ⟨hq0, hqlip⟩ i ↦ ⟨by simp [hq0], hqlip i⟩,
    fun h ↦ ⟨PiLp.ext fun i ↦ (h i).1, fun i t t' ↦ (h i).2 t t'⟩⟩

/-- For every `n : ℕ`, `γ : ℝ`, and `k : Fin n → ℝ`, `MeasureTheory.bieleckiCoordLipZeroSet γ k`
is closed in `BieleckiMap γ (EuclideanSpace ℝ (Fin n))`. -/
theorem isClosed_bieleckiCoordLipZeroSet {n : ℕ} (γ : ℝ) (k : Fin n → ℝ) :
    IsClosed (bieleckiCoordLipZeroSet γ k) := by
  have hset :
      bieleckiCoordLipZeroSet γ k =
        ⋂ i : Fin n, (BieleckiMap.coord i) ⁻¹' bieleckiLipZeroSet γ (k i) := by
    ext q
    simp only [mem_bieleckiCoordLipZeroSet_iff_coord, mem_iInter, mem_preimage,
      mem_bieleckiLipZeroSet_iff, BieleckiMap.coord_apply]
  rw [hset]
  exact isClosed_iInter fun i ↦
    (isClosed_bieleckiLipZeroSet γ (k i)).preimage (BieleckiMap.continuous_coord i)

/-- Completeness of `MeasureTheory.bieleckiCoordLipZeroSet γ k`. -/
instance instCompleteSpaceBieleckiCoordLipZeroSet {n : ℕ} (γ : ℝ) (k : Fin n → ℝ) :
    CompleteSpace ↥(bieleckiCoordLipZeroSet γ k) :=
  (isClosed_bieleckiCoordLipZeroSet γ k).completeSpace_coe

/-- When `∀ i, 0 ≤ k i`, the zero map belongs to `MeasureTheory.bieleckiCoordLipZeroSet γ k`. -/
theorem zero_mem_bieleckiCoordLipZeroSet {n : ℕ} {γ : ℝ} {k : Fin n → ℝ}
    (hk : ∀ i : Fin n, 0 ≤ k i) :
    (0 : BieleckiMap γ (EuclideanSpace ℝ (Fin n))) ∈ bieleckiCoordLipZeroSet γ k := by
  refine ⟨rfl, fun i _ _ ↦ ?_⟩
  simp only [BieleckiMap.zero_apply, PiLp.zero_apply, sub_zero, abs_zero]
  exact mul_nonneg (hk i) (abs_nonneg _)

/-- When `∀ i, 0 ≤ k i`, `MeasureTheory.bieleckiCoordLipZeroSet γ k` is nonempty. -/
theorem nonempty_bieleckiCoordLipZeroSet {n : ℕ} {γ : ℝ} {k : Fin n → ℝ}
    (hk : ∀ i : Fin n, 0 ≤ k i) : (bieleckiCoordLipZeroSet γ k).Nonempty :=
  ⟨0, zero_mem_bieleckiCoordLipZeroSet hk⟩

private lemma exp_neg_mul_norm_coordLipZero_le {n : ℕ} {γ : ℝ} {k : Fin n → ℝ}
    (hγ : 0 < γ) {q : ℝ≥0 → EuclideanSpace ℝ (Fin n)} (hq0 : q 0 = 0)
    (hq : ∀ (i : Fin n) (t t' : ℝ≥0), |q t i - q t' i| ≤ k i * |(t : ℝ) - (t' : ℝ)|)
    (t : ℝ≥0) :
    Real.exp (-γ * (t : ℝ)) * ‖q t‖ ≤ √(∑ i : Fin n, k i ^ 2) / γ := by
  have hnorm_sq : ‖q t‖ ^ 2 ≤ (∑ i : Fin n, k i ^ 2) * (t : ℝ) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hi : |q t i| ≤ k i * (t : ℝ) := by
      simpa [hq0, abs_of_nonneg t.coe_nonneg] using hq i t 0
    calc
      q t i ^ 2 = |q t i| ^ 2 := (sq_abs _).symm
      _ ≤ (k i * (t : ℝ)) ^ 2 := sq_le_sq' (by linarith [abs_nonneg (q t i)]) hi
      _ = k i ^ 2 * (t : ℝ) ^ 2 := by ring
  have hnorm : ‖q t‖ ≤ √(∑ i : Fin n, k i ^ 2) * (t : ℝ) := by
    calc
      ‖q t‖ = √(‖q t‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ √((∑ i : Fin n, k i ^ 2) * (t : ℝ) ^ 2) := Real.sqrt_le_sqrt hnorm_sq
      _ = √(∑ i : Fin n, k i ^ 2) * √((t : ℝ) ^ 2) :=
        Real.sqrt_mul (Finset.sum_nonneg fun i _ ↦ sq_nonneg _) _
      _ = √(∑ i : Fin n, k i ^ 2) * (t : ℝ) := by rw [Real.sqrt_sq t.coe_nonneg]
  calc
    Real.exp (-γ * (t : ℝ)) * ‖q t‖
        ≤ Real.exp (-γ * (t : ℝ)) * (√(∑ i : Fin n, k i ^ 2) * (t : ℝ)) :=
      mul_le_mul_of_nonneg_left hnorm (Real.exp_pos _).le
    _ = √(∑ i : Fin n, k i ^ 2) * (Real.exp (-γ * (t : ℝ)) * (t : ℝ)) := by ring
    _ ≤ √(∑ i : Fin n, k i ^ 2) * (1 / γ) :=
      mul_le_mul_of_nonneg_left (exp_neg_mul_coe_le_inv hγ t) (Real.sqrt_nonneg _)
    _ = √(∑ i : Fin n, k i ^ 2) / γ := by ring

/-- Embed any coordinatewise anchored `k i`-Lipschitz map `q : ℝ≥0 → EuclideanSpace ℝ (Fin n)`
(`q 0 = 0`, `∀ i, 0 ≤ k i`) into `MeasureTheory.BieleckiMap γ (EuclideanSpace ℝ (Fin n))` for
`γ > 0`. -/
noncomputable def BieleckiMap.ofCoordLipZero {n : ℕ} {γ : ℝ} {k : Fin n → ℝ}
    (hγ : 0 < γ) (hk : ∀ i : Fin n, 0 ≤ k i)
    (q : ℝ≥0 → EuclideanSpace ℝ (Fin n)) (hq0 : q 0 = 0)
    (hq : ∀ (i : Fin n) (t t' : ℝ≥0), |q t i - q t' i| ≤ k i * |(t : ℝ) - (t' : ℝ)|) :
    BieleckiMap γ (EuclideanSpace ℝ (Fin n)) where
  toFun := q
  continuous_toFun := by
    have hcoord : ∀ i : Fin n, Continuous fun t : ℝ≥0 ↦ q t i := fun i ↦
      (LipschitzWith.of_dist_le_mul (K := Real.toNNReal (k i)) fun t t' ↦ by
        rw [Real.coe_toNNReal (k i) (hk i), Real.dist_eq, NNReal.dist_eq]
        exact hq i t t').continuous
    exact (PiLp.continuous_toLp 2 fun _ : Fin n ↦ ℝ).comp (continuous_pi hcoord)
  bdd_weighted := by
    refine ⟨√(∑ i : Fin n, k i ^ 2) / γ, fun t ↦ exp_neg_mul_norm_coordLipZero_le hγ hq0 hq t⟩

@[simp, grind =]
theorem BieleckiMap.ofCoordLipZero_apply {n : ℕ} {γ : ℝ} {k : Fin n → ℝ}
    (hγ : 0 < γ) (hk : ∀ i : Fin n, 0 ≤ k i)
    (q : ℝ≥0 → EuclideanSpace ℝ (Fin n)) (hq0 : q 0 = 0)
    (hq : ∀ (i : Fin n) (t t' : ℝ≥0), |q t i - q t' i| ≤ k i * |(t : ℝ) - (t' : ℝ)|)
    (t : ℝ≥0) : BieleckiMap.ofCoordLipZero hγ hk q hq0 hq t = q t := rfl

/-- Bielecki norm bound for `MeasureTheory.BieleckiMap.ofCoordLipZero`. -/
theorem BieleckiMap.norm_ofCoordLipZero_le {n : ℕ} {γ : ℝ} {k : Fin n → ℝ}
    (hγ : 0 < γ) (hk : ∀ i : Fin n, 0 ≤ k i)
    (q : ℝ≥0 → EuclideanSpace ℝ (Fin n)) (hq0 : q 0 = 0)
    (hq : ∀ (i : Fin n) (t t' : ℝ≥0), |q t i - q t' i| ≤ k i * |(t : ℝ) - (t' : ℝ)|) :
    ‖BieleckiMap.ofCoordLipZero hγ hk q hq0 hq‖ ≤ √(∑ i : Fin n, k i ^ 2) / γ :=
  BieleckiMap.norm_le_iff.2 (exp_neg_mul_norm_coordLipZero_le hγ hq0 hq)

/-- Every coordinatewise embedded anchored Lipschitz map lies in
`MeasureTheory.bieleckiCoordLipZeroSet γ k`. -/
theorem BieleckiMap.ofCoordLipZero_mem_bieleckiCoordLipZeroSet {n : ℕ} {γ : ℝ} {k : Fin n → ℝ}
    (hγ : 0 < γ) (hk : ∀ i : Fin n, 0 ≤ k i)
    (q : ℝ≥0 → EuclideanSpace ℝ (Fin n)) (hq0 : q 0 = 0)
    (hq : ∀ (i : Fin n) (t t' : ℝ≥0), |q t i - q t' i| ≤ k i * |(t : ℝ) - (t' : ℝ)|) :
    BieleckiMap.ofCoordLipZero hγ hk q hq0 hq ∈ bieleckiCoordLipZeroSet γ k := ⟨hq0, hq⟩

end AnchoredLipschitz

/-! ### 5. Positive and Sharpness Witnesses -/

section Witnesses

private noncomputable def expBieleckiMap (γ : ℝ) (hγ : 1 ≤ γ) : BieleckiMap γ ℝ where
  toFun t := Real.exp (t : ℝ)
  continuous_toFun := Real.continuous_exp.comp NNReal.continuous_coe
  bdd_weighted := ⟨1, fun t ↦ by
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add]
    exact Real.exp_le_one_iff.2 (by nlinarith [t.coe_nonneg])⟩

/-- **Positive Picard–Volterra witness**: on `X = ℝ` with `γ = 2`, `L = 1`, `x₀ = 1`,
`f (x, _) = x`, and `Y = Set.univ : Set (BieleckiMap 2 ℝ)`, the Picard–Volterra fixed-point
theorem produces a unique fixed point in `BieleckiMap 2 ℝ`, namely `t ↦ Real.exp (t : ℝ)`. -/
theorem existsUnique_fixedPoint_bieleckiPicard_exp_witness :
    (∃! q : BieleckiMap 2 ℝ,
      q ∈ (Set.univ : Set (BieleckiMap 2 ℝ)) ∧
        ∀ t : ℝ≥0, q t = bieleckiPicardRaw (fun p : ℝ × ℝ≥0 ↦ p.1) 1 q t) ∧
      (∀ t : ℝ≥0,
        Real.exp (t : ℝ) =
          bieleckiPicardRaw (fun p : ℝ × ℝ≥0 ↦ p.1) 1
            (fun s : ℝ≥0 ↦ Real.exp (s : ℝ)) t) := by
  have hMaps : ∀ q ∈ (Set.univ : Set (BieleckiMap 2 ℝ)),
      ∃ Fq ∈ (Set.univ : Set (BieleckiMap 2 ℝ)),
        ∀ t : ℝ≥0, Fq t = bieleckiPicardRaw (fun p : ℝ × ℝ≥0 ↦ p.1) 1 q t := by
    intro q _
    refine ⟨{
      toFun := bieleckiPicardRaw (fun p : ℝ × ℝ≥0 ↦ p.1) 1 q
      continuous_toFun := continuous_bieleckiPicardRaw (f := fun p : ℝ × ℝ≥0 ↦ p.1) 1 q.continuous
      bdd_weighted := by
        refine ⟨1 + ‖q‖ / 2, fun t ↦ ?_⟩
        have hzero : bieleckiPicardRaw (fun p : ℝ × ℝ≥0 ↦ p.1) 1 (0 : BieleckiMap 2 ℝ) t = 1 := by
          simp [bieleckiPicardRaw]
        have hdiff := exp_neg_mul_norm_bieleckiPicardRaw_sub_le (γ := 2) (L := 1)
          zero_lt_two zero_le_one 1 (q₁ := (0 : BieleckiMap 2 ℝ)) (q₂ := q)
          (intervalIntegrable_bieleckiPicardRaw_of_continuous (f := fun p : ℝ × ℝ≥0 ↦ p.1)
            continuous_zero)
          (intervalIntegrable_bieleckiPicardRaw_of_continuous (f := fun p : ℝ × ℝ≥0 ↦ p.1)
            q.continuous)
          (fun τ ↦ by simp) t
        rw [hzero, sub_zero] at hdiff
        have hexp_le : Real.exp (-(2 : ℝ) * (t : ℝ)) ≤ 1 :=
          Real.exp_le_one_iff.2 (by nlinarith [t.coe_nonneg])
        have htri : ‖bieleckiPicardRaw (fun p : ℝ × ℝ≥0 ↦ p.1) 1 q t‖ ≤
            ‖bieleckiPicardRaw (fun p : ℝ × ℝ≥0 ↦ p.1) 1 q t - 1‖ + 1 := by
          simpa using norm_add_le (bieleckiPicardRaw (fun p : ℝ × ℝ≥0 ↦ p.1) 1 q t - 1) 1
        calc
          Real.exp (-(2 : ℝ) * (t : ℝ)) * ‖bieleckiPicardRaw (fun p : ℝ × ℝ≥0 ↦ p.1) 1 q t‖
              ≤ Real.exp (-(2 : ℝ) * (t : ℝ)) *
                  (‖bieleckiPicardRaw (fun p : ℝ × ℝ≥0 ↦ p.1) 1 q t - 1‖ + 1) :=
            mul_le_mul_of_nonneg_left htri (Real.exp_pos _).le
          _ = Real.exp (-(2 : ℝ) * (t : ℝ)) *
                ‖bieleckiPicardRaw (fun p : ℝ × ℝ≥0 ↦ p.1) 1 q t - 1‖ +
                Real.exp (-(2 : ℝ) * (t : ℝ)) := by ring
          _ ≤ 1 / 2 * ‖q‖ + 1 := add_le_add hdiff hexp_le
          _ = 1 + ‖q‖ / 2 := by ring
    }, trivial, fun _ ↦ rfl⟩
  refine ⟨existsUnique_fixedPoint_bieleckiPicard isClosed_univ univ_nonempty
    (fun q _ ↦ intervalIntegrable_bieleckiPicardRaw_of_continuous (f := fun p : ℝ × ℝ≥0 ↦ p.1)
      q.continuous)
    hMaps one_lt_two (fun _ _ _ _ _ ↦ by simp), fun t ↦ ?_⟩
  have hcongr : (∫ τ in (0 : ℝ)..(t : ℝ), Real.exp (Real.toNNReal τ : ℝ)) =
      ∫ τ in (0 : ℝ)..(t : ℝ), Real.exp τ :=
    intervalIntegral.integral_congr fun τ hτ ↦ by
      rw [uIcc_of_le t.coe_nonneg] at hτ; rw [Real.coe_toNNReal τ hτ.1]
  rw [bieleckiPicardRaw_apply, hcongr, integral_exp, Real.exp_zero]; ring

/-- **Negative Picard–Volterra witness (sharpness of nonemptiness)**: when `Y = ∅`, all other
hypotheses of `MeasureTheory.existsUnique_fixedPoint_bieleckiPicard` hold (`X = ℝ`, `γ = 1`,
`L = 0`, `x₀ = 0`, `f = 0`), yet no fixed point exists in `Y`. -/
theorem not_exists_fixedPoint_bieleckiPicard_empty :
    IsClosed (∅ : Set (BieleckiMap 1 ℝ)) ∧
      (∀ q ∈ (∅ : Set (BieleckiMap 1 ℝ)), ∀ t : ℝ≥0,
        IntervalIntegrable
          (fun τ : ℝ ↦ (0 : ℝ × ℝ≥0 → ℝ) (q (Real.toNNReal τ), Real.toNNReal τ))
          volume 0 (t : ℝ)) ∧
      (∀ q ∈ (∅ : Set (BieleckiMap 1 ℝ)),
        ∃ Fq ∈ (∅ : Set (BieleckiMap 1 ℝ)),
          ∀ t : ℝ≥0, Fq t = bieleckiPicardRaw (0 : ℝ × ℝ≥0 → ℝ) 0 q t) ∧
      (0 : ℝ) < 1 ∧
      (∀ q₁ ∈ (∅ : Set (BieleckiMap 1 ℝ)), ∀ q₂ ∈ (∅ : Set (BieleckiMap 1 ℝ)), ∀ τ : ℝ≥0,
        ‖(0 : ℝ × ℝ≥0 → ℝ) (q₂ τ, τ) - (0 : ℝ × ℝ≥0 → ℝ) (q₁ τ, τ)‖ ≤ 0 * ‖q₂ τ - q₁ τ‖) ∧
      ¬ ∃ q ∈ (∅ : Set (BieleckiMap 1 ℝ)),
        ∀ t : ℝ≥0, q t = bieleckiPicardRaw (0 : ℝ × ℝ≥0 → ℝ) 0 q t := by
  refine ⟨isClosed_empty, ?_, ?_, zero_lt_one, ?_, ?_⟩ <;> simp

/-- **Sharpness of `L < γ` in contraction**: at `L = γ = 1` with `f (x, _) = x`, `x₀ = 0`, and
`Y = Set.univ : Set (BieleckiMap 1 ℝ)`, any induced operator `F : Y → Y` is not `ContractingWith K`
for any `K : ℝ≥0`. -/
theorem not_contractingWith_bieleckiPicard_eq :
    ∀ (F : ↥(Set.univ : Set (BieleckiMap 1 ℝ)) → ↥(Set.univ : Set (BieleckiMap 1 ℝ))),
      (∀ (q : ↥(Set.univ : Set (BieleckiMap 1 ℝ))) (t : ℝ≥0),
        (F q : BieleckiMap 1 ℝ) t = bieleckiPicardRaw (fun p : ℝ × ℝ≥0 ↦ p.1) 0 q.val t) →
      ¬ ∃ K : ℝ≥0, ContractingWith K F := by
  intro F hF ⟨K, hK⟩
  let qexp : ↥(Set.univ : Set (BieleckiMap 1 ℝ)) := ⟨expBieleckiMap 1 le_rfl, trivial⟩
  let qzero : ↥(Set.univ : Set (BieleckiMap 1 ℝ)) := ⟨0, trivial⟩
  have hnorm_exp : ‖qexp.val‖ = 1 := by
    refine le_antisymm (BieleckiMap.norm_le_iff.2 fun t ↦ ?_) ?_
    · simp [qexp, expBieleckiMap, Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add]
    · simpa [qexp, expBieleckiMap] using BieleckiMap.exp_neg_mul_norm_le qexp.val 0
  have hF_exp : ∀ t : ℝ≥0, (F qexp : BieleckiMap 1 ℝ) t = Real.exp (t : ℝ) - 1 := fun t ↦ by
    have hcongr : (∫ τ in (0 : ℝ)..(t : ℝ), Real.exp (Real.toNNReal τ : ℝ)) =
        ∫ τ in (0 : ℝ)..(t : ℝ), Real.exp τ :=
      intervalIntegral.integral_congr fun τ hτ ↦ by
        rw [uIcc_of_le t.coe_nonneg] at hτ; rw [Real.coe_toNNReal τ hτ.1]
    rw [hF qexp t, bieleckiPicardRaw_apply]
    change 0 + ∫ τ in (0 : ℝ)..(t : ℝ), Real.exp (Real.toNNReal τ : ℝ) = Real.exp (t : ℝ) - 1
    rw [hcongr, integral_exp, Real.exp_zero, zero_add]
  have hF_zero : ∀ t : ℝ≥0, (F qzero : BieleckiMap 1 ℝ) t = 0 := fun t ↦ by
    rw [hF qzero t, bieleckiPicardRaw_apply]; simp [qzero]
  have hdist_F : dist (F qexp) (F qzero) ≤ (K : ℝ) * dist qexp qzero :=
    hK.dist_le_mul qexp qzero
  have hdist_RHS : dist qexp qzero = 1 := by
    rw [Subtype.dist_eq, dist_eq_norm]; simpa [qzero] using hnorm_exp
  have hdist_LHS : ∀ t : ℝ≥0, 1 - Real.exp (-(t : ℝ)) ≤ dist (F qexp) (F qzero) := fun t ↦ by
    have hle := BieleckiMap.exp_neg_mul_norm_le
      ((F qexp : BieleckiMap 1 ℝ) - (F qzero : BieleckiMap 1 ℝ)) t
    have hnn : 0 ≤ Real.exp (t : ℝ) - 1 := sub_nonneg.2 (Real.one_le_exp t.coe_nonneg)
    have hLHS :
        Real.exp (-(1 : ℝ) * (t : ℝ)) *
            ‖((F qexp : BieleckiMap 1 ℝ) - (F qzero : BieleckiMap 1 ℝ)) t‖ =
          1 - Real.exp (-(t : ℝ)) := by
      rw [BieleckiMap.sub_apply, hF_exp t, hF_zero t, sub_zero, Real.norm_of_nonneg hnn]
      have hexp : Real.exp (-(1 : ℝ) * (t : ℝ)) * Real.exp (t : ℝ) = 1 := by
        rw [← Real.exp_add]; simp
      calc
        Real.exp (-(1 : ℝ) * (t : ℝ)) * (Real.exp (t : ℝ) - 1)
            = Real.exp (-(1 : ℝ) * (t : ℝ)) * Real.exp (t : ℝ) -
                Real.exp (-(1 : ℝ) * (t : ℝ)) * 1 := mul_sub _ _ _
        _ = 1 - Real.exp (-(t : ℝ)) := by rw [hexp, mul_one, neg_one_mul]
    rw [hLHS] at hle
    simpa [Subtype.dist_eq, dist_eq_norm] using hle
  have hK_ge_one : 1 ≤ (K : ℝ) := by
    by_contra hlt; push Not at hlt
    have hpos : 0 < 1 - (K : ℝ) := sub_pos.2 hlt
    let t : ℝ≥0 := ⟨max 0 (Real.log (2 / (1 - (K : ℝ)))), le_max_left _ _⟩
    have hexp_le : Real.exp (-(t : ℝ)) ≤ (1 - (K : ℝ)) / 2 := by
      have harg : Real.log ((1 - (K : ℝ)) / 2) = -Real.log (2 / (1 - (K : ℝ))) := by
        rw [← inv_div, Real.log_inv]
      calc
        Real.exp (-(t : ℝ)) ≤ Real.exp (-Real.log (2 / (1 - (K : ℝ)))) :=
          Real.exp_le_exp.2 (neg_le_neg (le_max_right _ _))
        _ = Real.exp (Real.log ((1 - (K : ℝ)) / 2)) := by rw [harg]
        _ = (1 - (K : ℝ)) / 2 := Real.exp_log (by positivity)
    have hbad := hdist_LHS t
    rw [hdist_RHS, mul_one] at hdist_F; linarith
  exact (NNReal.coe_lt_one.2 hK.1).not_ge hK_ge_one

/-- **Negative weight witness (sharpness of `0 < γ`)**: for `γ = 0` and `k = 1`, `l t = (t : ℝ)`
satisfies `l 0 = 0` and `|l t - l t'| ≤ 1 * |t - t'|`, yet `t ↦ exp (-0 * t) * ‖l t‖` is
unbounded on `ℝ≥0`. -/
theorem not_bdd_weighted_zero_id :
    ((0 : ℝ≥0) : ℝ) = 0 ∧
      (∀ t t' : ℝ≥0, |(t : ℝ) - (t' : ℝ)| ≤ 1 * |(t : ℝ) - (t' : ℝ)|) ∧
      ¬ ∃ C : ℝ, ∀ t : ℝ≥0, Real.exp (-(0 : ℝ) * (t : ℝ)) * ‖(t : ℝ)‖ ≤ C := by
  refine ⟨rfl, fun _ _ ↦ by rw [one_mul], ?_⟩
  rintro ⟨C, hC⟩
  let t : ℝ≥0 := ⟨max C 0 + 1, by positivity⟩
  have ht := hC t
  simp only [neg_zero, zero_mul, Real.exp_zero, one_mul, Real.norm_of_nonneg t.coe_nonneg] at ht
  have hlt : max C 0 + 1 ≤ C := ht
  linarith [le_max_left C 0]

/-- **Negative Lipschitz-constant witness**: for `k < 0`, `MeasureTheory.bieleckiLipZeroSet γ k`
is empty. -/
theorem bieleckiLipZeroSet_eq_empty_of_neg {γ k : ℝ} (hk : k < 0) :
    bieleckiLipZeroSet γ k = ∅ := by
  ext l
  simp only [mem_bieleckiLipZeroSet_iff, mem_empty_iff_false, iff_false]
  intro ⟨_, hlip⟩
  have h1 := hlip 1 0
  simp only [NNReal.coe_one, NNReal.coe_zero, sub_zero, abs_one, mul_one] at h1
  linarith [abs_nonneg (l 1 - l 0)]

end Witnesses

end MeasureTheory
