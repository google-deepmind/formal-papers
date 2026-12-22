module

public import PaperLib.Analysis.Fourier.IdempotentMeasure.Basic
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.Analysis.RCLike.ContinuousMap
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.Instances.ZMod

import TauCeti.Topology.ContinuousMap.Compact

/-!
# Complex Radon Measure Convolution and Weak-$^*$ Character Convergence

This module develops convolution of finite complex Radon functionals `StrongDual ℂ C(G, ℂ)` on a
compact Hausdorff additive abelian group `G`, together with Banach--Alaoglu weak-$^*$ convergence
from pointwise convergence of additive Fourier--Stieltjes transforms:

1. **Continuous translation & additive characters**: `MeasureTheory.addTranslateFun`,
   `MeasureTheory.subTranslateFun`, and `MeasureTheory.addCharContinuousMap` relating
   `MeasureTheory.addFourierStieltjes` to evaluation on conjugated continuous characters.
2. **Measure and function convolution**: measure convolution `MeasureTheory.radonConv` (Banach
   algebra submultiplicativity, Fourier--Stieltjes multiplicativity, commutativity, associativity,
   identity `ContinuousMap.evalCLM ℂ (0 : G)`, and convolution powers `MeasureTheory.radonConvPow`),
   and function--measure convolution `MeasureTheory.radonConvFun` with Young's $L^\infty$ inequality
   and character eigenfunction identity.
3. **Banach--Alaoglu weak-$^*$ convergence from character convergence**:
   `MeasureTheory.eq_of_addFourierStieltjes_eq`,
   `MeasureTheory.exists_weakStar_limit_of_tendsto_char`, and probability-measure preservation
   `MeasureTheory.weakStar_limit_prob_props` (including `IsProbabilityMeasure` on
   `ComplexRadon.totalVariationMeasure`).
4. **Non-vacuity witness**: explicit verification of `radonConv`, `radonConvPow`, and
   `radonConvFun` on `ZMod 2`.

## Main declarations

* `MeasureTheory.addTranslateFun`, `MeasureTheory.subTranslateFun`,
  `MeasureTheory.addCharContinuousMap`, `MeasureTheory.addFourierStieltjes_eq_apply_conj`
* `MeasureTheory.radonConv`, `MeasureTheory.radonConvPow`, `MeasureTheory.radonConvFun`
* `MeasureTheory.eq_of_addFourierStieltjes_eq`,
  `MeasureTheory.exists_weakStar_limit_of_tendsto_char`,
  `MeasureTheory.weakStar_limit_prob_props`
* `MeasureTheory.radonConv_radonConvFun_witness_zmodTwo`

## References

* Anna Kazakova, *Sidon-type inequalities for $p$-adic analogues of Rademacher chaos*,
  arXiv:2604.27181 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology

namespace MeasureTheory

/-! ### 1. Continuous Translation Helpers and Additive Characters -/

section Translation

variable {G : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]

/-- Left additive translation of a continuous function `f : C(G, ℂ)` by `x : G`:
`y ↦ f (x + y)`. -/
@[expose] def addTranslateFun (f : C(G, ℂ)) (x : G) : C(G, ℂ) where
  toFun y := f (x + y)
  continuous_toFun := f.continuous.comp (continuous_const.add continuous_id)

theorem addTranslateFun_def (f : C(G, ℂ)) (x : G) :
    addTranslateFun f x =
      ⟨fun y ↦ f (x + y), f.continuous.comp (continuous_const.add continuous_id)⟩ :=
  rfl

@[simp, grind =]
theorem addTranslateFun_apply (f : C(G, ℂ)) (x y : G) : addTranslateFun f x y = f (x + y) :=
  rfl

@[simp]
theorem addTranslateFun_zero_shift (f : C(G, ℂ)) : addTranslateFun f 0 = f := by
  ext y; simp

@[simp]
theorem addTranslateFun_add (f g : C(G, ℂ)) (x : G) :
    addTranslateFun (f + g) x = addTranslateFun f x + addTranslateFun g x := by
  ext y; simp

@[simp]
theorem addTranslateFun_smul (c : ℂ) (f : C(G, ℂ)) (x : G) :
    addTranslateFun (c • f) x = c • addTranslateFun f x := by
  ext y; simp

/-- Continuity of `x ↦ addTranslateFun f x` from `G` to `C(G, ℂ)`. -/
theorem continuous_addTranslateFun (f : C(G, ℂ)) : Continuous (addTranslateFun f) :=
  ContinuousMap.continuous_of_continuous_uncurry _ (f.continuous.comp continuous_add)

/-- Difference-shifted translate of `f : C(G, ℂ)` at `x : G`: `y ↦ f (x - y)`. -/
@[expose] def subTranslateFun (f : C(G, ℂ)) (x : G) : C(G, ℂ) where
  toFun y := f (x - y)
  continuous_toFun := f.continuous.comp (continuous_const.sub continuous_id)

theorem subTranslateFun_def (f : C(G, ℂ)) (x : G) :
    subTranslateFun f x =
      ⟨fun y ↦ f (x - y), f.continuous.comp (continuous_const.sub continuous_id)⟩ :=
  rfl

@[simp, grind =]
theorem subTranslateFun_apply (f : C(G, ℂ)) (x y : G) : subTranslateFun f x y = f (x - y) :=
  rfl

@[simp]
theorem subTranslateFun_add (f g : C(G, ℂ)) (x : G) :
    subTranslateFun (f + g) x = subTranslateFun f x + subTranslateFun g x := by
  ext y; simp

@[simp]
theorem subTranslateFun_smul (c : ℂ) (f : C(G, ℂ)) (x : G) :
    subTranslateFun (c • f) x = c • subTranslateFun f x := by
  ext y; simp

theorem subTranslateFun_sum {ι : Type*} (s : Finset ι) (f : ι → C(G, ℂ)) (x : G) :
    subTranslateFun (∑ i ∈ s, f i) x = ∑ i ∈ s, subTranslateFun (f i) x := by
  ext y; simp

/-- Continuity of `x ↦ subTranslateFun f x` from `G` to `C(G, ℂ)`. -/
theorem continuous_subTranslateFun (f : C(G, ℂ)) : Continuous (subTranslateFun f) :=
  ContinuousMap.continuous_of_continuous_uncurry _ (f.continuous.comp continuous_sub)

section Compact

variable [CompactSpace G]

/-- Translation does not increase the supremum norm: `‖addTranslateFun f x‖ ≤ ‖f‖`. -/
theorem norm_addTranslateFun_le (f : C(G, ℂ)) (x : G) : ‖addTranslateFun f x‖ ≤ ‖f‖ :=
  (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun y ↦ f.norm_coe_le_norm (x + y)

/-- Difference translation does not increase the supremum norm: `‖subTranslateFun f x‖ ≤ ‖f‖`. -/
theorem norm_subTranslateFun_le (f : C(G, ℂ)) (x : G) : ‖subTranslateFun f x‖ ≤ ‖f‖ :=
  (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun y ↦ f.norm_coe_le_norm (x - y)

end Compact

end Translation

section AdditiveCharacter

variable {G : Type*} [AddCommGroup G] [TopologicalSpace G]

/-- View an additive character `γ : Additive (PontryaginDual (Multiplicative G))` as a
continuous map `G → ℂ`. -/
@[expose] def addCharContinuousMap
    (γ : Additive (PontryaginDual (Multiplicative G))) : C(G, ℂ) where
  toFun x := ((Additive.toMul γ (Multiplicative.ofAdd x) : Circle) : ℂ)
  continuous_toFun :=
    continuous_subtypeVal.comp (ContinuousMapClass.map_continuous (Additive.toMul γ))

theorem addCharContinuousMap_def (γ : Additive (PontryaginDual (Multiplicative G))) :
    addCharContinuousMap γ =
      ⟨fun x ↦ ((Additive.toMul γ (Multiplicative.ofAdd x) : Circle) : ℂ),
        continuous_subtypeVal.comp (ContinuousMapClass.map_continuous (Additive.toMul γ))⟩ :=
  rfl

@[simp, grind =]
theorem addCharContinuousMap_apply (γ : Additive (PontryaginDual (Multiplicative G))) (x : G) :
    addCharContinuousMap γ x = ((Additive.toMul γ (Multiplicative.ofAdd x) : Circle) : ℂ) :=
  rfl

/-- Every additive continuous character takes values of unit modulus. -/
theorem norm_addCharContinuousMap_apply (γ : Additive (PontryaginDual (Multiplicative G)))
    (x : G) : ‖addCharContinuousMap γ x‖ = 1 := by
  simp

theorem addCharContinuousMap_zero_eval (γ : Additive (PontryaginDual (Multiplicative G))) :
    addCharContinuousMap γ 0 = 1 := by
  simp [addCharContinuousMap_apply]

theorem addCharContinuousMap_add_eval (γ : Additive (PontryaginDual (Multiplicative G)))
    (x y : G) :
    addCharContinuousMap γ (x + y) =
      addCharContinuousMap γ x * addCharContinuousMap γ y := by
  simp [addCharContinuousMap_apply, Circle.coe_mul]

theorem addCharContinuousMap_sub_eval (γ : Additive (PontryaginDual (Multiplicative G)))
    (x y : G) :
    addCharContinuousMap γ (x - y) =
      addCharContinuousMap γ x * star (addCharContinuousMap γ y) := by
  rw [addCharContinuousMap_apply, addCharContinuousMap_apply, addCharContinuousMap_apply,
    sub_eq_add_neg, ofAdd_add, ofAdd_neg, map_mul, map_inv, Circle.coe_mul,
    Circle.coe_inv_eq_conj]
  rfl

/-- Express `addFourierStieltjes μ γ` as evaluation of `μ` at the conjugate character
`x ↦ star (addCharContinuousMap γ x)`. -/
theorem addFourierStieltjes_eq_apply_conj (μ : StrongDual ℂ C(G, ℂ))
    (γ : Additive (PontryaginDual (Multiplicative G))) :
    addFourierStieltjes μ γ =
      μ ⟨fun x ↦ star (addCharContinuousMap γ x), (addCharContinuousMap γ).continuous.star⟩ := by
  rw [addFourierStieltjes_apply]
  congr 1

end AdditiveCharacter

/-! ### 2. Measure and Function Convolutions -/

section EvalCLMChar

variable {G : Type*} [AddCommGroup G] [TopologicalSpace G]

/-- The Fourier--Stieltjes transform of `ContinuousMap.evalCLM ℂ (0 : G)` equals `1` on every
character. -/
theorem addFourierStieltjes_evalCLM_zero
    (γ : Additive (PontryaginDual (Multiplicative G))) :
    addFourierStieltjes (ContinuousMap.evalCLM ℂ (0 : G)) γ = 1 := by
  rw [addFourierStieltjes_eq_apply_conj, ContinuousMap.evalCLM_apply]
  simp

end EvalCLMChar

section RadonConv

variable {G : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]

section CompactConv

variable [CompactSpace G]

/-- Convolution `μ * ν` of two complex Radon functionals on a compact additive abelian group `G`:
`(μ * ν)(f) = μ(x ↦ ν(y ↦ f (x + y)))`. -/
@[expose] def radonConv (μ ν : StrongDual ℂ C(G, ℂ)) : StrongDual ℂ C(G, ℂ) :=
  LinearMap.mkContinuous
    { toFun f :=
        μ ⟨fun x ↦ ν (addTranslateFun f x), ν.continuous.comp (continuous_addTranslateFun f)⟩
      map_add' f g := by
        have hslice :
            (⟨fun x ↦ ν (addTranslateFun (f + g) x),
                ν.continuous.comp (continuous_addTranslateFun (f + g))⟩ : C(G, ℂ)) =
              ⟨fun x ↦ ν (addTranslateFun f x),
                ν.continuous.comp (continuous_addTranslateFun f)⟩ +
                ⟨fun x ↦ ν (addTranslateFun g x),
                  ν.continuous.comp (continuous_addTranslateFun g)⟩ := by
          ext x; simp [map_add]
        rw [hslice, map_add]
      map_smul' c f := by
        have hslice :
            (⟨fun x ↦ ν (addTranslateFun (c • f) x),
                ν.continuous.comp (continuous_addTranslateFun (c • f))⟩ : C(G, ℂ)) =
              c • ⟨fun x ↦ ν (addTranslateFun f x),
                ν.continuous.comp (continuous_addTranslateFun f)⟩ := by
          ext x; simp [map_smul]
        rw [hslice, map_smul, RingHom.id_apply] }
    (‖μ‖ * ‖ν‖) fun f ↦ by
      let slice : C(G, ℂ) :=
        ⟨fun x ↦ ν (addTranslateFun f x), ν.continuous.comp (continuous_addTranslateFun f)⟩
      have hslice_norm : ‖slice‖ ≤ ‖ν‖ * ‖f‖ :=
        (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr fun x ↦
          (ν.le_opNorm _).trans
            (mul_le_mul_of_nonneg_left (norm_addTranslateFun_le f x) (norm_nonneg _))
      calc ‖μ slice‖ ≤ ‖μ‖ * ‖slice‖ := μ.le_opNorm _
        _ ≤ ‖μ‖ * (‖ν‖ * ‖f‖) := mul_le_mul_of_nonneg_left hslice_norm (norm_nonneg _)
        _ = (‖μ‖ * ‖ν‖) * ‖f‖ := by ring

@[simp, grind =]
theorem radonConv_apply (μ ν : StrongDual ℂ C(G, ℂ)) (f : C(G, ℂ)) :
    radonConv μ ν f =
      μ ⟨fun x ↦ ν (addTranslateFun f x), ν.continuous.comp (continuous_addTranslateFun f)⟩ :=
  rfl

/-- Submultiplicativity of the operator norm under Radon convolution: `‖μ * ν‖ ≤ ‖μ‖ * ‖ν‖`. -/
theorem norm_radonConv_le (μ ν : StrongDual ℂ C(G, ℂ)) : ‖radonConv μ ν‖ ≤ ‖μ‖ * ‖ν‖ :=
  LinearMap.mkContinuous_norm_le _ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) _

/-- Fourier--Stieltjes multiplicativity of Radon convolution:
`addFourierStieltjes (μ * ν) γ = addFourierStieltjes μ γ * addFourierStieltjes ν γ`. -/
theorem addFourierStieltjes_radonConv (μ ν : StrongDual ℂ C(G, ℂ))
    (γ : Additive (PontryaginDual (Multiplicative G))) :
    addFourierStieltjes (radonConv μ ν) γ =
      addFourierStieltjes μ γ * addFourierStieltjes ν γ := by
  rw [addFourierStieltjes_eq_apply_conj, radonConv_apply]
  let χstar : C(G, ℂ) :=
    ⟨fun z ↦ star (addCharContinuousMap γ z), (addCharContinuousMap γ).continuous.star⟩
  have htr (x : G) : addTranslateFun χstar x = star (addCharContinuousMap γ x) • χstar := by
    ext y
    simp only [addTranslateFun_apply, smul_apply, smul_eq_mul, χstar,
      ContinuousMap.coe_mk]
    rw [addCharContinuousMap_add_eval, star_mul, mul_comm]
  have hslice :
      (⟨fun x ↦ ν (addTranslateFun χstar x),
          ν.continuous.comp (continuous_addTranslateFun χstar)⟩ : C(G, ℂ)) =
        ν χstar • χstar := by
    ext x
    dsimp only [ContinuousMap.coe_mk, smul_apply, smul_eq_mul]
    rw [htr x, map_smul, smul_eq_mul, mul_comm]
    rfl
  rw [hslice, map_smul, smul_eq_mul, mul_comm,
    addFourierStieltjes_eq_apply_conj μ γ, addFourierStieltjes_eq_apply_conj ν γ]

/-- Right unit identity for Radon convolution: `μ * δ_0 = μ`. -/
@[simp]
theorem radonConv_evalCLM_zero (μ : StrongDual ℂ C(G, ℂ)) :
    radonConv μ (ContinuousMap.evalCLM ℂ (0 : G)) = μ := by
  ext f
  rw [radonConv_apply]
  have heq :
      (⟨fun x ↦ ContinuousMap.evalCLM ℂ (0 : G) (addTranslateFun f x),
          (ContinuousMap.evalCLM ℂ (0 : G)).continuous.comp (continuous_addTranslateFun f)⟩ :
          C(G, ℂ)) =
        f := by
    ext x; simp
  rw [heq]

/-- Left unit identity for Radon convolution: `δ_0 * ν = ν`. -/
@[simp]
theorem evalCLM_zero_radonConv (ν : StrongDual ℂ C(G, ℂ)) :
    radonConv (ContinuousMap.evalCLM ℂ (0 : G)) ν = ν := by
  ext f
  simp [radonConv_apply]

@[simp]
theorem radonConv_evalCLM (a b : G) :
    radonConv (ContinuousMap.evalCLM ℂ a) (ContinuousMap.evalCLM ℂ b) =
      ContinuousMap.evalCLM ℂ (a + b) := by
  ext f
  simp [radonConv_apply]

@[simp]
theorem radonConv_add_left (μ₁ μ₂ ν : StrongDual ℂ C(G, ℂ)) :
    radonConv (μ₁ + μ₂) ν = radonConv μ₁ ν + radonConv μ₂ ν := by
  ext f; simp [radonConv_apply]

@[simp]
theorem radonConv_add_right (μ ν₁ ν₂ : StrongDual ℂ C(G, ℂ)) :
    radonConv μ (ν₁ + ν₂) = radonConv μ ν₁ + radonConv μ ν₂ := by
  ext f
  simp only [radonConv_apply, add_apply]
  have h :
      (⟨fun x ↦ ν₁ (addTranslateFun f x) + ν₂ (addTranslateFun f x),
          (ν₁ + ν₂).continuous.comp (continuous_addTranslateFun f)⟩ : C(G, ℂ)) =
        ⟨fun x ↦ ν₁ (addTranslateFun f x), ν₁.continuous.comp (continuous_addTranslateFun f)⟩ +
          ⟨fun x ↦ ν₂ (addTranslateFun f x), ν₂.continuous.comp (continuous_addTranslateFun f)⟩ :=
    rfl
  rw [h, map_add]

@[simp]
theorem radonConv_smul_left (c : ℂ) (μ ν : StrongDual ℂ C(G, ℂ)) :
    radonConv (c • μ) ν = c • radonConv μ ν := by
  ext f; simp [radonConv_apply]

@[simp]
theorem radonConv_smul_right (c : ℂ) (μ ν : StrongDual ℂ C(G, ℂ)) :
    radonConv μ (c • ν) = c • radonConv μ ν := by
  ext f
  simp only [radonConv_apply, smul_apply]
  have h :
      (⟨fun x ↦ c • ν (addTranslateFun f x),
          (c • ν).continuous.comp (continuous_addTranslateFun f)⟩ : C(G, ℂ)) =
        c • ⟨fun x ↦ ν (addTranslateFun f x),
          ν.continuous.comp (continuous_addTranslateFun f)⟩ :=
    rfl
  rw [h, map_smul]

section HausdorffAlgebra

variable [T2Space G]

/-- **Fourier--Stieltjes uniqueness**: a functional `μ : StrongDual ℂ C(G, ℂ)` on a compact
Hausdorff additive abelian group `G` is uniquely determined by `addFourierStieltjes μ`. -/
theorem eq_of_addFourierStieltjes_eq {μ ν : StrongDual ℂ C(G, ℂ)}
    (h : ∀ γ : Additive (PontryaginDual (Multiplicative G)),
      addFourierStieltjes μ γ = addFourierStieltjes ν γ) :
    μ = ν := by
  have : T2Space (Multiplicative G) := ‹T2Space G›
  have heq : strongDualToMultiplicative μ = strongDualToMultiplicative ν :=
    eq_of_fourierStieltjes_eq fun χ ↦ by
      simpa [addFourierStieltjes_def] using h (Additive.ofMul χ)
  ext f
  have hf := DFunLike.congr_fun heq
    ⟨fun x ↦ f (Multiplicative.toAdd x), f.continuous⟩
  rw [strongDualToMultiplicative_apply, strongDualToMultiplicative_apply] at hf
  exact hf

/-- Commutativity of Radon measure convolution on compact Hausdorff additive abelian groups. -/
theorem radonConv_comm (μ ν : StrongDual ℂ C(G, ℂ)) : radonConv μ ν = radonConv ν μ := by
  refine eq_of_addFourierStieltjes_eq fun γ ↦ ?_
  rw [addFourierStieltjes_radonConv, addFourierStieltjes_radonConv, mul_comm]

/-- Associativity of Radon measure convolution on compact Hausdorff additive abelian groups. -/
theorem radonConv_assoc (μ ν σ : StrongDual ℂ C(G, ℂ)) :
    radonConv (radonConv μ ν) σ = radonConv μ (radonConv ν σ) := by
  refine eq_of_addFourierStieltjes_eq fun γ ↦ ?_
  simp_rw [addFourierStieltjes_radonConv, mul_assoc]

end HausdorffAlgebra

/-- The `m`-fold convolution power `μ^{*m}` in `StrongDual ℂ C(G, ℂ)`, with `μ^{*0} = δ_0`. -/
@[expose] def radonConvPow (μ : StrongDual ℂ C(G, ℂ)) : ℕ → StrongDual ℂ C(G, ℂ)
  | 0 => ContinuousMap.evalCLM ℂ (0 : G)
  | m + 1 => radonConv μ (radonConvPow μ m)

@[simp]
theorem radonConvPow_zero (μ : StrongDual ℂ C(G, ℂ)) :
    radonConvPow μ 0 = ContinuousMap.evalCLM ℂ (0 : G) :=
  rfl

@[simp]
theorem radonConvPow_succ (μ : StrongDual ℂ C(G, ℂ)) (m : ℕ) :
    radonConvPow μ (m + 1) = radonConv μ (radonConvPow μ m) :=
  rfl

/-- Norm bound for convolution powers: `‖μ^{*m}‖ ≤ ‖μ‖ ^ m`. -/
theorem norm_radonConvPow_le (μ : StrongDual ℂ C(G, ℂ)) (m : ℕ) :
    ‖radonConvPow μ m‖ ≤ ‖μ‖ ^ m := by
  induction m with
  | zero => rw [radonConvPow_zero, ContinuousMap.norm_evalCLM, pow_zero]
  | succ m ih =>
    rw [radonConvPow_succ, pow_succ']
    exact (norm_radonConv_le μ (radonConvPow μ m)).trans
      (mul_le_mul_of_nonneg_left ih (norm_nonneg _))

/-- Fourier--Stieltjes power formula:
`addFourierStieltjes (μ^{*m}) γ = (addFourierStieltjes μ γ) ^ m`. -/
theorem addFourierStieltjes_radonConvPow (μ : StrongDual ℂ C(G, ℂ)) (m : ℕ)
    (γ : Additive (PontryaginDual (Multiplicative G))) :
    addFourierStieltjes (radonConvPow μ m) γ = (addFourierStieltjes μ γ) ^ m := by
  induction m with
  | zero => rw [radonConvPow_zero, addFourierStieltjes_evalCLM_zero, pow_zero]
  | succ m ih => rw [radonConvPow_succ, addFourierStieltjes_radonConv, ih, pow_succ']

end CompactConv

/-- Convolution of a continuous function `f : C(G, ℂ)` with a Radon functional `ν`:
`(f * ν)(x) = ν (y ↦ f (x - y))`. -/
@[expose] def radonConvFun (f : C(G, ℂ)) (ν : StrongDual ℂ C(G, ℂ)) : C(G, ℂ) where
  toFun x := ν (subTranslateFun f x)
  continuous_toFun := ν.continuous.comp (continuous_subTranslateFun f)

@[simp, grind =]
theorem radonConvFun_apply (f : C(G, ℂ)) (ν : StrongDual ℂ C(G, ℂ)) (x : G) :
    radonConvFun f ν x = ν (subTranslateFun f x) :=
  rfl

/-- **Young's $L^\infty$ inequality** for function--measure convolution:
`‖f * ν‖ ≤ ‖ν‖ * ‖f‖`. -/
theorem norm_radonConvFun_le [CompactSpace G] (f : C(G, ℂ)) (ν : StrongDual ℂ C(G, ℂ)) :
    ‖radonConvFun f ν‖ ≤ ‖ν‖ * ‖f‖ :=
  (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr fun x ↦
    (ν.le_opNorm _).trans (mul_le_mul_of_nonneg_left (norm_subTranslateFun_le f x) (norm_nonneg _))

@[simp]
theorem radonConvFun_add (f g : C(G, ℂ)) (ν : StrongDual ℂ C(G, ℂ)) :
    radonConvFun (f + g) ν = radonConvFun f ν + radonConvFun g ν := by
  ext x; simp

@[simp]
theorem radonConvFun_smul (c : ℂ) (f : C(G, ℂ)) (ν : StrongDual ℂ C(G, ℂ)) :
    radonConvFun (c • f) ν = c • radonConvFun f ν := by
  ext x; simp

theorem radonConvFun_sum {ι : Type*} (s : Finset ι) (f : ι → C(G, ℂ))
    (ν : StrongDual ℂ C(G, ℂ)) :
    radonConvFun (∑ i ∈ s, f i) ν = ∑ i ∈ s, radonConvFun (f i) ν := by
  ext x; simp [subTranslateFun_sum, map_sum]

/-- Continuous characters are eigenfunctions of convolution:
`(γ * ν)(x) = addFourierStieltjes ν γ * γ(x)`. -/
theorem radonConvFun_char (γ : Additive (PontryaginDual (Multiplicative G)))
    (ν : StrongDual ℂ C(G, ℂ)) (x : G) :
    radonConvFun (addCharContinuousMap γ) ν x =
      addFourierStieltjes ν γ * addCharContinuousMap γ x := by
  let χstar : C(G, ℂ) :=
    ⟨fun y ↦ star (addCharContinuousMap γ y), (addCharContinuousMap γ).continuous.star⟩
  have hsub : subTranslateFun (addCharContinuousMap γ) x = addCharContinuousMap γ x • χstar := by
    ext y
    simp only [subTranslateFun_apply, smul_apply, smul_eq_mul, χstar,
      ContinuousMap.coe_mk]
    exact addCharContinuousMap_sub_eval γ x y
  rw [radonConvFun_apply, hsub, map_smul, smul_eq_mul, mul_comm,
    addFourierStieltjes_eq_apply_conj]

end RadonConv

/-! ### 3. Banach--Alaoglu Weak-$^*$ Convergence from Character Convergence -/

section WeakStarConvergence

variable {G : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
  [CompactSpace G] [T2Space G]

/-- **Banach--Alaoglu weak-$^*$ convergence from character convergence**: a sequence `μs` in the
closed unit ball of `StrongDual ℂ C(G, ℂ)` whose Fourier--Stieltjes transforms converge pointwise
to `c` has a unique weak-$^*$ limit `μ` with `‖μ‖ ≤ 1` and `addFourierStieltjes μ = c`. -/
theorem exists_weakStar_limit_of_tendsto_char
    (μs : ℕ → StrongDual ℂ C(G, ℂ)) (hbound : ∀ n, ‖μs n‖ ≤ 1)
    (c : Additive (PontryaginDual (Multiplicative G)) → ℂ)
    (hchar : ∀ γ : Additive (PontryaginDual (Multiplicative G)),
      Tendsto (fun n ↦ addFourierStieltjes (μs n) γ) atTop (𝓝 (c γ))) :
    ∃! μ : StrongDual ℂ C(G, ℂ),
      ‖μ‖ ≤ 1 ∧
      (∀ f : C(G, ℂ), Tendsto (fun n ↦ μs n f) atTop (𝓝 (μ f))) ∧
      (∀ γ : Additive (PontryaginDual (Multiplicative G)), addFourierStieltjes μ γ = c γ) := by
  let K : Set (WeakDual ℂ C(G, ℂ)) :=
    WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℂ C(G, ℂ)) 1
  have hK_cpt : IsCompact K := WeakDual.isCompact_closedBall (0 : StrongDual ℂ C(G, ℂ)) 1
  let wμs : ℕ → WeakDual ℂ C(G, ℂ) := fun n ↦ StrongDual.toWeakDual (μs n)
  have hw_mem : ∀ n, wμs n ∈ K := fun n ↦ by
    simpa [K, wμs, Metric.mem_closedBall, dist_zero_right] using hbound n
  have hw_le : Filter.map wμs atTop ≤ 𝓟 K :=
    Filter.tendsto_principal.mpr (Filter.Eventually.of_forall hw_mem)
  obtain ⟨wμ, hwμ_mem, hwμ_cl⟩ := hK_cpt.exists_mapClusterPt hw_le
  have hcl_char : ∀ wν : WeakDual ℂ C(G, ℂ), MapClusterPt wν atTop wμs →
      ∀ γ : Additive (PontryaginDual (Multiplicative G)),
        addFourierStieltjes (WeakDual.toStrongDual wν) γ = c γ := by
    intro wν hwν γ
    let gγ : C(G, ℂ) :=
      ⟨fun x ↦ star (addCharContinuousMap γ x), (addCharContinuousMap γ).continuous.star⟩
    let ev : WeakDual ℂ C(G, ℂ) → ℂ := fun ψ ↦ ψ gγ
    have hev_cont : ContinuousAt ev wν := (WeakDual.continuous_eval continuous_id gγ).continuousAt
    have hcl_ev : MapClusterPt (ev wν) atTop (ev ∘ wμs) := hwν.continuousAt_comp hev_cont
    have htend_ev : Tendsto (ev ∘ wμs) atTop (𝓝 (c γ)) := by
      simpa [ev, wμs, gγ, Function.comp_def, addFourierStieltjes_eq_apply_conj] using hchar γ
    have hne : NeBot (𝓝 (ev wν) ⊓ 𝓝 (c γ)) := (hcl_ev.clusterPt.mono htend_ev).neBot
    simpa [ev, gγ, addFourierStieltjes_eq_apply_conj] using eq_of_nhds_neBot hne
  have hcl_uniq : ∀ wν ∈ K, MapClusterPt wν atTop wμs → wν = wμ := fun wν _ hwν ↦ by
    have hst : WeakDual.toStrongDual wν = WeakDual.toStrongDual wμ :=
      eq_of_addFourierStieltjes_eq fun γ ↦ (hcl_char wν hwν γ).trans (hcl_char wμ hwμ_cl γ).symm
    exact WeakDual.toStrongDual.injective hst
  have hw_tend : Tendsto wμs atTop (𝓝 wμ) :=
    hK_cpt.tendsto_nhds_of_unique_mapClusterPt (f := wμs)
      (Filter.Eventually.of_forall hw_mem) hcl_uniq
  let μ : StrongDual ℂ C(G, ℂ) := WeakDual.toStrongDual wμ
  have hμ_norm : ‖μ‖ ≤ 1 := by
    simpa [K, μ, Metric.mem_closedBall, dist_zero_right] using hwμ_mem
  have hμ_lim : ∀ f : C(G, ℂ), Tendsto (fun n ↦ μs n f) atTop (𝓝 (μ f)) := fun f ↦ by
    exact (WeakDual.continuous_eval continuous_id f).continuousAt.tendsto.comp hw_tend
  refine ⟨μ, ⟨hμ_norm, hμ_lim, hcl_char wμ hwμ_cl⟩, fun ν ⟨_, _, hν_char⟩ ↦ ?_⟩
  exact eq_of_addFourierStieltjes_eq fun γ ↦ (hν_char γ).trans (hcl_char wμ hwμ_cl γ).symm

end WeakStarConvergence

section ProbProps

section DensityNorm

variable {G : Type*} [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

/-- A density functional `ofDensity m ρ hρ` with nonnegative real unit-integral density has
operator norm `≤ 1`. -/
theorem norm_ofDensity_le_one_of_nonneg (m : Measure G)
    (ρ : G → ℂ) (hρ : Integrable ρ m)
    (hρ_nonneg : ∀ x, 0 ≤ (ρ x).re ∧ (ρ x).im = 0)
    (hρ_int : ∫ x, ρ x ∂m = 1) :
    ‖ComplexRadon.ofDensity m ρ hρ‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ ?_
  rw [ComplexRadon.ofDensity_apply, one_mul]
  have hint_prod : Integrable (fun x ↦ f x * ρ x) m :=
    hρ.bdd_mul f.continuous.aestronglyMeasurable (ae_of_all _ f.norm_coe_le_norm)
  have hre_norm : ∀ x, ‖ρ x‖ = (ρ x).re := fun x ↦ by
    have hρ_eq : ρ x = ((ρ x).re : ℂ) := Complex.ext rfl (hρ_nonneg x).2
    conv_lhs => rw [hρ_eq, Complex.norm_real, Real.norm_of_nonneg (hρ_nonneg x).1]
  have hint_norm_eq : ∫ x, ‖ρ x‖ ∂m = 1 := by
    have hre_int : ∫ x, (ρ x).re ∂m = (∫ x, ρ x ∂m).re :=
      Complex.reCLM.integral_comp_comm hρ
    calc ∫ x, ‖ρ x‖ ∂m = ∫ x, (ρ x).re ∂m := integral_congr_ae (ae_of_all _ hre_norm)
      _ = (∫ x, ρ x ∂m).re := hre_int
      _ = 1 := by rw [hρ_int, Complex.one_re]
  calc ‖∫ x, f x * ρ x ∂m‖ ≤ ∫ x, ‖f x * ρ x‖ ∂m := norm_integral_le_integral_norm _
    _ ≤ ∫ x, ‖f‖ * ‖ρ x‖ ∂m := by
      refine integral_mono hint_prod.norm (hρ.norm.const_mul ‖f‖) fun x ↦ ?_
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (f.norm_coe_le_norm x) (norm_nonneg _)
    _ = ‖f‖ * ∫ x, ‖ρ x‖ ∂m := integral_const_mul _ _
    _ = ‖f‖ := by rw [hint_norm_eq, mul_one]

end DensityNorm

section NonemptyAux

variable {G : Type*} [TopologicalSpace G]

private lemma nonempty_of_continuousMap_dual_one_eq_one
    {μ : StrongDual ℂ C(G, ℂ)} (hμ1 : μ 1 = 1) : Nonempty G := by
  by_contra hne
  rw [not_nonempty_iff] at hne
  have h10 : (1 : C(G, ℂ)) = 0 := Subsingleton.elim _ _
  rw [h10, map_zero] at hμ1
  exact zero_ne_one hμ1

end NonemptyAux

section CompactT2Prob

variable {G : Type*} [TopologicalSpace G] [CompactSpace G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G]

/-- If `μ : StrongDual ℂ C(G, ℂ)` satisfies `‖μ‖ ≤ 1` and `μ 1 = 1`, then `μ` is integration
against its total-variation probability measure `ComplexRadon.totalVariationMeasure μ`. -/
theorem apply_eq_integral_totalVariationMeasure_of_apply_one_eq_one
    {μ : StrongDual ℂ C(G, ℂ)} (hμ1 : μ 1 = 1) (hμ_norm : ‖μ‖ ≤ 1) (f : C(G, ℂ)) :
    μ f = ∫ x, f x ∂(ComplexRadon.totalVariationMeasure μ) := by
  set ν := ComplexRadon.totalVariationMeasure μ
  have : Nonempty G := nonempty_of_continuousMap_dual_one_eq_one hμ1
  have hnorm_ge : 1 ≤ ‖μ‖ := by
    simpa [hμ1] using μ.le_opNorm (1 : C(G, ℂ))
  have hnorm_eq : ‖μ‖ = 1 := le_antisymm hμ_norm hnorm_ge
  have hν_real : ν.real Set.univ = 1 := by
    rw [ComplexRadon.real_totalVariationMeasure_univ, hnorm_eq]
  have hphase_int : ∫ x, ComplexRadon.rnPhase μ x ∂ν = 1 := by
    have h := ComplexRadon.apply_eq_integral_rnPhase μ 1
    simpa [hμ1] using h.symm
  have hre_int : Integrable (fun x ↦ (ComplexRadon.rnPhase μ x).re) ν :=
    Complex.reCLM.integrable_comp (ComplexRadon.integrable_rnPhase μ)
  have hphase_re_int : ∫ x, (ComplexRadon.rnPhase μ x).re ∂ν = 1 := by
    have hcomm : ∫ x, (ComplexRadon.rnPhase μ x).re ∂ν =
        (∫ x, ComplexRadon.rnPhase μ x ∂ν).re :=
      Complex.reCLM.integral_comp_comm (ComplexRadon.integrable_rnPhase μ)
    rw [hcomm, hphase_int, Complex.one_re]
  have hdiff_int : ∫ x, (1 - (ComplexRadon.rnPhase μ x).re) ∂ν = 0 := by
    rw [integral_sub (integrable_const 1) hre_int, integral_const, smul_eq_mul, mul_one,
      hν_real, hphase_re_int, sub_self]
  have hdiff_nonneg : ∀ᵐ x ∂ν, 0 ≤ 1 - (ComplexRadon.rnPhase μ x).re :=
    (ComplexRadon.ae_norm_rnPhase_eq_one μ).mono fun x hx ↦ by
      have hle : (ComplexRadon.rnPhase μ x).re ≤ 1 :=
        (Complex.re_le_norm _).trans_eq hx
      linarith
  have hdiff_ae0 : ∀ᵐ x ∂ν, 1 - (ComplexRadon.rnPhase μ x).re = 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hdiff_nonneg
      ((integrable_const 1).sub hre_int)).mp hdiff_int
  have hphase_ae1 : ∀ᵐ x ∂ν, ComplexRadon.rnPhase μ x = 1 := by
    filter_upwards [ComplexRadon.ae_norm_rnPhase_eq_one μ, hdiff_ae0] with x hx_norm hx_re
    have hre1 : (ComplexRadon.rnPhase μ x).re = 1 := sub_eq_zero.mp hx_re |>.symm
    have hsq : (ComplexRadon.rnPhase μ x).re ^ 2 + (ComplexRadon.rnPhase μ x).im ^ 2 = 1 := by
      have hn := Complex.normSq_eq_norm_sq (ComplexRadon.rnPhase μ x)
      rwa [hx_norm, one_pow, Complex.normSq_apply, ← sq, ← sq] at hn
    have him0 : (ComplexRadon.rnPhase μ x).im = 0 := by nlinarith
    exact Complex.ext hre1 him0
  rw [ComplexRadon.apply_eq_integral_rnPhase μ f]
  refine integral_congr_ae ?_
  filter_upwards [hphase_ae1] with x hx
  rw [hx, mul_one]

/-- Positivity, normalization, unit norm, and representing probability measure properties for the
weak-$^*$ limit of normalized nonnegative real density functionals. -/
theorem weakStar_limit_prob_props
    (m : Measure G)
    (ρ : ℕ → G → ℂ) (hρ : ∀ n, Integrable (ρ n) m)
    (hρ_nonneg : ∀ n x, 0 ≤ (ρ n x).re ∧ (ρ n x).im = 0)
    (hρ_int : ∀ n, ∫ x, ρ n x ∂m = 1)
    {μs : ℕ → StrongDual ℂ C(G, ℂ)}
    (hμs : ∀ n, μs n = ComplexRadon.ofDensity m (ρ n) (hρ n))
    {μ : StrongDual ℂ C(G, ℂ)}
    (hμ_lim : ∀ f : C(G, ℂ), Tendsto (fun n ↦ μs n f) atTop (𝓝 (μ f))) :
    μ 1 = 1 ∧ ‖μ‖ = 1 ∧
      (∀ f : C(G, ℝ), 0 ≤ f →
        0 ≤ (μ (f.realToRCLike ℂ)).re ∧ (μ (f.realToRCLike ℂ)).im = 0) ∧
      IsProbabilityMeasure (ComplexRadon.totalVariationMeasure μ) := by
  have hμs_norm : ∀ n, ‖μs n‖ ≤ 1 := fun n ↦ by
    rw [hμs n]
    exact norm_ofDensity_le_one_of_nonneg m (ρ n) (hρ n) (hρ_nonneg n) (hρ_int n)
  have hμ_le : ‖μ‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ ?_
    rw [one_mul]
    exact le_of_tendsto (hμ_lim f).norm <|
      Filter.Eventually.of_forall fun n ↦
        (μs n).le_opNorm f |>.trans (mul_le_of_le_one_left (norm_nonneg f) (hμs_norm n))
  have hμs_one : ∀ n, μs n 1 = 1 := fun n ↦ by
    rw [hμs n, ComplexRadon.ofDensity_apply]
    simpa using hρ_int n
  have hμ_one : μ 1 = 1 := by
    have hconst : Tendsto (fun n ↦ μs n 1) atTop (𝓝 (1 : ℂ)) := by
      simp_rw [hμs_one]
      exact tendsto_const_nhds
    exact tendsto_nhds_unique (hμ_lim 1) hconst
  have : Nonempty G := nonempty_of_continuousMap_dual_one_eq_one hμ_one
  have hμ_norm : ‖μ‖ = 1 := by
    refine le_antisymm hμ_le ?_
    simpa [hμ_one] using μ.le_opNorm (1 : C(G, ℂ))
  have hpos : ∀ f : C(G, ℝ), 0 ≤ f →
      0 ≤ (μ (f.realToRCLike ℂ)).re ∧ (μ (f.realToRCLike ℂ)).im = 0 := by
    intro f hf
    have hn_val : ∀ n,
        μs n (f.realToRCLike ℂ) = ((∫ x, f x * (ρ n x).re ∂m : ℝ) : ℂ) := fun n ↦ by
      rw [hμs n, ComplexRadon.ofDensity_apply]
      have hfun : (fun x ↦ (f.realToRCLike ℂ) x * ρ n x) =
          fun x ↦ ((f x * (ρ n x).re : ℝ) : ℂ) := by
        ext x
        apply Complex.ext
        · simp [(hρ_nonneg n x).2]
        · simp [(hρ_nonneg n x).2]
      rw [hfun, integral_complex_ofReal]
    have hn_re_nn : ∀ n, 0 ≤ (μs n (f.realToRCLike ℂ)).re := fun n ↦ by
      rw [hn_val n, Complex.ofReal_re]
      exact integral_nonneg fun x ↦ mul_nonneg (hf x) (hρ_nonneg n x).1
    have hn_im_zero : ∀ n, (μs n (f.realToRCLike ℂ)).im = 0 := fun n ↦ by
      rw [hn_val n, Complex.ofReal_im]
    have hlim_re : Tendsto (fun n ↦ (μs n (f.realToRCLike ℂ)).re) atTop
        (𝓝 (μ (f.realToRCLike ℂ)).re) :=
      Complex.continuous_re.continuousAt.tendsto.comp (hμ_lim (f.realToRCLike ℂ))
    have hlim_im : Tendsto (fun n ↦ (μs n (f.realToRCLike ℂ)).im) atTop
        (𝓝 (μ (f.realToRCLike ℂ)).im) :=
      Complex.continuous_im.continuousAt.tendsto.comp (hμ_lim (f.realToRCLike ℂ))
    refine ⟨ge_of_tendsto hlim_re (Filter.Eventually.of_forall hn_re_nn), ?_⟩
    have hconst0 : Tendsto (fun n ↦ (μs n (f.realToRCLike ℂ)).im) atTop (𝓝 (0 : ℝ)) := by
      simp_rw [hn_im_zero]
      exact tendsto_const_nhds
    exact tendsto_nhds_unique hlim_im hconst0
  have hprob : IsProbabilityMeasure (ComplexRadon.totalVariationMeasure μ) := by
    refine ⟨?_⟩
    have hreal : (ComplexRadon.totalVariationMeasure μ).real Set.univ = 1 := by
      rw [ComplexRadon.real_totalVariationMeasure_univ, hμ_norm]
    rw [← ofReal_measureReal, hreal, ENNReal.ofReal_one]
  exact ⟨hμ_one, hμ_norm, hpos, hprob⟩

end CompactT2Prob

end ProbProps

/-! ### 4. Non-Vacuity Witness on `ZMod 2` -/

section Witness

/-- Positive non-vacuity witness on `ZMod 2` verifying `radonConv`, `radonConvPow`, and
`radonConvFun` on explicit non-Dirac probability functionals. -/
theorem radonConv_radonConvFun_witness_zmodTwo :
    let δ₀ : StrongDual ℂ C(ZMod 2, ℂ) := ContinuousMap.evalCLM ℂ (0 : ZMod 2)
    let δ₁ : StrongDual ℂ C(ZMod 2, ℂ) := ContinuousMap.evalCLM ℂ (1 : ZMod 2)
    let μ : StrongDual ℂ C(ZMod 2, ℂ) := ((2 : ℂ) / 3) • δ₀ + ((1 : ℂ) / 3) • δ₁
    let ν : StrongDual ℂ C(ZMod 2, ℂ) := ((3 : ℂ) / 4) • δ₀ + ((1 : ℂ) / 4) • δ₁
    let f : C(ZMod 2, ℂ) :=
      ⟨fun x ↦ if x = 0 then (4 : ℂ) else -1, continuous_of_discreteTopology⟩
    radonConv μ ν = ((7 : ℂ) / 12) • δ₀ + ((5 : ℂ) / 12) • δ₁ ∧
      radonConv μ ν f = (23 : ℂ) / 12 ∧
      radonConvFun f ν 0 = (11 : ℂ) / 4 ∧
      radonConvFun f ν 1 = (1 : ℂ) / 4 ∧
      radonConvPow μ 2 = ((5 : ℂ) / 9) • δ₀ + ((4 : ℂ) / 9) • δ₁ := by
  dsimp only
  have hconv :
      radonConv
          (((2 : ℂ) / 3) • ContinuousMap.evalCLM ℂ (0 : ZMod 2) +
            ((1 : ℂ) / 3) • ContinuousMap.evalCLM ℂ (1 : ZMod 2))
          (((3 : ℂ) / 4) • ContinuousMap.evalCLM ℂ (0 : ZMod 2) +
            ((1 : ℂ) / 4) • ContinuousMap.evalCLM ℂ (1 : ZMod 2)) =
        ((7 : ℂ) / 12) • ContinuousMap.evalCLM ℂ (0 : ZMod 2) +
          ((5 : ℂ) / 12) • ContinuousMap.evalCLM ℂ (1 : ZMod 2) := by
    ext g
    simp only [radonConv_add_left, radonConv_add_right, radonConv_smul_left, radonConv_smul_right,
      radonConv_evalCLM, add_apply, smul_apply, ContinuousMap.evalCLM_apply, smul_eq_mul]
    have h11 : ((1 : ZMod 2) + 1) = 0 := by decide
    simp only [zero_add, add_zero, h11]
    ring
  refine ⟨hconv, ?_, ?_, ?_, ?_⟩
  · rw [hconv]
    simp only [add_apply, smul_apply, ContinuousMap.evalCLM_apply, ContinuousMap.coe_mk,
      smul_eq_mul]
    have h10 : (1 : ZMod 2) ≠ 0 := by decide
    simp only [↓reduceIte, h10]
    norm_num
  · simp only [radonConvFun_apply, add_apply, smul_apply, ContinuousMap.evalCLM_apply,
      subTranslateFun_apply, ContinuousMap.coe_mk, smul_eq_mul, sub_zero, zero_sub]
    have hneg1 : (-(1 : ZMod 2)) ≠ 0 := by decide
    simp only [↓reduceIte, hneg1]
    norm_num
  · simp only [radonConvFun_apply, add_apply, smul_apply, ContinuousMap.evalCLM_apply,
      subTranslateFun_apply, ContinuousMap.coe_mk, smul_eq_mul, sub_zero, sub_self]
    have h10 : (1 : ZMod 2) ≠ 0 := by decide
    simp only [h10, ↓reduceIte]
    norm_num
  · rw [radonConvPow_succ, radonConvPow_succ, radonConvPow_zero, radonConv_evalCLM_zero]
    ext g
    simp only [radonConv_add_left, radonConv_add_right, radonConv_smul_left, radonConv_smul_right,
      radonConv_evalCLM, add_apply, smul_apply, ContinuousMap.evalCLM_apply, smul_eq_mul]
    have h11 : ((1 : ZMod 2) + 1) = 0 := by decide
    simp only [zero_add, add_zero, h11]
    ring

end Witness

end MeasureTheory
