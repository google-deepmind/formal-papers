/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import TauCeti.Analysis.Sobolev.LipschitzDomain.Basic
public import TauCeti.Analysis.Sobolev.Wkp.Zero

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension
import TauCeti.Analysis.Sobolev.LipschitzDomain.RellichKondrachov
import TauCeti.Analysis.Sobolev.Poincare.W1p0
import TauCeti.Analysis.Sobolev.W1p.MeasurePreserving
import TauCeti.Analysis.Sobolev.Wkp.Compactness
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Vector-Valued Sobolev Spaces, Symmetric Strain, and Compactness Foundations

Canonical vector-valued `L²`-based Sobolev spaces, arbitrary order-lowering embeddings, weak
differential operators (partial derivatives, Jacobian gradient, divergence, symmetric strain),
the isotropic Hooke--Lamé bilinear form, constant rigid-translation fields, the vector-valued
Dirichlet Poincaré inequality, higher-order Rellich--Kondrachov compactness on bounded Lipschitz
domains, and an equal-order non-compactness counterexample on `B(0, 1)`, all proved in Lean with
standard axioms
directly over `TauCeti.Wkp`, `TauCeti.W1p`, `TauCeti.W1p0`, and `TauCeti.Wkp0`.

## Main declarations

* Spaces & zero-mean `L²`: `TauCeti.PDE.SobolevHkVec`, `TauCeti.PDE.SobolevH1Vec`,
  `TauCeti.PDE.SobolevH10Vec`, `TauCeti.PDE.SobolevH0kVec`, `TauCeti.PDE.sobolevH10VecInclL`,
  `TauCeti.PDE.sobolevH1VecValueL`, `TauCeti.PDE.l2ZeroMeanSubmodule`.
* Order lowering (`k ≤ m`): `TauCeti.PDE.wkpCastLEL`, `TauCeti.PDE.sobolevHkVecCastLEL`,
  `TauCeti.PDE.wkp0CastLEL`, `TauCeti.PDE.sobolevH0kVecCastLEL`.
* Operators & elasticity: `TauCeti.PDE.w1pPartialDerivL`, `TauCeti.PDE.sobolevGradL`,
  `TauCeti.PDE.sobolevDivL`, `TauCeti.PDE.sobolevDivH10L`, `TauCeti.PDE.sobolevSymmStrainL`,
  `TauCeti.PDE.isotropicElasticBilin`, `TauCeti.PDE.isotropicElasticBilin_strain_coercive`.
* Constant fields & compactness: `TauCeti.PDE.constW1p`, `TauCeti.PDE.constW1pVec`,
  `TauCeti.PDE.poincare_sobolevH10Vec`,
  `TauCeti.PDE.isCompactOperator_wkpCastLEL_of_isLipschitzDomainWith`,
  `TauCeti.PDE.isCompactOperator_sobolevHkVecCastLEL_of_isLipschitzDomainWith`,
  `TauCeti.PDE.not_isCompactOperator_id_lp2_unitBall`.
-/

public section

noncomputable section

namespace TauCeti.PDE

open Bornology MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal

attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace

/-! ### Private `PiLp 2` and iterated-step helpers -/

section Helpers

section PiLpMap

variable {d : ℕ} {X Y : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
  [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]

private def piLpMapL (T : X →L[ℝ] Y) :
    PiLp 2 (fun _ : Fin d ↦ X) →L[ℝ] PiLp 2 (fun _ : Fin d ↦ Y) :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ WithLp.toLp 2 (fun i ↦ T (u i))
      map_add' := fun u v ↦ PiLp.ext fun i ↦ map_add T (u i) (v i)
      map_smul' := fun c u ↦ PiLp.ext fun i ↦ map_smul T c (u i) }
    ‖T‖ fun u ↦ le_of_sq_le_sq (by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ ↦
        (pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm (u i)) 2).trans_eq (mul_pow _ _ 2))
      (mul_nonneg (norm_nonneg T) (norm_nonneg u))

private theorem norm_piLpMapL_le_of_le (T : X →L[ℝ] Y) (hT : ∀ x, ‖T x‖ ≤ ‖x‖)
    (u : PiLp 2 (fun _ : Fin d ↦ X)) : ‖piLpMapL T u‖ ≤ ‖u‖ :=
  le_of_sq_le_sq (by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    exact Finset.sum_le_sum fun i _ ↦ by gcongr; exact hT (u i)) (norm_nonneg u)

private def piLpSingleL (i : Fin d) : Y →L[ℝ] PiLp 2 (fun _ : Fin d ↦ Y) :=
  LinearMap.mkContinuous
    { toFun := fun y ↦ WithLp.toLp 2 (fun j ↦ if j = i then y else 0)
      map_add' := fun y₁ y₂ ↦ PiLp.ext fun j ↦ by by_cases hj : j = i <;> simp [hj]
      map_smul' := fun c y ↦ PiLp.ext fun j ↦ by by_cases hj : j = i <;> simp [hj] }
    1 fun y ↦ by
      rw [one_mul]; refine le_of_sq_le_sq ?_ (norm_nonneg y)
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]; rw [PiLp.norm_sq_eq_of_L2]
      have hsum : (∑ j : Fin d, ‖if j = i then y else (0 : Y)‖ ^ 2) =
          ∑ j : Fin d, if j = i then ‖y‖ ^ 2 else 0 :=
        Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> simp
      rw [hsum, Finset.sum_ite_eq' Finset.univ i]; simp

end PiLpMap

private theorem isCompactOperator_piLpMapL {d : ℕ} {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {T : X →L[ℝ] Y} (hT : IsCompactOperator T) :
    IsCompactOperator (piLpMapL (d := d) T) := by
  have hsum : (piLpMapL (d := d) T : PiLp 2 (fun _ : Fin d ↦ X) →L[ℝ] PiLp 2 (fun _ : Fin d ↦ Y)) =
      ∑ i : Fin d, (piLpSingleL i).comp (T.comp (PiLp.proj 2 (fun _ : Fin d ↦ X) i)) := by
    refine ContinuousLinearMap.ext fun u ↦ PiLp.ext fun j ↦ ?_
    simp only [FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.comp_apply, PiLp.proj_apply]
    have hfun : ∀ s : Finset (Fin d),
        (∑ i ∈ s, piLpSingleL i (T (u i))) j = ∑ i ∈ s, if j = i then T (u i) else 0 := by
      intro s; classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => rw [Finset.sum_insert ha, PiLp.add_apply, ih, Finset.sum_insert ha]; rfl
    rw [hfun Finset.univ, Finset.sum_ite_eq Finset.univ j]; simp [piLpMapL]
  rw [hsum]
  have hmem : ∀ s : Finset (Fin d), IsCompactOperator (fun u : PiLp 2 (fun _ : Fin d ↦ X) ↦
      (∑ i ∈ s, (piLpSingleL i).comp (T.comp (PiLp.proj 2 (fun _ : Fin d ↦ X) i))) u) := by
    intro s; classical
    induction s using Finset.induction_on with
    | empty =>
      convert isCompactOperator_zero (M₁ := PiLp 2 (fun _ : Fin d ↦ X))
        (M₂ := PiLp 2 (fun _ : Fin d ↦ Y)) using 1; funext u; simp
    | insert a s ha ih =>
      have haK : IsCompactOperator (fun u : PiLp 2 (fun _ : Fin d ↦ X) ↦
          ((piLpSingleL a).comp (T.comp (PiLp.proj 2 (fun _ : Fin d ↦ X) a))) u) :=
        (hT.comp_clm (PiLp.proj 2 (fun _ : Fin d ↦ X) a)).clm_comp (piLpSingleL a)
      convert haK.add ih using 1; funext u; simp [Finset.sum_insert ha]
  exact hmem Finset.univ

private def realInnerBilinL {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H] :
    H →L[ℝ] H →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂
    { toFun := fun x ↦
        { toFun := fun y ↦ ⟪x, y⟫_ℝ
          map_add' := fun y₁ y₂ ↦ inner_add_right x y₁ y₂
          map_smul' := fun c y ↦ by simp [inner_smul_right] }
      map_add' := fun x₁ x₂ ↦ LinearMap.ext fun y ↦ inner_add_left x₁ x₂ y
      map_smul' := fun c x ↦ LinearMap.ext fun y ↦ by simp [inner_smul_left] }
    1 fun x y ↦ by simpa [one_mul] using abs_real_inner_le_norm x y

section IterStep

variable {F : ℕ → Type*} [∀ k, SeminormedAddCommGroup (F k)] [∀ k, NormedSpace ℝ (F k)]

private def castEqL {a b : ℕ} (h : a = b) : F a →L[ℝ] F b := h ▸ ContinuousLinearMap.id ℝ (F a)

private def iterStepL (step : ∀ k, F (k + 1) →L[ℝ] F k) {k : ℕ} :
    ∀ {m : ℕ}, k ≤ m → F m →L[ℝ] F k
  | 0, hkm => castEqL (Nat.le_zero.mp hkm).symm
  | m + 1, hkm =>
    if h : k = m + 1 then castEqL h.symm
    else (iterStepL step (Nat.le_of_lt_succ (lt_of_le_of_ne hkm h))).comp (step m)

private theorem iterStepL_refl (step : ∀ k, F (k + 1) →L[ℝ] F k) (k : ℕ) :
    iterStepL step (le_refl k) = ContinuousLinearMap.id ℝ (F k) := by
  cases k with
  | zero => rfl
  | succ _ => unfold iterStepL; simp [castEqL]

private theorem iterStepL_succ (step : ∀ k, F (k + 1) →L[ℝ] F k) {k m : ℕ} (hkm : k ≤ m) :
    iterStepL step (Nat.le_succ_of_le hkm) = (iterStepL step hkm).comp (step m) := by
  conv_lhs => unfold iterStepL
  rw [dite_eq_right_of_eq_false (eq_false (by omega))]

private theorem iterStepL_comp (step : ∀ k, F (k + 1) →L[ℝ] F k)
    {k l m : ℕ} (hkl : k ≤ l) (hlm : l ≤ m) :
    (iterStepL step hkl).comp (iterStepL step hlm) = iterStepL step (hkl.trans hlm) := by
  induction m with
  | zero =>
    obtain rfl := Nat.le_zero.mp hlm; obtain rfl := Nat.le_zero.mp hkl; simp [iterStepL_refl]
  | succ m ih =>
    by_cases h : l = m + 1
    · subst h; rw [iterStepL_refl, ContinuousLinearMap.comp_id]
    · have hlm' : l ≤ m := Nat.le_of_lt_succ (lt_of_le_of_ne hlm h)
      rw [iterStepL_succ step hlm', iterStepL_succ step (hkl.trans hlm'),
        ← ContinuousLinearMap.comp_assoc, ih hlm']

private theorem norm_iterStepL_le {step : ∀ k, F (k + 1) →L[ℝ] F k}
    (hstep : ∀ k u, ‖step k u‖ ≤ ‖u‖) {k m : ℕ} (hkm : k ≤ m) (u : F m) :
    ‖iterStepL step hkm u‖ ≤ ‖u‖ := by
  induction m with
  | zero => obtain rfl := Nat.le_zero.mp hkm; simp [iterStepL_refl]
  | succ m ih =>
    by_cases h : k = m + 1
    · subst h; simp [iterStepL_refl]
    · have hkm' : k ≤ m := Nat.le_of_lt_succ (lt_of_le_of_ne hkm h)
      rw [iterStepL_succ step hkm', ContinuousLinearMap.comp_apply]
      exact (ih hkm' _).trans (hstep m u)

end IterStep

end Helpers

/-! ### Section 1: Canonical Vector-Valued Sobolev Spaces and Zero-Mean `L²` -/

section VectorSpaces

variable {d : ℕ}

/-- Vector-valued Sobolev space `H^k(Ω; ℝ^d) = (W^{k,2}(Ω))^d` with Euclidean `ℓ²`-product norm. -/
abbrev SobolevHkVec (Ω : Opens (EuclideanSpace ℝ (Fin d))) (k : ℕ) :=
  PiLp 2 (fun _ : Fin d ↦ Wkp volume Ω 2 k)

/-- Vector-valued first-order Hilbert Sobolev space `H¹(Ω; ℝ^d) = (W^{1,2}(Ω))^d`. -/
abbrev SobolevH1Vec (Ω : Opens (EuclideanSpace ℝ (Fin d))) :=
  PiLp 2 (fun _ : Fin d ↦ W1p volume Ω 2)

/-- Vector-valued zero-boundary Hilbert Sobolev space `H¹₀(Ω; ℝ^d) = (W^{1,2}_0(Ω))^d`. -/
abbrev SobolevH10Vec (Ω : Opens (EuclideanSpace ℝ (Fin d))) :=
  PiLp 2 (fun _ : Fin d ↦ W1p0 volume Ω 2)

/-- Vector-valued zero-boundary Sobolev space `H^k₀(Ω; ℝ^d) = (W^{k,2}_0(Ω))^d`. -/
abbrev SobolevH0kVec (Ω : Opens (EuclideanSpace ℝ (Fin d))) (k : ℕ) :=
  PiLp 2 (fun _ : Fin d ↦ Wkp0 volume Ω 2 k)

variable {Ω : Opens (EuclideanSpace ℝ (Fin d))}

/-- The canonical isometric inclusion `H¹₀(Ω; ℝ^d) → H¹(Ω; ℝ^d)`. -/
def sobolevH10VecInclL : SobolevH10Vec Ω →L[ℝ] SobolevH1Vec Ω :=
  piLpMapL (w1p0Submodule volume Ω 2).toSubmodule.subtypeL

@[simp]
theorem sobolevH10VecInclL_apply (u : SobolevH10Vec Ω) (i : Fin d) :
    sobolevH10VecInclL u i = (u i : W1p volume Ω 2) := by rfl

/-- The inclusion `H¹₀(Ω; ℝ^d) → H¹(Ω; ℝ^d)` preserves the Hilbert inner product. -/
theorem inner_sobolevH10VecInclL (u v : SobolevH10Vec Ω) :
    ⟪sobolevH10VecInclL u, sobolevH10VecInclL v⟫_ℝ = ⟪u, v⟫_ℝ := by
  simp only [PiLp.inner_apply, sobolevH10VecInclL_apply]; rfl

/-- The inclusion `H¹₀(Ω; ℝ^d) → H¹(Ω; ℝ^d)` is an isometry. -/
theorem norm_sobolevH10VecInclL (u : SobolevH10Vec Ω) : ‖sobolevH10VecInclL u‖ = ‖u‖ := by
  have hsq : ‖sobolevH10VecInclL u‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]; exact Finset.sum_congr rfl fun _ _ ↦ rfl
  exact le_antisymm (le_of_sq_le_sq hsq.le (norm_nonneg u))
    (le_of_sq_le_sq hsq.ge (norm_nonneg (sobolevH10VecInclL u)))

/-- The continuous linear value projection `H¹(Ω; ℝ^d) → L²(Ω; ℝ^d)`. -/
def sobolevH1VecValueL :
    SobolevH1Vec Ω →L[ℝ]
      PiLp 2 (fun _ : Fin d ↦ Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :=
  piLpMapL W1p.value

@[simp]
theorem sobolevH1VecValueL_apply (u : SobolevH1Vec Ω) (i : Fin d) :
    sobolevH1VecValueL u i = W1p.value (u i) := by rfl

/-- The squared `L²` norm of `sobolevH1VecValueL u` is the sum of squared component value norms. -/
theorem norm_sobolevH1VecValueL_sq_eq (u : SobolevH1Vec Ω) :
    ‖sobolevH1VecValueL u‖ ^ 2 = ∑ i : Fin d, ‖W1p.value (u i)‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]; simp only [sobolevH1VecValueL_apply]

/-- The `L²` value norm of a vector Sobolev field is bounded by its `H¹` norm. -/
theorem norm_sobolevH1VecValueL_le (u : SobolevH1Vec Ω) : ‖sobolevH1VecValueL u‖ ≤ ‖u‖ :=
  le_of_sq_le_sq (by
    rw [norm_sobolevH1VecValueL_sq_eq, PiLp.norm_sq_eq_of_L2]
    exact Finset.sum_le_sum fun i _ ↦ by gcongr; exact W1p.norm_value_le (u i)) (norm_nonneg u)

/-- The subspace `L²₀(Ω)` of integrable `L²(Ω)` functions with vanishing integral over `Ω`.
Requiring integrability guards against the Bochner zero-default on infinite-measure domains; when
`volume Ω < ⊤`, integrability holds automatically
(`mem_l2ZeroMeanSubmodule_iff_of_measure_lt_top`). -/
def l2ZeroMeanSubmodule (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    Submodule ℝ (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) where
  carrier := {p | Integrable (p : EuclideanSpace ℝ (Fin d) → ℝ)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) ∧
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), (p : EuclideanSpace ℝ (Fin d) → ℝ) x = 0}
  add_mem' := fun {p q} ⟨hpI, hp0⟩ ⟨hqI, hq0⟩ ↦
    ⟨(hpI.add hqI).congr (Lp.coeFn_add p q).symm,
      (integral_congr_ae (Lp.coeFn_add p q)).trans <|
        (integral_add hpI hqI).trans (by rw [hp0, hq0, add_zero])⟩
  zero_mem' :=
    ⟨(integrable_zero _ _ _).congr
        (Lp.coeFn_zero ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))).symm,
      (integral_congr_ae (Lp.coeFn_zero ℝ 2 _)).trans (by simp)⟩
  smul_mem' := fun c {p} ⟨hpI, hp0⟩ ↦
    ⟨(hpI.smul c).congr (Lp.coeFn_smul c p).symm,
      (integral_congr_ae (Lp.coeFn_smul c p)).trans <|
        (integral_const_mul c _).trans (by rw [hp0, mul_zero])⟩

@[simp]
theorem mem_l2ZeroMeanSubmodule_iff
    (p : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    p ∈ l2ZeroMeanSubmodule Ω ↔
      Integrable (p : EuclideanSpace ℝ (Fin d) → ℝ)
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) ∧
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), (p : EuclideanSpace ℝ (Fin d) → ℝ) x = 0 := by
  rfl

/-- On a domain of finite measure, `p ∈ l2ZeroMeanSubmodule Ω` iff `∫ x in Ω, p x = 0`. -/
theorem mem_l2ZeroMeanSubmodule_iff_of_measure_lt_top
    (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤)
    (p : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    p ∈ l2ZeroMeanSubmodule Ω ↔
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), (p : EuclideanSpace ℝ (Fin d) → ℝ) x = 0 := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    ⟨by simpa using hfin⟩
  rw [mem_l2ZeroMeanSubmodule_iff]; exact and_iff_right ((Lp.memLp p).integrable one_le_two)

/-- On a domain of finite measure, `l2ZeroMeanSubmodule Ω` is a closed subspace of `L²(Ω)`. -/
theorem isClosed_l2ZeroMeanSubmodule
    (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤) :
    IsClosed (l2ZeroMeanSubmodule Ω :
      Set (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))) := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    ⟨by simpa using hfin⟩
  let oneLp := Lp.const 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) (1 : ℝ)
  have hinner : ∀ p : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))),
      ⟪oneLp, p⟫_ℝ =
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), (p : EuclideanSpace ℝ (Fin d) → ℝ) x := by
    intro p; rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_const 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) (1 : ℝ)] with x hx
    rw [hx]; simp [RCLike.inner_apply]
  have heq : (l2ZeroMeanSubmodule Ω :
      Set (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))) =
      (innerSL ℝ oneLp) ⁻¹' {0} := by
    ext p
    simp only [SetLike.mem_coe, mem_l2ZeroMeanSubmodule_iff_of_measure_lt_top hfin,
      Set.mem_preimage, Set.mem_singleton_iff, innerSL_apply_apply, hinner]
  rw [heq]; exact isClosed_singleton.preimage (innerSL ℝ oneLp).continuous

/-- On a domain of finite measure, `l2ZeroMeanSubmodule Ω` is a complete Hilbert subspace. -/
theorem completeSpace_l2ZeroMeanSubmodule
    (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤) :
    CompleteSpace (l2ZeroMeanSubmodule Ω) :=
  (isClosed_l2ZeroMeanSubmodule hfin).completeSpace_coe

end VectorSpaces

/-! ### Section 2: Arbitrary Order-Lowering Operators -/

section OrderLowering

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

/-- The continuous linear order-lowering embedding `W^{m,2}(Ω) → W^{k,2}(Ω)` for `k ≤ m`,
iterating `TauCeti.Wkp.lowerOrderL`. -/
def wkpCastLEL {k m : ℕ} (hkm : k ≤ m) : Wkp volume Ω 2 m →L[ℝ] Wkp volume Ω 2 k :=
  iterStepL (fun j ↦ Wkp.lowerOrderL (mu := volume) (Omega := Ω) (p := 2) j) hkm

@[simp]
theorem wkpCastLEL_refl (k : ℕ) :
    wkpCastLEL (Ω := Ω) (le_refl k) = ContinuousLinearMap.id ℝ (Wkp volume Ω 2 k) :=
  iterStepL_refl _ k

/-- Lowering from `m + 1` to `k ≤ m` factors through `TauCeti.Wkp.lowerOrderL m`. -/
theorem wkpCastLEL_succ {k m : ℕ} (hkm : k ≤ m) :
    wkpCastLEL (Ω := Ω) (Nat.le_succ_of_le hkm) =
      (wkpCastLEL (Ω := Ω) hkm).comp (Wkp.lowerOrderL m) := iterStepL_succ _ hkm

/-- Order-lowering operators compose functorially across chains `k ≤ l ≤ m`. -/
theorem wkpCastLEL_comp {k l m : ℕ} (hkl : k ≤ l) (hlm : l ≤ m) :
    (wkpCastLEL (Ω := Ω) hkl).comp (wkpCastLEL (Ω := Ω) hlm) =
      wkpCastLEL (Ω := Ω) (hkl.trans hlm) := iterStepL_comp _ hkl hlm

/-- Lowering the Sobolev order does not increase the graph norm. -/
theorem norm_wkpCastLEL_le {k m : ℕ} (hkm : k ≤ m) (u : Wkp volume Ω 2 m) :
    ‖wkpCastLEL (Ω := Ω) hkm u‖ ≤ ‖u‖ :=
  norm_iterStepL_le (fun j v ↦ by rw [Wkp.lowerOrderL_apply]; exact Wkp.norm_lowerOrder_le j v)
    hkm u

@[simp]
theorem value_wkpCastLEL {k m : ℕ} (hkm : k ≤ m) (u : Wkp volume Ω 2 m) :
    Wkp.value k (wkpCastLEL (Ω := Ω) hkm u) = Wkp.value m u := by
  induction m with
  | zero => obtain rfl := Nat.le_zero.mp hkm; simp
  | succ m ih =>
    by_cases h : k = m + 1
    · subst h; simp
    · have hkm' : k ≤ m := Nat.le_of_lt_succ (lt_of_le_of_ne hkm h)
      rw [wkpCastLEL_succ hkm', ContinuousLinearMap.comp_apply, Wkp.lowerOrderL_apply,
        ih hkm', Wkp.value_succ]

/-- The vector-valued order-lowering embedding `H^m(Ω; ℝ^d) → H^k(Ω; ℝ^d)` for `k ≤ m`. -/
def sobolevHkVecCastLEL {k m : ℕ} (hkm : k ≤ m) : SobolevHkVec Ω m →L[ℝ] SobolevHkVec Ω k :=
  piLpMapL (wkpCastLEL (Ω := Ω) hkm)

@[simp]
theorem sobolevHkVecCastLEL_apply {k m : ℕ} (hkm : k ≤ m) (u : SobolevHkVec Ω m) (i : Fin d) :
    sobolevHkVecCastLEL (Ω := Ω) hkm u i = wkpCastLEL (Ω := Ω) hkm (u i) := by rfl

@[simp]
theorem sobolevHkVecCastLEL_refl (k : ℕ) :
    sobolevHkVecCastLEL (Ω := Ω) (le_refl k) = ContinuousLinearMap.id ℝ (SobolevHkVec Ω k) :=
  ContinuousLinearMap.ext fun u ↦ PiLp.ext fun i ↦ by simp

/-- Lowering the vector-valued Sobolev order does not increase the norm. -/
theorem norm_sobolevHkVecCastLEL_le {k m : ℕ} (hkm : k ≤ m) (u : SobolevHkVec Ω m) :
    ‖sobolevHkVecCastLEL (Ω := Ω) hkm u‖ ≤ ‖u‖ :=
  norm_piLpMapL_le_of_le (wkpCastLEL (Ω := Ω) hkm) (norm_wkpCastLEL_le hkm) u

/-- The continuous linear order-lowering embedding `W^{m,2}_0(Ω) → W^{k,2}_0(Ω)` for `k ≤ m`,
iterating `TauCeti.Wkp0.lowerOrderL`. -/
def wkp0CastLEL {k m : ℕ} (hkm : k ≤ m) : Wkp0 volume Ω 2 m →L[ℝ] Wkp0 volume Ω 2 k :=
  iterStepL (F := fun j ↦ (Wkp0 volume Ω 2 j : Type _)) (fun j ↦ Wkp0.lowerOrderL j) hkm

@[simp]
theorem wkp0CastLEL_refl (k : ℕ) :
    wkp0CastLEL (Ω := Ω) (le_refl k) = ContinuousLinearMap.id ℝ (Wkp0 volume Ω 2 k) :=
  iterStepL_refl (F := fun j ↦ (Wkp0 volume Ω 2 j : Type _)) (fun j ↦ Wkp0.lowerOrderL j) k

/-- Zero-boundary order lowering from `m + 1` to `k ≤ m` factors through `Wkp0.lowerOrderL m`. -/
theorem wkp0CastLEL_succ {k m : ℕ} (hkm : k ≤ m) :
    wkp0CastLEL (Ω := Ω) (Nat.le_succ_of_le hkm) =
      (wkp0CastLEL (Ω := Ω) hkm).comp (Wkp0.lowerOrderL m) :=
  iterStepL_succ (F := fun j ↦ (Wkp0 volume Ω 2 j : Type _)) (fun j ↦ Wkp0.lowerOrderL j) hkm

/-- Zero-boundary order lowering agrees with `wkpCastLEL` after forgetting boundary values. -/
theorem coe_wkp0CastLEL {k m : ℕ} (hkm : k ≤ m) (u : Wkp0 volume Ω 2 m) :
    (wkp0CastLEL (Ω := Ω) hkm u : Wkp volume Ω 2 k) =
      wkpCastLEL (Ω := Ω) hkm (u : Wkp volume Ω 2 m) := by
  induction m with
  | zero => obtain rfl := Nat.le_zero.mp hkm; simp
  | succ m ih =>
    by_cases h : k = m + 1
    · subst h; simp
    · have hkm' : k ≤ m := Nat.le_of_lt_succ (lt_of_le_of_ne hkm h)
      rw [wkp0CastLEL_succ hkm', wkpCastLEL_succ hkm', ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.comp_apply, ih hkm', Wkp0.coe_lowerOrderL, Wkp.lowerOrderL_apply]

/-- Zero-boundary order lowering composes functorially across `k ≤ l ≤ m`. -/
theorem wkp0CastLEL_comp {k l m : ℕ} (hkl : k ≤ l) (hlm : l ≤ m) :
    (wkp0CastLEL (Ω := Ω) hkl).comp (wkp0CastLEL (Ω := Ω) hlm) =
      wkp0CastLEL (Ω := Ω) (hkl.trans hlm) :=
  iterStepL_comp (F := fun j ↦ (Wkp0 volume Ω 2 j : Type _)) (fun j ↦ Wkp0.lowerOrderL j) hkl hlm

/-- Zero-boundary order lowering does not increase the graph norm. -/
theorem norm_wkp0CastLEL_le {k m : ℕ} (hkm : k ≤ m) (u : Wkp0 volume Ω 2 m) :
    ‖wkp0CastLEL (Ω := Ω) hkm u‖ ≤ ‖u‖ := by
  change ‖(wkp0CastLEL (Ω := Ω) hkm u : Wkp volume Ω 2 k)‖ ≤ ‖(u : Wkp volume Ω 2 m)‖
  rw [coe_wkp0CastLEL]; exact norm_wkpCastLEL_le hkm (u : Wkp volume Ω 2 m)

/-- Vector-valued zero-boundary order-lowering embedding `H^m₀(Ω; ℝ^d) → H^k₀(Ω; ℝ^d)`. -/
def sobolevH0kVecCastLEL {k m : ℕ} (hkm : k ≤ m) : SobolevH0kVec Ω m →L[ℝ] SobolevH0kVec Ω k :=
  piLpMapL (wkp0CastLEL (Ω := Ω) hkm)

@[simp]
theorem sobolevH0kVecCastLEL_apply {k m : ℕ} (hkm : k ≤ m) (u : SobolevH0kVec Ω m) (i : Fin d) :
    sobolevH0kVecCastLEL (Ω := Ω) hkm u i = wkp0CastLEL (Ω := Ω) hkm (u i) := by rfl

@[simp]
theorem sobolevH0kVecCastLEL_refl (k : ℕ) :
    sobolevH0kVecCastLEL (Ω := Ω) (le_refl k) = ContinuousLinearMap.id ℝ (SobolevH0kVec Ω k) :=
  ContinuousLinearMap.ext fun u ↦ PiLp.ext fun i ↦ by simp

/-- Lowering the vector-valued zero-boundary Sobolev order does not increase the norm. -/
theorem norm_sobolevH0kVecCastLEL_le {k m : ℕ} (hkm : k ≤ m) (u : SobolevH0kVec Ω m) :
    ‖sobolevH0kVecCastLEL (Ω := Ω) hkm u‖ ≤ ‖u‖ :=
  norm_piLpMapL_le_of_le (wkp0CastLEL (Ω := Ω) hkm) (norm_wkp0CastLEL_le hkm) u

end OrderLowering

/-! ### Section 3: Weak Partial Derivatives, Gradient, Divergence, Strain, and Hooke--Lamé Form -/

section DifferentialOperators

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

/-- The weak `i`-th partial derivative `∂_i : W^{1,2}(Ω) → L²(Ω)`, sending `u` to the `L²` class of
`x ↦ ⟪W1p.gradient u x, EuclideanSpace.single i 1⟫`. -/
def w1pPartialDerivL (i : Fin d) :
    W1p volume Ω 2 →L[ℝ] Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
  ((innerSL ℝ (EuclideanSpace.single i (1 : ℝ))).compLpL 2
    (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))).comp W1p.gradient

theorem w1pPartialDerivL_def (i : Fin d) :
    w1pPartialDerivL (Ω := Ω) i =
      ((innerSL ℝ (EuclideanSpace.single i (1 : ℝ))).compLpL 2
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))).comp W1p.gradient := by rfl

/-- Almost everywhere on `Ω`, `w1pPartialDerivL i u` equals `⟪W1p.gradient u x, e_i⟫`. -/
theorem w1pPartialDerivL_apply_ae (i : Fin d) (u : W1p volume Ω 2) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      w1pPartialDerivL i u x = ⟪W1p.gradient u x, EuclideanSpace.single i (1 : ℝ)⟫_ℝ := by
  rw [w1pPartialDerivL_def, ContinuousLinearMap.comp_apply]
  filter_upwards [(innerSL ℝ (EuclideanSpace.single i (1 : ℝ))).coeFn_compLpL (W1p.gradient u)]
    with x hx
  rw [hx, innerSL_apply_apply, real_inner_comm]

private theorem w1pPartialDerivL_apply_ae_coord (i : Fin d) (u : W1p volume Ω 2) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      w1pPartialDerivL i u x = W1p.gradient u x i := by
  filter_upwards [w1pPartialDerivL_apply_ae i u] with x hx
  simp [hx, EuclideanSpace.inner_single_right]

/-- Each weak partial derivative has `L²` norm bounded by the `L²` norm of the weak gradient. -/
theorem norm_w1pPartialDerivL_le (i : Fin d) (u : W1p volume Ω 2) :
    ‖w1pPartialDerivL i u‖ ≤ ‖W1p.gradient u‖ := by
  refine Lp.norm_le_norm_of_ae_le ?_
  filter_upwards [w1pPartialDerivL_apply_ae_coord i u] with x hx
  rw [hx]; exact PiLp.norm_apply_le (W1p.gradient u x) i

/-- The sum of squared `L²` norms of the weak partial derivatives equals `‖W1p.gradient u‖²`. -/
theorem sum_norm_sq_w1pPartialDerivL_eq (u : W1p volume Ω 2) :
    ∑ i : Fin d, ‖w1pPartialDerivL i u‖ ^ 2 = ‖W1p.gradient u‖ ^ 2 := by
  have hterm (i : Fin d) : ‖w1pPartialDerivL i u‖ ^ 2 =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), (w1pPartialDerivL i u x) ^ 2 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq (w1pPartialDerivL i u)]
    exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by simp [Real.norm_eq_abs, sq_abs])
  have hint (i : Fin d) : Integrable (fun x ↦ (w1pPartialDerivL i u x) ^ 2)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    ((Lp.memLp (w1pPartialDerivL i u)).norm.integrable_sq).congr
      (Filter.Eventually.of_forall fun _ ↦ by simp [Real.norm_eq_abs, sq_abs])
  simp_rw [hterm]
  rw [← integral_finsetSum Finset.univ (fun i _ ↦ hint i),
    ← W1p.integral_norm_gradient_sq_eq_norm_gradient_sq u]
  refine integral_congr_ae ?_
  filter_upwards [ae_all_iff.2 fun i : Fin d ↦ w1pPartialDerivL_apply_ae_coord i u] with x hx
  rw [EuclideanSpace.norm_sq_eq]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [hx i, Real.norm_eq_abs, sq_abs]

private def w1pGradCoordsL :
    W1p volume Ω 2 →L[ℝ]
      PiLp 2 (fun _ : Fin d ↦ Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ WithLp.toLp 2 (fun j ↦ w1pPartialDerivL j u)
      map_add' := fun u v ↦ PiLp.ext fun j ↦ map_add (w1pPartialDerivL j) u v
      map_smul' := fun c u ↦ PiLp.ext fun j ↦ map_smul (w1pPartialDerivL j) c u }
    1 fun u ↦ by
      rw [one_mul]; refine le_of_sq_le_sq ?_ (norm_nonneg u)
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]; rw [PiLp.norm_sq_eq_of_L2]
      simpa only [WithLp.ofLp_toLp] using (sum_norm_sq_w1pPartialDerivL_eq u).trans_le (by
        rw [W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq]; linarith [sq_nonneg ‖W1p.value u‖])

/-- The weak Jacobian gradient operator `∇ : H¹(Ω; ℝ^d) → L²(Ω; ℝ^{d×d})`, `(∇u)_{ij} = ∂_j u_i`. -/
def sobolevGradL :
    SobolevH1Vec Ω →L[ℝ]
      PiLp 2 (fun _ : Fin d ↦
        PiLp 2 (fun _ : Fin d ↦
          Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))) :=
  piLpMapL w1pGradCoordsL

@[simp]
theorem sobolevGradL_apply (u : SobolevH1Vec Ω) (i j : Fin d) :
    sobolevGradL u i j = w1pPartialDerivL j (u i) := by rfl

/-- The squared Frobenius `L²` norm of `sobolevGradL u` equals `∑ i, ‖W1p.gradient (u i)‖²`. -/
theorem norm_sobolevGradL_sq_eq (u : SobolevH1Vec Ω) :
    ‖sobolevGradL u‖ ^ 2 = ∑ i : Fin d, ‖W1p.gradient (u i)‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [PiLp.norm_sq_eq_of_L2]; exact sum_norm_sq_w1pPartialDerivL_eq (u i)

/-- Orthogonal norm decomposition `‖u‖² = ‖sobolevH1VecValueL u‖² + ‖sobolevGradL u‖²`. -/
theorem norm_sobolevH1Vec_sq_eq (u : SobolevH1Vec Ω) :
    ‖u‖ ^ 2 = ‖sobolevH1VecValueL u‖ ^ 2 + ‖sobolevGradL u‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, norm_sobolevH1VecValueL_sq_eq, norm_sobolevGradL_sq_eq,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq (u i)

/-- The weak divergence operator `div : H¹(Ω; ℝ^d) → L²(Ω)`, sending `u` to `∑ i, ∂_i u_i`. -/
def sobolevDivL :
    SobolevH1Vec Ω →L[ℝ] Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
  ∑ i : Fin d, (w1pPartialDerivL i).comp (PiLp.proj 2 (fun _ : Fin d ↦ W1p volume Ω 2) i)

@[simp]
theorem sobolevDivL_apply (u : SobolevH1Vec Ω) :
    sobolevDivL u = ∑ i : Fin d, w1pPartialDerivL i (u i) := by simp [sobolevDivL]

/-- The weak divergence operator restricted to zero-boundary fields `H¹₀(Ω; ℝ^d) → L²(Ω)`. -/
def sobolevDivH10L :
    SobolevH10Vec Ω →L[ℝ] Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
  sobolevDivL.comp sobolevH10VecInclL

@[simp]
theorem sobolevDivH10L_apply (u : SobolevH10Vec Ω) :
    sobolevDivH10L u = sobolevDivL (sobolevH10VecInclL u) := by rfl

private def symmPartL {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] :
    PiLp 2 (fun _ : Fin d ↦ PiLp 2 (fun _ : Fin d ↦ H)) →L[ℝ]
      PiLp 2 (fun _ : Fin d ↦ PiLp 2 (fun _ : Fin d ↦ H)) :=
  LinearMap.mkContinuous
    { toFun := fun A ↦ WithLp.toLp 2 (fun i ↦ WithLp.toLp 2 (fun j ↦ (1 / 2 : ℝ) • (A i j + A j i)))
      map_add' := fun A B ↦ PiLp.ext fun i ↦ PiLp.ext fun j ↦ by
        simp only [PiLp.add_apply, smul_add]; abel
      map_smul' := fun c A ↦ PiLp.ext fun i ↦ PiLp.ext fun j ↦ by
        simp only [PiLp.smul_apply, RingHom.id_apply, smul_add, smul_comm c (1 / 2 : ℝ)] }
    1 fun A ↦ by
      rw [one_mul]; refine le_of_sq_le_sq ?_ (norm_nonneg A)
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
      have h1 : (∑ i : Fin d, ‖WithLp.toLp 2 (fun j ↦ (1 / 2 : ℝ) • (A i j + A j i))‖ ^ 2) ≤
          ∑ i : Fin d, ∑ j : Fin d, ((1 / 2 : ℝ) * (‖A i j‖ ^ 2 + ‖A j i‖ ^ 2)) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_; rw [PiLp.norm_sq_eq_of_L2]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have htri : ‖(1 / 2 : ℝ) • (A i j + A j i)‖ ≤ (1 / 2 : ℝ) * (‖A i j‖ + ‖A j i‖) := by
          rw [norm_smul, Real.norm_of_nonneg (by positivity)]
          exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)
        exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans
          (by nlinarith [sq_nonneg (‖A i j‖ - ‖A j i‖)])
      have h2 : (∑ i : Fin d, ∑ j : Fin d, ((1 / 2 : ℝ) * (‖A i j‖ ^ 2 + ‖A j i‖ ^ 2))) =
          ∑ i : Fin d, ‖A i‖ ^ 2 := by
        simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum]
        have hswap : (∑ i : Fin d, ∑ j : Fin d, ‖A j i‖ ^ 2) =
            ∑ i : Fin d, ∑ j : Fin d, ‖A i j‖ ^ 2 := Finset.sum_comm
        have hA : (∑ i : Fin d, ∑ j : Fin d, ‖A i j‖ ^ 2) = ∑ i : Fin d, ‖A i‖ ^ 2 :=
          Finset.sum_congr rfl fun i _ ↦ (PiLp.norm_sq_eq_of_L2 _ (A i)).symm
        rw [hswap, hA]; ring
      exact h1.trans_eq h2

private theorem norm_symmPartL_le {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (A : PiLp 2 (fun _ : Fin d ↦ PiLp 2 (fun _ : Fin d ↦ H))) : ‖symmPartL A‖ ≤ ‖A‖ := by
  have h1 : ‖(symmPartL (d := d) (H := H))‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
  calc ‖symmPartL A‖ ≤ ‖symmPartL (d := d) (H := H)‖ * ‖A‖ := symmPartL.le_opNorm A
    _ ≤ 1 * ‖A‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg A)
    _ = ‖A‖ := one_mul _

/-- The linearized symmetric strain operator `ε : H¹(Ω; ℝ^d) → L²(Ω; ℝ^{d×d})`,
`ε(u)_{ij} = (1 / 2) • (∂_j u_i + ∂_i u_j)`. -/
def sobolevSymmStrainL :
    SobolevH1Vec Ω →L[ℝ]
      PiLp 2 (fun _ : Fin d ↦
        PiLp 2 (fun _ : Fin d ↦
          Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))) :=
  symmPartL.comp sobolevGradL

@[simp]
theorem sobolevSymmStrainL_apply (u : SobolevH1Vec Ω) (i j : Fin d) :
    sobolevSymmStrainL u i j =
      (1 / 2 : ℝ) • (w1pPartialDerivL j (u i) + w1pPartialDerivL i (u j)) := by rfl

/-- The symmetric strain tensor `ε(u)` is symmetric in its matrix indices. -/
theorem sobolevSymmStrainL_symm (u : SobolevH1Vec Ω) (i j : Fin d) :
    sobolevSymmStrainL u i j = sobolevSymmStrainL u j i := by
  rw [sobolevSymmStrainL_apply, sobolevSymmStrainL_apply, add_comm]

/-- Diagonal entries of the symmetric strain agree with diagonal partial derivatives. -/
theorem sobolevSymmStrainL_diag (u : SobolevH1Vec Ω) (i : Fin d) :
    sobolevSymmStrainL u i i = w1pPartialDerivL i (u i) := by
  rw [sobolevSymmStrainL_apply, ← two_smul ℝ, smul_smul]; norm_num

/-- The Frobenius `L²` norm of the symmetric strain is bounded by that of the full gradient. -/
theorem norm_sobolevSymmStrainL_le_norm_sobolevGradL (u : SobolevH1Vec Ω) :
    ‖sobolevSymmStrainL u‖ ≤ ‖sobolevGradL u‖ :=
  norm_symmPartL_le (sobolevGradL u)

/-- Cauchy--Schwarz trace inequality: `‖div u‖² ≤ d * ‖ε(u)‖²`. -/
theorem norm_sobolevDivL_sq_le_dim_mul_norm_sobolevSymmStrainL_sq (u : SobolevH1Vec Ω) :
    ‖sobolevDivL u‖ ^ 2 ≤ (d : ℝ) * ‖sobolevSymmStrainL u‖ ^ 2 := by
  have h1 : ‖sobolevDivL u‖ ^ 2 ≤ (∑ i : Fin d, ‖sobolevSymmStrainL u i i‖) ^ 2 := by
    rw [show sobolevDivL u = ∑ i : Fin d, sobolevSymmStrainL u i i by
      simp only [sobolevDivL_apply, sobolevSymmStrainL_diag]]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
  have h2 : (∑ i : Fin d, ‖sobolevSymmStrainL u i i‖) ^ 2 ≤
      (d : ℝ) * ∑ i : Fin d, ‖sobolevSymmStrainL u i i‖ ^ 2 := by
    simpa only [Finset.card_univ, Fintype.card_fin] using
      sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i : Fin d ↦ ‖sobolevSymmStrainL u i i‖)
  refine (h1.trans h2).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg d))
  rw [PiLp.norm_sq_eq_of_L2]
  exact Finset.sum_le_sum fun i _ ↦ by
    rw [PiLp.norm_sq_eq_of_L2]
    exact Finset.single_le_sum (f := fun j : Fin d ↦ ‖sobolevSymmStrainL u i j‖ ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)

/-- The continuous isotropic Hooke--Lamé linear elasticity bilinear form on `H¹(Ω; ℝ^d)`:
`a_{μ,λ}(u, v) = 2 μ ⟪ε(u), ε(v)⟫ + λ ⟪div u, div v⟫`. -/
def isotropicElasticBilin (μ lam : ℝ) : SobolevH1Vec Ω →L[ℝ] SobolevH1Vec Ω →L[ℝ] ℝ :=
  (2 * μ) • realInnerBilinL.bilinearComp (sobolevSymmStrainL (Ω := Ω)) (sobolevSymmStrainL (Ω := Ω))
    + lam • realInnerBilinL.bilinearComp (sobolevDivL (Ω := Ω)) (sobolevDivL (Ω := Ω))

@[simp]
theorem isotropicElasticBilin_apply (μ lam : ℝ) (u v : SobolevH1Vec Ω) :
    isotropicElasticBilin μ lam u v =
      2 * μ * ⟪sobolevSymmStrainL u, sobolevSymmStrainL v⟫_ℝ +
        lam * ⟪sobolevDivL u, sobolevDivL v⟫_ℝ := by rfl

/-- The isotropic Hooke--Lamé bilinear form is symmetric. -/
theorem isotropicElasticBilin_symm (μ lam : ℝ) (u v : SobolevH1Vec Ω) :
    isotropicElasticBilin μ lam u v = isotropicElasticBilin μ lam v u := by
  rw [isotropicElasticBilin_apply, isotropicElasticBilin_apply,
    real_inner_comm (sobolevSymmStrainL v), real_inner_comm (sobolevDivL v)]

/-- Unconditional strain lower bound for the isotropic Hooke--Lamé quadratic form. -/
theorem min_mul_norm_sobolevSymmStrainL_sq_le_isotropicElasticBilin
    (μ lam : ℝ) (u : SobolevH1Vec Ω) :
    min (2 * μ) (2 * μ + (d : ℝ) * lam) * ‖sobolevSymmStrainL u‖ ^ 2 ≤
      isotropicElasticBilin μ lam u u := by
  rw [isotropicElasticBilin_apply, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  rcases le_or_gt 0 lam with hlam | hlam
  · nlinarith [mul_nonneg hlam (sq_nonneg ‖sobolevDivL u‖),
      min_le_left (2 * μ) (2 * μ + (d : ℝ) * lam), sq_nonneg ‖sobolevSymmStrainL u‖]
  · nlinarith [mul_le_mul_of_nonpos_left
      (norm_sobolevDivL_sq_le_dim_mul_norm_sobolevSymmStrainL_sq u) hlam.le,
      min_le_right (2 * μ) (2 * μ + (d : ℝ) * lam), sq_nonneg ‖sobolevSymmStrainL u‖]

/-- **Thermodynamic strain coercivity of the isotropic Hooke--Lamé form**: whenever `μ > 0` and
`2 μ + d λ > 0`, `min (2 μ) (2 μ + d λ) > 0` controls the squared symmetric strain norm by the
elastic energy on `H¹(Ω; ℝ^d)`. -/
theorem isotropicElasticBilin_strain_coercive {μ lam : ℝ}
    (hμ : 0 < μ) (hbulk : 0 < 2 * μ + (d : ℝ) * lam) :
    0 < min (2 * μ) (2 * μ + (d : ℝ) * lam) ∧
      ∀ u : SobolevH1Vec Ω,
        min (2 * μ) (2 * μ + (d : ℝ) * lam) * ‖sobolevSymmStrainL u‖ ^ 2 ≤
          isotropicElasticBilin μ lam u u :=
  ⟨lt_min (by linarith) hbulk, min_mul_norm_sobolevSymmStrainL_sq_le_isotropicElasticBilin μ lam⟩

end DifferentialOperators

/-! ### Section 4: Constant and Rigid-Translation Vector Fields -/

section ConstantFields

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

/-- The constant scalar function `c` viewed in `W^{1,2}(Ω)` on a domain of finite measure. -/
def constW1p (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤) (c : ℝ) : W1p volume Ω 2 :=
  have : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    ⟨by simpa using hfin⟩
  W1p.const (mu := volume) (Omega := Ω) (p := 2) c

/-- Almost everywhere on `Ω`, the value component of `constW1p hfin c` equals `c`. -/
theorem value_constW1p_ae (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤) (c : ℝ) :
    W1p.value (constW1p hfin c) =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
      fun _ ↦ c := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    ⟨by simpa using hfin⟩
  rw [show W1p.value (constW1p hfin c) =
      Lp.const 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) c from W1p.value_const c]
  exact Lp.coeFn_const 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) c

@[simp]
theorem gradient_constW1p (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤) (c : ℝ) :
    W1p.gradient (constW1p hfin c) = 0 := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    ⟨by simpa using hfin⟩
  exact W1p.gradient_const c

/-- The squared `H¹` norm of `constW1p hfin c` equals `c² * volume(Ω)`. -/
theorem norm_constW1p_sq (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤) (c : ℝ) :
    ‖constW1p hfin c‖ ^ 2 = c ^ 2 * (volume (Ω : Set (EuclideanSpace ℝ (Fin d)))).toReal := by
  rw [W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq, gradient_constW1p, norm_zero,
    zero_pow two_ne_zero, add_zero, ← W1p.integral_value_sq_eq_norm_value_sq]
  have hae : (fun x ↦ (W1p.value (constW1p hfin c) x) ^ 2) =ᵐ[
      volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] fun _ ↦ c ^ 2 := by
    filter_upwards [value_constW1p_ae hfin c] with x hx; rw [hx]
  rw [integral_congr_ae hae, setIntegral_const, smul_eq_mul, Measure.real_def, mul_comm]

/-- A constant rigid-translation vector field `v ∈ ℝ^d` viewed in `H¹(Ω; ℝ^d)`. -/
def constW1pVec (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤)
    (v : EuclideanSpace ℝ (Fin d)) : SobolevH1Vec Ω :=
  WithLp.toLp 2 (fun i : Fin d ↦ constW1p hfin (v i))

@[simp]
theorem constW1pVec_apply (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤)
    (v : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    constW1pVec hfin v i = constW1p hfin (v i) := by rfl

@[simp]
theorem w1pPartialDerivL_constW1p (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤)
    (i : Fin d) (c : ℝ) : w1pPartialDerivL i (constW1p hfin c) = 0 := by
  rw [w1pPartialDerivL_def, ContinuousLinearMap.comp_apply, gradient_constW1p, map_zero]

@[simp]
theorem sobolevGradL_constW1pVec (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤)
    (v : EuclideanSpace ℝ (Fin d)) : sobolevGradL (constW1pVec hfin v) = 0 :=
  PiLp.ext fun _ ↦ PiLp.ext fun _ ↦ by simp

@[simp]
theorem sobolevSymmStrainL_constW1pVec (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤)
    (v : EuclideanSpace ℝ (Fin d)) : sobolevSymmStrainL (constW1pVec hfin v) = 0 :=
  PiLp.ext fun _ ↦ PiLp.ext fun _ ↦ by simp

/-- Constant vector fields have zero weak divergence. -/
theorem sobolevDivL_constW1pVec (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤)
    (v : EuclideanSpace ℝ (Fin d)) : sobolevDivL (constW1pVec hfin v) = 0 := by simp

/-- Constant vector fields lie in the left kernel of the isotropic elastic bilinear form. -/
theorem isotropicElasticBilin_constW1pVec_left
    (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤)
    (μ lam : ℝ) (v : EuclideanSpace ℝ (Fin d)) (u : SobolevH1Vec Ω) :
    isotropicElasticBilin μ lam (constW1pVec hfin v) u = 0 := by simp [isotropicElasticBilin_apply]

/-- The squared `H¹` norm of `constW1pVec hfin v` equals `‖v‖² * volume(Ω)`. -/
theorem norm_constW1pVec_sq (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤)
    (v : EuclideanSpace ℝ (Fin d)) :
    ‖constW1pVec hfin v‖ ^ 2 = ‖v‖ ^ 2 * (volume (Ω : Set (EuclideanSpace ℝ (Fin d)))).toReal := by
  rw [PiLp.norm_sq_eq_of_L2, EuclideanSpace.norm_sq_eq, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [constW1pVec_apply, norm_constW1p_sq, Real.norm_eq_abs, sq_abs]

/-- On a nonempty finite-measure open set, any nonzero rigid translation defines a nonzero element
of `H¹(Ω; ℝ^d)`. -/
theorem constW1pVec_ne_zero (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤)
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    {v : EuclideanSpace ℝ (Fin d)} (hv : v ≠ 0) : constW1pVec hfin v ≠ 0 := by
  intro h0
  have hnorm : ‖constW1pVec hfin v‖ ^ 2 = 0 := by rw [h0, norm_zero, zero_pow two_ne_zero]
  rw [norm_constW1pVec_sq] at hnorm
  exact (mul_pos (sq_pos_of_pos (norm_pos_iff.mpr hv))
    (ENNReal.toReal_pos (Ω.isOpen.measure_pos volume hne).ne' hfin.ne)).ne' hnorm

end ConstantFields

/-! ### Section 5: standard Lean axioms Dirichlet Poincaré and Higher-Order Rellich--Kondrachov
Compactness -/

section PoincareAndRellich

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

private theorem poincare_sobolevH10Vec_of_scalar {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (hscalar : Fin d → ∀ w : W1p0 volume Ω 2,
      ‖W1p.value (w : W1p volume Ω 2)‖ ^ 2 ≤ C₀ * ‖W1p.gradient (w : W1p volume Ω 2)‖ ^ 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : SobolevH10Vec Ω,
      C * ‖u‖ ^ 2 ≤ ‖sobolevGradL (sobolevH10VecInclL u)‖ ^ 2 := by
  have halg : ∀ a b g : ℝ, a = b + g → b ≤ C₀ * g → (C₀ + 1)⁻¹ * a ≤ g := fun a b g h1 h2 ↦ by
    have hK : 0 < C₀ + 1 := by linarith
    have hmul := mul_le_mul_of_nonneg_left
      (show a ≤ (C₀ + 1) * g by linarith) (inv_nonneg.mpr hK.le)
    rwa [← mul_assoc, inv_mul_cancel₀ hK.ne', one_mul] at hmul
  refine ⟨(C₀ + 1)⁻¹, inv_pos.mpr (by linarith), fun u ↦ ?_⟩
  let v : SobolevH1Vec Ω := sobolevH10VecInclL u
  have h1 : ‖u‖ ^ 2 = ‖sobolevH1VecValueL v‖ ^ 2 + ‖sobolevGradL v‖ ^ 2 :=
    (congrArg (· ^ 2) (norm_sobolevH10VecInclL u).symm).trans (norm_sobolevH1Vec_sq_eq v)
  have hsum : ∑ i : Fin d, ‖W1p.value (v i)‖ ^ 2 ≤ C₀ * ∑ i : Fin d, ‖W1p.gradient (v i)‖ ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i _ ↦ hscalar i (u i)
  exact halg _ _ _ h1 ((norm_sobolevH1VecValueL_sq_eq v).trans_le
    (hsum.trans_eq (congrArg (C₀ * ·) (norm_sobolevGradL_sq_eq v).symm)))

/-- **Vector-valued Dirichlet Poincaré inequality**: on any bounded open domain `Ω ⊆ ℝ^d`, there
exists `C > 0` such that `C * ‖u‖² ≤ ‖∇ u‖²` for every `u ∈ H¹₀(Ω; ℝ^d)`. -/
theorem poincare_sobolevH10Vec {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : SobolevH10Vec Ω,
      C * ‖u‖ ^ 2 ≤ ‖sobolevGradL (sobolevH10VecInclL u)‖ ^ 2 := by
  have hscalar : ∃ C₀ : ℝ, 0 ≤ C₀ ∧ (Fin d → ∀ w : W1p0 volume Ω 2,
      ‖W1p.value (w : W1p volume Ω 2)‖ ^ 2 ≤ C₀ * ‖W1p.gradient (w : W1p volume Ω 2)‖ ^ 2) := by
    cases d with
    | zero => exact ⟨0, le_rfl, fun i ↦ Fin.elim0 i⟩
    | succ n =>
      obtain ⟨R₀, hR₀⟩ := hb.subset_ball (0 : EuclideanSpace ℝ (Fin (n + 1)))
      let R : ℝ := max R₀ 1
      have hsub : (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆ Metric.ball 0 R :=
        hR₀.trans (Metric.ball_subset_ball (le_max_left R₀ 1))
      exact ⟨(2 * R) ^ 2, sq_nonneg (2 * R), fun _ w ↦ (pow_le_pow_left₀ (norm_nonneg _)
        (W1p.norm_value_le_mul_norm_gradient_of_subset_ball (p := 2) hsub w.property) 2).trans_eq
        (mul_pow _ _ 2)⟩
  obtain ⟨C₀, hC₀, hsc⟩ := hscalar
  exact poincare_sobolevH10Vec_of_scalar hC₀ hsc

/-- **Scalar higher-order Rellich--Kondrachov compactness on bounded Lipschitz domains**: if
`Ω ⊆ ℝ^d` is bounded and an affine isometry `e : ℝ^d ≃ᵃⁱ WithLp 2 (ℝ × E)` carries `Ω` to a
Lipschitz domain, then `wkpCastLEL : W^{m,2}(Ω) → W^{k,2}(Ω)` is compact for every `k < m`. -/
theorem isCompactOperator_wkpCastLEL_of_isLipschitzDomainWith
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (e : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)) {L : ℝ≥0}
    (hΩ : (e '' (Ω : Set (EuclideanSpace ℝ (Fin d)))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) {k m : ℕ} (hkm : k < m) :
    IsCompactOperator (wkpCastLEL (Ω := Ω) hkm.le) := by
  let Ω' : Opens (WithLp 2 (ℝ × E)) :=
    ⟨e '' (Ω : Set (EuclideanSpace ℝ (Fin d))), e.toHomeomorph.isOpenMap _ Ω.isOpen⟩
  have hΩ'Ω : (Ω' : Set (WithLp 2 (ℝ × E))) = e.symm ⁻¹' (Ω : Set (EuclideanSpace ℝ (Fin d))) :=
    e.toEquiv.image_eq_preimage_symm _
  have hK' : IsCompactOperator (W1p.value (mu := volume) (Omega := Ω') (p := 2)) :=
    W1p.isCompactOperator_value_of_isLipschitzDomainWith hΩ (e.lipschitzWith.isBounded_image hb)
  have hmp : MeasurePreserving e (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))
      (volume.restrict (Ω' : Set (WithLp 2 (ℝ × E)))) := by
    have h1 := e.measurePreserving.restrict_preimage Ω'.isOpen.measurableSet
    have hΩΩ' : (Ω : Set (EuclideanSpace ℝ (Fin d))) = e ⁻¹' (Ω' : Set (WithLp 2 (ℝ × E))) :=
      (e.injective.preimage_image _).symm
    rwa [hΩΩ'.symm] at h1
  let pullL : W1p volume Ω 2 →L[ℝ] W1p volume Ω' 2 := W1p.compAffineIsometryEquivL e.symm hΩ'Ω
  let pushLpL : Lp ℝ 2 (volume.restrict (Ω' : Set (WithLp 2 (ℝ × E)))) →L[ℝ]
      Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    (Lp.compMeasurePreservingₗᵢ ℝ e hmp).toContinuousLinearMap
  have hvalK : IsCompactOperator (W1p.value (mu := volume) (Omega := Ω) (p := 2)) := by
    have hfactor : W1p.value (mu := volume) (Omega := Ω) (p := 2) =
        pushLpL.comp ((W1p.value (mu := volume) (Omega := Ω') (p := 2)).comp pullL) := by
      ext u; simp only [ContinuousLinearMap.comp_apply]
      filter_upwards [Lp.coeFn_compMeasurePreserving (W1p.value (pullL u)) hmp,
        hmp.quasiMeasurePreserving.ae (W1p.value_compAffineIsometryEquivL_ae e.symm hΩ'Ω u)]
        with x hx1 hx2
      rw [show (pushLpL (W1p.value (pullL u))) x =
          (Lp.compMeasurePreserving e hmp (W1p.value (pullL u))) x from rfl,
        hx1, Function.comp_apply, hx2, e.symm_apply_apply]
    rw [hfactor]; exact (hK'.comp_clm pullL).clm_comp pushLpL
  cases m with
  | zero => exact absurd hkm (Nat.not_lt_zero k)
  | succ m' =>
    rw [wkpCastLEL_succ (Nat.le_of_lt_succ hkm)]
    exact (Wkp.isCompactOperator_lowerOrderL_of_isCompactOperator_w1pValue hvalK m').clm_comp
      (wkpCastLEL (Ω := Ω) (Nat.le_of_lt_succ hkm))

/-- **Vector-valued higher-order Rellich--Kondrachov compactness on bounded Lipschitz domains**:
the order-lowering embedding `H^m(Ω; ℝ^d) → H^k(Ω; ℝ^d)` is compact whenever `k < m`. -/
theorem isCompactOperator_sobolevHkVecCastLEL_of_isLipschitzDomainWith
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (e : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)) {L : ℝ≥0}
    (hΩ : (e '' (Ω : Set (EuclideanSpace ℝ (Fin d)))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) {k m : ℕ} (hkm : k < m) :
    IsCompactOperator (sobolevHkVecCastLEL (Ω := Ω) hkm.le) :=
  isCompactOperator_piLpMapL (isCompactOperator_wkpCastLEL_of_isLipschitzDomainWith e hΩ hb hkm)

/-- **Equal-order sharpness counterexample**: in every positive spatial dimension `d > 0`, the
identity operator on `L²(B(0, 1))` is not compact. -/
theorem not_isCompactOperator_id_lp2_unitBall {d : ℕ} (hd : 0 < d) :
    ¬ IsCompactOperator (ContinuousLinearMap.id ℝ
        (Lp ℝ 2 (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)))) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
    ⟨⟨0, EuclideanSpace.single ⟨0, hd⟩ 1, fun h ↦ by
      have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin d) ↦ x ⟨0, hd⟩) h; simp at h0⟩⟩
  rw [ContinuousLinearMap.coe_id', isCompactOperator_id_iff_finiteDimensional (𝕜 := ℝ)]
  exact L2.not_finiteDimensional_restrict_of_isOpen (𝕜 := ℝ) volume Metric.isOpen_ball
    ⟨0, Metric.mem_ball_self zero_lt_one⟩

end PoincareAndRellich

end TauCeti.PDE
