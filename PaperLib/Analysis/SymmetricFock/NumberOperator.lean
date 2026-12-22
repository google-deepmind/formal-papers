/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.SymmetricFock.Basic
public import PaperLib.Analysis.SymmetricFock.DirectSum
public import Mathlib.Analysis.Normed.Lp.lpHolder

/-!
# Functorial Second Quantization, Number Operator, and Bounded $\mathrm{d}\Gamma$

Functorial contraction and unitary second quantization `SymmetricFock.secondQuantContraction` and
`SymmetricFock.secondQuantUnitary`, sector-diagonal weight operators `SymmetricFock.fockWeightOp`,
the bosonic number operator `SymmetricFock.numberOp` with `SymmetricFock.numberOpSqrt` and
`SymmetricFock.numberOpShiftSqrt` (and their identification with spectral fractional powers),
bounded differential second quantization `SymmetricFock.dGammaBounded`, and the first-factor
tensor contraction identity for sector energy bounds.

## Main declarations

* `SymmetricFock.TensorPow.mapPow`, `SymmetricFock.TensorPow.derivPow`,
  `SymmetricFock.symMap`, `SymmetricFock.symEquiv`, `SymmetricFock.dGammaSector`
* `SymmetricFock.secondQuantContraction`, `SymmetricFock.secondQuantUnitary`
* `SymmetricFock.fockSectorDomain`, `SymmetricFock.fockSectorOp`, `SymmetricFock.fockWeightDomain`,
  `SymmetricFock.fockWeightOp`
* `SymmetricFock.numberOp`, `SymmetricFock.numberOpSqrt`, `SymmetricFock.numberOpShiftSqrt`,
  `SymmetricFock.rpow_numberOp_eq`, `SymmetricFock.numberOp_rpow_half_eq_numberOpSqrt`,
  `SymmetricFock.rpow_numberOp_addBounded_one_eq`,
  `SymmetricFock.numberOp_addBounded_one_rpow_half_eq_numberOpShiftSqrt`,
  `SymmetricFock.expVec_mem_numberOp_addBounded_one_rpow_domain`
* `SymmetricFock.dGammaBoundedDomain`, `SymmetricFock.dGammaBounded`
* `SymmetricFock.firstMap`, `SymmetricFock.idTensorMap`,
  `SymmetricFock.inner_dGammaSector_comp_adjoint_self`,
  `SymmetricFock.re_inner_dGammaSector_comp_adjoint_self`,
  `SymmetricFock.norm_sq_annihilSector_adjoint_le`
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory Set Topology TauCeti
open scoped ComplexConjugate ENNReal InnerProductSpace LinearPMap NNReal TensorProduct

namespace SymmetricFock

open PaperLib.SymmetricFock

universe u

/-! ### 1. Functorial Tensor Maps and Bounded Sector Second Quantization -/

namespace TensorPow

open PaperLib.SymmetricFock.TensorPow

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Functorial $n$-fold completed tensor power $T^{\hat\otimes n}$ of $T : H \to_L H$. -/
def mapPow (T : H →L[ℂ] H) : ∀ n : ℕ, TensorPow H n →L[ℂ] TensorPow H n
  | 0 => ContinuousLinearMap.id ℂ (TensorPow H 0)
  | m + 1 => liftSucc m ((succIncl m).toContinuousLinearMap ∘L TensorProduct.mapL T (mapPow T m))

@[simp] theorem mapPow_zero (T : H →L[ℂ] H) :
    mapPow T 0 = ContinuousLinearMap.id ℂ (TensorPow H 0) := rfl

@[simp] theorem mapPow_succ_tmul (T : H →L[ℂ] H) (n : ℕ) (v : H) (ψ : TensorPow H n) :
    mapPow T (n + 1) (succIncl n (v ⊗ₜ[ℂ] ψ)) = succIncl n (T v ⊗ₜ[ℂ] mapPow T n ψ) := by
  simp [mapPow]

@[simp] theorem mapPow_purePow (T : H →L[ℂ] H) (n : ℕ) (f : H) :
    mapPow T n (purePow n f) = purePow n (T f) := by
  induction n with
  | zero => simp [purePow_zero]
  | succ m ih => rw [purePow_succ, mapPow_succ_tmul, ih, purePow_succ]

/-- Operator-norm bound `‖mapPow T n‖ ≤ ‖T‖ ^ n`. -/
theorem norm_mapPow_le (T : H →L[ℂ] H) (n : ℕ) : ‖mapPow T n‖ ≤ ‖T‖ ^ n := by
  induction n with
  | zero => rw [mapPow_zero, pow_zero]; exact ContinuousLinearMap.norm_id_le
  | succ m ih =>
    exact (norm_liftSucc_le m _).trans <| (ContinuousLinearMap.opNorm_comp_le _ _).trans <|
      (mul_le_mul (LinearIsometry.norm_toContinuousLinearMap_le _)
        (TensorProduct.norm_mapL_le T (mapPow T m))
        (norm_nonneg (TensorProduct.mapL T (mapPow T m))) zero_le_one).trans <| by
          rw [one_mul, pow_succ']; exact mul_le_mul_of_nonneg_left ih (norm_nonneg T)

/-- Leibniz derivation $\mathrm{d}\Gamma_n(A)$ on $H^{\hat\otimes n}$ for bounded $A : H \to_L H$.
-/
def derivPow (A : H →L[ℂ] H) : ∀ n : ℕ, TensorPow H n →L[ℂ] TensorPow H n
  | 0 => 0
  | m + 1 => liftSucc m ((succIncl m).toContinuousLinearMap ∘L
      (A.rTensor (TensorPow H m) + (derivPow A m).lTensor H))

@[simp] theorem derivPow_zero (A : H →L[ℂ] H) : derivPow A 0 = 0 := rfl

@[simp] theorem derivPow_succ_tmul (A : H →L[ℂ] H) (n : ℕ) (v : H) (ψ : TensorPow H n) :
    derivPow A (n + 1) (succIncl n (v ⊗ₜ[ℂ] ψ)) =
      succIncl n (A v ⊗ₜ[ℂ] ψ) + succIncl n (v ⊗ₜ[ℂ] derivPow A n ψ) := by simp [derivPow]

/-- Operator-norm bound `‖derivPow A n‖ ≤ n * ‖A‖`. -/
theorem norm_derivPow_le (A : H →L[ℂ] H) (n : ℕ) : ‖derivPow A n‖ ≤ n * ‖A‖ := by
  induction n with
  | zero => simp [derivPow]
  | succ m ih =>
    refine (norm_liftSucc_le m _).trans <| (ContinuousLinearMap.opNorm_comp_le _ _).trans <|
      (mul_le_mul (LinearIsometry.norm_toContinuousLinearMap_le _) (norm_add_le _ _)
        (norm_nonneg (A.rTensor (TensorPow H m) + (derivPow A m).lTensor H)) zero_le_one).trans ?_
    have h1 := ContinuousLinearMap.norm_rTensor_le (TensorPow H m) A
    have h2 := (ContinuousLinearMap.norm_lTensor_le H (derivPow A m)).trans ih
    push_cast; linarith

@[simp] theorem derivPow_purePow (A : H →L[ℂ] H) (n : ℕ) (h : H) :
    derivPow A n (purePow n h) = dirDerivPurePow n h (A h) := by
  induction n with
  | zero => simp [derivPow]
  | succ m ih => rw [purePow_succ, derivPow_succ_tmul, ih, dirDerivPurePow_succ]

end TensorPow

section SectorOperators

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private theorem inner_self_eq_ofReal_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (v : E) : ⟪v, v⟫_ℂ = ((‖v‖ ^ 2 : ℝ) : ℂ) := by
  rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl

/-- Functorial symmetric $n$-th tensor power $T^{\vee n} : H^{\vee n} \to_L H^{\vee n}$ of a
continuous linear map $T : H \to_L H$. -/
def symMap (n : ℕ) (T : H →L[ℂ] H) : SymSector H n →L[ℂ] SymSector H n :=
  (TensorPow.mapPow T n).restrict
    (mapsTo_symSubmodule_of_purePow (TensorPow.mapPow T n) fun f ↦ by
      rw [TensorPow.mapPow_purePow]; exact purePow_mem_symSubmodule n (T f))

/-- Unfolding lemma for `symMap n T` on coercion to `TensorPow H n`. -/
theorem symMap_def (n : ℕ) (T : H →L[ℂ] H) (ψ : SymSector H n) :
    ((symMap n T ψ : SymSector H n) : TensorPow H n) = TensorPow.mapPow T n (ψ : TensorPow H n) :=
  rfl

@[simp, grind =] theorem symMap_symPow (n : ℕ) (T : H →L[ℂ] H) (f : H) :
    symMap n T (symPow n f) = symPow n (T f) := by ext; exact TensorPow.mapPow_purePow T n f

@[simp] theorem symMap_id (n : ℕ) :
    symMap n (ContinuousLinearMap.id ℂ H) = ContinuousLinearMap.id ℂ (SymSector H n) :=
  ext_symSector_clm fun _ ↦ by simp

/-- Functorial composition law `symMap n (S ∘L T) = symMap n S ∘L symMap n T`. -/
theorem symMap_comp (n : ℕ) (S T : H →L[ℂ] H) :
    symMap n (S ∘L T) = symMap n S ∘L symMap n T := ext_symSector_clm fun _ ↦ by simp

/-- Operator-norm bound `‖symMap n T‖ ≤ ‖T‖ ^ n`. -/
theorem norm_symMap_le (n : ℕ) (T : H →L[ℂ] H) : ‖symMap n T‖ ≤ ‖T‖ ^ n :=
  (norm_restrict_symSector_le _ _).trans (TensorPow.norm_mapPow_le T n)

@[simp] theorem symMap_adjoint [CompleteSpace H] (n : ℕ) (T : H →L[ℂ] H) :
    (symMap n T).adjoint = symMap n T.adjoint := by
  refine ext_symSector_clm fun f ↦ eq_of_inner_symPow_right fun g ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, symMap_symPow, symMap_symPow, inner_symPow,
    inner_symPow, ContinuousLinearMap.adjoint_inner_left]

/-- Unitary $n$-particle second quantization $U^{\vee n} : H^{\vee n} \simeq_{li} H^{\vee n}$. -/
def symEquiv (n : ℕ) (U : H ≃ₗᵢ[ℂ] H) : SymSector H n ≃ₗᵢ[ℂ] SymSector H n := by
  let S := symMap n U.toContinuousLinearEquiv.toContinuousLinearMap
  let T := symMap n U.symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hnorm : ∀ V : H ≃ₗᵢ[ℂ] H, ‖symMap n V.toContinuousLinearEquiv.toContinuousLinearMap‖ ≤ 1 :=
    fun V ↦ (norm_symMap_le n _).trans
      ((pow_le_pow_left₀ (norm_nonneg _)
        V.toLinearIsometry.norm_toContinuousLinearMap_le n).trans_eq (one_pow n))
  have hinv : ∀ (V W : H ≃ₗᵢ[ℂ] H), (∀ x, V (W x) = x) → ∀ ψ : SymSector H n,
      symMap n V.toContinuousLinearEquiv.toContinuousLinearMap
        (symMap n W.toContinuousLinearEquiv.toContinuousLinearMap ψ) = ψ := fun V W hVW ψ ↦ by
    have hc := symMap_comp n V.toContinuousLinearEquiv.toContinuousLinearMap
      W.toContinuousLinearEquiv.toContinuousLinearMap
    have hid : V.toContinuousLinearEquiv.toContinuousLinearMap ∘L
        W.toContinuousLinearEquiv.toContinuousLinearMap = ContinuousLinearMap.id ℂ H := by
      ext x; exact hVW x
    simpa [hid] using DFunLike.congr_fun hc.symm ψ
  have hleft := hinv U.symm U U.symm_apply_apply
  exact
    { toFun := S, invFun := T, map_add' := map_add S, map_smul' := map_smul S,
      left_inv := hleft, right_inv := hinv U U.symm U.apply_symm_apply,
      norm_map' := fun ψ ↦ le_antisymm
        ((S.le_opNorm ψ).trans (mul_le_of_le_one_left (norm_nonneg ψ) (hnorm U)))
        ((congrArg norm (hleft ψ).symm).trans_le
          ((T.le_opNorm (S ψ)).trans (mul_le_of_le_one_left (norm_nonneg _) (hnorm U.symm)))) }

@[simp, grind =] theorem symEquiv_symPow (n : ℕ) (U : H ≃ₗᵢ[ℂ] H) (f : H) :
    symEquiv n U (symPow n f) = symPow n (U f) := symMap_symPow n _ f

@[simp, grind =] theorem symEquiv_symm (n : ℕ) (U : H ≃ₗᵢ[ℂ] H) :
    (symEquiv n U).symm = symEquiv n U.symm := rfl

/-- Bounded differential second quantization $\mathrm{d}\Gamma_n(A) : H^{\vee n} \to_L H^{\vee n}$.
-/
def dGammaSector (n : ℕ) (A : H →L[ℂ] H) : SymSector H n →L[ℂ] SymSector H n :=
  (TensorPow.derivPow A n).restrict
    (mapsTo_symSubmodule_of_purePow (TensorPow.derivPow A n) fun f ↦ by
      rw [TensorPow.derivPow_purePow]; exact dirDerivPurePow_mem_symSubmodule n f (A f))

/-- Unfolding lemma for `dGammaSector n A` on coercion to `TensorPow H n`. -/
theorem dGammaSector_def (n : ℕ) (A : H →L[ℂ] H) (ψ : SymSector H n) :
    ((dGammaSector n A ψ : SymSector H n) : TensorPow H n) =
      TensorPow.derivPow A n (ψ : TensorPow H n) := rfl

@[simp, grind =] theorem dGammaSector_symPow (n : ℕ) (A : H →L[ℂ] H) (f : H) :
    dGammaSector n A (symPow n f) = dirDerivSymPow n f (A f) := by
  ext; exact TensorPow.derivPow_purePow A n f

@[simp] theorem dGammaSector_zero (A : H →L[ℂ] H) : dGammaSector 0 A = 0 := by
  ext ψ; simp [dGammaSector_def]

@[simp] theorem dGammaSector_id (n : ℕ) :
    dGammaSector n (ContinuousLinearMap.id ℂ H) =
      (n : ℂ) • ContinuousLinearMap.id ℂ (SymSector H n) := by
  refine ext_symSector_clm fun f ↦ ?_
  cases n with
  | zero => ext; simp
  | succ m =>
    have hc := createSector_symPow_self m f
    rw [createSector_symPow] at hc
    have hpos : (0 : ℝ) < (m + 1 : ℝ) := by positivity
    have hm := congrArg (fun v ↦ ((Real.sqrt (m + 1 : ℝ) : ℝ) : ℂ) • v) hc
    simp only [smul_smul] at hm
    push_cast at hm ⊢
    have h1 : (Real.sqrt ((m : ℝ) + 1) : ℂ) * ((Real.sqrt ((m : ℝ) + 1) : ℂ))⁻¹ = 1 :=
      mul_inv_cancel₀ (by exact_mod_cast (Real.sqrt_pos.mpr hpos).ne')
    have h2 : (Real.sqrt ((m : ℝ) + 1) : ℂ) * (Real.sqrt ((m : ℝ) + 1) : ℂ) = (m : ℂ) + 1 := by
      exact_mod_cast Real.mul_self_sqrt hpos.le
    rw [h1, one_smul, h2] at hm
    simpa [dGammaSector_symPow] using hm

/-- Operator-norm bound `‖dGammaSector n A‖ ≤ n * ‖A‖`. -/
theorem norm_dGammaSector_le (n : ℕ) (A : H →L[ℂ] H) : ‖dGammaSector n A‖ ≤ n * ‖A‖ :=
  (norm_restrict_symSector_le _ _).trans (TensorPow.norm_derivPow_le A n)

@[simp] theorem dGammaSector_adjoint [CompleteSpace H] (n : ℕ) (A : H →L[ℂ] H) :
    (dGammaSector n A).adjoint = dGammaSector n A.adjoint := by
  refine ext_symSector_clm fun f ↦ eq_of_inner_symPow_right fun g ↦ ?_
  cases n with
  | zero => simp
  | succ m =>
    have hpos : (0 : ℝ) < (m + 1 : ℝ) := by positivity
    have hsqrt_ne : ((Real.sqrt (m + 1 : ℝ) : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr hpos).ne'
    have h1 : ((Real.sqrt (m + 1 : ℝ) : ℝ) : ℂ) * (((Real.sqrt (m + 1 : ℝ))⁻¹ : ℝ) : ℂ) = 1 := by
      push_cast; exact mul_inv_cancel₀ hsqrt_ne
    have hAg : dirDerivSymPow (m + 1) g (A g) =
        ((Real.sqrt (m + 1 : ℝ) : ℝ) : ℂ) • createSector m (A g) (symPow m g) := by
      rw [createSector_symPow, smul_smul, h1, one_smul]
    have hAf : dirDerivSymPow (m + 1) f (A.adjoint f) =
        ((Real.sqrt (m + 1 : ℝ) : ℝ) : ℂ) • createSector m (A.adjoint f) (symPow m f) := by
      rw [createSector_symPow, smul_smul, h1, one_smul]
    rw [ContinuousLinearMap.adjoint_inner_left, dGammaSector_symPow, dGammaSector_symPow,
      hAg, hAf, inner_smul_right, inner_smul_left, Complex.conj_ofReal,
      inner_createSector_right, inner_createSector_left, annihilSector_symPow,
      annihilSector_symPow, inner_smul_left, inner_smul_right, inner_symPow,
      ContinuousLinearMap.adjoint_inner_left]
    simp only [map_mul, Complex.conj_ofReal, inner_conj_symm]

private lemma dirDerivPurePow_add (n : ℕ) (h f₁ f₂ : H) :
    TensorPow.dirDerivPurePow n h (f₁ + f₂) =
      TensorPow.dirDerivPurePow n h f₁ + TensorPow.dirDerivPurePow n h f₂ := by
  induction n with
  | zero => simp
  | succ m ih =>
    simp only [TensorPow.dirDerivPurePow_succ, TensorProduct.add_tmul, TensorProduct.tmul_add,
      map_add, ih]
    abel

/-- Additivity of `dGammaSector n` in the one-particle operator. -/
theorem dGammaSector_add (B₁ B₂ : H →L[ℂ] H) (n : ℕ) :
    dGammaSector n (B₁ + B₂) = dGammaSector n B₁ + dGammaSector n B₂ := by
  refine ext_symSector_clm fun f ↦ Subtype.ext ?_
  simp only [dGammaSector_symPow, add_apply, Submodule.coe_add,
    coe_dirDerivSymPow]
  exact dirDerivPurePow_add n f (B₁ f) (B₂ f)

/-- Subtractivity of `dGammaSector n` in the one-particle operator. -/
theorem dGammaSector_sub (B₁ B₂ : H →L[ℂ] H) (n : ℕ) :
    dGammaSector n (B₁ - B₂) = dGammaSector n B₁ - dGammaSector n B₂ :=
  eq_sub_of_add_eq <| by rw [← dGammaSector_add, sub_add_cancel]

/-- Contraction second quantization $\Gamma(T) : \mathcal{F}_s(H) \to_L \mathcal{F}_s(H)$ of any
contraction $T : H \to_L H$ ($\|T\| \le 1$). -/
def secondQuantContraction (T : H →L[ℂ] H) (hT : ‖T‖ ≤ 1) : SymFock H →L[ℂ] SymFock H :=
  lp.mapCLM 2 (fun n ↦ symMap n T) zero_le_one fun n ↦
    (norm_symMap_le n T).trans ((pow_le_pow_left₀ (norm_nonneg T) hT n).trans_eq (one_pow n))

@[simp, grind =]
theorem secondQuantContraction_apply (T : H →L[ℂ] H) (hT : ‖T‖ ≤ 1) (Ψ : SymFock H) (n : ℕ) :
    secondQuantContraction T hT Ψ n = symMap n T (Ψ n) := rfl

@[simp, grind =] theorem secondQuantContraction_expVec (T : H →L[ℂ] H) (hT : ‖T‖ ≤ 1) (f : H) :
    secondQuantContraction T hT (expVec f) = expVec (T f) :=
  lp.ext (funext fun n ↦ by simp [secondQuantContraction_apply, expVec_apply, map_smul])

@[simp, grind =] theorem secondQuantContraction_vacuum (T : H →L[ℂ] H) (hT : ‖T‖ ≤ 1) :
    secondQuantContraction T hT vacuum = vacuum := by
  rw [← expVec_zero_vec, secondQuantContraction_expVec, map_zero, expVec_zero_vec]

/-- Contraction property `‖secondQuantContraction T hT‖ ≤ 1`. -/
theorem norm_secondQuantContraction_le (T : H →L[ℂ] H) (hT : ‖T‖ ≤ 1) :
    ‖secondQuantContraction T hT‖ ≤ 1 :=
  lp.norm_mapCLM_le 2 (fun n ↦ symMap n T) zero_le_one _

/-- Unitary second quantization $\Gamma(U) : \mathcal{F}_s(H) \simeq_{li} \mathcal{F}_s(H)$ of a
one-particle unitary $U : H \simeq_{li} H$. -/
def secondQuantUnitary (U : H ≃ₗᵢ[ℂ] H) : SymFock H ≃ₗᵢ[ℂ] SymFock H := by
  let S := secondQuantContraction U.toContinuousLinearEquiv.toContinuousLinearMap
    U.toLinearIsometry.norm_toContinuousLinearMap_le
  let T := secondQuantContraction U.symm.toContinuousLinearEquiv.toContinuousLinearMap
    U.symm.toLinearIsometry.norm_toContinuousLinearMap_le
  have hleft : ∀ Ψ, T (S Ψ) = Ψ := fun Ψ ↦ lp.ext (funext fun n ↦ (symEquiv n U).left_inv (Ψ n))
  exact
    { toFun := S, invFun := T, map_add' := map_add S, map_smul' := map_smul S,
      left_inv := hleft,
      right_inv := fun Ψ ↦ lp.ext (funext fun n ↦ (symEquiv n U).right_inv (Ψ n)),
      norm_map' := fun Ψ ↦ le_antisymm
        ((S.le_opNorm Ψ).trans
          (mul_le_of_le_one_left (norm_nonneg Ψ) (norm_secondQuantContraction_le _ _)))
        ((congrArg norm (hleft Ψ).symm).trans_le
          ((T.le_opNorm (S Ψ)).trans
            (mul_le_of_le_one_left (norm_nonneg _) (norm_secondQuantContraction_le _ _)))) }

@[simp, grind =] theorem secondQuantUnitary_apply (U : H ≃ₗᵢ[ℂ] H) (Ψ : SymFock H) (n : ℕ) :
    secondQuantUnitary U Ψ n = symEquiv n U (Ψ n) := rfl

@[simp, grind =] theorem secondQuantUnitary_symm (U : H ≃ₗᵢ[ℂ] H) :
    (secondQuantUnitary U).symm = secondQuantUnitary U.symm := rfl

@[simp, grind =] theorem secondQuantUnitary_expVec (U : H ≃ₗᵢ[ℂ] H) (f : H) :
    secondQuantUnitary U (expVec f) = expVec (U f) :=
  secondQuantContraction_expVec U.toContinuousLinearEquiv.toContinuousLinearMap
    U.toLinearIsometry.norm_toContinuousLinearMap_le f

@[simp, grind =]
theorem secondQuantUnitary_vacuum (U : H ≃ₗᵢ[ℂ] H) : secondQuantUnitary U vacuum = vacuum :=
  secondQuantContraction_vacuum U.toContinuousLinearEquiv.toContinuousLinearMap
    U.toLinearIsometry.norm_toContinuousLinearMap_le

end SectorOperators

/-! ### 2. Sector-Diagonal Operators, Weight Operators, and the Number Operator -/

section WeightAndNumber

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Maximal domain of a sector-diagonal operator family `T : ∀ n, SymSector H n →L[ℂ] SymSector H n`
on `SymFock H`. -/
def fockSectorDomain (T : ∀ n : ℕ, SymSector H n →L[ℂ] SymSector H n) :
    Submodule ℂ (SymFock H) where
  carrier := {Ψ : SymFock H | Memℓp (fun n : ℕ ↦ T n (Ψ n)) 2}
  zero_mem' := by
    rw [Set.mem_ofPred_eq]
    rw [show (fun n : ℕ ↦ T n ((0 : SymFock H) n)) = fun _ ↦ 0 by ext n; simp]; exact zero_memℓp
  add_mem' {Ψ Φ} hΨ hΦ := by
    rw [Set.mem_ofPred_eq] at hΨ hΦ ⊢
    rw [show (fun n : ℕ ↦ T n ((Ψ + Φ) n)) = (fun n ↦ T n (Ψ n)) + fun n ↦ T n (Φ n) from
      funext fun n ↦ map_add (T n) (Ψ n) (Φ n)]
    exact hΨ.add hΦ
  smul_mem' c {Ψ} hΨ := by
    rw [Set.mem_ofPred_eq] at hΨ ⊢
    rw [show (fun n : ℕ ↦ T n ((c • Ψ) n)) = c • fun n ↦ T n (Ψ n) from
      funext fun n ↦ map_smul (T n) c (Ψ n)]
    exact hΨ.const_smul c

/-- Unbounded sector-diagonal operator on `SymFock H` applying `T n` on sector `n`. -/
def fockSectorOp (T : ∀ n : ℕ, SymSector H n →L[ℂ] SymSector H n) :
    SymFock H →ₗ.[ℂ] SymFock H where
  domain := fockSectorDomain T
  toFun :=
    { toFun := fun Ψ ↦ ⟨fun n ↦ T n ((Ψ : SymFock H) n), Ψ.property⟩
      map_add' := fun Ψ Φ ↦
        lp.ext (funext fun n ↦ map_add (T n) ((Ψ : SymFock H) n) ((Φ : SymFock H) n))
      map_smul' := fun c Ψ ↦ lp.ext (funext fun n ↦ map_smul (T n) c ((Ψ : SymFock H) n)) }

/-- Maximal domain of the sector-diagonal operator with scalar weights `w : ℕ → ℂ` on `SymFock H`.
-/
def fockWeightDomain (w : ℕ → ℂ) : Submodule ℂ (SymFock H) :=
  fockSectorDomain (fun n ↦ w n • ContinuousLinearMap.id ℂ (SymSector H n))

@[simp, grind =] theorem mem_fockWeightDomain_iff (w : ℕ → ℂ) (Ψ : SymFock H) :
    Ψ ∈ fockWeightDomain w ↔ Memℓp (fun n : ℕ ↦ w n • Ψ n) 2 := Iff.rfl

/-- Summability characterization of `fockWeightDomain w`. -/
theorem mem_fockWeightDomain_iff_summable (w : ℕ → ℂ) (Ψ : SymFock H) :
    Ψ ∈ fockWeightDomain w ↔ Summable (fun n : ℕ ↦ ‖w n‖ ^ 2 * ‖Ψ n‖ ^ 2) := by
  rw [mem_fockWeightDomain_iff, memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, norm_smul, mul_pow]

/-- Unbounded sector-diagonal operator on `SymFock H` multiplying sector $n$ by `w n`. -/
def fockWeightOp (w : ℕ → ℂ) : SymFock H →ₗ.[ℂ] SymFock H :=
  fockSectorOp (fun n ↦ w n • ContinuousLinearMap.id ℂ (SymSector H n))

@[simp, grind =] theorem fockWeightOp_domain (w : ℕ → ℂ) :
    (fockWeightOp w : SymFock H →ₗ.[ℂ] SymFock H).domain = fockWeightDomain w := rfl

@[simp, grind =]
theorem fockWeightOp_apply (w : ℕ → ℂ) (Ψ : (fockWeightOp w (H := H)).domain) (n : ℕ) :
    fockWeightOp w Ψ n = w n • (Ψ : SymFock H) n := rfl

/-- Every single-sector vector `sectorIncl n ψ` lies in `fockWeightDomain w`. -/
theorem sectorIncl_mem_fockWeightDomain (w : ℕ → ℂ) (n : ℕ) (ψ : SymSector H n) :
    sectorIncl n ψ ∈ fockWeightDomain w := by
  rw [mem_fockWeightDomain_iff]
  have heq : (fun k : ℕ ↦ w k • sectorIncl n ψ k) = fun k ↦ sectorIncl n (w n • ψ) k := by
    ext k; rcases eq_or_ne k n with rfl | h <;> simp [sectorIncl_apply_of_ne, *]
  rw [heq]; exact lp.memℓp (sectorIncl n (w n • ψ))

@[simp, grind =] theorem fockWeightOp_sectorIncl (w : ℕ → ℂ) (n : ℕ) (ψ : SymSector H n) :
    fockWeightOp w ⟨sectorIncl n ψ, sectorIncl_mem_fockWeightDomain w n ψ⟩ =
      w n • sectorIncl n ψ := by
  refine lp.ext (funext fun k ↦ ?_)
  rw [fockWeightOp_apply, FunLike.coe_smul, Pi.smul_apply]
  rcases eq_or_ne k n with rfl | h <;> simp [sectorIncl_apply_of_ne, *]

/-- `fockWeightDomain w` is dense in `SymFock H` for any weight `w : ℕ → ℂ`. -/
theorem dense_fockWeightDomain (w : ℕ → ℂ) :
    Dense (fockWeightDomain (H := H) w : Set (SymFock H)) := fun Ψ ↦
  mem_closure_of_tendsto (lp.hasSum_single (by simp : (2 : ℝ≥0∞) ≠ ∞) Ψ)
    (Eventually.of_forall fun _ ↦
      Submodule.sum_mem _ fun n _ ↦ sectorIncl_mem_fockWeightDomain w n (Ψ n))

/-- Formal adjointness between `fockWeightOp w` and `fockWeightOp (star ∘ w)`. -/
theorem fockWeightOp_isFormalAdjoint (w : ℕ → ℂ) :
    (fockWeightOp (H := H) w).IsFormalAdjoint (fockWeightOp (star ∘ w)) := by
  intro Ψ Φ
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  refine tsum_congr fun n ↦ ?_
  rw [fockWeightOp_apply, fockWeightOp_apply, Function.comp_apply, inner_smul_left,
    inner_smul_right]; simp

@[simp] theorem fockWeightOp_adjoint (w : ℕ → ℂ) :
    (fockWeightOp (H := H) w)† = fockWeightOp (star ∘ w) := by
  have hdense : Dense ((fockWeightOp (H := H) w).domain : Set (SymFock H)) :=
    dense_fockWeightDomain w
  refine le_antisymm ?_ ((fockWeightOp_isFormalAdjoint w).le_adjoint hdense)
  refine LinearPMap.le_of_eqLocus_ge fun Φ hΦ ↦ ?_
  set Ξ : SymFock H := (fockWeightOp w)† ⟨Φ, hΦ⟩
  have hcoord : ∀ n : ℕ, Ξ n = star (w n) • Φ n := fun n ↦ ext_inner_left ℂ fun ψ ↦ by
    have hpair := LinearPMap.adjoint_isFormalAdjoint hdense ⟨Φ, hΦ⟩
      ⟨sectorIncl n ψ, sectorIncl_mem_fockWeightDomain w n ψ⟩
    rw [fockWeightOp_sectorIncl, inner_sectorIncl_right, inner_smul_right,
      inner_sectorIncl_right] at hpair
    calc
      ⟪ψ, Ξ n⟫_ℂ = conj ⟪Ξ n, ψ⟫_ℂ := (inner_conj_symm _ _).symm
      _ = conj (w n * ⟪Φ n, ψ⟫_ℂ) := congrArg conj hpair
      _ = star (w n) * ⟪ψ, Φ n⟫_ℂ := by rw [map_mul, inner_conj_symm]; rfl
      _ = ⟪ψ, star (w n) • Φ n⟫_ℂ := (inner_smul_right _ _ _).symm
  have hΦ_star : Φ ∈ (fockWeightOp (star ∘ w)).domain := by
    rw [fockWeightOp_domain, mem_fockWeightDomain_iff,
      show (fun n : ℕ ↦ (star ∘ w) n • Φ n) = fun n ↦ Ξ n from funext fun n ↦ (hcoord n).symm]
    exact lp.memℓp Ξ
  exact ⟨hΦ, hΦ_star, lp.ext (funext hcoord)⟩

/-- Every real-valued sector weight `w : ℕ → ℝ` defines a self-adjoint operator on `SymFock H`. -/
theorem isSelfAdjoint_fockWeightOp_ofReal (w : ℕ → ℝ) :
    IsSelfAdjoint (fockWeightOp (H := H) (fun n ↦ (w n : ℂ))) := by
  rw [LinearPMap.isSelfAdjoint_def, fockWeightOp_adjoint]; congr 1; ext n; simp

/-- If `∀ n, 0 ≤ w n`, then `fockWeightOp (fun n ↦ (w n : ℂ))` has nonnegative quadratic form. -/
theorem re_inner_fockWeightOp_nonneg {w : ℕ → ℝ} (hw : ∀ n, 0 ≤ w n)
    (Ψ : (fockWeightOp (H := H) (fun n ↦ (w n : ℂ))).domain) :
    0 ≤ (⟪(Ψ : SymFock H), fockWeightOp (fun n ↦ (w n : ℂ)) Ψ⟫_ℂ).re := by
  have hsum := (lp.summable_inner (𝕜 := ℂ) (Ψ : SymFock H)
    (fockWeightOp (fun n ↦ (w n : ℂ)) Ψ)).hasSum
  rw [← lp.inner_eq_tsum] at hsum
  refine hasSum_le (fun n ↦ ?_) hasSum_zero (Complex.reCLM.hasSum hsum)
  have hterm : ∀ ψ : SymSector H n, (⟪ψ, (w n : ℂ) • ψ⟫_ℂ).re = w n * ‖ψ‖ ^ 2 := fun ψ ↦ by
    rw [inner_smul_right, inner_self_eq_ofReal_norm_sq, ← Complex.ofReal_mul, Complex.ofReal_re]
  simpa only [Complex.reCLM_apply, fockWeightOp_apply, hterm] using mul_nonneg (hw n) (sq_nonneg _)

/-- Nonnegativity of `fockWeightOp` for a nonnegative real weight. -/
theorem isNonnegative_fockWeightOp_ofReal {w : ℕ → ℝ} (hw : ∀ n, 0 ≤ w n) :
    (fockWeightOp (H := H) (fun n ↦ (w n : ℂ))).IsNonnegative := by
  rw [LinearPMap.isNonnegative_iff]; exact re_inner_fockWeightOp_nonneg hw

/-- Norm-squared formula `‖fockWeightOp w Ψ‖ ^ 2 = ∑' n, ‖w n‖ ^ 2 * ‖Ψ n‖ ^ 2`. -/
theorem norm_sq_fockWeightOp (w : ℕ → ℂ) (Ψ : (fockWeightOp w (H := H)).domain) :
    ‖fockWeightOp w Ψ‖ ^ 2 = ∑' n : ℕ, ‖w n‖ ^ 2 * ‖(Ψ : SymFock H) n‖ ^ 2 := by
  have h := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) (fockWeightOp w Ψ)
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h
  rw [h]; exact tsum_congr fun n ↦ by rw [fockWeightOp_apply, norm_smul, mul_pow]

/-- The bosonic number operator $N$ on `SymFock H`, multiplying sector $n$ by $n$. -/
def numberOp : SymFock H →ₗ.[ℂ] SymFock H := fockWeightOp (fun n : ℕ ↦ (n : ℂ))

/-- Unfolding lemma for `numberOp`. -/
theorem numberOp_def : (numberOp : SymFock H →ₗ.[ℂ] SymFock H) =
    fockWeightOp (fun n : ℕ ↦ (n : ℂ)) := rfl

@[simp, grind =] theorem numberOp_apply (Ψ : (numberOp (H := H)).domain) (n : ℕ) :
    numberOp Ψ n = (n : ℂ) • (Ψ : SymFock H) n := rfl

/-- Summability characterization of `(numberOp (H := H)).domain`. -/
theorem mem_numberOp_domain_iff (Ψ : SymFock H) :
    Ψ ∈ (numberOp (H := H)).domain ↔ Summable (fun n : ℕ ↦ (n : ℝ) ^ 2 * ‖Ψ n‖ ^ 2) := by
  rw [numberOp_def, fockWeightOp_domain, mem_fockWeightDomain_iff_summable]
  exact summable_congr fun n ↦ by rw [Complex.norm_natCast]

/-- Self-adjointness of the bosonic number operator $N$. -/
theorem isSelfAdjoint_numberOp : IsSelfAdjoint (numberOp (H := H)) :=
  isSelfAdjoint_fockWeightOp_ofReal (fun n : ℕ ↦ (n : ℝ))

/-- Nonnegativity of the bosonic number operator $N$: $\mathrm{Re}\,\langle \Psi, N \Psi\rangle
\ge 0$. -/
theorem re_inner_numberOp_nonneg (Ψ : (numberOp (H := H)).domain) :
    0 ≤ (⟪(Ψ : SymFock H), numberOp Ψ⟫_ℂ).re :=
  re_inner_fockWeightOp_nonneg (fun n ↦ n.cast_nonneg) Ψ

/-- Nonnegativity of the bosonic number operator $N$ as a `LinearPMap.IsNonnegative` predicate. -/
theorem isNonnegative_numberOp : (numberOp (H := H)).IsNonnegative :=
  isNonnegative_fockWeightOp_ofReal (fun n ↦ n.cast_nonneg)

/-- Square-root number operator $N^{1/2}$ on `SymFock H`, multiplying sector $n$ by $\sqrt{n}$. -/
def numberOpSqrt : SymFock H →ₗ.[ℂ] SymFock H :=
  fockWeightOp (fun n : ℕ ↦ ((Real.sqrt (n : ℝ) : ℝ) : ℂ))

/-- Unfolding lemma for `numberOpSqrt`. -/
theorem numberOpSqrt_def : (numberOpSqrt : SymFock H →ₗ.[ℂ] SymFock H) =
    fockWeightOp (fun n : ℕ ↦ ((Real.sqrt (n : ℝ) : ℝ) : ℂ)) := rfl

@[simp, grind =] theorem numberOpSqrt_apply (Ψ : (numberOpSqrt (H := H)).domain) (n : ℕ) :
    numberOpSqrt Ψ n = ((Real.sqrt (n : ℝ) : ℝ) : ℂ) • (Ψ : SymFock H) n := rfl

/-- Summability characterization of `(numberOpSqrt (H := H)).domain`. -/
theorem mem_numberOpSqrt_domain_iff (Ψ : SymFock H) :
    Ψ ∈ (numberOpSqrt (H := H)).domain ↔ Summable (fun n : ℕ ↦ (n : ℝ) * ‖Ψ n‖ ^ 2) := by
  rw [numberOpSqrt_def, fockWeightOp_domain, mem_fockWeightDomain_iff_summable]
  exact summable_congr fun n ↦ by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt n.cast_nonneg]

/-- Norm-squared formula `‖numberOpSqrt Ψ‖ ^ 2 = ∑' n, n * ‖Ψ n‖ ^ 2`. -/
theorem norm_sq_numberOpSqrt (Ψ : (numberOpSqrt (H := H)).domain) :
    ‖numberOpSqrt Ψ‖ ^ 2 = ∑' n : ℕ, (n : ℝ) * ‖(Ψ : SymFock H) n‖ ^ 2 :=
  (norm_sq_fockWeightOp _ Ψ).trans <| tsum_congr fun n ↦ by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt n.cast_nonneg]

/-- Self-adjointness of `numberOpSqrt`. -/
theorem isSelfAdjoint_numberOpSqrt : IsSelfAdjoint (numberOpSqrt (H := H)) :=
  isSelfAdjoint_fockWeightOp_ofReal (fun n : ℕ ↦ Real.sqrt (n : ℝ))

/-- Nonnegativity of `numberOpSqrt`. -/
theorem isNonnegative_numberOpSqrt : (numberOpSqrt (H := H)).IsNonnegative :=
  isNonnegative_fockWeightOp_ofReal (fun _ ↦ Real.sqrt_nonneg _)

/-- Shifted square-root number operator $(N + 1)^{1/2}$ on `SymFock H`, multiplying sector $n$ by
$\sqrt{n + 1}$. Its domain coincides with `numberOpSqrt.domain`. -/
def numberOpShiftSqrt : SymFock H →ₗ.[ℂ] SymFock H :=
  fockWeightOp (fun n : ℕ ↦ ((Real.sqrt (n + 1 : ℝ) : ℝ) : ℂ))

/-- Unfolding lemma for `numberOpShiftSqrt`. -/
theorem numberOpShiftSqrt_def : (numberOpShiftSqrt : SymFock H →ₗ.[ℂ] SymFock H) =
    fockWeightOp (fun n : ℕ ↦ ((Real.sqrt (n + 1 : ℝ) : ℝ) : ℂ)) := rfl

@[simp, grind =] theorem numberOpShiftSqrt_apply (Ψ : (numberOpShiftSqrt (H := H)).domain) (n : ℕ) :
    numberOpShiftSqrt Ψ n = ((Real.sqrt (n + 1 : ℝ) : ℝ) : ℂ) • (Ψ : SymFock H) n := rfl

/-- Summability characterization of `(numberOpShiftSqrt (H := H)).domain`. -/
theorem mem_numberOpShiftSqrt_domain_iff (Ψ : SymFock H) :
    Ψ ∈ (numberOpShiftSqrt (H := H)).domain ↔
      Summable (fun n : ℕ ↦ ((n : ℝ) + 1) * ‖Ψ n‖ ^ 2) := by
  rw [numberOpShiftSqrt_def, fockWeightOp_domain, mem_fockWeightDomain_iff_summable]
  exact summable_congr fun n ↦ by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity)]

@[simp] theorem numberOpShiftSqrt_domain_eq_numberOpSqrt_domain :
    (numberOpShiftSqrt (H := H)).domain = (numberOpSqrt (H := H)).domain := by
  ext Ψ; rw [mem_numberOpShiftSqrt_domain_iff, mem_numberOpSqrt_domain_iff]
  have hψ : Summable (fun n : ℕ ↦ ‖Ψ n‖ ^ 2) := by
    simpa using (lp.memℓp Ψ).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
  exact ⟨fun h ↦ Summable.of_nonneg_of_le (fun _ ↦ by positivity)
    (fun _ ↦ mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)) h,
    fun h ↦ (h.add hψ).congr fun _ ↦ by ring⟩

/-- Norm-squared formula `‖numberOpShiftSqrt Ψ‖ ^ 2 = ∑' n, (n + 1) * ‖Ψ n‖ ^ 2`. -/
theorem norm_sq_numberOpShiftSqrt (Ψ : (numberOpShiftSqrt (H := H)).domain) :
    ‖numberOpShiftSqrt Ψ‖ ^ 2 = ∑' n : ℕ, ((n : ℝ) + 1) * ‖(Ψ : SymFock H) n‖ ^ 2 :=
  (norm_sq_fockWeightOp _ Ψ).trans <| tsum_congr fun n ↦ by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity)]

/-- Pythagorean identity `‖(N + 1)^{1/2} Ψ‖² = ‖N^{1/2} Ψ‖² + ‖Ψ‖²`. -/
theorem norm_sq_numberOpShiftSqrt_eq_add (Ψ : (numberOpSqrt (H := H)).domain) :
    ‖numberOpShiftSqrt (H := H) ⟨(Ψ : SymFock H),
      (numberOpShiftSqrt_domain_eq_numberOpSqrt_domain (H := H)).symm ▸ Ψ.property⟩‖ ^ 2 =
      ‖numberOpSqrt Ψ‖ ^ 2 + ‖(Ψ : SymFock H)‖ ^ 2 := by
  rw [norm_sq_numberOpShiftSqrt, norm_sq_numberOpSqrt]
  have hψ := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) (Ψ : SymFock H)
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hψ
  have hs1 := (mem_numberOpSqrt_domain_iff _).mp Ψ.property
  have hs2 : Summable (fun n : ℕ ↦ ‖(Ψ : SymFock H) n‖ ^ 2) := by
    simpa using (lp.memℓp (Ψ : SymFock H)).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
  rw [hψ, ← hs1.tsum_add hs2]; exact tsum_congr fun _ ↦ by ring

/-- Self-adjointness of `numberOpShiftSqrt`. -/
theorem isSelfAdjoint_numberOpShiftSqrt : IsSelfAdjoint (numberOpShiftSqrt (H := H)) :=
  isSelfAdjoint_fockWeightOp_ofReal (fun n : ℕ ↦ Real.sqrt (n + 1 : ℝ))

/-- Inclusion of domains `numberOp.domain ≤ numberOpSqrt.domain`. -/
theorem numberOp_domain_le_numberOpSqrt_domain :
    (numberOp (H := H)).domain ≤ (numberOpSqrt (H := H)).domain := fun Ψ hΨ ↦
  (mem_numberOpSqrt_domain_iff _).mpr <| Summable.of_nonneg_of_le (fun _ ↦ by positivity)
    (fun n ↦ by
      rcases n.eq_zero_or_pos with rfl | hn
      · simp
      · exact mul_le_mul_of_nonneg_right
          (by have h1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn; nlinarith) (sq_nonneg _))
    ((mem_numberOp_domain_iff _).mp hΨ)

/-- Every coherent vector `expVec f` lies in `fockWeightDomain w` whenever `w` grows at most
exponentially (`‖w n‖ ≤ C * R ^ n`). -/
theorem expVec_mem_fockWeightDomain_of_exp_bound {w : ℕ → ℂ} {C R : ℝ}
    (hw : ∀ n : ℕ, ‖w n‖ ≤ C * R ^ n) (f : H) : expVec f ∈ fockWeightDomain w := by
  rw [mem_fockWeightDomain_iff_summable]
  have hmajor : Summable (fun n : ℕ ↦ C ^ 2 * ((R ^ 2 * ‖f‖ ^ 2) ^ n / (n.factorial : ℝ))) :=
    ((NormedSpace.expSeries_div_hasSum_exp (R ^ 2 * ‖f‖ ^ 2)).summable).mul_left (C ^ 2)
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) hmajor
  have hpos : (0 : ℝ) < n.factorial := Nat.cast_pos.mpr n.factorial_pos
  rw [expVec_apply, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), norm_symPow, mul_pow, inv_pow,
    Real.sq_sqrt hpos.le]
  have hw2 : ‖w n‖ ^ 2 ≤ C ^ 2 * (R ^ 2) ^ n := by
    have h1 := pow_le_pow_left₀ (norm_nonneg (w n)) (hw n) 2
    rwa [mul_pow, ← pow_mul, mul_comm n 2, pow_mul] at h1
  calc
    ‖w n‖ ^ 2 * ((n.factorial : ℝ)⁻¹ * (‖f‖ ^ n) ^ 2)
      ≤ (C ^ 2 * (R ^ 2) ^ n) * ((n.factorial : ℝ)⁻¹ * (‖f‖ ^ 2) ^ n) := by
        rw [← pow_mul, mul_comm n 2, pow_mul]; gcongr
    _ = C ^ 2 * ((R ^ 2 * ‖f‖ ^ 2) ^ n / (n.factorial : ℝ)) := by
        rw [mul_pow, div_eq_inv_mul]; ring

/-- Every coherent vector `expVec f` belongs to `numberOp.domain`. -/
theorem expVec_mem_numberOp_domain (f : H) : expVec f ∈ (numberOp (H := H)).domain := by
  rw [numberOp_def, fockWeightOp_domain]
  refine expVec_mem_fockWeightDomain_of_exp_bound (C := 1) (R := 2) (fun n ↦ ?_) f
  rw [one_mul, Complex.norm_natCast]; exact_mod_cast (Nat.lt_two_pow_self (n := n)).le

/-- Every coherent vector `expVec f` belongs to `numberOpSqrt.domain`. -/
theorem expVec_mem_numberOpSqrt_domain (f : H) : expVec f ∈ (numberOpSqrt (H := H)).domain :=
  numberOp_domain_le_numberOpSqrt_domain (expVec_mem_numberOp_domain f)

/-- Every coherent vector `expVec f` belongs to `numberOpShiftSqrt.domain`. -/
theorem expVec_mem_numberOpShiftSqrt_domain (f : H) :
    expVec f ∈ (numberOpShiftSqrt (H := H)).domain :=
  (numberOpShiftSqrt_domain_eq_numberOpSqrt_domain (H := H)).symm ▸ expVec_mem_numberOpSqrt_domain f

theorem fockWeightOp_ofReal_eq_lpDirectSum (w : ℕ → ℝ) :
    fockWeightOp (H := H) (fun n ↦ (w n : ℂ)) =
      lpDirectSum (fun n : ℕ ↦
        ((((w n : ℂ) • .id ℂ (SymSector H n) : SymSector H n →L[ℂ] SymSector H n) :
          SymSector H n →ₗ[ℂ] SymSector H n).toPMap ⊤)) := by
  have hdom : (fockWeightOp (H := H) (fun n ↦ (w n : ℂ))).domain =
      (lpDirectSum (fun n : ℕ ↦
        ((((w n : ℂ) • .id ℂ (SymSector H n) : SymSector H n →L[ℂ] SymSector H n) :
          SymSector H n →ₗ[ℂ] SymSector H n).toPMap ⊤))).domain := by
    ext Ψ
    rw [fockWeightOp_domain, mem_fockWeightDomain_iff, lpDirectSum_domain,
      mem_lpDirectSumDomain_iff, memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    exact ⟨fun h ↦ ⟨fun _ ↦ Submodule.mem_top, h⟩, fun ⟨_, h⟩ ↦ h⟩
  refine LinearPMap.ext hdom fun Ψ h₁ h₂ ↦ lp.ext <| funext fun n ↦ rfl

/-- Fractional powers of `numberOp` equal `fockWeightOp (fun n ↦ ((n : ℝ) ^ p : ℂ))`. -/
theorem rpow_numberOp_eq (p : ℝ) :
    (numberOp (H := H)).rpow isSelfAdjoint_numberOp isNonnegative_numberOp p =
      fockWeightOp (fun n : ℕ ↦ (((n : ℝ) ^ p : ℝ) : ℂ)) := by
  have heq : numberOp (H := H) =
      lpDirectSum (fun n : ℕ ↦ ((((n : ℂ) • .id ℂ (SymSector H n) :
        SymSector H n →L[ℂ] SymSector H n) : SymSector H n →ₗ[ℂ] SymSector H n).toPMap ⊤)) := by
    rw [numberOp_def]
    simpa only [Complex.ofReal_natCast] using
      fockWeightOp_ofReal_eq_lpDirectSum (fun n : ℕ ↦ (n : ℝ))
  have hsa : ∀ n : ℕ, IsSelfAdjoint ((((n : ℂ) • .id ℂ (SymSector H n) :
      SymSector H n →L[ℂ] SymSector H n) : SymSector H n →ₗ[ℂ] SymSector H n).toPMap ⊤) :=
    fun n ↦ LinearPMap.isSelfAdjoint_toPMap_top (by
      rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint, map_smulₛₗ,
        ContinuousLinearMap.adjoint_id, map_natCast])
  have hnn : ∀ n : ℕ, ((((n : ℂ) • .id ℂ (SymSector H n) : SymSector H n →L[ℂ] SymSector H n) :
      SymSector H n →ₗ[ℂ] SymSector H n).toPMap ⊤).IsNonnegative :=
    fun n ↦ by
      rw [LinearPMap.isNonnegative_iff]; intro φ
      change 0 ≤ (⟪(φ : SymSector H n), (n : ℂ) • (φ : SymSector H n)⟫_ℂ).re
      rw [inner_smul_right, inner_self_eq_ofReal_norm_sq, ← Complex.ofReal_natCast,
        ← Complex.ofReal_mul, Complex.ofReal_re]; positivity
  refine (rpow_congr_op heq isSelfAdjoint_numberOp isNonnegative_numberOp
    (isSelfAdjoint_lpDirectSum hsa) (isNonnegative_lpDirectSum hnn) p).trans ?_
  rw [rpow_lpDirectSum hsa hnn p, fockWeightOp_ofReal_eq_lpDirectSum]
  congr 1; funext n
  simpa only [Complex.ofReal_natCast] using
    rpow_scalar_toPMap_top (H := SymSector H n) (Nat.cast_nonneg n) p

/-- Spectral `(numberOp) ^ (1 / 2)` coincides with `numberOpSqrt`. -/
theorem numberOp_rpow_half_eq_numberOpSqrt :
    (numberOp (H := H)).rpow isSelfAdjoint_numberOp isNonnegative_numberOp (1 / 2) =
      numberOpSqrt := by
  rw [rpow_numberOp_eq, numberOpSqrt_def]
  congr 1; funext n; simp [Real.sqrt_eq_rpow]

/-- Fractional powers of `numberOp.addBounded 1` equal
`fockWeightOp (fun n ↦ ((n + 1 : ℝ) ^ p : ℂ))`. -/
theorem rpow_numberOp_addBounded_one_eq (p : ℝ) :
    ((numberOp (H := H)).addBounded 1).rpow
      ((numberOp (H := H)).isSelfAdjoint_addBounded isSelfAdjoint_numberOp (IsSelfAdjoint.one _))
      ((numberOp (H := H)).isNonnegative_addBounded isNonnegative_numberOp zero_le_one) p =
      fockWeightOp (fun n : ℕ ↦ ((((n + 1 : ℝ) ^ p : ℝ) : ℂ))) := by
  let Tsec := fun n : ℕ ↦
    (((((n + 1 : ℝ) : ℂ) • .id ℂ (SymSector H n) : SymSector H n →L[ℂ] SymSector H n) :
      SymSector H n →ₗ[ℂ] SymSector H n).toPMap ⊤)
  have heq : (numberOp (H := H)).addBounded 1 = lpDirectSum Tsec := by
    have h1 : numberOp (H := H) =
        lpDirectSum (fun n : ℕ ↦ ((((n : ℂ) • .id ℂ (SymSector H n) :
          SymSector H n →L[ℂ] SymSector H n) : SymSector H n →ₗ[ℂ] SymSector H n).toPMap ⊤)) := by
      rw [numberOp_def]
      simpa only [Complex.ofReal_natCast] using
        fockWeightOp_ofReal_eq_lpDirectSum (H := H) (fun n : ℕ ↦ (n : ℝ))
    rw [h1, addBounded_one_lpDirectSum]; congr 1; funext n
    refine LinearPMap.ext (LinearPMap.addBounded_domain _ 1) fun φ _ _ ↦ ?_
    rw [LinearPMap.addBounded_apply, one_apply_eq_self]
    change ((n : ℝ) : ℂ) • (φ : SymSector H n) + (φ : SymSector H n) = ((n + 1 : ℝ) : ℂ) • φ
    push_cast; rw [add_smul, one_smul]
  have hsa : ∀ n, IsSelfAdjoint (Tsec n) := fun n ↦ LinearPMap.isSelfAdjoint_toPMap_top (by
    rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint, map_smulₛₗ,
      ContinuousLinearMap.adjoint_id, Complex.conj_ofReal])
  have hnn : ∀ n, (Tsec n).IsNonnegative := fun n ↦ by
    rw [LinearPMap.isNonnegative_iff]; intro φ
    change 0 ≤ (⟪(φ : SymSector H n), ((n + 1 : ℝ) : ℂ) • (φ : SymSector H n)⟫_ℂ).re
    rw [inner_smul_right, inner_self_eq_ofReal_norm_sq, ← Complex.ofReal_mul,
      Complex.ofReal_re]; positivity
  refine (rpow_congr_op heq _ _ (isSelfAdjoint_lpDirectSum hsa)
    (isNonnegative_lpDirectSum hnn) p).trans ?_
  rw [rpow_lpDirectSum hsa hnn p, fockWeightOp_ofReal_eq_lpDirectSum]
  congr 1; funext n
  exact rpow_scalar_toPMap_top (H := SymSector H n) (by positivity : (0 : ℝ) ≤ n + 1) p

/-- Spectral `(numberOp + 1) ^ (1 / 2)` coincides with `numberOpShiftSqrt`. -/
theorem numberOp_addBounded_one_rpow_half_eq_numberOpShiftSqrt :
    ((numberOp (H := H)).addBounded 1).rpow
      ((numberOp (H := H)).isSelfAdjoint_addBounded isSelfAdjoint_numberOp (IsSelfAdjoint.one _))
      ((numberOp (H := H)).isNonnegative_addBounded isNonnegative_numberOp zero_le_one) (1 / 2) =
      numberOpShiftSqrt := by
  rw [rpow_numberOp_addBounded_one_eq, numberOpShiftSqrt_def]
  congr 1; funext n; simp [Real.sqrt_eq_rpow]

/-- Every coherent vector `expVec f` belongs to `dom((N + 1)^p)` for all `p : ℝ`. -/
theorem expVec_mem_numberOp_addBounded_one_rpow_domain (p : ℝ) (f : H) :
    expVec f ∈ (((numberOp (H := H)).addBounded 1).rpow
      ((numberOp (H := H)).isSelfAdjoint_addBounded isSelfAdjoint_numberOp (IsSelfAdjoint.one _))
      ((numberOp (H := H)).isNonnegative_addBounded
        isNonnegative_numberOp zero_le_one) p).domain := by
  rw [rpow_numberOp_addBounded_one_eq, fockWeightOp_domain]
  by_cases hp : p ≤ 0
  · refine expVec_mem_fockWeightDomain_of_exp_bound (C := 1) (R := 1) (fun n ↦ ?_) f
    rw [one_pow, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]) hp
  · push Not at hp
    let k : ℕ := Nat.ceil p
    refine expVec_mem_fockWeightDomain_of_exp_bound (C := 1) (R := (2 : ℝ) ^ k) (fun n ↦ ?_) f
    rw [one_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _), ← pow_mul, mul_comm k n, pow_mul]
    have h1 : ((n : ℝ) + 1) ^ p ≤ ((n : ℝ) + 1) ^ (k : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)])
        (Nat.le_ceil p)
    have h2 : ((n : ℝ) + 1) ^ (k : ℝ) = ((n : ℝ) + 1) ^ k := Real.rpow_natCast _ k
    have h3 : (n : ℝ) + 1 ≤ (2 : ℝ) ^ n := by exact_mod_cast Nat.lt_two_pow_self (n := n)
    exact h1.trans (h2 ▸ pow_le_pow_left₀ (by positivity) h3 k)

/-- Maximal domain of the sector-wise differential second quantization $\mathrm{d}\Gamma(A)$. -/
def dGammaBoundedDomain (A : H →L[ℂ] H) : Submodule ℂ (SymFock H) :=
  fockSectorDomain (fun n ↦ dGammaSector n A)

/-- Unbounded sector-wise differential second quantization $\mathrm{d}\Gamma(A)$ on `SymFock H`. -/
def dGammaBounded (A : H →L[ℂ] H) : SymFock H →ₗ.[ℂ] SymFock H :=
  fockSectorOp (fun n ↦ dGammaSector n A)

@[simp, grind =]
theorem dGammaBounded_domain (A : H →L[ℂ] H) : (dGammaBounded A).domain = dGammaBoundedDomain A :=
  rfl

@[simp, grind =]
theorem dGammaBounded_apply (A : H →L[ℂ] H) (Ψ : (dGammaBounded A).domain) (n : ℕ) :
    dGammaBounded A Ψ n = dGammaSector n A ((Ψ : SymFock H) n) := rfl

/-- Inclusion of domains `numberOp.domain ≤ (dGammaBounded A).domain` for any bounded `A`. -/
theorem numberOp_domain_le_dGammaBounded_domain (A : H →L[ℂ] H) :
    (numberOp (H := H)).domain ≤ (dGammaBounded A).domain := by
  intro Ψ hΨ
  change Memℓp (fun n : ℕ ↦ dGammaSector n A (Ψ n)) 2
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun n ↦ ?_)
    (((mem_numberOp_domain_iff _).mp hΨ).mul_left (‖A‖ ^ 2))
  have hle : ‖dGammaSector n A (Ψ n)‖ ≤ (n : ℝ) * ‖A‖ * ‖Ψ n‖ :=
    (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (norm_dGammaSector_le n A) (norm_nonneg _))
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hle 2
  linarith [show ((n : ℝ) * ‖A‖ * ‖Ψ n‖) ^ 2 = ‖A‖ ^ 2 * ((n : ℝ) ^ 2 * ‖Ψ n‖ ^ 2) by ring]

end WeightAndNumber

/-! ### 3. First-Factor Tensor Actions and Energy-Weighted Sector Bounds -/

section FirstFactor

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Action of `R : H →L[ℂ] H` on the first tensor factor of `TensorPow H (m + 1)`. -/
def firstMap (m : ℕ) (R : H →L[ℂ] H) : TensorPow H (m + 1) →L[ℂ] TensorPow H (m + 1) :=
  TensorPow.liftSucc m
    ((TensorPow.succIncl m).toContinuousLinearMap ∘L R.rTensor (TensorPow H m))

@[simp] theorem firstMap_tmul (m : ℕ) (R : H →L[ℂ] H) (v : H) (ψ : TensorPow H m) :
    firstMap m R (TensorPow.succIncl m (v ⊗ₜ[ℂ] ψ)) =
      TensorPow.succIncl m (R v ⊗ₜ[ℂ] ψ) := by
  simp [firstMap]

@[simp] theorem firstMap_purePow (m : ℕ) (R : H →L[ℂ] H) (f : H) :
    firstMap m R (TensorPow.purePow (m + 1) f) =
      TensorPow.succIncl m (R f ⊗ₜ[ℂ] TensorPow.purePow m f) :=
  firstMap_tmul m R f (TensorPow.purePow m f)

/-- Operator-norm bound `‖firstMap m R‖ ≤ ‖R‖`. -/
theorem norm_firstMap_le (m : ℕ) (R : H →L[ℂ] H) : ‖firstMap m R‖ ≤ ‖R‖ :=
  (TensorPow.norm_liftSucc_le m _).trans <| (ContinuousLinearMap.opNorm_comp_le _ _).trans <|
    (mul_le_mul (LinearIsometry.norm_toContinuousLinearMap_le _)
      (ContinuousLinearMap.norm_rTensor_le (TensorPow H m) R)
      (norm_nonneg (R.rTensor (TensorPow H m))) zero_le_one).trans_eq (one_mul _)

/-- Action of `S : TensorPow H m →L[ℂ] TensorPow H m` on the tail factors of
`TensorPow H (m + 1)`. -/
def idTensorMap (m : ℕ) (S : TensorPow H m →L[ℂ] TensorPow H m) :
    TensorPow H (m + 1) →L[ℂ] TensorPow H (m + 1) :=
  TensorPow.liftSucc m ((TensorPow.succIncl m).toContinuousLinearMap ∘L S.lTensor H)

@[simp] theorem idTensorMap_tmul (m : ℕ) (S : TensorPow H m →L[ℂ] TensorPow H m)
    (v : H) (ψ : TensorPow H m) :
    idTensorMap m S (TensorPow.succIncl m (v ⊗ₜ[ℂ] ψ)) =
      TensorPow.succIncl m (v ⊗ₜ[ℂ] S ψ) := by
  simp [idTensorMap]

/-- Operator-norm bound `‖idTensorMap m S‖ ≤ ‖S‖`. -/
theorem norm_idTensorMap_le (m : ℕ) (S : TensorPow H m →L[ℂ] TensorPow H m) :
    ‖idTensorMap m S‖ ≤ ‖S‖ :=
  (TensorPow.norm_liftSucc_le m _).trans <| (ContinuousLinearMap.opNorm_comp_le _ _).trans <|
    (mul_le_mul (LinearIsometry.norm_toContinuousLinearMap_le _)
      (ContinuousLinearMap.norm_lTensor_le H S)
      (norm_nonneg (S.lTensor H)) zero_le_one).trans_eq (one_mul _)

private lemma ext_succIncl {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {m : ℕ} {S T : TensorPow H (m + 1) →L[ℂ] F}
    (h : ∀ (v : H) (ψ : TensorPow H m),
      S (TensorPow.succIncl m (v ⊗ₜ[ℂ] ψ)) = T (TensorPow.succIncl m (v ⊗ₜ[ℂ] ψ))) : S = T := by
  refine ContinuousLinearMap.ext fun z ↦
    (TensorPow.denseRange_succIncl (H := H) m).induction_on z
      (isClosed_eq S.continuous T.continuous) fun x ↦ ?_
  change (S ∘L (TensorPow.succIncl m).toContinuousLinearMap) x =
    (T ∘L (TensorPow.succIncl m).toContinuousLinearMap) x
  exact DFunLike.congr_fun (TensorProduct.ext' h) x

/-- Functoriality `firstMap m (S ∘L R) = firstMap m S ∘L firstMap m R`. -/
theorem firstMap_comp (m : ℕ) (S R : H →L[ℂ] H) :
    firstMap m (S ∘L R) = firstMap m S ∘L firstMap m R :=
  ext_succIncl fun v ψ ↦ by simp

/-- Intertwining
`firstMap m R ∘L mapPow P (m + 1) = idTensorMap m (mapPow P m) ∘L firstMap m (R ∘L P)`. -/
theorem firstMap_comp_mapPow (m : ℕ) (R P : H →L[ℂ] H) :
    firstMap m R ∘L TensorPow.mapPow P (m + 1) =
      idTensorMap m (TensorPow.mapPow P m) ∘L firstMap m (R ∘L P) :=
  ext_succIncl fun v ψ ↦ by simp

/-- Contraction identity `contractFirst m (R.adjoint u) = contractFirst m u ∘L firstMap m R`. -/
theorem contractFirst_comp_firstMap [CompleteSpace H] (m : ℕ) (R : H →L[ℂ] H) (u : H) :
    TensorPow.contractFirst m (R.adjoint u) = TensorPow.contractFirst m u ∘L firstMap m R :=
  ext_succIncl fun v ψ ↦ by simp [ContinuousLinearMap.adjoint_inner_left]

/-- Exact quadratic-form identity on `SymSector H (m + 1)`:
`⟪ψ, dGammaSector (m + 1) (R.adjoint ∘L R) φ⟫_ℂ = (m + 1) * ⟪firstMap m R ψ, firstMap m R φ⟫_ℂ`. -/
theorem inner_dGammaSector_comp_adjoint_self [CompleteSpace H] (R : H →L[ℂ] H) (m : ℕ)
    (ψ φ : SymSector H (m + 1)) :
    ⟪ψ, dGammaSector (m + 1) (R.adjoint ∘L R) φ⟫_ℂ =
      ((m + 1 : ℕ) : ℂ) * ⟪firstMap m R (ψ : TensorPow H (m + 1)),
        firstMap m R (φ : TensorPow H (m + 1))⟫_ℂ := by
  have h1 : ∀ f g : H,
      ⟪symPow (m + 1) f, dGammaSector (m + 1) (R.adjoint ∘L R) (symPow (m + 1) g)⟫_ℂ =
        ((m + 1 : ℕ) : ℂ) * ⟪firstMap m R (symPow (m + 1) f : TensorPow H (m + 1)),
          firstMap m R (symPow (m + 1) g : TensorPow H (m + 1))⟫_ℂ := fun f g ↦ by
    have hpos : (0 : ℝ) < (m + 1 : ℝ) := by positivity
    have hsqrt_ne : ((Real.sqrt (m + 1 : ℝ) : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr hpos).ne'
    have hmul : ((Real.sqrt (m + 1 : ℝ) : ℝ) : ℂ) * (((Real.sqrt (m + 1 : ℝ))⁻¹ : ℝ) : ℂ) = 1 := by
      push_cast; exact mul_inv_cancel₀ hsqrt_ne
    have hBg : dGammaSector (m + 1) (R.adjoint ∘L R) (symPow (m + 1) g) =
        ((Real.sqrt (m + 1 : ℝ) : ℝ) : ℂ) •
          createSector m ((R.adjoint ∘L R) g) (symPow m g) := by
      rw [dGammaSector_symPow, createSector_symPow, smul_smul, hmul, one_smul]
    have hsq : ((Real.sqrt (m + 1 : ℝ) : ℝ) : ℂ) * ((Real.sqrt (m + 1 : ℝ) : ℝ) : ℂ) =
        ((m + 1 : ℕ) : ℂ) := by
      push_cast; exact_mod_cast Real.mul_self_sqrt hpos.le
    rw [hBg, inner_smul_right, inner_createSector_right, annihilSector_symPow, inner_smul_left,
      inner_symPow]
    simp only [map_mul, Complex.conj_ofReal]
    rw [← mul_assoc, ← mul_assoc, hsq]
    simp only [coe_symPow, firstMap_purePow, LinearIsometry.inner_map_map,
      TensorProduct.inner_tmul, TensorPow.inner_purePow, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.adjoint_inner_right, inner_conj_symm]
    ring
  have h2 : ∀ f : H,
      ⟪ψ, dGammaSector (m + 1) (R.adjoint ∘L R) (symPow (m + 1) f)⟫_ℂ =
        ((m + 1 : ℕ) : ℂ) * ⟪firstMap m R (ψ : TensorPow H (m + 1)),
          firstMap m R (symPow (m + 1) f : TensorPow H (m + 1))⟫_ℂ := fun f ↦ by
    refine Set.EqOn.closure (f := fun χ : SymSector H (m + 1) ↦
        ⟪χ, dGammaSector (m + 1) (R.adjoint ∘L R) (symPow (m + 1) f)⟫_ℂ)
      (g := fun χ : SymSector H (m + 1) ↦ ((m + 1 : ℕ) : ℂ) *
        ⟪firstMap m R (χ : TensorPow H (m + 1)),
          firstMap m R (symPow (m + 1) f : TensorPow H (m + 1))⟫_ℂ)
      (fun χ hχ ↦ Submodule.span_induction (by rintro _ ⟨g, rfl⟩; exact h1 g f) (by simp)
        (fun a b _ _ ha hb ↦ by
          dsimp only at ha hb ⊢
          rw [inner_add_left, Submodule.coe_add, map_add, inner_add_left, mul_add, ha, hb])
        (fun c a _ ha ↦ by
          dsimp only at ha ⊢
          rw [inner_smul_left, Submodule.coe_smul, map_smul, inner_smul_left, ha]; ring) hχ)
      (continuous_id.inner continuous_const)
      (continuous_const.mul ((firstMap m R).continuous.comp continuous_subtypeVal |>.inner
        continuous_const))
      (dense_span_range_symPow (m + 1) ψ)
  refine Set.EqOn.closure (f := fun χ : SymSector H (m + 1) ↦
      ⟪ψ, dGammaSector (m + 1) (R.adjoint ∘L R) χ⟫_ℂ)
    (g := fun χ : SymSector H (m + 1) ↦ ((m + 1 : ℕ) : ℂ) *
      ⟪firstMap m R (ψ : TensorPow H (m + 1)),
        firstMap m R (χ : TensorPow H (m + 1))⟫_ℂ)
    (fun χ hχ ↦ Submodule.span_induction (by rintro _ ⟨f, rfl⟩; exact h2 f) (by simp)
      (fun a b _ _ ha hb ↦ by
        dsimp only at ha hb ⊢
        rw [map_add, inner_add_right, Submodule.coe_add, map_add, inner_add_right, mul_add,
          ha, hb])
      (fun c a _ ha ↦ by
        dsimp only at ha ⊢
        rw [map_smul, inner_smul_right, Submodule.coe_smul, map_smul, inner_smul_right, ha]
        ring) hχ)
    (continuous_const.inner (dGammaSector (m + 1) (R.adjoint ∘L R)).continuous)
    (continuous_const.mul (continuous_const.inner
      ((firstMap m R).continuous.comp continuous_subtypeVal)))
    (dense_span_range_symPow (m + 1) φ)

/-- Exact real quadratic-form formula
`Re ⟪φ, dGammaSector (m + 1) (R.adjoint ∘L R) φ⟫ = (m + 1) * ‖firstMap m R φ‖ ^ 2`. -/
theorem re_inner_dGammaSector_comp_adjoint_self [CompleteSpace H] (R : H →L[ℂ] H) (m : ℕ)
    (φ : SymSector H (m + 1)) :
    (⟪φ, dGammaSector (m + 1) (R.adjoint ∘L R) φ⟫_ℂ).re =
      ((m + 1 : ℕ) : ℝ) * ‖firstMap m R (φ : TensorPow H (m + 1))‖ ^ 2 := by
  rw [inner_dGammaSector_comp_adjoint_self, inner_self_eq_ofReal_norm_sq, ← Complex.ofReal_natCast,
    ← Complex.ofReal_mul, Complex.ofReal_re]

/-- Energy-weighted sector annihilation bound:
`‖annihilSector m (R.adjoint u) φ‖ ^ 2 ≤ ‖u‖ ^ 2 * Re ⟪φ, dGammaSector (m + 1) (R† ∘L R) φ⟫`. -/
theorem norm_sq_annihilSector_adjoint_le [CompleteSpace H] (m : ℕ) (R : H →L[ℂ] H) (u : H)
    (φ : SymSector H (m + 1)) :
    ‖annihilSector m (R.adjoint u) φ‖ ^ 2 ≤
      ‖u‖ ^ 2 * (⟪φ, dGammaSector (m + 1) (R.adjoint ∘L R) φ⟫_ℂ).re := by
  rw [re_inner_dGammaSector_comp_adjoint_self]
  have hnorm : ‖annihilSector m (R.adjoint u) φ‖ =
      Real.sqrt (m + 1 : ℝ) *
        ‖TensorPow.contractFirst m u (firstMap m R (φ : TensorPow H (m + 1)))‖ := by
    rw [show ‖annihilSector m (R.adjoint u) φ‖ =
        ‖((annihilSector m (R.adjoint u) φ : SymSector H m) : TensorPow H m)‖ from rfl,
      annihilSector_def, contractFirst_comp_firstMap, ContinuousLinearMap.comp_apply,
      norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  rw [hnorm, mul_pow, Real.sq_sqrt (by positivity)]
  have hc : ‖TensorPow.contractFirst m u (firstMap m R (φ : TensorPow H (m + 1)))‖ ≤
      ‖u‖ * ‖firstMap m R (φ : TensorPow H (m + 1))‖ :=
    (TensorPow.contractFirst m u).le_opNorm _ |>.trans
      (mul_le_mul_of_nonneg_right (TensorPow.norm_contractFirst_le m u) (norm_nonneg _))
  have hc2 := pow_le_pow_left₀ (norm_nonneg _) hc 2
  rw [mul_pow] at hc2
  push_cast
  calc
    ((m : ℝ) + 1) * ‖TensorPow.contractFirst m u (firstMap m R (φ : TensorPow H (m + 1)))‖ ^ 2
      ≤ ((m : ℝ) + 1) * (‖u‖ ^ 2 * ‖firstMap m R (φ : TensorPow H (m + 1))‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hc2 (by positivity)
    _ = ‖u‖ ^ 2 * (((m : ℝ) + 1) * ‖firstMap m R (φ : TensorPow H (m + 1))‖ ^ 2) := by ring

end FirstFactor

end SymmetricFock

end
