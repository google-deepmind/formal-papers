module

public import PaperLib.InformationTheory.QuantumEntropy.SeparableCone

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bipartite Separable State-Effect Spaces and Pure-Product Overlap Rigidity

This module constructs the bipartite separable and maximal tensor state-effect spaces on
`Matrix.HermFrobenius (m × n)` and proves both the operational dimension formula and the
pure-product distinguishability overlap bound under standard Lean axioms:

1. **Bipartite separable and maximal state-effect spaces** (`QuantumInformation.sepTheory`,
   `QuantumInformation.maxSepTheory`): pairing `sepProperCone m n` and `maxSepProperCone m n` with
   the bipartite unit `hermUnit (m × n)` and proving `sepTheory_hasOperationalDim` equal to
   `Fintype.card m * Fintype.card n`.
2. **Pure-product distinguishability overlap bound**
   (`QuantumInformation.sepEffect_pureProduct_overlap_le_one`): if an effect `E` in
   `sepTheory m n` accepts `ψ₁ ψ₁ᴴ ⊗ₖ φ₁ φ₁ᴴ` with probability `1` and `ψ₂ ψ₂ᴴ ⊗ₖ φ₂ φ₂ᴴ` with
   probability `0`, then `‖star ψ₁ ⬝ᵥ ψ₂‖ ^ 2 + ‖star φ₁ ⬝ᵥ φ₂‖ ^ 2 ≤ 1`, attained on two qubits
   (`exists_sepEffect_pureProduct_overlap_eq_one`).

## Main declarations

- `QuantumInformation.sepTheory`, `QuantumInformation.maxSepTheory`,
  `QuantumInformation.sepTheory_hasOperationalDim`.
- `QuantumInformation.sepEffect_pureProduct_overlap_le_one`,
  `QuantumInformation.exists_sepEffect_pureProduct_overlap_eq_one`.

## References

* Sahil Gopalkrishna Naik, Edwin Peter Lobo, Samrat Sen, Ramkrishna Patra, Mir Alimuddin, et
  al., *Composition of multipartite quantum systems: perspective from time-like paradigm*,
  arXiv:2107.08675 (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Complex Matrix
open scoped ComplexOrder InnerProductSpace Kronecker

namespace QuantumInformation

/-! ### 1. Bipartite separable and maximal state-effect spaces -/

/-- The bipartite separable state-effect space on `Matrix.HermFrobenius (m × n)`, with separable
state cone `sepProperCone m n` and dual effect cone `maxSepProperCone m n`. -/
def sepTheory (m n : Type*) [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] :
    StateEffectSpace (Matrix.HermFrobenius (m × n)) :=
  StateEffectSpace.ofProperCone (sepProperCone m n) (hermUnit (m × n))
    ((maxSepProperCone_def m n) ▸
      hermPsdCone_le_maxSepProperCone m n (hermUnit_mem_hermPsdCone (m × n)))

/-- Definitional expansion of `QuantumInformation.sepTheory`. -/
theorem sepTheory_def (m n : Type*) [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] :
    sepTheory m n = StateEffectSpace.ofProperCone (sepProperCone m n) (hermUnit (m × n))
      ((maxSepProperCone_def m n) ▸
        hermPsdCone_le_maxSepProperCone m n (hermUnit_mem_hermPsdCone (m × n))) := by
  rfl

/-- The maximal tensor state-effect space on `Matrix.HermFrobenius (m × n)`, with state cone
`maxSepProperCone m n` and separable effect cone `sepProperCone m n`. -/
def maxSepTheory (m n : Type*) [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] :
    StateEffectSpace (Matrix.HermFrobenius (m × n)) :=
  StateEffectSpace.ofProperCone (maxSepProperCone m n) (hermUnit (m × n))
    ((innerDual_maxSepProperCone m n).symm ▸
      mem_sepProperCone_iff.mpr (hermKronecker_unit m n ▸ hermKronecker_mem_sepConvexCone
        (hermUnit_mem_hermPsdCone m) (hermUnit_mem_hermPsdCone n)))

/-- Definitional expansion of `QuantumInformation.maxSepTheory`. -/
theorem maxSepTheory_def (m n : Type*) [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] :
    maxSepTheory m n = StateEffectSpace.ofProperCone (maxSepProperCone m n) (hermUnit (m × n))
      ((innerDual_maxSepProperCone m n).symm ▸
        mem_sepProperCone_iff.mpr (hermKronecker_unit m n ▸ hermKronecker_mem_sepConvexCone
          (hermUnit_mem_hermPsdCone m) (hermUnit_mem_hermPsdCone n))) := by
  rfl

/-- The state cone of `sepTheory m n` is `sepProperCone m n`. -/
@[simp]
theorem sepTheory_stateCone (m n : Type*) [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] :
    (sepTheory m n).stateCone = sepProperCone m n := by
  rw [sepTheory_def, StateEffectSpace.ofProperCone_stateCone]

/-- The unit effect of `sepTheory m n` is `hermUnit (m × n)`. -/
@[simp]
theorem sepTheory_unit (m n : Type*) [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] :
    (sepTheory m n).unit = hermUnit (m × n) := by
  rw [sepTheory_def, StateEffectSpace.ofProperCone_unit]

/-- Membership in the effect cone of `sepTheory m n` is membership in `maxSepProperCone m n`. -/
@[simp]
theorem mem_sepTheory_effectCone_iff {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {E : Matrix.HermFrobenius (m × n)} :
    E ∈ (sepTheory m n).effectCone ↔ E ∈ maxSepProperCone m n := by
  rw [sepTheory_def, StateEffectSpace.mem_ofProperCone_effectCone_iff, ← maxSepProperCone_def]

/-- Effects in `sepTheory m n` are elements `E` with `E ∈ maxSepProperCone m n` and
`hermUnit (m × n) - E ∈ maxSepProperCone m n`. -/
theorem sepTheory_isEffect_iff {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {E : Matrix.HermFrobenius (m × n)} :
    (sepTheory m n).IsEffect E ↔
      E ∈ maxSepProperCone m n ∧ hermUnit (m × n) - E ∈ maxSepProperCone m n := by
  rw [StateEffectSpace.isEffect_iff, mem_sepTheory_effectCone_iff, mem_sepTheory_effectCone_iff,
    sepTheory_unit]

/-- The state cone of `maxSepTheory m n` is `maxSepProperCone m n`. -/
@[simp]
theorem maxSepTheory_stateCone (m n : Type*) [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] :
    (maxSepTheory m n).stateCone = maxSepProperCone m n := by
  rw [maxSepTheory_def, StateEffectSpace.ofProperCone_stateCone]

/-- The unit effect of `maxSepTheory m n` is `hermUnit (m × n)`. -/
@[simp]
theorem maxSepTheory_unit (m n : Type*) [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] :
    (maxSepTheory m n).unit = hermUnit (m × n) := by
  rw [maxSepTheory_def, StateEffectSpace.ofProperCone_unit]

/-- Membership in the effect cone of `maxSepTheory m n` is membership in `sepProperCone m n`. -/
@[simp]
theorem mem_maxSepTheory_effectCone_iff {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {E : Matrix.HermFrobenius (m × n)} :
    E ∈ (maxSepTheory m n).effectCone ↔ E ∈ sepProperCone m n := by
  rw [maxSepTheory_def, StateEffectSpace.mem_ofProperCone_effectCone_iff,
    innerDual_maxSepProperCone]

private lemma inner_unit_smul_unit_sub_mem_sepProperCone
    {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {Y : Matrix.HermFrobenius (m × n)} (hY : Y ∈ sepProperCone m n) :
    ⟪hermUnit (m × n), Y⟫_ℝ • hermUnit (m × n) - Y ∈ sepProperCone m n := by
  rw [mem_sepProperCone_iff, sepConvexCone_def] at hY
  let K_cone : ConvexCone ℝ (Matrix.HermFrobenius (m × n)) := {
    carrier := {Z | ⟪hermUnit (m × n), Z⟫_ℝ • hermUnit (m × n) - Z ∈ sepProperCone m n}
    smul_mem' := fun c hc Z hZ => by
      dsimp only [Set.mem_ofPred_eq] at hZ ⊢
      have heq : ⟪hermUnit (m × n), c • Z⟫_ℝ • hermUnit (m × n) - c • Z =
          c • (⟪hermUnit (m × n), Z⟫_ℝ • hermUnit (m × n) - Z) := by
        rw [inner_smul_right, mul_smul, smul_sub]
      rw [heq]
      exact (sepProperCone m n).smul_mem hZ hc.le
    add_mem' := fun Z₁ hZ₁ Z₂ hZ₂ => by
      dsimp only [Set.mem_ofPred_eq] at hZ₁ hZ₂ ⊢
      have heq : ⟪hermUnit (m × n), Z₁ + Z₂⟫_ℝ • hermUnit (m × n) - (Z₁ + Z₂) =
          (⟪hermUnit (m × n), Z₁⟫_ℝ • hermUnit (m × n) - Z₁) +
            (⟪hermUnit (m × n), Z₂⟫_ℝ • hermUnit (m × n) - Z₂) := by
        rw [inner_add_right, add_smul]
        abel
      rw [heq]
      exact (sepProperCone m n).add_mem hZ₁ hZ₂
  }
  refine ConvexCone.hull_min (C := K_cone) ?_ hY
  rintro _ ⟨A, hA, B, hB, rfl⟩
  change ⟪hermUnit (m × n), hermKronecker A B⟫_ℝ • hermUnit (m × n) - hermKronecker A B ∈
    sepProperCone m n
  have hb_nonneg : 0 ≤ ⟪hermUnit n, B⟫_ℝ :=
    ProperCone.inner_nonneg_of_mem_hermPsdCone (hermUnit_mem_hermPsdCone n) hB
  have hA_dom : ⟪hermUnit m, A⟫_ℝ • hermUnit m - A ∈ ProperCone.hermPsdCone m :=
    inner_hermUnit_smul_sub_mem_hermPsdCone hA
  have hB_dom : ⟪hermUnit n, B⟫_ℝ • hermUnit n - B ∈ ProperCone.hermPsdCone n :=
    inner_hermUnit_smul_sub_mem_hermPsdCone hB
  have hsplit : ⟪hermUnit (m × n), hermKronecker A B⟫_ℝ • hermUnit (m × n) - hermKronecker A B =
      hermKronecker (⟪hermUnit m, A⟫_ℝ • hermUnit m - A) (⟪hermUnit n, B⟫_ℝ • hermUnit n) +
        hermKronecker A (⟪hermUnit n, B⟫_ℝ • hermUnit n - B) := by
    apply Matrix.HermFrobenius.toMatrix_injective
    rw [← hermKronecker_unit, inner_hermKronecker]
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    simp only [map_sub, map_add, map_smul, toMatrix_hermKronecker, toMatrix_hermUnit,
      Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply,
      Complex.real_smul]
    push_cast
    ring
  rw [hsplit]
  exact (sepProperCone m n).add_mem
    (mem_sepProperCone_iff.mpr (hermKronecker_mem_sepConvexCone hA_dom
      ((ProperCone.hermPsdCone n).smul_mem (hermUnit_mem_hermPsdCone n) hb_nonneg)))
    (mem_sepProperCone_iff.mpr (hermKronecker_mem_sepConvexCone hA hB_dom))

/-- The operational dimension of `sepTheory m n` equals `Fintype.card m * Fintype.card n`. -/
theorem sepTheory_hasOperationalDim (m n : Type*) [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] :
    (sepTheory m n).HasOperationalDim (Fintype.card m * Fintype.card n) := by
  classical
  rw [StateEffectSpace.hasOperationalDim_iff]
  let e : Fin (Fintype.card m * Fintype.card n) ≃ m × n :=
    (finCongr (Fintype.card_prod m n).symm).trans (Fintype.equivFin (m × n)).symm
  let ω : Fin (Fintype.card m * Fintype.card n) → Matrix.HermFrobenius (m × n) := fun k =>
    hermKronecker (hermBasisProj (e k).1) (hermBasisProj (e k).2)
  refine ⟨⟨ω, ?_⟩, fun N ρ hρ => ?_⟩
  · rw [StateEffectSpace.isDistinguishable_iff]
    refine ⟨fun k => ?_, ω, ?_, fun k l => ?_⟩
    · rw [StateEffectSpace.isNormalizedState_iff, sepTheory_stateCone, sepTheory_unit]
      refine ⟨mem_sepProperCone_iff.mpr (hermKronecker_mem_sepConvexCone
        (hermBasisProj_mem_hermPsdCone _) (hermBasisProj_mem_hermPsdCone _)), ?_⟩
      rw [← hermKronecker_unit, inner_hermKronecker, inner_hermUnit_hermBasisProj,
        inner_hermUnit_hermBasisProj, mul_one]
    · refine (sepTheory m n).isMeasurement_of_mem_effectCone_sum_eq (fun k => ?_) ?_
      · rw [mem_sepTheory_effectCone_iff]
        exact hermPsdCone_le_maxSepProperCone m n
          (hermKronecker_mem_hermPsdCone (hermBasisProj_mem_hermPsdCone _)
            (hermBasisProj_mem_hermPsdCone _))
      · rw [sepTheory_unit, ← hermKronecker_unit, ← sum_hermBasisProj_eq_hermUnit m,
          ← sum_hermBasisProj_eq_hermUnit n]
        refine (e.sum_comp (fun p : m × n =>
          hermKronecker (hermBasisProj p.1) (hermBasisProj p.2))).trans ?_
        apply Matrix.HermFrobenius.toMatrix_injective
        rw [Fintype.sum_prod_type]
        simp only [map_sum, toMatrix_hermKronecker]
        ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
        simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, toMatrix_hermBasisProj,
          Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
    · by_cases hkl : k = l
      · subst hkl
        simp only [ω, inner_hermKronecker, inner_hermBasisProj_self, ↓reduceIte, mul_one]
      · have hne : e k ≠ e l := e.injective.ne hkl
        rcases not_and_or.mp (mt Prod.ext_iff.mpr hne) with h1 | h2
        · simp only [ω, inner_hermKronecker, inner_hermBasisProj_self, hkl, h1, ↓reduceIte,
            zero_mul]
        · simp only [ω, inner_hermKronecker, inner_hermBasisProj_self, hkl, h2, ↓reduceIte,
            mul_zero]
  · rw [StateEffectSpace.isDistinguishable_iff] at hρ
    obtain ⟨hρ_norm, E, hE_meas, hE_inner⟩ := hρ
    rw [StateEffectSpace.isMeasurement_iff] at hE_meas
    have hle : ∀ k : Fin N, (1 : ℝ) ≤ ⟪E k, hermUnit (m × n)⟫_ℝ := by
      intro k
      have hk_norm := (StateEffectSpace.isNormalizedState_iff _ _).mp (hρ_norm k)
      rw [sepTheory_stateCone, sepTheory_unit] at hk_norm
      have hρk_dom : hermUnit (m × n) - ρ k ∈ sepProperCone m n := by
        simpa [hk_norm.2] using inner_unit_smul_unit_sub_mem_sepProperCone hk_norm.1
      have hEk : E k ∈ maxSepProperCone m n :=
        (sepTheory_isEffect_iff.mp (hE_meas.1 k)).1
      have hpair : 0 ≤ ⟪hermUnit (m × n) - ρ k, E k⟫_ℝ :=
        mem_maxSepProperCone_iff.mp hEk hρk_dom
      have hkk : ⟪E k, ρ k⟫_ℝ = 1 := by simpa using hE_inner k k
      have h1 : ⟪hermUnit (m × n), E k⟫_ℝ = ⟪E k, hermUnit (m × n)⟫_ℝ := real_inner_comm _ _
      have h2 : ⟪ρ k, E k⟫_ℝ = 1 := (real_inner_comm _ _).trans hkk
      rw [inner_sub_left, h1, h2, sub_nonneg] at hpair
      exact hpair
    have hsum_le : (N : ℝ) ≤ Fintype.card m * Fintype.card n := by
      calc
        (N : ℝ) = ∑ _k : Fin N, (1 : ℝ) := by simp
        _ ≤ ∑ k : Fin N, ⟪E k, hermUnit (m × n)⟫_ℝ := Finset.sum_le_sum fun k _ => hle k
        _ = ⟪∑ k : Fin N, E k, hermUnit (m × n)⟫_ℝ := (sum_inner _ _ _).symm
        _ = ⟪hermUnit (m × n), hermUnit (m × n)⟫_ℝ := by rw [← sepTheory_unit m n, hE_meas.2]
        _ = Fintype.card m * Fintype.card n := by
          rw [inner_hermUnit_self]
          simp [Fintype.card_prod]
    exact_mod_cast hsum_le

/-! ### 2. Pure-product distinguishability overlap bound -/

private def kronVec {p q : Type*} (x : p → ℂ) (y : q → ℂ) : p × q → ℂ :=
  fun ij => x ij.1 * y ij.2

private lemma vecMulVec_kronVec {p q : Type*} (x : p → ℂ) (y : q → ℂ) :
    Matrix.vecMulVec (kronVec x y) (star (kronVec x y)) =
      Matrix.vecMulVec x (star x) ⊗ₖ Matrix.vecMulVec y (star y) := by
  ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
  simp only [kronVec, Matrix.vecMulVec_apply, Matrix.kroneckerMap_apply, Pi.star_apply, star_mul']
  ring

private lemma trace_mul_vecMulVec_self {p : Type*} [Fintype p]
    (A : Matrix p p ℂ) (z : p → ℂ) :
    (A * Matrix.vecMulVec z (star z)).trace = star z ⬝ᵥ (A *ᵥ z) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
    dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

private lemma dotProduct_kronVec {p q : Type*} [Fintype p] [Fintype q]
    (x₁ x₂ : p → ℂ) (y₁ y₂ : q → ℂ) :
    star (kronVec x₁ y₁) ⬝ᵥ kronVec x₂ y₂ = (star x₁ ⬝ᵥ x₂) * (star y₁ ⬝ᵥ y₂) := by
  simp only [dotProduct, kronVec, Pi.star_apply, star_mul', Fintype.sum_prod_type,
    Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

private lemma kronVec_add_left {p q : Type*} (x₁ x₂ : p → ℂ) (y : q → ℂ) :
    kronVec (x₁ + x₂) y = kronVec x₁ y + kronVec x₂ y := by
  ext ⟨i, j⟩
  simp [kronVec, add_mul]

private lemma kronVec_smul_left {p q : Type*} (c : ℂ) (x : p → ℂ) (y : q → ℂ) :
    kronVec (c • x) y = c • kronVec x y := by
  ext ⟨i, j⟩
  simp [kronVec, mul_assoc]

private lemma sepEffect_pureProduct_bound_left
    {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {E : Matrix.HermFrobenius (m × n)} (hE : (sepTheory m n).IsEffect E)
    {ψ₁ ψ₂ : m → ℂ} {φ₂ : n → ℂ}
    (hψ₁ : star ψ₁ ⬝ᵥ ψ₁ = 1) (hψ₂ : star ψ₂ ⬝ᵥ ψ₂ = 1) (hφ₂ : star φ₂ ⬝ᵥ φ₂ = 1)
    (h0 : ((E.toMatrix *
        (Matrix.vecMulVec ψ₂ (star ψ₂) ⊗ₖ Matrix.vecMulVec φ₂ (star φ₂))).trace).re = 0) :
    ((E.toMatrix *
        (Matrix.vecMulVec ψ₁ (star ψ₁) ⊗ₖ Matrix.vecMulVec φ₂ (star φ₂))).trace).re ≤
      1 - ‖star ψ₁ ⬝ᵥ ψ₂‖ ^ 2 := by
  have hE_eff := sepTheory_isEffect_iff.mp hE
  let B : (m → ℂ) → (m → ℂ) → ℂ := fun x₁ x₂ =>
    star (kronVec x₁ φ₂) ⬝ᵥ (E.toMatrix *ᵥ kronVec x₂ φ₂)
  have hB_diag : ∀ x : m → ℂ, B x x =
      (E.toMatrix * (Matrix.vecMulVec x (star x) ⊗ₖ Matrix.vecMulVec φ₂ (star φ₂))).trace :=
    fun x => by rw [← vecMulVec_kronVec, trace_mul_vecMulVec_self]
  have hB_symm : ∀ x y : m → ℂ, B y x = star (B x y) := fun x y => by
    simp only [B, dotProduct, Matrix.mulVec, Pi.star_apply, star_sum, star_mul', star_star,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    have hEh := congrFun (congrFun E.conjTranspose_toMatrix p) q
    simp only [Matrix.conjTranspose_apply] at hEh
    rw [← hEh, star_star]
    ring
  have hB_im : ∀ x : m → ℂ, (B x x).im = 0 := fun x => by
    have h := congrArg Complex.im (hB_symm x x)
    simp only [RCLike.star_def, Complex.conj_im] at h
    linarith
  have hB_nonneg : ∀ x : m → ℂ, 0 ≤ (B x x).re := fun x => by
    rw [hB_diag]
    exact (mem_maxSepProperCone_iff_forall_vecMulVec.mp hE_eff.1) x φ₂
  have hB_le : ∀ x : m → ℂ, (B x x).re ≤ (star x ⬝ᵥ x).re := fun x => by
    have hpos := (mem_maxSepProperCone_iff_forall_vecMulVec.mp hE_eff.2) x φ₂
    have h1_tr : ((1 : Matrix (m × n) (m × n) ℂ) *
        (Matrix.vecMulVec x (star x) ⊗ₖ Matrix.vecMulVec φ₂ (star φ₂))).trace = star x ⬝ᵥ x := by
      rw [← vecMulVec_kronVec, trace_mul_vecMulVec_self, Matrix.one_mulVec, dotProduct_kronVec,
        hφ₂, mul_one]
    rw [map_sub, toMatrix_hermUnit, Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re, h1_tr,
      ← hB_diag x, sub_nonneg] at hpos
    exact hpos
  have hB_add_left : ∀ x₁ x₂ y : m → ℂ, B (x₁ + x₂) y = B x₁ y + B x₂ y := fun x₁ x₂ y => by
    simp [B, kronVec_add_left, star_add, add_dotProduct]
  have hB_add_right : ∀ x y₁ y₂ : m → ℂ, B x (y₁ + y₂) = B x y₁ + B x y₂ := fun x y₁ y₂ => by
    simp [B, kronVec_add_left, Matrix.mulVec_add, dotProduct_add]
  have hB_smul_left : ∀ (c : ℂ) (x y : m → ℂ), B (c • x) y = star c * B x y := fun c x y => by
    simp [B, kronVec_smul_left, star_smul, smul_dotProduct]
  have hB_smul_right : ∀ (c : ℂ) (x y : m → ℂ), B x (c • y) = c * B x y := fun c x y => by
    simp [B, kronVec_smul_left, Matrix.mulVec_smul, dotProduct_smul]
  have hB_ψ₂ : B ψ₂ ψ₂ = 0 := Complex.ext (by rwa [hB_diag]) (hB_im ψ₂)
  have hB_zero : ∀ w : m → ℂ, B ψ₂ w = 0 := by
    intro w
    let c : ℝ := (B w w).re
    have hc : 0 ≤ c := hB_nonneg w
    have hc1 : (B w w).re + 1 ≠ 0 := by linarith [hB_nonneg w]
    let t : ℂ := -(((2 * (c + 1))⁻¹ : ℝ) : ℂ) * star (B ψ₂ w)
    have hquad : B (ψ₂ + t • w) (ψ₂ + t • w) =
        t * B ψ₂ w + star t * star (B ψ₂ w) + (star t * t) * B w w := by
      rw [hB_add_left, hB_add_right, hB_add_right, hB_ψ₂, zero_add, hB_smul_right, hB_smul_left,
        hB_smul_left, hB_smul_right, hB_symm ψ₂ w]
      ring
    have hre : 0 ≤ (B (ψ₂ + t • w) (ψ₂ + t • w)).re := hB_nonneg _
    rw [hquad] at hre
    let a : ℝ := (B ψ₂ w).re ^ 2 + (B ψ₂ w).im ^ 2
    have ha : 0 ≤ a := by positivity
    have hden : 0 < 4 * (c + 1) ^ 2 := by positivity
    have hcalc : (t * B ψ₂ w + star t * star (B ψ₂ w) + (star t * t) * B w w).re =
        -(a * (3 * c + 4)) / (4 * (c + 1) ^ 2) := by
      simp only [t, a, c, RCLike.star_def, Complex.add_re, Complex.mul_re, Complex.mul_im,
        Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re,
        Complex.conj_im]
      field_simp [hc1]
      ring
    rw [hcalc, le_div_iff₀ hden, zero_mul, neg_nonneg] at hre
    have ha0 : a = 0 := le_antisymm (nonpos_of_mul_nonpos_left hre (by linarith)) ha
    refine Complex.ext ?_ ?_
    · simp only [Complex.zero_re]
      nlinarith [sq_nonneg (B ψ₂ w).re, sq_nonneg (B ψ₂ w).im]
    · simp only [Complex.zero_im]
      nlinarith [sq_nonneg (B ψ₂ w).re, sq_nonneg (B ψ₂ w).im]
  let α : ℂ := star ψ₂ ⬝ᵥ ψ₁
  let w : m → ℂ := ψ₁ - α • ψ₂
  have hψ₁_eq : ψ₁ = w + α • ψ₂ := (sub_add_cancel ψ₁ (α • ψ₂)).symm
  have hBw : B ψ₁ ψ₁ = B w w := by
    conv_lhs => rw [hψ₁_eq]
    rw [hB_add_left, hB_add_right, hB_add_right, hB_smul_right, hB_smul_left, hB_smul_left,
      hB_smul_right, hB_ψ₂, hB_zero w, hB_symm ψ₂ w, hB_zero w]
    simp
  have hw_dot : star w ⬝ᵥ w = ((1 - ‖star ψ₁ ⬝ᵥ ψ₂‖ ^ 2 : ℝ) : ℂ) := by
    have hstar_α : star (star ψ₂ ⬝ᵥ ψ₁) = star ψ₁ ⬝ᵥ ψ₂ := by
      rw [star_dotProduct, star_star, dotProduct_comm]
    have hmul_α : (star ψ₂ ⬝ᵥ ψ₁) * (star ψ₁ ⬝ᵥ ψ₂) = (‖star ψ₁ ⬝ᵥ ψ₂‖ : ℂ) ^ 2 := by
      rw [← hstar_α, RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        Complex.norm_conj, Complex.ofReal_pow]
    dsimp only [w, α]
    simp only [sub_eq_add_neg, star_add, star_neg, star_smul, add_dotProduct, dotProduct_add,
      neg_dotProduct, dotProduct_neg, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      hψ₁, hψ₂, hstar_α]
    push_cast
    linear_combination -hmul_α
  rw [← hB_diag ψ₁, hBw]
  refine (hB_le w).trans_eq ?_
  rw [hw_dot, Complex.ofReal_re]

private def swapHerm {m n : Type*} (X : Matrix.HermFrobenius (m × n)) :
    Matrix.HermFrobenius (n × m) :=
  Matrix.HermFrobenius.ofIsHermitian (X.toMatrix.submatrix Prod.swap Prod.swap)
    (by
      ext ⟨j₁, i₁⟩ ⟨j₂, i₂⟩
      simpa [Matrix.conjTranspose_apply] using
        congrFun (congrFun X.conjTranspose_toMatrix (i₁, j₁)) (i₂, j₂))

@[simp]
private lemma toMatrix_swapHerm {m n : Type*} (X : Matrix.HermFrobenius (m × n)) :
    (swapHerm X).toMatrix = X.toMatrix.submatrix Prod.swap Prod.swap := by
  rfl

private lemma swapHerm_hermKronecker {m n : Type*}
    (A : Matrix.HermFrobenius m) (B : Matrix.HermFrobenius n) :
    swapHerm (hermKronecker A B) = hermKronecker B A := by
  apply Matrix.HermFrobenius.toMatrix_injective
  ext ⟨j₁, i₁⟩ ⟨j₂, i₂⟩
  simp [Matrix.kroneckerMap_apply, mul_comm]

private lemma inner_swapHerm {m n : Type*} [Fintype m] [Fintype n]
    (X Y : Matrix.HermFrobenius (m × n)) :
    ⟪swapHerm X, swapHerm Y⟫_ℝ = ⟪X, Y⟫_ℝ := by
  rw [Matrix.HermFrobenius.inner_eq_re_trace_mul, Matrix.HermFrobenius.inner_eq_re_trace_mul]
  congr 1
  simp only [toMatrix_swapHerm, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.submatrix_apply]
  refine (Equiv.sum_comp (Equiv.prodComm m n) _).symm.trans ?_
  exact Finset.sum_congr rfl fun p _ => (Equiv.sum_comp (Equiv.prodComm m n) _).symm

private lemma swapHerm_unit (m n : Type*) [DecidableEq m] [DecidableEq n] :
    swapHerm (hermUnit (m × n)) = hermUnit (n × m) := by
  rw [← hermKronecker_unit, swapHerm_hermKronecker, hermKronecker_unit]

private lemma swapHerm_mem_sepProperCone {m n : Type*} [Fintype m] [Fintype n]
    {X : Matrix.HermFrobenius (m × n)} (hX : X ∈ sepProperCone m n) :
    swapHerm X ∈ sepProperCone n m := by
  rw [mem_sepProperCone_iff, sepConvexCone_def] at hX
  rw [mem_sepProperCone_iff]
  let K_cone : ConvexCone ℝ (Matrix.HermFrobenius (m × n)) := {
    carrier := {Z | swapHerm Z ∈ sepConvexCone n m}
    smul_mem' := fun c hc Z hZ => by
      dsimp only [Set.mem_ofPred_eq] at hZ ⊢
      have heq : swapHerm (c • Z) = c • swapHerm Z := by
        apply Matrix.HermFrobenius.toMatrix_injective; ext; simp
      rw [heq]
      exact (sepConvexCone n m).smul_mem hc hZ
    add_mem' := fun Z₁ hZ₁ Z₂ hZ₂ => by
      dsimp only [Set.mem_ofPred_eq] at hZ₁ hZ₂ ⊢
      have heq : swapHerm (Z₁ + Z₂) = swapHerm Z₁ + swapHerm Z₂ := by
        apply Matrix.HermFrobenius.toMatrix_injective; ext; simp
      rw [heq]
      exact (sepConvexCone n m).add_mem hZ₁ hZ₂
  }
  refine ConvexCone.hull_min (C := K_cone) ?_ hX
  rintro _ ⟨A, hA, B, hB, rfl⟩
  change swapHerm (hermKronecker A B) ∈ sepConvexCone n m
  rw [swapHerm_hermKronecker]
  exact hermKronecker_mem_sepConvexCone hB hA

private lemma swapHerm_mem_maxSepProperCone {m n : Type*} [Fintype m] [Fintype n]
    {Z : Matrix.HermFrobenius (m × n)} (hZ : Z ∈ maxSepProperCone m n) :
    swapHerm Z ∈ maxSepProperCone n m := by
  rw [mem_maxSepProperCone_iff] at hZ ⊢
  intro Y hY
  have hsw : swapHerm (swapHerm Y) = Y := by
    apply Matrix.HermFrobenius.toMatrix_injective; ext ⟨i, j⟩ ⟨k, l⟩; rfl
  rw [← hsw, inner_swapHerm]
  exact hZ (swapHerm_mem_sepProperCone hY)

private lemma swapHerm_isEffect {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {E : Matrix.HermFrobenius (m × n)}
    (hE : (sepTheory m n).IsEffect E) :
    (sepTheory n m).IsEffect (swapHerm E) := by
  rw [sepTheory_isEffect_iff] at hE ⊢
  refine ⟨swapHerm_mem_maxSepProperCone hE.1, ?_⟩
  have hsub : hermUnit (n × m) - swapHerm E = swapHerm (hermUnit (m × n) - E) := by
    apply Matrix.HermFrobenius.toMatrix_injective
    rw [← swapHerm_unit m n]
    ext ⟨j₁, i₁⟩ ⟨j₂, i₂⟩
    simp [Matrix.one_apply, Prod.swap_prod_mk, Prod.mk.injEq]
  rw [hsub]
  exact swapHerm_mem_maxSepProperCone hE.2

/-- Pure-product distinguishability bound in `sepTheory m n`: if a separable-theory effect `E`
accepts `ψ₁ ψ₁ᴴ ⊗ₖ φ₁ φ₁ᴴ` with probability `1` and `ψ₂ ψ₂ᴴ ⊗ₖ φ₂ φ₂ᴴ` with probability `0`,
then `‖star ψ₁ ⬝ᵥ ψ₂‖ ^ 2 + ‖star φ₁ ⬝ᵥ φ₂‖ ^ 2 ≤ 1`. -/
theorem sepEffect_pureProduct_overlap_le_one
    {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {E : Matrix.HermFrobenius (m × n)} (hE : (sepTheory m n).IsEffect E)
    {ψ₁ ψ₂ : m → ℂ} {φ₁ φ₂ : n → ℂ}
    (hψ₁ : star ψ₁ ⬝ᵥ ψ₁ = 1) (hψ₂ : star ψ₂ ⬝ᵥ ψ₂ = 1)
    (hφ₁ : star φ₁ ⬝ᵥ φ₁ = 1) (hφ₂ : star φ₂ ⬝ᵥ φ₂ = 1)
    (h1 : ((E.toMatrix *
        (Matrix.vecMulVec ψ₁ (star ψ₁) ⊗ₖ Matrix.vecMulVec φ₁ (star φ₁))).trace).re = 1)
    (h0 : ((E.toMatrix *
        (Matrix.vecMulVec ψ₂ (star ψ₂) ⊗ₖ Matrix.vecMulVec φ₂ (star φ₂))).trace).re = 0) :
    ‖star ψ₁ ⬝ᵥ ψ₂‖ ^ 2 + ‖star φ₁ ⬝ᵥ φ₂‖ ^ 2 ≤ 1 := by
  have hleft : ((E.toMatrix *
      (Matrix.vecMulVec ψ₁ (star ψ₁) ⊗ₖ Matrix.vecMulVec φ₂ (star φ₂))).trace).re ≤
      1 - ‖star ψ₁ ⬝ᵥ ψ₂‖ ^ 2 :=
    sepEffect_pureProduct_bound_left hE hψ₁ hψ₂ hφ₂ h0
  let E' : Matrix.HermFrobenius (n × m) := swapHerm (hermUnit (m × n) - E)
  have hE' : (sepTheory n m).IsEffect E' := by
    refine swapHerm_isEffect ?_
    rw [← sepTheory_unit m n]
    exact ((sepTheory m n).isEffect_unit_sub_iff E).mpr hE
  have htrace_swap : ∀ (Z : Matrix.HermFrobenius (m × n)) (x : m → ℂ) (y : n → ℂ),
      ((swapHerm Z).toMatrix *
        (Matrix.vecMulVec y (star y) ⊗ₖ Matrix.vecMulVec x (star x))).trace =
      (Z.toMatrix * (Matrix.vecMulVec x (star x) ⊗ₖ Matrix.vecMulVec y (star y))).trace := by
    intro Z x y
    rw [← vecMulVec_kronVec, ← vecMulVec_kronVec, trace_mul_vecMulVec_self,
      trace_mul_vecMulVec_self]
    simp only [dotProduct, Matrix.mulVec, toMatrix_swapHerm, Matrix.submatrix_apply, Prod.swap,
      kronVec, Pi.star_apply, star_mul', Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i₁ _ => Finset.sum_congr rfl fun j₁ _ => ?_
    rw [mul_comm (star (y j₁)) (star (x i₁))]
    congr 1
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i₂ _ => Finset.sum_congr rfl fun j₂ _ => by ring
  have hunit_tr : ∀ (x : m → ℂ) (y : n → ℂ), star x ⬝ᵥ x = 1 → star y ⬝ᵥ y = 1 →
      (((1 : Matrix (m × n) (m × n) ℂ) *
        (Matrix.vecMulVec x (star x) ⊗ₖ Matrix.vecMulVec y (star y))).trace).re = 1 := by
    intro x y hx hy
    rw [← vecMulVec_kronVec, trace_mul_vecMulVec_self, Matrix.one_mulVec, dotProduct_kronVec,
      hx, hy, mul_one, Complex.one_re]
  have h0' : ((E'.toMatrix *
      (Matrix.vecMulVec φ₁ (star φ₁) ⊗ₖ Matrix.vecMulVec ψ₁ (star ψ₁))).trace).re = 0 := by
    rw [htrace_swap (hermUnit (m × n) - E) ψ₁ φ₁, map_sub, toMatrix_hermUnit, Matrix.sub_mul,
      Matrix.trace_sub, Complex.sub_re, hunit_tr ψ₁ φ₁ hψ₁ hφ₁, h1, sub_self]
  have hright_raw := sepEffect_pureProduct_bound_left hE' hφ₂ hφ₁ hψ₁ h0'
  rw [htrace_swap (hermUnit (m × n) - E) ψ₁ φ₂, map_sub, toMatrix_hermUnit, Matrix.sub_mul,
    Matrix.trace_sub, Complex.sub_re, hunit_tr ψ₁ φ₂ hψ₁ hφ₂] at hright_raw
  have hnorm_symm : ‖star φ₂ ⬝ᵥ φ₁‖ = ‖star φ₁ ⬝ᵥ φ₂‖ := by
    rw [← norm_star, star_dotProduct, star_star, dotProduct_comm]
  rw [hnorm_symm] at hright_raw
  linarith

/-- Sharpness witness for `sepEffect_pureProduct_overlap_le_one` on two qubits: the local projector
`|0⟩⟨0| ⊗ I` distinguishes `|0⟩ ⊗ |0⟩` from `|1⟩ ⊗ |0⟩` while attaining
`‖star ψ₁ ⬝ᵥ ψ₂‖ ^ 2 + ‖star φ₁ ⬝ᵥ φ₂‖ ^ 2 = 1`. -/
theorem exists_sepEffect_pureProduct_overlap_eq_one :
    ∃ (E : Matrix.HermFrobenius (Fin 2 × Fin 2)) (ψ₁ ψ₂ φ₁ φ₂ : Fin 2 → ℂ),
      (sepTheory (Fin 2) (Fin 2)).IsEffect E ∧
      star ψ₁ ⬝ᵥ ψ₁ = 1 ∧ star ψ₂ ⬝ᵥ ψ₂ = 1 ∧ star φ₁ ⬝ᵥ φ₁ = 1 ∧ star φ₂ ⬝ᵥ φ₂ = 1 ∧
      ((E.toMatrix *
        (Matrix.vecMulVec ψ₁ (star ψ₁) ⊗ₖ Matrix.vecMulVec φ₁ (star φ₁))).trace).re = 1 ∧
      ((E.toMatrix *
        (Matrix.vecMulVec ψ₂ (star ψ₂) ⊗ₖ Matrix.vecMulVec φ₂ (star φ₂))).trace).re = 0 ∧
      ‖star ψ₁ ⬝ᵥ ψ₂‖ ^ 2 + ‖star φ₁ ⬝ᵥ φ₂‖ ^ 2 = 1 := by
  let E : Matrix.HermFrobenius (Fin 2 × Fin 2) :=
    hermKronecker (hermBasisProj 0) (hermUnit (Fin 2))
  let ψ₁ : Fin 2 → ℂ := ![1, 0]
  let ψ₂ : Fin 2 → ℂ := ![0, 1]
  have hE : (sepTheory (Fin 2) (Fin 2)).IsEffect E := by
    rw [sepTheory_isEffect_iff]
    refine ⟨hermPsdCone_le_maxSepProperCone _ _ (hermKronecker_mem_hermPsdCone
      (hermBasisProj_mem_hermPsdCone 0) (hermUnit_mem_hermPsdCone (Fin 2))), ?_⟩
    have hsub : hermUnit (Fin 2 × Fin 2) - E =
        hermKronecker (hermBasisProj 1) (hermUnit (Fin 2)) := by
      apply Matrix.HermFrobenius.toMatrix_injective
      ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
      fin_cases i₁ <;> fin_cases j₁ <;> fin_cases i₂ <;> fin_cases j₂ <;>
        simp [E, Matrix.kroneckerMap_apply]
    rw [hsub]
    exact hermPsdCone_le_maxSepProperCone _ _ (hermKronecker_mem_hermPsdCone
      (hermBasisProj_mem_hermPsdCone 1) (hermUnit_mem_hermPsdCone (Fin 2)))
  refine ⟨E, ψ₁, ψ₂, ψ₁, ψ₁, hE,
    by simp [ψ₁, dotProduct, Fin.sum_univ_two],
    by simp [ψ₂, dotProduct, Fin.sum_univ_two],
    by simp [ψ₁, dotProduct, Fin.sum_univ_two],
    by simp [ψ₁, dotProduct, Fin.sum_univ_two], ?_, ?_,
    by simp [ψ₁, ψ₂, dotProduct, Fin.sum_univ_two]⟩
  · dsimp only [E]
    rw [toMatrix_hermKronecker, ← Matrix.mul_kronecker_mul, Matrix.trace_kronecker,
      trace_mul_vecMulVec_self, trace_mul_vecMulVec_self]
    simp [ψ₁, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.single_apply]
  · dsimp only [E]
    rw [toMatrix_hermKronecker, ← Matrix.mul_kronecker_mul, Matrix.trace_kronecker,
      trace_mul_vecMulVec_self, trace_mul_vecMulVec_self]
    simp [ψ₁, ψ₂, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.single_apply]

end QuantumInformation
