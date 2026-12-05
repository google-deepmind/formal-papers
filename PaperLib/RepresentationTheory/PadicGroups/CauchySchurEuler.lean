module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Data.Finset.NatAntidiagonal
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Real

import Mathlib.Tactic

/-!
# Concrete Cauchy–Littlewood Identities and Unramified Local Rankin–Selberg Euler Factors

Algebraic and real-analytic theory of unramified local Rankin–Selberg Euler factors, Schur
polynomials, Cauchy–Littlewood symmetric-function series, and spherical Whittaker zeta integrals:
1. **Satake tensor Euler factors**: `eulerInvFactor`, `eulerFactor`, `centralCharProd`,
   `centralInvFactor`, and `mirabolicEulerFactor`, with Weyl invariance, twists, contragredients,
   isobaric multiplicativity, and decomposition into `ζ_{F,v}(s) L_v(s, π, Ad)`.
2. **Schur polynomials and `HasSum` / `Summable` Cauchy–Littlewood series**: `completeHomog`,
   `schurRankOne`, `schurRankTwo`, `schurRankThree`, Jacobi–Trudi formulas, strip convergence, and
   `HasSum` evaluations for `GL_n × GL_1`, `GL_3 × GL_1`, `GL_2 × GL_2`, `GL_3 × GL_2`, and shifts.
3. **Whittaker evaluation, ground realizations, and sharpness**: Borel Haar cancellation,
   `Z_v^♮(s) = 1`, realizations at `q = 2, 3, 5`, divergence, central defect, and positivity.

## References
* W. Casselman and J. Shalika, *Compos. Math.* 41 (1980), 207–231.
* H. Jacquet and J. A. Shalika, *Amer. J. Math.* 103 (1981), 499–558.
* I. G. Macdonald, *Symmetric Functions and Hall Polynomials*, 2nd ed., Oxford Univ. Press, 1995.
-/

@[expose] public section

namespace RepresentationTheory.PAdicGroups.CauchySchurEuler

/-! ### Section 1: Concrete Tuple Builders and Satake Tensor Euler Factors -/

/-- Explicit rank-2 tuple `(x₀, x₁) : Fin 2 → K` avoiding degenerate low-rank `Fin` stages. -/
def pairTuple {K : Type*} (x₀ x₁ : K) : Fin 2 → K := fun i ↦ if i.1 = 0 then x₀ else x₁

/-- Explicit rank-3 tuple `(x₀, x₁, x₂) : Fin 3 → K` avoiding degenerate low-rank `Fin` stages. -/
def tripleTuple {K : Type*} (x₀ x₁ x₂ : K) : Fin 3 → K :=
  fun i ↦ if i.1 = 0 then x₀ else if i.1 = 1 then x₁ else x₂

/-- Evaluation of `pairTuple` at indices `0` and `1`. -/
@[scoped simp] theorem pairTuple_eval {K : Type*} (x₀ x₁ : K) :
    pairTuple x₀ x₁ 0 = x₀ ∧ pairTuple x₀ x₁ 1 = x₁ := ⟨rfl, rfl⟩

/-- Evaluation of `tripleTuple` at indices `0`, `1`, and `2`. -/
@[scoped simp] theorem tripleTuple_eval {K : Type*} (x₀ x₁ x₂ : K) :
    tripleTuple x₀ x₁ x₂ 0 = x₀ ∧ tripleTuple x₀ x₁ x₂ 1 = x₁ ∧ tripleTuple x₀ x₁ x₂ 2 = x₂ :=
  ⟨rfl, rfl, rfl⟩

/-- Inverse local Rankin–Selberg Euler polynomial `∏_{i, j} (1 - α_i β_j X)` for `GL_n × GL_m`. -/
def eulerInvFactor {K : Type*} [CommRing K] {n m : ℕ} (α : Fin n → K) (β : Fin m → K) (X : K) : K :=
  ∏ i : Fin n, ∏ j : Fin m, (1 - α i * β j * X)

/-- Local Rankin–Selberg Euler factor `L_v(s, π × π') = (∏_{i, j} (1 - α_i β_j X))⁻¹`. -/
noncomputable def eulerFactor {K : Type*} [Field K] {n m : ℕ}
    (α : Fin n → K) (β : Fin m → K) (X : K) : K := (eulerInvFactor α β X)⁻¹

/-- Central character Satake eigenvalue `ω_π(ϖ_v) = ∏_i α_i` of an unramified `GL_n` parameter. -/
def centralCharProd {K : Type*} [CommRing K] {n : ℕ} (α : Fin n → K) : K := ∏ i : Fin n, α i

/-- Central-character inverse Euler factor `1 - ω_π(ϖ_v) ω_{π'}(ϖ_v) X^n` for `GL_n × GL_n`. -/
def centralInvFactor {K : Type*} [CommRing K] {n : ℕ} (α β : Fin n → K) (X : K) : K :=
  1 - centralCharProd α * centralCharProd β * X ^ n

/-- Mirabolic `Z_n \ A_n` local Rankin–Selberg quotient `(1 - ω_π ω_{π'} X^n) L_v(s, π × π')`. -/
noncomputable def mirabolicEulerFactor {K : Type*} [Field K] {n : ℕ}
    (α β : Fin n → K) (X : K) : K := centralInvFactor α β X * eulerFactor α β X

/-- Contragredient Satake tuple `α̃_i = α_i⁻¹` over a field `K`. -/
noncomputable def contragredientTuple {K : Type*} [Field K] {n : ℕ} (α : Fin n → K) : Fin n → K :=
  fun i ↦ (α i)⁻¹

/-- Unramified character twist `c · α` multiplying every Satake root by a scalar `c`. -/
def twistTuple {K : Type*} [CommRing K] {n : ℕ} (c : K) (α : Fin n → K) : Fin n → K :=
  fun i ↦ c * α i

/-- Isobaric direct-sum Satake tuple `α₁ ⊞ α₂ : Fin (n₁ + n₂) → K` via `Fin.append`. -/
def isobaricSumTuple {K : Type*} {n₁ n₂ : ℕ}
    (α₁ : Fin n₁ → K) (α₂ : Fin n₂ → K) : Fin (n₁ + n₂) → K := Fin.append α₁ α₂

/-- Local Dedekind zeta inverse factor `1 - X`. -/
def localZetaInvFactor {K : Type*} [CommRing K] (X : K) : K := 1 - X

/-- Local Dedekind zeta factor `ζ_{F,v}(s) = (1 - X)⁻¹`. -/
noncomputable def localZetaFactor {K : Type*} [Field K] (X : K) : K := (localZetaInvFactor X)⁻¹

/-- Adjoint `GL_n` inverse Euler polynomial `(∏_{i ≠ j} (1 - α_i α_j⁻¹ X)) (1 - X)^{n - 1}`. -/
noncomputable def adjointInvFactor {K : Type*} [Field K] {n : ℕ} (α : Fin n → K) (X : K) : K :=
  if 1 ≤ n then
    (∏ i : Fin n, ∏ j ∈ Finset.univ.erase i, (1 - α i * (α j)⁻¹ * X)) * (1 - X) ^ (n - 1)
  else 1

/-- Adjoint `GL_n` local Euler factor `L_v(s, π, Ad) = (adjointInvFactor α X)⁻¹`. -/
noncomputable def adjointEulerFactor {K : Type*} [Field K] {n : ℕ} (α : Fin n → K) (X : K) : K :=
  (adjointInvFactor α X)⁻¹

/-- At `X = 0`, the inverse Rankin–Selberg polynomial evaluates to `1`. -/
@[scoped simp] theorem eulerInvFactor_zero {K : Type*} [CommRing K] {n m : ℕ}
    (α : Fin n → K) (β : Fin m → K) : eulerInvFactor α β 0 = 1 := by simp [eulerInvFactor]

/-- At `X = 0`, the local Rankin–Selberg Euler factor evaluates to `1`. -/
@[scoped simp] theorem eulerFactor_zero {K : Type*} [Field K] {n m : ℕ}
    (α : Fin n → K) (β : Fin m → K) : eulerFactor α β 0 = 1 := by simp [eulerFactor]

/-- At `X = 0` in rank `2 ≤ n`, the central inverse factor evaluates to `1`. -/
@[scoped simp] theorem centralInvFactor_zero {K : Type*} [CommRing K] {n : ℕ} (hn : 2 ≤ n)
    (α β : Fin n → K) : centralInvFactor α β 0 = 1 := by
  simp [centralInvFactor, zero_pow (Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide : 0 < 2) hn))]

/-- Nonvanishing of `eulerInvFactor` and multiplicative inversion when `α_i β_j X ≠ 1`. -/
theorem eulerFactor_mul_inv_eq_one {K : Type*} [Field K] {n m : ℕ}
    (α : Fin n → K) (β : Fin m → K) (X : K) (hne : ∀ (i : Fin n) (j : Fin m), α i * β j * X ≠ 1) :
    eulerInvFactor α β X ≠ 0 ∧ eulerFactor α β X * eulerInvFactor α β X = 1 := by
  have hprod : eulerInvFactor α β X ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ ↦
    Finset.prod_ne_zero_iff.mpr (fun j _ ↦ sub_ne_zero.mpr (Ne.symm (hne i j))))
  exact ⟨hprod, inv_mul_cancel₀ hprod⟩

/-- Factor-swap symmetry `L_v(s, π × π') = L_v(s, π' × π)` on inverse and full Euler factors. -/
theorem eulerFactor_comm {K : Type*} [Field K] {n m : ℕ} (α : Fin n → K) (β : Fin m → K) (X : K)
    (hne : ∀ (i : Fin n) (j : Fin m), α i * β j * X ≠ 1) :
    eulerInvFactor α β X = eulerInvFactor β α X ∧ eulerFactor α β X = eulerFactor β α X := by
  have hne_l := (eulerFactor_mul_inv_eq_one α β X hne).1
  have hinv : eulerInvFactor α β X = eulerInvFactor β α X :=
    (Finset.prod_comm).trans (Finset.prod_congr rfl (fun _ _ ↦
      Finset.prod_congr rfl (fun _ _ ↦ by ring)))
  exact ⟨hinv, mul_right_cancel₀ hne_l (by rw [(eulerFactor_mul_inv_eq_one α β X hne).2, hinv,
    eulerFactor, inv_mul_cancel₀ (hinv ▸ hne_l)])⟩

/-- Weyl group `S_n × S_m` permutation invariance of `eulerInvFactor` and `eulerFactor`. -/
theorem eulerFactor_perm {K : Type*} [Field K] {n m : ℕ}
    (σ : Equiv.Perm (Fin n)) (τ : Equiv.Perm (Fin m)) (α : Fin n → K) (β : Fin m → K) (X : K)
    (hne : ∀ (i : Fin n) (j : Fin m), α i * β j * X ≠ 1) :
    eulerInvFactor (α ∘ σ) (β ∘ τ) X = eulerInvFactor α β X ∧
      eulerFactor (α ∘ σ) (β ∘ τ) X = eulerFactor α β X := by
  have hne_r := (eulerFactor_mul_inv_eq_one α β X hne).1
  have hinv : eulerInvFactor (α ∘ σ) (β ∘ τ) X = eulerInvFactor α β X := by
    unfold eulerInvFactor
    simp_rw [Function.comp_apply, fun i ↦ Equiv.prod_comp τ (fun j ↦ 1 - α (σ i) * β j * X)]
    exact Equiv.prod_comp σ (fun i ↦ ∏ j : Fin m, (1 - α i * β j * X))
  exact ⟨hinv, mul_right_cancel₀ hne_r (by rw [← hinv, eulerFactor,
    inv_mul_cancel₀ (hinv.symm ▸ hne_r), hinv, (eulerFactor_mul_inv_eq_one α β X hne).2])⟩

/-- Weyl `S_n × S_n` permutation invariance of central and mirabolic Euler factors. -/
theorem mirabolicEulerFactor_perm {K : Type*} [Field K] {n : ℕ}
    (σ τ : Equiv.Perm (Fin n)) (α β : Fin n → K) (X : K)
    (hne : ∀ (i j : Fin n), α i * β j * X ≠ 1) :
    centralCharProd (α ∘ σ) = centralCharProd α ∧
      centralInvFactor (α ∘ σ) (β ∘ τ) X = centralInvFactor α β X ∧
      mirabolicEulerFactor (α ∘ σ) (β ∘ τ) X = mirabolicEulerFactor α β X := by
  have hcα : centralCharProd (α ∘ σ) = centralCharProd α := Equiv.prod_comp σ α
  have hcβ : centralCharProd (β ∘ τ) = centralCharProd β := Equiv.prod_comp τ β
  have hcent : centralInvFactor (α ∘ σ) (β ∘ τ) X = centralInvFactor α β X := by
    simp only [centralInvFactor, hcα, hcβ]
  exact ⟨hcα, hcent,
    by simp only [mirabolicEulerFactor, hcent, (eulerFactor_perm σ τ α β X hne).2]⟩

/-- Bilateral unramified character twist shifts `X` to `c₁ c₂ X` and scales `centralCharProd`. -/
theorem eulerFactor_twist_bilateral {K : Type*} [Field K] {n m : ℕ}
    (c₁ c₂ : K) (α : Fin n → K) (β : Fin m → K) (X : K)
    (hne : ∀ (i : Fin n) (j : Fin m), α i * β j * (c₁ * c₂ * X) ≠ 1) :
    eulerInvFactor (twistTuple c₁ α) (twistTuple c₂ β) X = eulerInvFactor α β (c₁ * c₂ * X) ∧
      eulerFactor (twistTuple c₁ α) (twistTuple c₂ β) X = eulerFactor α β (c₁ * c₂ * X) ∧
      centralCharProd (twistTuple c₁ α) = c₁ ^ n * centralCharProd α := by
  have hne_r := (eulerFactor_mul_inv_eq_one α β (c₁ * c₂ * X) hne).1
  have hinv : eulerInvFactor (twistTuple c₁ α) (twistTuple c₂ β) X =
      eulerInvFactor α β (c₁ * c₂ * X) := Finset.prod_congr rfl (fun _ _ ↦
    Finset.prod_congr rfl (fun _ _ ↦ by
      dsimp only [twistTuple]
      ring))
  have hcent : centralCharProd (twistTuple c₁ α) = c₁ ^ n * centralCharProd α := by
    unfold centralCharProd twistTuple
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
  exact ⟨hinv, mul_right_cancel₀ hne_r (by rw [← hinv, eulerFactor,
    inv_mul_cancel₀ (hinv.symm ▸ hne_r), hinv,
    (eulerFactor_mul_inv_eq_one α β (c₁ * c₂ * X) hne).2]), hcent⟩

/-- Contragredient cancellation, involution, and central-character duality for `α_i ≠ 0`. -/
theorem contragredientTuple_properties {K : Type*} [Field K] {n : ℕ}
    (α : Fin n → K) (hα : ∀ i : Fin n, α i ≠ 0) :
    (∀ i : Fin n, α i * contragredientTuple α i = 1) ∧
      contragredientTuple (contragredientTuple α) = α ∧
      centralCharProd α * centralCharProd (contragredientTuple α) = 1 := by
  refine ⟨fun i ↦ mul_inv_cancel₀ (hα i), funext (fun _ ↦ by simp [contragredientTuple]), ?_⟩
  rw [centralCharProd, centralCharProd, ← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one (fun i _ ↦ mul_inv_cancel₀ (hα i))

/-- Left isobaric multiplicativity for `eulerInvFactor`, `eulerFactor`, and `centralCharProd`. -/
theorem eulerFactor_isobaric_left {K : Type*} [Field K] {n₁ n₂ m : ℕ}
    (α₁ : Fin n₁ → K) (α₂ : Fin n₂ → K) (β : Fin m → K) (X : K)
    (hne₁ : ∀ (i : Fin n₁) (j : Fin m), α₁ i * β j * X ≠ 1)
    (hne₂ : ∀ (i : Fin n₂) (j : Fin m), α₂ i * β j * X ≠ 1) :
    eulerInvFactor (isobaricSumTuple α₁ α₂) β X =
        eulerInvFactor α₁ β X * eulerInvFactor α₂ β X ∧
      eulerFactor (isobaricSumTuple α₁ α₂) β X = eulerFactor α₁ β X * eulerFactor α₂ β X ∧
      centralCharProd (isobaricSumTuple α₁ α₂) = centralCharProd α₁ * centralCharProd α₂ := by
  have hp₁ := (eulerFactor_mul_inv_eq_one α₁ β X hne₁).1
  have hp₂ := (eulerFactor_mul_inv_eq_one α₂ β X hne₂).1
  have hinv : eulerInvFactor (isobaricSumTuple α₁ α₂) β X =
      eulerInvFactor α₁ β X * eulerInvFactor α₂ β X := by
    simp [eulerInvFactor, isobaricSumTuple, Fin.prod_univ_add]
  have hcent : centralCharProd (isobaricSumTuple α₁ α₂) =
      centralCharProd α₁ * centralCharProd α₂ := by
    simp [centralCharProd, isobaricSumTuple, Fin.prod_univ_add]
  refine ⟨hinv, mul_right_cancel₀ (mul_ne_zero hp₁ hp₂) ?_, hcent⟩
  rw [← hinv, eulerFactor, inv_mul_cancel₀ (hinv.symm ▸ mul_ne_zero hp₁ hp₂), hinv,
    mul_mul_mul_comm, (eulerFactor_mul_inv_eq_one α₁ β X hne₁).2,
    (eulerFactor_mul_inv_eq_one α₂ β X hne₂).2, one_mul]

/-- Right isobaric direct-sum multiplicativity for `eulerInvFactor` and `eulerFactor`. -/
theorem eulerFactor_isobaric_right {K : Type*} [Field K] {n m₁ m₂ : ℕ}
    (α : Fin n → K) (β₁ : Fin m₁ → K) (β₂ : Fin m₂ → K) (X : K)
    (hne₁ : ∀ (i : Fin n) (j : Fin m₁), α i * β₁ j * X ≠ 1)
    (hne₂ : ∀ (i : Fin n) (j : Fin m₂), α i * β₂ j * X ≠ 1) :
    eulerInvFactor α (isobaricSumTuple β₁ β₂) X = eulerInvFactor α β₁ X * eulerInvFactor α β₂ X ∧
      eulerFactor α (isobaricSumTuple β₁ β₂) X = eulerFactor α β₁ X * eulerFactor α β₂ X := by
  have hs₁ : ∀ (j : Fin m₁) (i : Fin n), β₁ j * α i * X ≠ 1 :=
    fun j i ↦ by simpa [mul_comm (β₁ j) (α i)] using hne₁ i j
  have hs₂ : ∀ (j : Fin m₂) (i : Fin n), β₂ j * α i * X ≠ 1 :=
    fun j i ↦ by simpa [mul_comm (β₂ j) (α i)] using hne₂ i j
  have hsum : ∀ (i : Fin n) (j : Fin (m₁ + m₂)), α i * isobaricSumTuple β₁ β₂ j * X ≠ 1 := by
    intro i j
    refine Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) j
    · simpa [isobaricSumTuple] using hne₁ i j₁
    · simpa [isobaricSumTuple] using hne₂ i j₂
  have h := eulerFactor_isobaric_left β₁ β₂ α X hs₁ hs₂
  rw [(eulerFactor_comm α (isobaricSumTuple β₁ β₂) X hsum).1,
    (eulerFactor_comm α (isobaricSumTuple β₁ β₂) X hsum).2, h.1, h.2.1,
    (eulerFactor_comm β₁ α X hs₁).1, (eulerFactor_comm β₂ α X hs₂).1,
    (eulerFactor_comm β₁ α X hs₁).2, (eulerFactor_comm β₂ α X hs₂).2]
  exact ⟨rfl, rfl⟩

/-- Self-contragredient `GL_n × GL_n` decomposition into `ζ_{F,v}(s) L_v(s, π, Ad)` (`2 ≤ n`). -/
theorem eulerFactor_contragredient_decomp {K : Type*} [Field K] {n : ℕ}
    (hn : 2 ≤ n) (α : Fin n → K) (hα : ∀ i : Fin n, α i ≠ 0) {X : K} (hX : X ≠ 1)
    (hadj : ∀ i : Fin n, ∀ j ∈ Finset.univ.erase i, α i * (α j)⁻¹ * X ≠ 1) :
    eulerInvFactor α (contragredientTuple α) X = localZetaInvFactor X * adjointInvFactor α X ∧
      eulerFactor α (contragredientTuple α) X = localZetaFactor X * adjointEulerFactor α X := by
  have hn1 : 1 ≤ n := Nat.le_trans (by decide : 1 ≤ 2) hn
  have hzeta_ne : localZetaInvFactor X ≠ 0 := sub_ne_zero.mpr (Ne.symm hX)
  have hadj_ne : adjointInvFactor α X ≠ 0 := by
    simp only [adjointInvFactor, hn1, ↓reduceIte]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ ↦
      Finset.prod_ne_zero_iff.mpr fun j hj ↦ sub_ne_zero.mpr (Ne.symm (hadj i j hj)))
      (pow_ne_zero _ hzeta_ne)
  have hrow : ∀ i : Fin n, (∏ j : Fin n, (1 - α i * contragredientTuple α j * X)) =
      (1 - X) * ∏ j ∈ Finset.univ.erase i, (1 - α i * (α j)⁻¹ * X) := fun i ↦ by
    conv_lhs => rw [← Finset.insert_erase (Finset.mem_univ i)]
    rw [Finset.prod_insert (Finset.notMem_erase i Finset.univ)]
    simp only [contragredientTuple, mul_inv_cancel₀ (hα i), one_mul]
  have hinv : eulerInvFactor α (contragredientTuple α) X =
      localZetaInvFactor X * adjointInvFactor α X := by
    unfold eulerInvFactor localZetaInvFactor adjointInvFactor
    simp only [hn1, ↓reduceIte]
    simp_rw [hrow]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
    have hpow : (1 - X) ^ n = (1 - X) * (1 - X) ^ (n - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hn1]
      rw [pow_succ, mul_comm]
    rw [hpow]
    ring
  refine ⟨hinv, mul_right_cancel₀ (mul_ne_zero hzeta_ne hadj_ne) ?_⟩
  rw [← hinv, eulerFactor, inv_mul_cancel₀ (hinv.symm ▸ mul_ne_zero hzeta_ne hadj_ne), hinv,
    localZetaFactor, adjointEulerFactor, mul_mul_mul_comm, inv_mul_cancel₀ hzeta_ne,
    inv_mul_cancel₀ hadj_ne, one_mul]

/-! ### Section 2: Complete Homogeneous and Schur Polynomials in Ranks 1, 2, 3, and `n` -/

/-- Division-free prefix folding recurrence for complete homogeneous symmetric polynomials. -/
def homogPrefix {K : Type*} [CommRing K] : ℕ → (ℕ → K) → ℕ → K
  | 0, _, 0 => 1
  | 0, _, _ + 1 => 0
  | m + 1, f, d => ∑ kl ∈ Finset.antidiagonal d, f m ^ kl.1 * homogPrefix m f kl.2

/-- Complete homogeneous symmetric polynomial `h_d(α)` of degree `d` in `n` Satake variables. -/
def completeHomog {K : Type*} [CommRing K] {n : ℕ} (α : Fin n → K) (d : ℕ) : K :=
  homogPrefix n (fun i ↦ if h : i < n then α ⟨i, h⟩ else 0) d

/-- Rank-1 Schur polynomial `s_{(d)}(a) = a^d` for a single scalar Satake root `a : K`. -/
def schurRankOne {K : Type*} [CommRing K] (a : K) (d : ℕ) : K := a ^ d

/-- Explicit rank-2 complete homogeneous polynomial `h_d(α₀, α₁) = ∑_{p+q=d} α₀^p α₁^q`. -/
def homogRankTwo {K : Type*} [CommRing K] (α : Fin 2 → K) (d : ℕ) : K :=
  ∑ kl ∈ Finset.antidiagonal d, α 0 ^ kl.1 * α 1 ^ kl.2

/-- Rank-2 Schur polynomial `s_{(a, b)}(α₀, α₁) = (α₀ α₁)^b h_{a-b}(α₀, α₁)` for `b ≤ a`. -/
def schurRankTwo {K : Type*} [CommRing K] (α : Fin 2 → K) (a b : ℕ) : K :=
  if b ≤ a then (α 0 * α 1) ^ b * homogRankTwo α (a - b) else 0

/-- Two-row Jacobi–Trudi determinant `h_a h_b - h_{a+1} h_{b-1}` associated to `h : ℕ → K`. -/
def jtTwoRow {K : Type*} [CommRing K] (h : ℕ → K) (a b : ℕ) : K :=
  match b with
  | 0 => h a
  | b' + 1 => if b' + 1 ≤ a then h a * h (b' + 1) - h (a + 1) * h b' else 0

/-- Three-row `GL_3` Schur polynomial `s_{(a, b, c)}(α)` via Gelfand–Tsetlin branching. -/
def schurRankThree {K : Type*} [CommRing K] (α : Fin 3 → K) (a b c : ℕ) : K :=
  if c ≤ b ∧ b ≤ a then
    (α 0 * α 1 * α 2) ^ c * ∑ m₁ ∈ Finset.Icc (b - c) (a - c), ∑ m₂ ∈ Finset.range (b - c + 1),
      schurRankTwo (fun i ↦ α i.castSucc) m₁ m₂ * α 2 ^ (a - c + (b - c) - (m₁ + m₂))
  else 0

private theorem homogPrefix_zero_deg {K : Type*} [CommRing K] (m : ℕ) (f : ℕ → K) :
    homogPrefix m f 0 = 1 := by
  induction m with | zero => rfl | succ m ih => simp [homogPrefix, ih]

private theorem homogPrefix_congr {K : Type*} [CommRing K] (m : ℕ) {f g : ℕ → K}
    (hfg : ∀ i < m, f i = g i) (d : ℕ) : homogPrefix m f d = homogPrefix m g d := by
  induction m generalizing d with
  | zero => cases d with | zero => rfl | succ _ => rfl
  | succ m ih =>
    exact Finset.sum_congr rfl (fun kl _ ↦ by
      rw [hfg m (Nat.lt_succ_self m), ih (fun i hi ↦ hfg i (Nat.lt_succ_of_lt hi)) kl.2])

/-- Degree-zero normalization `h_0(α) = 1` for `homogPrefix` and `completeHomog`. -/
@[scoped simp] theorem completeHomog_zero {K : Type*} [CommRing K] {n : ℕ} (α : Fin n → K) :
    homogPrefix n (fun i ↦ if h : i < n then α ⟨i, h⟩ else 0) 0 = 1 ∧ completeHomog α 0 = 1 :=
  ⟨homogPrefix_zero_deg n _, homogPrefix_zero_deg n _⟩

/-- Rank-1 Schur polynomial degree-zero value and step recurrence. -/
theorem schurRankOne_recurrence {K : Type*} [CommRing K] (a : K) (d : ℕ) :
    schurRankOne a 0 = 1 ∧ schurRankOne a (d + 1) = a * schurRankOne a d :=
  ⟨pow_zero a, by simp only [schurRankOne, pow_succ, mul_comm]⟩

/-- Degree-zero normalization and step recurrence `h_{d+1}(α₀, α₁) = α₁^{d+1} + α₀ h_d(α₀, α₁)`. -/
theorem homogRankTwo_recurrence {K : Type*} [CommRing K] (α : Fin 2 → K) (d : ℕ) :
    homogRankTwo α 0 = 1 ∧ homogRankTwo α (d + 1) = α 1 ^ (d + 1) + α 0 * homogRankTwo α d := by
  refine ⟨by simp [homogRankTwo], ?_⟩
  unfold homogRankTwo
  rw [Finset.Nat.sum_antidiagonal_succ, pow_zero, one_mul, Finset.mul_sum]
  exact congrArg (α 1 ^ (d + 1) + ·) (Finset.sum_congr rfl (fun _ _ ↦ by ring))

/-- Agreement between `completeHomog` at `n = 2` and the explicit sum `homogRankTwo`. -/
theorem completeHomog_fin_two_eq {K : Type*} [CommRing K] (α : Fin 2 → K) (d : ℕ) :
    completeHomog α d = homogRankTwo α d := by
  unfold completeHomog homogPrefix homogRankTwo
  have h1 : ∀ k : ℕ, homogPrefix 1 (fun i ↦ if h : i < 2 then α ⟨i, h⟩ else 0) k = α 0 ^ k := by
    intro k
    unfold homogPrefix
    rw [Finset.sum_eq_single (k, 0)]
    · simp [homogPrefix]
    · rintro ⟨u, _ | v⟩ hmem hne
      · have hm := Finset.mem_antidiagonal.mp hmem
        exact absurd (Prod.ext (show (u, 0).1 = (k, 0).1 by omega) rfl) hne
      · simp [homogPrefix]
    · exact fun hk ↦ absurd (Finset.mem_antidiagonal.mpr (add_zero k)) hk
  rw [← Finset.Nat.sum_antidiagonal_swap]
  refine Finset.sum_congr rfl (fun kl _ ↦ ?_)
  simp only [Prod.swap, Nat.lt_succ_self, ↓reduceDIte, h1]
  exact mul_comm _ _

/-- Weyl denominator identity `(α₀ - α₁) h_d(α₀, α₁) = α₀^{d+1} - α₁^{d+1}` and swap symmetry. -/
theorem homogRankTwo_weyl_and_swap {K : Type*} [CommRing K] (α : Fin 2 → K) (d : ℕ) :
    (α 0 - α 1) * homogRankTwo α d = α 0 ^ (d + 1) - α 1 ^ (d + 1) ∧
      homogRankTwo (pairTuple (α 1) (α 0)) d = homogRankTwo α d := by
  constructor
  · induction d with
    | zero =>
      rw [(homogRankTwo_recurrence α 0).1]
      ring
    | succ d ih =>
      rw [(homogRankTwo_recurrence α d).2]
      linear_combination α 0 * ih
  · unfold homogRankTwo
    rw [← Finset.Nat.sum_antidiagonal_swap]
    refine Finset.sum_congr rfl (fun p _ ↦ ?_)
    simp only [Prod.swap, (pairTuple_eval (α 1) (α 0)).1, (pairTuple_eval (α 1) (α 0)).2, mul_comm]

/-- Evaluation of `schurRankTwo` on shifted dominant pairs `(b + d, b)`. -/
@[scoped simp] theorem schurRankTwo_add_left {K : Type*} [CommRing K] (α : Fin 2 → K) (d b : ℕ) :
    schurRankTwo α (b + d) b = (α 0 * α 1) ^ b * homogRankTwo α d := by simp [schurRankTwo]

/-- Evaluation of `schurRankTwo` on mirabolic pairs `(d, 0)`. -/
@[scoped simp] theorem schurRankTwo_zero_right {K : Type*} [CommRing K] (α : Fin 2 → K) (d : ℕ) :
    schurRankTwo α d 0 = homogRankTwo α d := by simp [schurRankTwo]

/-- Weyl character quotient formula for `schurRankTwo` when `b ≤ a` and `α₀ ≠ α₁`. -/
theorem schurRankTwo_weyl_div {K : Type*} [Field K] (α : Fin 2 → K) {a b : ℕ}
    (hba : b ≤ a) (hne : α 0 ≠ α 1) :
    schurRankTwo α a b = (α 0 ^ (a + 1) * α 1 ^ b - α 0 ^ b * α 1 ^ (a + 1)) / (α 0 - α 1) := by
  unfold schurRankTwo
  simp only [hba, ↓reduceIte]
  rw [eq_div_iff (sub_ne_zero.mpr hne)]
  calc (α 0 * α 1) ^ b * homogRankTwo α (a - b) * (α 0 - α 1)
      = (α 0 * α 1) ^ b * (α 0 ^ (a - b + 1) - α 1 ^ (a - b + 1)) := by
        linear_combination (α 0 * α 1) ^ b * (homogRankTwo_weyl_and_swap α (a - b)).1
    _ = α 0 ^ (b + (a - b + 1)) * α 1 ^ b - α 0 ^ b * α 1 ^ (b + (a - b + 1)) := by ring
    _ = α 0 ^ (a + 1) * α 1 ^ b - α 0 ^ b * α 1 ^ (a + 1) := by
        rw [show b + (a - b + 1) = a + 1 by omega]

private theorem homogRankTwo_shift_diff {K : Type*} [CommRing K] (α : Fin 2 → K) (d b : ℕ) :
    homogRankTwo α (b + 1 + d) - α 1 ^ (d + 1) * homogRankTwo α b =
      α 0 ^ (b + 1) * homogRankTwo α d := by
  induction b with
  | zero =>
    rw [show 0 + 1 + d = d + 1 by omega, (homogRankTwo_recurrence α d).2,
      (homogRankTwo_recurrence α 0).1]
    ring
  | succ b ih =>
    rw [show b + 1 + 1 + d = (b + 1 + d) + 1 by omega, (homogRankTwo_recurrence α (b + 1 + d)).2,
      (homogRankTwo_recurrence α b).2, show b + 1 + d + 1 = (d + 1) + (b + 1) by omega, pow_add]
    linear_combination α 0 * ih

/-- Two-row Jacobi–Trudi identity `jtTwoRow (homogRankTwo α) a b = schurRankTwo α a b` in rank 2. -/
theorem jtTwoRow_homogRankTwo {K : Type*} [CommRing K] (α : Fin 2 → K) (a b : ℕ) :
    jtTwoRow (homogRankTwo α) a b = schurRankTwo α a b := by
  cases b with
  | zero => simp [jtTwoRow]
  | succ b' =>
    dsimp only [jtTwoRow]
    by_cases hle : b' + 1 ≤ a
    · simp only [hle, ↓reduceIte]
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
      rw [schurRankTwo_add_left, (homogRankTwo_recurrence α b').2,
        (homogRankTwo_recurrence α (b' + 1 + d)).2,
        show b' + 1 + d + 1 = (b' + 1) + (d + 1) by omega, pow_add]
      linear_combination α 1 ^ (b' + 1) * homogRankTwo_shift_diff α d b'
    · simp only [schurRankTwo, hle, ↓reduceIte]

private theorem completeHomog_fin_three_decomp {K : Type*} [CommRing K] (α : Fin 3 → K) (d : ℕ) :
    completeHomog α d =
      ∑ kl ∈ Finset.antidiagonal d, α 2 ^ kl.1 * homogRankTwo (fun i ↦ α i.castSucc) kl.2 := by
  unfold completeHomog homogPrefix
  refine Finset.sum_congr rfl (fun kl _ ↦ ?_)
  have h2 : (⟨2, Nat.lt_succ_self 2⟩ : Fin 3) = 2 := rfl
  simp only [Nat.lt_succ_self, ↓reduceDIte, h2]
  refine congrArg (α 2 ^ kl.1 * ·) ((homogPrefix_congr 2 ?_ kl.2).trans
    (completeHomog_fin_two_eq (fun j ↦ α j.castSucc) kl.2))
  intro i hi
  simp only [hi, Nat.lt_trans hi (by decide : 2 < 3), ↓reduceDIte]
  rfl

/-- Rank-3 complete homogeneous recurrence `h_{d+1}(α₀, α₁, α₂) = h_{d+1}(α₀, α₁) + α₂ h_d(α)`. -/
theorem completeHomog_fin_three_succ {K : Type*} [CommRing K] (α : Fin 3 → K) (d : ℕ) :
    completeHomog α (d + 1) =
      homogRankTwo (fun i ↦ α i.castSucc) (d + 1) + α 2 * completeHomog α d := by
  rw [completeHomog_fin_three_decomp α (d + 1), completeHomog_fin_three_decomp α d,
    Finset.Nat.sum_antidiagonal_succ, pow_zero, one_mul, Finset.mul_sum]
  exact congrArg (homogRankTwo (fun i ↦ α i.castSucc) (d + 1) + ·)
    (Finset.sum_congr rfl (fun _ _ ↦ by ring))

private theorem completeHomog_fin_three_range {K : Type*} [CommRing K] (α : Fin 3 → K) (d : ℕ) :
    completeHomog α d =
      ∑ k ∈ Finset.range (d + 1), homogRankTwo (fun i ↦ α i.castSucc) k * α 2 ^ (d - k) := by
  rw [completeHomog_fin_three_decomp, ← Finset.Nat.sum_antidiagonal_swap]
  dsimp only [Prod.swap]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun k v ↦ α 2 ^ v * homogRankTwo (fun i ↦ α i.castSucc) k)]
  exact Finset.sum_congr rfl (fun _ _ ↦ by ring)

/-- Central-shift decoupling and Jacobi–Trudi identity for `schurRankThree` when `c ≤ b ≤ a`. -/
theorem schurRankThree_jacobiTrudi {K : Type*} [CommRing K] (α : Fin 3 → K)
    {a b c : ℕ} (hcb : c ≤ b) (hba : b ≤ a) :
    schurRankThree α a b c = (α 0 * α 1 * α 2) ^ c * schurRankThree α (a - c) (b - c) 0 ∧
      schurRankThree α (a - c) (b - c) 0 = jtTwoRow (completeHomog α) (a - c) (b - c) := by
  have hsub_le : b - c ≤ a - c := Nat.sub_le_sub_right hba c
  have hfirst : schurRankThree α a b c =
      (α 0 * α 1 * α 2) ^ c * schurRankThree α (a - c) (b - c) 0 := by
    simp [schurRankThree, hcb, hba, hsub_le]
  suffices hmain : ∀ v d : ℕ,
      schurRankThree α (v + d) v 0 = jtTwoRow (completeHomog α) (v + d) v by
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hsub_le
    have hvd := hmain (b - c) d
    rw [← hd] at hvd
    exact ⟨hfirst, hvd⟩
  intro v d
  cases v with
  | zero =>
    simp only [zero_add, jtTwoRow, schurRankThree, le_refl, Nat.zero_le, and_self, ↓reduceIte,
      pow_zero, one_mul, Nat.sub_zero, Finset.range_one, Finset.sum_singleton,
      schurRankTwo_zero_right, add_zero]
    rw [show Finset.Icc 0 d = Finset.range (d + 1) from Finset.ext (fun _ ↦ by simp),
      completeHomog_fin_three_range]
  | succ v' =>
    let α' : Fin 2 → K := fun i ↦ α i.castSucc
    have hrow : ∀ u : ℕ, v' + 1 ≤ u →
        (∑ m₂ ∈ Finset.range (v' + 2), schurRankTwo α' u m₂ * α 2 ^ (v' + 1 - m₂)) =
          homogRankTwo α' u * completeHomog α (v' + 1) -
            homogRankTwo α' (u + 1) * completeHomog α v' := fun u hu ↦ by
      rw [Finset.sum_range_succ']
      simp only [schurRankTwo_zero_right, Nat.sub_zero]
      have htail : ∀ k ∈ Finset.range (v' + 1),
          schurRankTwo α' u (k + 1) * α 2 ^ (v' + 1 - (k + 1)) =
            homogRankTwo α' u * (homogRankTwo α' (k + 1) * α 2 ^ (v' - k)) -
              homogRankTwo α' (u + 1) * (homogRankTwo α' k * α 2 ^ (v' - k)) := fun k hk ↦ by
        have hku : k + 1 ≤ u := Nat.le_trans (Finset.mem_range.mp hk) hu
        rw [← jtTwoRow_homogRankTwo]
        dsimp only [jtTwoRow]
        simp only [hku, ↓reduceIte, Nat.succ_sub_succ]
        ring
      rw [Finset.sum_congr rfl htail, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      have hc1 : completeHomog α (v' + 1) = (∑ k ∈ Finset.range (v' + 1),
          homogRankTwo α' (k + 1) * α 2 ^ (v' - k)) + α 2 ^ (v' + 1) := by
        rw [completeHomog_fin_three_range α (v' + 1), Finset.sum_range_succ',
          (homogRankTwo_recurrence α' 0).1, one_mul, Nat.sub_zero]
        exact congrArg (· + α 2 ^ (v' + 1))
          (Finset.sum_congr rfl (fun _ _ ↦ by rw [Nat.succ_sub_succ]))
      rw [hc1, ← completeHomog_fin_three_range α v']
      ring
    induction d with
    | zero =>
      simp only [add_zero, schurRankThree, Nat.zero_le, le_refl, and_self, ↓reduceIte, pow_zero,
        one_mul, Nat.sub_zero, Finset.Icc_self, Finset.sum_singleton, jtTwoRow]
      rw [Finset.sum_congr rfl (fun m₂ _ ↦ by
          rw [show v' + 1 + (v' + 1) - (v' + 1 + m₂) = v' + 1 - m₂ by omega]), hrow (v' + 1) le_rfl]
      linear_combination -(completeHomog α (v' + 1)) * completeHomog_fin_three_succ α v' +
        completeHomog α v' * completeHomog_fin_three_succ α (v' + 1)
    | succ d ih =>
      unfold schurRankThree at ih ⊢
      have hle1 : v' + 1 ≤ v' + 1 + d := Nat.le_add_right _ _
      have hle2 : v' + 1 ≤ v' + 1 + (d + 1) := Nat.le_add_right _ _
      simp only [Nat.zero_le, hle1, and_self, ↓reduceIte, pow_zero, one_mul, Nat.sub_zero] at ih
      simp only [Nat.zero_le, hle2, and_self, ↓reduceIte, pow_zero, one_mul, Nat.sub_zero]
      rw [show v' + 1 + (d + 1) = (v' + 1 + d) + 1 by omega,
        Finset.sum_Icc_succ_top (Nat.le_succ_of_le hle1)]
      have hprev : (∑ x ∈ Finset.Icc (v' + 1) (v' + 1 + d), ∑ m₂ ∈ Finset.range (v' + 2),
            schurRankTwo α' x m₂ * α 2 ^ (v' + 1 + d + 1 + (v' + 1) - (x + m₂))) =
          α 2 * ∑ x ∈ Finset.Icc (v' + 1) (v' + 1 + d), ∑ m₂ ∈ Finset.range (v' + 2),
            schurRankTwo α' x m₂ * α 2 ^ (v' + 1 + d + (v' + 1) - (x + m₂)) := by
        simp_rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun x hx ↦ Finset.sum_congr rfl (fun m₂ hm₂ ↦ ?_))
        have hx_le := (Finset.mem_Icc.mp hx).2
        have hm₂_le := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm₂)
        rw [show v' + 1 + d + 1 + (v' + 1) - (x + m₂) =
          (v' + 1 + d + (v' + 1) - (x + m₂)) + 1 by omega, pow_succ]
        ring
      rw [hprev, ih, Finset.sum_congr rfl (fun m₂ _ ↦ by
          rw [show v' + 1 + d + 1 + (v' + 1) - (v' + 1 + d + 1 + m₂) = v' + 1 - m₂ by omega]),
        hrow (v' + 1 + d + 1) (by omega)]
      dsimp only [jtTwoRow]
      have hle3 : v' + 1 ≤ v' + 1 + d + 1 := by omega
      simp only [hle1, hle3, ↓reduceIte]
      linear_combination -(completeHomog α (v' + 1)) * completeHomog_fin_three_succ α (v' + 1 + d) +
        completeHomog α v' * completeHomog_fin_three_succ α (v' + 1 + d + 1)

/-! ### Section 3: Degree-`N` Cauchy–Littlewood Summation by Parts -/

private theorem antidiag_peel_ends {K : Type*} [CommRing K] (F : ℕ → ℕ → K) (m : ℕ) :
    (∑ uv ∈ Finset.antidiagonal (m + 2), F uv.1 uv.2) =
      F 0 (m + 2) + F (m + 2) 0 + ∑ uv ∈ Finset.antidiagonal m, F (uv.1 + 1) (uv.2 + 1) := by
  rw [show m + 2 = (m + 1) + 1 from rfl, Finset.Nat.sum_antidiagonal_succ]
  have hs1 : (∑ p ∈ Finset.antidiagonal (m + 1), F (p.1 + 1) p.2) =
      ∑ p ∈ Finset.antidiagonal (m + 1), F (p.2 + 1) p.1 := by
    conv_lhs => rw [← Finset.Nat.sum_antidiagonal_swap]
    rfl
  have hs2 : (∑ p ∈ Finset.antidiagonal m, F (p.2 + 1) (p.1 + 1)) =
      ∑ p ∈ Finset.antidiagonal m, F (p.1 + 1) (p.2 + 1) := by
    conv_lhs => rw [← Finset.Nat.sum_antidiagonal_swap]
    rfl
  rw [hs1, Finset.Nat.sum_antidiagonal_succ, hs2, ← add_assoc]

private theorem schurRankTwo_peel_step {K : Type*} [CommRing K] (β : Fin 2 → K)
    {N b : ℕ} (hb : 2 * b + 2 ≤ N) :
    schurRankTwo β (N - b) b = β 0 ^ b * β 1 ^ (N - b) + β 0 ^ (N - b) * β 1 ^ b +
      schurRankTwo β (N - (b + 1)) (b + 1) := by
  have hb1 : b ≤ N - b := by omega
  have hb2 : b + 1 ≤ N - (b + 1) := by omega
  simp only [schurRankTwo, hb1, hb2, ↓reduceIte]
  rw [show N - b - b = (N - (b + 1) - (b + 1)) + 2 by omega]
  set m := N - (b + 1) - (b + 1)
  have hpeel : homogRankTwo β (m + 2) =
      β 1 ^ (m + 2) + β 0 ^ (m + 2) + β 0 * β 1 * homogRankTwo β m := by
    unfold homogRankTwo
    rw [antidiag_peel_ends (fun u v ↦ β 0 ^ u * β 1 ^ v) m]
    simp only [pow_zero, one_mul, mul_one, Finset.mul_sum]
    exact congrArg (β 1 ^ (m + 2) + β 0 ^ (m + 2) + ·) (Finset.sum_congr rfl (fun _ _ ↦ by ring))
  rw [hpeel]
  calc (β 0 * β 1) ^ b * (β 1 ^ (m + 2) + β 0 ^ (m + 2) + β 0 * β 1 * homogRankTwo β m)
      = β 0 ^ b * β 1 ^ (b + (m + 2)) + β 0 ^ (b + (m + 2)) * β 1 ^ b +
          (β 0 * β 1) ^ (b + 1) * homogRankTwo β m := by ring
    _ = β 0 ^ b * β 1 ^ (N - b) + β 0 ^ (N - b) * β 1 ^ b +
          (β 0 * β 1) ^ (b + 1) * homogRankTwo β m := by rw [show b + (m + 2) = N - b by omega]

private theorem cauchy_peel_invariant {K : Type*} [CommRing K]
    (h : ℕ → K) (hh0 : h 0 = 1) (β : Fin 2 → K) (N : ℕ) :
    ∀ r : ℕ, 2 * (r + 1) ≤ N →
      (∑ uv ∈ Finset.antidiagonal N, h uv.1 * h uv.2 * β 0 ^ uv.1 * β 1 ^ uv.2) =
        (∑ b ∈ Finset.range (r + 1), jtTwoRow h (N - b) b * schurRankTwo β (N - b) b) -
          h (N - r) * h r * schurRankTwo β (N - (r + 1)) (r + 1) +
          (β 0 * β 1) ^ (r + 1) * ∑ uv ∈ Finset.antidiagonal (N - 2 * (r + 1)),
            h (uv.1 + r + 1) * h (uv.2 + r + 1) * β 0 ^ uv.1 * β 1 ^ uv.2 := by
  intro r
  induction r with
  | zero =>
    intro hr
    have hN : N = (N - 2) + 2 := by omega
    conv_lhs => rw [hN]
    rw [antidiag_peel_ends (fun u v ↦ h u * h v * β 0 ^ u * β 1 ^ v) (N - 2), ← hN,
      Finset.range_one, Finset.sum_singleton]
    dsimp only [jtTwoRow]
    have hstep := schurRankTwo_peel_step β (by omega : 2 * 0 + 2 ≤ N)
    simp only [Nat.sub_zero, zero_add, pow_zero, one_mul, mul_one] at hstep ⊢
    rw [hh0, hstep, pow_one, Finset.mul_sum, show (∑ uv ∈ Finset.antidiagonal (N - 2),
        h (uv.1 + 1) * h (uv.2 + 1) * β 0 ^ (uv.1 + 1) * β 1 ^ (uv.2 + 1)) =
      ∑ uv ∈ Finset.antidiagonal (N - 2),
        β 0 * β 1 * (h (uv.1 + 1) * h (uv.2 + 1) * β 0 ^ uv.1 * β 1 ^ uv.2)
      from Finset.sum_congr rfl (fun _ _ ↦ by ring)]
    ring
  | succ r ih =>
    intro hr
    rw [ih (by omega : 2 * (r + 1) ≤ N), show N - 2 * (r + 1) = (N - 2 * (r + 2)) + 2 by omega,
      antidiag_peel_ends (fun u v ↦ h (u + r + 1) * h (v + r + 1) * β 0 ^ u * β 1 ^ v)
        (N - 2 * (r + 2))]
    have idx3 : r + 1 + (N - 2 * (r + 2) + 2) = N - (r + 1) := by omega
    simp only [show 0 + r + 1 = r + 1 by omega,
      show N - 2 * (r + 2) + 2 + r + 1 = N - (r + 1) by omega, pow_zero, mul_one]
    rw [Finset.sum_range_succ (fun b ↦ jtTwoRow h (N - b) b * schurRankTwo β (N - b) b) (r + 1)]
    have hjt : jtTwoRow h (N - (r + 1)) (r + 1) =
        h (N - (r + 1)) * h (r + 1) - h (N - r) * h r := by
      dsimp only [jtTwoRow]
      have hle : r + 1 ≤ N - (r + 1) := by omega
      simp only [hle, ↓reduceIte, show N - (r + 1) + 1 = N - r by omega]
    have hstep := schurRankTwo_peel_step β (by omega : 2 * (r + 1) + 2 ≤ N)
    have hp1 : (β 0 * β 1) ^ (r + 1) * β 1 ^ (N - 2 * (r + 2) + 2) =
        β 0 ^ (r + 1) * β 1 ^ (N - (r + 1)) := by rw [mul_pow, mul_assoc, ← pow_add, idx3]
    have hp2 : (β 0 * β 1) ^ (r + 1) * β 0 ^ (N - 2 * (r + 2) + 2) =
        β 0 ^ (N - (r + 1)) * β 1 ^ (r + 1) := by rw [mul_pow, mul_right_comm, ← pow_add, idx3]
    have hsum_shift : (β 0 * β 1) ^ (r + 1) * (∑ uv ∈ Finset.antidiagonal (N - 2 * (r + 2)),
          h (uv.1 + 1 + r + 1) * h (uv.2 + 1 + r + 1) * β 0 ^ (uv.1 + 1) * β 1 ^ (uv.2 + 1)) =
        (β 0 * β 1) ^ (r + 1 + 1) * ∑ uv ∈ Finset.antidiagonal (N - 2 * (r + 1 + 1)),
          h (uv.1 + (r + 1) + 1) * h (uv.2 + (r + 1) + 1) * β 0 ^ uv.1 * β 1 ^ uv.2 := by
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun uv _ ↦ ?_)
      rw [show uv.1 + 1 + r + 1 = uv.1 + (r + 1) + 1 by omega,
        show uv.2 + 1 + r + 1 = uv.2 + (r + 1) + 1 by omega]
      ring
    rw [hjt]
    linear_combination -(h (N - (r + 1)) * h (r + 1)) * hstep +
      h (r + 1) * h (N - (r + 1)) * hp1 + h (N - (r + 1)) * h (r + 1) * hp2 + hsum_shift

/-- Degree-`N` algebraic Cauchy–Littlewood identity for `jtTwoRow` paired with `schurRankTwo`. -/
theorem cauchy_degree_two_row {K : Type*} [CommRing K]
    (h : ℕ → K) (hh0 : h 0 = 1) (β : Fin 2 → K) (N : ℕ) :
    (∑ uv ∈ Finset.antidiagonal N, h uv.1 * h uv.2 * β 0 ^ uv.1 * β 1 ^ uv.2) =
      ∑ b ∈ Finset.range (N / 2 + 1), jtTwoRow h (N - b) b * schurRankTwo β (N - b) b := by
  rcases Nat.lt_or_ge N 2 with hlt | hge
  · interval_cases N
    · rw [Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
      simp [jtTwoRow, hh0, (homogRankTwo_recurrence β 0).1]
    · rw [Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero, Finset.sum_singleton,
        show 1 / 2 + 1 = 1 from rfl, Finset.range_one, Finset.sum_singleton]
      dsimp only [jtTwoRow]
      rw [Nat.sub_zero, schurRankTwo_zero_right, (homogRankTwo_recurrence β 0).2,
        (homogRankTwo_recurrence β 0).1, hh0]
      ring
  · set r := N / 2 - 1
    rw [cauchy_peel_invariant h hh0 β N r (by omega), show N / 2 + 1 = (r + 1) + 1 by omega]
    conv_rhs => rw [Finset.sum_range_succ]
    have hjt : jtTwoRow h (N - (r + 1)) (r + 1) =
        h (N - (r + 1)) * h (r + 1) - h (N - r) * h r := by
      dsimp only [jtTwoRow]
      have hle : r + 1 ≤ N - (r + 1) := by omega
      simp only [hle, ↓reduceIte, show N - (r + 1) + 1 = N - r by omega]
    rcases (by omega : N - 2 * (r + 1) = 0 ∨ N - 2 * (r + 1) = 1) with h0 | h1
    · have hs1 : N - (r + 1) = r + 1 := by omega
      have hsc : schurRankTwo β (N - (r + 1)) (r + 1) = (β 0 * β 1) ^ (r + 1) := by
        rw [hs1]
        simp [schurRankTwo, (homogRankTwo_recurrence β 0).1]
      rw [h0, Finset.Nat.antidiagonal_zero, Finset.sum_singleton, hsc, hjt, hs1]
      dsimp only
      rw [show 0 + r + 1 = r + 1 by omega]
      ring
    · have hs1 : N - (r + 1) = r + 2 := by omega
      have hsc : schurRankTwo β (N - (r + 1)) (r + 1) = (β 0 * β 1) ^ (r + 1) * (β 0 + β 1) := by
        rw [hs1, show r + 2 = (r + 1) + 1 by omega, schurRankTwo_add_left,
          (homogRankTwo_recurrence β 0).2, (homogRankTwo_recurrence β 0).1]
        ring
      rw [h1, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero, Finset.sum_singleton,
        hsc, hjt, hs1]
      dsimp only
      rw [show 1 + r + 1 = r + 2 by omega, show 0 + r + 1 = r + 1 by omega]
      ring

/-! ### Section 4: Borel Modulus Haar Cancellation and Local Dirichlet Variable `q^{-s}` -/

/-- Pairing `⟨2ρ, w⟩ = ∑_{i=0}^{n-1} (n - 1 - 2i) w_i` against the positive root sum of `GL_n`. -/
def borelRhoDoubled {n : ℕ} (w : Fin n → ℕ) : ℝ :=
  ∑ i : Fin n, ((n : ℝ) - 1 - 2 * (i.1 : ℝ)) * (w i : ℝ)

/-- Half Borel modulus `δ_B(a_w)^{1/2} = q^{-⟨2ρ, w⟩ / 2}` at residue cardinality `q`. -/
noncomputable def borelHalfModulus {n : ℕ} (q : ℕ) (w : Fin n → ℕ) : ℝ :=
  (q : ℝ) ^ (-borelRhoDoubled w / 2)

/-- Full Borel modulus `δ_B(a_w) = q^{-⟨2ρ, w⟩}` at residue cardinality `q`. -/
noncomputable def borelModulus {n : ℕ} (q : ℕ) (w : Fin n → ℕ) : ℝ := (q : ℝ) ^ (-borelRhoDoubled w)

/-- Inverse Borel modulus Iwasawa Haar weight `δ_B(a_w)⁻¹ = q^{⟨2ρ, w⟩}` at residue base `q`. -/
noncomputable def borelInvModulus {n : ℕ} (q : ℕ) (w : Fin n → ℕ) : ℝ := (q : ℝ) ^ borelRhoDoubled w

/-- Central torus shift `μ_i + c` adding a uniform coweight `c` to every coordinate. -/
def centralShiftWeight {n : ℕ} (μ : Fin n → ℕ) (c : ℕ) : Fin n → ℕ := fun i ↦ μ i + c

/-- Real local Dirichlet variable `X = q^{-s}` parameterized via `Real.rpow`. -/
noncomputable def localDirichletVar (q : ℕ) (s : ℝ) : ℝ := (q : ℝ) ^ (-s)

/-- Central-torus invariance of `borelRhoDoubled` and Borel Haar cancellation for `2 ≤ q`. -/
theorem borel_modulus_haar_cancel {n : ℕ} {q : ℕ} (hq : 2 ≤ q) (w : Fin n → ℕ) (c : ℕ) :
    borelHalfModulus q w * borelHalfModulus q w = borelModulus q w ∧
      borelHalfModulus q w * borelHalfModulus q w * borelInvModulus q w = 1 ∧
      borelRhoDoubled (centralShiftWeight w c) = borelRhoDoubled w := by
  have h2 : (2 : ℝ) ≤ (q : ℝ) := Nat.ofNat_le_cast.mpr hq
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
  have hsq : borelHalfModulus q w * borelHalfModulus q w = borelModulus q w := by
    rw [borelHalfModulus, borelModulus, ← Real.rpow_add hq_pos]
    ring_nf
  have hcancel : borelHalfModulus q w * borelHalfModulus q w * borelInvModulus q w = 1 := by
    rw [hsq, borelModulus, borelInvModulus, ← Real.rpow_add hq_pos, neg_add_cancel, Real.rpow_zero]
  have hsum_two : ∀ m : ℕ, (∑ k ∈ Finset.range m, 2 * (k : ℝ)) = (m : ℝ) * ((m : ℝ) - 1) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      ring
  have hshift : borelRhoDoubled (centralShiftWeight w c) = borelRhoDoubled w := by
    unfold borelRhoDoubled centralShiftWeight
    have hsplit : (∑ i : Fin n, ((n : ℝ) - 1 - 2 * (i.1 : ℝ)) * ((w i + c : ℕ) : ℝ)) =
        (∑ i : Fin n, ((n : ℝ) - 1 - 2 * (i.1 : ℝ)) * (w i : ℝ)) +
          (∑ i : Fin n, ((n : ℝ) - 1 - 2 * (i.1 : ℝ))) * (c : ℝ) := by
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun _ _ ↦ ?_)
      push_cast
      ring
    rw [hsplit, Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ (n : ℝ) - 1 - 2 * (k : ℝ)) n,
      Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, hsum_two n]
    ring
  exact ⟨hsq, hcancel, hshift⟩

/-- Positivity, powers, and contraction `|(q : ℝ) ^ (-s)| < 1` for `2 ≤ q` and `0 < s`. -/
theorem localDirichletVar_bounds {q : ℕ} (hq : 2 ≤ q) {s : ℝ} (hs : 0 < s) (k : ℕ) :
    0 < localDirichletVar q s ∧ |localDirichletVar q s| < 1 ∧
      localDirichletVar q s ^ k = (q : ℝ) ^ (-(k : ℝ) * s) := by
  have hq_two : (2 : ℝ) ≤ (q : ℝ) := Nat.ofNat_le_cast.mpr hq
  have hpos : 0 < localDirichletVar q s := Real.rpow_pos_of_pos (by linarith) (-s)
  have hlt : |localDirichletVar q s| < 1 := by
    rw [abs_of_pos hpos]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (neg_lt_zero.mpr hs)
  have hpow : localDirichletVar q s ^ k = (q : ℝ) ^ (-(k : ℝ) * s) := by
    rw [localDirichletVar, ← Real.rpow_natCast _ k, ← Real.rpow_mul (by linarith)]
    ring_nf
  exact ⟨hpos, hlt, hpow⟩

/-- Strict rootwise convergence `|α_i β_j q^{-s}| < 1` under Ramanujan-tempered bounds. -/
theorem tempered_satake_conv {n m : ℕ} {q : ℕ} (hq : 2 ≤ q) (α : Fin n → ℝ) (β : Fin m → ℝ)
    {s : ℝ} (hα : ∀ i : Fin n, |α i| ≤ 1) (hβ : ∀ j : Fin m, |β j| ≤ 1) (hs : 0 < s)
    (i : Fin n) (j : Fin m) : |α i * β j * localDirichletVar q s| < 1 := by
  rw [abs_mul, abs_mul]
  have hp : |α i| * |β j| ≤ 1 := by simpa using mul_le_mul (hα i) (hβ j) (abs_nonneg _) zero_le_one
  exact lt_of_le_of_lt (by simpa using mul_le_mul_of_nonneg_right hp (abs_nonneg _))
    (localDirichletVar_bounds hq hs 1).2.1

/-- Strict rootwise convergence `|α_i β_j q^{-s}| < 1` under Jacquet–Shalika exponent bounds. -/
theorem jacquet_shalika_strip_conv {n m : ℕ} {q : ℕ} (hq : 2 ≤ q) (α : Fin n → ℝ) (β : Fin m → ℝ)
    {σ τ s : ℝ} (hα : ∀ i : Fin n, |α i| ≤ (q : ℝ) ^ σ) (hβ : ∀ j : Fin m, |β j| ≤ (q : ℝ) ^ τ)
    (hs : σ + τ < s) (i : Fin n) (j : Fin m) : |α i * β j * localDirichletVar q s| < 1 := by
  have hq_two : (2 : ℝ) ≤ (q : ℝ) := Nat.ofNat_le_cast.mpr hq
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
  have hX_pos : 0 < localDirichletVar q s := Real.rpow_pos_of_pos hq_pos (-s)
  rw [abs_mul, abs_mul, abs_of_pos hX_pos]
  have hprod : |α i| * |β j| ≤ (q : ℝ) ^ (σ + τ) := by
    rw [Real.rpow_add hq_pos σ τ]
    exact mul_le_mul (hα i) (hβ j) (abs_nonneg _) (le_of_lt (Real.rpow_pos_of_pos hq_pos σ))
  calc |α i| * |β j| * localDirichletVar q s ≤ (q : ℝ) ^ (σ + τ) * (q : ℝ) ^ (-s) :=
        mul_le_mul_of_nonneg_right hprod (le_of_lt hX_pos)
    _ = (q : ℝ) ^ (σ + τ + (-s)) := (Real.rpow_add hq_pos (σ + τ) (-s)).symm
    _ < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (by linarith)

/-- Unitary Jacquet–Shalika convergence on `1 ≤ s` when `σ < 1 / 2` and `τ < 1 / 2`. -/
theorem unitary_satake_conv_ge_one {n m : ℕ} {q : ℕ} (hq : 2 ≤ q)
    (α : Fin n → ℝ) (β : Fin m → ℝ) {σ τ s : ℝ} (hσ : σ < 1 / 2) (hτ : τ < 1 / 2)
    (hα : ∀ i : Fin n, |α i| ≤ (q : ℝ) ^ σ) (hβ : ∀ j : Fin m, |β j| ≤ (q : ℝ) ^ τ)
    (hs : 1 ≤ s) (i : Fin n) (j : Fin m) : |α i * β j * localDirichletVar q s| < 1 :=
  jacquet_shalika_strip_conv hq α β hα hβ (by linarith) i j

/-! ### Section 5: Analytic `HasSum` / `Summable` Cauchy–Littlewood Identities over `ℝ` -/

private theorem antidiagSigmaEquiv_summable_and_hasSum {f g : ℕ → ℝ} {S T : ℝ}
    (hf : HasSum f S) (hg : HasSum g T)
    (hfn : Summable (fun n ↦ |f n|)) (hgn : Summable (fun n ↦ |g n|)) :
    HasSum (fun d ↦ ∑ kl ∈ Finset.antidiagonal d, f kl.1 * g kl.2) (S * T) ∧
      Summable (fun d ↦ |∑ kl ∈ Finset.antidiagonal d, f kl.1 * g kl.2|) := by
  let e : (Σ d : ℕ, {kl : ℕ × ℕ // kl ∈ Finset.antidiagonal d}) ≃ ℕ × ℕ :=
    { toFun := fun x ↦ x.2.1
      invFun := fun kl ↦ ⟨kl.1 + kl.2, ⟨kl, Finset.mem_antidiagonal.mpr rfl⟩⟩
      left_inv := fun ⟨_, ⟨_, hkl⟩⟩ ↦ by
        cases Finset.mem_antidiagonal.mp hkl
        rfl
      right_inv := fun _ ↦ rfl }
  have hfn' : Summable (fun n ↦ ‖f n‖) := by simpa only [Real.norm_eq_abs] using hfn
  have hgn' : Summable (fun n ↦ ‖g n‖) := by simpa only [Real.norm_eq_abs] using hgn
  have hsig_hasSum := e.hasSum_iff.mpr (hf.mul hg
    (@summable_mul_of_summable_norm ℝ ℕ ℕ _ _ f g hfn' hgn'))
  have hfib : ∀ d : ℕ, HasSum (fun c : {kl : ℕ × ℕ // kl ∈ Finset.antidiagonal d} ↦
      f c.1.1 * g c.1.2) (∑ kl ∈ Finset.antidiagonal d, f kl.1 * g kl.2) := fun d ↦ by
    rw [← Finset.sum_coe_sort (Finset.antidiagonal d) (fun kl ↦ f kl.1 * g kl.2)]
    exact hasSum_fintype _
  have habs_sig := e.summable_iff.mpr
    (Summable.mul_of_nonneg hfn hgn (fun _ ↦ abs_nonneg _) (fun _ ↦ abs_nonneg _))
  have habs_fib : ∀ d : ℕ, HasSum (fun c : {kl : ℕ × ℕ // kl ∈ Finset.antidiagonal d} ↦
      |f c.1.1| * |g c.1.2|) (∑ kl ∈ Finset.antidiagonal d, |f kl.1| * |g kl.2|) := fun d ↦ by
    rw [← Finset.sum_coe_sort (Finset.antidiagonal d) (fun kl ↦ |f kl.1| * |g kl.2|)]
    exact hasSum_fintype _
  refine ⟨hsig_hasSum.sigma hfib,
    Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun d ↦ ?_)
      (habs_sig.hasSum.sigma habs_fib).summable⟩
  simpa only [abs_mul] using
    Finset.abs_sum_le_sum_abs (fun kl : ℕ × ℕ ↦ f kl.1 * g kl.2) (Finset.antidiagonal d)

private theorem homogPrefix_hasSum (m : ℕ) (f : ℕ → ℝ) (Y : ℝ) (hY : ∀ i < m, |f i * Y| < 1) :
    HasSum (fun d ↦ homogPrefix m f d * Y ^ d) (∏ i ∈ Finset.range m, (1 - f i * Y)⁻¹) ∧
      Summable (fun d ↦ |homogPrefix m f d * Y ^ d|) := by
  induction m with
  | zero =>
    have hfun : (fun d : ℕ ↦ homogPrefix 0 f d * Y ^ d) = fun d ↦ if d = 0 then (1 : ℝ) else 0 :=
      funext (fun d ↦ by cases d with | zero => simp [homogPrefix] | succ _ => simp [homogPrefix])
    have habs : (fun d : ℕ ↦ |homogPrefix 0 f d * Y ^ d|) = fun d ↦ if d = 0 then (1 : ℝ) else 0 :=
      funext (fun d ↦ by cases d with | zero => simp [homogPrefix] | succ _ => simp [homogPrefix])
    rw [Finset.range_zero, Finset.prod_empty, hfun, habs]
    exact ⟨hasSum_ite_eq 0 1, (hasSum_ite_eq 0 (1 : ℝ)).summable⟩
  | succ m ih =>
    obtain ⟨hih_sum, hih_abs⟩ := ih (fun i hi ↦ hY i (Nat.lt_succ_of_lt hi))
    have hm_lt : |f m * Y| < 1 := hY m (Nat.lt_succ_self m)
    have hgeom_abs : Summable (fun k : ℕ ↦ |(f m * Y) ^ k|) := by
      rw [show (fun k : ℕ ↦ |(f m * Y) ^ k|) = fun k ↦ |f m * Y| ^ k
        from funext (fun k ↦ abs_pow _ k)]
      exact summable_geometric_of_abs_lt_one (by simpa only [abs_abs] using hm_lt)
    obtain ⟨hc_sum, hc_abs⟩ := antidiagSigmaEquiv_summable_and_hasSum
      (hasSum_geometric_of_abs_lt_one hm_lt) hih_sum hgeom_abs hih_abs
    have hpt : ∀ d : ℕ,
        (∑ kl ∈ Finset.antidiagonal d, (f m * Y) ^ kl.1 * (homogPrefix m f kl.2 * Y ^ kl.2)) =
          homogPrefix (m + 1) f d * Y ^ d := fun d ↦ by
      rw [show homogPrefix (m + 1) f d =
        ∑ kl ∈ Finset.antidiagonal d, f m ^ kl.1 * homogPrefix m f kl.2 from rfl, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun kl hkl ↦ ?_)
      rw [mul_pow, ← Finset.mem_antidiagonal.mp hkl, pow_add]
      ring
    simp_rw [hpt] at hc_sum hc_abs
    rw [Finset.prod_range_succ, mul_comm _ (1 - f m * Y)⁻¹]
    exact ⟨hc_sum, hc_abs⟩

/-- Rank-`n` `GL_n × GL_1` Cauchy–MacMahon `HasSum` and `Summable` generating-series identity. -/
theorem completeHomog_hasSum_rankN {n : ℕ} (α : Fin n → ℝ) (β X : ℝ)
    (hconv : ∀ i : Fin n, |α i * β * X| < 1) :
    HasSum (fun d ↦ completeHomog α d * β ^ d * X ^ d) (∏ i : Fin n, (1 - α i * β * X)⁻¹) ∧
      Summable (fun d ↦ |completeHomog α d * β ^ d * X ^ d|) := by
  have hpre := homogPrefix_hasSum n (fun i ↦ if h : i < n then α ⟨i, h⟩ else 0) (β * X) (by
    intro i hi
    simp only [hi, ↓reduceDIte, ← mul_assoc]
    exact hconv ⟨i, hi⟩)
  have hpt : ∀ d : ℕ, homogPrefix n (fun i ↦ if h : i < n then α ⟨i, h⟩ else 0) d * (β * X) ^ d =
      completeHomog α d * β ^ d * X ^ d := fun d ↦ by rw [completeHomog, mul_pow, ← mul_assoc]
  have hprod : (∏ i ∈ Finset.range n, (1 - (if h : i < n then α ⟨i, h⟩ else 0) * (β * X))⁻¹) =
      ∏ i : Fin n, (1 - α i * β * X)⁻¹ := by
    rw [← Fin.prod_univ_eq_prod_range
      (fun i ↦ (1 - (if h : i < n then α ⟨i, h⟩ else 0) * (β * X))⁻¹) n]
    refine Finset.prod_congr rfl (fun i _ ↦ ?_)
    simp only [i.isLt, ↓reduceDIte, Fin.eta]
    ring_nf
  simp_rw [hpt] at hpre
  rwa [hprod] at hpre

/-- Exact `GL_3 × GL_1` (`Fin 3`) complete homogeneous `HasSum` identity at `X = q^{-s}`. -/
theorem completeHomog_fin_three_hasSum {q : ℕ} (hq : 2 ≤ q) (α : Fin 3 → ℝ) (β s : ℝ)
    (hconv : ∀ i : Fin 3, |α i * β * localDirichletVar q s| < 1) :
    HasSum (fun d ↦ completeHomog α d * β ^ d * localDirichletVar q s ^ d)
        (∏ i : Fin 3, (1 - α i * β * localDirichletVar q s)⁻¹) ∧
      Summable (fun d ↦ |completeHomog α d * β ^ d * localDirichletVar q s ^ d|) ∧
      0 < localDirichletVar q s := by
  have h2 : (2 : ℝ) ≤ (q : ℝ) := Nat.ofNat_le_cast.mpr hq
  exact ⟨(completeHomog_hasSum_rankN α β _ hconv).1, (completeHomog_hasSum_rankN α β _ hconv).2,
    Real.rpow_pos_of_pos (by linarith) (-s)⟩

private theorem homogRankTwo_abs_le_nonneg (α : Fin 2 → ℝ) (d : ℕ) :
    0 ≤ homogRankTwo (fun i ↦ |α i|) d ∧ |homogRankTwo α d| ≤ homogRankTwo (fun i ↦ |α i|) d := by
  refine ⟨Finset.sum_nonneg (fun _ _ ↦
    mul_nonneg (pow_nonneg (abs_nonneg _) _) (pow_nonneg (abs_nonneg _) _)), ?_⟩
  simpa only [homogRankTwo, abs_mul, abs_pow] using
    Finset.abs_sum_le_sum_abs (fun kl : ℕ × ℕ ↦ α 0 ^ kl.1 * α 1 ^ kl.2) (Finset.antidiagonal d)

private theorem schurRankTwo_abs_le_nonneg (α : Fin 2 → ℝ) (a b : ℕ) :
    0 ≤ schurRankTwo (fun i ↦ |α i|) a b ∧
      |schurRankTwo α a b| ≤ schurRankTwo (fun i ↦ |α i|) a b := by
  unfold schurRankTwo
  by_cases hba : b ≤ a
  · simp only [hba, ↓reduceIte]
    obtain ⟨h0, hle⟩ := homogRankTwo_abs_le_nonneg α (a - b)
    refine ⟨mul_nonneg (pow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) b) h0, ?_⟩
    rw [abs_mul, abs_pow, abs_mul]
    exact mul_le_mul_of_nonneg_left hle (pow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) b)
  · simp [hba]

private theorem schurRankThree_twoRow_abs_le_nonneg (α : Fin 3 → ℝ) (a b : ℕ) :
    0 ≤ schurRankThree (fun i ↦ |α i|) a b 0 ∧
      |schurRankThree α a b 0| ≤ schurRankThree (fun i ↦ |α i|) a b 0 := by
  unfold schurRankThree
  by_cases hba : b ≤ a
  · simp only [Nat.zero_le, hba, and_self, ↓reduceIte, pow_zero, one_mul, Nat.sub_zero]
    refine ⟨Finset.sum_nonneg (fun m₁ _ ↦ Finset.sum_nonneg (fun m₂ _ ↦
      mul_nonneg (schurRankTwo_abs_le_nonneg (fun i ↦ α i.castSucc) m₁ m₂).1
        (pow_nonneg (abs_nonneg _) _))),
      le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum (fun m₁ _ ↦
        le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum (fun m₂ _ ↦ ?_))))⟩
    rw [abs_mul, abs_pow]
    exact mul_le_mul_of_nonneg_right
      (schurRankTwo_abs_le_nonneg (fun i ↦ α i.castSucc) m₁ m₂).2 (pow_nonneg (abs_nonneg _) _)
  · simp [hba]

private theorem hasSum_two_row_cauchy_general {n : ℕ}
    (α : Fin n → ℝ) (β : Fin 2 → ℝ) (X : ℝ) (S : (Fin n → ℝ) → ℕ → ℕ → ℝ)
    (hS_jt : ∀ (γ : Fin n → ℝ) (a b : ℕ), b ≤ a → S γ a b = jtTwoRow (completeHomog γ) a b)
    (hS_abs : ∀ (a b : ℕ), 0 ≤ S (fun i ↦ |α i|) a b ∧ |S α a b| ≤ S (fun i ↦ |α i|) a b)
    (hconv : ∀ (i : Fin n) (j : Fin 2), |α i * β j * X| < 1) :
    HasSum (fun db : ℕ × ℕ ↦ S α (db.2 + db.1) db.2 *
        schurRankTwo β (db.2 + db.1) db.2 * X ^ (2 * db.2 + db.1)) (eulerFactor α β X) ∧
      Summable (fun db : ℕ × ℕ ↦ |S α (db.2 + db.1) db.2 *
        schurRankTwo β (db.2 + db.1) db.2 * X ^ (2 * db.2 + db.1)|) := by
  let e : (Σ N : ℕ, {b : ℕ // b ∈ Finset.range (N / 2 + 1)}) ≃ ℕ × ℕ :=
    { toFun := fun x ↦ (x.1 - 2 * x.2.1, x.2.1)
      invFun := fun db ↦ ⟨2 * db.2 + db.1, ⟨db.2, Finset.mem_range.mpr (by omega)⟩⟩
      left_inv := fun ⟨N, ⟨b, hb⟩⟩ ↦ by
        have hb' := Finset.mem_range.mp hb
        dsimp only
        generalize hd : N - 2 * b = d
        obtain rfl : N = 2 * b + d := by omega
        rfl
      right_inv := fun db ↦ Prod.ext (by simp) rfl }
  have hdeg_hasSum : ∀ (γ : Fin n → ℝ) (δ : Fin 2 → ℝ) (Y : ℝ),
      (∀ (i : Fin n) (j : Fin 2), |γ i * δ j * Y| < 1) →
      HasSum (fun N : ℕ ↦ ∑ b ∈ Finset.range (N / 2 + 1),
        S γ (N - b) b * schurRankTwo δ (N - b) b * Y ^ N) (eulerFactor γ δ Y) := fun γ δ Y hY ↦ by
    obtain ⟨h0_sum, h0_abs⟩ := completeHomog_hasSum_rankN γ (δ 0) Y (fun i ↦ hY i 0)
    obtain ⟨h1_sum, h1_abs⟩ := completeHomog_hasSum_rankN γ (δ 1) Y (fun i ↦ hY i 1)
    obtain ⟨hc_sum, _⟩ := antidiagSigmaEquiv_summable_and_hasSum h0_sum h1_sum h0_abs h1_abs
    have hterm : ∀ N : ℕ, (∑ uv ∈ Finset.antidiagonal N, (completeHomog γ uv.1 * δ 0 ^ uv.1 *
          Y ^ uv.1) * (completeHomog γ uv.2 * δ 1 ^ uv.2 * Y ^ uv.2)) =
        ∑ b ∈ Finset.range (N / 2 + 1), S γ (N - b) b * schurRankTwo δ (N - b) b * Y ^ N := by
      intro N
      have hlhs : (∑ uv ∈ Finset.antidiagonal N, (completeHomog γ uv.1 * δ 0 ^ uv.1 * Y ^ uv.1) *
            (completeHomog γ uv.2 * δ 1 ^ uv.2 * Y ^ uv.2)) = (∑ uv ∈ Finset.antidiagonal N,
            completeHomog γ uv.1 * completeHomog γ uv.2 * δ 0 ^ uv.1 * δ 1 ^ uv.2) * Y ^ N := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl (fun uv huv ↦ ?_)
        rw [← Finset.mem_antidiagonal.mp huv, pow_add]
        ring
      rw [hlhs, cauchy_degree_two_row (completeHomog γ) (completeHomog_zero γ).2 δ N,
        Finset.sum_mul]
      refine Finset.sum_congr rfl (fun b hb ↦ ?_)
      have hb' := Finset.mem_range.mp hb
      rw [hS_jt γ (N - b) b (by omega)]
    have hprod_eq : (∏ i : Fin n, (1 - γ i * δ 0 * Y)⁻¹) *
        (∏ i : Fin n, (1 - γ i * δ 1 * Y)⁻¹) = eulerFactor γ δ Y := by
      unfold eulerFactor eulerInvFactor
      rw [← Finset.prod_mul_distrib, ← Finset.prod_inv_distrib]
      exact Finset.prod_congr rfl (fun _ _ ↦ by rw [Fin.prod_univ_two, mul_inv])
    simp_rw [hterm] at hc_sum
    rwa [hprod_eq] at hc_sum
  have hdeg_nonneg := hdeg_hasSum (fun i ↦ |α i|) (fun j ↦ |β j|) |X|
    (fun i j ↦ by simpa only [← abs_mul, abs_abs] using hconv i j)
  let F_maj : (Σ N : ℕ, {b : ℕ // b ∈ Finset.range (N / 2 + 1)}) → ℝ := fun x ↦
    S (fun i ↦ |α i|) (x.1 - x.2.1) x.2.1 * schurRankTwo (fun j ↦ |β j|) (x.1 - x.2.1) x.2.1 *
      |X| ^ x.1
  have hF_sum : Summable F_maj := by
    refine (summable_sigma_of_nonneg (fun x ↦ mul_nonneg (mul_nonneg (hS_abs _ _).1
      (schurRankTwo_abs_le_nonneg β _ _).1) (pow_nonneg (abs_nonneg X) x.1))).mpr
      ⟨fun _ ↦ (hasSum_fintype _).summable, ?_⟩
    have htsum_eq : (fun N : ℕ ↦ ∑' (y : {b : ℕ // b ∈ Finset.range (N / 2 + 1)}), F_maj ⟨N, y⟩) =
        fun N ↦ ∑ b ∈ Finset.range (N / 2 + 1),
          S (fun i ↦ |α i|) (N - b) b * schurRankTwo (fun j ↦ |β j|) (N - b) b * |X| ^ N :=
      funext (fun N ↦ ((hasSum_fintype _).tsum_eq).trans (Finset.sum_coe_sort
        (Finset.range (N / 2 + 1))
        (fun b ↦ S (fun i ↦ |α i|) (N - b) b * schurRankTwo (fun j ↦ |β j|) (N - b) b * |X| ^ N)))
    rw [htsum_eq]
    exact hdeg_nonneg.summable
  let G : ℕ × ℕ → ℝ :=
    fun db ↦ S α (db.2 + db.1) db.2 * schurRankTwo β (db.2 + db.1) db.2 * X ^ (2 * db.2 + db.1)
  have hGe : ∀ (N : ℕ) (c : {b : ℕ // b ∈ Finset.range (N / 2 + 1)}),
      G (e ⟨N, c⟩) = S α (N - c.1) c.1 * schurRankTwo β (N - c.1) c.1 * X ^ N := fun N ⟨b, hb⟩ ↦ by
    have hb' := Finset.mem_range.mp hb
    simp only [G, e, Equiv.coe_fn_mk]
    rw [show b + (N - 2 * b) = N - b by omega, show 2 * b + (N - 2 * b) = N by omega]
  have hG_abs_sig : Summable (fun x ↦ |G (e x)|) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun ⟨N, c⟩ ↦ ?_) hF_sum
    rw [hGe N c, abs_mul, abs_mul, abs_pow]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (hS_abs (N - c.1) c.1).2 (schurRankTwo_abs_le_nonneg β (N - c.1) c.1).2
        (abs_nonneg _) (hS_abs (N - c.1) c.1).1) (pow_nonneg (abs_nonneg X) N)
  have hG_fib : ∀ N : ℕ,
      HasSum (fun c : {b : ℕ // b ∈ Finset.range (N / 2 + 1)} ↦ G (e ⟨N, c⟩))
        (∑ b ∈ Finset.range (N / 2 + 1), S α (N - b) b * schurRankTwo β (N - b) b * X ^ N) := by
    intro N
    simp_rw [hGe N]
    rw [← Finset.sum_coe_sort (Finset.range (N / 2 + 1))
      (fun b ↦ S α (N - b) b * schurRankTwo β (N - b) b * X ^ N)]
    exact hasSum_fintype _
  exact ⟨e.hasSum_iff.mp (HasSum.sigma_of_hasSum (hdeg_hasSum α β X hconv) hG_fib
    hG_abs_sig.of_abs), e.summable_iff.mp hG_abs_sig⟩

/-- Unconditional `GL_2 × GL_2` Jacquet–Shalika Cauchy–Ramanujan `HasSum` identity (`2 ≤ q`). -/
theorem cauchy_littlewood_gl2_hasSum {q : ℕ} (hq : 2 ≤ q) (α β : Fin 2 → ℝ) (s : ℝ)
    (hconv : ∀ (i j : Fin 2), |α i * β j * localDirichletVar q s| < 1) :
    HasSum (fun db : ℕ × ℕ ↦ schurRankTwo α (db.2 + db.1) db.2 *
        schurRankTwo β (db.2 + db.1) db.2 * localDirichletVar q s ^ (2 * db.2 + db.1))
        (eulerFactor α β (localDirichletVar q s)) ∧
      Summable (fun db : ℕ × ℕ ↦ |schurRankTwo α (db.2 + db.1) db.2 *
        schurRankTwo β (db.2 + db.1) db.2 * localDirichletVar q s ^ (2 * db.2 + db.1)|) ∧
      0 < localDirichletVar q s := by
  have h2 : (2 : ℝ) ≤ (q : ℝ) := Nat.ofNat_le_cast.mpr hq
  have hjt : ∀ (γ : Fin 2 → ℝ) (a b : ℕ), b ≤ a →
      schurRankTwo γ a b = jtTwoRow (completeHomog γ) a b := fun γ a b _ ↦ by
    rw [show completeHomog γ = homogRankTwo γ from funext (completeHomog_fin_two_eq γ),
      jtTwoRow_homogRankTwo]
  obtain ⟨h1, h2s⟩ := hasSum_two_row_cauchy_general α β (localDirichletVar q s)
    schurRankTwo hjt (schurRankTwo_abs_le_nonneg α) hconv
  exact ⟨h1, h2s, Real.rpow_pos_of_pos (by linarith) (-s)⟩

/-- Central-shifted term `(ω_π ω_{π'} X^n)^c · mirTerm(μ)` decoupling `λ = μ + (c, …, c)`. -/
def centralShiftedTerm {n : ℕ} {ι : Type*}
    (α β : Fin n → ℝ) (X : ℝ) (mirTerm : ι → ℝ) (p : ι × ℕ) : ℝ :=
  (centralCharProd α * centralCharProd β * X ^ n) ^ p.2 * mirTerm p.1

/-- Rank-`n` central shift `HasSum` product decoupling `(1 - ω_π ω_{π'} q^{-ns})⁻¹` (`2 ≤ n`). -/
theorem central_shift_rankN_hasSum {n : ℕ} (hn : 2 ≤ n) {q : ℕ} (hq : 2 ≤ q)
    {ι : Type*} (α β : Fin n → ℝ) (s : ℝ) (mirTerm : ι → ℝ) (M : ℝ)
    (hconv : ∀ i : Fin n, |α i * β i * localDirichletVar q s| < 1)
    (hmir : HasSum mirTerm M) (hmir_abs : Summable (fun μ : ι ↦ |mirTerm μ|)) :
    HasSum (centralShiftedTerm α β (localDirichletVar q s) mirTerm)
        ((centralInvFactor α β (localDirichletVar q s))⁻¹ * M) ∧
      (centralInvFactor α β (localDirichletVar q s))⁻¹ *
          mirabolicEulerFactor α β (localDirichletVar q s) =
        eulerFactor α β (localDirichletVar q s) ∧
      0 < localDirichletVar q s := by
  have h2 : (2 : ℝ) ≤ (q : ℝ) := Nat.ofNat_le_cast.mpr hq
  set X := localDirichletVar q s
  set r := centralCharProd α * centralCharProd β * X ^ n
  have hr_prod : r = ∏ i : Fin n, (α i * β i * X) := by
    unfold r centralCharProd
    simp_rw [mul_assoc (α _)]
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
    ring
  have hr_lt : |r| < 1 := by
    rw [hr_prod, Finset.abs_prod]
    let i0 : Fin n := ⟨0, Nat.lt_of_lt_of_le (by decide : 0 < 2) hn⟩
    rw [← Finset.insert_erase (Finset.mem_univ i0),
      Finset.prod_insert (Finset.notMem_erase i0 Finset.univ)]
    have hrest : 0 ≤ (∏ j ∈ Finset.univ.erase i0, |α j * β j * X|) ∧
        (∏ j ∈ Finset.univ.erase i0, |α j * β j * X|) ≤ 1 :=
      Finset.prod_induction _ (fun y ↦ 0 ≤ y ∧ y ≤ 1)
        (fun _ _ ha hb ↦ ⟨mul_nonneg ha.1 hb.1, by nlinarith⟩) ⟨zero_le_one, le_rfl⟩
        (fun j _ ↦ ⟨abs_nonneg _, le_of_lt (hconv j)⟩)
    exact lt_of_le_of_lt
      (by simpa using mul_le_mul_of_nonneg_left hrest.2 (abs_nonneg (α i0 * β i0 * X))) (hconv i0)
  have hgeom_norm : Summable (fun c : ℕ ↦ ‖r ^ c‖) := by
    rw [show (fun c : ℕ ↦ ‖r ^ c‖) = fun c ↦ |r| ^ c
      from funext (fun c ↦ by rw [Real.norm_eq_abs, abs_pow])]
    exact summable_geometric_of_abs_lt_one (by simpa only [abs_abs] using hr_lt)
  have hmir_norm : Summable (fun μ : ι ↦ ‖mirTerm μ‖) := by
    simpa only [Real.norm_eq_abs] using hmir_abs
  have hc_ne : centralInvFactor α β X ≠ 0 := fun h0 ↦ by
    have hr1 : r = 1 := (sub_eq_zero.mp h0).symm
    simp [hr1] at hr_lt
  refine ⟨(Equiv.prodComm ι ℕ).hasSum_iff.mpr ((hasSum_geometric_of_abs_lt_one hr_lt).mul hmir
    (@summable_mul_of_summable_norm ℝ ℕ ι _ _ (fun c ↦ r ^ c) mirTerm hgeom_norm hmir_norm)),
    ?_, Real.rpow_pos_of_pos (by linarith) (-s)⟩
  rw [mirabolicEulerFactor, ← mul_assoc, inv_mul_cancel₀ hc_ne, one_mul]

/-- Mirabolic `Z_2 \ A_2` Whittaker `HasSum` identity over `λ_2 = 0` (`d ≥ 0`) for `2 ≤ q`. -/
theorem mirabolic_gl2_hasSum {q : ℕ} (hq : 2 ≤ q) (α β : Fin 2 → ℝ) (s : ℝ)
    (hconv : ∀ (i j : Fin 2), |α i * β j * localDirichletVar q s| < 1) :
    HasSum (fun d : ℕ ↦ schurRankTwo α d 0 * schurRankTwo β d 0 * localDirichletVar q s ^ d)
        (mirabolicEulerFactor α β (localDirichletVar q s)) ∧
      Summable
        (fun d : ℕ ↦ |schurRankTwo α d 0 * schurRankTwo β d 0 * localDirichletVar q s ^ d|) := by
  set X := localDirichletVar q s
  obtain ⟨hfull_sum, hfull_abs, _⟩ := cauchy_littlewood_gl2_hasSum hq α β s hconv
  have hmir_abs : Summable (fun d : ℕ ↦ |schurRankTwo α d 0 * schurRankTwo β d 0 * X ^ d|) := by
    simpa [Function.comp_def] using
      hfull_abs.comp_injective (fun _ _ h ↦ congrArg Prod.fst h :
        Function.Injective (fun d : ℕ ↦ (d, (0 : ℕ))))
  set M := ∑' d : ℕ, schurRankTwo α d 0 * schurRankTwo β d 0 * X ^ d
  have hM_hasSum : HasSum (fun d : ℕ ↦ schurRankTwo α d 0 * schurRankTwo β d 0 * X ^ d) M :=
    hmir_abs.of_abs.hasSum
  obtain ⟨hshift_sum, hcancel, _⟩ := central_shift_rankN_hasSum (by decide : 2 ≤ 2) hq α β s
    (fun d ↦ schurRankTwo α d 0 * schurRankTwo β d 0 * X ^ d) M (fun i ↦ hconv i i)
    hM_hasSum hmir_abs
  have hterm_eq : centralShiftedTerm α β X
      (fun d ↦ schurRankTwo α d 0 * schurRankTwo β d 0 * X ^ d) =
      fun db : ℕ × ℕ ↦ schurRankTwo α (db.2 + db.1) db.2 *
        schurRankTwo β (db.2 + db.1) db.2 * X ^ (2 * db.2 + db.1) := funext (fun ⟨d, b⟩ ↦ by
    unfold centralShiftedTerm centralCharProd
    simp only [Fin.prod_univ_two, schurRankTwo_add_left, schurRankTwo_zero_right, pow_add]
    ring)
  rw [← hterm_eq, ← hcancel] at hfull_sum
  have hc_ne : (centralInvFactor α β X)⁻¹ ≠ 0 := fun h0 ↦ by
    rw [h0, zero_mul] at hcancel
    exact inv_ne_zero (eulerFactor_mul_inv_eq_one α β X
      (fun i j h1 ↦ lt_irrefl 1 (by simpa [h1] using hconv i j))).1 hcancel.symm
  exact ⟨mul_left_cancel₀ hc_ne (hshift_sum.unique hfull_sum) ▸ hM_hasSum, hmir_abs⟩

/-- Exact `GL_3 × GL_2` Pieri–Cauchy branching `HasSum` and `Summable` identity (`2 ≤ q`). -/
theorem cauchy_littlewood_gl3_gl2_hasSum {q : ℕ} (hq : 2 ≤ q)
    (α : Fin 3 → ℝ) (β : Fin 2 → ℝ) (s : ℝ)
    (hconv : ∀ (i : Fin 3) (j : Fin 2), |α i * β j * localDirichletVar q s| < 1) :
    HasSum (fun db : ℕ × ℕ ↦ schurRankThree α (db.2 + db.1) db.2 0 *
        schurRankTwo β (db.2 + db.1) db.2 * localDirichletVar q s ^ (2 * db.2 + db.1))
        (eulerFactor α β (localDirichletVar q s)) ∧
      Summable (fun db : ℕ × ℕ ↦ |schurRankThree α (db.2 + db.1) db.2 0 *
        schurRankTwo β (db.2 + db.1) db.2 * localDirichletVar q s ^ (2 * db.2 + db.1)|) ∧
      0 < localDirichletVar q s := by
  have h2 : (2 : ℝ) ≤ (q : ℝ) := Nat.ofNat_le_cast.mpr hq
  have hjt : ∀ (γ : Fin 3 → ℝ) (a b : ℕ), b ≤ a →
      schurRankThree γ a b 0 = jtTwoRow (completeHomog γ) a b := fun γ a b hba ↦ by
    simpa using (schurRankThree_jacobiTrudi γ (Nat.zero_le b) hba).2
  obtain ⟨h1, h2s⟩ := hasSum_two_row_cauchy_general α β (localDirichletVar q s)
    (fun γ a b ↦ schurRankThree γ a b 0) hjt (schurRankThree_twoRow_abs_le_nonneg α) hconv
  exact ⟨h1, h2s, Real.rpow_pos_of_pos (by linarith) (-s)⟩

/-! ### Section 6: Unramified Spherical Whittaker Convolution Integral Evaluation -/

/-- Casselman–Shalika spherical Whittaker value `W°_π(diag(ϖ^a, ϖ^b))` for `GL_2`. -/
noncomputable def whittakerValRankTwo (q : ℕ) (α : Fin 2 → ℝ) (a b : ℕ) : ℝ :=
  borelHalfModulus q (pairTuple a b) * schurRankTwo α a b

/-- Unramified `GL_2 × GL_2` Iwasawa Whittaker zeta integrand over `(d, b) : ℕ × ℕ`. -/
noncomputable def whittakerIntegrandRankTwo (q : ℕ) (α β : Fin 2 → ℝ) (s : ℝ) (db : ℕ × ℕ) : ℝ :=
  whittakerValRankTwo q α (db.2 + db.1) db.2 * whittakerValRankTwo q β (db.2 + db.1) db.2 *
    borelInvModulus q (pairTuple (db.2 + db.1) db.2) * localDirichletVar q s ^ (2 * db.2 + db.1)

/-- Unramified `GL_2 × GL_2` local Whittaker zeta integral `Z_v(s, W°_π, W°_{π'})`. -/
noncomputable def whittakerLocalZetaRankTwo (q : ℕ) (α β : Fin 2 → ℝ) (s : ℝ) : ℝ :=
  ∑' db : ℕ × ℕ, whittakerIntegrandRankTwo q α β s db

/-- Normalized `GL_2 × GL_2` local zeta integral `Z_v^♮(s) = Z_v(s) / L_v(s, π × π')`. -/
noncomputable def normalizedLocalZetaRankTwo (q : ℕ) (α β : Fin 2 → ℝ) (s : ℝ) : ℝ :=
  whittakerLocalZetaRankTwo q α β s / eulerFactor α β (localDirichletVar q s)

/-- Identity-element normalization `W°_π(1) = 1` for `whittakerValRankTwo` (`2 ≤ q`). -/
@[scoped simp] theorem whittakerVal_identity_eq_one {q : ℕ} (hq : 2 ≤ q) (α : Fin 2 → ℝ) :
    whittakerValRankTwo q α 0 0 = 1 := by
  have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine mul_left_cancel₀ hq_ne ?_
  unfold whittakerValRankTwo borelHalfModulus borelRhoDoubled
  rw [Fin.sum_univ_two]
  simp [(homogRankTwo_recurrence α 0).1]

/-- Pointwise Borel-modulus cancellation reducing `whittakerIntegrandRankTwo` to the Schur term. -/
theorem whittakerIntegrandRankTwo_cancel {q : ℕ} (hq : 2 ≤ q)
    (α β : Fin 2 → ℝ) (s : ℝ) (db : ℕ × ℕ) :
    whittakerIntegrandRankTwo q α β s db = schurRankTwo α (db.2 + db.1) db.2 *
      schurRankTwo β (db.2 + db.1) db.2 * localDirichletVar q s ^ (2 * db.2 + db.1) := by
  unfold whittakerIntegrandRankTwo whittakerValRankTwo
  linear_combination (schurRankTwo α (db.2 + db.1) db.2 * schurRankTwo β (db.2 + db.1) db.2 *
    localDirichletVar q s ^ (2 * db.2 + db.1)) *
    (borel_modulus_haar_cancel hq (pairTuple (db.2 + db.1) db.2) 0).2.1

/-- Unramified `GL_2 × GL_2` Whittaker evaluation `Z_v(s) = L_v(s, π × π')` and `Z_v^♮(s) = 1`. -/
theorem whittakerLocalZetaRankTwo_eval {q : ℕ} (hq : 2 ≤ q) (α β : Fin 2 → ℝ) (s : ℝ)
    (hconv : ∀ (i j : Fin 2), |α i * β j * localDirichletVar q s| < 1) :
    HasSum (whittakerIntegrandRankTwo q α β s) (eulerFactor α β (localDirichletVar q s)) ∧
      Summable (whittakerIntegrandRankTwo q α β s) ∧
      whittakerLocalZetaRankTwo q α β s = eulerFactor α β (localDirichletVar q s) ∧
      normalizedLocalZetaRankTwo q α β s = 1 := by
  obtain ⟨hcl_sum, _, _⟩ := cauchy_littlewood_gl2_hasSum hq α β s hconv
  rw [← funext (whittakerIntegrandRankTwo_cancel hq α β s)] at hcl_sum
  have htsum : whittakerLocalZetaRankTwo q α β s = eulerFactor α β (localDirichletVar q s) :=
    hcl_sum.tsum_eq
  have heul_ne : eulerFactor α β (localDirichletVar q s) ≠ 0 := inv_ne_zero
    (eulerFactor_mul_inv_eq_one α β (localDirichletVar q s)
      (fun i j h1 ↦ lt_irrefl 1 (by simpa [h1] using hconv i j))).1
  exact ⟨hcl_sum, hcl_sum.summable, htsum,
    by rw [normalizedLocalZetaRankTwo, htsum, div_self heul_ne]⟩

/-! ### Section 7: Ground Packets and Analytic Profiles at Residue Primes `q = 2, 3, 5` -/

/-- Algebraic Satake tensor packet for unramified `GL_2 × GL_2` local Euler factors over `K`. -/
structure UnramifiedRankTwoPacket (K : Type*) where
  /-- Left `GL_2` Satake root pair `(α₀, α₁)`. -/
  satakeLeft : Fin 2 → K
  /-- Right `GL_2` Satake root pair `(β₀, β₁)`. -/
  satakeRight : Fin 2 → K
  /-- Local Dirichlet variable `X = q_v^{-s}`. -/
  dirichletVar : K

/-- Inverse Euler polynomial attached to an `UnramifiedRankTwoPacket`. -/
def packetInvEuler {K : Type*} [CommRing K] (P : UnramifiedRankTwoPacket K) : K :=
  eulerInvFactor P.satakeLeft P.satakeRight P.dirichletVar

/-- Local Rankin–Selberg Euler factor attached to an `UnramifiedRankTwoPacket`. -/
noncomputable def packetEuler {K : Type*} [Field K] (P : UnramifiedRankTwoPacket K) : K :=
  eulerFactor P.satakeLeft P.satakeRight P.dirichletVar

/-- Mirabolic local Euler quotient attached to an `UnramifiedRankTwoPacket`. -/
noncomputable def packetMirabolicEuler {K : Type*} [Field K] (P : UnramifiedRankTwoPacket K) : K :=
  mirabolicEulerFactor P.satakeLeft P.satakeRight P.dirichletVar

/-- Ground rational `GL_2 × GL_2` Satake packet at prime `q = 2` (`X = 1 / 2`). -/
def packetPrimeTwo : UnramifiedRankTwoPacket ℚ :=
  ⟨pairTuple (2 / 3) (1 / 2), pairTuple (3 / 4) (-1 / 2), 1 / 2⟩

/-- Ground rational `GL_2 × GL_2` Satake packet at prime `q = 3` (`X = 1 / 3`). -/
def packetPrimeThree : UnramifiedRankTwoPacket ℚ :=
  ⟨pairTuple (1 / 2) (1 / 3), pairTuple (2 / 3) (-1 / 2), 1 / 3⟩

/-- Field inspection for `packetPrimeTwo` (`q = 2`). -/
theorem packetPrimeTwo_eval :
    packetPrimeTwo.satakeLeft 0 = 2 / 3 ∧ packetPrimeTwo.satakeLeft 1 = 1 / 2 ∧
      packetPrimeTwo.satakeRight 0 = 3 / 4 ∧ packetPrimeTwo.satakeRight 1 = -1 / 2 := by
  simp [packetPrimeTwo]

/-- Exact rational inverse, full, and mirabolic Euler values for `packetPrimeTwo`. -/
theorem packetPrimeTwo_euler_values :
    packetPrimeTwo.dirichletVar = 1 / 2 ∧ packetInvEuler packetPrimeTwo = 819 / 1024 ∧
      packetEuler packetPrimeTwo = 1024 / 819 ∧
      packetMirabolicEuler packetPrimeTwo = 352 / 273 := by
  unfold packetPrimeTwo packetInvEuler packetEuler packetMirabolicEuler
    mirabolicEulerFactor centralInvFactor centralCharProd eulerFactor eulerInvFactor
  simp only [Fin.prod_univ_two, (pairTuple_eval _ _).1, (pairTuple_eval _ _).2]
  norm_num

/-- Field inspection for `packetPrimeThree` (`q = 3`). -/
theorem packetPrimeThree_eval :
    packetPrimeThree.satakeLeft 0 = 1 / 2 ∧ packetPrimeThree.satakeLeft 1 = 1 / 3 ∧
      packetPrimeThree.satakeRight 0 = 2 / 3 ∧ packetPrimeThree.satakeRight 1 = -1 / 2 := by
  simp [packetPrimeThree]

/-- Exact rational inverse, full, and mirabolic Euler values for `packetPrimeThree`. -/
theorem packetPrimeThree_euler_values :
    packetPrimeThree.dirichletVar = 1 / 3 ∧ packetInvEuler packetPrimeThree = 6175 / 6561 ∧
      packetEuler packetPrimeThree = 6561 / 6175 ∧
      packetMirabolicEuler packetPrimeThree = 13203 / 12350 := by
  unfold packetPrimeThree packetInvEuler packetEuler packetMirabolicEuler
    mirabolicEulerFactor centralInvFactor centralCharProd eulerFactor eulerInvFactor
  simp only [Fin.prod_univ_two, (pairTuple_eval _ _).1, (pairTuple_eval _ _).2]
  norm_num

/-- Ground real `GL_2 × GL_2` Satake packet at prime `q = 3` and `s = 2`. -/
noncomputable def packetRealPrimeThree : UnramifiedRankTwoPacket ℝ :=
  ⟨pairTuple (3 / 5) (-4 / 5), pairTuple (1 / 3) (-2 / 3), localDirichletVar 3 2⟩

/-- Ground real `GL_2 × GL_2` Satake packet at prime `q = 5` and `s = 1`. -/
noncomputable def packetRealPrimeFive : UnramifiedRankTwoPacket ℝ :=
  ⟨pairTuple (1 / 2) (3 / 4), pairTuple (-1 / 2) (2 / 5), localDirichletVar 5 1⟩

/-- Unramified Whittaker zeta integral value for `packetRealPrimeThree` (`q = 3, s = 2`). -/
noncomputable def zetaPrimeThree : ℝ :=
  whittakerLocalZetaRankTwo 3 packetRealPrimeThree.satakeLeft packetRealPrimeThree.satakeRight 2

/-- Normalized local zeta value for `packetRealPrimeThree` (`q = 3, s = 2`). -/
noncomputable def normZetaPrimeThree : ℝ :=
  normalizedLocalZetaRankTwo 3 packetRealPrimeThree.satakeLeft packetRealPrimeThree.satakeRight 2

/-- Unramified Whittaker zeta integral value for `packetRealPrimeFive` (`q = 5, s = 1`). -/
noncomputable def zetaPrimeFive : ℝ :=
  whittakerLocalZetaRankTwo 5 packetRealPrimeFive.satakeLeft packetRealPrimeFive.satakeRight 1

/-- Normalized local zeta value for `packetRealPrimeFive` (`q = 5, s = 1`). -/
noncomputable def normZetaPrimeFive : ℝ :=
  normalizedLocalZetaRankTwo 5 packetRealPrimeFive.satakeLeft packetRealPrimeFive.satakeRight 1

private theorem pairTuple_abs_le_one {x₀ x₁ : ℝ} (h0 : |x₀| ≤ 1) (h1 : |x₁| ≤ 1)
    (i : Fin 2) : |pairTuple x₀ x₁ i| ≤ 1 := by
  by_cases hi : i.1 = 0
  · simpa [pairTuple, hi] using h0
  · simpa [pairTuple, hi] using h1

/-- Complete Satake field inspection for `packetRealPrimeThree` (`q = 3, s = 2`). -/
theorem packetRealPrimeThree_fields :
    packetRealPrimeThree.satakeLeft 0 = 3 / 5 ∧ packetRealPrimeThree.satakeLeft 1 = -4 / 5 ∧
      packetRealPrimeThree.satakeRight 0 = 1 / 3 ∧
      packetRealPrimeThree.satakeRight 1 = -2 / 3 := by
  simp [packetRealPrimeThree]

/-- Exact Dirichlet variable, Euler factor, Whittaker value, and normalization at `q = 3`. -/
theorem packetRealPrimeThree_zeta_eval :
    packetRealPrimeThree.dirichletVar = 1 / 9 ∧
      packetEuler packetRealPrimeThree = 36905625 / 36506404 ∧
      zetaPrimeThree = 36905625 / 36506404 ∧ normZetaPrimeThree = 1 := by
  have heval := whittakerLocalZetaRankTwo_eval (by decide : 2 ≤ 3)
    packetRealPrimeThree.satakeLeft packetRealPrimeThree.satakeRight 2
    (tempered_satake_conv (by decide) _ _
      (pairTuple_abs_le_one (by norm_num) (by norm_num))
      (pairTuple_abs_le_one (by norm_num) (by norm_num)) (by norm_num))
  have hvar : packetRealPrimeThree.dirichletVar = 1 / 9 := by
    rw [packetRealPrimeThree, localDirichletVar, Real.rpow_neg (Nat.cast_nonneg _)]
    norm_num
  have heul : packetEuler packetRealPrimeThree = 36905625 / 36506404 := by
    rw [packetEuler, eulerFactor, eulerInvFactor, hvar]
    simp only [packetRealPrimeThree, Fin.prod_univ_two, (pairTuple_eval _ _).1,
      (pairTuple_eval _ _).2]
    norm_num
  exact ⟨hvar, heul, heval.2.2.1.trans heul, heval.2.2.2⟩

/-- Complete Satake field inspection for `packetRealPrimeFive` (`q = 5, s = 1`). -/
theorem packetRealPrimeFive_fields :
    packetRealPrimeFive.satakeLeft 0 = 1 / 2 ∧ packetRealPrimeFive.satakeLeft 1 = 3 / 4 ∧
      packetRealPrimeFive.satakeRight 0 = -1 / 2 ∧ packetRealPrimeFive.satakeRight 1 = 2 / 5 := by
  simp [packetRealPrimeFive]

/-- Exact Dirichlet variable, Euler factor, Whittaker value, and normalization at `q = 5`. -/
theorem packetRealPrimeFive_zeta_eval :
    packetRealPrimeFive.dirichletVar = 1 / 5 ∧
      packetEuler packetRealPrimeFive = 125000 / 127323 ∧
      zetaPrimeFive = 125000 / 127323 ∧ normZetaPrimeFive = 1 := by
  have heval := whittakerLocalZetaRankTwo_eval (by decide : 2 ≤ 5)
    packetRealPrimeFive.satakeLeft packetRealPrimeFive.satakeRight 1
    (tempered_satake_conv (by decide) _ _
      (pairTuple_abs_le_one (by norm_num) (by norm_num))
      (pairTuple_abs_le_one (by norm_num) (by norm_num)) (by norm_num))
  have hvar : packetRealPrimeFive.dirichletVar = 1 / 5 := by
    rw [packetRealPrimeFive, localDirichletVar, Real.rpow_neg (Nat.cast_nonneg _)]
    norm_num
  have heul : packetEuler packetRealPrimeFive = 125000 / 127323 := by
    rw [packetEuler, eulerFactor, eulerInvFactor, hvar]
    simp only [packetRealPrimeFive, Fin.prod_univ_two, (pairTuple_eval _ _).1,
      (pairTuple_eval _ _).2]
    norm_num
  exact ⟨hvar, heul, heval.2.2.1.trans heul, heval.2.2.2⟩

/-! ### Section 8: Sharpness — Boundary Divergence, Central Factor Necessity, and Positivity -/

/-- Sharpness (a1): Boundary divergence `¬ Summable` on `1 ≤ α₀ β₀ q^{-s}` (`2 ≤ q`). -/
theorem not_summable_boundary_gl2 {q : ℕ} (hq : 2 ≤ q) (α β : Fin 2 → ℝ) (s : ℝ)
    (hα : ∀ i : Fin 2, 0 ≤ α i) (hβ : ∀ j : Fin 2, 0 ≤ β j)
    (hbd : 1 ≤ α 0 * β 0 * localDirichletVar q s) :
    ¬ Summable (fun d : ℕ ↦ schurRankTwo α d 0 * schurRankTwo β d 0 * localDirichletVar q s ^ d) ∧
      ¬ Summable (whittakerIntegrandRankTwo q α β s) := by
  have h2 : (2 : ℝ) ≤ (q : ℝ) := Nat.ofNat_le_cast.mpr hq
  have hX_pos : 0 < localDirichletVar q s := Real.rpow_pos_of_pos (by linarith) (-s)
  have hlow_homog : ∀ (γ : Fin 2 → ℝ), (∀ i : Fin 2, 0 ≤ γ i) →
      ∀ d : ℕ, γ 0 ^ d ≤ homogRankTwo γ d := fun γ hγ d ↦ by
    have hmem : (d, 0) ∈ Finset.antidiagonal d := Finset.mem_antidiagonal.mpr (add_zero d)
    simpa [homogRankTwo] using Finset.single_le_sum (f := fun kl : ℕ × ℕ ↦ γ 0 ^ kl.1 * γ 1 ^ kl.2)
      (fun kl _ ↦ mul_nonneg (pow_nonneg (hγ 0) kl.1) (pow_nonneg (hγ 1) kl.2)) hmem
  have hterm_ge_one : ∀ d : ℕ,
      1 ≤ schurRankTwo α d 0 * schurRankTwo β d 0 * localDirichletVar q s ^ d := fun d ↦ by
    simp only [schurRankTwo_zero_right]
    have ha := hlow_homog α hα d
    have hprod_ge := mul_le_mul ha (hlow_homog β hβ d) (pow_nonneg (hβ 0) d)
      (le_trans (pow_nonneg (hα 0) d) ha)
    calc (1 : ℝ) = 1 ^ d := (one_pow d).symm
      _ ≤ (α 0 * β 0 * localDirichletVar q s) ^ d := pow_le_pow_left₀ zero_le_one hbd d
      _ = α 0 ^ d * β 0 ^ d * localDirichletVar q s ^ d := by ring
      _ ≤ homogRankTwo α d * homogRankTwo β d * localDirichletVar q s ^ d :=
        mul_le_mul_of_nonneg_right hprod_ge (pow_nonneg (le_of_lt hX_pos) d)
  have hnot_mir : ¬ Summable
      (fun d : ℕ ↦ schurRankTwo α d 0 * schurRankTwo β d 0 * localDirichletVar q s ^ d) := by
    intro hsum
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hsum.tendsto_atTop_zero (1 / 2) (by norm_num)
    have hdist := hN N le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (le_trans zero_le_one (hterm_ge_one N))] at hdist
    linarith [hterm_ge_one N]
  refine ⟨hnot_mir, fun hsum ↦ hnot_mir ?_⟩
  have hcomp := hsum.comp_injective (fun _ _ h ↦ congrArg Prod.fst h :
    Function.Injective (fun d : ℕ ↦ (d, (0 : ℕ))))
  rwa [show (whittakerIntegrandRankTwo q α β s ∘ fun d : ℕ ↦ (d, (0 : ℕ))) =
    fun d ↦ schurRankTwo α d 0 * schurRankTwo β d 0 * localDirichletVar q s ^ d from
    funext (fun d ↦ by simp [Function.comp_apply, whittakerIntegrandRankTwo_cancel hq])] at hcomp

private theorem pairTuple_nonneg {x₀ x₁ : ℝ} (h0 : 0 ≤ x₀) (h1 : 0 ≤ x₁) (i : Fin 2) :
    0 ≤ pairTuple x₀ x₁ i := by
  by_cases hi : i.1 = 0
  · simpa [pairTuple, hi] using h0
  · simpa [pairTuple, hi] using h1

/-- Sharpness (a2): Divergence at tempered `s = 0` and at the unitary barrier `s = 1`. -/
theorem not_summable_tempered_zero_and_unitary_one {q : ℕ} (hq : 2 ≤ q) :
    ¬ Summable (whittakerIntegrandRankTwo q (pairTuple 1 (1 / 2)) (pairTuple 1 (1 / 3)) 0) ∧
      ¬ Summable (whittakerIntegrandRankTwo q
        (pairTuple ((q : ℝ) ^ ((1 : ℝ) / 2)) ((q : ℝ) ^ (-(1 : ℝ) / 2)))
        (pairTuple ((q : ℝ) ^ ((1 : ℝ) / 2)) ((q : ℝ) ^ (-(1 : ℝ) / 2))) 1) := by
  have h2 : (2 : ℝ) ≤ (q : ℝ) := Nat.ofNat_le_cast.mpr hq
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
  refine ⟨(not_summable_boundary_gl2 hq (pairTuple 1 (1 / 2)) (pairTuple 1 (1 / 3)) 0
      (pairTuple_nonneg (by norm_num) (by norm_num))
      (pairTuple_nonneg (by norm_num) (by norm_num))
      (by simp [localDirichletVar, pairTuple])).2, ?_⟩
  set u := pairTuple ((q : ℝ) ^ ((1 : ℝ) / 2)) ((q : ℝ) ^ (-(1 : ℝ) / 2))
  have hu := pairTuple_nonneg (le_of_lt (Real.rpow_pos_of_pos hq_pos ((1 : ℝ) / 2)))
    (le_of_lt (Real.rpow_pos_of_pos hq_pos (-(1 : ℝ) / 2)))
  refine (not_summable_boundary_gl2 hq u u 1 hu hu ?_).2
  unfold localDirichletVar
  simp only [u, (pairTuple_eval _ _).1]
  rw [← Real.rpow_add hq_pos, ← Real.rpow_add hq_pos,
    show (1 : ℝ) / 2 + 1 / 2 + -1 = 0 by ring, Real.rpow_zero]

/-- Sharpness (b): Nonzero defect between full and mirabolic series when `ω_π ω_{π'} ≠ 0`. -/
theorem mirabolic_central_factor_discrepancy {q : ℕ} (hq : 2 ≤ q) (α β : Fin 2 → ℝ) (s : ℝ)
    (hconv : ∀ (i j : Fin 2), |α i * β j * localDirichletVar q s| < 1)
    (hωα : centralCharProd α ≠ 0) (hωβ : centralCharProd β ≠ 0) :
    Summable (fun d : ℕ ↦ schurRankTwo α d 0 * schurRankTwo β d 0 * localDirichletVar q s ^ d) ∧
      Summable (whittakerIntegrandRankTwo q α β s) ∧
      whittakerLocalZetaRankTwo q α β s -
          (∑' d : ℕ, schurRankTwo α d 0 * schurRankTwo β d 0 * localDirichletVar q s ^ d) =
        centralCharProd α * centralCharProd β * localDirichletVar q s ^ 2 *
          eulerFactor α β (localDirichletVar q s) ∧
      (∑' d : ℕ, schurRankTwo α d 0 * schurRankTwo β d 0 * localDirichletVar q s ^ d) ≠
        whittakerLocalZetaRankTwo q α β s := by
  have h2 : (2 : ℝ) ≤ (q : ℝ) := Nat.ofNat_le_cast.mpr hq
  set X := localDirichletVar q s
  have hX_ne : X ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos (by linarith) (-s))
  have hmir := mirabolic_gl2_hasSum hq α β s hconv
  have hfull := whittakerLocalZetaRankTwo_eval hq α β s hconv
  have hdiff : whittakerLocalZetaRankTwo q α β s -
      (∑' d : ℕ, schurRankTwo α d 0 * schurRankTwo β d 0 * X ^ d) =
        centralCharProd α * centralCharProd β * X ^ 2 * eulerFactor α β X := by
    rw [hfull.2.2.1, hmir.1.tsum_eq, mirabolicEulerFactor, centralInvFactor]
    ring
  have heul_ne := inv_ne_zero (eulerFactor_mul_inv_eq_one α β X
    (fun i j h1 ↦ lt_irrefl 1 (by simpa [h1] using hconv i j))).1
  have hrhs_ne := mul_ne_zero (mul_ne_zero (mul_ne_zero hωα hωβ) (pow_ne_zero 2 hX_ne)) heul_ne
  refine ⟨hmir.1.summable, hfull.2.1, hdiff, fun heq ↦ ?_⟩
  rw [heq, sub_self] at hdiff
  exact hrhs_ne hdiff.symm

/-- Real inverse Euler polynomial for a complex-conjugate self-dual Satake pair `(u ± iv)`. -/
def conjugateSelfDualInvFactor (u v X : ℝ) : ℝ :=
  (1 - (u ^ 2 + v ^ 2) * X) ^ 2 * (1 - 2 * (u ^ 2 - v ^ 2) * X + (u ^ 2 + v ^ 2) ^ 2 * X ^ 2)

/-- Real local Rankin–Selberg Euler factor for a complex-conjugate self-dual Satake pair. -/
noncomputable def conjugateSelfDualFactor (u v X : ℝ) : ℝ := (conjugateSelfDualInvFactor u v X)⁻¹

/-- Sharpness (c1): Strict positivity `0 < L_v(s, π × π̃)` for real unitary Satake parameters. -/
theorem self_dual_eulerFactor_pos_real {n : ℕ} {q : ℕ} (hq : 2 ≤ q)
    (α : Fin n → ℝ) {σ s : ℝ} (hσ : σ < 1 / 2)
    (hlow : ∀ i : Fin n, (q : ℝ) ^ (-σ) ≤ |α i|)
    (hhigh : ∀ i : Fin n, |α i| ≤ (q : ℝ) ^ σ) (hs : 1 ≤ s) :
    0 < eulerInvFactor α (contragredientTuple α) (localDirichletVar q s) ∧
      0 < eulerFactor α (contragredientTuple α) (localDirichletVar q s) := by
  have h2 : (2 : ℝ) ≤ (q : ℝ) := Nat.ofNat_le_cast.mpr hq
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
  have hα_inv : ∀ j : Fin n, |contragredientTuple α j| ≤ (q : ℝ) ^ σ := fun j ↦ by
    rw [contragredientTuple, abs_inv]
    calc |α j|⁻¹ ≤ ((q : ℝ) ^ (-σ))⁻¹ :=
          inv_anti₀ (Real.rpow_pos_of_pos hq_pos (-σ)) (hlow j)
      _ = (q : ℝ) ^ σ := by rw [← Real.rpow_neg (le_of_lt hq_pos), neg_neg]
  have hconv := unitary_satake_conv_ge_one hq α (contragredientTuple α) hσ hσ hhigh hα_inv hs
  have hinv_pos : 0 < eulerInvFactor α (contragredientTuple α) (localDirichletVar q s) :=
    Finset.prod_pos (fun i _ ↦ Finset.prod_pos (fun j _ ↦ by
      linarith [lt_of_le_of_lt (le_abs_self _) (hconv i j)]))
  exact ⟨hinv_pos, inv_pos.mpr hinv_pos⟩

/-- Sharpness (c2): Complex-conjugate realization over `ℂ` and strict positivity on `1 ≤ s`. -/
theorem conjugate_pair_self_dual_pos {q : ℕ} (hq : 2 ≤ q)
    (u v : ℝ) {σ s : ℝ} (hσ : σ < 1 / 2)
    (huv : u ^ 2 + v ^ 2 ≤ (q : ℝ) ^ (2 * σ)) (hs : 1 ≤ s) :
    eulerInvFactor
        (pairTuple ((u : ℂ) + Complex.I * (v : ℂ)) ((u : ℂ) - Complex.I * (v : ℂ)))
        (pairTuple ((u : ℂ) - Complex.I * (v : ℂ)) ((u : ℂ) + Complex.I * (v : ℂ)))
        (localDirichletVar q s : ℂ) =
      (conjugateSelfDualInvFactor u v (localDirichletVar q s) : ℂ) ∧
      0 < conjugateSelfDualInvFactor u v (localDirichletVar q s) ∧
      0 < conjugateSelfDualFactor u v (localDirichletVar q s) := by
  set X := localDirichletVar q s
  have hcpx : eulerInvFactor
      (pairTuple ((u : ℂ) + Complex.I * (v : ℂ)) ((u : ℂ) - Complex.I * (v : ℂ)))
      (pairTuple ((u : ℂ) - Complex.I * (v : ℂ)) ((u : ℂ) + Complex.I * (v : ℂ)))
      (X : ℂ) = (conjugateSelfDualInvFactor u v X : ℂ) := by
    unfold eulerInvFactor conjugateSelfDualInvFactor
    simp only [Fin.prod_univ_two, (pairTuple_eval _ _).1, (pairTuple_eval _ _).2]
    push_cast
    calc (1 - ((u : ℂ) + Complex.I * v) * ((u : ℂ) - Complex.I * v) * X) *
          (1 - ((u : ℂ) + Complex.I * v) * ((u : ℂ) + Complex.I * v) * X) *
          ((1 - ((u : ℂ) - Complex.I * v) * ((u : ℂ) - Complex.I * v) * X) *
            (1 - ((u : ℂ) - Complex.I * v) * ((u : ℂ) + Complex.I * v) * X))
        = (1 - (u ^ 2 - Complex.I ^ 2 * v ^ 2) * X) ^ 2 *
            (1 - 2 * (u ^ 2 + Complex.I ^ 2 * v ^ 2) * X +
              (u ^ 2 - Complex.I ^ 2 * v ^ 2) ^ 2 * X ^ 2) := by ring
      _ = (1 - (u ^ 2 + v ^ 2) * X) ^ 2 *
            (1 - 2 * (u ^ 2 - v ^ 2) * X + (u ^ 2 + v ^ 2) ^ 2 * X ^ 2) := by
        rw [Complex.I_sq]
        ring
  have h2 : (2 : ℝ) ≤ (q : ℝ) := Nat.ofNat_le_cast.mpr hq
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
  have hX_pos : 0 < X := Real.rpow_pos_of_pos hq_pos (-s)
  have hnorm_lt : (u ^ 2 + v ^ 2) * X < 1 :=
    calc (u ^ 2 + v ^ 2) * X ≤ (q : ℝ) ^ (2 * σ) * (q : ℝ) ^ (-s) :=
          mul_le_mul_of_nonneg_right huv (le_of_lt hX_pos)
      _ = (q : ℝ) ^ (2 * σ + (-s)) := (Real.rpow_add hq_pos (2 * σ) (-s)).symm
      _ < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (by linarith)
  have hdiff_lt : (u ^ 2 - v ^ 2) * X < 1 := lt_of_le_of_lt
    (mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg v]) (le_of_lt hX_pos)) hnorm_lt
  have hinv_pos : 0 < conjugateSelfDualInvFactor u v X := by
    unfold conjugateSelfDualInvFactor
    rw [show 1 - 2 * (u ^ 2 - v ^ 2) * X + (u ^ 2 + v ^ 2) ^ 2 * X ^ 2 =
      (1 - (u ^ 2 - v ^ 2) * X) ^ 2 + 4 * u ^ 2 * v ^ 2 * X ^ 2 by ring]
    exact mul_pos (sq_pos_of_pos (by linarith))
      (add_pos_of_pos_of_nonneg (sq_pos_of_pos (by linarith)) (by positivity))
  exact ⟨hcpx, hinv_pos, inv_pos.mpr hinv_pos⟩

end RepresentationTheory.PAdicGroups.CauchySchurEuler
