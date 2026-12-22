module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Periodic Haar Maximal Overlap Discrete Wavelet Transform (MODWT)

Foundational theory of the periodic Haar Maximal Overlap Discrete Wavelet Transform (MODWT) on
finite signals `f : Fin N → ℝ`, covering the un-decimated MODWT scaling and detail filter pair,
circular negative shift permutations `Analysis.circShiftNegPerm`, multi-scale MODWT approximation
and detail pyramids (`Analysis.modwtApprox`, `Analysis.modwtDetail`), scale-by-scale and total
energy conservation (`Analysis.modwt_step_energy_conservation`,
`Analysis.modwt_energy_conservation`), exact pointwise reconstruction
(`Analysis.modwt_reconstruction`), and circular shift equivariance
(`Analysis.modwtApprox_circShiftNegPerm`, `Analysis.modwtDetail_circShiftNegPerm`,
`Analysis.sum_sq_modwtDetail_circShiftNegPerm`).

## Main declarations

* `Analysis.modwtScalingFilter`, `Analysis.modwtDetailFilter`: the 2-tap Haar MODWT scaling
  filter `(1 / 2, 1 / 2)` and detail filter `(1 / 2, -1 / 2)` on `Fin 2 → ℝ`, with filter-sum,
  half-energy, and orthogonality identities.
* `Analysis.circShiftNegPerm`: circular negative shift permutation `n ↦ (n - h) mod N` on `Fin N`
  for all `N h : ℕ`, with additive composition, commutativity, and sum invariance
  (`Analysis.sum_comp_circShiftNegPerm`).
* `Analysis.modwtApprox`, `Analysis.modwtDetail`: recursive $j$-level periodic Haar MODWT
  approximation and detail coefficients on `f : Fin N → ℝ`.
* `Analysis.modwt_step_energy_conservation`, `Analysis.modwt_energy_conservation`: one-step
  parallelogram energy identity and total MODWT energy conservation across $J$ resolution levels.
* `Analysis.modwt_reconstruction`: exact pointwise reconstruction
  `f n = modwtApprox f J n + ∑ j ∈ Finset.Icc 1 J, modwtDetail f j n`.
* `Analysis.modwtApprox_circShiftNegPerm`, `Analysis.modwtDetail_circShiftNegPerm`,
  `Analysis.sum_sq_modwtDetail_circShiftNegPerm`: circular shift equivariance of MODWT coefficients
  and shift invariance of detail energy at every scale.

## References

* Dennis N. Páez-Chala, Alfred Peris, *Frequency Structure of AMM Liquidity Pools: A
  Multiresolution Analysis of Regime Transitions*, arXiv:2610.29485 (2026) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

namespace Analysis

/-! ### 1. Haar MODWT Filter Bank -/

/-- The 2-tap Haar MODWT scaling filter `(1 / 2, 1 / 2)` on `Fin 2`. -/
noncomputable def modwtScalingFilter : Fin 2 → ℝ := ![1 / 2, 1 / 2]

/-- Definitional equation for `Analysis.modwtScalingFilter`. -/
theorem modwtScalingFilter_def : modwtScalingFilter = ![1 / 2, 1 / 2] := rfl

/-- Evaluation of `Analysis.modwtScalingFilter` at index `0`. -/
@[simp] theorem modwtScalingFilter_zero : modwtScalingFilter 0 = 1 / 2 := rfl

/-- Evaluation of `Analysis.modwtScalingFilter` at index `1`. -/
@[simp] theorem modwtScalingFilter_one : modwtScalingFilter 1 = 1 / 2 := rfl

/-- The 2-tap Haar MODWT detail filter `(1 / 2, -1 / 2)` on `Fin 2`. -/
noncomputable def modwtDetailFilter : Fin 2 → ℝ := ![1 / 2, -1 / 2]

/-- Definitional equation for `Analysis.modwtDetailFilter`. -/
theorem modwtDetailFilter_def : modwtDetailFilter = ![1 / 2, -1 / 2] := rfl

/-- Evaluation of `Analysis.modwtDetailFilter` at index `0`. -/
@[simp] theorem modwtDetailFilter_zero : modwtDetailFilter 0 = 1 / 2 := rfl

/-- Evaluation of `Analysis.modwtDetailFilter` at index `1`. -/
@[simp] theorem modwtDetailFilter_one : modwtDetailFilter 1 = -1 / 2 := rfl

/-- The entries of `Analysis.modwtScalingFilter` sum to `1`. -/
theorem sum_modwtScalingFilter : ∑ i : Fin 2, modwtScalingFilter i = 1 := by
  rw [Fin.sum_univ_two, modwtScalingFilter_zero, modwtScalingFilter_one]
  norm_num

/-- The entries of `Analysis.modwtDetailFilter` sum to `0`. -/
theorem sum_modwtDetailFilter : ∑ i : Fin 2, modwtDetailFilter i = 0 := by
  rw [Fin.sum_univ_two, modwtDetailFilter_zero, modwtDetailFilter_one]
  norm_num

/-- The squared entries of `Analysis.modwtScalingFilter` sum to `1 / 2`. -/
theorem sum_sq_modwtScalingFilter : ∑ i : Fin 2, modwtScalingFilter i ^ 2 = 1 / 2 := by
  rw [Fin.sum_univ_two, modwtScalingFilter_zero, modwtScalingFilter_one]
  norm_num

/-- The squared entries of `Analysis.modwtDetailFilter` sum to `1 / 2`. -/
theorem sum_sq_modwtDetailFilter : ∑ i : Fin 2, modwtDetailFilter i ^ 2 = 1 / 2 := by
  rw [Fin.sum_univ_two, modwtDetailFilter_zero, modwtDetailFilter_one]
  norm_num

/-- `Analysis.modwtScalingFilter` and `Analysis.modwtDetailFilter` are orthogonal on `Fin 2`. -/
theorem dot_modwtScalingFilter_modwtDetailFilter :
    ∑ i : Fin 2, modwtScalingFilter i * modwtDetailFilter i = 0 := by
  rw [Fin.sum_univ_two, modwtScalingFilter_zero, modwtScalingFilter_one,
    modwtDetailFilter_zero, modwtDetailFilter_one]
  norm_num

/-! ### 2. Circular Negative Shift Permutation on `Fin N` -/

/-- Circular negative shift permutation on `Fin N` sending `n` to `(n - h) mod N`, defined for all
`N h : ℕ` via `((n : ℕ) + (N - h % N)) % N`. -/
def circShiftNegPerm (N h : ℕ) : Equiv.Perm (Fin N) where
  toFun n := ⟨((n : ℕ) + (N - h % N)) % N, Nat.mod_lt _ (Fin.pos n)⟩
  invFun n := ⟨((n : ℕ) + h % N) % N, Nat.mod_lt _ (Fin.pos n)⟩
  left_inv n := by
    ext
    dsimp only
    have hlt : h % N ≤ N := (Nat.mod_lt h (Fin.pos n)).le
    rw [Nat.mod_add_mod, add_assoc, Nat.sub_add_cancel hlt, Nat.add_mod_right,
      Nat.mod_eq_of_lt n.isLt]
  right_inv n := by
    ext
    dsimp only
    have hlt : h % N ≤ N := (Nat.mod_lt h (Fin.pos n)).le
    rw [Nat.mod_add_mod, add_assoc, Nat.add_sub_cancel' hlt, Nat.add_mod_right,
      Nat.mod_eq_of_lt n.isLt]

/-- Definitional equation for `Analysis.circShiftNegPerm`. -/
theorem circShiftNegPerm_def (N h : ℕ) :
    circShiftNegPerm N h =
      { toFun := fun n ↦ ⟨((n : ℕ) + (N - h % N)) % N, Nat.mod_lt _ (Fin.pos n)⟩
        invFun := fun n ↦ ⟨((n : ℕ) + h % N) % N, Nat.mod_lt _ (Fin.pos n)⟩
        left_inv := fun n ↦ by
          ext
          dsimp only
          have hlt : h % N ≤ N := (Nat.mod_lt h (Fin.pos n)).le
          rw [Nat.mod_add_mod, add_assoc, Nat.sub_add_cancel hlt, Nat.add_mod_right,
            Nat.mod_eq_of_lt n.isLt]
        right_inv := fun n ↦ by
          ext
          dsimp only
          have hlt : h % N ≤ N := (Nat.mod_lt h (Fin.pos n)).le
          rw [Nat.mod_add_mod, add_assoc, Nat.add_sub_cancel' hlt, Nat.add_mod_right,
            Nat.mod_eq_of_lt n.isLt] } := rfl

/-- Underlying natural-number index of `Analysis.circShiftNegPerm N h n`. -/
@[simp] theorem circShiftNegPerm_apply_val (N h : ℕ) (n : Fin N) :
    (circShiftNegPerm N h n : ℕ) = ((n : ℕ) + (N - h % N)) % N := rfl

/-- Underlying natural-number index of `(Analysis.circShiftNegPerm N h).symm n`. -/
@[simp] theorem circShiftNegPerm_symm_apply_val (N h : ℕ) (n : Fin N) :
    ((circShiftNegPerm N h).symm n : ℕ) = ((n : ℕ) + h % N) % N := rfl

/-- Shifting by `0` is the identity permutation on `Fin N`. -/
@[simp] theorem circShiftNegPerm_zero (N : ℕ) :
    circShiftNegPerm N 0 = Equiv.refl (Fin N) := by
  ext n
  simp [Nat.mod_eq_of_lt n.isLt]

/-- Shifting by `N` is the identity permutation on `Fin N`. -/
@[simp] theorem circShiftNegPerm_self (N : ℕ) :
    circShiftNegPerm N N = Equiv.refl (Fin N) := by
  ext n
  simp [Nat.mod_eq_of_lt n.isLt]

/-- Reducing the shift offset modulo `N` does not change `Analysis.circShiftNegPerm`. -/
@[simp] theorem circShiftNegPerm_mod (N h : ℕ) :
    circShiftNegPerm N (h % N) = circShiftNegPerm N h := by
  ext n
  simp

/-- Composition of two circular negative shifts adds their offsets:
`circShiftNegPerm N h₁ (circShiftNegPerm N h₂ n) = circShiftNegPerm N (h₁ + h₂) n`. -/
theorem circShiftNegPerm_add (N h₁ h₂ : ℕ) :
    circShiftNegPerm N (h₁ + h₂) = (circShiftNegPerm N h₂).trans (circShiftNegPerm N h₁) := by
  ext n
  have hpos : 0 < N := Fin.pos n
  have ha : h₁ % N < N := Nat.mod_lt h₁ hpos
  have hb : h₂ % N < N := Nat.mod_lt h₂ hpos
  simp only [Equiv.trans_apply, circShiftNegPerm_apply_val, Nat.mod_add_mod]
  rw [Nat.add_mod h₁ h₂ N]
  by_cases hab : h₁ % N + h₂ % N < N
  · rw [Nat.mod_eq_of_lt hab]
    have heq : (n : ℕ) + (N - h₂ % N) + (N - h₁ % N) =
        ((n : ℕ) + (N - (h₁ % N + h₂ % N))) + N := by omega
    rw [heq, Nat.add_mod_right]
  · have hsub : h₁ % N + h₂ % N - N < N := by omega
    have hmod : (h₁ % N + h₂ % N) % N = h₁ % N + h₂ % N - N := by
      have hadd : h₁ % N + h₂ % N = (h₁ % N + h₂ % N - N) + N := by omega
      conv_lhs => rw [hadd, Nat.add_mod_right, Nat.mod_eq_of_lt hsub]
    rw [hmod]
    have heq : (n : ℕ) + (N - (h₁ % N + h₂ % N - N)) =
        (n : ℕ) + (N - h₂ % N) + (N - h₁ % N) := by omega
    rw [heq]

/-- Circular negative shifts commute with each other for all offsets `h₁ h₂ : ℕ`. -/
theorem circShiftNegPerm_comm (N h₁ h₂ : ℕ) (n : Fin N) :
    circShiftNegPerm N h₁ (circShiftNegPerm N h₂ n) =
      circShiftNegPerm N h₂ (circShiftNegPerm N h₁ n) := by
  have h1 := DFunLike.congr_fun (circShiftNegPerm_add N h₁ h₂) n
  have h2 := DFunLike.congr_fun (circShiftNegPerm_add N h₂ h₁) n
  simp only [Equiv.trans_apply] at h1 h2
  rw [← h1, ← h2, add_comm]

/-- Summing a function over `Fin N` is invariant under `Analysis.circShiftNegPerm`. -/
@[simp] theorem sum_comp_circShiftNegPerm {M : Type*} [AddCommMonoid M]
    (N h : ℕ) (g : Fin N → M) :
    ∑ n : Fin N, g (circShiftNegPerm N h n) = ∑ n : Fin N, g n :=
  Equiv.sum_comp (circShiftNegPerm N h) g

/-- Summing a function over `Fin N` is invariant under `(Analysis.circShiftNegPerm N h).symm`. -/
@[simp] theorem sum_comp_circShiftNegPerm_symm {M : Type*} [AddCommMonoid M]
    (N h : ℕ) (g : Fin N → M) :
    ∑ n : Fin N, g ((circShiftNegPerm N h).symm n) = ∑ n : Fin N, g n :=
  Equiv.sum_comp (circShiftNegPerm N h).symm g

/-! ### 3. Periodic Haar MODWT Pyramid, Energy Conservation, and Reconstruction -/

/-- Recursive $j$-level periodic Haar MODWT approximation coefficients of `f : Fin N → ℝ`.
At level `0`, this returns `f`; at level `j + 1`, coefficient `n` averages `modwtApprox f j n` and
its circular shift `modwtApprox f j (circShiftNegPerm N (2 ^ j) n)`. -/
noncomputable def modwtApprox {N : ℕ} (f : Fin N → ℝ) : ℕ → Fin N → ℝ
  | 0 => f
  | j + 1 => fun n ↦
      (modwtApprox f j n + modwtApprox f j (circShiftNegPerm N (2 ^ j) n)) / 2

/-- Definitional recursion formula for `Analysis.modwtApprox`. -/
theorem modwtApprox_def {N : ℕ} (f : Fin N → ℝ) :
    modwtApprox f =
      Nat.rec f (fun j prev n ↦
        (prev n + prev (circShiftNegPerm N (2 ^ j) n)) / 2) := by
  ext j n
  induction j generalizing n with
  | zero => rfl
  | succ j ih => simp [modwtApprox, ih]

/-- At level `0`, `Analysis.modwtApprox f 0` equals `f`. -/
@[simp] theorem modwtApprox_zero {N : ℕ} (f : Fin N → ℝ) : modwtApprox f 0 = f := rfl

/-- Step recurrence for `Analysis.modwtApprox` at level `j + 1`. -/
@[simp] theorem modwtApprox_succ {N : ℕ} (f : Fin N → ℝ) (j : ℕ) (n : Fin N) :
    modwtApprox f (j + 1) n =
      (modwtApprox f j n + modwtApprox f j (circShiftNegPerm N (2 ^ j) n)) / 2 := rfl

/-- Recursive $j$-level periodic Haar MODWT detail coefficients of `f : Fin N → ℝ`.
At level `0`, this vanishes identically; at level `j + 1`, coefficient `n` is the half-difference
`(modwtApprox f j n - modwtApprox f j (circShiftNegPerm N (2 ^ j) n)) / 2`. -/
noncomputable def modwtDetail {N : ℕ} (f : Fin N → ℝ) : ℕ → Fin N → ℝ
  | 0 => 0
  | j + 1 => fun n ↦
      (modwtApprox f j n - modwtApprox f j (circShiftNegPerm N (2 ^ j) n)) / 2

/-- Definitional formula for `Analysis.modwtDetail`. -/
theorem modwtDetail_def {N : ℕ} (f : Fin N → ℝ) :
    modwtDetail f =
      Nat.rec 0 (fun j _ n ↦
        (modwtApprox f j n - modwtApprox f j (circShiftNegPerm N (2 ^ j) n)) / 2) := by
  ext j n
  cases j <;> rfl

/-- At level `0`, `Analysis.modwtDetail f 0` vanishes identically. -/
@[simp] theorem modwtDetail_zero {N : ℕ} (f : Fin N → ℝ) : modwtDetail f 0 = 0 := rfl

/-- Step recurrence for `Analysis.modwtDetail` at level `j + 1`. -/
@[simp] theorem modwtDetail_succ {N : ℕ} (f : Fin N → ℝ) (j : ℕ) (n : Fin N) :
    modwtDetail f (j + 1) n =
      (modwtApprox f j n - modwtApprox f j (circShiftNegPerm N (2 ^ j) n)) / 2 := rfl

/-- Expresses `Analysis.modwtApprox f (j + 1) n` as a filter sum against
`Analysis.modwtScalingFilter`. -/
theorem modwtApprox_succ_eq_filter_sum {N : ℕ} (f : Fin N → ℝ) (j : ℕ) (n : Fin N) :
    modwtApprox f (j + 1) n =
      modwtScalingFilter 0 * modwtApprox f j n +
        modwtScalingFilter 1 * modwtApprox f j (circShiftNegPerm N (2 ^ j) n) := by
  rw [modwtApprox_succ, modwtScalingFilter_zero, modwtScalingFilter_one]
  ring

/-- Expresses `Analysis.modwtDetail f (j + 1) n` as a filter sum against
`Analysis.modwtDetailFilter`. -/
theorem modwtDetail_succ_eq_filter_sum {N : ℕ} (f : Fin N → ℝ) (j : ℕ) (n : Fin N) :
    modwtDetail f (j + 1) n =
      modwtDetailFilter 0 * modwtApprox f j n +
        modwtDetailFilter 1 * modwtApprox f j (circShiftNegPerm N (2 ^ j) n) := by
  rw [modwtDetail_succ, modwtDetailFilter_zero, modwtDetailFilter_one]
  ring

/-- Two-scale synthesis sum identity: `modwtApprox f (j + 1) n + modwtDetail f (j + 1) n`
recovers `modwtApprox f j n`. -/
theorem modwtApprox_succ_add_modwtDetail_succ {N : ℕ} (f : Fin N → ℝ) (j : ℕ) (n : Fin N) :
    modwtApprox f (j + 1) n + modwtDetail f (j + 1) n = modwtApprox f j n := by
  rw [modwtApprox_succ, modwtDetail_succ]
  ring

/-- Two-scale synthesis difference identity: `modwtApprox f (j + 1) n - modwtDetail f (j + 1) n`
recovers the shifted coefficient `modwtApprox f j (circShiftNegPerm N (2 ^ j) n)`. -/
theorem modwtApprox_succ_sub_modwtDetail_succ {N : ℕ} (f : Fin N → ℝ) (j : ℕ) (n : Fin N) :
    modwtApprox f (j + 1) n - modwtDetail f (j + 1) n =
      modwtApprox f j (circShiftNegPerm N (2 ^ j) n) := by
  rw [modwtApprox_succ, modwtDetail_succ]
  ring

/-- At every scale `j : ℕ`, the periodic MODWT detail coefficients sum to `0` over `Fin N`. -/
@[simp] theorem sum_modwtDetail_eq_zero {N : ℕ} (f : Fin N → ℝ) (j : ℕ) :
    ∑ n : Fin N, modwtDetail f j n = 0 := by
  cases j with
  | zero => simp
  | succ j =>
    simp_rw [modwtDetail_succ, sub_div, Finset.sum_sub_distrib, ← Finset.sum_div,
      sum_comp_circShiftNegPerm, sub_self]

/-- At every scale `j : ℕ`, the sum of periodic MODWT approximation coefficients equals
`∑ n, f n`. -/
@[simp] theorem sum_modwtApprox_eq {N : ℕ} (f : Fin N → ℝ) (j : ℕ) :
    ∑ n : Fin N, modwtApprox f j n = ∑ n : Fin N, f n := by
  induction j with
  | zero => simp
  | succ j ih =>
    simp_rw [modwtApprox_succ, add_div, Finset.sum_add_distrib, ← Finset.sum_div,
      sum_comp_circShiftNegPerm, ih]
    ring

/-- One-step periodic MODWT parallelogram energy conservation: for all `N : ℕ`, `f : Fin N → ℝ`,
and `j : ℕ`, the sum of level-`(j + 1)` approximation and detail energies equals the level-`j`
approximation energy. -/
theorem modwt_step_energy_conservation {N : ℕ} (f : Fin N → ℝ) (j : ℕ) :
    ∑ n : Fin N, modwtApprox f (j + 1) n ^ 2 + ∑ n : Fin N, modwtDetail f (j + 1) n ^ 2 =
      ∑ n : Fin N, modwtApprox f j n ^ 2 := by
  rw [← Finset.sum_add_distrib]
  have hpoint : ∀ n : Fin N,
      modwtApprox f (j + 1) n ^ 2 + modwtDetail f (j + 1) n ^ 2 =
        (modwtApprox f j n ^ 2 + modwtApprox f j (circShiftNegPerm N (2 ^ j) n) ^ 2) / 2 := by
    intro n
    rw [modwtApprox_succ, modwtDetail_succ]
    ring
  simp_rw [hpoint, add_div, Finset.sum_add_distrib, ← Finset.sum_div]
  rw [sum_comp_circShiftNegPerm N (2 ^ j) (fun n ↦ modwtApprox f j n ^ 2)]
  ring

/-- Total periodic MODWT energy conservation: for all `N : ℕ`, `f : Fin N → ℝ`, and `J : ℕ`,
the signal energy equals the sum of scale-`j` detail energies for `1 ≤ j ≤ J` plus the coarse
level-`J` approximation energy. -/
theorem modwt_energy_conservation {N : ℕ} (f : Fin N → ℝ) (J : ℕ) :
    ∑ n : Fin N, f n ^ 2 =
      ∑ j ∈ Finset.Icc 1 J, (∑ n : Fin N, modwtDetail f j n ^ 2) +
        ∑ n : Fin N, modwtApprox f J n ^ 2 := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ J + 1), add_assoc,
      add_comm (∑ n : Fin N, modwtDetail f (J + 1) n ^ 2),
      modwt_step_energy_conservation f J, ih]

/-- Exact pointwise MODWT reconstruction: for all `N : ℕ`, `f : Fin N → ℝ`, `J : ℕ`, and
`n : Fin N`, `f n = modwtApprox f J n + ∑ j ∈ Finset.Icc 1 J, modwtDetail f j n`. -/
theorem modwt_reconstruction {N : ℕ} (f : Fin N → ℝ) (J : ℕ) (n : Fin N) :
    f n = modwtApprox f J n + ∑ j ∈ Finset.Icc 1 J, modwtDetail f j n := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ J + 1),
      add_left_comm (modwtApprox f (J + 1) n),
      modwtApprox_succ_add_modwtDetail_succ f J n, add_comm, ih]

/-! ### 4. Circular Shift Equivariance and Concrete Witness -/

/-- Circular shift equivariance of `Analysis.modwtApprox`: circularly shifting the input signal by
any offset `s : ℕ` circularly shifts the level-`j` MODWT approximation coefficients by `s`. -/
theorem modwtApprox_circShiftNegPerm {N : ℕ} (f : Fin N → ℝ) (s j : ℕ) (n : Fin N) :
    modwtApprox (fun m ↦ f (circShiftNegPerm N s m)) j n =
      modwtApprox f j (circShiftNegPerm N s n) := by
  induction j generalizing n with
  | zero => simp
  | succ j ih =>
    rw [modwtApprox_succ, modwtApprox_succ, ih n, ih (circShiftNegPerm N (2 ^ j) n),
      circShiftNegPerm_comm N s (2 ^ j) n]

/-- Circular shift equivariance of `Analysis.modwtDetail`: circularly shifting the input signal by
any offset `s : ℕ` circularly shifts the level-`j` MODWT detail coefficients by `s`. -/
theorem modwtDetail_circShiftNegPerm {N : ℕ} (f : Fin N → ℝ) (s j : ℕ) (n : Fin N) :
    modwtDetail (fun m ↦ f (circShiftNegPerm N s m)) j n =
      modwtDetail f j (circShiftNegPerm N s n) := by
  cases j with
  | zero => simp
  | succ j =>
    rw [modwtDetail_succ, modwtDetail_succ,
      modwtApprox_circShiftNegPerm f s j n,
      modwtApprox_circShiftNegPerm f s j (circShiftNegPerm N (2 ^ j) n),
      circShiftNegPerm_comm N s (2 ^ j) n]

/-- Circular shift invariance of periodic MODWT detail energy at every scale `j : ℕ`. -/
theorem sum_sq_modwtDetail_circShiftNegPerm {N : ℕ} (f : Fin N → ℝ) (s j : ℕ) :
    ∑ n : Fin N, modwtDetail (fun m ↦ f (circShiftNegPerm N s m)) j n ^ 2 =
      ∑ n : Fin N, modwtDetail f j n ^ 2 := by
  simp_rw [modwtDetail_circShiftNegPerm f s j]
  exact sum_comp_circShiftNegPerm N s (fun n ↦ modwtDetail f j n ^ 2)

/-- Non-degenerate 4-point periodic Haar MODWT witness on `![1, 3, -1, 5] : Fin 4 → ℝ`, verifying
explicit scale-1 and scale-2 approximation/detail coefficients and exact energy conservation. -/
theorem modwt_fin4_witness :
    let f : Fin 4 → ℝ := ![1, 3, -1, 5]
    modwtApprox f 1 = ![3, 2, 1, 2] ∧
      modwtDetail f 1 = ![-2, 1, -2, 3] ∧
      modwtApprox f 2 = ![2, 2, 2, 2] ∧
      modwtDetail f 2 = ![1, 0, -1, 0] ∧
      ∑ n : Fin 4, f n ^ 2 = 36 := by
  intro f
  have hs1 : (circShiftNegPerm 4 1 : Fin 4 → Fin 4) = ![3, 0, 1, 2] := by
    ext n
    fin_cases n <;> simp
  have hs2 : (circShiftNegPerm 4 2 : Fin 4 → Fin 4) = ![2, 3, 0, 1] := by
    ext n
    fin_cases n <;> simp
  have ha1 : modwtApprox f 1 = ![3, 2, 1, 2] := by
    ext n
    rw [modwtApprox_succ, pow_zero, hs1]
    fin_cases n <;> simp [f] <;> norm_num
  have hd1 : modwtDetail f 1 = ![-2, 1, -2, 3] := by
    ext n
    rw [modwtDetail_succ, pow_zero, hs1]
    fin_cases n <;> simp [f] <;> norm_num
  have ha2 : modwtApprox f 2 = ![2, 2, 2, 2] := by
    ext n
    rw [modwtApprox_succ, pow_one, hs2, ha1]
    fin_cases n <;> simp <;> norm_num
  have hd2 : modwtDetail f 2 = ![1, 0, -1, 0] := by
    ext n
    rw [modwtDetail_succ, pow_one, hs2, ha1]
    fin_cases n <;> simp <;> norm_num
  have henergy : ∑ n : Fin 4, f n ^ 2 = 36 := by
    simp [Fin.sum_univ_four, f]
    norm_num
  exact ⟨ha1, hd1, ha2, hd2, henergy⟩

private lemma sum_range_circShiftNegPerm_add {N : ℕ} (f : Fin N → ℝ) (m : ℕ) (n : Fin N) :
    ∑ r ∈ Finset.range m, f (circShiftNegPerm N r (circShiftNegPerm N m n)) =
      ∑ r ∈ Finset.range m, f (circShiftNegPerm N (m + r) n) := by
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hcomp := DFunLike.congr_fun (circShiftNegPerm_add N r m) n
  simp only [Equiv.trans_apply] at hcomp
  rw [← hcomp, add_comm]

/-- Closed-form circular moving-average representation of `Analysis.modwtApprox`:
`modwtApprox f j n = (∑ r ∈ Finset.range (2 ^ j), f (circShiftNegPerm N r n)) / (2 ^ j : ℝ)`. -/
theorem modwtApprox_eq_sum_circShiftNegPerm {N : ℕ} (f : Fin N → ℝ) (j : ℕ) (n : Fin N) :
    modwtApprox f j n =
      (∑ r ∈ Finset.range (2 ^ j), f (circShiftNegPerm N r n)) / (2 ^ j : ℝ) := by
  induction j generalizing n with
  | zero => simp
  | succ j ih =>
    rw [modwtApprox_succ, ih n, ih (circShiftNegPerm N (2 ^ j) n)]
    have hpow : 2 ^ (j + 1) = 2 ^ j + 2 ^ j := by ring
    rw [sum_range_circShiftNegPerm_add f (2 ^ j) n, hpow, Finset.sum_range_add]
    ring

/-- Closed-form circular Haar difference representation of `Analysis.modwtDetail`:
`modwtDetail f (j + 1) n` equals the difference of the first and second `2 ^ j`-tap circular block
sums divided by `2 ^ (j + 1)`. -/
theorem modwtDetail_succ_eq_sum_circShiftNegPerm {N : ℕ} (f : Fin N → ℝ) (j : ℕ) (n : Fin N) :
    modwtDetail f (j + 1) n =
      (∑ r ∈ Finset.range (2 ^ j), f (circShiftNegPerm N r n) -
        ∑ r ∈ Finset.range (2 ^ j), f (circShiftNegPerm N (2 ^ j + r) n)) /
        (2 ^ (j + 1) : ℝ) := by
  rw [modwtDetail_succ, modwtApprox_eq_sum_circShiftNegPerm f j n,
    modwtApprox_eq_sum_circShiftNegPerm f j (circShiftNegPerm N (2 ^ j) n),
    sum_range_circShiftNegPerm_add f (2 ^ j) n]
  ring

/-- When the signal length `N = 2 ^ J` matches the dyadic scale `2 ^ J`, `Analysis.modwtApprox f J`
is constant and equals the global arithmetic mean `(∑ m : Fin (2 ^ J), f m) / 2 ^ J`. -/
theorem modwtApprox_two_pow_eq_mean {J : ℕ} (f : Fin (2 ^ J) → ℝ) (n : Fin (2 ^ J)) :
    modwtApprox f J n = (∑ m : Fin (2 ^ J), f m) / (2 ^ J : ℝ) := by
  rw [modwtApprox_eq_sum_circShiftNegPerm,
    ← Fin.sum_univ_eq_sum_range (fun r ↦ f (circShiftNegPerm (2 ^ J) r n)) (2 ^ J)]
  let φ : Fin (2 ^ J) → Fin (2 ^ J) :=
    fun r ↦ ⟨((n : ℕ) + (2 ^ J - (r : ℕ))) % 2 ^ J, Nat.mod_lt _ (Fin.pos n)⟩
  have hinv : Function.Involutive φ := by
    intro r
    ext
    dsimp only [φ]
    have hr : (r : ℕ) < 2 ^ J := r.isLt
    have hn : (n : ℕ) < 2 ^ J := n.isLt
    by_cases hrn : (r : ℕ) ≤ (n : ℕ)
    · have h1 : (n : ℕ) + (2 ^ J - (r : ℕ)) = ((n : ℕ) - (r : ℕ)) + 2 ^ J := by omega
      have h2 : ((n : ℕ) - (r : ℕ)) < 2 ^ J := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt h2]
      have h3 : (n : ℕ) + (2 ^ J - ((n : ℕ) - (r : ℕ))) = (r : ℕ) + 2 ^ J := by omega
      rw [h3, Nat.add_mod_right, Nat.mod_eq_of_lt hr]
    · have h1 : (n : ℕ) + (2 ^ J - (r : ℕ)) < 2 ^ J := by omega
      rw [Nat.mod_eq_of_lt h1]
      have h2 : (n : ℕ) + (2 ^ J - ((n : ℕ) + (2 ^ J - (r : ℕ)))) = (r : ℕ) := by omega
      rw [h2, Nat.mod_eq_of_lt hr]
  let ψ : Fin (2 ^ J) ≃ Fin (2 ^ J) :=
    { toFun := φ
      invFun := φ
      left_inv := hinv
      right_inv := hinv }
  have hcongr : ∑ r : Fin (2 ^ J), f (circShiftNegPerm (2 ^ J) (r : ℕ) n) =
      ∑ r : Fin (2 ^ J), f (ψ r) := by
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    congr 1
    ext
    rw [circShiftNegPerm_apply_val, Nat.mod_eq_of_lt r.isLt]
    rfl
  rw [hcongr, Equiv.sum_comp ψ f]

end Analysis

