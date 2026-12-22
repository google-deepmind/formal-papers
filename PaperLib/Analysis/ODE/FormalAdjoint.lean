module

public import PaperLib.Analysis.ODE.LinearScalar
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Formal Adjoint Operators, Lagrange Identity, and Self-Adjoint Linear ODEs

Theory of formal adjoint scalar linear differential operators on `ℝ`, the Lagrange bilinear
concomitant and Lagrange–Green identities, binomial adjoint coefficient expansion and involution,
and exact characterizations of formally self-adjoint `n`-th order, second-order
(Sturm–Liouville and integrating factor), and fourth-order operators (Ince 1956, Ch. V;
Courant–Hilbert 1975, Vol. I).

## Main declarations

* Formal adjoint: `ODE.nthOrderFormalAdjoint`, linearity/congruence, `n = 0, 1, 2`.
* Lagrange concomitant & identities: `ODE.lagrangeConcomitant`, bilinearity/congruence,
  `ODE.hasDerivAt_lagrangeConcomitant`, `ODE.lagrange_identity`, `ODE.green_identity`.
* Adjoint coefficients & involution: `ODE.nthOrderAdjointCoeff`,
  `ODE.nthOrderAdjointCoeff_last`, `ODE.contDiffAt_nthOrderAdjointCoeff`,
  `ODE.nthOrderFormalAdjoint_eq_nthOrderLinearOp_adjointCoeff`,
  `ODE.nthOrderAdjointCoeff_invol`, `ODE.nthOrderFormalAdjoint_invol`.
* Self-adjointness & witnesses: `ODE.IsSelfAdjointLinearOpOn`, `ODE.IsSelfAdjointLinearOp`,
  `ODE.isSelfAdjointLinearOpOn_iff_coeff`, `ODE.secondOrder_isSelfAdjointOn_iff`,
  `ODE.secondOrderLinearOp_sturmLiouville_eq`, `ODE.exp_integral_mul_secondOrderLinearOpOn`,
  `ODE.fourthOrder_isSelfAdjointOn_iff`, and concrete positive/negative witnesses.

## References

* Pranab Sarkar, Pratik Majhi, Madan Mohan Panja, Benoy Talukdar, *Inverse variational problem
  for equations in the Riccati chain*, arXiv:2406.17529 (2024) (source licensed under CC BY
  4.0).
-/

@[expose] public section

open Filter Set Topology

namespace ODE

/-! ### Private Smoothness & Summation Helpers -/

private lemma contDiffAt_iteratedDeriv_le {N k : ℕ} {f : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ N f x) (hk : k ≤ N) :
    ContDiffAt ℝ (N - k : ℕ) (iteratedDeriv k f) x := by
  induction k generalizing N f with
  | zero => simpa using hf
  | succ k ih =>
    rw [iteratedDeriv_succ', show (N - (k + 1) : ℕ) = (N - 1) - k by omega]
    exact ih (hf.derivWithin (by norm_cast; omega)) (by omega)

private lemma hasDerivAt_iteratedDeriv_of_contDiffAt {N k : ℕ} {f : ℝ → ℝ} {t : ℝ}
    (hf : ContDiffAt ℝ N f t) (hk : k < N) :
    HasDerivAt (iteratedDeriv k f) (iteratedDeriv (k + 1) f t) t := by
  have h1 : ContDiffAt ℝ 1 (iteratedDeriv k f) t :=
    (contDiffAt_iteratedDeriv_le hf hk.le).of_le (by exact_mod_cast (show 1 ≤ N - k by omega))
  rw [iteratedDeriv_succ]; exact h1.differentiableAt_one.hasDerivAt

private lemma continuousAt_iteratedDeriv_of_contDiffAt {N k : ℕ} {f : ℝ → ℝ} {t : ℝ}
    (hf : ContDiffAt ℝ N f t) (hk : k ≤ N) : ContinuousAt (iteratedDeriv k f) t :=
  (contDiffAt_iteratedDeriv_le hf hk).continuousAt

private lemma continuousAt_sum_fin {ι : Type*} (I : Finset ι) {f : ι → ℝ → ℝ} {t : ℝ}
    (hf : ∀ i ∈ I, ContinuousAt (f i) t) : ContinuousAt (fun s ↦ ∑ i ∈ I, f i s) t := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using continuousAt_const
  | insert i I hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i I)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma iteratedDeriv_add_nat (p q : ℕ) (f : ℝ → ℝ) (t : ℝ) :
    iteratedDeriv (p + q) f t = iteratedDeriv p (iteratedDeriv q f) t := by
  simp only [iteratedDeriv_eq_iterate, Function.iterate_add_apply]

private lemma sum_range_succ_eq_sum_fin {n k : ℕ} (hk : k ≤ n) (f : ℕ → ℝ) :
    ∑ m ∈ Finset.range (k + 1), f m =
      ∑ m : Fin (n + 1), if (m : ℕ) ≤ k then f (m : ℕ) else 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun m ↦ if m ≤ k then f m else 0) (n + 1), ← Finset.sum_filter]
  congr 1; ext m; simp only [Finset.mem_filter, Finset.mem_range]; omega

private lemma forall_fin_three {P : Fin 3 → Prop} : (∀ k, P k) ↔ P 0 ∧ P 1 ∧ P 2 :=
  ⟨fun h ↦ ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ k ↦ by fin_cases k <;> assumption⟩

private lemma forall_fin_five {P : Fin 5 → Prop} :
    (∀ k, P k) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 ∧ P 4 :=
  ⟨fun h ↦ ⟨h 0, h 1, h 2, h 3, h 4⟩, fun ⟨h0, h1, h2, h3, h4⟩ k ↦ by fin_cases k <;> assumption⟩

/-! ### 1. Formal Adjoint Differential Operator -/

/-- The **formal adjoint** `L_n^*` of `L_n(y)(t) = ∑ k, a_k(t) y^{(k)}(t)`, defined by
`L_n^*(z)(t) = ∑ k : Fin (n + 1), (-1)^k (a_k z)^{(k)}(t)`. -/
noncomputable def nthOrderFormalAdjoint (n : ℕ) (a : Fin (n + 1) → ℝ → ℝ)
    (z : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∑ k : Fin (n + 1), (-1 : ℝ) ^ (k : ℕ) * iteratedDeriv (k : ℕ) (fun s ↦ a k s * z s) t

theorem nthOrderFormalAdjoint_def (n : ℕ) (a : Fin (n + 1) → ℝ → ℝ) (z : ℝ → ℝ) :
    nthOrderFormalAdjoint n a z = fun t ↦ ∑ k : Fin (n + 1),
      (-1 : ℝ) ^ (k : ℕ) * iteratedDeriv (k : ℕ) (fun s ↦ a k s * z s) t := rfl

@[simp, grind =] theorem nthOrderFormalAdjoint_apply (n : ℕ) (a : Fin (n + 1) → ℝ → ℝ)
    (z : ℝ → ℝ) (t : ℝ) : nthOrderFormalAdjoint n a z t = ∑ k : Fin (n + 1),
      (-1 : ℝ) ^ (k : ℕ) * iteratedDeriv (k : ℕ) (fun s ↦ a k s * z s) t := rfl

/-- Zeroth-order specialization of `ODE.nthOrderFormalAdjoint`. -/
theorem nthOrderFormalAdjoint_zero (a : Fin 1 → ℝ → ℝ) (z : ℝ → ℝ) (t : ℝ) :
    nthOrderFormalAdjoint 0 a z t = a 0 t * z t := by simp [nthOrderFormalAdjoint_apply]

/-- First-order specialization: `L_1^*(z)(t) = a_0(t) z(t) - (a_1 z)'(t)`. -/
theorem nthOrderFormalAdjoint_one (a : Fin 2 → ℝ → ℝ) (z : ℝ → ℝ) (t : ℝ) :
    nthOrderFormalAdjoint 1 a z t = a 0 t * z t - deriv (fun s ↦ a 1 s * z s) t := by
  simp [nthOrderFormalAdjoint_apply, Fin.sum_univ_two, sub_eq_add_neg]

/-- Second-order specialization: `L_2^*(z)(t) = a_0(t) z(t) - (a_1 z)'(t) + (a_2 z)''(t)`. -/
theorem nthOrderFormalAdjoint_two (a : Fin 3 → ℝ → ℝ) (z : ℝ → ℝ) (t : ℝ) :
    nthOrderFormalAdjoint 2 a z t =
      a 0 t * z t - deriv (fun s ↦ a 1 s * z s) t +
        iteratedDeriv 2 (fun s ↦ a 2 s * z s) t := by
  rw [nthOrderFormalAdjoint_apply, Fin.sum_univ_three]
  simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, one_mul,
    iteratedDeriv_zero, pow_one, neg_one_mul, iteratedDeriv_one]; norm_num; ring

section FormalAdjointLin
variable {n : ℕ} (a : Fin (n + 1) → ℝ → ℝ)
/-- `ODE.nthOrderFormalAdjoint` maps the zero function to `0`. -/
theorem nthOrderFormalAdjoint_zero_fun (t : ℝ) : nthOrderFormalAdjoint n a 0 t = 0 := by
  simp [nthOrderFormalAdjoint_apply]

/-- Pointwise additivity of `ODE.nthOrderFormalAdjoint` when each `a_k` is `C^k` at `t` and
`z₁, z₂` are `C^n` at `t`. -/
theorem nthOrderFormalAdjoint_add {z₁ z₂ : ℝ → ℝ} {t : ℝ}
    (ha : ∀ k : Fin (n + 1), ContDiffAt ℝ (k : ℕ) (a k) t)
    (hz₁ : ContDiffAt ℝ n z₁ t) (hz₂ : ContDiffAt ℝ n z₂ t) :
    nthOrderFormalAdjoint n a (z₁ + z₂) t =
      nthOrderFormalAdjoint n a z₁ t + nthOrderFormalAdjoint n a z₂ t := by
  simp only [nthOrderFormalAdjoint_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hk : ((k : ℕ) : WithTop ℕ∞) ≤ n := by exact_mod_cast Nat.le_of_lt_succ k.isLt
  have hsum : (fun s ↦ a k s * (z₁ + z₂) s) =
      (fun s ↦ a k s * z₁ s) + (fun s ↦ a k s * z₂ s) := by ext s; simp [mul_add]
  rw [hsum, iteratedDeriv_add ((ha k).mul (hz₁.of_le hk)) ((ha k).mul (hz₂.of_le hk)), mul_add]

/-- Pointwise real-scalar homogeneity of `ODE.nthOrderFormalAdjoint`. -/
theorem nthOrderFormalAdjoint_smul (c : ℝ) (z : ℝ → ℝ) (t : ℝ) :
    nthOrderFormalAdjoint n a (c • z) t = c * nthOrderFormalAdjoint n a z t := by
  simp only [nthOrderFormalAdjoint_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by
    have hs : (fun s ↦ a k s * (c • z) s) = fun s ↦ c * (a k s * z s) := by
      ext s; simp [smul_eq_mul, mul_left_comm]
    rw [hs, iteratedDeriv_const_mul_field]; ring

/-- Pointwise subtractivity of `ODE.nthOrderFormalAdjoint` when each `a_k` is `C^k` at `t` and
`z₁, z₂` are `C^n` at `t`. -/
theorem nthOrderFormalAdjoint_sub {z₁ z₂ : ℝ → ℝ} {t : ℝ}
    (ha : ∀ k : Fin (n + 1), ContDiffAt ℝ (k : ℕ) (a k) t)
    (hz₁ : ContDiffAt ℝ n z₁ t) (hz₂ : ContDiffAt ℝ n z₂ t) :
    nthOrderFormalAdjoint n a (z₁ - z₂) t =
      nthOrderFormalAdjoint n a z₁ t - nthOrderFormalAdjoint n a z₂ t := by
  have hneg : ContDiffAt ℝ n (-z₂) t := hz₂.neg
  have hs : nthOrderFormalAdjoint n a (-z₂) t = -nthOrderFormalAdjoint n a z₂ t := by
    simpa only [neg_one_smul, neg_one_mul] using nthOrderFormalAdjoint_smul a (-1) z₂ t
  rw [sub_eq_add_neg, nthOrderFormalAdjoint_add a ha hz₁ hneg, hs, sub_eq_add_neg]

/-- Local neighborhood congruence for `ODE.nthOrderFormalAdjoint`. -/
theorem nthOrderFormalAdjoint_congr {a b : Fin (n + 1) → ℝ → ℝ} {z₁ z₂ : ℝ → ℝ} {t : ℝ}
    (ha : ∀ k : Fin (n + 1), a k =ᶠ[𝓝 t] b k) (hz : z₁ =ᶠ[𝓝 t] z₂) :
    nthOrderFormalAdjoint n a z₁ t = nthOrderFormalAdjoint n b z₂ t := by
  simp only [nthOrderFormalAdjoint_apply]
  exact Finset.sum_congr rfl fun k _ ↦ by
    have heq : (fun s ↦ a k s * z₁ s) =ᶠ[𝓝 t] fun s ↦ b k s * z₂ s := (ha k).mul hz
    rw [heq.iteratedDeriv_eq]
end FormalAdjointLin

/-! ### 2. Lagrange Bilinear Concomitant and Lagrange–Green Identities -/

/-- The **Lagrange bilinear concomitant** `[y, z]_t` associated with `L_n` with coefficients `a`,
defined by `∑ k, ∑ j ∈ range k, (-1)^j y^{(k - 1 - j)}(t) (a_k z)^{(j)}(t)`. -/
noncomputable def lagrangeConcomitant (n : ℕ) (a : Fin (n + 1) → ℝ → ℝ)
    (y z : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∑ k : Fin (n + 1), ∑ j ∈ Finset.range (k : ℕ),
    (-1 : ℝ) ^ j * iteratedDeriv ((k : ℕ) - 1 - j) y t *
      iteratedDeriv j (fun s ↦ a k s * z s) t

theorem lagrangeConcomitant_def (n : ℕ) (a : Fin (n + 1) → ℝ → ℝ) (y z : ℝ → ℝ) :
    lagrangeConcomitant n a y z = fun t ↦ ∑ k : Fin (n + 1), ∑ j ∈ Finset.range (k : ℕ),
      (-1 : ℝ) ^ j * iteratedDeriv ((k : ℕ) - 1 - j) y t *
        iteratedDeriv j (fun s ↦ a k s * z s) t := rfl

@[simp, grind =] theorem lagrangeConcomitant_apply (n : ℕ) (a : Fin (n + 1) → ℝ → ℝ)
    (y z : ℝ → ℝ) (t : ℝ) : lagrangeConcomitant n a y z t =
      ∑ k : Fin (n + 1), ∑ j ∈ Finset.range (k : ℕ),
        (-1 : ℝ) ^ j * iteratedDeriv ((k : ℕ) - 1 - j) y t *
          iteratedDeriv j (fun s ↦ a k s * z s) t := rfl

/-- Zeroth-order specialization of `ODE.lagrangeConcomitant` vanishes identically. -/
theorem lagrangeConcomitant_zero (a : Fin 1 → ℝ → ℝ) (y z : ℝ → ℝ) (t : ℝ) :
    lagrangeConcomitant 0 a y z t = 0 := by simp [lagrangeConcomitant_apply]

/-- First-order specialization: `[y, z]_t = a_1(t) y(t) z(t)`. -/
theorem lagrangeConcomitant_one (a : Fin 2 → ℝ → ℝ) (y z : ℝ → ℝ) (t : ℝ) :
    lagrangeConcomitant 1 a y z t = a 1 t * y t * z t := by
  simp [lagrangeConcomitant_apply, Fin.sum_univ_two]; ring

/-- Second-order specialization:
`[y, z]_t = a_1(t) y(t) z(t) + y'(t) a_2(t) z(t) - y(t) (a_2 z)'(t)`. -/
theorem lagrangeConcomitant_two (a : Fin 3 → ℝ → ℝ) (y z : ℝ → ℝ) (t : ℝ) :
    lagrangeConcomitant 2 a y z t =
      a 1 t * y t * z t + deriv y t * (a 2 t * z t) - y t * deriv (fun s ↦ a 2 s * z s) t := by
  rw [lagrangeConcomitant_apply, Fin.sum_univ_three]
  simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Finset.range_zero,
    Finset.sum_empty, Finset.sum_range_succ, zero_add, pow_zero, one_mul, Nat.sub_self,
    iteratedDeriv_zero, pow_one, neg_one_mul, Nat.reduceSub, iteratedDeriv_one]; ring

section ConcomitantBilin
variable {n : ℕ} (a : Fin (n + 1) → ℝ → ℝ)
/-- `ODE.lagrangeConcomitant` vanishes when the first argument is `0`. -/
theorem lagrangeConcomitant_zero_left (z : ℝ → ℝ) (t : ℝ) :
    lagrangeConcomitant n a 0 z t = 0 := by simp [lagrangeConcomitant_apply]

/-- `ODE.lagrangeConcomitant` vanishes when the second argument is `0`. -/
theorem lagrangeConcomitant_zero_right (y : ℝ → ℝ) (t : ℝ) :
    lagrangeConcomitant n a y 0 t = 0 := by simp [lagrangeConcomitant_apply]

/-- Additivity of `ODE.lagrangeConcomitant` in `y` when `y₁, y₂` are `C^n` at `t`. -/
theorem lagrangeConcomitant_add_left {y₁ y₂ z : ℝ → ℝ} {t : ℝ}
    (hy₁ : ContDiffAt ℝ n y₁ t) (hy₂ : ContDiffAt ℝ n y₂ t) :
    lagrangeConcomitant n a (y₁ + y₂) z t =
      lagrangeConcomitant n a y₁ z t + lagrangeConcomitant n a y₂ z t := by
  simp only [lagrangeConcomitant_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j hj ↦ ?_
  have hjk := Finset.mem_range.mp hj; have hk := Nat.le_of_lt_succ k.isLt
  have hord : (((k : ℕ) - 1 - j : ℕ) : WithTop ℕ∞) ≤ n := by exact_mod_cast (by omega : _ ≤ n)
  rw [iteratedDeriv_add (hy₁.of_le hord) (hy₂.of_le hord)]; ring

/-- Real-scalar homogeneity of `ODE.lagrangeConcomitant` in `y`. -/
theorem lagrangeConcomitant_smul_left (c : ℝ) (y z : ℝ → ℝ) (t : ℝ) :
    lagrangeConcomitant n a (c • y) z t = c * lagrangeConcomitant n a y z t := by
  simp only [lagrangeConcomitant_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ by
    rw [iteratedDeriv_const_smul_field, smul_eq_mul]; ring

/-- Subtractivity of `ODE.lagrangeConcomitant` in `y` when `y₁, y₂` are `C^n` at `t`. -/
theorem lagrangeConcomitant_sub_left {y₁ y₂ z : ℝ → ℝ} {t : ℝ}
    (hy₁ : ContDiffAt ℝ n y₁ t) (hy₂ : ContDiffAt ℝ n y₂ t) :
    lagrangeConcomitant n a (y₁ - y₂) z t =
      lagrangeConcomitant n a y₁ z t - lagrangeConcomitant n a y₂ z t := by
  have hneg : ContDiffAt ℝ n (-y₂) t := hy₂.neg
  have hs : lagrangeConcomitant n a (-y₂) z t = -lagrangeConcomitant n a y₂ z t := by
    simpa only [neg_one_smul, neg_one_mul] using lagrangeConcomitant_smul_left a (-1) y₂ z t
  rw [sub_eq_add_neg, lagrangeConcomitant_add_left a hy₁ hneg, hs, sub_eq_add_neg]

/-- Additivity of `ODE.lagrangeConcomitant` in `z` when each `a_k` is `C^k` at `t` and
`z₁, z₂` are `C^n` at `t`. -/
theorem lagrangeConcomitant_add_right {y z₁ z₂ : ℝ → ℝ} {t : ℝ}
    (ha : ∀ k : Fin (n + 1), ContDiffAt ℝ (k : ℕ) (a k) t)
    (hz₁ : ContDiffAt ℝ n z₁ t) (hz₂ : ContDiffAt ℝ n z₂ t) :
    lagrangeConcomitant n a y (z₁ + z₂) t =
      lagrangeConcomitant n a y z₁ t + lagrangeConcomitant n a y z₂ t := by
  simp only [lagrangeConcomitant_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j hj ↦ ?_
  have hjk' : (j : WithTop ℕ∞) ≤ (k : ℕ) := by exact_mod_cast (Finset.mem_range.mp hj).le
  have hkn : ((k : ℕ) : WithTop ℕ∞) ≤ n := by exact_mod_cast Nat.le_of_lt_succ k.isLt
  have hsum : (fun s ↦ a k s * (z₁ + z₂) s) =
      (fun s ↦ a k s * z₁ s) + (fun s ↦ a k s * z₂ s) := by ext s; simp [mul_add]
  rw [hsum, iteratedDeriv_add (((ha k).mul (hz₁.of_le hkn)).of_le hjk')
    (((ha k).mul (hz₂.of_le hkn)).of_le hjk')]; ring

/-- Real-scalar homogeneity of `ODE.lagrangeConcomitant` in `z`. -/
theorem lagrangeConcomitant_smul_right (c : ℝ) (y z : ℝ → ℝ) (t : ℝ) :
    lagrangeConcomitant n a y (c • z) t = c * lagrangeConcomitant n a y z t := by
  simp only [lagrangeConcomitant_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ by
    have hs : (fun s ↦ a k s * (c • z) s) = fun s ↦ c * (a k s * z s) := by
      ext s; simp [smul_eq_mul, mul_left_comm]
    rw [hs, iteratedDeriv_const_mul_field]; ring

/-- Subtractivity of `ODE.lagrangeConcomitant` in `z` when each `a_k` is `C^k` at `t` and
`z₁, z₂` are `C^n` at `t`. -/
theorem lagrangeConcomitant_sub_right {y z₁ z₂ : ℝ → ℝ} {t : ℝ}
    (ha : ∀ k : Fin (n + 1), ContDiffAt ℝ (k : ℕ) (a k) t)
    (hz₁ : ContDiffAt ℝ n z₁ t) (hz₂ : ContDiffAt ℝ n z₂ t) :
    lagrangeConcomitant n a y (z₁ - z₂) t =
      lagrangeConcomitant n a y z₁ t - lagrangeConcomitant n a y z₂ t := by
  have hneg : ContDiffAt ℝ n (-z₂) t := hz₂.neg
  have hs : lagrangeConcomitant n a y (-z₂) t = -lagrangeConcomitant n a y z₂ t := by
    simpa only [neg_one_smul, neg_one_mul] using lagrangeConcomitant_smul_right a (-1) y z₂ t
  rw [sub_eq_add_neg, lagrangeConcomitant_add_right a ha hz₁ hneg, hs, sub_eq_add_neg]

/-- Local neighborhood congruence for `ODE.lagrangeConcomitant`. -/
theorem lagrangeConcomitant_congr {a b : Fin (n + 1) → ℝ → ℝ} {y₁ y₂ z₁ z₂ : ℝ → ℝ} {t : ℝ}
    (ha : ∀ k : Fin (n + 1), a k =ᶠ[𝓝 t] b k) (hy : y₁ =ᶠ[𝓝 t] y₂) (hz : z₁ =ᶠ[𝓝 t] z₂) :
    lagrangeConcomitant n a y₁ z₁ t = lagrangeConcomitant n b y₂ z₂ t := by
  simp only [lagrangeConcomitant_apply]
  exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ by
    have heq : (fun s ↦ a k s * z₁ s) =ᶠ[𝓝 t] fun s ↦ b k s * z₂ s := (ha k).mul hz
    rw [hy.iteratedDeriv_eq, heq.iteratedDeriv_eq]
end ConcomitantBilin

/-- **Differentiation of the Lagrange bilinear concomitant**: if each `a_k` is `C^k` at `t` and
`y, z` are `C^n` at `t`, then `lagrangeConcomitant n a y z` has derivative
`z(t) L_n(y)(t) - y(t) L_n^*(z)(t)` at `t`. -/
theorem hasDerivAt_lagrangeConcomitant {n : ℕ} {a : Fin (n + 1) → ℝ → ℝ} {y z : ℝ → ℝ} {t : ℝ}
    (ha : ∀ k : Fin (n + 1), ContDiffAt ℝ (k : ℕ) (a k) t)
    (hy : ContDiffAt ℝ n y t) (hz : ContDiffAt ℝ n z t) :
    HasDerivAt (lagrangeConcomitant n a y z)
      (z t * nthOrderLinearOp n a y t - y t * nthOrderFormalAdjoint n a z t) t := by
  have hsum : z t * nthOrderLinearOp n a y t - y t * nthOrderFormalAdjoint n a z t =
      ∑ k : Fin (n + 1), (z t * (a k t * iteratedDeriv (k : ℕ) y t) - y t *
        ((-1 : ℝ) ^ (k : ℕ) * iteratedDeriv (k : ℕ) (fun s ↦ a k s * z s) t)) := by
    simp only [nthOrderLinearOp_apply, nthOrderFormalAdjoint_apply, Finset.sum_sub_distrib,
      Finset.mul_sum]
  rw [hsum, lagrangeConcomitant_def]; refine HasDerivAt.fun_sum fun k _ ↦ ?_
  have hk_le : ((k : ℕ) : WithTop ℕ∞) ≤ n := by exact_mod_cast Nat.le_of_lt_succ k.isLt
  let T : ℕ → ℝ := fun j ↦
    (-1 : ℝ) ^ j * iteratedDeriv ((k : ℕ) - j) y t * iteratedDeriv j (fun s ↦ a k s * z s) t
  have htele : ∑ j ∈ Finset.range (k : ℕ), (T j - T (j + 1)) =
      z t * (a k t * iteratedDeriv (k : ℕ) y t) - y t * ((-1 : ℝ) ^ (k : ℕ) *
        iteratedDeriv (k : ℕ) (fun s ↦ a k s * z s) t) := by
    rw [Finset.sum_range_sub' T (k : ℕ)]
    simp only [T, pow_zero, one_mul, Nat.sub_zero, Nat.sub_self, iteratedDeriv_zero]; ring
  rw [← htele]; refine HasDerivAt.fun_sum fun j hj ↦ ?_
  have hjk : j < (k : ℕ) := Finset.mem_range.mp hj
  have h1 : HasDerivAt (iteratedDeriv ((k : ℕ) - 1 - j) y)
      (iteratedDeriv ((k : ℕ) - j) y t) t := by
    simpa only [show (k : ℕ) - 1 - j + 1 = (k : ℕ) - j by omega] using
      hasDerivAt_iteratedDeriv_of_contDiffAt (hy.of_le hk_le) (by omega : (k : ℕ) - 1 - j < k)
  refine ((h1.const_mul ((-1 : ℝ) ^ j)).mul
    (hasDerivAt_iteratedDeriv_of_contDiffAt ((ha k).mul (hz.of_le hk_le)) hjk)).congr_deriv ?_
  simp only [T, show (k : ℕ) - (j + 1) = (k : ℕ) - 1 - j by omega, pow_succ]; ring

/-- **Pointwise Lagrange identity**:
`z(t) L_n(y)(t) - y(t) L_n^*(z)(t) = d/dt [y, z]_t`. -/
theorem lagrange_identity {n : ℕ} {a : Fin (n + 1) → ℝ → ℝ} {y z : ℝ → ℝ} {t : ℝ}
    (ha : ∀ k : Fin (n + 1), ContDiffAt ℝ (k : ℕ) (a k) t)
    (hy : ContDiffAt ℝ n y t) (hz : ContDiffAt ℝ n z t) :
    z t * nthOrderLinearOp n a y t - y t * nthOrderFormalAdjoint n a z t =
      deriv (lagrangeConcomitant n a y z) t :=
  (hasDerivAt_lagrangeConcomitant ha hy hz).deriv.symm

/-- **Green's integral identity** on `[t₁, t₂]`:
`∫ t in t₁..t₂, (z(t) L_n(y)(t) - y(t) L_n^*(z)(t)) = [y, z]_{t₂} - [y, z]_{t₁}`. -/
theorem green_identity {n : ℕ} {a : Fin (n + 1) → ℝ → ℝ} {y z : ℝ → ℝ} (t₁ t₂ : ℝ)
    (ha : ∀ t ∈ Set.uIcc t₁ t₂, ∀ k : Fin (n + 1), ContDiffAt ℝ (k : ℕ) (a k) t)
    (hy : ∀ t ∈ Set.uIcc t₁ t₂, ContDiffAt ℝ n y t)
    (hz : ∀ t ∈ Set.uIcc t₁ t₂, ContDiffAt ℝ n z t) :
    ∫ t in t₁..t₂, (z t * nthOrderLinearOp n a y t - y t * nthOrderFormalAdjoint n a z t) =
      lagrangeConcomitant n a y z t₂ - lagrangeConcomitant n a y z t₁ := by
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht ↦ hasDerivAt_lagrangeConcomitant (ha t ht) (hy t ht) (hz t ht))
    (ContinuousOn.intervalIntegrable fun t ht ↦ ContinuousAt.continuousWithinAt ?_)
  have hL : ContinuousAt (nthOrderLinearOp n a y) t := by
    rw [nthOrderLinearOp_def]
    exact continuousAt_sum_fin Finset.univ fun k _ ↦ (ha t ht k).continuousAt.mul
      (continuousAt_iteratedDeriv_of_contDiffAt
        ((hy t ht).of_le (by exact_mod_cast Nat.le_of_lt_succ k.isLt)) le_rfl)
  have hLs : ContinuousAt (nthOrderFormalAdjoint n a z) t := by
    rw [nthOrderFormalAdjoint_def]
    exact continuousAt_sum_fin Finset.univ fun k _ ↦ continuousAt_const.mul
      (continuousAt_iteratedDeriv_of_contDiffAt ((ha t ht k).mul ((hz t ht).of_le
        (by exact_mod_cast Nat.le_of_lt_succ k.isLt))) le_rfl)
  exact ((hz t ht).continuousAt.mul hL).sub ((hy t ht).continuousAt.mul hLs)

/-! ### 3. Adjoint Coefficient Expansion and Involution -/

/-- Explicit **`m`-th coefficient** `a_m^*` of the expanded formal adjoint operator `L_n^*`,
given by `a_m^*(t) = ∑ k ≥ m, (-1)^k C(k, m) a_k^{(k - m)}(t)`. -/
noncomputable def nthOrderAdjointCoeff (n : ℕ) (a : Fin (n + 1) → ℝ → ℝ)
    (m : Fin (n + 1)) (t : ℝ) : ℝ :=
  ∑ k : Fin (n + 1), if (m : ℕ) ≤ (k : ℕ) then
    (-1 : ℝ) ^ (k : ℕ) * (Nat.choose (k : ℕ) (m : ℕ) : ℝ) *
      iteratedDeriv ((k : ℕ) - (m : ℕ)) (a k) t else 0

theorem nthOrderAdjointCoeff_def (n : ℕ) (a : Fin (n + 1) → ℝ → ℝ) (m : Fin (n + 1)) :
    nthOrderAdjointCoeff n a m = fun t ↦ ∑ k : Fin (n + 1), if (m : ℕ) ≤ (k : ℕ) then
      (-1 : ℝ) ^ (k : ℕ) * (Nat.choose (k : ℕ) (m : ℕ) : ℝ) *
        iteratedDeriv ((k : ℕ) - (m : ℕ)) (a k) t else 0 := rfl

@[simp, grind =] theorem nthOrderAdjointCoeff_apply (n : ℕ) (a : Fin (n + 1) → ℝ → ℝ)
    (m : Fin (n + 1)) (t : ℝ) :
    nthOrderAdjointCoeff n a m t = ∑ k : Fin (n + 1), if (m : ℕ) ≤ (k : ℕ) then
      (-1 : ℝ) ^ (k : ℕ) * (Nat.choose (k : ℕ) (m : ℕ) : ℝ) *
        iteratedDeriv ((k : ℕ) - (m : ℕ)) (a k) t else 0 := rfl

/-- Leading adjoint coefficient at `m = Fin.last n`: `a_n^*(t) = (-1)^n a_n(t)`. -/
theorem nthOrderAdjointCoeff_last (n : ℕ) (a : Fin (n + 1) → ℝ → ℝ) (t : ℝ) :
    nthOrderAdjointCoeff n a (Fin.last n) t = (-1 : ℝ) ^ n * a (Fin.last n) t := by
  rw [nthOrderAdjointCoeff_apply, Finset.sum_eq_single (Fin.last n)]
  · simp
  · intro k _ hne; simp [Fin.val_last, show ¬ n ≤ (k : ℕ) from
      Nat.not_le_of_lt (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ k.isLt) (Fin.val_ne_of_ne hne))]
  · exact fun h ↦ absurd (Finset.mem_univ _) h

/-- **Expansion of the formal adjoint as a standard linear differential operator**:
`nthOrderFormalAdjoint n a z t = nthOrderLinearOp n (nthOrderAdjointCoeff n a) z t`. -/
theorem nthOrderFormalAdjoint_eq_nthOrderLinearOp_adjointCoeff {n : ℕ}
    {a : Fin (n + 1) → ℝ → ℝ} {z : ℝ → ℝ} {t : ℝ}
    (ha : ∀ k : Fin (n + 1), ContDiffAt ℝ (k : ℕ) (a k) t) (hz : ContDiffAt ℝ n z t) :
    nthOrderFormalAdjoint n a z t = nthOrderLinearOp n (nthOrderAdjointCoeff n a) z t := by
  simp only [nthOrderFormalAdjoint_apply, nthOrderLinearOp_apply, nthOrderAdjointCoeff_apply]
  have hleib : ∀ k : Fin (n + 1), (-1 : ℝ) ^ (k : ℕ) *
      iteratedDeriv (k : ℕ) (fun s ↦ a k s * z s) t = ∑ m : Fin (n + 1),
        (if (m : ℕ) ≤ (k : ℕ) then (-1 : ℝ) ^ (k : ℕ) * (Nat.choose (k : ℕ) (m : ℕ) : ℝ) *
          iteratedDeriv ((k : ℕ) - (m : ℕ)) (a k) t else 0) * iteratedDeriv (m : ℕ) z t :=
    fun k ↦ by
      have hm := iteratedDeriv_mul (ha k) (hz.of_le (by exact_mod_cast Nat.le_of_lt_succ k.isLt))
      change iteratedDeriv (k : ℕ) (fun s ↦ a k s * z s) t = _ at hm
      rw [hm, Finset.mul_sum, ← Finset.sum_range_reflect,
        sum_range_succ_eq_sum_fin (Nat.le_of_lt_succ k.isLt)]
      refine Finset.sum_congr rfl fun m _ ↦ ?_; split_ifs with hmk
      · have h1 : (k : ℕ) + 1 - 1 - (m : ℕ) = (k : ℕ) - (m : ℕ) := by omega
        rw [h1, Nat.sub_sub_self hmk, Nat.choose_symm hmk]; ring
      · ring
  simp_rw [hleib]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun m _ ↦ (Finset.sum_mul ..).symm

/-- Each adjoint coefficient `nthOrderAdjointCoeff n a k` is `C^k` at `t` when `a_j` is `C^j`. -/
theorem contDiffAt_nthOrderAdjointCoeff {n : ℕ} {a : Fin (n + 1) → ℝ → ℝ} {t : ℝ}
    (ha : ∀ j : Fin (n + 1), ContDiffAt ℝ (j : ℕ) (a j) t) (k : Fin (n + 1)) :
    ContDiffAt ℝ (k : ℕ) (nthOrderAdjointCoeff n a k) t := by
  rw [nthOrderAdjointCoeff_def]; refine ContDiffAt.sum fun j _ ↦ ?_
  by_cases hkj : (k : ℕ) ≤ (j : ℕ)
  · simp only [hkj, ↓reduceIte]
    have hder := contDiffAt_iteratedDeriv_le (ha j) (Nat.sub_le (j : ℕ) (k : ℕ))
    rw [Nat.sub_sub_self hkj] at hder; exact contDiffAt_const.mul hder
  · simp only [hkj, ↓reduceIte]; exact contDiffAt_const

private lemma alternating_choose_sum_fin {n : ℕ} (j m : Fin (n + 1)) :
    (∑ k : Fin (n + 1), if (m : ℕ) ≤ (k : ℕ) ∧ (k : ℕ) ≤ (j : ℕ) then
      (-1 : ℝ) ^ ((j : ℕ) + (k : ℕ)) *
        (((j : ℕ).choose (k : ℕ) * (k : ℕ).choose (m : ℕ)) : ℝ) else 0) =
      if j = m then 1 else 0 := by
  by_cases hmj : (m : ℕ) ≤ (j : ℕ)
  · rw [Fin.sum_univ_eq_sum_range (fun k ↦ if (m : ℕ) ≤ k ∧ k ≤ (j : ℕ) then
        (-1 : ℝ) ^ ((j : ℕ) + k) * (((j : ℕ).choose k * k.choose (m : ℕ)) : ℝ) else 0) (n + 1),
      ← Finset.sum_filter]
    have hbij : (Finset.range (n + 1)).filter (fun k ↦ (m : ℕ) ≤ k ∧ k ≤ (j : ℕ)) =
        (Finset.range ((j : ℕ) - (m : ℕ) + 1)).image ((m : ℕ) + ·) := by
      ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
      exact ⟨fun ⟨_, h1, h2⟩ ↦ ⟨k - (m : ℕ), by omega, by omega⟩,
        fun ⟨r, hr, hkr⟩ ↦ by subst hkr; have hjlt := j.isLt; omega⟩
    rw [hbij, Finset.sum_image (fun a _ b _ hab ↦ by omega)]
    have hterm : ∀ r ∈ Finset.range ((j : ℕ) - (m : ℕ) + 1), (-1 : ℝ) ^ ((j : ℕ) + ((m : ℕ) + r)) *
        (((j : ℕ).choose ((m : ℕ) + r) * ((m : ℕ) + r).choose (m : ℕ)) : ℝ) =
        (-1 : ℝ) ^ ((j : ℕ) + (m : ℕ)) * ((j : ℕ).choose (m : ℕ) : ℝ) *
          ((-1 : ℝ) ^ r * (((j : ℕ) - (m : ℕ)).choose r : ℝ)) := fun r _ ↦ by
      have hch := Nat.choose_mul (n := (j : ℕ)) (k := (m : ℕ) + r)
        (s := (m : ℕ)) (Nat.le_add_right _ _)
      rw [Nat.add_sub_cancel_left] at hch
      rw [show (((j : ℕ).choose ((m : ℕ) + r) * ((m : ℕ) + r).choose (m : ℕ)) : ℝ) =
          ((j : ℕ).choose (m : ℕ) : ℝ) * (((j : ℕ) - (m : ℕ)).choose r : ℝ) from by
        exact_mod_cast hch, pow_add]; ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    have halt : (∑ r ∈ Finset.range ((j : ℕ) - (m : ℕ) + 1), (-1 : ℝ) ^ r *
        (((j : ℕ) - (m : ℕ)).choose r : ℝ)) = if (j : ℕ) - (m : ℕ) = 0 then 1 else 0 := by
      have h := congrArg (Int.cast (R := ℝ))
        (Int.alternating_sum_range_choose (n := (j : ℕ) - (m : ℕ)))
      push_cast at h
      simpa only [apply_ite (Int.cast (R := ℝ)), Int.cast_one, Int.cast_zero] using h
    rw [halt]; by_cases hjm : j = m
    · subst hjm
      simp [show (-1 : ℝ) ^ ((j : ℕ) + (j : ℕ)) = 1 from by rw [← two_mul, pow_mul]; norm_num]
    · simp [show (j : ℕ) - (m : ℕ) ≠ 0 from fun h0 ↦ hjm (Fin.ext (by omega)), hjm]
  · have hne : j ≠ m := fun h ↦ hmj (by simp [h])
    simp only [hne, ↓reduceIte]
    exact Finset.sum_eq_zero fun k _ ↦ ite_eq_right_iff.mpr fun h ↦ by omega

/-- **Involution of formal adjoint coefficients**: if each `a_j` is `C^j` at `t`, then taking
adjoint coefficients twice recovers `a_m(t)`. -/
theorem nthOrderAdjointCoeff_invol {n : ℕ} {a : Fin (n + 1) → ℝ → ℝ} {t : ℝ}
    (ha : ∀ j : Fin (n + 1), ContDiffAt ℝ (j : ℕ) (a j) t) (m : Fin (n + 1)) :
    nthOrderAdjointCoeff n (nthOrderAdjointCoeff n a) m t = a m t := by
  rw [nthOrderAdjointCoeff_apply]
  have hexpand : ∀ k : Fin (n + 1), (m : ℕ) ≤ (k : ℕ) →
      iteratedDeriv ((k : ℕ) - (m : ℕ)) (nthOrderAdjointCoeff n a k) t =
        ∑ j : Fin (n + 1), if (k : ℕ) ≤ (j : ℕ) then (-1 : ℝ) ^ (j : ℕ) *
          (Nat.choose (j : ℕ) (k : ℕ) : ℝ) * iteratedDeriv ((j : ℕ) - (m : ℕ)) (a j) t else 0 :=
    fun k hmk ↦ by
      rw [nthOrderAdjointCoeff_def, iteratedDeriv_fun_sum]
      · refine Finset.sum_congr rfl fun j _ ↦ ?_; split_ifs with hkj
        · rw [iteratedDeriv_const_mul_field, ← iteratedDeriv_add_nat,
            show (k : ℕ) - (m : ℕ) + ((j : ℕ) - (k : ℕ)) = (j : ℕ) - (m : ℕ) by omega]
        · simp
      · intro j _; split_ifs with hkj
        · have hder := contDiffAt_iteratedDeriv_le (ha j) (Nat.sub_le (j : ℕ) (k : ℕ))
          rw [Nat.sub_sub_self hkj] at hder
          exact contDiffAt_const.mul (hder.of_le (by exact_mod_cast (Nat.sub_le (k : ℕ) (m : ℕ))))
        · exact contDiffAt_const
  have hstep : ∀ k : Fin (n + 1), (if (m : ℕ) ≤ (k : ℕ) then
      (-1 : ℝ) ^ (k : ℕ) * (Nat.choose (k : ℕ) (m : ℕ) : ℝ) *
        iteratedDeriv ((k : ℕ) - (m : ℕ)) (nthOrderAdjointCoeff n a k) t else 0) =
      ∑ j : Fin (n + 1), (if (m : ℕ) ≤ (k : ℕ) ∧ (k : ℕ) ≤ (j : ℕ) then
        (-1 : ℝ) ^ ((j : ℕ) + (k : ℕ)) *
          (((j : ℕ).choose (k : ℕ) * (k : ℕ).choose (m : ℕ)) : ℝ) else 0) *
        iteratedDeriv ((j : ℕ) - (m : ℕ)) (a j) t := fun k ↦ by
    by_cases hmk : (m : ℕ) ≤ (k : ℕ)
    · simp only [hmk, ↓reduceIte, hexpand k hmk, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_; by_cases hkj : (k : ℕ) ≤ (j : ℕ)
      · simp only [hkj, and_self, ↓reduceIte, pow_add]; ring
      · simp [hkj]
    · simp only [hmk, ↓reduceIte, false_and, zero_mul, Finset.sum_const_zero]
  simp_rw [hstep]; rw [Finset.sum_comm]
  have houter : ∀ j : Fin (n + 1), (∑ k : Fin (n + 1),
      (if (m : ℕ) ≤ (k : ℕ) ∧ (k : ℕ) ≤ (j : ℕ) then (-1 : ℝ) ^ ((j : ℕ) + (k : ℕ)) *
        (((j : ℕ).choose (k : ℕ) * (k : ℕ).choose (m : ℕ)) : ℝ) else 0) *
      iteratedDeriv ((j : ℕ) - (m : ℕ)) (a j) t) = if j = m then a m t else 0 := fun j ↦ by
    rw [← Finset.sum_mul, alternating_choose_sum_fin j m]; split_ifs with hjm <;> simp_all
  simp_rw [houter]; simp

/-- **Operator involution `(L_n^*)^* = L_n`**: if each `a_k` is `C^k` at `t` and `y` is `C^n`
at `t`, then `nthOrderFormalAdjoint n (nthOrderAdjointCoeff n a) y t = nthOrderLinearOp n a y t`.
-/
theorem nthOrderFormalAdjoint_invol {n : ℕ} {a : Fin (n + 1) → ℝ → ℝ} {y : ℝ → ℝ} {t : ℝ}
    (ha : ∀ k : Fin (n + 1), ContDiffAt ℝ (k : ℕ) (a k) t) (hy : ContDiffAt ℝ n y t) :
    nthOrderFormalAdjoint n (nthOrderAdjointCoeff n a) y t = nthOrderLinearOp n a y t := by
  rw [nthOrderFormalAdjoint_eq_nthOrderLinearOp_adjointCoeff
    (fun k ↦ contDiffAt_nthOrderAdjointCoeff ha k) hy]
  exact Finset.sum_congr rfl fun m _ ↦ by rw [nthOrderAdjointCoeff_invol ha m]

/-! ### 4. Formally Self-Adjoint Linear Differential Operators -/

/-- `L_n` with coefficients `a` is **formally self-adjoint on `S ⊆ ℝ`** if each `a_k` is `C^k`
at every `t ∈ S` and `L_n^*(z)(t) = L_n(z)(t)` at every `t ∈ S` for all `z` that are `C^n` at `t`.
-/
def IsSelfAdjointLinearOpOn (n : ℕ) (a : Fin (n + 1) → ℝ → ℝ) (S : Set ℝ) : Prop :=
  (∀ k : Fin (n + 1), ∀ t ∈ S, ContDiffAt ℝ (k : ℕ) (a k) t) ∧
    ∀ z : ℝ → ℝ, ∀ t ∈ S, ContDiffAt ℝ n z t →
      nthOrderFormalAdjoint n a z t = nthOrderLinearOp n a z t

theorem isSelfAdjointLinearOpOn_def (n : ℕ) (a : Fin (n + 1) → ℝ → ℝ) (S : Set ℝ) :
    IsSelfAdjointLinearOpOn n a S = ((∀ k : Fin (n + 1), ∀ t ∈ S, ContDiffAt ℝ (k : ℕ) (a k) t) ∧
      ∀ z : ℝ → ℝ, ∀ t ∈ S, ContDiffAt ℝ n z t →
        nthOrderFormalAdjoint n a z t = nthOrderLinearOp n a z t) := rfl

@[simp, grind =] theorem isSelfAdjointLinearOpOn_iff (n : ℕ) (a : Fin (n + 1) → ℝ → ℝ)
    (S : Set ℝ) : IsSelfAdjointLinearOpOn n a S ↔
      (∀ k : Fin (n + 1), ∀ t ∈ S, ContDiffAt ℝ (k : ℕ) (a k) t) ∧
        ∀ z : ℝ → ℝ, ∀ t ∈ S, ContDiffAt ℝ n z t →
          nthOrderFormalAdjoint n a z t = nthOrderLinearOp n a z t := Iff.rfl

/-- Restrict formal self-adjointness from `S` to `T ⊆ S`. -/
theorem IsSelfAdjointLinearOpOn.mono {n : ℕ} {a : Fin (n + 1) → ℝ → ℝ} {S T : Set ℝ}
    (h : IsSelfAdjointLinearOpOn n a S) (hTS : T ⊆ S) : IsSelfAdjointLinearOpOn n a T :=
  ⟨fun k t ht ↦ h.1 k t (hTS ht), fun z t ht hz ↦ h.2 z t (hTS ht) hz⟩

/-- Global formal self-adjointness on `ℝ` of `L_n` with coefficients `a`. -/
def IsSelfAdjointLinearOp (n : ℕ) (a : Fin (n + 1) → ℝ → ℝ) : Prop :=
  IsSelfAdjointLinearOpOn n a Set.univ

theorem isSelfAdjointLinearOp_def (n : ℕ) (a : Fin (n + 1) → ℝ → ℝ) :
    IsSelfAdjointLinearOp n a = IsSelfAdjointLinearOpOn n a Set.univ := rfl

/-- Global formal self-adjointness coincides with `IsSelfAdjointLinearOpOn n a Set.univ`. -/
theorem isSelfAdjointLinearOp_iff_on_univ (n : ℕ) (a : Fin (n + 1) → ℝ → ℝ) :
    IsSelfAdjointLinearOp n a ↔ IsSelfAdjointLinearOpOn n a Set.univ := Iff.rfl

@[simp, grind =] theorem isSelfAdjointLinearOp_iff (n : ℕ) (a : Fin (n + 1) → ℝ → ℝ) :
    IsSelfAdjointLinearOp n a ↔ (∀ k : Fin (n + 1), ContDiff ℝ (k : ℕ) (a k)) ∧
      ∀ z : ℝ → ℝ, ∀ t : ℝ, ContDiffAt ℝ n z t →
        nthOrderFormalAdjoint n a z t = nthOrderLinearOp n a z t := by
  simp [isSelfAdjointLinearOp_iff_on_univ, contDiff_iff_contDiffAt]

/-- Restrict global formal self-adjointness to any subset `S ⊆ ℝ`. -/
theorem IsSelfAdjointLinearOp.on {n : ℕ} {a : Fin (n + 1) → ℝ → ℝ}
    (h : IsSelfAdjointLinearOp n a) (S : Set ℝ) : IsSelfAdjointLinearOpOn n a S :=
  ((isSelfAdjointLinearOp_iff_on_univ n a).mp h).mono (Set.subset_univ S)

/-- **Coefficient characterization of formal self-adjointness on `S`**:
`L_n` is formally self-adjoint on `S` iff each `a_k` is `C^k` on `S` and `a_m^* = a_m` on `S`. -/
theorem isSelfAdjointLinearOpOn_iff_coeff {n : ℕ} {a : Fin (n + 1) → ℝ → ℝ} {S : Set ℝ} :
    IsSelfAdjointLinearOpOn n a S ↔
      (∀ k : Fin (n + 1), ∀ t ∈ S, ContDiffAt ℝ (k : ℕ) (a k) t) ∧
        ∀ m : Fin (n + 1), ∀ t ∈ S, nthOrderAdjointCoeff n a m t = a m t := by
  constructor
  · rintro ⟨ha, heq⟩; refine ⟨ha, fun m t ht ↦ ?_⟩
    let z : ℝ → ℝ := fun s ↦ (s - t) ^ (m : ℕ) / ((m : ℕ).factorial : ℝ)
    have hz : ContDiffAt ℝ n z t :=
      (((contDiff_id.sub contDiff_const).pow (m : ℕ)).div_const _).contDiffAt
    have htest : ∀ j : Fin (n + 1), iteratedDeriv (j : ℕ) z t = if j = m then 1 else 0 := fun j ↦ by
      have hd := congrFun (iteratedDeriv_comp_sub_const (j : ℕ) (fun w : ℝ ↦ w ^ (m : ℕ)) t) t
      rw [sub_self, iteratedDeriv_fun_pow_zero] at hd
      simp only [z, iteratedDeriv_div_const, hd]; by_cases hjm : j = m
      · subst hjm; simp [div_self (by positivity : ((j : ℕ).factorial : ℝ) ≠ 0)]
      · simp [show (j : ℕ) ≠ (m : ℕ) from fun h ↦ hjm (Fin.ext h), hjm]
    have heq' := heq z t ht hz
    rw [nthOrderFormalAdjoint_eq_nthOrderLinearOp_adjointCoeff (fun k ↦ ha k t ht) hz] at heq'
    simpa only [nthOrderLinearOp_apply, htest, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte] using heq'
  · rintro ⟨ha, hcoeff⟩; refine ⟨ha, fun z t ht hz ↦ ?_⟩
    rw [nthOrderFormalAdjoint_eq_nthOrderLinearOp_adjointCoeff (fun k ↦ ha k t ht) hz]
    exact Finset.sum_congr rfl fun m _ ↦ by rw [hcoeff m t ht]

/-- **Global coefficient characterization of formal self-adjointness on `ℝ`**. -/
theorem isSelfAdjointLinearOp_iff_coeff {n : ℕ} {a : Fin (n + 1) → ℝ → ℝ} :
    IsSelfAdjointLinearOp n a ↔
      (∀ k : Fin (n + 1), ContDiff ℝ (k : ℕ) (a k)) ∧
        ∀ m : Fin (n + 1), ∀ t : ℝ, nthOrderAdjointCoeff n a m t = a m t := by
  rw [isSelfAdjointLinearOp_iff_on_univ, isSelfAdjointLinearOpOn_iff_coeff]
  simp [contDiff_iff_contDiffAt]

/-- Symmetric **Lagrange identity** for formally self-adjoint operators:
`z(t) L_n(y)(t) - y(t) L_n(z)(t) = d/dt [y, z]_t`. -/
theorem IsSelfAdjointLinearOpOn.lagrange_identity {n : ℕ} {a : Fin (n + 1) → ℝ → ℝ}
    {S : Set ℝ} (h : IsSelfAdjointLinearOpOn n a S) {y z : ℝ → ℝ} {t : ℝ} (ht : t ∈ S)
    (hy : ContDiffAt ℝ n y t) (hz : ContDiffAt ℝ n z t) :
    z t * nthOrderLinearOp n a y t - y t * nthOrderLinearOp n a z t =
      deriv (lagrangeConcomitant n a y z) t := by
  rw [← h.2 z t ht hz]; exact ODE.lagrange_identity (fun k ↦ h.1 k t ht) hy hz

/-- Symmetric **Green's integral identity** for formally self-adjoint operators on `[t₁, t₂] ⊆ S`.
-/
theorem IsSelfAdjointLinearOpOn.green_identity {n : ℕ} {a : Fin (n + 1) → ℝ → ℝ}
    {S : Set ℝ} (h : IsSelfAdjointLinearOpOn n a S) {y z : ℝ → ℝ} {t₁ t₂ : ℝ}
    (ht : Set.uIcc t₁ t₂ ⊆ S) (hy : ∀ t ∈ Set.uIcc t₁ t₂, ContDiffAt ℝ n y t)
    (hz : ∀ t ∈ Set.uIcc t₁ t₂, ContDiffAt ℝ n z t) :
    ∫ t in t₁..t₂, (z t * nthOrderLinearOp n a y t - y t * nthOrderLinearOp n a z t) =
      lagrangeConcomitant n a y z t₂ - lagrangeConcomitant n a y z t₁ := by
  have hcongr : Set.EqOn
      (fun t ↦ z t * nthOrderLinearOp n a y t - y t * nthOrderLinearOp n a z t)
      (fun t ↦ z t * nthOrderLinearOp n a y t - y t * nthOrderFormalAdjoint n a z t)
      (Set.uIcc t₁ t₂) := fun t ht' ↦ by dsimp only; rw [h.2 z t (ht ht') (hz t ht')]
  rw [intervalIntegral.integral_congr hcongr]
  exact ODE.green_identity t₁ t₂ (fun t ht' k ↦ h.1 k t (ht ht')) hy hz

/-! #### Second-Order Operators and Sturm–Liouville Integrating Factor -/

private lemma adjointCoeff_two_zero (f₀ f₁ f₂ : ℝ → ℝ) (t : ℝ) :
    nthOrderAdjointCoeff 2 ![f₀, f₁, f₂] 0 t = f₀ t - deriv f₁ t + iteratedDeriv 2 f₂ t := by
  rw [nthOrderAdjointCoeff_apply, Fin.sum_univ_three]
  simp [iteratedDeriv_zero, iteratedDeriv_one]; ring

private lemma adjointCoeff_two_one (f₀ f₁ f₂ : ℝ → ℝ) (t : ℝ) :
    nthOrderAdjointCoeff 2 ![f₀, f₁, f₂] 1 t = -f₁ t + 2 * deriv f₂ t := by
  rw [nthOrderAdjointCoeff_apply, Fin.sum_univ_three]; simp [iteratedDeriv_zero, iteratedDeriv_one]

/-- **Exact characterization of formally self-adjoint second-order linear operators on open `S`**:
`L_2(y) = f₂ y'' + f₁ y' + f₀ y` is formally self-adjoint on open `S` iff `f₀` is `C⁰`, `f₁` is
`C¹`, `f₂` is `C²` on `S`, and `f₁ = f₂'` on `S`. -/
theorem secondOrder_isSelfAdjointOn_iff {f₂ f₁ f₀ : ℝ → ℝ} {S : Set ℝ} (hs : IsOpen S) :
    IsSelfAdjointLinearOpOn 2 ![f₀, f₁, f₂] S ↔
      ContDiffOn ℝ 0 f₀ S ∧ ContDiffOn ℝ 1 f₁ S ∧ ContDiffOn ℝ 2 f₂ S ∧
        ∀ t ∈ S, f₁ t = deriv f₂ t := by
  rw [isSelfAdjointLinearOpOn_iff_coeff]
  have hreg : (∀ k : Fin 3, ∀ t ∈ S, ContDiffAt ℝ (k : ℕ) (![f₀, f₁, f₂] k) t) ↔
      ContDiffOn ℝ 0 f₀ S ∧ ContDiffOn ℝ 1 f₁ S ∧ ContDiffOn ℝ 2 f₂ S := by
    rw [forall_fin_three]; simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, hs.contDiffOn_iff]; norm_cast
  rw [hreg]; constructor
  · rintro ⟨⟨hf₀, hf₁, hf₂⟩, hcoeff⟩; refine ⟨hf₀, hf₁, hf₂, fun t ht ↦ ?_⟩
    have h1 := hcoeff 1 t ht; rw [adjointCoeff_two_one] at h1; simp at h1; linarith
  · rintro ⟨hf₀, hf₁, hf₂, heq⟩; refine ⟨⟨hf₀, hf₁, hf₂⟩, fun m t ht ↦ ?_⟩
    have hev : f₁ =ᶠ[𝓝 t] deriv f₂ := eventually_of_mem (hs.mem_nhds ht) heq
    have hd1 : deriv f₁ t = iteratedDeriv 2 f₂ t := by
      rw [hev.deriv_eq, iteratedDeriv_succ, iteratedDeriv_one]
    fin_cases m
    · change nthOrderAdjointCoeff 2 ![f₀, f₁, f₂] 0 t = f₀ t; rw [adjointCoeff_two_zero]; linarith
    · change nthOrderAdjointCoeff 2 ![f₀, f₁, f₂] 1 t = f₁ t
      rw [adjointCoeff_two_one]; linarith [heq t ht]
    · change nthOrderAdjointCoeff 2 ![f₀, f₁, f₂] (Fin.last 2) t = f₂ t
      rw [nthOrderAdjointCoeff_last]; simp

/-- **Global characterization of formally self-adjoint second-order linear operators on `ℝ`**. -/
theorem secondOrder_isSelfAdjoint_iff {f₂ f₁ f₀ : ℝ → ℝ} :
    IsSelfAdjointLinearOp 2 ![f₀, f₁, f₂] ↔
      ContDiff ℝ 0 f₀ ∧ ContDiff ℝ 1 f₁ ∧ ContDiff ℝ 2 f₂ ∧ ∀ t : ℝ, f₁ t = deriv f₂ t := by
  rw [isSelfAdjointLinearOp_iff_on_univ, secondOrder_isSelfAdjointOn_iff isOpen_univ]
  simp only [contDiffOn_univ, Set.mem_univ, forall_true_left]

/-- Equivalence between `secondOrderLinearOp f₂ (deriv f₂) f₀ y t` and the Sturm–Liouville
divergence expression `(f₂ y')'(t) + f₀(t) y(t)`. -/
theorem secondOrderLinearOp_sturmLiouville_eq {f₂ f₀ y : ℝ → ℝ} {t : ℝ}
    (hf₂ : ContDiffAt ℝ 1 f₂ t) (hy : ContDiffAt ℝ 2 y t) :
    secondOrderLinearOp f₂ (deriv f₂) f₀ y t =
      deriv (fun s ↦ f₂ s * deriv y s) t + f₀ t * y t := by
  have hd_dy : HasDerivAt (deriv y) (iteratedDeriv 2 y t) t := by
    simpa only [iteratedDeriv_one] using
      hasDerivAt_iteratedDeriv_of_contDiffAt hy (by decide : 1 < 2)
  rw [(hf₂.differentiableAt_one.hasDerivAt.fun_mul hd_dy).deriv, secondOrderLinearOp_apply]; ring

/-- Pointwise rescaling identity for `secondOrderLinearOp` by a multiplier `μ`. -/
theorem fun_mul_secondOrderLinearOp (μ f₂ f₁ f₀ y : ℝ → ℝ) (t : ℝ) :
    μ t * secondOrderLinearOp f₂ f₁ f₀ y t = secondOrderLinearOp (fun s ↦ μ s * f₂ s)
      (fun s ↦ μ s * f₁ s) (fun s ↦ μ s * f₀ s) y t := by
  simp only [secondOrderLinearOp_apply]; ring

/-- **Sturm–Liouville integrating factor on an open order-connected domain `S`**:
for `μ(t) = exp (∫ s in x₀..t, α₁(s))` with `x₀ ∈ S`, multiplying `y'' + α₁ y' + α₀ y` by `μ`
produces a formally self-adjoint second-order operator on `S` whenever `α₁` is `C¹` and `α₀` is
continuous on `S`. -/
theorem exp_integral_mul_secondOrderLinearOpOn {α₁ α₀ : ℝ → ℝ} {S : Set ℝ}
    (hs : IsOpen S) (hconn : S.OrdConnected) {x₀ : ℝ} (hx₀ : x₀ ∈ S)
    (hα₁ : ContDiffOn ℝ 1 α₁ S) (hα₀ : ContinuousOn α₀ S) :
    let μ : ℝ → ℝ := fun t ↦ Real.exp (∫ s in x₀..t, α₁ s)
    IsSelfAdjointLinearOpOn 2 ![fun t ↦ μ t * α₀ t, fun t ↦ μ t * α₁ t, μ] S := by
  intro μ; let F : ℝ → ℝ := fun t ↦ ∫ s in x₀..t, α₁ s
  have hF_deriv : ∀ t ∈ S, HasDerivAt F (α₁ t) t := fun t ht ↦ by
    have hsm := hα₁.continuousOn.stronglyMeasurableAtFilter_nhdsWithin
      (μ := MeasureTheory.volume) hs.measurableSet t
    rw [hs.nhdsWithin_eq ht] at hsm
    exact intervalIntegral.integral_hasDerivAt_right
      ((hα₁.continuousOn.mono (hconn.uIcc_subset hx₀ ht)).intervalIntegrable)
      hsm (hα₁.continuousOn.continuousAt (hs.mem_nhds ht))
  have hF_C2 : ContDiffOn ℝ 2 F S := by
    rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen hs]
    exact ⟨fun t ht ↦ (hF_deriv t ht).differentiableAt.differentiableWithinAt, by simp,
      hα₁.congr fun t ht ↦ (hF_deriv t ht).deriv⟩
  refine (secondOrder_isSelfAdjointOn_iff hs).mpr ⟨contDiffOn_zero.mpr (hF_C2.exp.continuousOn.mul
    hα₀), (hF_C2.exp.of_le (by norm_num)).mul hα₁, hF_C2.exp, fun t ht ↦ ?_⟩
  simpa [μ, F, mul_comm] using (hF_deriv t ht).exp.deriv.symm

/-- **Global Sturm–Liouville integrating factor on `ℝ`**:
for `μ(t) = exp (∫ s in x₀..t, α₁(s))`, multiplying `y'' + α₁ y' + α₀ y` by `μ` yields a
globally formally self-adjoint second-order operator on `ℝ`. -/
theorem exp_integral_mul_secondOrderLinearOp {α₁ α₀ : ℝ → ℝ} (x₀ : ℝ)
    (hα₁ : ContDiff ℝ 1 α₁) (hα₀ : Continuous α₀) :
    let μ : ℝ → ℝ := fun t ↦ Real.exp (∫ s in x₀..t, α₁ s)
    IsSelfAdjointLinearOp 2 ![fun t ↦ μ t * α₀ t, fun t ↦ μ t * α₁ t, μ] := by
  rw [isSelfAdjointLinearOp_iff_on_univ]
  exact exp_integral_mul_secondOrderLinearOpOn isOpen_univ ordConnected_univ (Set.mem_univ x₀)
    hα₁.contDiffOn hα₀.continuousOn

/-! #### Fourth-Order Operators -/

private lemma adjointCoeff_four_zero (a₀ a₁ a₂ a₃ a₄ : ℝ → ℝ) (t : ℝ) :
    nthOrderAdjointCoeff 4 ![a₀, a₁, a₂, a₃, a₄] 0 t =
      a₀ t - deriv a₁ t + iteratedDeriv 2 a₂ t - iteratedDeriv 3 a₃ t + iteratedDeriv 4 a₄ t := by
  rw [nthOrderAdjointCoeff_apply, Fin.sum_univ_five]
  simp [iteratedDeriv_zero, iteratedDeriv_one]; ring

private lemma adjointCoeff_four_one (a₀ a₁ a₂ a₃ a₄ : ℝ → ℝ) (t : ℝ) :
    nthOrderAdjointCoeff 4 ![a₀, a₁, a₂, a₃, a₄] 1 t =
      -a₁ t + 2 * deriv a₂ t - 3 * iteratedDeriv 2 a₃ t + 4 * iteratedDeriv 3 a₄ t := by
  rw [nthOrderAdjointCoeff_apply, Fin.sum_univ_five]
  simp [iteratedDeriv_zero, iteratedDeriv_one]; ring

private lemma adjointCoeff_four_two (a₀ a₁ a₂ a₃ a₄ : ℝ → ℝ) (t : ℝ) :
    nthOrderAdjointCoeff 4 ![a₀, a₁, a₂, a₃, a₄] 2 t =
      a₂ t - 3 * deriv a₃ t + 6 * iteratedDeriv 2 a₄ t := by
  rw [nthOrderAdjointCoeff_apply, Fin.sum_univ_five]
  simp [iteratedDeriv_zero, iteratedDeriv_one, Nat.choose_succ_succ]; ring

private lemma adjointCoeff_four_three (a₀ a₁ a₂ a₃ a₄ : ℝ → ℝ) (t : ℝ) :
    nthOrderAdjointCoeff 4 ![a₀, a₁, a₂, a₃, a₄] 3 t = -a₃ t + 4 * deriv a₄ t := by
  rw [nthOrderAdjointCoeff_apply, Fin.sum_univ_five]
  simp [iteratedDeriv_zero, iteratedDeriv_one]; ring

/-- **Exact characterization of formally self-adjoint fourth-order linear operators on open `S`**:
`L_4(y) = a₄ y'''' + a₃ y''' + a₂ y'' + a₁ y' + a₀ y` is formally self-adjoint on open `S` iff
each `a_k` is `C^k` on `S` and `a₃ = 2 a₄'`, `a₁ = a₂' - a₄'''` on `S`. -/
theorem fourthOrder_isSelfAdjointOn_iff {a₄ a₃ a₂ a₁ a₀ : ℝ → ℝ} {S : Set ℝ} (hs : IsOpen S) :
    IsSelfAdjointLinearOpOn 4 ![a₀, a₁, a₂, a₃, a₄] S ↔
      ContDiffOn ℝ 0 a₀ S ∧ ContDiffOn ℝ 1 a₁ S ∧ ContDiffOn ℝ 2 a₂ S ∧
        ContDiffOn ℝ 3 a₃ S ∧ ContDiffOn ℝ 4 a₄ S ∧
        ∀ t ∈ S, a₃ t = 2 * deriv a₄ t ∧ a₁ t = deriv a₂ t - iteratedDeriv 3 a₄ t := by
  rw [isSelfAdjointLinearOpOn_iff_coeff]
  have hreg : (∀ k : Fin 5, ∀ t ∈ S, ContDiffAt ℝ (k : ℕ) (![a₀, a₁, a₂, a₃, a₄] k) t) ↔
      ContDiffOn ℝ 0 a₀ S ∧ ContDiffOn ℝ 1 a₁ S ∧ ContDiffOn ℝ 2 a₂ S ∧
        ContDiffOn ℝ 3 a₃ S ∧ ContDiffOn ℝ 4 a₄ S := by
    rw [forall_fin_five]; simp [hs.contDiffOn_iff]
  rw [hreg]; constructor
  · rintro ⟨⟨ha₀, ha₁, ha₂, ha₃, ha₄⟩, hcoeff⟩
    refine ⟨ha₀, ha₁, ha₂, ha₃, ha₄, fun t ht ↦ ?_⟩
    have h3s : ∀ s ∈ S, a₃ s = 2 * deriv a₄ s := fun s hs' ↦ by
      have hs3 := hcoeff 3 s hs'; rw [adjointCoeff_four_three] at hs3; simp at hs3; linarith
    have hev3 : a₃ =ᶠ[𝓝 t] fun s ↦ 2 * deriv a₄ s := eventually_of_mem (hs.mem_nhds ht) h3s
    have hd2_a3 : iteratedDeriv 2 a₃ t = 2 * iteratedDeriv 3 a₄ t := by
      rw [hev3.iteratedDeriv_eq 2, iteratedDeriv_const_mul_field, ← iteratedDeriv_succ']
    have h1 := hcoeff 1 t ht; rw [adjointCoeff_four_one] at h1; simp at h1
    exact ⟨h3s t ht, by linarith⟩
  · rintro ⟨ha₀, ha₁, ha₂, ha₃, ha₄, heq⟩
    refine ⟨⟨ha₀, ha₁, ha₂, ha₃, ha₄⟩, fun m t ht ↦ ?_⟩
    have hev3 : a₃ =ᶠ[𝓝 t] fun s ↦ 2 * deriv a₄ s :=
      eventually_of_mem (hs.mem_nhds ht) fun s hs' ↦ (heq s hs').1
    have hev1 : a₁ =ᶠ[𝓝 t] fun s ↦ deriv a₂ s - iteratedDeriv 3 a₄ s :=
      eventually_of_mem (hs.mem_nhds ht) fun s hs' ↦ (heq s hs').2
    have hdk : ∀ d, iteratedDeriv d a₃ t = 2 * iteratedDeriv (d + 1) a₄ t := fun d ↦ by
      rw [hev3.iteratedDeriv_eq d, iteratedDeriv_const_mul_field, ← iteratedDeriv_succ']
    have hda3 : deriv a₃ t = 2 * iteratedDeriv 2 a₄ t := by simpa [iteratedDeriv_one] using hdk 1
    have hd2a3 := hdk 2; have hd3a3 := hdk 3
    have hda1 : deriv a₁ t = iteratedDeriv 2 a₂ t - iteratedDeriv 4 a₄ t := by
      have hd_a2 : HasDerivAt (deriv a₂) (iteratedDeriv 2 a₂ t) t := by
        simpa [iteratedDeriv_one] using hasDerivAt_iteratedDeriv_of_contDiffAt
          (ha₂.contDiffAt (hs.mem_nhds ht)) (by decide : 1 < 2)
      rw [hev1.deriv_eq, (hd_a2.fun_sub (hasDerivAt_iteratedDeriv_of_contDiffAt
        (ha₄.contDiffAt (hs.mem_nhds ht)) (by decide : 3 < 4))).deriv]
    fin_cases m
    · change nthOrderAdjointCoeff 4 ![a₀, a₁, a₂, a₃, a₄] 0 t = a₀ t
      rw [adjointCoeff_four_zero]; linarith
    · change nthOrderAdjointCoeff 4 ![a₀, a₁, a₂, a₃, a₄] 1 t = a₁ t
      rw [adjointCoeff_four_one]; linarith [(heq t ht).2]
    · change nthOrderAdjointCoeff 4 ![a₀, a₁, a₂, a₃, a₄] 2 t = a₂ t
      rw [adjointCoeff_four_two]; linarith
    · change nthOrderAdjointCoeff 4 ![a₀, a₁, a₂, a₃, a₄] 3 t = a₃ t
      rw [adjointCoeff_four_three]; linarith [(heq t ht).1]
    · change nthOrderAdjointCoeff 4 ![a₀, a₁, a₂, a₃, a₄] (Fin.last 4) t = a₄ t
      rw [nthOrderAdjointCoeff_last]; norm_num

/-- **Global characterization of formally self-adjoint fourth-order linear operators on `ℝ`**. -/
theorem fourthOrder_isSelfAdjoint_iff {a₄ a₃ a₂ a₁ a₀ : ℝ → ℝ} :
    IsSelfAdjointLinearOp 4 ![a₀, a₁, a₂, a₃, a₄] ↔
      ContDiff ℝ 0 a₀ ∧ ContDiff ℝ 1 a₁ ∧ ContDiff ℝ 2 a₂ ∧
        ContDiff ℝ 3 a₃ ∧ ContDiff ℝ 4 a₄ ∧
        ∀ t : ℝ, a₃ t = 2 * deriv a₄ t ∧ a₁ t = deriv a₂ t - iteratedDeriv 3 a₄ t := by
  rw [isSelfAdjointLinearOp_iff_on_univ, fourthOrder_isSelfAdjointOn_iff isOpen_univ]
  simp only [contDiffOn_univ, Set.mem_univ, forall_true_left]

/-! ### 5. Non-Degenerate Positive and Negative Witnesses -/

/-- Positive witness: the harmonic oscillator operator `y'' + y` is formally self-adjoint on `ℝ`. -/
theorem isSelfAdjointLinearOp_harmonic :
    IsSelfAdjointLinearOp 2 ![fun _ ↦ 1, fun _ ↦ 0, fun _ ↦ 1] := by
  rw [secondOrder_isSelfAdjoint_iff]
  exact ⟨contDiff_const, contDiff_const, contDiff_const, fun _ ↦ by simp⟩

/-- Positive witness: the fourth-order beam operator `y'''' + y` is formally self-adjoint on `ℝ`. -/
theorem isSelfAdjointLinearOp_fourth_harmonic :
    IsSelfAdjointLinearOp 4 ![fun _ ↦ 1, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 1] := by
  rw [fourthOrder_isSelfAdjoint_iff]
  exact ⟨contDiff_const, contDiff_const, contDiff_const, contDiff_const, contDiff_const,
    fun _ ↦ by simp [iteratedDeriv_const]⟩

/-- Positive variable-coefficient witness: `(1 + x^2) y'' + 2 x y' + y` is formally
self-adjoint on `ℝ`. -/
theorem isSelfAdjointLinearOp_one_add_sq :
    IsSelfAdjointLinearOp 2 ![fun _ ↦ 1, fun x ↦ 2 * x, fun x ↦ 1 + x ^ 2] := by
  rw [secondOrder_isSelfAdjoint_iff]
  refine ⟨contDiff_const, contDiff_const.mul contDiff_id,
    contDiff_const.add (contDiff_id.pow 2), fun t ↦ ?_⟩
  have hd : HasDerivAt (fun x : ℝ ↦ 1 + x ^ 2) (2 * t ^ 1) t := (hasDerivAt_pow 2 t).const_add 1
  rw [pow_one] at hd; exact hd.deriv.symm

/-- Negative witness: the damped oscillator operator `y'' + y' + y` is not formally
self-adjoint on `ℝ`. -/
theorem not_isSelfAdjointLinearOp_damped :
    ¬ IsSelfAdjointLinearOp 2 ![fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 1] := by
  rw [secondOrder_isSelfAdjoint_iff]; rintro ⟨_, _, _, h⟩; have h0 := h 0; simp at h0

end ODE
end
