/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.QuantumGroup.Yangian.Basic

import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

/-!
# Low-Degree Generator Presentation of $Y(\mathfrak{sl}_2)$

Over `ℂ`, we establish the Levendorskii–Guay low-degree generator presentation of the canonical
rank-one Yangian `Yangian.YangianSl2`: every higher Drinfeld generator is generated recursively
from $\{e_0, f_0, h_0, h_1\}$ via $e_{l+1} = \frac{1}{2}[t, e_l]$,
$f_{l+1} = -\frac{1}{2}[t, f_l]$, and $h_r = [e_r, f_0]$ with $t = h_1 - \frac{1}{2} h_0^2$,
and any quadruple `(e0, f0, h0, t)` in an associative complex algebra satisfying the finite
Levendorskii–Guay relations determines a unique complex algebra homomorphism
`Yangian.liftSl2FromLow : YangianSl2 →ₐ[ℂ] B`.

## Main declarations

* `Yangian.sl2H_eq_sl2E_comm_sl2F`, `Yangian.sl2E_succ_eq`, `Yangian.sl2F_succ_eq`:
  recursive formulas for $h_r$, $e_{l+1}$, and $f_{l+1}$ in `YangianSl2`.
* `Yangian.adjoin_sl2_lowGenerators`, `Yangian.sl2_hom_ext_lowGenerators`:
  generation of `YangianSl2` by $\{e_0, f_0, h_0, h_1\}$ and homomorphism extensionality.
* `Yangian.liftSl2FromLow`: universal property from the four low-degree generators
  `e0`, `f0`, `h0`, and `t = h1 - (1 / 2) • h0 ^ 2`.
* `Yangian.liftSl2FromLow_sl2E_zero`, `Yangian.liftSl2FromLow_sl2F_zero`,
  `Yangian.liftSl2FromLow_sl2H_zero`, `Yangian.liftSl2FromLow_sl2E_one`,
  `Yangian.liftSl2FromLow_sl2F_one`, `Yangian.liftSl2FromLow_sl2H_one`:
  `simp` evaluation formulas on degree-$0$ and degree-$1$ generators.

## References

* Yikun Zhou, Yilan Tan, Limeng Xia, *Simple weight modules for Yangian
  $\operatorname{Y}(\mathfrak{sl}_{2})$*, arXiv:2207.04432 (2022) (source licensed under CC BY
  4.0).
-/

public section

universe v

namespace Yangian

section CommutatorHelpers

private abbrev comm {B : Type*} [Ring B] (a b : B) : B := a * b - b * a

private lemma comm_self {B : Type*} [Ring B] (a : B) : comm a a = 0 := sub_self _

private lemma comm_anticomm {B : Type*} [Ring B] (a b : B) : comm a b = -comm b a := by
  simp only [comm]; abel

private lemma comm_add_left {B : Type*} [Ring B] (a b c : B) :
    comm (a + b) c = comm a c + comm b c := by simp only [comm]; noncomm_ring

private lemma comm_add_right {B : Type*} [Ring B] (a b c : B) :
    comm a (b + c) = comm a b + comm a c := by simp only [comm]; noncomm_ring

private lemma comm_sub_left {B : Type*} [Ring B] (a b c : B) :
    comm (a - b) c = comm a c - comm b c := by simp only [comm]; noncomm_ring

private lemma comm_sub_right {B : Type*} [Ring B] (a b c : B) :
    comm a (b - c) = comm a b - comm a c := by simp only [comm]; noncomm_ring

private lemma comm_neg_left {B : Type*} [Ring B] (a b : B) : comm (-a) b = -comm a b := by
  simp only [comm]; noncomm_ring

private lemma comm_neg_right {B : Type*} [Ring B] (a b : B) : comm a (-b) = -comm a b := by
  simp only [comm]; noncomm_ring

private lemma comm_smul_left {B : Type*} [Ring B] [Algebra ℂ B] (c : ℂ) (a b : B) :
    comm (c • a) b = c • comm a b := by
  simp only [comm, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_sub]

private lemma comm_smul_right {B : Type*} [Ring B] [Algebra ℂ B] (c : ℂ) (a b : B) :
    comm a (c • b) = c • comm a b := by
  simp only [comm, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_sub]

private lemma comm_zero_left {B : Type*} [Ring B] (b : B) : comm 0 b = 0 := by
  simp only [comm]; noncomm_ring

private lemma comm_zero_right {B : Type*} [Ring B] (a : B) : comm a 0 = 0 := by
  simp only [comm]; noncomm_ring

private lemma comm_mul_left {B : Type*} [Ring B] (a b c : B) :
    comm (a * b) c = a * comm b c + comm a c * b := by simp only [comm]; noncomm_ring

private lemma comm_mul_right {B : Type*} [Ring B] (a b c : B) :
    comm a (b * c) = comm a b * c + b * comm a c := by simp only [comm]; noncomm_ring

private lemma jacobi {B : Type*} [Ring B] (a b c : B) :
    comm a (comm b c) = comm (comm a b) c + comm b (comm a c) := by
  simp only [comm]; noncomm_ring

private lemma jacobi_left {B : Type*} [Ring B] (a b c : B) :
    comm (comm a b) c = comm a (comm b c) - comm b (comm a c) := by
  simp only [comm]; noncomm_ring

private lemma comm_sq_left {B : Type*} [Ring B] (a b : B) :
    comm (a ^ 2) b = a * comm a b + comm a b * a := by rw [sq, comm_mul_left]

private lemma two_c_smul {B : Type*} [Ring B] [Algebra ℂ B] (x : B) : (2 : ℂ) • x = x + x := by
  rw [← one_add_one_eq_two, add_smul, one_smul]

private lemma half_mul_two : ((1 : ℂ) / 2) * 2 = 1 := by norm_num

private lemma two_mul_half : (2 : ℂ) * ((1 : ℂ) / 2) = 1 := by norm_num

private lemma eq_zero_of_two_smul {B : Type*} [Ring B] [Algebra ℂ B] {x : B}
    (h : (2 : ℂ) • x = 0) : x = 0 := by
  have h1 := congr_arg (fun z : B ↦ ((1 : ℂ) / 2) • z) h
  simpa only [smul_smul, half_mul_two, one_smul, smul_zero] using h1

private lemma eq_zero_of_succ_nsmul {B : Type*} [Ring B] [Algebra ℂ B] {x : B} (n : ℕ)
    (h : (n + 1) • x = 0) : x = 0 := by
  have h1 : (((n + 1 : ℕ) : ℂ)) • x = 0 := by rwa [Nat.cast_smul_eq_nsmul]
  have hne : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  have h2 := congr_arg (fun z : B ↦ (((n + 1 : ℕ) : ℂ)⁻¹) • z) h1
  simpa only [smul_smul, inv_mul_cancel₀ hne, one_smul, smul_zero] using h2

private lemma half_comm_t_comm {B : Type*} [Ring B] [Algebra ℂ B] (t a b : B) :
    ((1 : ℂ) / 2) • comm t (comm a b) =
      comm (((1 : ℂ) / 2) • comm t a) b + comm a (((1 : ℂ) / 2) • comm t b) := by
  rw [jacobi, smul_add, comm_smul_left, comm_smul_right]

private lemma half_comm_t_mul {B : Type*} [Ring B] [Algebra ℂ B] (t a b : B) :
    ((1 : ℂ) / 2) • comm t (a * b) =
      (((1 : ℂ) / 2) • comm t a) * b + a * (((1 : ℂ) / 2) • comm t b) := by
  simp only [comm_mul_right, smul_add, Algebra.smul_mul_assoc, Algebra.mul_smul_comm]

end CommutatorHelpers

section LowGeneratorGeneration

/-- Cartan generators satisfy $h_r = [e_r, f_0]$ in $Y(\mathfrak{sl}_2)$. -/
theorem sl2H_eq_sl2E_comm_sl2F (r : ℕ) :
    sl2H r = sl2E r * sl2F 0 - sl2F 0 * sl2E r := by
  simpa using (sl2E_comm_sl2F r 0).symm

/-- Recursive step formula $e_{l+1} = \frac{1}{2}[h_1 - \frac{1}{2} h_0^2, e_l]$ in
$Y(\mathfrak{sl}_2)$. -/
theorem sl2E_succ_eq (l : ℕ) :
    sl2E (l + 1) =
      ((1 : ℂ) / 2) •
        ((sl2H 1 - ((1 : ℂ) / 2) • sl2H 0 ^ 2) * sl2E l -
          sl2E l * (sl2H 1 - ((1 : ℂ) / 2) • sl2H 0 ^ 2)) := by
  have h1 := sl2H_succ_comm_sl2E 0 l
  have h0 := sl2H_zero_comm_sl2E l
  have h0_sq : comm (sl2H 0 ^ 2) (sl2E l) =
      (2 : ℂ) • (sl2H 0 * sl2E l + sl2E l * sl2H 0) := by
    rw [comm_sq_left, show comm (sl2H 0) (sl2E l) = (2 : ℂ) • sl2E l from h0,
      Algebra.mul_smul_comm, Algebra.smul_mul_assoc, ← smul_add]
  have hcomb : comm (sl2H 1 - ((1 : ℂ) / 2) • sl2H 0 ^ 2) (sl2E l) =
      (2 : ℂ) • sl2E (l + 1) := by
    rw [comm_sub_left, comm_smul_left, h0_sq, smul_smul, half_mul_two, one_smul]
    calc comm (sl2H 1) (sl2E l) - (sl2H 0 * sl2E l + sl2E l * sl2H 0)
        = comm (sl2H 0) (sl2E (l + 1)) :=
          sub_eq_iff_eq_add.mpr (by dsimp only [comm] at *; rw [← h1]; abel)
      _ = (2 : ℂ) • sl2E (l + 1) := sl2H_zero_comm_sl2E (l + 1)
  change sl2E (l + 1) =
    ((1 : ℂ) / 2) • comm (sl2H 1 - ((1 : ℂ) / 2) • sl2H 0 ^ 2) (sl2E l)
  rw [hcomb, smul_smul, half_mul_two, one_smul]

/-- Recursive step formula $f_{l+1} = -\frac{1}{2}[h_1 - \frac{1}{2} h_0^2, f_l]$ in
$Y(\mathfrak{sl}_2)$. -/
theorem sl2F_succ_eq (l : ℕ) :
    sl2F (l + 1) =
      -(((1 : ℂ) / 2) •
        ((sl2H 1 - ((1 : ℂ) / 2) • sl2H 0 ^ 2) * sl2F l -
          sl2F l * (sl2H 1 - ((1 : ℂ) / 2) • sl2H 0 ^ 2))) := by
  have h1 := sl2H_succ_comm_sl2F 0 l
  have h0 := sl2H_zero_comm_sl2F l
  have h0_sq : comm (sl2H 0 ^ 2) (sl2F l) =
      -((2 : ℂ) • (sl2H 0 * sl2F l + sl2F l * sl2H 0)) := by
    rw [comm_sq_left, show comm (sl2H 0) (sl2F l) = -(2 : ℂ) • sl2F l from h0,
      neg_smul, mul_neg, neg_mul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
      ← neg_add, ← smul_add]
  have hcomb : comm (sl2H 1 - ((1 : ℂ) / 2) • sl2H 0 ^ 2) (sl2F l) =
      -((2 : ℂ) • sl2F (l + 1)) := by
    rw [comm_sub_left, comm_smul_left, h0_sq, smul_neg, smul_smul, half_mul_two, one_smul,
      sub_neg_eq_add]
    calc comm (sl2H 1) (sl2F l) + (sl2H 0 * sl2F l + sl2F l * sl2H 0)
        = comm (sl2H 0) (sl2F (l + 1)) := by
          dsimp only [comm] at *
          rw [← neg_neg (sl2H 0 * sl2F l + sl2F l * sl2H 0), ← h1]; abel
      _ = -((2 : ℂ) • sl2F (l + 1)) := by rw [← neg_smul]; exact sl2H_zero_comm_sl2F (l + 1)
  change sl2F (l + 1) =
    -(((1 : ℂ) / 2) • comm (sl2H 1 - ((1 : ℂ) / 2) • sl2H 0 ^ 2) (sl2F l))
  rw [hcomb, smul_neg, smul_smul, half_mul_two, one_smul, neg_neg]

/-- The Yangian $Y(\mathfrak{sl}_2)$ is generated as a complex algebra by
`sl2E 0`, `sl2F 0`, `sl2H 0`, and `sl2H 1`. -/
theorem adjoin_sl2_lowGenerators :
    Algebra.adjoin ℂ ({sl2E 0, sl2F 0, sl2H 0, sl2H 1} : Set YangianSl2) = ⊤ := by
  set S := Algebra.adjoin ℂ ({sl2E 0, sl2F 0, sl2H 0, sl2H 1} : Set YangianSl2)
  have he0 : sl2E 0 ∈ S := Algebra.subset_adjoin (by simp)
  have hf0 : sl2F 0 ∈ S := Algebra.subset_adjoin (by simp)
  have hh0 : sl2H 0 ∈ S := Algebra.subset_adjoin (by simp)
  have hh1 : sl2H 1 ∈ S := Algebra.subset_adjoin (by simp)
  have ht : sl2H 1 - ((1 : ℂ) / 2) • sl2H 0 ^ 2 ∈ S :=
    sub_mem hh1 (S.smul_mem (pow_mem hh0 2) _)
  have he_all : ∀ k, sl2E k ∈ S := by
    intro k
    induction k with
    | zero => exact he0
    | succ k ih =>
      rw [sl2E_succ_eq]
      exact S.smul_mem (sub_mem (mul_mem ht ih) (mul_mem ih ht)) _
  have hf_all : ∀ k, sl2F k ∈ S := by
    intro k
    induction k with
    | zero => exact hf0
    | succ k ih =>
      rw [sl2F_succ_eq]
      exact neg_mem (S.smul_mem (sub_mem (mul_mem ht ih) (mul_mem ih ht)) _)
  have hh_all : ∀ k, sl2H k ∈ S := by
    intro k
    rw [sl2H_eq_sl2E_comm_sl2F]
    exact sub_mem (mul_mem (he_all k) hf0) (mul_mem hf0 (he_all k))
  rw [eq_top_iff]
  rintro y -
  induction y using sl2_induction with
  | algebraMap c => exact S.algebraMap_mem c
  | sl2E k => exact he_all k
  | sl2F k => exact hf_all k
  | sl2H k => exact hh_all k
  | mul a b ha hb => exact S.mul_mem ha hb
  | add a b ha hb => exact S.add_mem ha hb

/-- Two complex algebra homomorphisms from `YangianSl2` agreeing on `sl2E 0`, `sl2F 0`,
`sl2H 0`, and `sl2H 1` are equal. -/
theorem sl2_hom_ext_lowGenerators {B : Type v} [Ring B] [Algebra ℂ B]
    {F G : YangianSl2 →ₐ[ℂ] B}
    (he : F (sl2E 0) = G (sl2E 0)) (hf : F (sl2F 0) = G (sl2F 0))
    (hh0 : F (sl2H 0) = G (sl2H 0)) (hh1 : F (sl2H 1) = G (sl2H 1)) : F = G := by
  have ht : F (sl2H 1 - ((1 : ℂ) / 2) • sl2H 0 ^ 2) =
      G (sl2H 1 - ((1 : ℂ) / 2) • sl2H 0 ^ 2) := by
    simp only [map_sub, map_smul, map_pow, hh0, hh1]
  have he_all : ∀ r, F (sl2E r) = G (sl2E r) := by
    intro r
    induction r with
    | zero => exact he
    | succ r ih =>
      rw [sl2E_succ_eq]
      simp only [map_smul, map_sub, map_mul, ht, ih]
  have hf_all : ∀ r, F (sl2F r) = G (sl2F r) := by
    intro r
    induction r with
    | zero => exact hf
    | succ r ih =>
      rw [sl2F_succ_eq]
      simp only [map_neg, map_smul, map_sub, map_mul, ht, ih]
  have hh_all : ∀ r, F (sl2H r) = G (sl2H r) := by
    intro r
    rw [sl2H_eq_sl2E_comm_sl2F]
    simp only [map_sub, map_mul, he_all r, hf]
  exact sl2_hom_ext he_all hf_all hh_all

end LowGeneratorGeneration

section LowGeneratorLift

private noncomputable def recXP {B : Type*} [Ring B] [Algebra ℂ B] (e0 t : B) : ℕ → B
  | 0 => e0
  | k + 1 => ((1 : ℂ) / 2) • comm t (recXP e0 t k)

private noncomputable def recXM {B : Type*} [Ring B] [Algebra ℂ B] (f0 t : B) : ℕ → B
  | 0 => f0
  | k + 1 => -(((1 : ℂ) / 2) • comm t (recXM f0 t k))

private noncomputable def recH {B : Type*} [Ring B] [Algebra ℂ B] (e0 f0 t : B) (k : ℕ) : B :=
  comm (recXP e0 t k) f0

private noncomputable def dXP {B : Type*} [Ring B] [Algebra ℂ B] (e0 t : B) (k l : ℕ) : B :=
  comm (recXP e0 t (k + 1)) (recXP e0 t l) -
    comm (recXP e0 t k) (recXP e0 t (l + 1)) -
    (recXP e0 t k * recXP e0 t l + recXP e0 t l * recXP e0 t k)

private noncomputable def dXM {B : Type*} [Ring B] [Algebra ℂ B] (f0 t : B) (k l : ℕ) : B :=
  comm (recXM f0 t (k + 1)) (recXM f0 t l) -
    comm (recXM f0 t k) (recXM f0 t (l + 1)) +
    (recXM f0 t k * recXM f0 t l + recXM f0 t l * recXM f0 t k)

private noncomputable def stepHXP {B : Type*} [Ring B] [Algebra ℂ B]
    (e0 f0 t : B) (k l : ℕ) : B :=
  comm (recH e0 f0 t (k + 1)) (recXP e0 t l) -
    comm (recH e0 f0 t k) (recXP e0 t (l + 1)) -
    (recH e0 f0 t k * recXP e0 t l + recXP e0 t l * recH e0 f0 t k)

private noncomputable def stepHXM {B : Type*} [Ring B] [Algebra ℂ B]
    (e0 f0 t : B) (k l : ℕ) : B :=
  comm (recH e0 f0 t (k + 1)) (recXM f0 t l) -
    comm (recH e0 f0 t k) (recXM f0 t (l + 1)) +
    (recH e0 f0 t k * recXM f0 t l + recXM f0 t l * recH e0 f0 t k)

section LiftHelpers

variable {B : Type*} [Ring B] [Algebra ℂ B]

private lemma comm_h0_recXP (e0 h0 t : B) (hh0_t : comm h0 t = 0)
    (hh0_e0 : comm h0 e0 = (2 : ℂ) • e0) (k : ℕ) :
    comm h0 (recXP e0 t k) = (2 : ℂ) • recXP e0 t k := by
  induction k with
  | zero => exact hh0_e0
  | succ k ih =>
    simp only [recXP, comm_smul_right, jacobi, hh0_t, comm_zero_left, zero_add, ih,
      smul_comm (2 : ℂ) ((1 : ℂ) / 2)]

private lemma comm_h0_recXM (f0 h0 t : B) (hh0_t : comm h0 t = 0)
    (hh0_f0 : comm h0 f0 = -((2 : ℂ) • f0)) (k : ℕ) :
    comm h0 (recXM f0 t k) = -((2 : ℂ) • recXM f0 t k) := by
  induction k with
  | zero => exact hh0_f0
  | succ k ih =>
    simp only [recXM, comm_neg_right, comm_smul_right, jacobi, hh0_t, comm_zero_left, zero_add,
      ih, smul_neg, smul_comm (2 : ℂ) ((1 : ℂ) / 2)]

private lemma comm_h0_recH (e0 f0 h0 t : B) (hh0_t : comm h0 t = 0)
    (hh0_e0 : comm h0 e0 = (2 : ℂ) • e0) (hh0_f0 : comm h0 f0 = -((2 : ℂ) • f0)) (k : ℕ) :
    comm h0 (recH e0 f0 t k) = 0 := by
  simp only [recH, jacobi, comm_h0_recXP e0 h0 t hh0_t hh0_e0 k, hh0_f0, comm_smul_left,
    comm_neg_right, comm_smul_right, add_neg_cancel]

private lemma stepHXP_zero (e0 f0 h0 t : B)
    (hh0_t : comm h0 t = 0) (hh0_e0 : comm h0 e0 = (2 : ℂ) • e0) (he0_f0 : comm e0 f0 = h0)
    (ht_eq : comm (((1 : ℂ) / 2) • comm t e0) f0 - ((1 : ℂ) / 2) • (h0 ^ 2) = t) (l : ℕ) :
    stepHXP e0 f0 t 0 l = 0 := by
  have hh0 : recH e0 f0 t 0 = h0 := he0_f0
  have hh1 : recH e0 f0 t 1 = t + ((1 : ℂ) / 2) • (h0 ^ 2) := sub_eq_iff_eq_add.mp ht_eq
  have h0_l := comm_h0_recXP e0 h0 t hh0_t hh0_e0 l
  have hcomm_t : comm t (recXP e0 t l) = (2 : ℂ) • recXP e0 t (l + 1) := by
    change comm t (recXP e0 t l) = (2 : ℂ) • (((1 : ℂ) / 2) • comm t (recXP e0 t l))
    rw [smul_smul, two_mul_half, one_smul]
  have hsq : comm (((1 : ℂ) / 2) • (h0 ^ 2)) (recXP e0 t l) =
      h0 * recXP e0 t l + recXP e0 t l * h0 := by
    rw [comm_smul_left, comm_sq_left, h0_l, Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
      ← smul_add, smul_smul, half_mul_two, one_smul]
  simp only [stepHXP, hh0, hh1, comm_add_left, hcomm_t,
    comm_h0_recXP e0 h0 t hh0_t hh0_e0 (l + 1), hsq]
  abel

private lemma stepHXM_zero (e0 f0 h0 t : B)
    (hh0_t : comm h0 t = 0) (hh0_f0 : comm h0 f0 = -((2 : ℂ) • f0)) (he0_f0 : comm e0 f0 = h0)
    (ht_eq : comm (((1 : ℂ) / 2) • comm t e0) f0 - ((1 : ℂ) / 2) • (h0 ^ 2) = t) (l : ℕ) :
    stepHXM e0 f0 t 0 l = 0 := by
  have hh0 : recH e0 f0 t 0 = h0 := he0_f0
  have hh1 : recH e0 f0 t 1 = t + ((1 : ℂ) / 2) • (h0 ^ 2) := sub_eq_iff_eq_add.mp ht_eq
  have h0_l := comm_h0_recXM f0 h0 t hh0_t hh0_f0 l
  have hcomm_t : comm t (recXM f0 t l) = -((2 : ℂ) • recXM f0 t (l + 1)) := by
    change comm t (recXM f0 t l) = -((2 : ℂ) • -(((1 : ℂ) / 2) • comm t (recXM f0 t l)))
    rw [smul_neg, neg_neg, smul_smul, two_mul_half, one_smul]
  have hsq : comm (((1 : ℂ) / 2) • (h0 ^ 2)) (recXM f0 t l) =
      -(h0 * recXM f0 t l + recXM f0 t l * h0) := by
    rw [comm_smul_left, comm_sq_left, h0_l, mul_neg, neg_mul, Algebra.mul_smul_comm,
      Algebra.smul_mul_assoc, ← neg_add, ← smul_add, smul_neg, smul_smul, half_mul_two,
      one_smul]
  simp only [stepHXM, hh0, hh1, comm_add_left, hcomm_t,
    comm_h0_recXM f0 h0 t hh0_t hh0_f0 (l + 1), hsq]
  abel

private lemma dXP_symm (e0 t : B) (k l : ℕ) : dXP e0 t l k = dXP e0 t k l := by
  simp only [dXP, comm]; noncomm_ring

private lemma dXP_step_sum (e0 t : B) (k l : ℕ) :
    ((1 : ℂ) / 2) • comm t (dXP e0 t k l) = dXP e0 t (k + 1) l + dXP e0 t k (l + 1) := by
  have hxp (m : ℕ) : ((1 : ℂ) / 2) • comm t (recXP e0 t m) = recXP e0 t (m + 1) := rfl
  dsimp only [dXP]
  rw [comm_sub_right, comm_sub_right, comm_add_right, smul_sub, smul_sub, smul_add,
    half_comm_t_comm, half_comm_t_comm, half_comm_t_mul, half_comm_t_mul,
    hxp, hxp, hxp, hxp]
  abel

private lemma dXP_zero_zero (e0 t : B)
    (hxp_00 : comm (((1 : ℂ) / 2) • comm t e0) e0 = e0 * e0) :
    dXP e0 t 0 0 = 0 := by
  simp only [dXP, recXP]; rw [comm_anticomm e0 _, sub_neg_eq_add, hxp_00]; abel

private lemma dXP_one_zero (e0 t : B)
    (hxp_00 : comm (((1 : ℂ) / 2) • comm t e0) e0 = e0 * e0) :
    dXP e0 t 1 0 = 0 := by
  have hs := dXP_step_sum e0 t 0 0
  rw [dXP_zero_zero e0 t hxp_00, comm_zero_right, smul_zero,
    dXP_symm e0 t 1 0, ← two_c_smul] at hs
  exact eq_zero_of_two_smul hs.symm

private lemma comm_dXP_f0_sum (e0 f0 t : B) (k l : ℕ) :
    comm (dXP e0 t k l) f0 = stepHXP e0 f0 t k l + stepHXP e0 f0 t l k := by
  simp only [dXP, stepHXP, recH]
  rw [comm_sub_left, comm_sub_left, comm_add_left,
    jacobi_left (recXP e0 t (k + 1)) (recXP e0 t l) f0,
    jacobi_left (recXP e0 t k) (recXP e0 t (l + 1)) f0,
    comm_anticomm (recXP e0 t l) (comm (recXP e0 t (k + 1)) f0),
    comm_anticomm (recXP e0 t (l + 1)) (comm (recXP e0 t k) f0),
    comm_mul_left (recXP e0 t k) (recXP e0 t l) f0,
    comm_mul_left (recXP e0 t l) (recXP e0 t k) f0]
  simp only [sub_eq_add_neg, neg_add, neg_neg]
  abel

private lemma stepHXP_one_zero (e0 f0 h0 t : B)
    (hh0_t : comm h0 t = 0) (hh0_e0 : comm h0 e0 = (2 : ℂ) • e0) (he0_f0 : comm e0 f0 = h0)
    (ht_eq : comm (((1 : ℂ) / 2) • comm t e0) f0 - ((1 : ℂ) / 2) • (h0 ^ 2) = t)
    (hxp_00 : comm (((1 : ℂ) / 2) • comm t e0) e0 = e0 * e0) :
    stepHXP e0 f0 t 1 0 = 0 := by
  have hc : comm (dXP e0 t 1 0) f0 = 0 := by
    rw [dXP_one_zero e0 t hxp_00, comm_zero_left]
  rw [comm_dXP_f0_sum, stepHXP_zero e0 f0 h0 t hh0_t hh0_e0 he0_f0 ht_eq 1, add_zero] at hc
  exact hc

private lemma stepHXP_eq_zero_iff (e0 f0 t : B) (a b : ℕ) :
    stepHXP e0 f0 t a b = 0 ↔
      comm (recH e0 f0 t (a + 1)) (recXP e0 t b) =
        comm (recH e0 f0 t a) (recXP e0 t (b + 1)) +
          (recH e0 f0 t a * recXP e0 t b + recXP e0 t b * recH e0 f0 t a) := by
  dsimp only [stepHXP]
  exact ⟨fun hh ↦ by rw [← sub_zero (comm _ _), ← hh]; abel, fun hh ↦ by rw [hh]; abel⟩

private lemma stepHXM_eq_zero_iff (e0 f0 t : B) (a b : ℕ) :
    stepHXM e0 f0 t a b = 0 ↔
      comm (recH e0 f0 t (a + 1)) (recXM f0 t b) =
        comm (recH e0 f0 t a) (recXM f0 t (b + 1)) -
          (recH e0 f0 t a * recXM f0 t b + recXM f0 t b * recH e0 f0 t a) := by
  dsimp only [stepHXM]
  exact ⟨fun hh ↦ by rw [← sub_zero (comm _ _), ← hh]; abel, fun hh ↦ by rw [hh]; abel⟩

private lemma dXP_diag_step (e0 f0 h0 t : B)
    (hh0_t : comm h0 t = 0) (hh0_e0 : comm h0 e0 = (2 : ℂ) • e0) (he0_f0 : comm e0 f0 = h0)
    (ht_eq : comm (((1 : ℂ) / 2) • comm t e0) f0 - ((1 : ℂ) / 2) • (h0 ^ 2) = t) (m : ℕ)
    (h_mm : dXP e0 t m m = 0) (hstep_prev : dXP e0 t m (m + 1) = 0)
    (h_step1_m : stepHXP e0 f0 t 1 m = 0)
    (h_step1_m1 : stepHXP e0 f0 t 1 (m + 1) = 0) :
    dXP e0 t (m + 1) (m + 1) = 0 := by
  have h_h1 (r : ℕ) : comm (recH e0 f0 t 1) (recXP e0 t r) =
      (2 : ℂ) • recXP e0 t (r + 1) + (h0 * recXP e0 t r + recXP e0 t r * h0) := by
    have hs := (stepHXP_eq_zero_iff e0 f0 t 0 r).mp
      (stepHXP_zero e0 f0 h0 t hh0_t hh0_e0 he0_f0 ht_eq r)
    rwa [show recH e0 f0 t 0 = h0 from he0_f0, comm_h0_recXP e0 h0 t hh0_t hh0_e0 (r + 1)] at hs
  have h_h2 (r : ℕ) (hs1 : stepHXP e0 f0 t 1 r = 0) :
      comm (recH e0 f0 t 2) (recXP e0 t r) =
        (2 : ℂ) • recXP e0 t (r + 2) + (h0 * recXP e0 t (r + 1) + recXP e0 t (r + 1) * h0) +
          (recH e0 f0 t 1 * recXP e0 t r + recXP e0 t r * recH e0 f0 t 1) := by
    have hs := (stepHXP_eq_zero_iff e0 f0 t 1 r).mp hs1
    rwa [h_h1 (r + 1)] at hs
  have h_comm_mm : comm (recXP e0 t (m + 1)) (recXP e0 t m) =
      recXP e0 t m * recXP e0 t m := by
    have hd := h_mm; simp only [dXP, comm_anticomm (recXP e0 t m)] at hd
    have hd2 : (2 : ℂ) • (comm (recXP e0 t (m + 1)) (recXP e0 t m) -
        recXP e0 t m * recXP e0 t m) = 0 := by
      rw [two_c_smul, ← hd]; abel
    exact sub_eq_zero.mp (eq_zero_of_two_smul hd2)
  have h_comm_m1m : comm (recXP e0 t (m + 2)) (recXP e0 t m) =
      recXP e0 t m * recXP e0 t (m + 1) + recXP e0 t (m + 1) * recXP e0 t m := by
    have hd := hstep_prev
    simp only [dXP, comm_self, zero_sub,
      comm_anticomm (recXP e0 t m) (recXP e0 t (m + 2)), neg_neg, sub_eq_zero] at hd
    exact hd
  have h_eq := congr_arg (comm (recH e0 f0 t 2)) h_comm_mm
  rw [jacobi, comm_mul_right, h_h2 (m + 1) h_step1_m1, h_h2 m h_step1_m] at h_eq
  have hh0_xm (r : ℕ) : h0 * recXP e0 t r = recXP e0 t r * h0 + (2 : ℂ) • recXP e0 t r := by
    have h0r := comm_h0_recXP e0 h0 t hh0_t hh0_e0 r
    simp only [comm] at h0r; rw [← h0r]; abel
  have hh1_xm (r : ℕ) : recH e0 f0 t 1 * recXP e0 t r =
      recXP e0 t r * recH e0 f0 t 1 +
        (2 : ℂ) • recXP e0 t (r + 1) + (h0 * recXP e0 t r + recXP e0 t r * h0) := by
    have h1r := h_h1 r; simp only [comm] at h1r
    rw [← sub_zero (recH e0 f0 t 1 * recXP e0 t r), ← sub_eq_zero.mpr h1r]; abel
  have hx_m1m : recXP e0 t (m + 1) * recXP e0 t m =
      recXP e0 t m * recXP e0 t (m + 1) + recXP e0 t m * recXP e0 t m := by
    have h := h_comm_mm; simp only [comm] at h; rw [← h]; abel
  have hx_m2m : recXP e0 t (m + 2) * recXP e0 t m =
      recXP e0 t m * recXP e0 t (m + 2) +
        (recXP e0 t m * recXP e0 t (m + 1) + recXP e0 t (m + 1) * recXP e0 t m) := by
    have h := h_comm_m1m; simp only [comm] at h; rw [← h]; abel
  have h_diff : dXP e0 t (m + 2) m = 0 := by
    apply eq_zero_of_two_smul
    dsimp only [dXP]
    simp only [Nat.add_assoc, show (2 : ℕ) + 1 = 3 from rfl]
    rw [comm_add_left, comm_add_left, comm_smul_left, comm_add_right, comm_add_right,
      comm_smul_right, comm_anticomm (recXP e0 t (m + 1)) (recXP e0 t (m + 2)),
      smul_neg] at h_eq
    have h_eq' : (2 : ℂ) • (comm (recXP e0 t (m + 3)) (recXP e0 t m) -
        comm (recXP e0 t (m + 2)) (recXP e0 t (m + 1))) =
        ((2 : ℂ) • recXP e0 t (m + 2) + (h0 * recXP e0 t (m + 1) + recXP e0 t (m + 1) * h0) +
          (recH e0 f0 t 1 * recXP e0 t m + recXP e0 t m * recH e0 f0 t 1)) * recXP e0 t m +
          recXP e0 t m * ((2 : ℂ) • recXP e0 t (m + 2) +
            (h0 * recXP e0 t (m + 1) + recXP e0 t (m + 1) * h0) +
            (recH e0 f0 t 1 * recXP e0 t m + recXP e0 t m * recH e0 f0 t 1)) -
        (comm (h0 * recXP e0 t (m + 2) + recXP e0 t (m + 2) * h0) (recXP e0 t m) +
          comm (recH e0 f0 t 1 * recXP e0 t (m + 1) + recXP e0 t (m + 1) * recH e0 f0 t 1)
            (recXP e0 t m) +
          (comm (recXP e0 t (m + 1)) (h0 * recXP e0 t (m + 1) + recXP e0 t (m + 1) * h0) +
            comm (recXP e0 t (m + 1))
              (recH e0 f0 t 1 * recXP e0 t m + recXP e0 t m * recH e0 f0 t 1))) := by
      rw [← sub_zero ((2 : ℂ) • _), ← sub_eq_zero.mpr h_eq, smul_sub]; abel
    rw [smul_sub, smul_sub, ← smul_sub, h_eq']
    simp only [comm, two_c_smul, mul_add, add_mul]
    have hm11 : m + 1 + 1 = m + 2 := rfl
    simp only [hm11, hh1_xm (m + 1), hh1_xm m, hh0_xm (m + 2), hh0_xm (m + 1), hh0_xm m,
      mul_add, add_mul, mul_assoc]
    simp only [mul_add, add_mul, two_c_smul, ← mul_assoc]
    generalize recXP e0 t m = xm0, recXP e0 t (m + 1) = xm1,
      recXP e0 t (m + 2) = xm2, recXP e0 t (m + 3) = xm3, h0 = u0,
      recH e0 f0 t 1 = u1 at hx_m2m hx_m1m ⊢
    simp only [hx_m2m, hx_m1m, add_mul]
    noncomm_ring
  have h_sum : dXP e0 t (m + 2) m + dXP e0 t (m + 1) (m + 1) = 0 := by
    have hs := dXP_step_sum e0 t (m + 1) m
    rw [dXP_symm e0 t m (m + 1), hstep_prev, comm_zero_right, smul_zero] at hs
    exact hs.symm
  rw [h_diff, zero_add] at h_sum
  exact h_sum

private lemma dXP_all (e0 f0 h0 t : B)
    (hh0_t : comm h0 t = 0) (hh0_e0 : comm h0 e0 = (2 : ℂ) • e0) (he0_f0 : comm e0 f0 = h0)
    (ht_eq : comm (((1 : ℂ) / 2) • comm t e0) f0 - ((1 : ℂ) / 2) • (h0 ^ 2) = t)
    (hxp_00 : comm (((1 : ℂ) / 2) • comm t e0) e0 = e0 * e0)
    (h_step1_all : ∀ r, stepHXP e0 f0 t 1 r = 0) (k l : ℕ) :
    dXP e0 t k l = 0 := by
  have h00 : dXP e0 t 0 0 = 0 := dXP_zero_zero e0 t hxp_00
  have h_strong : ∀ n k l, k + l = n → dXP e0 t k l = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro k l hkl
      rcases eq_or_ne n 0 with rfl | hn0
      · have hk : k = 0 := by omega
        have hl : l = 0 := by omega
        rw [hk, hl]; exact h00
      · have h_adj : ∀ a b, a + b < n → dXP e0 t (a + 1) b = -dXP e0 t a (b + 1) := by
          intro a b hab
          have hs := dXP_step_sum e0 t a b
          rw [ih (a + b) hab a b rfl, comm_zero_right, smul_zero] at hs
          exact eq_neg_of_add_eq_zero_left hs.symm
        have h_shift : ∀ j ≤ n, dXP e0 t (n - j) j = (-1 : ℤ) ^ j • dXP e0 t n 0 := by
          intro j hj
          induction j with
          | zero => simp
          | succ j ihj =>
            have hstep : dXP e0 t (n - j) j = -dXP e0 t (n - (j + 1)) (j + 1) := by
              simpa [show n - (j + 1) + 1 = n - j by omega] using
                h_adj (n - (j + 1)) j (by omega)
            have h_neg := congr_arg Neg.neg hstep
            rw [neg_neg] at h_neg
            rw [← h_neg, ihj (by omega), pow_succ', mul_smul, neg_one_zsmul]
        have h_ends : dXP e0 t n 0 = (-1 : ℤ) ^ n • dXP e0 t n 0 := by
          have hn := h_shift n (le_refl n); rw [Nat.sub_self, dXP_symm] at hn; exact hn
        have hn0_zero : dXP e0 t n 0 = 0 := by
          rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
          · have hm_pos : 1 ≤ m := by omega
            have hm_cast : m = m - 1 + 1 := by omega
            have h_mm_prev : dXP e0 t (m - 1) (m - 1) = 0 := by
              rcases eq_or_ne m 1 with rfl | hm1
              · exact h00
              · exact ih (m - 1 + (m - 1)) (by omega) (m - 1) (m - 1) rfl
            have h_odd_prev : dXP e0 t (m - 1) (m - 1 + 1) = 0 := by
              rcases eq_or_ne m 1 with rfl | hm1
              · rw [dXP_symm]; exact dXP_one_zero e0 t hxp_00
              · exact ih (m - 1 + (m - 1 + 1)) (by omega) (m - 1) (m - 1 + 1) rfl
            have h_diag : dXP e0 t m m = 0 := by
              rw [hm_cast]
              exact dXP_diag_step e0 f0 h0 t hh0_t hh0_e0 he0_f0 ht_eq (m - 1)
                h_mm_prev h_odd_prev (h_step1_all (m - 1)) (h_step1_all (m - 1 + 1))
            have hs_m := h_shift m (by omega)
            rw [show m + m - m = m by omega, h_diag] at hs_m
            rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
            · rw [(Even.add_self k).neg_one_pow, one_zsmul] at hs_m; exact hs_m.symm
            · rw [Odd.neg_one_pow ⟨k, rfl⟩, neg_one_zsmul] at hs_m
              exact neg_eq_zero.mp hs_m.symm
          · rw [Odd.neg_one_pow ⟨m, rfl⟩, neg_one_zsmul] at h_ends
            apply eq_zero_of_two_smul
            rw [two_c_smul]; nth_rw 1 [h_ends]; exact neg_add_cancel _
        have h_kl := h_shift l (by omega)
        rw [show n - l = k by omega, hn0_zero, smul_zero] at h_kl; exact h_kl
  exact h_strong (k + l) k l rfl

private lemma comm_t_recH (e0 f0 h0 t : B)
    (hh0_t : comm h0 t = 0) (hh0_e0 : comm h0 e0 = (2 : ℂ) • e0)
    (hh0_f0 : comm h0 f0 = -((2 : ℂ) • f0))
    (ht_eq : comm (((1 : ℂ) / 2) • comm t e0) f0 - ((1 : ℂ) / 2) • (h0 ^ 2) = t) (r : ℕ) :
    comm t (recH e0 f0 t r) = comm (recH e0 f0 t 1) (recH e0 f0 t r) := by
  have ht_eq' : recH e0 f0 t 1 - ((1 : ℂ) / 2) • (h0 ^ 2) = t := by
    simp only [recH, recXP]; exact ht_eq
  have hh1 : recH e0 f0 t 1 = t + ((1 : ℂ) / 2) • (h0 ^ 2) := sub_eq_iff_eq_add.mp ht_eq'
  have h0r : comm h0 (recH e0 f0 t r) = 0 :=
    comm_h0_recH e0 f0 h0 t hh0_t hh0_e0 hh0_f0 r
  have hsq : comm (((1 : ℂ) / 2) • (h0 ^ 2)) (recH e0 f0 t r) = 0 := by
    rw [comm_smul_left, comm_sq_left, h0r, mul_zero, zero_mul, add_zero, smul_zero]
  rw [hh1, comm_add_left, hsq, add_zero]

private lemma comm_recXP_recXM_step_gen (e0 f0 h0 t : B)
    (hh0_t : comm h0 t = 0) (hh0_e0 : comm h0 e0 = (2 : ℂ) • e0)
    (hh0_f0 : comm h0 f0 = -((2 : ℂ) • f0))
    (ht_eq : comm (((1 : ℂ) / 2) • comm t e0) f0 - ((1 : ℂ) / 2) • (h0 ^ 2) = t) (k l : ℕ)
    (hkl : comm (recXP e0 t k) (recXM f0 t l) = recH e0 f0 t (k + l)) :
    comm (recXP e0 t k) (recXM f0 t (l + 1)) =
      comm (recXP e0 t (k + 1)) (recXM f0 t l) -
        ((1 : ℂ) / 2) • comm (recH e0 f0 t 1) (recH e0 f0 t (k + l)) := by
  have hxm : recXM f0 t (l + 1) = -(((1 : ℂ) / 2) • comm t (recXM f0 t l)) := rfl
  have hxp : recXP e0 t (k + 1) = ((1 : ℂ) / 2) • comm t (recXP e0 t k) := rfl
  have hxt : comm (recXP e0 t k) t = -((2 : ℂ) • recXP e0 t (k + 1)) := by
    rw [comm_anticomm, hxp, smul_smul, two_mul_half, one_smul]
  rw [hxm, comm_neg_right, comm_smul_right, jacobi, hxt, hkl,
    comm_t_recH e0 f0 h0 t hh0_t hh0_e0 hh0_f0 ht_eq (k + l),
    comm_neg_left, comm_smul_left, smul_add, smul_neg, neg_add, neg_neg,
    smul_smul, half_mul_two, one_smul, sub_eq_add_neg]

private lemma comm_recXP_recXM_step (e0 f0 h0 t : B)
    (hh0_t : comm h0 t = 0) (hh0_e0 : comm h0 e0 = (2 : ℂ) • e0)
    (hh0_f0 : comm h0 f0 = -((2 : ℂ) • f0))
    (ht_eq : comm (((1 : ℂ) / 2) • comm t e0) f0 - ((1 : ℂ) / 2) • (h0 ^ 2) = t) (k l : ℕ)
    (hkl : comm (recXP e0 t k) (recXM f0 t l) = recH e0 f0 t (k + l))
    (hh1 : comm (recH e0 f0 t 1) (recH e0 f0 t (k + l)) = 0) :
    comm (recXP e0 t k) (recXM f0 t (l + 1)) =
      comm (recXP e0 t (k + 1)) (recXM f0 t l) := by
  rw [comm_recXP_recXM_step_gen e0 f0 h0 t hh0_t hh0_e0 hh0_f0 ht_eq k l hkl,
    hh1, smul_zero, sub_zero]

private lemma comm_recXP_zero_recXM_one (e0 f0 h0 t : B)
    (hh0_t : comm h0 t = 0) (hh0_e0 : comm h0 e0 = (2 : ℂ) • e0)
    (hh0_f0 : comm h0 f0 = -((2 : ℂ) • f0)) (he0_f0 : comm e0 f0 = h0)
    (ht_eq : comm (((1 : ℂ) / 2) • comm t e0) f0 - ((1 : ℂ) / 2) • (h0 ^ 2) = t) :
    comm (recXP e0 t 0) (recXM f0 t 1) = recH e0 f0 t 1 := by
  have hh10 : comm (recH e0 f0 t 1) (recH e0 f0 t 0) = 0 := by
    rw [comm_anticomm, show recH e0 f0 t 0 = h0 from he0_f0,
      comm_h0_recH e0 f0 h0 t hh0_t hh0_e0 hh0_f0 1, neg_zero]
  have h00 : comm (recXP e0 t 0) (recXM f0 t 0) = recH e0 f0 t 0 := by
    simp only [recH, recXP, recXM, he0_f0]
  rw [comm_recXP_recXM_step e0 f0 h0 t hh0_t hh0_e0 hh0_f0 ht_eq 0 0 h00 hh10]
  rfl

private lemma stepHXP_step_sum (e0 f0 h0 t : B)
    (hh0_t : comm h0 t = 0) (hh0_e0 : comm h0 e0 = (2 : ℂ) • e0)
    (hh0_f0 : comm h0 f0 = -((2 : ℂ) • f0))
    (ht_eq : comm (((1 : ℂ) / 2) • comm t e0) f0 - ((1 : ℂ) / 2) • (h0 ^ 2) = t) (k l : ℕ)
    (hk : comm (recH e0 f0 t 1) (recH e0 f0 t k) = 0)
    (hk1 : comm (recH e0 f0 t 1) (recH e0 f0 t (k + 1)) = 0) :
    ((1 : ℂ) / 2) • comm t (stepHXP e0 f0 t k l) = stepHXP e0 f0 t k (l + 1) := by
  have htk : comm t (recH e0 f0 t k) = 0 := by
    rw [comm_t_recH e0 f0 h0 t hh0_t hh0_e0 hh0_f0 ht_eq k, hk]
  have htk1 : comm t (recH e0 f0 t (k + 1)) = 0 := by
    rw [comm_t_recH e0 f0 h0 t hh0_t hh0_e0 hh0_f0 ht_eq (k + 1), hk1]
  have hxp (m : ℕ) : ((1 : ℂ) / 2) • comm t (recXP e0 t m) = recXP e0 t (m + 1) := rfl
  have hd (a b : ℕ) : stepHXP e0 f0 t a b =
      comm (recH e0 f0 t (a + 1)) (recXP e0 t b) -
        comm (recH e0 f0 t a) (recXP e0 t (b + 1)) -
        (recH e0 f0 t a * recXP e0 t b + recXP e0 t b * recH e0 f0 t a) := rfl
  rw [hd k l, hd k (l + 1), comm_sub_right, comm_sub_right, comm_add_right,
    smul_sub, smul_sub, smul_add, half_comm_t_comm, half_comm_t_comm,
    half_comm_t_mul, half_comm_t_mul, htk, htk1, hxp, hxp]
  simp only [smul_zero, comm_zero_left, zero_mul, mul_zero, zero_add, add_zero]

private lemma stepHXM_step_sum (e0 f0 h0 t : B)
    (hh0_t : comm h0 t = 0) (hh0_e0 : comm h0 e0 = (2 : ℂ) • e0)
    (hh0_f0 : comm h0 f0 = -((2 : ℂ) • f0))
    (ht_eq : comm (((1 : ℂ) / 2) • comm t e0) f0 - ((1 : ℂ) / 2) • (h0 ^ 2) = t) (k l : ℕ)
    (hk : comm (recH e0 f0 t 1) (recH e0 f0 t k) = 0)
    (hk1 : comm (recH e0 f0 t 1) (recH e0 f0 t (k + 1)) = 0) :
    -(((1 : ℂ) / 2) • comm t (stepHXM e0 f0 t k l)) = stepHXM e0 f0 t k (l + 1) := by
  have htk : comm t (recH e0 f0 t k) = 0 := by
    rw [comm_t_recH e0 f0 h0 t hh0_t hh0_e0 hh0_f0 ht_eq k, hk]
  have htk1 : comm t (recH e0 f0 t (k + 1)) = 0 := by
    rw [comm_t_recH e0 f0 h0 t hh0_t hh0_e0 hh0_f0 ht_eq (k + 1), hk1]
  have hxm (m : ℕ) : -(((1 : ℂ) / 2) • comm t (recXM f0 t m)) = recXM f0 t (m + 1) := rfl
  have hxm' (m : ℕ) : ((1 : ℂ) / 2) • comm t (recXM f0 t m) = -recXM f0 t (m + 1) := by
    rw [← hxm m, neg_neg]
  have hd (a b : ℕ) : stepHXM e0 f0 t a b =
      comm (recH e0 f0 t (a + 1)) (recXM f0 t b) -
        comm (recH e0 f0 t a) (recXM f0 t (b + 1)) +
        (recH e0 f0 t a * recXM f0 t b + recXM f0 t b * recH e0 f0 t a) := rfl
  rw [hd k l, hd k (l + 1), comm_add_right, comm_sub_right, comm_add_right,
    smul_add, smul_sub, smul_add, half_comm_t_comm, half_comm_t_comm,
    half_comm_t_mul, half_comm_t_mul, htk, htk1, hxm', hxm']
  simp only [smul_zero, comm_zero_left, zero_mul, mul_zero, zero_add, add_zero,
    comm_neg_right, mul_neg, neg_mul]
  abel_nf

omit [Algebra ℂ B] in
private lemma hop_comm (a b : B) :
    comm (MulOpposite.op a) (MulOpposite.op b) = MulOpposite.op (comm b a) := rfl

private lemma dXM_eq_neg_unop_dXP (f0 t : B) (k l : ℕ)
    (h_op : dXP (MulOpposite.op f0) (MulOpposite.op t) k l = 0) :
    dXM f0 t k l = 0 := by
  have hrec (m : ℕ) :
      recXP (MulOpposite.op f0) (MulOpposite.op t) m = MulOpposite.op (recXM f0 t m) := by
    induction m with
    | zero => rfl
    | succ m ihm =>
      change ((1 : ℂ) / 2) • comm (MulOpposite.op t)
          (recXP (MulOpposite.op f0) (MulOpposite.op t) m) =
        MulOpposite.op (-(((1 : ℂ) / 2) • comm t (recXM f0 t m)))
      rw [ihm, hop_comm, comm_anticomm (recXM f0 t m) t,
        ← MulOpposite.op_smul, smul_neg, MulOpposite.op_neg]
  have hd_eq :
      dXM f0 t k l = -MulOpposite.unop (dXP (MulOpposite.op f0) (MulOpposite.op t) k l) := by
    simp only [dXP, dXM, hrec, hop_comm]
    have hmul (a b : B) : MulOpposite.op a * MulOpposite.op b = MulOpposite.op (b * a) := rfl
    simp only [hmul, ← MulOpposite.op_add, ← MulOpposite.op_sub, MulOpposite.unop_op]
    simp only [comm]; abel
  rw [hd_eq, h_op, MulOpposite.unop_zero, neg_zero]

private lemma comm_dXM_e0_sum (e0 f0 t : B) (k l : ℕ)
    (hk : comm (recXM f0 t k) e0 = -recH e0 f0 t k)
    (hk1 : comm (recXM f0 t (k + 1)) e0 = -recH e0 f0 t (k + 1))
    (hl : comm (recXM f0 t l) e0 = -recH e0 f0 t l)
    (hl1 : comm (recXM f0 t (l + 1)) e0 = -recH e0 f0 t (l + 1)) :
    comm (dXM f0 t k l) e0 = -(stepHXM e0 f0 t k l + stepHXM e0 f0 t l k) := by
  simp only [dXM, stepHXM]
  rw [comm_add_left, comm_sub_left,
    jacobi_left (recXM f0 t (k + 1)) (recXM f0 t l) e0,
    jacobi_left (recXM f0 t k) (recXM f0 t (l + 1)) e0,
    hk1, hk, hl1, hl, comm_neg_right, comm_neg_right, comm_neg_right, comm_neg_right,
    comm_anticomm (recXM f0 t l) (recH e0 f0 t (k + 1)),
    comm_anticomm (recXM f0 t (l + 1)) (recH e0 f0 t k),
    comm_add_left (recXM f0 t k * recXM f0 t l),
    comm_mul_left (recXM f0 t k) (recXM f0 t l) e0,
    comm_mul_left (recXM f0 t l) (recXM f0 t k) e0, hk, hl]
  simp only [mul_neg, neg_mul, neg_add, sub_eq_add_neg, neg_neg]; abel

private lemma flip_xf_zero (e0 f0 t : B) (m : ℕ)
    (hm : comm (recXP e0 t 0) (recXM f0 t m) = recH e0 f0 t (0 + m)) :
    comm (recXM f0 t m) e0 = -recH e0 f0 t m := by
  change comm (recXM f0 t m) (recXP e0 t 0) = -recH e0 f0 t m
  rw [comm_anticomm, hm, zero_add]

private lemma dXP_one_one_and_stepHXM_one_one (e0 f0 h0 t : B)
    (hh0_t : comm h0 t = 0) (hh0_e0 : comm h0 e0 = (2 : ℂ) • e0)
    (hh0_f0 : comm h0 f0 = -((2 : ℂ) • f0)) (he0_f0 : comm e0 f0 = h0)
    (ht_eq : comm (((1 : ℂ) / 2) • comm t e0) f0 - ((1 : ℂ) / 2) • (h0 ^ 2) = t)
    (hxp_00 : comm (((1 : ℂ) / 2) • comm t e0) e0 = e0 * e0)
    (hxm_00 : comm (-(((1 : ℂ) / 2) • comm t f0)) f0 = -(f0 * f0))
    (hh1_h2 : comm (recH e0 f0 t 1) (recH e0 f0 t 2) = 0) :
    dXP e0 t 1 1 = 0 ∧ stepHXM e0 f0 t 1 1 = 0 := by
  let x0 := recXP e0 t 0; let x1 := recXP e0 t 1; let x2 := recXP e0 t 2
  let f1 := recXM f0 t 1; let f2 := recXM f0 t 2
  let h1 := recH e0 f0 t 1; let h2 := recH e0 f0 t 2
  let delta := comm x2 x1 - x1 * x1
  have hd_eq : dXP e0 t 1 1 = (2 : ℂ) • delta := by
    simp only [dXP, delta, x1, x2, two_c_smul, comm_anticomm (recXP e0 t 1)]; abel
  have hx10 : comm x1 x0 = x0 * x0 := hxp_00
  have hx20 : comm x2 x0 = x0 * x1 + x1 * x0 := by
    have h10 := dXP_one_zero e0 t hxp_00
    change comm x2 x0 - comm x1 x1 - (x1 * x0 + x0 * x1) = 0 at h10
    rw [comm_self, sub_zero, sub_eq_zero, add_comm (x1 * x0)] at h10; exact h10
  have h_delta_x0 : comm delta x0 = 0 := by
    simp only [delta]
    rw [comm_sub_left, jacobi_left x2 x1 x0, hx10, hx20,
      comm_mul_right x2 x0 x0, hx20, comm_add_right x1,
      comm_mul_right x1 x0 x1, comm_mul_right x1 x1 x0, hx10,
      comm_mul_left x1 x1 x0, hx10]
    simp only [comm] at hx10 ⊢
    have h10' : x0 * x1 - x1 * x0 = -(x0 * x0) := by
      calc x0 * x1 - x1 * x0 = -(x1 * x0 - x0 * x1) := by abel
        _ = -(x0 * x0) := by rw [hx10]
    have h_step : (x0 * x1 + x1 * x0) * x0 + x0 * (x0 * x1 + x1 * x0) -
          (x0 * x0 * x1 + x0 * (x1 * x1 - x1 * x1) +
            ((x1 * x1 - x1 * x1) * x0 + x1 * (x0 * x0))) -
          (x1 * (x0 * x0) + x0 * x0 * x1) =
        (x0 * x1 - x1 * x0) * x0 - x0 * (x0 * x1 - x1 * x0) := by noncomm_ring
    rw [h_step, h10']; noncomm_ring
  have h_delta_f0 : comm delta f0 = stepHXP e0 f0 t 1 1 := by
    have hf := comm_dXP_f0_sum e0 f0 t 1 1
    rw [hd_eq, comm_smul_left, ← two_c_smul] at hf
    have hf2 : (2 : ℂ) • (comm delta f0 - stepHXP e0 f0 t 1 1) = 0 := by
      rw [smul_sub, hf, sub_self]
    exact sub_eq_zero.mp (eq_zero_of_two_smul hf2)
  have h_step11 : stepHXP e0 f0 t 1 1 = -(((1 : ℂ) / 2) • comm (comm h1 h2) x0) := by
    have hs10 := stepHXP_one_zero e0 f0 h0 t hh0_t hh0_e0 he0_f0 ht_eq hxp_00
    have ht10 := congr_arg (fun z : B ↦ ((1 : ℂ) / 2) • comm t z) hs10
    rw [comm_zero_right, smul_zero] at ht10
    have hth1 : comm t h1 = 0 := by
      rw [comm_t_recH e0 f0 h0 t hh0_t hh0_e0 hh0_f0 ht_eq 1, comm_self]
    have hth2 : comm t h2 = comm h1 h2 :=
      comm_t_recH e0 f0 h0 t hh0_t hh0_e0 hh0_f0 ht_eq 2
    have hdef10 : stepHXP e0 f0 t 1 0 = comm h2 x0 - comm h1 x1 - (h1 * x0 + x0 * h1) := rfl
    have hdef11 : stepHXP e0 f0 t 1 1 = comm h2 x1 - comm h1 x2 - (h1 * x1 + x1 * h1) := rfl
    have htx0 : ((1 : ℂ) / 2) • comm t x0 = x1 := rfl
    have htx1 : ((1 : ℂ) / 2) • comm t x1 = x2 := rfl
    rw [hdef10, comm_sub_right, comm_sub_right, comm_add_right,
      smul_sub, smul_sub, smul_add, half_comm_t_comm, half_comm_t_comm,
      half_comm_t_mul, half_comm_t_mul, hth1, hth2, htx0, htx1,
      smul_zero, comm_zero_left, zero_mul, mul_zero, zero_add, zero_add, add_zero] at ht10
    rw [hdef11]
    calc comm h2 x1 - comm h1 x2 - (h1 * x1 + x1 * h1)
        = (comm (((1 : ℂ) / 2) • comm h1 h2) x0 + comm h2 x1 - comm h1 x2 -
            (h1 * x1 + x1 * h1)) -
            comm (((1 : ℂ) / 2) • comm h1 h2) x0 := by abel
      _ = -(((1 : ℂ) / 2) • comm (comm h1 h2) x0) := by rw [ht10, comm_smul_left, zero_sub]
  have h_rel1 : (4 : ℂ) • delta + ((1 : ℂ) / 2) • comm (comm (comm h1 h2) x0) x0 = 0 := by
    have hbr := congr_arg (fun z : B ↦ comm z f0) h_delta_x0
    rw [comm_zero_left, jacobi_left delta x0 f0, h_delta_f0, h_step11,
      show comm x0 f0 = h0 from he0_f0] at hbr
    have hh0_delta : comm delta h0 = -((4 : ℂ) • delta) := by
      rw [comm_anticomm]; congr 1
      change comm h0 (comm (recXP e0 t 2) (recXP e0 t 1) - recXP e0 t 1 * recXP e0 t 1) =
        (4 : ℂ) • (comm (recXP e0 t 2) (recXP e0 t 1) - recXP e0 t 1 * recXP e0 t 1)
      rw [comm_sub_right, jacobi h0 (recXP e0 t 2) (recXP e0 t 1),
        comm_h0_recXP e0 h0 t hh0_t hh0_e0 2,
        comm_mul_right h0 (recXP e0 t 1) (recXP e0 t 1),
        comm_h0_recXP e0 h0 t hh0_t hh0_e0 1, comm_smul_left, comm_smul_right,
        show (4 : ℂ) • (comm (recXP e0 t 2) (recXP e0 t 1) - recXP e0 t 1 * recXP e0 t 1) =
          (2 : ℂ) • ((2 : ℂ) • (comm (recXP e0 t 2) (recXP e0 t 1) -
            recXP e0 t 1 * recXP e0 t 1)) by rw [smul_smul]; norm_num]
      simp only [two_c_smul, mul_add, add_mul]; abel
    rw [hh0_delta, comm_neg_right, comm_smul_right,
      comm_anticomm x0 (comm (comm h1 h2) x0), smul_neg, neg_neg] at hbr
    rw [← neg_eq_zero, ← hbr]; abel
  have h4 : (4 : ℂ) • delta = 0 := by
    have hr := h_rel1
    rw [hh1_h2, comm_zero_left, comm_zero_left, smul_zero, add_zero] at hr
    exact hr
  have hdelta_zero : delta = 0 := by
    have h4' : (4 : ℂ) • delta = (2 : ℂ) • ((2 : ℂ) • delta) := by
      rw [smul_smul]; norm_num
    rw [h4'] at h4
    exact eq_zero_of_two_smul (eq_zero_of_two_smul h4)
  have h_half_t (z : B) : ((1 : ℂ) / 2) • comm (MulOpposite.op t) (MulOpposite.op z) =
      MulOpposite.op (-(((1 : ℂ) / 2) • comm t z)) := by
    rw [hop_comm, comm_anticomm z t, ← MulOpposite.op_smul, smul_neg, MulOpposite.op_neg]
  have hxm_op : comm (((1 : ℂ) / 2) • comm (MulOpposite.op t) (MulOpposite.op f0))
      (MulOpposite.op f0) = MulOpposite.op f0 * MulOpposite.op f0 := by
    rw [h_half_t, hop_comm, comm_anticomm, hxm_00, neg_neg]; rfl
  have hdxm10 : dXM f0 t 1 0 = 0 :=
    dXM_eq_neg_unop_dXP f0 t 1 0 (dXP_one_zero _ _ hxm_op)
  have h01 := comm_recXP_zero_recXM_one e0 f0 h0 t hh0_t hh0_e0 hh0_f0 he0_f0 ht_eq
  have hsm10 : stepHXM e0 f0 t 1 0 = 0 := by
    have hc : comm (dXM f0 t 1 0) e0 = 0 := by rw [hdxm10, comm_zero_left]
    rw [comm_dXM_e0_sum e0 f0 t 1 0 (flip_xf_zero e0 f0 t 1 h01)
        (flip_xf_zero e0 f0 t 2
          ((comm_recXP_recXM_step e0 f0 h0 t hh0_t hh0_e0 hh0_f0 ht_eq 0 1 h01
            (comm_self _)).trans
            ((comm_recXP_recXM_step e0 f0 h0 t hh0_t hh0_e0 hh0_f0 ht_eq 1 0 rfl
              (comm_self _)).trans rfl)))
        (flip_xf_zero e0 f0 t 0 (by simp only [recH, recXP, recXM, he0_f0]))
        (flip_xf_zero e0 f0 t 1 h01),
      stepHXM_zero e0 f0 h0 t hh0_t hh0_f0 he0_f0 ht_eq 1, add_zero, neg_eq_zero] at hc
    exact hc
  have h_stepm11 : stepHXM e0 f0 t 1 1 = ((1 : ℂ) / 2) • comm (comm h1 h2) f0 := by
    have htm10 := congr_arg (fun z : B ↦ -(((1 : ℂ) / 2) • comm t z)) hsm10
    rw [comm_zero_right, smul_zero, neg_zero] at htm10
    have hth1 : comm t h1 = 0 := by
      rw [comm_t_recH e0 f0 h0 t hh0_t hh0_e0 hh0_f0 ht_eq 1, comm_self]
    have hth2 : comm t h2 = comm h1 h2 :=
      comm_t_recH e0 f0 h0 t hh0_t hh0_e0 hh0_f0 ht_eq 2
    have hdef10 : stepHXM e0 f0 t 1 0 = comm h2 f0 - comm h1 f1 + (h1 * f0 + f0 * h1) := rfl
    have hdef11 : stepHXM e0 f0 t 1 1 = comm h2 f1 - comm h1 f2 + (h1 * f1 + f1 * h1) := rfl
    have htf0 : ((1 : ℂ) / 2) • comm t f0 = -f1 := by
      change ((1 : ℂ) / 2) • comm t (recXM f0 t 0) =
        -(-(((1 : ℂ) / 2) • comm t (recXM f0 t 0)))
      rw [neg_neg]
    have htf1 : ((1 : ℂ) / 2) • comm t f1 = -f2 := by
      change ((1 : ℂ) / 2) • comm t (recXM f0 t 1) =
        -(-(((1 : ℂ) / 2) • comm t (recXM f0 t 1)))
      rw [neg_neg]
    rw [hdef10, comm_add_right, comm_sub_right, comm_add_right,
      smul_add, smul_sub, smul_add, half_comm_t_comm, half_comm_t_comm,
      half_comm_t_mul, half_comm_t_mul, hth1, hth2, htf0, htf1,
      smul_zero, comm_zero_left, zero_mul, mul_zero, zero_add, zero_add, add_zero,
      comm_neg_right, mul_neg, neg_mul] at htm10
    have htm10_pos := neg_eq_zero.mp htm10
    rw [comm_neg_right, comm_smul_left] at htm10_pos
    rw [hdef11, ← add_zero (comm h2 f1 - comm h1 f2 + (h1 * f1 + f1 * h1)), ← htm10_pos]; abel
  refine ⟨?_, ?_⟩
  · rw [hd_eq, hdelta_zero, smul_zero]
  · rw [h_stepm11, hh1_h2, comm_zero_left, smul_zero]

omit [Algebra ℂ B] in
private lemma comm_anticomm_assoc_id (x y z : B) :
    comm (x * z + z * x) y =
      (comm x y * z + z * comm x y) - (x * comm y z + comm y z * x) := by
  simp only [comm]; noncomm_ring

private lemma comm_jacobi_anticomm_step (h2 h1 h0 x0 x1 f0 xm1 hl hl1 hl2 : B)
    (hbr : comm (comm h2 x0 - comm h1 x1 - (h1 * x0 + x0 * h1)) f0 = 0)
    (hxf0 : comm x0 f0 = hl) (hxf1 : comm x1 f0 = hl1)
    (hxm0 : comm x0 xm1 = hl1) (hxm1 : comm x1 xm1 = hl2)
    (hm2 : comm h2 f0 = comm h1 xm1 - (h1 * f0 + f0 * h1))
    (hm1_f : comm h1 f0 = comm h0 xm1 - (h0 * f0 + f0 * h0))
    (hm1_x : comm h1 x0 = comm h0 x1 + (h0 * x0 + x0 * h0)) :
    comm h2 hl - (2 : ℂ) • comm h1 hl1 + comm h0 hl2 - comm h0 hl = 0 := by
  have hxm0' : comm xm1 x0 = -hl1 := by rw [comm_anticomm, hxm0]
  rw [comm_sub_left, comm_sub_left, comm_add_left,
    jacobi_left h2 x0 f0, jacobi_left h1 x1 f0, hxf0, hxf1, hm2, hm1_f,
    comm_sub_right x0, comm_sub_right x1, jacobi x0 h1 xm1, hxm0,
    comm_anticomm x0 h1, hm1_x, comm_neg_left, comm_add_left,
    jacobi x1 h0 xm1, hxm1, comm_anticomm x1 h0, comm_neg_left,
    comm_anticomm (comm h0 x1) xm1, comm_anticomm_assoc_id h0 xm1 x0, hxm0',
    comm_anticomm x0 (h1 * f0 + f0 * h1), comm_anticomm_assoc_id h1 x0 f0, hxf0, hm1_x,
    comm_anticomm x1 (h0 * f0 + f0 * h0), comm_anticomm_assoc_id h0 x1 f0, hxf1,
    comm_mul_left h1 x0 f0, comm_mul_left x0 h1 f0, hxf0, hm1_f] at hbr
  have h_zero_nest :
      -(h0 * x0 + x0 * h0) * f0 - f0 * (h0 * x0 + x0 * h0) +
        (h0 * f0 + f0 * h0) * x0 + x0 * (h0 * f0 + f0 * h0) + comm h0 hl = 0 := by
    rw [← hxf0]; simp only [comm]; noncomm_ring
  have hcomb := congr_arg₂ (· - ·) hbr h_zero_nest
  rw [sub_zero] at hcomb
  simp only [mul_add, add_mul, mul_neg, neg_mul, neg_add, sub_eq_add_neg] at hcomb ⊢
  rw [two_c_smul, ← hcomb]; abel_nf

private lemma comm_recH_second_diff_zero_left (e0 f0 h0 t : B) (l : ℕ)
    (hh0_t : comm h0 t = 0) (hh0_e0 : comm h0 e0 = (2 : ℂ) • e0)
    (hh0_f0 : comm h0 f0 = -((2 : ℂ) • f0)) (he0_f0 : comm e0 f0 = h0)
    (ht_eq : comm (((1 : ℂ) / 2) • comm t e0) f0 - ((1 : ℂ) / 2) • (h0 ^ 2) = t)
    (h_xpr1 : stepHXP e0 f0 t 1 l = 0) (h_xmr10 : stepHXM e0 f0 t 1 0 = 0)
    (h_xl1 : comm (recXP e0 t l) (recXM f0 t 1) = recH e0 f0 t (l + 1)) :
    comm (recH e0 f0 t 2) (recH e0 f0 t l) -
      (2 : ℂ) • comm (recH e0 f0 t 1) (recH e0 f0 t (l + 1)) = 0 := by
  have h0eq : recH e0 f0 t 0 = h0 := he0_f0
  have hbr : comm (stepHXP e0 f0 t 1 l) f0 = 0 := by rw [h_xpr1, comm_zero_left]
  have hm2 : comm (recH e0 f0 t 2) f0 =
      comm (recH e0 f0 t 1) (recXM f0 t 1) - (recH e0 f0 t 1 * f0 + f0 * recH e0 f0 t 1) :=
    (stepHXM_eq_zero_iff e0 f0 t 1 0).mp h_xmr10
  have hm1_f : comm (recH e0 f0 t 1) f0 =
      comm h0 (recXM f0 t 1) - (h0 * f0 + f0 * h0) := by
    have hstep0 := (stepHXM_eq_zero_iff e0 f0 t 0 0).mp
      (stepHXM_zero e0 f0 h0 t hh0_t hh0_f0 he0_f0 ht_eq 0)
    rwa [h0eq] at hstep0
  have hm1_x : comm (recH e0 f0 t 1) (recXP e0 t l) =
      comm h0 (recXP e0 t (l + 1)) + (h0 * recXP e0 t l + recXP e0 t l * h0) := by
    have hx := (stepHXP_eq_zero_iff e0 f0 t 0 l).mp
      (stepHXP_zero e0 f0 h0 t hh0_t hh0_e0 he0_f0 ht_eq l)
    rwa [h0eq] at hx
  have h_step := comm_jacobi_anticomm_step
    (recH e0 f0 t 2) (recH e0 f0 t 1) h0 (recXP e0 t l) (recXP e0 t (l + 1))
    f0 (recXM f0 t 1) (recH e0 f0 t l) (recH e0 f0 t (l + 1))
    (comm (recXP e0 t (l + 1)) (recXM f0 t 1)) hbr rfl rfl h_xl1 rfl hm2 hm1_f hm1_x
  have hh0_l : comm h0 (recH e0 f0 t l) = 0 := comm_h0_recH e0 f0 h0 t hh0_t hh0_e0 hh0_f0 l
  have hh0_xm : comm h0 (comm (recXP e0 t (l + 1)) (recXM f0 t 1)) = 0 := by
    rw [jacobi, comm_h0_recXP e0 h0 t hh0_t hh0_e0 (l + 1),
      comm_h0_recXM f0 h0 t hh0_t hh0_f0 1, comm_smul_left, comm_neg_right, comm_smul_right]
    abel
  rw [hh0_xm, hh0_l, add_zero, sub_zero] at h_step
  exact h_step

private lemma comm_recH_second_diff (e0 f0 t : B) (r l : ℕ)
    (h_xpr : stepHXP e0 f0 t r l = 0) (h_xmr0 : stepHXM e0 f0 t r 0 = 0)
    (h_xpr1 : stepHXP e0 f0 t (r + 1) l = 0) (h_xmr10 : stepHXM e0 f0 t (r + 1) 0 = 0)
    (h_xl1 : comm (recXP e0 t l) (recXM f0 t 1) = recH e0 f0 t (l + 1))
    (h_xl1_1 : comm (recXP e0 t (l + 1)) (recXM f0 t 1) = recH e0 f0 t (l + 2)) :
    comm (recH e0 f0 t (r + 2)) (recH e0 f0 t l) -
      (2 : ℂ) • comm (recH e0 f0 t (r + 1)) (recH e0 f0 t (l + 1)) +
      comm (recH e0 f0 t r) (recH e0 f0 t (l + 2)) -
      comm (recH e0 f0 t r) (recH e0 f0 t l) = 0 := by
  have hbr : comm (stepHXP e0 f0 t (r + 1) l) f0 = 0 := by rw [h_xpr1, comm_zero_left]
  exact comm_jacobi_anticomm_step
    (recH e0 f0 t (r + 2)) (recH e0 f0 t (r + 1)) (recH e0 f0 t r)
    (recXP e0 t l) (recXP e0 t (l + 1)) f0 (recXM f0 t 1)
    (recH e0 f0 t l) (recH e0 f0 t (l + 1)) (recH e0 f0 t (l + 2))
    hbr rfl rfl h_xl1 h_xl1_1
    ((stepHXM_eq_zero_iff e0 f0 t (r + 1) 0).mp h_xmr10)
    ((stepHXM_eq_zero_iff e0 f0 t r 0).mp h_xmr0)
    ((stepHXP_eq_zero_iff e0 f0 t r l).mp h_xpr)

private lemma mulOpposite_low_data (e0 f0 h0 t : B)
    (hh0_t : comm h0 t = 0) (hh0_e0 : comm h0 e0 = (2 : ℂ) • e0)
    (hh0_f0 : comm h0 f0 = -((2 : ℂ) • f0)) (he0_f0 : comm e0 f0 = h0)
    (ht_eq : comm (((1 : ℂ) / 2) • comm t e0) f0 - ((1 : ℂ) / 2) • (h0 ^ 2) = t)
    (hxm_00 : comm (-(((1 : ℂ) / 2) • comm t f0)) f0 = -(f0 * f0)) :
    comm (MulOpposite.op h0) (MulOpposite.op t) = 0 ∧
    comm (MulOpposite.op h0) (MulOpposite.op f0) = (2 : ℂ) • MulOpposite.op f0 ∧
    comm (MulOpposite.op h0) (MulOpposite.op e0) = -((2 : ℂ) • MulOpposite.op e0) ∧
    comm (MulOpposite.op f0) (MulOpposite.op e0) = MulOpposite.op h0 ∧
    comm (((1 : ℂ) / 2) • comm (MulOpposite.op t) (MulOpposite.op f0)) (MulOpposite.op e0) -
      ((1 : ℂ) / 2) • (MulOpposite.op h0 ^ 2) = MulOpposite.op t ∧
    comm (((1 : ℂ) / 2) • comm (MulOpposite.op t) (MulOpposite.op f0)) (MulOpposite.op f0) =
      MulOpposite.op f0 * MulOpposite.op f0 := by
  have h_half_t (z : B) : ((1 : ℂ) / 2) • comm (MulOpposite.op t) (MulOpposite.op z) =
      MulOpposite.op (-(((1 : ℂ) / 2) • comm t z)) := by
    rw [hop_comm, comm_anticomm z t, ← MulOpposite.op_smul, smul_neg, MulOpposite.op_neg]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hop_comm, comm_anticomm t h0, hh0_t, neg_zero]; rfl
  · rw [hop_comm, comm_anticomm f0 h0, hh0_f0, neg_neg]; rfl
  · rw [hop_comm, comm_anticomm e0 h0, hh0_e0]; rfl
  · rw [hop_comm, he0_f0]
  · rw [h_half_t, hop_comm, comm_neg_right,
      show MulOpposite.op h0 ^ 2 = MulOpposite.op (h0 ^ 2) by simp only [sq]; rfl,
      ← MulOpposite.op_smul, ← MulOpposite.op_sub]
    congr 1
    have h01 := comm_recXP_zero_recXM_one e0 f0 h0 t hh0_t hh0_e0 hh0_f0 he0_f0 ht_eq
    change comm e0 (-(((1 : ℂ) / 2) • comm t f0)) = comm (((1 : ℂ) / 2) • comm t e0) f0 at h01
    rw [comm_neg_right] at h01
    rw [h01]; exact ht_eq
  · rw [h_half_t, hop_comm, comm_anticomm, hxm_00, neg_neg]; rfl

private lemma dXM_all (e0 f0 h0 t : B)
    (hh0_t : comm h0 t = 0) (hh0_e0 : comm h0 e0 = (2 : ℂ) • e0)
    (hh0_f0 : comm h0 f0 = -((2 : ℂ) • f0)) (he0_f0 : comm e0 f0 = h0)
    (ht_eq : comm (((1 : ℂ) / 2) • comm t e0) f0 - ((1 : ℂ) / 2) • (h0 ^ 2) = t)
    (hxm_00 : comm (-(((1 : ℂ) / 2) • comm t f0)) f0 = -(f0 * f0))
    (h_stepm1_all : ∀ r, stepHXM e0 f0 t 1 r = 0) (k l : ℕ) :
    dXM f0 t k l = 0 := by
  let e0' : Bᵐᵒᵖ := MulOpposite.op f0
  let f0' : Bᵐᵒᵖ := MulOpposite.op e0
  let h0' : Bᵐᵒᵖ := MulOpposite.op h0
  let t' : Bᵐᵒᵖ := MulOpposite.op t
  obtain ⟨hh0_t', hh0_e0', _, he0_f0', ht_eq', hxp_00'⟩ :=
    mulOpposite_low_data e0 f0 h0 t hh0_t hh0_e0 hh0_f0 he0_f0 ht_eq hxm_00
  have hrec (m : ℕ) : recXP e0' t' m = MulOpposite.op (recXM f0 t m) := by
    induction m with
    | zero => rfl
    | succ m ihm =>
      change ((1 : ℂ) / 2) • comm t' (recXP e0' t' m) =
        MulOpposite.op (-(((1 : ℂ) / 2) • comm t (recXM f0 t m)))
      rw [ihm, hop_comm, comm_anticomm (recXM f0 t m) t,
        ← MulOpposite.op_smul, smul_neg, MulOpposite.op_neg]
  have hh1' : recH e0' f0' t' 1 = MulOpposite.op (recH e0 f0 t 1) := by
    have h01 := comm_recXP_zero_recXM_one e0 f0 h0 t hh0_t hh0_e0 hh0_f0 he0_f0 ht_eq
    change comm (recXP e0' t' 1) f0' = _
    rw [hrec 1, hop_comm]
    exact congr_arg MulOpposite.op h01
  have hh2' : recH e0' f0' t' 2 = MulOpposite.op (recH e0 f0 t 2) := by
    have hh11 : comm (recH e0 f0 t 1) (recH e0 f0 t 1) = 0 := comm_self _
    have h11 := comm_recXP_recXM_step e0 f0 h0 t hh0_t hh0_e0 hh0_f0 ht_eq 1 0 rfl hh11
    have h01 := comm_recXP_zero_recXM_one e0 f0 h0 t hh0_t hh0_e0 hh0_f0 he0_f0 ht_eq
    have h02 :=
      (comm_recXP_recXM_step e0 f0 h0 t hh0_t hh0_e0 hh0_f0 ht_eq 0 1 h01 hh11).trans
        (h11.trans rfl)
    change comm (recXP e0' t' 2) f0' = _
    rw [hrec 2, hop_comm]
    exact congr_arg MulOpposite.op h02
  have h_step1' (r : ℕ) : stepHXP e0' f0' t' 1 r = 0 := by
    have hs := congr_arg MulOpposite.op (h_stepm1_all r)
    simp only [stepHXM, MulOpposite.op_zero] at hs
    have hmul (a b : B) : MulOpposite.op a * MulOpposite.op b = MulOpposite.op (b * a) := rfl
    simp only [stepHXP, hh1', hh2', hrec, hop_comm, hmul,
      ← MulOpposite.op_add, ← MulOpposite.op_sub]
    have heq :
        comm (recXM f0 t r) (recH e0 f0 t 2) -
            comm (recXM f0 t (r + 1)) (recH e0 f0 t 1) -
          (recXM f0 t r * recH e0 f0 t 1 + recH e0 f0 t 1 * recXM f0 t r) =
        -(comm (recH e0 f0 t 2) (recXM f0 t r) -
          comm (recH e0 f0 t 1) (recXM f0 t (r + 1)) +
          (recH e0 f0 t 1 * recXM f0 t r + recXM f0 t r * recH e0 f0 t 1)) := by
      rw [comm_anticomm (recXM f0 t r), comm_anticomm (recXM f0 t (r + 1))]; abel
    rw [heq, MulOpposite.op_neg, hs, neg_zero]
  exact dXM_eq_neg_unop_dXP f0 t k l
    (dXP_all e0' f0' h0' t' hh0_t' hh0_e0' he0_f0' ht_eq' hxp_00' h_step1' k l)

private lemma stepH_one_and_d_all (e0 f0 h0 t : B)
    (hh0_t : comm h0 t = 0) (hh0_e0 : comm h0 e0 = (2 : ℂ) • e0)
    (hh0_f0 : comm h0 f0 = -((2 : ℂ) • f0)) (he0_f0 : comm e0 f0 = h0)
    (ht_eq : comm (((1 : ℂ) / 2) • comm t e0) f0 - ((1 : ℂ) / 2) • (h0 ^ 2) = t)
    (hxp_00 : comm (((1 : ℂ) / 2) • comm t e0) e0 = e0 * e0)
    (hxm_00 : comm (-(((1 : ℂ) / 2) • comm t f0)) f0 = -(f0 * f0))
    (h12 : comm (recH e0 f0 t 1) (recH e0 f0 t 2) = 0) :
    (∀ b, stepHXP e0 f0 t 1 b = 0) ∧
    (∀ b, stepHXM e0 f0 t 1 b = 0) ∧
    (∀ k l, dXP e0 t k l = 0) ∧
    (∀ k l, dXM f0 t k l = 0) := by
  have hh11 : comm (recH e0 f0 t 1) (recH e0 f0 t 1) = 0 := comm_self _
  have h_step1_all : ∀ b, stepHXP e0 f0 t 1 b = 0 := by
    intro b
    induction b with
    | zero => exact stepHXP_one_zero e0 f0 h0 t hh0_t hh0_e0 he0_f0 ht_eq hxp_00
    | succ b ihb =>
      rw [← stepHXP_step_sum e0 f0 h0 t hh0_t hh0_e0 hh0_f0 ht_eq 1 b hh11 h12,
        ihb, comm_zero_right, smul_zero]
  have hd_xp : ∀ k l, dXP e0 t k l = 0 :=
    dXP_all e0 f0 h0 t hh0_t hh0_e0 he0_f0 ht_eq hxp_00 h_step1_all
  have h_stepm1_all : ∀ b, stepHXM e0 f0 t 1 b = 0 := by
    intro b
    induction b with
    | zero =>
      have h01 := comm_recXP_zero_recXM_one e0 f0 h0 t hh0_t hh0_e0 hh0_f0 he0_f0 ht_eq
      have h11' := comm_recXP_recXM_step e0 f0 h0 t hh0_t hh0_e0 hh0_f0 ht_eq 1 0 rfl hh11
      have h02 :=
        (comm_recXP_recXM_step e0 f0 h0 t hh0_t hh0_e0 hh0_f0 ht_eq 0 1 h01 hh11).trans
          (h11'.trans rfl)
      have h1_e0 := flip_xf_zero e0 f0 t 1 h01
      obtain ⟨_, _, _, _, _, hxp_00'⟩ :=
        mulOpposite_low_data e0 f0 h0 t hh0_t hh0_e0 hh0_f0 he0_f0 ht_eq hxm_00
      have hd10_m : dXM f0 t 1 0 = 0 := dXM_eq_neg_unop_dXP f0 t 1 0
        (dXP_one_zero (MulOpposite.op f0) (MulOpposite.op t) hxp_00')
      have h0e : comm (dXM f0 t 1 0) e0 = 0 := by rw [hd10_m, comm_zero_left]
      rw [comm_dXM_e0_sum e0 f0 t 1 0 h1_e0 (flip_xf_zero e0 f0 t 2 h02)
          (flip_xf_zero e0 f0 t 0 (by simp only [recH, recXP, recXM, he0_f0])) h1_e0,
        stepHXM_zero e0 f0 h0 t hh0_t hh0_f0 he0_f0 ht_eq 1, add_zero, neg_eq_zero] at h0e
      exact h0e
    | succ b ihb =>
      rw [← stepHXM_step_sum e0 f0 h0 t hh0_t hh0_e0 hh0_f0 ht_eq 1 b hh11 h12,
        ihb, comm_zero_right, smul_zero, neg_zero]
  exact ⟨h_step1_all, h_stepm1_all, hd_xp,
    dXM_all e0 f0 h0 t hh0_t hh0_e0 hh0_f0 he0_f0 ht_eq hxm_00 h_stepm1_all⟩

private lemma comm_recH_all (e0 f0 h0 t : B)
    (hh0_t : comm h0 t = 0) (hh0_e0 : comm h0 e0 = (2 : ℂ) • e0)
    (hh0_f0 : comm h0 f0 = -((2 : ℂ) • f0)) (he0_f0 : comm e0 f0 = h0)
    (ht_eq : comm (((1 : ℂ) / 2) • comm t e0) f0 - ((1 : ℂ) / 2) • (h0 ^ 2) = t)
    (hxp_00 : comm (((1 : ℂ) / 2) • comm t e0) e0 = e0 * e0)
    (hxm_00 : comm (-(((1 : ℂ) / 2) • comm t f0)) f0 = -(f0 * f0))
    (hh1_h2 : comm (recH e0 f0 t 1) (recH e0 f0 t 2) = 0) (k l : ℕ) :
    comm (recH e0 f0 t k) (recH e0 f0 t l) = 0 := by
  have h0_all (m : ℕ) : comm (recH e0 f0 t 0) (recH e0 f0 t m) = 0 := by
    rw [show recH e0 f0 t 0 = h0 from he0_f0]
    exact comm_h0_recH e0 f0 h0 t hh0_t hh0_e0 hh0_f0 m
  have h_all0 (m : ℕ) : comm (recH e0 f0 t m) (recH e0 f0 t 0) = 0 := by
    rw [comm_anticomm, h0_all m, neg_zero]
  have h11 : comm (recH e0 f0 t 1) (recH e0 f0 t 1) = 0 := comm_self _
  have h12 : comm (recH e0 f0 t 1) (recH e0 f0 t 2) = 0 := hh1_h2
  have h21 : comm (recH e0 f0 t 2) (recH e0 f0 t 1) = 0 := by
    rw [comm_anticomm, h12, neg_zero]
  obtain ⟨h_step1_all, h_stepm1_all, hd_xp, hd_xm⟩ :=
    stepH_one_and_d_all e0 f0 h0 t hh0_t hh0_e0 hh0_f0 he0_f0 ht_eq hxp_00 hxm_00 h12
  have h_diag : ∀ N : ℕ, ∀ r l, r + l = N → comm (recH e0 f0 t r) (recH e0 f0 t l) = 0 := by
    intro N
    induction N using Nat.strong_induction_on with
    | ind N ih =>
      intro r l hrl
      by_cases hN4 : N < 4
      · interval_cases N
        · have hr0 : r = 0 := by omega
          subst hr0; exact h0_all l
        · rcases eq_or_ne r 0 with rfl | _
          · exact h0_all l
          · have hl0 : l = 0 := by omega
            subst hl0; exact h_all0 r
        · rcases eq_or_ne r 0 with rfl | _
          · exact h0_all l
          · rcases eq_or_ne l 0 with rfl | _
            · exact h_all0 r
            · have hr1 : r = 1 := by omega
              have hl1 : l = 1 := by omega
              subst hr1 hl1; exact h11
        · rcases eq_or_ne r 0 with rfl | _
          · exact h0_all l
          · rcases eq_or_ne l 0 with rfl | _
            · exact h_all0 r
            · rcases eq_or_ne r 1 with rfl | _
              · have hl2 : l = 2 := by omega
                subst hl2; exact h12
              · have hr2 : r = 2 := by omega
                have hl1 : l = 1 := by omega
                subst hr2 hl1; exact h21
      · obtain ⟨s, hs_def⟩ : ∃ s, s = N - 4 := ⟨N - 4, rfl⟩
        have hs_eq : s + 4 = N := by omega
        have hh1_lt : ∀ m ≤ s + 2, comm (recH e0 f0 t 1) (recH e0 f0 t m) = 0 :=
          fun m hm ↦ ih (1 + m) (by omega) 1 m rfl
        have h_xf_lt : ∀ b a, a + b ≤ s + 3 →
            comm (recXP e0 t a) (recXM f0 t b) = recH e0 f0 t (a + b) := by
          intro b
          induction b with
          | zero => intro a _; rfl
          | succ b ihb =>
            intro a hab
            rw [comm_recXP_recXM_step e0 f0 h0 t hh0_t hh0_e0 hh0_f0 ht_eq a b
                (ihb a (by omega)) (hh1_lt (a + b) (by omega)),
              ihb (a + 1) (by omega)]
            simp only [Nat.add_succ, Nat.succ_add]
        have mk_steps (a : ℕ) (ha1 : comm (recH e0 f0 t 1) (recH e0 f0 t a) = 0)
            (ha2 : comm (recH e0 f0 t 1) (recH e0 f0 t (a + 1)) = 0)
            (hxf_a : comm (recXP e0 t 0) (recXM f0 t a) = recH e0 f0 t (0 + a))
            (hxf_a1 : comm (recXP e0 t 0) (recXM f0 t (a + 1)) = recH e0 f0 t (0 + (a + 1)))
            (hxf_1 : comm (recXP e0 t 0) (recXM f0 t 1) = recH e0 f0 t (0 + 1)) :
            ∀ b, stepHXP e0 f0 t a b = 0 ∧ stepHXM e0 f0 t a b = 0 := by
          have ha0_xp : stepHXP e0 f0 t a 0 = 0 := by
            have hcomm0 : comm (dXP e0 t a 0) f0 = 0 := by rw [hd_xp a 0, comm_zero_left]
            rw [comm_dXP_f0_sum, stepHXP_zero e0 f0 h0 t hh0_t hh0_e0 he0_f0 ht_eq a,
              add_zero] at hcomm0
            exact hcomm0
          have ha0_xm : stepHXM e0 f0 t a 0 = 0 := by
            have hcomm0 : comm (dXM f0 t a 0) e0 = 0 := by rw [hd_xm a 0, comm_zero_left]
            rw [comm_dXM_e0_sum e0 f0 t a 0 (flip_xf_zero e0 f0 t a hxf_a)
                (flip_xf_zero e0 f0 t (a + 1) hxf_a1)
                (flip_xf_zero e0 f0 t 0 (by simp only [recH, recXP, recXM, he0_f0]))
                (flip_xf_zero e0 f0 t 1 hxf_1),
              stepHXM_zero e0 f0 h0 t hh0_t hh0_f0 he0_f0 ht_eq a,
              add_zero, neg_eq_zero] at hcomm0
            exact hcomm0
          intro b
          induction b with
          | zero => exact ⟨ha0_xp, ha0_xm⟩
          | succ b ihb =>
            refine ⟨?_, ?_⟩
            · rw [← stepHXP_step_sum e0 f0 h0 t hh0_t hh0_e0 hh0_f0 ht_eq a b ha1 ha2,
                ihb.1, comm_zero_right, smul_zero]
            · rw [← stepHXM_step_sum e0 f0 h0 t hh0_t hh0_e0 hh0_f0 ht_eq a b ha1 ha2,
                ihb.2, comm_zero_right, smul_zero, neg_zero]
        have h_steps_lt : ∀ a ≤ s + 1, ∀ b,
            stepHXP e0 f0 t a b = 0 ∧ stepHXM e0 f0 t a b = 0 :=
          fun a ha ↦ mk_steps a (hh1_lt a (by omega)) (hh1_lt (a + 1) (by omega))
            (h_xf_lt a 0 (by omega)) (h_xf_lt (a + 1) 0 (by omega)) (h_xf_lt 1 0 (by omega))
        have hh1_top : comm (recH e0 f0 t 1) (recH e0 f0 t (s + 3)) = 0 := by
          rcases eq_or_ne s 0 with rfl | hs0
          · have hsd := comm_recH_second_diff_zero_left e0 f0 h0 t 2
              hh0_t hh0_e0 hh0_f0 he0_f0 ht_eq (h_step1_all 2) (h_stepm1_all 0)
              (h_xf_lt 1 2 (by omega))
            rw [comm_self, zero_sub, neg_eq_zero] at hsd
            exact eq_zero_of_two_smul hsd
          · obtain ⟨u, hu_def⟩ : ∃ u, u = s - 1 := ⟨s - 1, rfl⟩
            have hu_eq : u + 1 = s := by omega
            set x1 := comm (recH e0 f0 t 1) (recH e0 f0 t (u + 4))
            have h_lin : ∀ r0, 1 ≤ r0 → r0 ≤ u + 3 →
                comm (recH e0 f0 t r0) (recH e0 f0 t (u + 5 - r0)) = r0 • x1 := by
              intro r0
              induction r0 using Nat.strong_induction_on with
              | ind r0 ihr =>
                intro hr1 hr2
                rcases eq_or_ne r0 1 with rfl | _
                · rw [show u + 5 - 1 = u + 4 by omega, one_nsmul]
                · rcases eq_or_ne r0 2 with rfl | _
                  · rw [show u + 5 - 2 = u + 3 by omega]
                    have hsd := comm_recH_second_diff_zero_left e0 f0 h0 t (u + 3)
                      hh0_t hh0_e0 hh0_f0 he0_f0 ht_eq (h_step1_all (u + 3)) (h_stepm1_all 0)
                      (h_xf_lt 1 (u + 3) (by omega))
                    rw [sub_eq_zero.mp hsd, two_nsmul, two_c_smul]
                  · obtain ⟨t0, ht0_def⟩ : ∃ t0, t0 = r0 - 2 := ⟨r0 - 2, rfl⟩
                    have ht0_eq : t0 + 2 = r0 := by omega
                    obtain ⟨l0, hl0_def⟩ : ∃ l0, l0 = u + 3 - t0 := ⟨u + 3 - t0, rfl⟩
                    have hl0_1 : l0 + 1 = u + 4 - t0 := by omega
                    have hl0_2 : l0 + 2 = u + 5 - t0 := by omega
                    have hsd := comm_recH_second_diff e0 f0 t t0 l0
                      (h_steps_lt t0 (by omega) l0).1 (h_steps_lt t0 (by omega) 0).2
                      (h_steps_lt (t0 + 1) (by omega) l0).1
                      (h_steps_lt (t0 + 1) (by omega) 0).2
                      (h_xf_lt 1 l0 (by omega)) (h_xf_lt 1 (l0 + 1) (by omega))
                    have h_low : comm (recH e0 f0 t t0) (recH e0 f0 t l0) = 0 :=
                      ih (t0 + l0) (by omega) t0 l0 rfl
                    have h_mid : comm (recH e0 f0 t (t0 + 1)) (recH e0 f0 t (l0 + 1)) =
                        (t0 + 1) • x1 := by
                      rw [hl0_1, show u + 4 - t0 = u + 5 - (t0 + 1) by omega]
                      exact ihr (t0 + 1) (by omega) (by omega) (by omega)
                    have h_hi : comm (recH e0 f0 t t0) (recH e0 f0 t (l0 + 2)) =
                        t0 • x1 := by
                      rw [hl0_2]; exact ihr t0 (by omega) (by omega) (by omega)
                    rw [h_low, h_mid, h_hi, sub_zero] at hsd
                    have h_step_eq :
                        comm (recH e0 f0 t (t0 + 2)) (recH e0 f0 t l0) =
                          (2 : ℂ) • ((t0 + 1) • x1) - t0 • x1 := by
                      rw [← sub_zero (comm (recH e0 f0 t (t0 + 2)) (recH e0 f0 t l0)), ← hsd]
                      abel_nf
                    rw [← ht0_eq, show u + 5 - (t0 + 2) = l0 by omega, h_step_eq,
                      two_c_smul, succ_nsmul, succ_nsmul, succ_nsmul]
                    abel
            have h_two := h_lin 2 (by omega) (by omega)
            rw [show u + 5 - 2 = u + 3 by omega] at h_two
            have h_end := h_lin (u + 3) (by omega) (le_refl _)
            rw [show u + 5 - (u + 3) = 2 by omega, comm_anticomm, h_two] at h_end
            have h_ann : (u + 4 + 1) • x1 = 0 := by
              have h_add : (u + 3) • x1 + 2 • x1 = 0 := by rw [← h_end, neg_add_cancel]
              rwa [← add_nsmul, show u + 3 + 2 = u + 4 + 1 by omega] at h_add
            rw [show s + 3 = u + 4 by omega]
            exact eq_zero_of_succ_nsmul (u + 4) h_ann
        have h_steps_le : ∀ a ≤ s + 2, ∀ b,
            stepHXP e0 f0 t a b = 0 ∧ stepHXM e0 f0 t a b = 0 := by
          intro a ha
          rcases eq_or_lt_of_le ha with rfl | hlt
          · exact mk_steps (s + 2) (hh1_lt (s + 2) (le_refl _)) hh1_top
              (h_xf_lt (s + 2) 0 (by omega)) (h_xf_lt (s + 3) 0 (by omega))
              (h_xf_lt 1 0 (by omega))
          · exact h_steps_lt a (by omega)
        induction r using Nat.strong_induction_on generalizing l with
        | ind r ihr =>
          rcases eq_or_ne l 0 with rfl | hl0; · exact h_all0 r
          rcases eq_or_ne r 0 with rfl | _; · exact h0_all l
          rcases eq_or_ne r 1 with hr1 | _
          · subst hr1
            obtain rfl : l = s + 3 := by omega
            exact hh1_top
          rcases eq_or_ne r 2 with rfl | _
          · obtain rfl : l = s + 2 := by omega
            have hsd := comm_recH_second_diff_zero_left e0 f0 h0 t (s + 2)
              hh0_t hh0_e0 hh0_f0 he0_f0 ht_eq (h_step1_all (s + 2)) (h_stepm1_all 0)
              (h_xf_lt 1 (s + 2) (by omega))
            rw [hh1_top, smul_zero, sub_zero] at hsd; exact hsd
          · obtain ⟨t0, ht0_def⟩ : ∃ t0, t0 = r - 2 := ⟨r - 2, rfl⟩
            have ht0_eq : t0 + 2 = r := by omega
            have hsd := comm_recH_second_diff e0 f0 t t0 l
              (h_steps_le t0 (by omega) l).1 (h_steps_le t0 (by omega) 0).2
              (h_steps_le (t0 + 1) (by omega) l).1 (h_steps_le (t0 + 1) (by omega) 0).2
              (h_xf_lt 1 l (by omega)) (h_xf_lt 1 (l + 1) (by omega))
            rw [ihr (t0 + 1) (by omega) (l + 1) (by omega),
              ihr t0 (by omega) (l + 2) (by omega), ih (t0 + l) (by omega) t0 l rfl,
              smul_zero, sub_zero, add_zero, sub_zero] at hsd
            rw [← ht0_eq]; exact hsd
  exact h_diag (k + l) k l rfl

private lemma comm_recH_rels (e0 f0 h0 t : B)
    (hh0_t : comm h0 t = 0) (hh0_e0 : comm h0 e0 = (2 : ℂ) • e0)
    (hh0_f0 : comm h0 f0 = -((2 : ℂ) • f0)) (he0_f0 : comm e0 f0 = h0)
    (ht_eq : comm (((1 : ℂ) / 2) • comm t e0) f0 - ((1 : ℂ) / 2) • (h0 ^ 2) = t)
    (hxp_00 : comm (((1 : ℂ) / 2) • comm t e0) e0 = e0 * e0)
    (hxm_00 : comm (-(((1 : ℂ) / 2) • comm t f0)) f0 = -(f0 * f0))
    (hh1_h2 : comm (recH e0 f0 t 1) (recH e0 f0 t 2) = 0) :
    (∀ k l, stepHXP e0 f0 t k l = 0 ∧ stepHXM e0 f0 t k l = 0) ∧
    (∀ k l, comm (recXP e0 t k) (recXM f0 t l) = recH e0 f0 t (k + l)) ∧
    (∀ k l, dXP e0 t k l = 0) ∧ (∀ k l, dXM f0 t k l = 0) := by
  have hh1 (m : ℕ) : comm (recH e0 f0 t 1) (recH e0 f0 t m) = 0 :=
    comm_recH_all e0 f0 h0 t hh0_t hh0_e0 hh0_f0 he0_f0 ht_eq hxp_00 hxm_00 hh1_h2 1 m
  obtain ⟨_, _, hd_xp, hd_xm⟩ :=
    stepH_one_and_d_all e0 f0 h0 t hh0_t hh0_e0 hh0_f0 he0_f0 ht_eq hxp_00 hxm_00 (hh1 2)
  have h_xf : ∀ l k, comm (recXP e0 t k) (recXM f0 t l) = recH e0 f0 t (k + l) := by
    intro l; induction l with
    | zero => intro k; rfl
    | succ l ihl =>
      intro k
      rw [comm_recXP_recXM_step e0 f0 h0 t hh0_t hh0_e0 hh0_f0 ht_eq k l (ihl k) (hh1 (k + l)),
        ihl (k + 1)]
      simp only [Nat.add_succ, Nat.succ_add]
  have h_steps : ∀ k l, stepHXP e0 f0 t k l = 0 ∧ stepHXM e0 f0 t k l = 0 := by
    intro k
    have hk0_xp : stepHXP e0 f0 t k 0 = 0 := by
      have hc : comm (dXP e0 t k 0) f0 = 0 := by rw [hd_xp k 0, comm_zero_left]
      rwa [comm_dXP_f0_sum, stepHXP_zero e0 f0 h0 t hh0_t hh0_e0 he0_f0 ht_eq k, add_zero] at hc
    have hk0_xm : stepHXM e0 f0 t k 0 = 0 := by
      have hc : comm (dXM f0 t k 0) e0 = 0 := by rw [hd_xm k 0, comm_zero_left]
      rwa [comm_dXM_e0_sum e0 f0 t k 0 (flip_xf_zero e0 f0 t k (h_xf k 0))
          (flip_xf_zero e0 f0 t (k + 1) (h_xf (k + 1) 0))
          (flip_xf_zero e0 f0 t 0 (by simp only [recH, recXP, recXM, he0_f0]))
          (flip_xf_zero e0 f0 t 1 (h_xf 1 0)),
        stepHXM_zero e0 f0 h0 t hh0_t hh0_f0 he0_f0 ht_eq k, add_zero, neg_eq_zero] at hc
    intro l; induction l with
    | zero => exact ⟨hk0_xp, hk0_xm⟩
    | succ l ihl =>
      refine ⟨?_, ?_⟩
      · rw [← stepHXP_step_sum e0 f0 h0 t hh0_t hh0_e0 hh0_f0 ht_eq k l
            (hh1 k) (hh1 (k + 1)), ihl.1, comm_zero_right, smul_zero]
      · rw [← stepHXM_step_sum e0 f0 h0 t hh0_t hh0_e0 hh0_f0 ht_eq k l
            (hh1 k) (hh1 (k + 1)), ihl.2, comm_zero_right, smul_zero, neg_zero]
  exact ⟨h_steps, fun k l ↦ h_xf l k, hd_xp, hd_xm⟩

end LiftHelpers

/-- Universal lifting homomorphism from the four low-degree generators
$e_0, f_0, h_0$, and $t = h_1 - \frac{1}{2} h_0^2$ of $Y(\mathfrak{sl}_2)$ into any
associative complex algebra `B` satisfying the finite Levendorskii–Guay relations. -/
noncomputable def liftSl2FromLow {B : Type v} [Ring B] [Algebra ℂ B] (e0 f0 h0 t : B)
    (hh0_t : h0 * t = t * h0)
    (hh0_e0 : h0 * e0 - e0 * h0 = (2 : ℂ) • e0)
    (hh0_f0 : h0 * f0 - f0 * h0 = -(2 : ℂ) • f0)
    (he0_f0 : e0 * f0 - f0 * e0 = h0)
    (ht_eq :
      (((1 : ℂ) / 2) • (t * e0 - e0 * t)) * f0 -
        f0 * (((1 : ℂ) / 2) • (t * e0 - e0 * t)) - ((1 : ℂ) / 2) • h0 ^ 2 = t)
    (he1_e0 :
      (((1 : ℂ) / 2) • (t * e0 - e0 * t)) * e0 -
        e0 * (((1 : ℂ) / 2) • (t * e0 - e0 * t)) = e0 ^ 2)
    (hf1_f0 :
      (-(((1 : ℂ) / 2) • (t * f0 - f0 * t))) * f0 -
        f0 * (-(((1 : ℂ) / 2) • (t * f0 - f0 * t))) = -(f0 ^ 2))
    (hh1_h2 :
      let e1 := ((1 : ℂ) / 2) • (t * e0 - e0 * t)
      let e2 := ((1 : ℂ) / 2) • (t * e1 - e1 * t)
      let h1 := e1 * f0 - f0 * e1
      let h2 := e2 * f0 - f0 * e2
      h1 * h2 = h2 * h1) :
    YangianSl2 →ₐ[ℂ] B :=
  have hh0_t' : comm h0 t = 0 := sub_eq_zero.mpr hh0_t
  have hh0_f0' : comm h0 f0 = -((2 : ℂ) • f0) := by rwa [← neg_smul]
  have he1_e0' : comm (((1 : ℂ) / 2) • comm t e0) e0 = e0 * e0 := by rwa [← sq]
  have hf1_f0' : comm (-(((1 : ℂ) / 2) • comm t f0)) f0 = -(f0 * f0) := by rwa [← sq]
  have hh1_h2' : comm (recH e0 f0 t 1) (recH e0 f0 t 2) = 0 := sub_eq_zero.mpr hh1_h2
  let hrels :=
    comm_recH_rels e0 f0 h0 t hh0_t' hh0_e0 hh0_f0' he0_f0 ht_eq he1_e0' hf1_f0' hh1_h2'
  liftSl2 (recXP e0 t) (recXM f0 t) (recH e0 f0 t)
    (fun r s ↦ sub_eq_zero.mp
      (comm_recH_all e0 f0 h0 t hh0_t' hh0_e0 hh0_f0' he0_f0 ht_eq he1_e0' hf1_f0'
        hh1_h2' r s))
    (fun s ↦ by
      rw [show recH e0 f0 t 0 = h0 from he0_f0]
      exact comm_h0_recXP e0 h0 t hh0_t' hh0_e0 s)
    (fun s ↦ by
      rw [show recH e0 f0 t 0 = h0 from he0_f0, neg_smul]
      exact comm_h0_recXM f0 h0 t hh0_t' hh0_f0' s)
    (fun r s ↦ sub_eq_zero.mp (hrels.1 r s).1)
    (fun r s ↦ eq_neg_of_add_eq_zero_left (hrels.1 r s).2)
    hrels.2.1
    (fun r s ↦ sub_eq_zero.mp (hrels.2.2.1 r s))
    (fun r s ↦ eq_neg_of_add_eq_zero_left (hrels.2.2.2 r s))

section LowGeneratorSimps

variable {B : Type v} [Ring B] [Algebra ℂ B] (e0 f0 h0 t : B)
  (hh0_t hh0_e0 hh0_f0 he0_f0 ht_eq he1_e0 hf1_f0 hh1_h2)

@[simp]
theorem liftSl2FromLow_sl2E_zero :
    liftSl2FromLow e0 f0 h0 t hh0_t hh0_e0 hh0_f0 he0_f0 ht_eq he1_e0 hf1_f0 hh1_h2
      (sl2E 0) = e0 := by
  simp only [liftSl2FromLow, liftSl2_sl2E, recXP]

@[simp]
theorem liftSl2FromLow_sl2F_zero :
    liftSl2FromLow e0 f0 h0 t hh0_t hh0_e0 hh0_f0 he0_f0 ht_eq he1_e0 hf1_f0 hh1_h2
      (sl2F 0) = f0 := by
  simp only [liftSl2FromLow, liftSl2_sl2F, recXM]

@[simp]
theorem liftSl2FromLow_sl2H_zero :
    liftSl2FromLow e0 f0 h0 t hh0_t hh0_e0 hh0_f0 he0_f0 ht_eq he1_e0 hf1_f0 hh1_h2
      (sl2H 0) = h0 := by
  simp only [liftSl2FromLow, liftSl2_sl2H, recH, recXP, he0_f0]

@[simp]
theorem liftSl2FromLow_sl2E_one :
    liftSl2FromLow e0 f0 h0 t hh0_t hh0_e0 hh0_f0 he0_f0 ht_eq he1_e0 hf1_f0 hh1_h2
      (sl2E 1) = ((1 : ℂ) / 2) • (t * e0 - e0 * t) := by
  simp only [liftSl2FromLow, liftSl2_sl2E, recXP]

@[simp]
theorem liftSl2FromLow_sl2F_one :
    liftSl2FromLow e0 f0 h0 t hh0_t hh0_e0 hh0_f0 he0_f0 ht_eq he1_e0 hf1_f0 hh1_h2
      (sl2F 1) = -(((1 : ℂ) / 2) • (t * f0 - f0 * t)) := by
  simp only [liftSl2FromLow, liftSl2_sl2F, recXM]

@[simp]
theorem liftSl2FromLow_sl2H_one :
    liftSl2FromLow e0 f0 h0 t hh0_t hh0_e0 hh0_f0 he0_f0 ht_eq he1_e0 hf1_f0 hh1_h2
      (sl2H 1) = t + ((1 : ℂ) / 2) • h0 ^ 2 := by
  simp only [liftSl2FromLow, liftSl2_sl2H, recH, recXP]
  exact sub_eq_iff_eq_add.mp ht_eq

end LowGeneratorSimps

end LowGeneratorLift

end Yangian
