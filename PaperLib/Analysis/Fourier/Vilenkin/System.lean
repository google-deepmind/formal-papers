/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Fourier.Vilenkin.Basic
public import PaperLib.Analysis.Vilenkin.Group
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Topology.Metrizable.Basic

/-!
# Generalized Rademacher Functions, Vilenkin Systems, Completeness, and Dirichlet Kernels

Harmonic analysis on Vilenkin groups $G_m = \prod_{k \in \mathbb{N}} \mathbb{Z}/m_k\mathbb{Z}$
under standard Lean axioms (`PaperLib.Vilenkin` and `PaperLib.MeasureTheory`).

## Main definitions

* `PaperLib.Vilenkin.{rademacher, vilenkinFun, vilenkinL2, vilenkinHilbertBasis, fourierCoeff,
  partialSum, fejerMean, dirichletKernel}`; `PaperLib.MeasureTheory.{vilenkinRademacher,
  vilenkinSeqChar, vilenkinCoeff, vilenkinPartialSum, vilenkinDirichlet, IsVilenkinPoly}`.

## Main results

* `PaperLib.Vilenkin.{integral_vilenkinFun_mul_conj, orthonormal_vilenkinL2,
  sum_vilenkinFun_mul_conj_radix, orthogonal_span_range_vilenkinL2_eq_bot,
  partialSum_eq_integral_dirichletKernel, integral_norm_partialSum_le, dirichletKernel_radix,
  dirichletKernel_digit_decomp}`; `PaperLib.MeasureTheory.{integral_vilenkinSeqChar_mul_conj,
  ae_eq_zero_of_forall_vilenkinCoeff_eq_zero, vilenkinPoly_dense_Lp,
  vilenkinDirichlet_vilenkinBase, vilenkinDirichlet_eq}`.

## References

* Golubov–Efimov–Skvortsov (1991), DOI: 10.1007/978-94-011-3288-6; Persson–Tephnadze–Weisz (2022),
  DOI: 10.1007/978-3-031-14459-2; Taibleson (2015), DOI: 10.1515/9781400871339; Paley (1932),
  DOI: 10.1112/plms/s2-34.1.241; Fine (1949), DOI: 10.1090/s0002-9947-1949-0032833-2; Chrestenson
  (1955), DOI: 10.2140/pjm.1955.5.17; Watari (1958, 1964), DOI: 10.2748/tmj/1178244661,
  10.2748/tmj/1178243670; Gosselin (1973), DOI: 10.1090/s0002-9947-1973-0352883-x; Young (1976),
  DOI: 10.1090/s0002-9947-1976-0394022-8; Gát (1993), DOI: 10.1007/bf01872107.
* I. Blahota, K. Nagy, L. E. Persson, G. Tephnadze, *A sharp boundedness result for restricted
  maximal operators of Vilenkin-Fourier series on martingale Hardy spaces*, arXiv:1802.07761
  (2018) (CC0 1.0).
-/

public section

namespace PaperLib

namespace Vilenkin

open Filter Set
open _root_.MeasureTheory hiding cylinder
open _root_.Vilenkin hiding Group
open scoped BigOperators ENNReal InnerProductSpace

/-- Generalized Rademacher function `r_k(x) = exp(2πi x_k / m_k)`. -/
noncomputable def rademacher (m : ℕ → ℕ) (k : ℕ) (x : _root_.Vilenkin.Group m) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ((x k).val : ℂ) / (m k : ℂ))

/-- The `n`-th Vilenkin function `\psi_n(x) = \prod_{k \le \log_2 n} r_k(x)^{n_k}`. -/
noncomputable def vilenkinFun (m : ℕ → ℕ) (n : ℕ) (x : _root_.Vilenkin.Group m) : ℂ :=
  ∏ k ∈ Finset.range (Nat.log 2 n + 1), rademacher m k x ^ digit m n k

/-- The `n`-th Vilenkin Dirichlet kernel `D_n(x) = \sum_{k < n} \psi_k(x)`. -/
noncomputable def dirichletKernel (m : ℕ → ℕ) (n : ℕ) (x : _root_.Vilenkin.Group m) : ℂ :=
  ∑ k ∈ Finset.range n, vilenkinFun m k x

section
variable (m : ℕ → ℕ)

theorem rademacher_eq_stdAddChar (k : ℕ) [NeZero (m k)] (x : _root_.Vilenkin.Group m) :
    rademacher m k x = ZMod.stdAddChar (x k) := by
  rw [rademacher]; conv_rhs => rw [← ZMod.natCast_zmod_val (x k)]
  rw [show ((x k).val : ZMod (m k)) = (((x k).val : ℤ) : ZMod (m k)) by rw [Int.cast_natCast],
    ZMod.stdAddChar_coe]; push_cast; rfl

theorem rademacher_basisElem_of_ne {j k : ℕ} (hjk : j ≠ k) :
    rademacher m j (basisElem m k) = 1 := by simp [rademacher, basisElem_apply_of_ne m hjk]

section
variable (k : ℕ) (x : _root_.Vilenkin.Group m)

theorem rademacher_def : rademacher m k x =
    Complex.exp (2 * Real.pi * Complex.I * ((x k).val : ℂ) / (m k : ℂ)) := by rfl

@[simp, grind =] theorem rademacher_zero_arg : rademacher m k 0 = 1 := by simp [rademacher_def]

theorem norm_rademacher : ‖rademacher m k x‖ = 1 := by
  rw [rademacher_def, show 2 * (Real.pi : ℂ) * Complex.I * ((x k).val : ℂ) / (m k : ℂ) =
    ((2 * Real.pi * ((x k).val : ℝ) / (m k : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

theorem rademacher_ne_zero : rademacher m k x ≠ 0 := Complex.exp_ne_zero _

theorem star_rademacher_eq_inv : star (rademacher m k x) = (rademacher m k x)⁻¹ := by
  rw [Complex.star_def, ← Complex.inv_eq_conj (norm_rademacher m k x)]

@[fun_prop] theorem continuous_rademacher : Continuous (rademacher m k) :=
  (continuous_of_discreteTopology : Continuous fun a : ZMod (m k) ↦ Complex.exp
    (2 * Real.pi * Complex.I * (a.val : ℂ) / (m k : ℂ))).comp (continuous_apply k)

@[fun_prop] theorem measurable_rademacher : Measurable (rademacher m k) :=
  (Measurable.of_discrete : Measurable fun a : ZMod (m k) ↦ Complex.exp
    (2 * Real.pi * Complex.I * (a.val : ℂ) / (m k : ℂ))).comp (measurable_pi_apply k)

theorem dependsOn_rademacher : DependsOn (rademacher m k) (Finset.range (k + 1)) := fun _ _ h ↦ by
  rw [rademacher_def, rademacher_def, h k (Finset.mem_coe.2 (Finset.mem_range.2 k.lt_succ_self))]

theorem rademacher_basisElem_self :
    rademacher m k (basisElem m k) = Complex.exp (2 * Real.pi * Complex.I / (m k : ℂ)) := by
  rw [rademacher_def, basisElem_apply_self]
  rcases Nat.lt_trichotomy (m k) 1 with h0 | h1 | h2
  · simp [Nat.lt_one_iff.1 h0]
  · simp [h1, show (1 : ZMod (m k)).val = 0 by rw [h1]; exact (ZMod.val_eq_zero _).2 rfl,
      Complex.exp_two_pi_mul_I]
  · have : Fact (1 < m k) := ⟨h2⟩; rw [ZMod.val_one]; simp

theorem dirichletKernel_two_mul_radix_sub :
    dirichletKernel m (2 * radix m k) x - dirichletKernel m (radix m k) x =
      ∑ j ∈ Finset.Ico (radix m k) (2 * radix m k), vilenkinFun m j x := by
  rw [dirichletKernel, dirichletKernel, Finset.sum_Ico_eq_sub _ (by omega)]

end

section
variable (n : ℕ) (x : _root_.Vilenkin.Group m)

theorem vilenkinFun_def : vilenkinFun m n x =
    ∏ k ∈ Finset.range (Nat.log 2 n + 1), rademacher m k x ^ digit m n k := by rfl

@[simp, grind =] theorem vilenkinFun_zero : vilenkinFun m 0 x = 1 := by simp [vilenkinFun_def]

@[simp, grind =] theorem vilenkinFun_zero_arg : vilenkinFun m n 0 = 1 := by simp [vilenkinFun_def]

theorem norm_vilenkinFun : ‖vilenkinFun m n x‖ = 1 := by
  rw [vilenkinFun_def, norm_prod]
  exact Finset.prod_eq_one fun _ _ ↦ by rw [norm_pow, norm_rademacher, one_pow]

theorem vilenkinFun_ne_zero : vilenkinFun m n x ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun k _ ↦ pow_ne_zero _ (rademacher_ne_zero m k x)

theorem star_vilenkinFun_eq_inv : star (vilenkinFun m n x) = (vilenkinFun m n x)⁻¹ := by
  rw [Complex.star_def, ← Complex.inv_eq_conj (norm_vilenkinFun m n x)]

@[fun_prop] theorem continuous_vilenkinFun : Continuous (vilenkinFun m n) :=
  continuous_finsetProd _ fun k _ ↦ (continuous_rademacher m k).pow (digit m n k)

@[fun_prop] theorem measurable_vilenkinFun : Measurable (vilenkinFun m n) :=
  Finset.measurable_prod _ fun k _ ↦ (measurable_rademacher m k).pow_const (digit m n k)

theorem dirichletKernel_def :
    dirichletKernel m n x = ∑ k ∈ Finset.range n, vilenkinFun m k x := by rfl

@[simp] theorem dirichletKernel_zero : dirichletKernel m 0 x = 0 := by simp [dirichletKernel_def]

@[simp] theorem dirichletKernel_one : dirichletKernel m 1 x = 1 := by simp [dirichletKernel_def]

@[fun_prop] theorem continuous_dirichletKernel : Continuous (dirichletKernel m n) :=
  continuous_finsetSum _ fun k _ ↦ continuous_vilenkinFun m k

@[fun_prop] theorem measurable_dirichletKernel : Measurable (dirichletKernel m n) :=
  Finset.measurable_sum _ fun k _ ↦ measurable_vilenkinFun m k

end

end

section
variable {m : ℕ → ℕ} {k : ℕ} (hk : 0 < m k) (x : _root_.Vilenkin.Group m)
include hk

theorem rademacher_add (y : _root_.Vilenkin.Group m) :
    rademacher m k (x + y) = rademacher m k x * rademacher m k y := by
  have : NeZero (m k) := ⟨hk.ne'⟩
  simp only [rademacher_eq_stdAddChar, Pi.add_apply, AddChar.map_add_eq_mul]

theorem rademacher_neg : rademacher m k (-x) = (rademacher m k x)⁻¹ := by
  have : NeZero (m k) := ⟨hk.ne'⟩
  simp only [rademacher_eq_stdAddChar, Pi.neg_apply, AddChar.map_neg_eq_inv]

theorem star_rademacher : star (rademacher m k x) = rademacher m k (-x) := by
  rw [star_rademacher_eq_inv, rademacher_neg hk]

theorem rademacher_sub (y : _root_.Vilenkin.Group m) :
    rademacher m k (x - y) = rademacher m k x * star (rademacher m k y) := by
  rw [sub_eq_add_neg, rademacher_add hk, star_rademacher hk]

theorem rademacher_pow_base : rademacher m k x ^ m k = 1 := by
  have : NeZero (m k) := ⟨hk.ne'⟩
  rw [rademacher_eq_stdAddChar, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul,
    ZMod.natCast_self, zero_mul, AddChar.map_zero_eq_one]

end

theorem rademacher_eq_one_of_mem_zeroCylinder {m : ℕ → ℕ} {k : ℕ} {x : _root_.Vilenkin.Group m}
    (hx : x ∈ zeroCylinder m (k + 1)) : rademacher m k x = 1 := by
  simp [rademacher_def, mem_zeroCylinder_iff.1 hx k (Nat.lt_succ_self k)]

private lemma sum_range_mul_radix {α : Type*} [AddCommMonoid α] (f : ℕ → α) (s M : ℕ) :
    ∑ n ∈ Finset.range (s * M), f n =
      ∑ k ∈ Finset.range s, ∑ r ∈ Finset.range M, f (r + k * M) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, Finset.sum_range_succ, ih]
    exact congrArg _ (Finset.sum_congr rfl fun _ _ ↦ by rw [add_comm])

private lemma sum_range_stdAddChar_mul (N : ℕ) [NeZero N] (c : ZMod N) :
    ∑ s ∈ Finset.range N, ZMod.stdAddChar ((s : ZMod N) * c) = if c = 0 then (N : ℂ) else 0 := by
  rw [show ∑ s ∈ Finset.range N, ZMod.stdAddChar ((s : ZMod N) * c) =
      ∑ t : ZMod N, ZMod.stdAddChar (t * c) from
    Finset.sum_bij (fun s _ ↦ (s : ZMod N)) (fun _ _ ↦ Finset.mem_univ _) (fun _ h₁ _ h₂ h ↦ by
      have hv := congrArg ZMod.val h
      rwa [ZMod.val_natCast_of_lt (Finset.mem_range.1 h₁),
        ZMod.val_natCast_of_lt (Finset.mem_range.1 h₂)] at hv)
      (fun t _ ↦ ⟨t.val, Finset.mem_range.2 (ZMod.val_lt t), ZMod.natCast_zmod_val t⟩)
      fun _ _ ↦ rfl]
  split_ifs with hc
  · simp [hc]
  · rw [show ∑ t : ZMod N, ZMod.stdAddChar (t * c) =
      ∑ t : ZMod N, (ZMod.stdAddChar (N := N)).mulShift c t from
        Finset.sum_congr rfl fun _ _ ↦ by rw [AddChar.mulShift_apply, mul_comm]]
    exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar N hc)

private lemma stdAddChar_pow_mul_star_pow {N : ℕ} [NeZero N] (a b : ZMod N) (p q : ℕ) :
    ZMod.stdAddChar a ^ p * star (ZMod.stdAddChar b ^ q) =
      ZMod.stdAddChar ((p : ZMod N) * a - (q : ZMod N) * b) := by
  have hn : ‖ZMod.stdAddChar b‖ = 1 := by
    rw [ZMod.stdAddChar_apply]; exact (ZMod.toCircle b).norm_coe
  rw [star_pow, Complex.star_def, ← Complex.inv_eq_conj hn, ← AddChar.map_neg_eq_inv,
    ← AddChar.map_nsmul_eq_pow, ← AddChar.map_nsmul_eq_pow, ← AddChar.map_add_eq_mul,
    nsmul_eq_mul, nsmul_eq_mul, mul_neg, sub_eq_add_neg]

private lemma sum_range_stdAddChar_pow_mul_conj (N : ℕ) [NeZero N] {q₁ q₂ : ℕ}
    (hq₁ : q₁ < N) (hq₂ : q₂ < N) :
    ∑ a ∈ Finset.range N, ZMod.stdAddChar (a : ZMod N) ^ q₁ *
      star (ZMod.stdAddChar (a : ZMod N) ^ q₂) = if q₁ = q₂ then (N : ℂ) else 0 := by
  rw [Finset.sum_congr rfl fun (a : ℕ) _ ↦ show ZMod.stdAddChar (a : ZMod N) ^ q₁ *
      star (ZMod.stdAddChar (a : ZMod N) ^ q₂) =
      ZMod.stdAddChar ((a : ZMod N) * ((q₁ : ZMod N) - (q₂ : ZMod N))) by
        rw [stdAddChar_pow_mul_star_pow]; congr 1; ring,
    sum_range_stdAddChar_mul]
  have hiff : ((q₁ : ZMod N) - (q₂ : ZMod N) = 0) ↔ q₁ = q₂ := by
    rw [sub_eq_zero]; exact ⟨fun h ↦ by
      have hv := congrArg ZMod.val h
      rwa [ZMod.val_natCast_of_lt hq₁, ZMod.val_natCast_of_lt hq₂] at hv, fun h ↦ by rw [h]⟩
  simp [hiff]

private lemma sum_range_rademacher_pow_mul_conj {m : ℕ → ℕ} {k : ℕ} (hk : 0 < m k)
    (x y : _root_.Vilenkin.Group m) :
    ∑ s ∈ Finset.range (m k), rademacher m k x ^ s * star (rademacher m k y ^ s) =
      if x k = y k then (m k : ℂ) else 0 := by
  have : NeZero (m k) := ⟨hk.ne'⟩
  rw [Finset.sum_congr rfl fun (s : ℕ) _ ↦ show rademacher m k x ^ s * star (rademacher m k y ^ s) =
      ZMod.stdAddChar ((s : ZMod (m k)) * (x k - y k)) by
        rw [rademacher_eq_stdAddChar, rademacher_eq_stdAddChar, stdAddChar_pow_mul_star_pow]
        congr 1; ring,
    sum_range_stdAddChar_mul]; simp only [sub_eq_zero]

section
variable {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
include hm

theorem vilenkinFun_eq_prod_of_lt {n N : ℕ} (hn : n < radix m N) (x : _root_.Vilenkin.Group m) :
    vilenkinFun m n x = ∏ k ∈ Finset.range N, rademacher m k x ^ digit m n k := by
  have hmpos : ∀ k, 0 < m k := fun k ↦ by have := hm k; omega
  rw [vilenkinFun_def, Finset.prod_subset (Finset.range_mono (le_max_left (Nat.log 2 n + 1) N))
    fun k _ hknot ↦ by
      have hk : Nat.log 2 n + 1 ≤ k := by simpa [Finset.mem_range] using hknot
      rw [digit_eq_zero_of_lt (lt_of_lt_of_le (lt_of_lt_of_le
        (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) n)
        (Nat.pow_le_pow_right (by norm_num) hk)) (two_pow_le_radix hm k)), pow_zero],
    ← Finset.prod_subset (Finset.range_mono (le_max_right (Nat.log 2 n + 1) N))
    fun k _ hknot ↦ by
      rw [digit_eq_zero_of_lt (lt_of_lt_of_le hn (radix_le_radix hmpos
        (by simpa [Finset.mem_range] using hknot))), pow_zero]]

theorem vilenkinFun_add_mul_radix {n s k : ℕ} (hn : n < radix m k) (hs : s < m k)
    (x : _root_.Vilenkin.Group m) :
    vilenkinFun m (n + s * radix m k) x = rademacher m k x ^ s * vilenkinFun m n x := by
  have hmpos : ∀ j, 0 < m j := fun j ↦ by have := hm j; omega
  rw [vilenkinFun_eq_prod_of_lt hm (by rw [radix_succ]; nlinarith), Finset.prod_range_succ,
    digit_add_mul_radix_self hmpos hn hs, mul_comm, vilenkinFun_eq_prod_of_lt hm hn]
  exact congrArg _ (Finset.prod_congr rfl fun j hj ↦ by
    rw [digit_add_mul_radix_of_lt hmpos hn hs (Finset.mem_range.1 hj)])

theorem vilenkinFun_mul_radix {s k : ℕ} (hs : s < m k) (x : _root_.Vilenkin.Group m) :
    vilenkinFun m (s * radix m k) x = rademacher m k x ^ s := by
  simpa [vilenkinFun_zero] using
    vilenkinFun_add_mul_radix hm (radix_pos (fun j ↦ by have := hm j; omega) k) hs x

theorem vilenkinFun_radix (k : ℕ) (x : _root_.Vilenkin.Group m) :
    vilenkinFun m (radix m k) x = rademacher m k x := by
  simpa using vilenkinFun_mul_radix hm (s := 1) (k := k) (by have := hm k; omega) x

theorem vilenkinFun_add (n : ℕ) (x y : _root_.Vilenkin.Group m) :
    vilenkinFun m n (x + y) = vilenkinFun m n x * vilenkinFun m n y := by
  simp only [vilenkinFun_def, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun k _ ↦ by rw [rademacher_add (by have := hm k; omega), mul_pow]

theorem vilenkinFun_neg (n : ℕ) (x : _root_.Vilenkin.Group m) :
    vilenkinFun m n (-x) = (vilenkinFun m n x)⁻¹ := by
  rw [vilenkinFun_def, vilenkinFun_def, ← Finset.prod_inv_distrib]
  exact Finset.prod_congr rfl fun k _ ↦ by rw [rademacher_neg (by have := hm k; omega), inv_pow]

theorem star_vilenkinFun (n : ℕ) (x : _root_.Vilenkin.Group m) :
    star (vilenkinFun m n x) = vilenkinFun m n (-x) := by
  rw [star_vilenkinFun_eq_inv, vilenkinFun_neg hm]

theorem vilenkinFun_sub (n : ℕ) (x y : _root_.Vilenkin.Group m) :
    vilenkinFun m n (x - y) = vilenkinFun m n x * star (vilenkinFun m n y) := by
  rw [sub_eq_add_neg, vilenkinFun_add hm, star_vilenkinFun hm]

theorem memLp_vilenkinFun (n : ℕ) (p : ℝ≥0∞) : MemLp (vilenkinFun m n) p (haarMeasure m hm) :=
  MemLp.of_bound (measurable_vilenkinFun m n).aestronglyMeasurable 1
    (ae_of_all _ fun x ↦ (norm_vilenkinFun m n x).le)

theorem dependsOn_vilenkinFun {n N : ℕ} (hn : n < radix m N) :
    DependsOn (vilenkinFun m n) (Finset.range N) := fun _ _ hxy ↦ by
  rw [vilenkinFun_eq_prod_of_lt hm hn, vilenkinFun_eq_prod_of_lt hm hn]
  exact Finset.prod_congr rfl fun k hk ↦ by
    rw [rademacher_def, rademacher_def, hxy k (Finset.mem_coe.2 hk)]

theorem vilenkinFun_eq_one_of_mem_zeroCylinder {n N : ℕ} (hn : n < radix m N)
    {x : _root_.Vilenkin.Group m} (hx : x ∈ zeroCylinder m N) : vilenkinFun m n x = 1 := by
  simpa using dependsOn_vilenkinFun hm hn (y := (0 : _root_.Vilenkin.Group m)) fun k hk ↦
    mem_zeroCylinder_iff.1 hx k (Finset.mem_range.1 (Finset.mem_coe.1 hk))

theorem vilenkinFun_const_on_cylinder {n N : ℕ} (hn : n < radix m N)
    {x y : _root_.Vilenkin.Group m} (hy : y ∈ cylinder m N x) :
    vilenkinFun m n y = vilenkinFun m n x :=
  dependsOn_vilenkinFun hm hn fun k hk ↦
    mem_cylinder_iff.1 hy k (Finset.mem_range.1 (Finset.mem_coe.1 hk))

private lemma integral_vilenkinFun_mul_conj_of_lt :
    ∀ {N n₁ n₂ : ℕ}, n₁ < radix m N → n₂ < radix m N →
      ∫ x, vilenkinFun m n₁ x * star (vilenkinFun m n₂ x) ∂haarMeasure m hm =
        if n₁ = n₂ then 1 else 0
  | 0, n₁, n₂, hn₁, hn₂ => by
    obtain rfl := Nat.lt_one_iff.1 (by simpa using hn₁)
    obtain rfl := Nat.lt_one_iff.1 (by simpa using hn₂); simp
  | N + 1, n₁, n₂, hn₁, hn₂ => by
    have hmpos : ∀ j, 0 < m j := fun j ↦ by have := hm j; omega
    have hMpos := radix_pos hmpos N; have : NeZero (m N) := ⟨(hmpos N).ne'⟩
    rw [radix_succ] at hn₁ hn₂
    set q₁ := n₁ / radix m N; set r₁ := n₁ % radix m N
    set q₂ := n₂ / radix m N; set r₂ := n₂ % radix m N
    have hq₁ : q₁ < m N := (Nat.div_lt_iff_lt_mul hMpos).2 hn₁
    have hq₂ : q₂ < m N := (Nat.div_lt_iff_lt_mul hMpos).2 hn₂
    have hr₁ : r₁ < radix m N := Nat.mod_lt n₁ hMpos
    have hr₂ : r₂ < radix m N := Nat.mod_lt n₂ hMpos
    have hn₁' : r₁ + q₁ * radix m N = n₁ := by rw [add_comm, mul_comm]; exact Nat.div_add_mod n₁ _
    have hn₂' : r₂ + q₂ * radix m N = n₂ := by rw [add_comm, mul_comm]; exact Nat.div_add_mod n₂ _
    rw [integral_eq_sum_succ_of_dependsOn_range hm fun _ _ hxy ↦ by
      rw [dependsOn_vilenkinFun hm (by rw [radix_succ]; exact hn₁) hxy,
        dependsOn_vilenkinFun hm (by rw [radix_succ]; exact hn₂) hxy],
      Finset.sum_congr rfl fun (a : ℕ) _ ↦ show (∫ x, vilenkinFun m n₁ (Function.update x N ↑a)
        * star (vilenkinFun m n₂ (Function.update x N ↑a)) ∂haarMeasure m hm) =
        (ZMod.stdAddChar (a : ZMod (m N)) ^ q₁ * star (ZMod.stdAddChar (a : ZMod (m N)) ^ q₂)) *
          ∫ x, vilenkinFun m r₁ x * star (vilenkinFun m r₂ x) ∂haarMeasure m hm by
        rw [← integral_const_mul]; refine integral_congr_ae (ae_of_all _ fun x ↦ ?_); dsimp only
        have hlow : ∀ r < radix m N, vilenkinFun m r (Function.update x N ↑a) = vilenkinFun m r x :=
          fun r hr ↦ dependsOn_vilenkinFun hm hr fun _ hk ↦
            Function.update_of_ne (Finset.mem_range.1 (Finset.mem_coe.1 hk)).ne _ x
        rw [← hn₁', ← hn₂', vilenkinFun_add_mul_radix hm hr₁ hq₁,
          vilenkinFun_add_mul_radix hm hr₂ hq₂, rademacher_eq_stdAddChar, Function.update_self,
          hlow r₁ hr₁, hlow r₂ hr₂, star_mul']; ring,
      ← Finset.sum_mul, integral_vilenkinFun_mul_conj_of_lt hr₁ hr₂, Complex.real_smul,
      Complex.ofReal_inv, Complex.ofReal_natCast, mul_left_comm,
      sum_range_stdAddChar_pow_mul_conj (m N) hq₁ hq₂]
    have hiff : n₁ = n₂ ↔ q₁ = q₂ ∧ r₁ = r₂ :=
      ⟨fun h ↦ by subst h; exact ⟨rfl, rfl⟩, fun ⟨hq, hr⟩ ↦ by rw [← hn₁', ← hn₂', hq, hr]⟩
    by_cases hq : q₁ = q₂ <;> by_cases hr : r₁ = r₂ <;>
      simp [hq, hr, hiff, Nat.cast_ne_zero.2 (hmpos N).ne']

/-- $L^2(G_m)$ orthonormality: `\int \psi_{n_1} \overline{\psi_{n_2}}\,d\mu = \delta_{n_1, n_2}`. -/
theorem integral_vilenkinFun_mul_conj (n₁ n₂ : ℕ) :
    ∫ x, vilenkinFun m n₁ x * star (vilenkinFun m n₂ x) ∂haarMeasure m hm =
      if n₁ = n₂ then 1 else 0 := by
  have hlt : ∀ k ≤ max n₁ n₂, k < radix m (max n₁ n₂ + 1) := fun k hk ↦
    lt_of_lt_of_le (lt_of_lt_of_le (by omega) (Nat.lt_pow_self (by norm_num : 1 < 2)).le)
      (two_pow_le_radix hm _)
  exact integral_vilenkinFun_mul_conj_of_lt hm
    (hlt n₁ (le_max_left _ _)) (hlt n₂ (le_max_right _ _))

/-- Reproducing kernel: `\sum_{n < M_N} \psi_n(x) \overline{\psi_n(y)} = M_N 1_{I_N(y)}(x)`. -/
theorem sum_vilenkinFun_mul_conj_radix :
    ∀ (N : ℕ) (x y : _root_.Vilenkin.Group m),
      ∑ n ∈ Finset.range (radix m N), vilenkinFun m n x * star (vilenkinFun m n y) =
        (cylinder m N y).indicator (fun _ ↦ (radix m N : ℂ)) x
  | 0, x, y => by simp
  | N + 1, x, y => by
    rw [radix_succ, sum_range_mul_radix _ (m N) (radix m N),
      Finset.sum_congr rfl fun s hs ↦ show (∑ r ∈ Finset.range (radix m N),
          vilenkinFun m (r + s * radix m N) x * star (vilenkinFun m (r + s * radix m N) y)) =
        (rademacher m N x ^ s * star (rademacher m N y ^ s)) *
          ∑ r ∈ Finset.range (radix m N), vilenkinFun m r x * star (vilenkinFun m r y) by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r hr ↦ by
          rw [vilenkinFun_add_mul_radix hm (Finset.mem_range.1 hr) (Finset.mem_range.1 hs),
            vilenkinFun_add_mul_radix hm (Finset.mem_range.1 hr) (Finset.mem_range.1 hs), star_mul']
          ring,
      ← Finset.sum_mul, sum_range_rademacher_pow_mul_conj (by have := hm N; omega),
      sum_vilenkinFun_mul_conj_radix N x y]
    have hmem : x ∈ cylinder m (N + 1) y ↔ x ∈ cylinder m N y ∧ x N = y N := by
      rw [cylinder_succ, Set.mem_inter_iff]; rfl
    by_cases hxc : x ∈ cylinder m N y <;> by_cases hxN : x N = y N <;> simp [hmem, hxc, hxN]

end

/-- The `n`-th Vilenkin function viewed as an element of `Lp ℂ 2 (haarMeasure m hm)`. -/
noncomputable def vilenkinL2 (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) (n : ℕ) :
    Lp ℂ 2 (haarMeasure m hm) := (memLp_vilenkinFun hm n 2).toLp (vilenkinFun m n)

/-- The `k`-th Vilenkin--Fourier coefficient `\widehat{f}(k) = \int f(x) \overline{\psi_k(x)}`. -/
noncomputable def fourierCoeff (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k)
    (f : _root_.Vilenkin.Group m → ℂ) (k : ℕ) : ℂ :=
  ∫ x, f x * star (vilenkinFun m k x) ∂haarMeasure m hm

/-- The `n`-th Vilenkin--Fourier partial sum `S_n f(x) = \sum_{k < n} \widehat{f}(k) \psi_k(x)`. -/
noncomputable def partialSum (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) (n : ℕ)
    (f : _root_.Vilenkin.Group m → ℂ) (x : _root_.Vilenkin.Group m) : ℂ :=
  ∑ k ∈ Finset.range n, fourierCoeff m hm f k * vilenkinFun m k x

/-- The `n`-th Vilenkin--Fejér mean `\sigma_n f(x) = n^{-1} \sum_{k < n} S_k f(x)`. -/
noncomputable def fejerMean (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) (n : ℕ)
    (f : _root_.Vilenkin.Group m → ℂ) (x : _root_.Vilenkin.Group m) : ℂ :=
  (n : ℂ)⁻¹ * ∑ k ∈ Finset.range n, partialSum m hm k f x

private lemma integrable_mul_star_vilenkinFun {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    {f : _root_.Vilenkin.Group m → ℂ} (hf : Integrable f (haarMeasure m hm)) (k : ℕ) :
    Integrable (fun x ↦ f x * star (vilenkinFun m k x)) (haarMeasure m hm) :=
  hf.mul_bdd ((continuous_star (R := ℂ)).measurable.comp
    (measurable_vilenkinFun m k)).aestronglyMeasurable
    (ae_of_all _ fun x ↦ by rw [norm_star, norm_vilenkinFun])

section
variable (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k)
include hm

theorem vilenkinL2_def (n : ℕ) :
    vilenkinL2 m hm n = (memLp_vilenkinFun hm n 2).toLp (vilenkinFun m n) := by rfl

theorem coeFn_vilenkinL2 (n : ℕ) :
    (vilenkinL2 m hm n : _root_.Vilenkin.Group m → ℂ) =ᵐ[haarMeasure m hm] vilenkinFun m n :=
  (memLp_vilenkinFun hm n 2).coeFn_toLp

theorem inner_vilenkinL2 (n₁ n₂ : ℕ) :
    ⟪vilenkinL2 m hm n₁, vilenkinL2 m hm n₂⟫_ℂ = if n₁ = n₂ then 1 else 0 := by
  have hae : (fun x ↦ ⟪(vilenkinL2 m hm n₁ x : ℂ), (vilenkinL2 m hm n₂ x : ℂ)⟫_ℂ)
      =ᵐ[haarMeasure m hm] fun x ↦ vilenkinFun m n₂ x * star (vilenkinFun m n₁ x) := by
    filter_upwards [coeFn_vilenkinL2 m hm n₁, coeFn_vilenkinL2 m hm n₂] with x hx₁ hx₂
    rw [hx₁, hx₂, RCLike.inner_apply, Complex.star_def, mul_comm]
  rw [L2.inner_def, integral_congr_ae hae, integral_vilenkinFun_mul_conj hm n₂ n₁]
  by_cases h : n₁ = n₂ <;> simp [h, eq_comm]

theorem orthonormal_vilenkinL2 : Orthonormal ℂ (vilenkinL2 m hm) :=
  (orthonormal_iff_ite (𝕜 := ℂ)).2 (inner_vilenkinL2 m hm)

theorem fourierCoeff_def (f : _root_.Vilenkin.Group m → ℂ) (k : ℕ) :
    fourierCoeff m hm f k = ∫ x, f x * star (vilenkinFun m k x) ∂haarMeasure m hm := by rfl

theorem fourierCoeff_smul (c : ℂ) (f : _root_.Vilenkin.Group m → ℂ) (k : ℕ) :
    fourierCoeff m hm (c • f) k = c * fourierCoeff m hm f k := by
  simp only [fourierCoeff_def, Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul]

theorem norm_fourierCoeff_le (f : _root_.Vilenkin.Group m → ℂ) (k : ℕ) :
    ‖fourierCoeff m hm f k‖ ≤ ∫ x, ‖f x‖ ∂haarMeasure m hm :=
  (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (ae_of_all _ fun _ ↦ by
    dsimp only; rw [norm_mul, norm_star, norm_vilenkinFun, mul_one]))

theorem fourierCoeff_vilenkinFun (n k : ℕ) :
    fourierCoeff m hm (vilenkinFun m n) k = if n = k then 1 else 0 :=
  integral_vilenkinFun_mul_conj hm n k

theorem partialSum_def (n : ℕ) (f : _root_.Vilenkin.Group m → ℂ) (x : _root_.Vilenkin.Group m) :
    partialSum m hm n f x =
      ∑ k ∈ Finset.range n, fourierCoeff m hm f k * vilenkinFun m k x := by rfl

@[simp] theorem partialSum_zero (f : _root_.Vilenkin.Group m → ℂ) (x : _root_.Vilenkin.Group m) :
    partialSum m hm 0 f x = 0 := by simp [partialSum_def]

theorem partialSum_smul (n : ℕ) (c : ℂ) (f : _root_.Vilenkin.Group m → ℂ)
    (x : _root_.Vilenkin.Group m) : partialSum m hm n (c • f) x = c * partialSum m hm n f x := by
  simp only [partialSum_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [fourierCoeff_smul, mul_assoc]

@[fun_prop] theorem continuous_partialSum (n : ℕ) (f : _root_.Vilenkin.Group m → ℂ) :
    Continuous (partialSum m hm n f) :=
  continuous_finsetSum _ fun k _ ↦ continuous_const.mul (continuous_vilenkinFun m k)

@[fun_prop] theorem measurable_partialSum (n : ℕ) (f : _root_.Vilenkin.Group m → ℂ) :
    Measurable (partialSum m hm n f) :=
  Finset.measurable_sum _ fun k _ ↦ measurable_const.mul (measurable_vilenkinFun m k)

theorem integrable_partialSum (n : ℕ) (f : _root_.Vilenkin.Group m → ℂ) :
    Integrable (partialSum m hm n f) (haarMeasure m hm) :=
  integrable_finsetSum _ fun k _ ↦ ((memLp_vilenkinFun hm k 1).integrable le_rfl).const_mul _

theorem fejerMean_def (n : ℕ) (f : _root_.Vilenkin.Group m → ℂ) (x : _root_.Vilenkin.Group m) :
    fejerMean m hm n f x = (n : ℂ)⁻¹ * ∑ k ∈ Finset.range n, partialSum m hm k f x := by rfl

@[simp] theorem fejerMean_zero (f : _root_.Vilenkin.Group m → ℂ) (x : _root_.Vilenkin.Group m) :
    fejerMean m hm 0 f x = 0 := by simp [fejerMean_def]

theorem fejerMean_smul (n : ℕ) (c : ℂ) (f : _root_.Vilenkin.Group m → ℂ)
    (x : _root_.Vilenkin.Group m) : fejerMean m hm n (c • f) x = c * fejerMean m hm n f x := by
  simp only [fejerMean_def, partialSum_smul, ← Finset.mul_sum]; ring

@[fun_prop] theorem continuous_fejerMean (n : ℕ) (f : _root_.Vilenkin.Group m → ℂ) :
    Continuous (fejerMean m hm n f) :=
  continuous_const.mul (continuous_finsetSum _ fun k _ ↦ continuous_partialSum m hm k f)

@[fun_prop] theorem measurable_fejerMean (n : ℕ) (f : _root_.Vilenkin.Group m → ℂ) :
    Measurable (fejerMean m hm n f) :=
  measurable_const.mul (Finset.measurable_sum _ fun k _ ↦ measurable_partialSum m hm k f)

theorem integrable_fejerMean (n : ℕ) (f : _root_.Vilenkin.Group m → ℂ) :
    Integrable (fejerMean m hm n f) (haarMeasure m hm) :=
  (integrable_finsetSum _ fun k _ ↦ integrable_partialSum m hm k f).const_mul _

theorem integrable_dirichletKernel (n : ℕ) :
    Integrable (dirichletKernel m n) (haarMeasure m hm) :=
  integrable_finsetSum _ fun k _ ↦ (memLp_vilenkinFun hm k 1).integrable le_rfl

end

section
variable {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
include hm

theorem sum_vilenkinFun_mul_conj_radix_of_mem {N : ℕ} {x y : _root_.Vilenkin.Group m}
    (hx : x ∈ cylinder m N y) : ∑ n ∈ Finset.range (radix m N),
      vilenkinFun m n x * star (vilenkinFun m n y) = (radix m N : ℂ) := by
  rw [sum_vilenkinFun_mul_conj_radix hm N x y, Set.indicator_of_mem hx]

theorem sum_vilenkinFun_mul_conj_radix_of_notMem {N : ℕ} {x y : _root_.Vilenkin.Group m}
    (hx : x ∉ cylinder m N y) : ∑ n ∈ Finset.range (radix m N),
      vilenkinFun m n x * star (vilenkinFun m n y) = 0 := by
  rw [sum_vilenkinFun_mul_conj_radix hm N x y, Set.indicator_of_notMem hx]

theorem sum_vilenkinFun_mul_conj_radix_eq_ite (N : ℕ) (x y : _root_.Vilenkin.Group m)
    [Decidable (x ∈ cylinder m N y)] : ∑ n ∈ Finset.range (radix m N),
      vilenkinFun m n x * star (vilenkinFun m n y) =
        if x ∈ cylinder m N y then (radix m N : ℂ) else 0 := by
  rw [sum_vilenkinFun_mul_conj_radix hm N x y, Set.indicator_apply]

section
variable {f g : _root_.Vilenkin.Group m → ℂ}

theorem fourierCoeff_add (hf : Integrable f (haarMeasure m hm))
    (hg : Integrable g (haarMeasure m hm)) (k : ℕ) :
    fourierCoeff m hm (f + g) k = fourierCoeff m hm f k + fourierCoeff m hm g k := by
  simpa only [fourierCoeff_def, Pi.add_apply, add_mul] using
    integral_add (integrable_mul_star_vilenkinFun hm hf k) (integrable_mul_star_vilenkinFun hm hg k)

theorem fourierCoeff_sub (hf : Integrable f (haarMeasure m hm))
    (hg : Integrable g (haarMeasure m hm)) (k : ℕ) :
    fourierCoeff m hm (f - g) k = fourierCoeff m hm f k - fourierCoeff m hm g k := by
  simpa only [fourierCoeff_def, Pi.sub_apply, sub_mul] using
    integral_sub (integrable_mul_star_vilenkinFun hm hf k) (integrable_mul_star_vilenkinFun hm hg k)

theorem fourierCoeff_congr_ae (hfg : f =ᵐ[haarMeasure m hm] g) (k : ℕ) :
    fourierCoeff m hm f k = fourierCoeff m hm g k :=
  integral_congr_ae (hfg.mono fun _ hx ↦ by dsimp only; rw [hx])

theorem fourierCoeff_eq_zero_of_subset_cylinder {N : ℕ} {z : _root_.Vilenkin.Group m}
    (hsupp : ∀ x ∉ cylinder m N z, f x = 0) (hmean : ∫ x, f x ∂haarMeasure m hm = 0)
    {k : ℕ} (hk : k < radix m N) : fourierCoeff m hm f k = 0 := by
  rw [fourierCoeff_def, show (fun x ↦ f x * star (vilenkinFun m k x)) =
    fun x ↦ star (vilenkinFun m k z) * f x from funext fun x ↦ by
      by_cases hx : x ∈ cylinder m N z
      · rw [vilenkinFun_const_on_cylinder hm hk hx, mul_comm]
      · rw [hsupp x hx, zero_mul, mul_zero], integral_const_mul, hmean, mul_zero]

theorem fourierCoeff_eq_zero_of_subset_zeroCylinder {N : ℕ}
    (hsupp : ∀ x ∉ zeroCylinder m N, f x = 0) (hmean : ∫ x, f x ∂haarMeasure m hm = 0)
    {k : ℕ} (hk : k < radix m N) : fourierCoeff m hm f k = 0 :=
  fourierCoeff_eq_zero_of_subset_cylinder hm (by simpa [zeroCylinder_def] using hsupp) hmean hk

theorem partialSum_add (n : ℕ) (hf : Integrable f (haarMeasure m hm))
    (hg : Integrable g (haarMeasure m hm)) (x : _root_.Vilenkin.Group m) :
    partialSum m hm n (f + g) x = partialSum m hm n f x + partialSum m hm n g x := by
  simp only [partialSum_def, fourierCoeff_add hm hf hg, add_mul, Finset.sum_add_distrib]

theorem partialSum_sub (n : ℕ) (hf : Integrable f (haarMeasure m hm))
    (hg : Integrable g (haarMeasure m hm)) (x : _root_.Vilenkin.Group m) :
    partialSum m hm n (f - g) x = partialSum m hm n f x - partialSum m hm n g x := by
  simp only [partialSum_def, fourierCoeff_sub hm hf hg, sub_mul, Finset.sum_sub_distrib]

theorem partialSum_congr_ae (n : ℕ) (hfg : f =ᵐ[haarMeasure m hm] g) (x : _root_.Vilenkin.Group m) :
    partialSum m hm n f x = partialSum m hm n g x :=
  Finset.sum_congr rfl fun k _ ↦ by rw [fourierCoeff_congr_ae hm hfg k]

theorem partialSum_eq_zero_of_forall_fourierCoeff_eq_zero {n : ℕ}
    (h : ∀ k < n, fourierCoeff m hm f k = 0) (x : _root_.Vilenkin.Group m) :
    partialSum m hm n f x = 0 :=
  Finset.sum_eq_zero fun k hk ↦ by rw [h k (Finset.mem_range.1 hk), zero_mul]

theorem fejerMean_add (n : ℕ) (hf : Integrable f (haarMeasure m hm))
    (hg : Integrable g (haarMeasure m hm)) (x : _root_.Vilenkin.Group m) :
    fejerMean m hm n (f + g) x = fejerMean m hm n f x + fejerMean m hm n g x := by
  simp only [fejerMean_def, partialSum_add hm _ hf hg, Finset.sum_add_distrib, mul_add]

theorem fejerMean_sub (n : ℕ) (hf : Integrable f (haarMeasure m hm))
    (hg : Integrable g (haarMeasure m hm)) (x : _root_.Vilenkin.Group m) :
    fejerMean m hm n (f - g) x = fejerMean m hm n f x - fejerMean m hm n g x := by
  simp only [fejerMean_def, partialSum_sub hm _ hf hg, Finset.sum_sub_distrib, mul_sub]

theorem fejerMean_congr_ae (n : ℕ) (hfg : f =ᵐ[haarMeasure m hm] g) (x : _root_.Vilenkin.Group m) :
    fejerMean m hm n f x = fejerMean m hm n g x := by
  simp only [fejerMean_def, partialSum_congr_ae hm _ hfg]

theorem partialSum_eq_integral_dirichletKernel (n : ℕ) (hf : Integrable f (haarMeasure m hm))
    (x : _root_.Vilenkin.Group m) :
    partialSum m hm n f x = ∫ y, f y * dirichletKernel m n (x - y) ∂haarMeasure m hm := by
  rw [partialSum_def, Finset.sum_congr rfl fun k _ ↦ show
      fourierCoeff m hm f k * vilenkinFun m k x =
        ∫ y, f y * vilenkinFun m k (x - y) ∂haarMeasure m hm by
      rw [fourierCoeff_def, ← integral_mul_const]
      exact integral_congr_ae (ae_of_all _ fun y ↦ by
        dsimp only; rw [vilenkinFun_sub hm k x y]; ring),
    ← integral_finsetSum _ fun k _ ↦ by
      simp_rw [vilenkinFun_sub hm, ← mul_assoc]
      exact integrable_mul_star_vilenkinFun hm (hf.mul_const _) k]
  exact integral_congr_ae (ae_of_all _ fun _ ↦ by
    dsimp only; rw [dirichletKernel_def, Finset.mul_sum])

end

theorem fourierCoeff_tsum {ι : Type*} [Countable ι] {g : ι → _root_.Vilenkin.Group m → ℂ}
    (hg_int : ∀ i, Integrable (g i) (haarMeasure m hm))
    (hg_sum : Summable fun i ↦ ∫ x, ‖g i x‖ ∂haarMeasure m hm) (k : ℕ) :
    fourierCoeff m hm (fun x ↦ ∑' i, g i x) k = ∑' i, fourierCoeff m hm (g i) k := by
  have hnorm : ∑' i, eLpNorm (g i) 1 (haarMeasure m hm) ≠ ∞ := by
    simp_rw [fun i ↦ eLpNorm_one_eq_lintegral_eNorm (hg_int i).aestronglyMeasurable,
      fun i ↦ (ofReal_integral_norm_eq_lintegral_eNorm (hg_int i)).symm]
    exact hg_sum.tsum_ofReal_ne_top
  rw [fourierCoeff_def, integral_congr_ae ((summable_norm_of_tsum_eLpNorm_ne_top
      (μ := haarMeasure m hm) le_rfl hnorm).mono fun _ hx ↦
        ((Summable.of_norm hx).tsum_mul_right _).symm),
    ← integral_tsum_of_summable_integral_norm
      (fun i ↦ integrable_mul_star_vilenkinFun hm (hg_int i) k)
      (hg_sum.congr fun i ↦ integral_congr_ae (ae_of_all _ fun _ ↦ by
        dsimp only; rw [norm_mul, norm_star, norm_vilenkinFun, mul_one]))]; rfl

theorem dependsOn_partialSum {n N : ℕ} (hn : n ≤ radix m N) (f : _root_.Vilenkin.Group m → ℂ) :
    DependsOn (partialSum m hm n f) (Finset.range N) := fun _ _ hxy ↦
  Finset.sum_congr rfl fun _ hk ↦ by
    rw [dependsOn_vilenkinFun hm (lt_of_lt_of_le (Finset.mem_range.1 hk) hn) hxy]

theorem dependsOn_dirichletKernel {n N : ℕ} (hn : n ≤ radix m N) :
    DependsOn (dirichletKernel m n) (Finset.range N) := fun _ _ hxy ↦
  Finset.sum_congr rfl fun _ hk ↦ by
    rw [dependsOn_vilenkinFun hm (lt_of_lt_of_le (Finset.mem_range.1 hk) hn) hxy]

/-- $L^1$ convolution bound `‖S_n f‖₁ ≤ ‖f‖₁ ‖D_n‖₁`. -/
theorem integral_norm_partialSum_le (n : ℕ) {f : _root_.Vilenkin.Group m → ℂ}
    (hf : Integrable f (haarMeasure m hm)) :
    ∫ x, ‖partialSum m hm n f x‖ ∂haarMeasure m hm ≤
      (∫ x, ‖f x‖ ∂haarMeasure m hm) * ∫ x, ‖dirichletKernel m n x‖ ∂haarMeasure m hm := by
  let μ := haarMeasure m hm
  have hsub : Measurable fun p : _root_.Vilenkin.Group m × _root_.Vilenkin.Group m ↦
      dirichletKernel m n (p.1 - p.2) := by
    simp_rw [dirichletKernel_def, vilenkinFun_sub hm]
    exact Finset.measurable_sum _ fun k _ ↦ ((measurable_vilenkinFun m k).comp measurable_fst).mul
      (continuous_star.measurable.comp ((measurable_vilenkinFun m k).comp measurable_snd))
  have hp : Integrable (Function.uncurry fun x y ↦ ‖f y‖ * ‖dirichletKernel m n (x - y)‖)
      (μ.prod μ) := ((hf.norm.const_mul (n : ℝ)).comp_snd μ).mono'
    (hf.aestronglyMeasurable.norm.comp_snd.mul hsub.norm.aestronglyMeasurable)
    (ae_of_all _ fun p ↦ by
      change ‖‖f p.2‖ * ‖dirichletKernel m n (p.1 - p.2)‖‖ ≤ (n : ℝ) * ‖f p.2‖
      rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)), mul_comm]
      exact mul_le_mul_of_nonneg_right
        (by rw [dirichletKernel_def]; exact (norm_sum_le _ _).trans (by simp [norm_vilenkinFun]))
        (norm_nonneg _))
  refine (integral_mono (integrable_partialSum m hm n f).norm hp.integral_prod_left fun x ↦ by
    rw [partialSum_eq_integral_dirichletKernel hm n hf x]
    exact (norm_integral_le_integral_norm _).trans_eq
      (integral_congr_ae (ae_of_all _ fun _ ↦ norm_mul _ _))).trans_eq ?_
  dsimp only [Function.uncurry]; rw [integral_integral_swap hp]
  exact (integral_congr_ae (ae_of_all _ fun y ↦ by
    rw [integral_const_mul]; congr 1
    rw [show (fun x ↦ ‖dirichletKernel m n (x - y)‖) = fun x ↦ ‖dirichletKernel m n ((-y) + x)‖ from
      funext fun _ ↦ by rw [sub_eq_add_neg, add_comm]]
    exact integral_add_left_eq_self hm (fun x ↦ ‖dirichletKernel m n x‖) (-y))).trans
    (integral_mul_const _ _)

theorem eLpNorm_partialSum_le (n : ℕ) {f : _root_.Vilenkin.Group m → ℂ}
    (hf : Integrable f (haarMeasure m hm)) :
    eLpNorm (partialSum m hm n f) 1 (haarMeasure m hm) ≤
      eLpNorm f 1 (haarMeasure m hm) * eLpNorm (dirichletKernel m n) 1 (haarMeasure m hm) := by
  have h : ∀ {g : _root_.Vilenkin.Group m → ℂ}, Integrable g (haarMeasure m hm) →
      eLpNorm g 1 (haarMeasure m hm) = ENNReal.ofReal (∫ x, ‖g x‖ ∂haarMeasure m hm) := fun hg ↦ by
    rw [eLpNorm_one_eq_lintegral_eNorm hg.aestronglyMeasurable,
      ofReal_integral_norm_eq_lintegral_eNorm hg]
  rw [h (integrable_partialSum m hm n f), h hf, h (integrable_dirichletKernel m hm n),
    ← ENNReal.ofReal_mul (integral_nonneg fun _ ↦ norm_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (integral_norm_partialSum_le hm n hf)

theorem dirichletKernel_radix (n : ℕ) (x : _root_.Vilenkin.Group m) :
    dirichletKernel m (radix m n) x = (zeroCylinder m n).indicator (fun _ ↦ (radix m n : ℂ)) x := by
  simpa [dirichletKernel_def, zeroCylinder_def] using sum_vilenkinFun_mul_conj_radix hm n x 0

theorem dirichletKernel_radix_of_mem {n : ℕ} {x : _root_.Vilenkin.Group m}
    (hx : x ∈ zeroCylinder m n) : dirichletKernel m (radix m n) x = (radix m n : ℂ) := by
  rw [dirichletKernel_radix hm n x, Set.indicator_of_mem hx]

theorem dirichletKernel_radix_of_notMem {n : ℕ} {x : _root_.Vilenkin.Group m}
    (hx : x ∉ zeroCylinder m n) : dirichletKernel m (radix m n) x = 0 := by
  rw [dirichletKernel_radix hm n x, Set.indicator_of_notMem hx]

theorem dirichletKernel_radix_eq_ite (n : ℕ) (x : _root_.Vilenkin.Group m)
    [Decidable (x ∈ zeroCylinder m n)] :
    dirichletKernel m (radix m n) x = if x ∈ zeroCylinder m n then (radix m n : ℂ) else 0 := by
  rw [dirichletKernel_radix hm n x, Set.indicator_apply]

theorem integral_norm_dirichletKernel_radix (n : ℕ) :
    ∫ x, ‖dirichletKernel m (radix m n) x‖ ∂haarMeasure m hm = 1 := by
  rw [show (fun x ↦ ‖dirichletKernel m (radix m n) x‖) =
      (zeroCylinder m n).indicator (fun _ ↦ (radix m n : ℝ)) from funext fun x ↦ by
        rw [dirichletKernel_radix hm n x]; by_cases hx : x ∈ zeroCylinder m n <;> simp [hx],
    integral_indicator_const _ (measurableSet_zeroCylinder m n), haarMeasure_real_zeroCylinder hm n,
    smul_eq_mul, inv_mul_cancel₀ (Nat.cast_ne_zero.2
      (radix_ne_zero (fun j ↦ by have := hm j; omega) n))]

theorem eLpNorm_dirichletKernel_radix (n : ℕ) :
    eLpNorm (dirichletKernel m (radix m n)) 1 (haarMeasure m hm) = 1 := by
  rw [eLpNorm_one_eq_lintegral_eNorm
      (integrable_dirichletKernel m hm (radix m n)).aestronglyMeasurable,
    ← ofReal_integral_norm_eq_lintegral_eNorm (integrable_dirichletKernel m hm (radix m n)),
    integral_norm_dirichletKernel_radix hm n, ENNReal.ofReal_one]

theorem partialSum_radix_eq_setAverage (n : ℕ) {f : _root_.Vilenkin.Group m → ℂ}
    (hf : Integrable f (haarMeasure m hm)) (x : _root_.Vilenkin.Group m) :
    partialSum m hm (radix m n) f x =
      (radix m n : ℂ) * ∫ y in cylinder m n x, f y ∂haarMeasure m hm := by
  rw [partialSum_eq_integral_dirichletKernel hm (radix m n) hf x,
    show (fun y ↦ f y * dirichletKernel m (radix m n) (x - y)) =
      (cylinder m n x).indicator (fun y ↦ (radix m n : ℂ) * f y) from funext fun y ↦ by
        have hmem : x - y ∈ zeroCylinder m n ↔ y ∈ cylinder m n x := by
          rw [mem_cylinder_iff_sub_mem_zeroCylinder]
          exact ⟨fun h ↦ by simpa using neg_mem_zeroCylinder h,
            fun h ↦ by simpa using neg_mem_zeroCylinder h⟩
        rw [dirichletKernel_radix hm n (x - y)]
        by_cases hy : y ∈ cylinder m n x <;> simp [hy, hmem.2, mt hmem.1, mul_comm],
    integral_indicator (measurableSet_cylinder m n x), integral_const_mul]

private lemma measurableCylinder_eq_biUnion (F : Finset ℕ) (S : Set (∀ i : F, ZMod (m i))) :
    ∃ s : Finset (∀ k : Finset.range (F.sup id + 1), ZMod (m k)),
      _root_.MeasureTheory.cylinder F S = ⋃ z ∈ s, cylinder m (F.sup id + 1)
        (Function.updateFinset (0 : _root_.Vilenkin.Group m) (Finset.range (F.sup id + 1)) z) := by
  classical
  have : ∀ k, NeZero (m k) := fun k ↦ ⟨(by have := hm k; omega : 0 < m k).ne'⟩
  set N := F.sup id + 1
  let e := Function.updateFinset (0 : _root_.Vilenkin.Group m) (Finset.range N)
  refine ⟨Finset.univ.filter (fun z ↦ e z ∈ _root_.MeasureTheory.cylinder F S), ?_⟩
  ext x; simp only [Set.mem_iUnion, mem_cylinder_iff, exists_prop]
  refine ⟨fun hx ↦ ⟨(Finset.range N).restrict x, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩,
      fun k hk ↦ by simp [Function.updateFinset, Finset.mem_range.2 hk]⟩, fun ⟨z, hz, hxz⟩ ↦ ?_⟩
  · have hr : F.restrict (e ((Finset.range N).restrict x)) = F.restrict x := by
      ext ⟨i, hi⟩; have hiN : i < N := Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)
      simp [e, Function.updateFinset, hiN]
    simpa [_root_.MeasureTheory.mem_cylinder, hr] using hx
  · have hr : F.restrict x = F.restrict (e z) := by
      ext ⟨i, hi⟩; exact hxz i (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi))
    simpa [_root_.MeasureTheory.mem_cylinder, hr] using (Finset.mem_filter.1 hz).2

private lemma ae_eq_zero_of_forall_integral_mul_conj_eq_zero
    {g : _root_.Vilenkin.Group m → ℂ} (hg : Integrable g (haarMeasure m hm))
    (hcoeff : ∀ n, ∫ x, g x * star (vilenkinFun m n x) ∂haarMeasure m hm = 0) :
    g =ᵐ[haarMeasure m hm] 0 := by
  classical
  have hcyl (N : ℕ) (y : _root_.Vilenkin.Group m) :
      ∫ x in cylinder m N y, g x ∂haarMeasure m hm = 0 :=
    (mul_eq_zero.1 ((partialSum_radix_eq_setAverage hm N hg y).symm.trans
      (partialSum_eq_zero_of_forall_fourierCoeff_eq_zero hm (fun k _ ↦ hcoeff k) y))).resolve_left
        (Nat.cast_ne_zero.2 (radix_ne_zero (fun j ↦ by have := hm j; omega) N))
  refine hg.ae_eq_zero_of_forall_setIntegral_eq_zero fun s hs _ ↦
    MeasurableSpace.induction_on_inter (C := fun t _ ↦ ∫ x in t, g x ∂haarMeasure m hm = 0)
      _root_.MeasureTheory.generateFrom_measurableCylinders.symm
      _root_.MeasureTheory.isPiSystem_measurableCylinders (by simp) (fun t ht ↦ ?_)
      (fun t htm ht0 ↦ by
        have h := integral_add_compl htm hg
        rwa [ht0, zero_add, show ∫ x, g x ∂haarMeasure m hm = 0 by simpa using hcyl 0 0] at h)
      (fun _ hdisj hfm hfi ↦ by rw [integral_iUnion hfm hdisj hg.integrableOn]; simp [hfi]) s hs
  obtain ⟨F, S, _, rfl⟩ := (_root_.MeasureTheory.mem_measurableCylinders t).1 ht
  obtain ⟨u, hu⟩ := measurableCylinder_eq_biUnion hm F S
  rw [hu, integral_biUnion_finset u (fun _ _ ↦ measurableSet_cylinder m _ _) (fun z₁ _ z₂ _ hne ↦
    (cylinder_eq_cylinder_or_disjoint m (F.sup id + 1)
      (Function.updateFinset (0 : _root_.Vilenkin.Group m) (Finset.range (F.sup id + 1)) z₁)
      (Function.updateFinset (0 : _root_.Vilenkin.Group m) (Finset.range (F.sup id + 1))
        z₂)).resolve_left fun heq ↦ hne <| funext fun ⟨k, hk'⟩ ↦ by
        have hk := mem_cylinder_iff.1 (heq ▸ mem_cylinder_self m _ _) k (Finset.mem_range.1 hk')
        simpa [Function.updateFinset, hk'] using hk) fun _ _ ↦ hg.integrableOn]
  exact Finset.sum_eq_zero fun _ _ ↦ hcyl (F.sup id + 1) _

theorem integral_norm_partialSum_radix_le (n : ℕ) {f : _root_.Vilenkin.Group m → ℂ}
    (hf : Integrable f (haarMeasure m hm)) :
    ∫ x, ‖partialSum m hm (radix m n) f x‖ ∂haarMeasure m hm ≤ ∫ x, ‖f x‖ ∂haarMeasure m hm := by
  simpa [integral_norm_dirichletKernel_radix hm n] using
    integral_norm_partialSum_le hm (radix m n) hf

theorem eLpNorm_partialSum_radix_le (n : ℕ) {f : _root_.Vilenkin.Group m → ℂ}
    (hf : Integrable f (haarMeasure m hm)) :
    eLpNorm (partialSum m hm (radix m n) f) 1 (haarMeasure m hm) ≤
      eLpNorm f 1 (haarMeasure m hm) := by
  simpa [eLpNorm_dirichletKernel_radix hm n] using eLpNorm_partialSum_le hm (radix m n) hf

theorem dirichletKernel_mul_radix {s n : ℕ} (hs : s ≤ m n) (x : _root_.Vilenkin.Group m) :
    dirichletKernel m (s * radix m n) x =
      dirichletKernel m (radix m n) x * ∑ k ∈ Finset.range s, rademacher m n x ^ k := by
  rw [dirichletKernel_def, sum_range_mul_radix _ s (radix m n), Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_; rw [dirichletKernel_def, Finset.sum_mul]
  exact Finset.sum_congr rfl fun r hr ↦ by
    rw [vilenkinFun_add_mul_radix hm (Finset.mem_range.1 hr)
      (lt_of_lt_of_le (Finset.mem_range.1 hk) hs) x, mul_comm]

theorem dirichletKernel_add_radix {j k : ℕ} (hj : j ≤ radix m k) (x : _root_.Vilenkin.Group m) :
    dirichletKernel m (j + radix m k) x =
      dirichletKernel m (radix m k) x + vilenkinFun m (radix m k) x * dirichletKernel m j x := by
  rw [add_comm j (radix m k), dirichletKernel_def, Finset.sum_range_add, ← dirichletKernel_def]
  congr 1; rw [dirichletKernel_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun r hr ↦ by
    rw [add_comm (radix m k) r, ← one_mul (radix m k),
      vilenkinFun_add_mul_radix hm (lt_of_lt_of_le (Finset.mem_range.1 hr) hj)
        (by have := hm k; omega) x, pow_one, one_mul, ← vilenkinFun_radix hm k x]

/-- Exact generalized radix decomposition of `dirichletKernel m n` for `n < radix m N`. -/
theorem dirichletKernel_digit_decomp :
    ∀ {N n : ℕ}, n < radix m N → ∀ x : _root_.Vilenkin.Group m,
      dirichletKernel m n x =
        ∑ j ∈ Finset.range N,
          (∏ l ∈ Finset.Ico (j + 1) N, rademacher m l x ^ digit m n l) *
            dirichletKernel m (radix m j) x *
            ∑ s ∈ Finset.range (digit m n j), rademacher m j x ^ s
  | 0, n, hn, _ => by obtain rfl := Nat.lt_one_iff.1 (by simpa using hn); simp
  | N + 1, n, hn, x => by
    have hmpos : ∀ j, 0 < m j := fun j ↦ by have := hm j; omega
    have hMpos := radix_pos hmpos N; rw [radix_succ] at hn
    set q := n / radix m N; set r := n % radix m N
    have hq : q < m N := (Nat.div_lt_iff_lt_mul hMpos).2 hn
    have hr : r < radix m N := Nat.mod_lt n hMpos
    have hqr : q * radix m N + r = n := by rw [mul_comm]; exact Nat.div_add_mod n _
    have hdn_N : digit m n N = q := by
      rw [← hqr, add_comm (q * radix m N) r, digit_add_mul_radix_self hmpos hr hq]
    have hdn_lt : ∀ j < N, digit m n j = digit m r j := fun j hj ↦ by
      rw [← hqr, add_comm (q * radix m N) r, digit_add_mul_radix_of_lt hmpos hr hq hj]
    conv_lhs => rw [← hqr]
    rw [dirichletKernel_def, Finset.sum_range_add, ← dirichletKernel_def,
      dirichletKernel_mul_radix hm hq.le x,
      show ∑ u ∈ Finset.range r, vilenkinFun m (q * radix m N + u) x =
          rademacher m N x ^ q * dirichletKernel m r x by
        rw [dirichletKernel_def, Finset.mul_sum]; exact Finset.sum_congr rfl fun u hu ↦ by
          rw [add_comm (q * radix m N) u,
            vilenkinFun_add_mul_radix hm (lt_trans (Finset.mem_range.1 hu) hr) hq x],
      dirichletKernel_digit_decomp hr x, Finset.mul_sum (a := rademacher m N x ^ q),
      Finset.sum_range_succ, add_comm (dirichletKernel m (radix m N) x * _)]
    simp only [hdn_N, Finset.Ico_eq_empty_of_le le_rfl, Finset.prod_empty, one_mul]
    congr 1; refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjN := Finset.mem_range.1 hj
    rw [show Finset.Ico (j + 1) (N + 1) = insert N (Finset.Ico (j + 1) N) by
        ext l; simp only [Finset.mem_Ico, Finset.mem_insert]; omega,
      Finset.prod_insert (by simp), hdn_N, hdn_lt j hjN,
      Finset.prod_congr rfl fun l hl ↦ by rw [← hdn_lt l (Finset.mem_Ico.1 hl).2]]; ring

theorem rademacher_mul_dirichletKernel_radix (k : ℕ) (x : _root_.Vilenkin.Group m) :
    rademacher m k x * dirichletKernel m (radix m k) x =
      dirichletKernel m (2 * radix m k) x - dirichletKernel m (radix m k) x := by
  have h := dirichletKernel_add_radix hm (le_refl (radix m k)) x
  rw [← two_mul, vilenkinFun_radix hm k x] at h; exact eq_sub_of_add_eq' h.symm

private lemma fourierCoeff_finset_sum_vilenkinFun (s : Finset ℕ) (j : ℕ) :
    fourierCoeff m hm (fun x ↦ ∑ i ∈ s, vilenkinFun m i x) j = if j ∈ s then 1 else 0 := by
  classical
  rw [fourierCoeff_def]; simp_rw [Finset.sum_mul]
  rw [integral_finsetSum _ fun i _ ↦
    integrable_mul_star_vilenkinFun hm ((memLp_vilenkinFun hm i 1).integrable le_rfl) j]
  simp_rw [integral_vilenkinFun_mul_conj hm _ j]; simp

theorem fourierCoeff_rademacher_mul_dirichletKernel_radix (k j : ℕ) :
    fourierCoeff m hm (fun x ↦ rademacher m k x * dirichletKernel m (radix m k) x) j =
      if radix m k ≤ j ∧ j < 2 * radix m k then 1 else 0 := by
  rw [show (fun x ↦ rademacher m k x * dirichletKernel m (radix m k) x) =
      fun x ↦ ∑ i ∈ Finset.Ico (radix m k) (2 * radix m k), vilenkinFun m i x from funext fun x ↦ by
        rw [rademacher_mul_dirichletKernel_radix hm k x, dirichletKernel_two_mul_radix_sub],
    fourierCoeff_finset_sum_vilenkinFun hm]; simp [Finset.mem_Ico]

theorem fourierCoeff_dirichletKernel (n k : ℕ) :
    fourierCoeff m hm (dirichletKernel m n) k = if k < n then 1 else 0 := by
  rw [show dirichletKernel m n = fun x ↦ ∑ i ∈ Finset.range n, vilenkinFun m i x from rfl,
    fourierCoeff_finset_sum_vilenkinFun hm]; simp

theorem partialSum_dirichletKernel (N n : ℕ) (x : _root_.Vilenkin.Group m) :
    partialSum m hm N (dirichletKernel m n) x = dirichletKernel m (min N n) x := by
  rw [partialSum_def, dirichletKernel_def]
  simp_rw [fourierCoeff_dirichletKernel hm n, ite_mul, one_mul, zero_mul]
  rw [← Finset.sum_filter]; congr 1; ext k; simp [Finset.mem_filter, Finset.mem_range, lt_min_iff]

theorem partialSum_dirichletKernel_sub_radix {n j k : ℕ} (hj : j ≤ radix m k)
    (x : _root_.Vilenkin.Group m) :
    partialSum m hm n (fun y ↦ vilenkinFun m (radix m k) y * dirichletKernel m j y) x =
      dirichletKernel m (min n (j + radix m k)) x - dirichletKernel m (min n (radix m k)) x := by
  rw [show (fun y ↦ vilenkinFun m (radix m k) y * dirichletKernel m j y) =
      dirichletKernel m (j + radix m k) - dirichletKernel m (radix m k) from
        funext fun y ↦ eq_sub_of_add_eq' (dirichletKernel_add_radix hm hj y).symm,
    partialSum_sub hm n (integrable_dirichletKernel m hm (j + radix m k))
      (integrable_dirichletKernel m hm (radix m k)) x,
    partialSum_dirichletKernel, partialSum_dirichletKernel]

end

section
variable (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k)
include hm

/-- Completeness of the Vilenkin system in `L^2(G_m, \mu)`. -/
theorem orthogonal_span_range_vilenkinL2_eq_bot :
    (Submodule.span ℂ (Set.range (vilenkinL2 m hm)))ᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]; intro g hg
  refine Lp.ext ((ae_eq_zero_of_forall_integral_mul_conj_eq_zero hm
    ((Lp.memLp g).integrable one_le_two) fun n ↦ by
      have horth := (Submodule.mem_orthogonal _ _).1 hg _ (Submodule.subset_span ⟨n, rfl⟩)
      rw [L2.inner_def] at horth; refine (integral_congr_ae ?_).symm.trans horth
      filter_upwards [coeFn_vilenkinL2 m hm n] with x hx
      rw [hx, RCLike.inner_apply, Complex.star_def, mul_comm]).trans
    (Lp.coeFn_zero ℂ 2 (haarMeasure m hm)).symm)

/-- The Vilenkin system bundled as a `HilbertBasis` of `Lp ℂ 2 (haarMeasure m hm)`. -/
noncomputable def vilenkinHilbertBasis : HilbertBasis ℕ ℂ (Lp ℂ 2 (haarMeasure m hm)) :=
  HilbertBasis.mkOfOrthogonalEqBot (orthonormal_vilenkinL2 m hm)
    (orthogonal_span_range_vilenkinL2_eq_bot m hm)

@[simp, grind =] theorem coe_vilenkinHilbertBasis :
    ⇑(vilenkinHilbertBasis m hm) = vilenkinL2 m hm := HilbertBasis.coe_mkOfOrthogonalEqBot _ _

theorem vilenkinHilbertBasis_repr_apply (f : Lp ℂ 2 (haarMeasure m hm)) (k : ℕ) :
    (vilenkinHilbertBasis m hm).repr f k = fourierCoeff m hm f k := by
  rw [HilbertBasis.repr_apply_apply, coe_vilenkinHilbertBasis, L2.inner_def, fourierCoeff_def]
  refine integral_congr_ae ?_; filter_upwards [coeFn_vilenkinL2 m hm k] with x hx
  rw [hx, RCLike.inner_apply, Complex.star_def, mul_comm]

end

end Vilenkin

namespace MeasureTheory

open Complex Filter Finset Set
open _root_.MeasureTheory
open scoped BigOperators ComplexConjugate ENNReal Topology

private def toVilenkinGroup (m : ℕ → ℕ) : VilenkinSeqGroup m ≃+ _root_.Vilenkin.Group m where
  toFun x := x; invFun x := x; left_inv _ := rfl; right_inv _ := rfl; map_add' _ _ := rfl

private lemma haarMeasure_eq {m : ℕ → ℕ} (hm : IsVilenkinSeq m) :
    VilenkinSeqGroup.haarMeasure m = _root_.Vilenkin.haarMeasure m hm.two_le := by
  change Measure.infinitePi (fun k ↦ VilenkinSeqGroup.factorMeasure (m k)) = _
  rw [_root_.Vilenkin.haarMeasure_def]; rfl

private lemma radix_eq_vilenkinBase (m : ℕ → ℕ) (k : ℕ) :
    _root_.Vilenkin.radix m k = vilenkinBase m k := by
  induction k with | zero => rfl | succ _ ih => simp [ih]

private lemma digit_eq_vilenkinDigit (m : ℕ → ℕ) (n k : ℕ) :
    _root_.Vilenkin.digit m n k = vilenkinDigit m n k := by
  rw [_root_.Vilenkin.digit_def, vilenkinDigit_def, radix_eq_vilenkinBase]

instance instDecidableMemVilenkinCylinder (m : ℕ → ℕ) (n : ℕ) (x y : VilenkinSeqGroup m) :
    Decidable (y ∈ vilenkinCylinder m n x) :=
  decidable_of_iff (∀ j : Fin n, y j.val = x j.val) ⟨fun h j hj ↦ h ⟨j, hj⟩, fun h j ↦ h _ j.isLt⟩

instance instDecidableMemVilenkinCylinderZero (m : ℕ → ℕ) (n : ℕ) (y : VilenkinSeqGroup m) :
    Decidable (y ∈ vilenkinCylinderZero m n) :=
  decidable_of_iff (y ∈ vilenkinCylinder m n 0) Iff.rfl

/-- Generalized Rademacher function `r_k(x) = exp(2πi x_k / m_k)` (default `1` if `m k = 0`). -/
noncomputable def vilenkinRademacher (m : ℕ → ℕ) (k : ℕ) (x : VilenkinSeqGroup m) : ℂ :=
  if h : m k = 0 then 1 else @ZMod.stdAddChar (m k) ⟨h⟩ (x k)

/-- The `n`-th **Vilenkin character** `ψ_n(x) = ∏_{k=0}^n r_k(x)^{n_k}`. -/
noncomputable def vilenkinSeqChar (m : ℕ → ℕ) (n : ℕ) (x : VilenkinSeqGroup m) : ℂ :=
  ∏ k ∈ Finset.range (n + 1), vilenkinRademacher m k x ^ vilenkinDigit m n k

/-- The `k`-th **Vilenkin–Fourier coefficient** `f^(k) = ∫ f(t) * star (ψ_k(t)) dμ(t)`. -/
noncomputable def vilenkinCoeff (m : ℕ → ℕ) (f : VilenkinSeqGroup m → ℂ) (k : ℕ) : ℂ :=
  ∫ t : VilenkinSeqGroup m, f t * star (vilenkinSeqChar m k t) ∂VilenkinSeqGroup.haarMeasure m

/-- The `n`-th **Vilenkin–Fourier partial sum** `S_n f(x) = ∑ k ∈ range n, f^(k) * ψ_k(x)`. -/
noncomputable def vilenkinPartialSum (m : ℕ → ℕ) (f : VilenkinSeqGroup m → ℂ) (n : ℕ)
    (x : VilenkinSeqGroup m) : ℂ :=
  ∑ k ∈ Finset.range n, vilenkinCoeff m f k * vilenkinSeqChar m k x

/-- The `n`-th **Vilenkin–Dirichlet kernel** `D_n(x) = ∑ k ∈ range n, ψ_k(x)`. -/
noncomputable def vilenkinDirichlet (m : ℕ → ℕ) (n : ℕ) (x : VilenkinSeqGroup m) : ℂ :=
  ∑ k ∈ Finset.range n, vilenkinSeqChar m k x

/-- A **Vilenkin polynomial** is a finite linear combination of Vilenkin characters `ψ_k`. -/
def IsVilenkinPoly (m : ℕ → ℕ) (P : VilenkinSeqGroup m → ℂ) : Prop :=
  ∃ (N : ℕ) (c : ℕ → ℂ),
    ∀ x : VilenkinSeqGroup m, P x = ∑ k ∈ Finset.range N, c k * vilenkinSeqChar m k x

section
variable (m : ℕ → ℕ)

theorem vilenkinRademacher_def (k : ℕ) [NeZero (m k)] (x : VilenkinSeqGroup m) :
    vilenkinRademacher m k x = ZMod.stdAddChar (x k) :=
  dite_eq_right_iff.mpr fun h ↦ (NeZero.ne (m k) h).elim

private lemma vilenkinRademacher_eq_rademacher (k : ℕ) (x : VilenkinSeqGroup m) :
    vilenkinRademacher m k x = Vilenkin.rademacher m k (toVilenkinGroup m x) := by
  by_cases h : m k = 0; · simp [vilenkinRademacher, h, Vilenkin.rademacher_def]
  have : NeZero (m k) := ⟨h⟩; rw [vilenkinRademacher_def, Vilenkin.rademacher_eq_stdAddChar]; rfl

theorem vilenkinRademacher_eq_exp (k : ℕ) (x : VilenkinSeqGroup m) :
    vilenkinRademacher m k x =
      Complex.exp (2 * Real.pi * Complex.I * ((x k).val : ℂ) / (m k : ℂ)) := by
  rw [vilenkinRademacher_eq_rademacher, Vilenkin.rademacher_def]; rfl

theorem vilenkinRademacher_ne_one_iff (k : ℕ) [NeZero (m k)] (x : VilenkinSeqGroup m) :
    vilenkinRademacher m k x ≠ 1 ↔ x k ≠ 0 := by
  rw [vilenkinRademacher_def, not_iff_not, ← (ZMod.stdAddChar (N := m k)).map_zero_eq_one,
    ZMod.injective_stdAddChar.eq_iff]

theorem sum_vilenkinRademacher_pow (k : ℕ) [NeZero (m k)] (x : VilenkinSeqGroup m) :
    ∑ d ∈ Finset.range (m k), vilenkinRademacher m k x ^ d = if x k = 0 then (m k : ℂ) else 0 := by
  simpa [vilenkinRademacher_eq_rademacher, show toVilenkinGroup m x k = x k from rfl] using
    Vilenkin.sum_range_rademacher_pow_mul_conj (NeZero.pos (m k)) (toVilenkinGroup m x) 0

theorem vilenkinRademacher_pow_neg_eq [∀ k, NeZero (m k)] (k d : ℕ) (x : VilenkinSeqGroup m) :
    star (vilenkinRademacher m k x ^ d) = vilenkinRademacher m k x ^ (m k - d % m k) := by
  rw [vilenkinRademacher_eq_rademacher, star_pow, Vilenkin.star_rademacher_eq_inv]
  have hp := Vilenkin.rademacher_pow_base (NeZero.pos (m k)) (toVilenkinGroup m x)
  have hne := Vilenkin.rademacher_ne_zero m k (toVilenkinGroup m x)
  have hmod : Vilenkin.rademacher m k (toVilenkinGroup m x) ^ d =
      Vilenkin.rademacher m k (toVilenkinGroup m x) ^ (d % m k) := by
    conv_lhs => rw [← Nat.div_add_mod d (m k), pow_add, pow_mul, hp, one_pow, one_mul]
  refine mul_left_cancel₀ (pow_ne_zero d hne) ?_
  rw [← mul_pow, mul_inv_cancel₀ hne, one_pow, hmod, ← pow_add,
    Nat.add_sub_of_le (Nat.mod_lt d (NeZero.pos (m k))).le, hp]

section
variable (k : ℕ) (x : VilenkinSeqGroup m)

@[simp, grind =] theorem vilenkinRademacher_zero : vilenkinRademacher m k 0 = 1 := by
  rw [vilenkinRademacher_eq_rademacher]; exact Vilenkin.rademacher_zero_arg m k

@[simp, grind =] theorem vilenkinRademacher_add (y : VilenkinSeqGroup m) :
    vilenkinRademacher m k (x + y) = vilenkinRademacher m k x * vilenkinRademacher m k y := by
  by_cases h : m k = 0; · simp [vilenkinRademacher, h]
  simp only [vilenkinRademacher_eq_rademacher]
  exact Vilenkin.rademacher_add (Nat.pos_of_ne_zero h) x y

@[simp, grind =] theorem vilenkinRademacher_neg :
    vilenkinRademacher m k (-x) = star (vilenkinRademacher m k x) := by
  by_cases h : m k = 0; · simp [vilenkinRademacher, h]
  simp only [vilenkinRademacher_eq_rademacher]
  exact (Vilenkin.star_rademacher (Nat.pos_of_ne_zero h) x).symm

theorem vilenkinRademacher_sub (y : VilenkinSeqGroup m) :
    vilenkinRademacher m k (x - y) =
      vilenkinRademacher m k x * star (vilenkinRademacher m k y) := by
  rw [sub_eq_add_neg, vilenkinRademacher_add, vilenkinRademacher_neg]

theorem vilenkinRademacher_mul_conj :
    vilenkinRademacher m k x * star (vilenkinRademacher m k x) = 1 := by
  rw [← vilenkinRademacher_sub, sub_self, vilenkinRademacher_zero]

@[simp, grind =] theorem norm_vilenkinRademacher : ‖vilenkinRademacher m k x‖ = 1 := by
  rw [vilenkinRademacher_eq_rademacher]; exact Vilenkin.norm_rademacher m k x

@[simp, grind =] theorem vilenkinRademacher_pow_modulus : vilenkinRademacher m k x ^ m k = 1 := by
  by_cases h : m k = 0; · simp [vilenkinRademacher, h]
  rw [vilenkinRademacher_eq_rademacher]
  exact Vilenkin.rademacher_pow_base (Nat.pos_of_ne_zero h) x

@[fun_prop] theorem continuous_vilenkinRademacher : Continuous (vilenkinRademacher m k) := by
  rw [funext (vilenkinRademacher_eq_rademacher m k)]; exact Vilenkin.continuous_rademacher m k

@[fun_prop] theorem measurable_vilenkinRademacher : Measurable (vilenkinRademacher m k) := by
  rw [funext (vilenkinRademacher_eq_rademacher m k)]; exact Vilenkin.measurable_rademacher m k

end

section
variable (n : ℕ) (x : VilenkinSeqGroup m)

theorem vilenkinSeqChar_def : vilenkinSeqChar m n x =
    ∏ k ∈ Finset.range (n + 1), vilenkinRademacher m k x ^ vilenkinDigit m n k := by rfl

@[simp, grind =] theorem vilenkinSeqChar_zero : vilenkinSeqChar m 0 x = 1 := by
  simp [vilenkinSeqChar_def]

@[simp, grind =] theorem vilenkinSeqChar_eval_zero : vilenkinSeqChar m n 0 = 1 := by
  simp [vilenkinSeqChar_def]

@[simp, grind =] theorem vilenkinSeqChar_add (y : VilenkinSeqGroup m) :
    vilenkinSeqChar m n (x + y) = vilenkinSeqChar m n x * vilenkinSeqChar m n y := by
  simp only [vilenkinSeqChar_def, vilenkinRademacher_add, mul_pow, Finset.prod_mul_distrib]

@[simp, grind =] theorem vilenkinSeqChar_neg :
    vilenkinSeqChar m n (-x) = star (vilenkinSeqChar m n x) := by
  simp only [vilenkinSeqChar_def, vilenkinRademacher_neg, star_pow, star_prod]

theorem vilenkinSeqChar_sub (t : VilenkinSeqGroup m) :
    vilenkinSeqChar m n (x - t) = vilenkinSeqChar m n x * star (vilenkinSeqChar m n t) := by
  rw [sub_eq_add_neg, vilenkinSeqChar_add, vilenkinSeqChar_neg]

@[simp, grind =] theorem norm_vilenkinSeqChar : ‖vilenkinSeqChar m n x‖ = 1 := by
  rw [vilenkinSeqChar_def, norm_prod]; exact Finset.prod_eq_one fun _ _ ↦ by simp

theorem vilenkinSeqChar_mul_conj : vilenkinSeqChar m n x * star (vilenkinSeqChar m n x) = 1 := by
  rw [← vilenkinSeqChar_sub, sub_self, vilenkinSeqChar_eval_zero]

@[fun_prop] theorem continuous_vilenkinSeqChar : Continuous (vilenkinSeqChar m n) :=
  continuous_finsetProd _ fun k _ ↦ (continuous_vilenkinRademacher m k).pow _

@[fun_prop] theorem measurable_vilenkinSeqChar : Measurable (vilenkinSeqChar m n) :=
  Finset.measurable_prod _ fun k _ ↦ (measurable_vilenkinRademacher m k).pow_const _

theorem vilenkinDirichlet_def :
    vilenkinDirichlet m n x = ∑ k ∈ Finset.range n, vilenkinSeqChar m k x := by rfl

@[simp, grind =] theorem vilenkinDirichlet_zero : vilenkinDirichlet m 0 x = 0 := by
  simp [vilenkinDirichlet_def]

@[fun_prop] theorem continuous_vilenkinDirichlet : Continuous (vilenkinDirichlet m n) :=
  continuous_finsetSum _ fun k _ ↦ continuous_vilenkinSeqChar m k

@[fun_prop] theorem measurable_vilenkinDirichlet : Measurable (vilenkinDirichlet m n) :=
  Finset.measurable_sum _ fun k _ ↦ measurable_vilenkinSeqChar m k

theorem vilenkinDirichlet_neg : vilenkinDirichlet m n (-x) = star (vilenkinDirichlet m n x) := by
  simp only [vilenkinDirichlet_def, vilenkinSeqChar_neg, star_sum]

end

theorem memLp_vilenkinSeqChar [∀ k, NeZero (m k)] (n : ℕ) (p : ℝ≥0∞) :
    MemLp (vilenkinSeqChar m n) p (VilenkinSeqGroup.haarMeasure m) :=
  MemLp.of_bound (measurable_vilenkinSeqChar m n).aestronglyMeasurable 1
    (.of_forall fun x ↦ by rw [norm_vilenkinSeqChar])

theorem vilenkinCoeff_def (f : VilenkinSeqGroup m → ℂ) (k : ℕ) : vilenkinCoeff m f k =
    ∫ t, f t * star (vilenkinSeqChar m k t) ∂VilenkinSeqGroup.haarMeasure m := by rfl

theorem vilenkinPartialSum_def (f : VilenkinSeqGroup m → ℂ) (n : ℕ) (x : VilenkinSeqGroup m) :
    vilenkinPartialSum m f n x =
      ∑ k ∈ Finset.range n, vilenkinCoeff m f k * vilenkinSeqChar m k x := by rfl

@[simp, grind =] theorem vilenkinPartialSum_zero (f : VilenkinSeqGroup m → ℂ)
    (x : VilenkinSeqGroup m) : vilenkinPartialSum m f 0 x = 0 := by simp [vilenkinPartialSum_def]

@[fun_prop] theorem continuous_vilenkinPartialSum (f : VilenkinSeqGroup m → ℂ) (n : ℕ) :
    Continuous (vilenkinPartialSum m f n) :=
  continuous_finsetSum _ fun k _ ↦ continuous_const.mul (continuous_vilenkinSeqChar m k)

@[fun_prop] theorem measurable_vilenkinPartialSum (f : VilenkinSeqGroup m → ℂ) (n : ℕ) :
    Measurable (vilenkinPartialSum m f n) :=
  Finset.measurable_sum _ fun k _ ↦ measurable_const.mul (measurable_vilenkinSeqChar m k)

theorem isVilenkinPoly_def (P : VilenkinSeqGroup m → ℂ) :
    IsVilenkinPoly m P = (∃ (N : ℕ) (c : ℕ → ℂ),
      ∀ x : VilenkinSeqGroup m, P x = ∑ k ∈ Finset.range N, c k * vilenkinSeqChar m k x) := by rfl

theorem isVilenkinPoly_vilenkinPartialSum (f : VilenkinSeqGroup m → ℂ) (n : ℕ) :
    IsVilenkinPoly m (vilenkinPartialSum m f n) :=
  ⟨n, vilenkinCoeff m f, fun x ↦ vilenkinPartialSum_def m f n x⟩

end

section
variable {m : ℕ → ℕ} {f g : VilenkinSeqGroup m → ℂ}

theorem vilenkinCoeff_congr_ae (hfg : f =ᵐ[VilenkinSeqGroup.haarMeasure m] g) (k : ℕ) :
    vilenkinCoeff m f k = vilenkinCoeff m g k :=
  integral_congr_ae (hfg.mono fun _ ht ↦ by dsimp only; rw [ht])

theorem vilenkinPartialSum_congr_ae (hfg : f =ᵐ[VilenkinSeqGroup.haarMeasure m] g) (n : ℕ)
    (x : VilenkinSeqGroup m) : vilenkinPartialSum m f n x = vilenkinPartialSum m g n x :=
  Finset.sum_congr rfl fun k _ ↦ by rw [vilenkinCoeff_congr_ae hfg k]

theorem vilenkinCoeff_add (hf : Integrable f (VilenkinSeqGroup.haarMeasure m))
    (hg : Integrable g (VilenkinSeqGroup.haarMeasure m)) (k : ℕ) :
    vilenkinCoeff m (f + g) k = vilenkinCoeff m f k + vilenkinCoeff m g k := by
  have hm : AEStronglyMeasurable (fun t ↦ star (vilenkinSeqChar m k t))
      (VilenkinSeqGroup.haarMeasure m) :=
    (continuous_star.measurable.comp (measurable_vilenkinSeqChar m k)).aestronglyMeasurable
  simpa only [vilenkinCoeff_def, Pi.add_apply, add_mul] using integral_add
    (hf.mul_bdd (c := 1) hm (ae_of_all _ fun _ ↦ by simp))
    (hg.mul_bdd (c := 1) hm (ae_of_all _ fun _ ↦ by simp))

theorem vilenkinCoeff_smul (c : ℂ) (f : VilenkinSeqGroup m → ℂ) (k : ℕ) :
    vilenkinCoeff m (c • f) k = c * vilenkinCoeff m f k := by
  simp only [vilenkinCoeff_def, Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul]

theorem vilenkinPartialSum_add (hf : Integrable f (VilenkinSeqGroup.haarMeasure m))
    (hg : Integrable g (VilenkinSeqGroup.haarMeasure m)) (n : ℕ) (x : VilenkinSeqGroup m) :
    vilenkinPartialSum m (f + g) n x = vilenkinPartialSum m f n x + vilenkinPartialSum m g n x := by
  simp only [vilenkinPartialSum_def, vilenkinCoeff_add hf hg, add_mul, Finset.sum_add_distrib]

theorem vilenkinPartialSum_smul (c : ℂ) (f : VilenkinSeqGroup m → ℂ) (n : ℕ)
    (x : VilenkinSeqGroup m) : vilenkinPartialSum m (c • f) n x =
      c * vilenkinPartialSum m f n x := by
  simp only [vilenkinPartialSum_def, vilenkinCoeff_smul, mul_assoc, ← Finset.mul_sum]

theorem norm_vilenkinCoeff_le (f : VilenkinSeqGroup m → ℂ) (k : ℕ) :
    ‖vilenkinCoeff m f k‖ ≤ ∫ t : VilenkinSeqGroup m, ‖f t‖ ∂VilenkinSeqGroup.haarMeasure m :=
  (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (.of_forall fun _ ↦ by simp))

theorem vilenkinPartialSum_eq_integral_dirichlet
    (hf : Integrable f (VilenkinSeqGroup.haarMeasure m)) (n : ℕ) (x : VilenkinSeqGroup m) :
    vilenkinPartialSum m f n x =
      ∫ t, f t * vilenkinDirichlet m n (x - t) ∂VilenkinSeqGroup.haarMeasure m := by
  rw [vilenkinPartialSum_def, Finset.sum_congr rfl fun k _ ↦ show
      vilenkinCoeff m f k * vilenkinSeqChar m k x =
        ∫ t, f t * vilenkinSeqChar m k (x - t) ∂VilenkinSeqGroup.haarMeasure m by
      rw [vilenkinCoeff_def, ← integral_mul_const]
      exact integral_congr_ae (.of_forall fun _ ↦ by dsimp only; rw [vilenkinSeqChar_sub]; ring),
    ← _root_.MeasureTheory.integral_finsetSum
      (f := fun k t ↦ f t * vilenkinSeqChar m k (x - t)) _ fun k _ ↦ by
        have hm : AEStronglyMeasurable (fun t ↦ star (vilenkinSeqChar m k t))
            (VilenkinSeqGroup.haarMeasure m) :=
          (continuous_star.measurable.comp (measurable_vilenkinSeqChar m k)).aestronglyMeasurable
        simp_rw [vilenkinSeqChar_sub, ← mul_assoc]
        exact (hf.mul_const _).mul_bdd (c := 1) hm (.of_forall fun _ ↦ by simp)]
  exact integral_congr_ae (.of_forall fun _ ↦ by
    dsimp only; rw [vilenkinDirichlet_def, Finset.mul_sum])

end

section
variable {m : ℕ → ℕ} (hm : IsVilenkinSeq m)
include hm

private lemma vilenkinSeqChar_eq_vilenkinFun (n : ℕ) (x : VilenkinSeqGroup m) :
    vilenkinSeqChar m n x = Vilenkin.vilenkinFun m n (toVilenkinGroup m x) := by
  rw [vilenkinSeqChar_def, Vilenkin.vilenkinFun_eq_prod_of_lt hm.two_le (by
    rw [radix_eq_vilenkinBase]; exact (Nat.lt_succ_self n).trans (lt_vilenkinBase_self hm (n + 1)))]
  exact Finset.prod_congr rfl fun _ _ ↦ by
    rw [vilenkinRademacher_eq_rademacher, digit_eq_vilenkinDigit]

private lemma vilenkinCoeff_eq_fourierCoeff (f : VilenkinSeqGroup m → ℂ) (k : ℕ) :
    vilenkinCoeff m f k = Vilenkin.fourierCoeff m hm.two_le (f ∘ (toVilenkinGroup m).symm) k := by
  rw [vilenkinCoeff_def, Vilenkin.fourierCoeff_def, haarMeasure_eq hm]
  simp_rw [vilenkinSeqChar_eq_vilenkinFun hm]; rfl

private lemma vilenkinPartialSum_eq_partialSum (f : VilenkinSeqGroup m → ℂ) (n : ℕ)
    (x : VilenkinSeqGroup m) : vilenkinPartialSum m f n x =
      Vilenkin.partialSum m hm.two_le n (f ∘ (toVilenkinGroup m).symm) (toVilenkinGroup m x) := by
  rw [vilenkinPartialSum_def, Vilenkin.partialSum_def]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [vilenkinCoeff_eq_fourierCoeff hm, vilenkinSeqChar_eq_vilenkinFun hm]

private lemma vilenkinDirichlet_eq_dirichletKernel (n : ℕ) (x : VilenkinSeqGroup m) :
    vilenkinDirichlet m n x = Vilenkin.dirichletKernel m n (toVilenkinGroup m x) := by
  rw [vilenkinDirichlet_def, Vilenkin.dirichletKernel_def]
  exact Finset.sum_congr rfl fun k _ ↦ vilenkinSeqChar_eq_vilenkinFun hm k x

theorem vilenkinSeqChar_eq_prod_of_lt_base {N n : ℕ} (hn : n < vilenkinBase m N)
    (x : VilenkinSeqGroup m) : vilenkinSeqChar m n x =
      ∏ k ∈ Finset.range N, vilenkinRademacher m k x ^ vilenkinDigit m n k := by
  rw [vilenkinSeqChar_eq_vilenkinFun hm,
    Vilenkin.vilenkinFun_eq_prod_of_lt hm.two_le (by rwa [radix_eq_vilenkinBase])]
  exact Finset.prod_congr rfl fun _ _ ↦ by
    rw [vilenkinRademacher_eq_rademacher, digit_eq_vilenkinDigit]

theorem vilenkinSeqChar_eq_on_cylinder {N n : ℕ} (hn : n < vilenkinBase m N)
    {x y : VilenkinSeqGroup m} (hy : y ∈ vilenkinCylinder m N x) :
    vilenkinSeqChar m n y = vilenkinSeqChar m n x := by
  rw [vilenkinSeqChar_eq_vilenkinFun hm, vilenkinSeqChar_eq_vilenkinFun hm]
  exact Vilenkin.vilenkinFun_const_on_cylinder hm.two_le (by rwa [radix_eq_vilenkinBase]) hy

theorem vilenkinSeqChar_vilenkinBase (k : ℕ) (x : VilenkinSeqGroup m) :
    vilenkinSeqChar m (vilenkinBase m k) x = vilenkinRademacher m k x := by
  rw [vilenkinSeqChar_eq_vilenkinFun hm, ← radix_eq_vilenkinBase,
    Vilenkin.vilenkinFun_radix hm.two_le, vilenkinRademacher_eq_rademacher]

theorem vilenkinSeqChar_mul_base_add {k q r : ℕ} (hq : q < m k) (hr : r < vilenkinBase m k)
    (x : VilenkinSeqGroup m) : vilenkinSeqChar m (q * vilenkinBase m k + r) x =
      vilenkinRademacher m k x ^ q * vilenkinSeqChar m r x := by
  rw [vilenkinSeqChar_eq_vilenkinFun hm, add_comm, ← radix_eq_vilenkinBase,
    Vilenkin.vilenkinFun_add_mul_radix hm.two_le (by rwa [radix_eq_vilenkinBase]) hq,
    vilenkinRademacher_eq_rademacher, vilenkinSeqChar_eq_vilenkinFun hm]

/-- Orthonormality of Vilenkin characters in `L^2(G_m, μ)`. -/
theorem integral_vilenkinSeqChar_mul_conj (j k : ℕ) :
    ∫ x : VilenkinSeqGroup m, vilenkinSeqChar m j x * star (vilenkinSeqChar m k x)
      ∂VilenkinSeqGroup.haarMeasure m = if j = k then 1 else 0 := by
  rw [haarMeasure_eq hm]; simp_rw [vilenkinSeqChar_eq_vilenkinFun hm]
  exact Vilenkin.integral_vilenkinFun_mul_conj hm.two_le j k

theorem integral_vilenkinSeqChar_conj_mul (j k : ℕ) :
    ∫ x : VilenkinSeqGroup m, star (vilenkinSeqChar m j x) * vilenkinSeqChar m k x
      ∂VilenkinSeqGroup.haarMeasure m = if j = k then 1 else 0 := by
  have h := integral_vilenkinSeqChar_mul_conj hm k j
  simp_rw [mul_comm (vilenkinSeqChar m k _) (star (vilenkinSeqChar m j _))] at h
  simpa only [eq_comm (a := j)] using h

theorem vilenkinDirichlet_vilenkinBase (N : ℕ) (x : VilenkinSeqGroup m) :
    vilenkinDirichlet m (vilenkinBase m N) x =
      if x ∈ vilenkinCylinderZero m N then (vilenkinBase m N : ℂ) else 0 := by
  rw [vilenkinDirichlet_eq_dirichletKernel hm, ← radix_eq_vilenkinBase,
    Vilenkin.dirichletKernel_radix hm.two_le N (toVilenkinGroup m x)]
  by_cases hx : x ∈ vilenkinCylinderZero m N <;>
    simp [hx, show (toVilenkinGroup m x ∈ _root_.Vilenkin.zeroCylinder m N) ↔
      x ∈ vilenkinCylinderZero m N from Iff.rfl]

theorem vilenkinDirichlet_vilenkinBase_eq_indicator (N : ℕ) (x : VilenkinSeqGroup m) :
    vilenkinDirichlet m (vilenkinBase m N) x =
      (vilenkinCylinderZero m N).indicator (fun _ ↦ (vilenkinBase m N : ℂ)) x := by
  rw [vilenkinDirichlet_vilenkinBase hm N x, Set.indicator_apply]

theorem integral_norm_vilenkinDirichlet_vilenkinBase (N : ℕ) :
    ∫ x : VilenkinSeqGroup m, ‖vilenkinDirichlet m (vilenkinBase m N) x‖
      ∂VilenkinSeqGroup.haarMeasure m = 1 := by
  rw [haarMeasure_eq hm]; simp_rw [vilenkinDirichlet_eq_dirichletKernel hm, ← radix_eq_vilenkinBase]
  exact Vilenkin.integral_norm_dirichletKernel_radix hm.two_le N

theorem vilenkinDirichlet_eq_sum_of_lt_base {N n : ℕ} (hn : n < vilenkinBase m N)
    (x : VilenkinSeqGroup m) : vilenkinDirichlet m n x = vilenkinSeqChar m n x *
      ∑ j ∈ Finset.range N, vilenkinDirichlet m (vilenkinBase m j) x *
        ∑ u ∈ Finset.Ico (m j - vilenkinDigit m n j) (m j), vilenkinRademacher m j x ^ u := by
  rw [vilenkinDirichlet_eq_dirichletKernel hm, Vilenkin.dirichletKernel_digit_decomp hm.two_le
    (by rwa [radix_eq_vilenkinBase]) (toVilenkinGroup m x), Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjN := Finset.mem_range.1 hj
  rw [vilenkinDirichlet_eq_dirichletKernel hm, ← radix_eq_vilenkinBase,
    Vilenkin.dirichletKernel_radix hm.two_le j (toVilenkinGroup m x)]
  by_cases hx : toVilenkinGroup m x ∈ _root_.Vilenkin.zeroCylinder m j
  · rw [Set.indicator_of_mem hx, vilenkinSeqChar_eq_prod_of_lt_base hm hn x,
      show ∏ k ∈ Finset.range N, vilenkinRademacher m k x ^ vilenkinDigit m n k =
        vilenkinRademacher m j x ^ vilenkinDigit m n j * ∏ l ∈ Finset.Ico (j + 1) N,
          Vilenkin.rademacher m l (toVilenkinGroup m x) ^ _root_.Vilenkin.digit m n l by
        rw [← Finset.prod_range_mul_prod_Ico _ hjN.le, Finset.prod_eq_one fun k hk ↦ by
            rw [vilenkinRademacher_eq_rademacher, Vilenkin.rademacher_eq_one_of_mem_zeroCylinder
              (_root_.Vilenkin.zeroCylinder_anti (Finset.mem_range.1 hk) hx), one_pow],
          one_mul, ← Finset.mul_prod_erase (Finset.Ico j N) _ (Finset.mem_Ico.2 ⟨le_rfl, hjN⟩),
          show (Finset.Ico j N).erase j = Finset.Ico (j + 1) N by
            ext k; simp only [Finset.mem_erase, Finset.mem_Ico]; omega]
        exact congrArg _ (Finset.prod_congr rfl fun _ _ ↦ by
          rw [vilenkinRademacher_eq_rademacher, digit_eq_vilenkinDigit]),
      digit_eq_vilenkinDigit, ← show vilenkinRademacher m j x ^ vilenkinDigit m n j *
          ∑ u ∈ Finset.Ico (m j - vilenkinDigit m n j) (m j), vilenkinRademacher m j x ^ u =
          ∑ s ∈ Finset.range (vilenkinDigit m n j),
            Vilenkin.rademacher m j (toVilenkinGroup m x) ^ s by
        rw [Finset.sum_Ico_eq_sum_range, Nat.sub_sub_self (vilenkinDigit_lt hm.pos n j).le,
          Finset.mul_sum]
        exact Finset.sum_congr rfl fun s _ ↦ by
          rw [← pow_add, show vilenkinDigit m n j + (m j - vilenkinDigit m n j + s) = m j + s by
            have := vilenkinDigit_lt hm.pos n j; omega, pow_add, vilenkinRademacher_pow_modulus,
            one_mul, vilenkinRademacher_eq_rademacher]]; ring
  · rw [Set.indicator_of_notMem hx]; ring

/-- General Vilenkin–Dirichlet kernel formula. -/
theorem vilenkinDirichlet_eq (n : ℕ) (x : VilenkinSeqGroup m) : vilenkinDirichlet m n x =
    vilenkinSeqChar m n x * ∑' j : ℕ, vilenkinDirichlet m (vilenkinBase m j) x *
      ∑ u ∈ Finset.Ico (m j - vilenkinDigit m n j) (m j), vilenkinRademacher m j x ^ u := by
  have hn := (Nat.lt_succ_self n).trans (lt_vilenkinBase_self hm (n + 1))
  rw [vilenkinDirichlet_eq_sum_of_lt_base hm hn x]; congr 1; symm
  exact tsum_eq_sum fun j hj ↦ by
    rw [Finset.mem_range, not_lt] at hj; simp [vilenkinDigit_eq_zero_of_lt_base hm.pos hn hj]

theorem vilenkinDirichlet_eq_sum_Ico {n : ℕ} (_hn : 0 < n) (x : VilenkinSeqGroup m) :
    vilenkinDirichlet m n x = vilenkinSeqChar m n x *
      ∑ j ∈ Finset.Ico (vilenkinOrder m n) (vilenkinDegree m n + 1),
        vilenkinDirichlet m (vilenkinBase m j) x *
          ∑ u ∈ Finset.Ico (m j - vilenkinDigit m n j) (m j), vilenkinRademacher m j x ^ u := by
  rw [vilenkinDirichlet_eq_sum_of_lt_base hm (self_lt_vilenkinBase_succ hm n) x]; congr 1; symm
  refine Finset.sum_subset (fun _ hj ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2) fun j _ h ↦ ?_
  rcases not_and_or.1 (mt Finset.mem_Ico.2 h) with hlt | hge
  · simp [vilenkinDigit_eq_zero_of_lt_vilenkinOrder hm (not_le.1 hlt)]
  · simp [vilenkinDigit_eq_zero_of_vilenkinDegree_lt hm (not_lt.1 hge)]

theorem vilenkinPartialSum_vilenkinBase_eq_self {N : ℕ} {g : VilenkinSeqGroup m → ℂ}
    (hg : ∀ x y : VilenkinSeqGroup m, y ∈ vilenkinCylinder m N x → g y = g x)
    (x : VilenkinSeqGroup m) : vilenkinPartialSum m g (vilenkinBase m N) x = g x := by
  rw [vilenkinPartialSum_eq_partialSum hm, ← radix_eq_vilenkinBase,
    Vilenkin.partialSum_radix_eq_setAverage hm.two_le N
      (_root_.Vilenkin.integrable_of_dependsOn_range hm.two_le
        (f := g ∘ (toVilenkinGroup m).symm) fun a b hab ↦
          hg b a fun j hj ↦ hab j (Finset.mem_coe.2 (Finset.mem_range.2 hj)))
      (toVilenkinGroup m x),
    setIntegral_congr_fun (_root_.Vilenkin.measurableSet_cylinder m N _)
      (show Set.EqOn (g ∘ (toVilenkinGroup m).symm) (fun _ ↦ g x)
        (_root_.Vilenkin.cylinder m N (toVilenkinGroup m x)) from fun y hy ↦ hg x y hy),
    setIntegral_const, _root_.Vilenkin.haarMeasure_real_cylinder, Complex.real_smul,
    Complex.ofReal_inv, Complex.ofReal_natCast, ← mul_assoc,
    mul_inv_cancel₀ (Nat.cast_ne_zero.2 (_root_.Vilenkin.radix_ne_zero hm.pos N)), one_mul]

theorem isVilenkinPoly_of_cylinder_const {N : ℕ} {g : VilenkinSeqGroup m → ℂ}
    (hg : ∀ x y : VilenkinSeqGroup m, y ∈ vilenkinCylinder m N x → g y = g x) :
    IsVilenkinPoly m g :=
  ⟨vilenkinBase m N, vilenkinCoeff m g,
    fun x ↦ (vilenkinPartialSum_vilenkinBase_eq_self hm hg x).symm⟩

theorem vilenkinPartialSum_eq_self_of_vilenkinPoly {P : VilenkinSeqGroup m → ℂ} {N : ℕ} (c : ℕ → ℂ)
    (hP : ∀ x : VilenkinSeqGroup m, P x = ∑ k ∈ Finset.range N, c k * vilenkinSeqChar m k x)
    {n : ℕ} (hn : N ≤ n) (x : VilenkinSeqGroup m) : vilenkinPartialSum m P n x = P x := by
  have := hm.neZero
  have hcoeff (j : ℕ) : vilenkinCoeff m P j = if j < N then c j else 0 := by
    rw [vilenkinCoeff_def, show (fun t ↦ P t * star (vilenkinSeqChar m j t)) =
      fun t ↦ ∑ k ∈ Finset.range N, c k * (vilenkinSeqChar m k t * star (vilenkinSeqChar m j t))
      from funext fun t ↦ by
        rw [hP t, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
      _root_.MeasureTheory.integral_finsetSum
        (f := fun k t ↦ c k * (vilenkinSeqChar m k t * star (vilenkinSeqChar m j t))) _ fun k _ ↦
          (integrable_const (c k)).mul_bdd (c := 1) ((measurable_vilenkinSeqChar m k).mul
            (continuous_star.measurable.comp (measurable_vilenkinSeqChar m j))).aestronglyMeasurable
            (.of_forall fun _ ↦ by simp)]
    simp_rw [integral_const_mul, integral_vilenkinSeqChar_mul_conj hm, mul_ite, mul_one, mul_zero]
    simp [Finset.sum_ite_eq']
  rw [vilenkinPartialSum_def, hP x]; simp_rw [hcoeff, ite_mul, zero_mul]
  rw [← Finset.sum_filter]; congr 1; ext j; simp only [Finset.mem_filter, Finset.mem_range]; omega

/-- Density of Vilenkin polynomials in `L^p(G_m, μ)` (`1 ≤ p < ∞`). -/
theorem vilenkinPoly_dense_Lp {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp_top : p ≠ ∞)
    {f : VilenkinSeqGroup m → ℂ} (hf : MemLp f p (VilenkinSeqGroup.haarMeasure m))
    {ε : ℝ≥0∞} (hε : ε ≠ 0) : ∃ P : VilenkinSeqGroup m → ℂ, IsVilenkinPoly m P ∧
      eLpNorm (f - P) p (VilenkinSeqGroup.haarMeasure m) ≤ ε := by
  have := hm.neZero
  have : TopologicalSpace.PseudoMetrizableSpace (VilenkinSeqGroup m) :=
    inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace ((k : ℕ) → ZMod (m k)))
  have := Measure.WeaklyRegular.of_pseudoMetrizableSpace_of_isFiniteMeasure
    (VilenkinSeqGroup.haarMeasure m)
  rcases eq_or_ne ε ∞ with rfl | hε_top; · exact ⟨0, ⟨0, 0, by simp⟩, le_top⟩
  have hε2 : ε / 2 ≠ 0 := (ENNReal.div_pos hε (by norm_num)).ne'
  have hε2_top : ε / 2 ≠ ∞ := ENNReal.div_ne_top hε_top (by norm_num)
  obtain ⟨g, hfg, -⟩ := hf.exists_boundedContinuous_eLpNorm_sub_le hp_top hε2
  let δ : ℝ := (ε / 2).toReal; have hδ : 0 < δ := ENNReal.toReal_pos hε2 hε2_top
  have hcov (x : VilenkinSeqGroup m) : ∃ N, ∀ y ∈ vilenkinCylinder m N x, ‖g y - g x‖ < δ / 2 := by
    obtain ⟨N, hN⟩ := exists_vilenkinCylinder_subset_of_isOpen
      (g.continuous.isOpen_preimage _ (Metric.isOpen_ball (x := g x) (ε := δ / 2)))
      (Metric.mem_ball_self (by positivity))
    exact ⟨N, fun y hy ↦ by simpa [Metric.mem_ball, dist_eq_norm] using hN hy⟩
  choose Nx hNx using hcov
  obtain ⟨S, hScov⟩ := isCompact_univ.elim_finite_subcover
    (fun x ↦ vilenkinCylinder m (Nx x) x) (fun x ↦ isOpen_vilenkinCylinder m (Nx x) x)
    fun x _ ↦ Set.mem_iUnion.mpr ⟨x, self_mem_vilenkinCylinder m (Nx x) x⟩
  let N := S.sup Nx
  let P : VilenkinSeqGroup m → ℂ := fun x ↦ g (vilenkinPrefixLift m N (vilenkinPrefix m N x))
  obtain ⟨M, c, hPc⟩ := isVilenkinPoly_of_cylinder_const hm (g := P) fun _ _ hy ↦ by
    dsimp [P]; congr 2; ext i; exact hy i.val i.isLt
  refine ⟨P, ⟨M, c, hPc⟩, ?_⟩
  rw [show f - P = (f - ⇑g) + (⇑g - P) by ext; simp]
  refine (eLpNorm_add_le hp1).trans ((add_le_add hfg ((eLpNorm_le_of_ae_bound
    (g.continuous.measurable.aestronglyMeasurable.sub <| by
      rw [funext hPc]; exact Finset.aestronglyMeasurable_fun_sum _ fun k _ ↦
        (measurable_const.mul (measurable_vilenkinSeqChar m k)).aestronglyMeasurable)
    (.of_forall fun x ↦ by
      obtain ⟨x₀, hx₀S, hxx₀⟩ := by
        simpa only [Set.mem_iUnion, exists_prop] using hScov (Set.mem_univ x)
      have hlift : vilenkinPrefixLift m N (vilenkinPrefix m N x) ∈
          vilenkinCylinder m (Nx x₀) x₀ := fun j hj ↦
        ((vilenkinPrefixLift_vilenkinPrefix_mem_vilenkinCylinder m N x) j
          (hj.trans_le (Finset.le_sup hx₀S))).trans (hxx₀ j hj)
      exact (norm_sub_le_norm_sub_add_norm_sub (g x) (g x₀) (P x)).trans
        ((add_le_add (hNx x₀ x hxx₀).le (by
          rw [norm_sub_rev]; exact (hNx x₀ _ hlift).le)).trans_eq (add_halves δ)))).trans_eq
    (by rw [measure_univ, ENNReal.one_rpow, one_mul, ENNReal.ofReal_toReal hε2_top]))).trans_eq
    (ENNReal.add_halves ε))

theorem norm_vilenkinPartialSum_vilenkinBase_le {u : VilenkinSeqGroup m → ℂ}
    (hu_meas : AEStronglyMeasurable u (VilenkinSeqGroup.haarMeasure m))
    {c : ℝ} (hu_bdd : ∀ t, ‖u t‖ ≤ c) (N : ℕ) (x : VilenkinSeqGroup m) :
    ‖vilenkinPartialSum m u (vilenkinBase m N) x‖ ≤ c := by
  have hint := Integrable.of_bound (μ := _root_.Vilenkin.haarMeasure m hm.two_le)
    (f := u ∘ (toVilenkinGroup m).symm) (by rwa [← haarMeasure_eq hm]) c (.of_forall hu_bdd)
  rw [vilenkinPartialSum_eq_partialSum hm, ← radix_eq_vilenkinBase,
    Vilenkin.partialSum_radix_eq_setAverage hm.two_le N hint (toVilenkinGroup m x),
    norm_mul, Complex.norm_natCast]
  refine (mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans
    (integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _)
      (integrable_const (μ := (_root_.Vilenkin.haarMeasure m hm.two_le).restrict _) c)
      (.of_forall hu_bdd))) (Nat.cast_nonneg _)).trans_eq ?_
  rw [setIntegral_const, _root_.Vilenkin.haarMeasure_real_cylinder, smul_eq_mul, ← mul_assoc,
    mul_inv_cancel₀ (Nat.cast_ne_zero.2 (_root_.Vilenkin.radix_ne_zero hm.pos N)), one_mul]

/-- Completeness of the Vilenkin system against `L^1(G_m, μ)`. -/
theorem ae_eq_zero_of_forall_vilenkinCoeff_eq_zero {g : VilenkinSeqGroup m → ℂ}
    (hg : Integrable g (VilenkinSeqGroup.haarMeasure m))
    (hcoeff : ∀ k : ℕ, vilenkinCoeff m g k = 0) : g =ᵐ[VilenkinSeqGroup.haarMeasure m] 0 := by
  rw [haarMeasure_eq hm] at hg ⊢
  exact Vilenkin.ae_eq_zero_of_forall_integral_mul_conj_eq_zero hm.two_le
    (g := g ∘ (toVilenkinGroup m).symm) hg fun k ↦ by
      have h := hcoeff k; rwa [vilenkinCoeff_eq_fourierCoeff hm, Vilenkin.fourierCoeff_def] at h

end

end MeasureTheory

end PaperLib
