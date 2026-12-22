/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.OperatorAlgebras.JordanBanach.FactorPeirce

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import PaperLib.Algebra.Jordan.QuadraticOperator
import PaperLib.Algebra.NonAssociative.Jordan.Peirce

/-!
# Complexification of Real Hilbert Spaces and Coordinate `*-Algebra` for Type I Factors

Following Hanche-Olsen and Størmer, *Jordan Operator Algebras* (Pitman, 1984), §5.1–§5.3 and §6.2,
this module provides two foundational ingredients for the Type $I_n$ ($n \ge 4$) coordinatization:

1. **Complexification (`Complexify H`)** of a real Hilbert space `H : Type u` into a complex
   Hilbert space in the same universe `Type u`, together with the isometric real Jordan embedding
   of symmetric bounded real operators on `H` into
   `CStarAlgebra.selfAdjointSubalgebra (Complexify H →L[ℂ] Complexify H)`.
2. **Compatible partial-symmetry frame and Weyl-group equivariance (`CoordFrame M`)**: given a
   strongly connected orthogonal family `F` of minimal projections with at least four distinct
   elements `e₀, e₁, e₂, e₃` in a JB-algebra `M`, we construct a compatible partial-symmetry frame,
   prove Weyl-group equivariance of exchange symmetries on `M_{1/2}(e₀) ∩ M_{1/2}(e₁)` via list
   bubbling, and define canonical Weyl-equivariant transports `transport f g : M → M`.

## References

* H. Hanche-Olsen and E. Størmer, *Jordan Operator Algebras*, Monographs and Studies in
  Mathematics, Vol. 21, Pitman, Boston, 1984, §5.1–§5.3 and §6.2.
-/

public section

noncomputable section

open CommJordan PaperLib.CommJordan PaperLib.JordanBanach
open PaperLib.JBAlgebra.TypeIFactorPeirce
open scoped JordanAlgHom InnerProductSpace

namespace PaperLib.JBAlgebra.TypeIFactorCoordFrame

/-! ### 1. Complexification of a Real Hilbert Space -/

/-- Complexification `H ⊕ i H` of a real Hilbert space `H : Type u`, staying in `Type u`. -/
structure Complexify.{u} (H : Type u) : Type u where
  /-- Real part. -/
  re : H
  /-- Imaginary part. -/
  im : H

namespace Complexify

@[ext]
theorem ext {H : Type*} {x y : Complexify H} (hre : x.re = y.re) (him : x.im = y.im) : x = y := by
  cases x; cases y; congr

private theorem norm_add_sq_le {H : Type*} [NormedAddCommGroup H] (x y : Complexify H) :
    ‖x.re + y.re‖ ^ 2 + ‖x.im + y.im‖ ^ 2 ≤
      (Real.sqrt (‖x.re‖ ^ 2 + ‖x.im‖ ^ 2) + Real.sqrt (‖y.re‖ ^ 2 + ‖y.im‖ ^ 2)) ^ 2 := by
  have h1 : ‖x.re + y.re‖ ≤ ‖x.re‖ + ‖y.re‖ := norm_add_le x.re y.re
  have h2 : ‖x.im + y.im‖ ≤ ‖x.im‖ + ‖y.im‖ := norm_add_le x.im y.im
  have hx : 0 ≤ ‖x.re‖ ^ 2 + ‖x.im‖ ^ 2 := by positivity
  have hy : 0 ≤ ‖y.re‖ ^ 2 + ‖y.im‖ ^ 2 := by positivity
  have hcs_sq : (‖x.re‖ * ‖y.re‖ + ‖x.im‖ * ‖y.im‖) ^ 2 ≤
      (‖x.re‖ ^ 2 + ‖x.im‖ ^ 2) * (‖y.re‖ ^ 2 + ‖y.im‖ ^ 2) := by
    nlinarith [sq_nonneg (‖x.re‖ * ‖y.im‖ - ‖x.im‖ * ‖y.re‖)]
  have hcs : ‖x.re‖ * ‖y.re‖ + ‖x.im‖ * ‖y.im‖ ≤
      Real.sqrt (‖x.re‖ ^ 2 + ‖x.im‖ ^ 2) * Real.sqrt (‖y.re‖ ^ 2 + ‖y.im‖ ^ 2) := by
    rw [← Real.sqrt_mul hx]
    exact Real.le_sqrt_of_sq_le hcs_sq
  have hs1 : ‖x.re + y.re‖ ^ 2 ≤ (‖x.re‖ + ‖y.re‖) ^ 2 :=
    sq_le_sq' (by linarith [norm_nonneg (x.re + y.re), norm_nonneg x.re, norm_nonneg y.re]) h1
  have hs2 : ‖x.im + y.im‖ ^ 2 ≤ (‖x.im‖ + ‖y.im‖) ^ 2 :=
    sq_le_sq' (by linarith [norm_nonneg (x.im + y.im), norm_nonneg x.im, norm_nonneg y.im]) h2
  have hrhs : (Real.sqrt (‖x.re‖ ^ 2 + ‖x.im‖ ^ 2) + Real.sqrt (‖y.re‖ ^ 2 + ‖y.im‖ ^ 2)) ^ 2 =
      (‖x.re‖ ^ 2 + ‖x.im‖ ^ 2) + (‖y.re‖ ^ 2 + ‖y.im‖ ^ 2) +
        2 * (Real.sqrt (‖x.re‖ ^ 2 + ‖x.im‖ ^ 2) * Real.sqrt (‖y.re‖ ^ 2 + ‖y.im‖ ^ 2)) := by
    rw [add_sq, Real.sq_sqrt hx, Real.sq_sqrt hy]; ring
  rw [hrhs]; linarith

section Basic

variable {H : Type*} [NormedAddCommGroup H]

instance instAddCommGroup : AddCommGroup (Complexify H) where
  zero := ⟨0, 0⟩
  add x y := ⟨x.re + y.re, x.im + y.im⟩
  neg x := ⟨-x.re, -x.im⟩
  sub x y := ⟨x.re - y.re, x.im - y.im⟩
  nsmul n x := ⟨n • x.re, n • x.im⟩
  zsmul n x := ⟨n • x.re, n • x.im⟩
  add_assoc x y z := ext (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add x := ext (zero_add _) (zero_add _)
  add_zero x := ext (add_zero _) (add_zero _)
  add_comm x y := ext (add_comm _ _) (add_comm _ _)
  neg_add_cancel x := ext (neg_add_cancel _) (neg_add_cancel _)
  sub_eq_add_neg x y := ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
  nsmul_zero x := ext (zero_nsmul _) (zero_nsmul _)
  nsmul_succ n x := ext (succ_nsmul _ n) (succ_nsmul _ n)
  zsmul_zero' x := ext (zero_zsmul _) (zero_zsmul _)
  zsmul_succ' n x := ext
    (by change (↑n + 1 : ℤ) • x.re = (↑n : ℤ) • x.re + x.re; rw [add_zsmul, one_zsmul])
    (by change (↑n + 1 : ℤ) • x.im = (↑n : ℤ) • x.im + x.im; rw [add_zsmul, one_zsmul])
  zsmul_neg' n x := ext
    (by change (-(↑n + 1 : ℤ)) • x.re = -((↑n.succ : ℤ) • x.re)
        rw [neg_zsmul, Nat.cast_succ])
    (by change (-(↑n + 1 : ℤ)) • x.im = -((↑n.succ : ℤ) • x.im)
        rw [neg_zsmul, Nat.cast_succ])

instance instNorm : Norm (Complexify H) where
  norm x := Real.sqrt (‖x.re‖ ^ 2 + ‖x.im‖ ^ 2)

instance instNormedAddCommGroup : NormedAddCommGroup (Complexify H) :=
  { instAddCommGroup, instNorm with
    dist := fun x y ↦ ‖x - y‖
    dist_self := fun x ↦ by
      change Real.sqrt (‖x.re - x.re‖ ^ 2 + ‖x.im - x.im‖ ^ 2) = 0
      simp [sub_self]
    dist_comm := fun x y ↦ by
      change Real.sqrt (‖x.re - y.re‖ ^ 2 + ‖x.im - y.im‖ ^ 2) =
        Real.sqrt (‖y.re - x.re‖ ^ 2 + ‖y.im - x.im‖ ^ 2)
      rw [norm_sub_rev x.re y.re, norm_sub_rev x.im y.im]
    dist_triangle := fun x y z ↦ by
      have hsub : x - z = (x - y) + (y - z) := by abel
      change Real.sqrt (‖(x - z).re‖ ^ 2 + ‖(x - z).im‖ ^ 2) ≤
        Real.sqrt (‖(x - y).re‖ ^ 2 + ‖(x - y).im‖ ^ 2) +
          Real.sqrt (‖(y - z).re‖ ^ 2 + ‖(y - z).im‖ ^ 2)
      rw [hsub]
      exact Real.sqrt_le_iff.mpr
        ⟨add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), norm_add_sq_le (x - y) (y - z)⟩
    eq_of_dist_eq_zero := fun {x y} h ↦ by
      have hsq : ‖x.re - y.re‖ ^ 2 + ‖x.im - y.im‖ ^ 2 = 0 :=
        (Real.sqrt_eq_zero (by positivity)).mp h
      have hre : ‖x.re - y.re‖ = 0 := by
        nlinarith [sq_nonneg ‖x.re - y.re‖, sq_nonneg ‖x.im - y.im‖]
      have him : ‖x.im - y.im‖ = 0 := by
        nlinarith [sq_nonneg ‖x.re - y.re‖, sq_nonneg ‖x.im - y.im‖]
      exact ext (sub_eq_zero.mp (norm_eq_zero.mp hre))
        (sub_eq_zero.mp (norm_eq_zero.mp him))
    dist_eq := fun x y ↦ by
      change Real.sqrt (‖x.re - y.re‖ ^ 2 + ‖x.im - y.im‖ ^ 2) =
        Real.sqrt (‖-x.re + y.re‖ ^ 2 + ‖-x.im + y.im‖ ^ 2)
      rw [show -x.re + y.re = -(x.re - y.re) by abel,
        show -x.im + y.im = -(x.im - y.im) by abel, norm_neg, norm_neg] }

@[simp] theorem zero_re : (0 : Complexify H).re = 0 := by rfl

@[simp] theorem zero_im : (0 : Complexify H).im = 0 := by rfl

@[simp] theorem add_re (x y : Complexify H) : (x + y).re = x.re + y.re := by rfl

@[simp] theorem add_im (x y : Complexify H) : (x + y).im = x.im + y.im := by rfl

@[simp] theorem neg_re (x : Complexify H) : (-x).re = -x.re := by rfl

@[simp] theorem neg_im (x : Complexify H) : (-x).im = -x.im := by rfl

@[simp] theorem sub_re (x y : Complexify H) : (x - y).re = x.re - y.re := by rfl

@[simp] theorem sub_im (x y : Complexify H) : (x - y).im = x.im - y.im := by rfl

theorem norm_def (x : Complexify H) : ‖x‖ = Real.sqrt (‖x.re‖ ^ 2 + ‖x.im‖ ^ 2) := by rfl

theorem norm_re_le (x : Complexify H) : ‖x.re‖ ≤ ‖x‖ := by
  rw [norm_def]
  exact Real.le_sqrt_of_sq_le (by linarith [sq_nonneg ‖x.im‖])

theorem norm_im_le (x : Complexify H) : ‖x.im‖ ≤ ‖x‖ := by
  rw [norm_def]
  exact Real.le_sqrt_of_sq_le (by linarith [sq_nonneg ‖x.re‖])

variable [InnerProductSpace ℝ H]

instance instNormedSpace : NormedSpace ℂ (Complexify H) where
  smul c x := ⟨c.re • x.re - c.im • x.im, c.re • x.im + c.im • x.re⟩
  one_smul x := ext
    (by change (1 : ℂ).re • x.re - (1 : ℂ).im • x.im = x.re; simp)
    (by change (1 : ℂ).re • x.im + (1 : ℂ).im • x.re = x.im; simp)
  mul_smul a b x := ext
    (by change (a * b).re • x.re - (a * b).im • x.im =
          a.re • (b.re • x.re - b.im • x.im) - a.im • (b.re • x.im + b.im • x.re)
        simp only [Complex.mul_re, Complex.mul_im]; module)
    (by change (a * b).re • x.im + (a * b).im • x.re =
          a.re • (b.re • x.im + b.im • x.re) + a.im • (b.re • x.re - b.im • x.im)
        simp only [Complex.mul_re, Complex.mul_im]; module)
  smul_zero c := ext
    (by change c.re • (0 : H) - c.im • (0 : H) = 0; simp)
    (by change c.re • (0 : H) + c.im • (0 : H) = 0; simp)
  smul_add c x y := ext
    (by change c.re • (x.re + y.re) - c.im • (x.im + y.im) =
          (c.re • x.re - c.im • x.im) + (c.re • y.re - c.im • y.im)
        simp only [smul_add]; abel)
    (by change c.re • (x.im + y.im) + c.im • (x.re + y.re) =
          (c.re • x.im + c.im • x.re) + (c.re • y.im + c.im • y.re)
        simp only [smul_add]; abel)
  add_smul a b x := ext
    (by change (a + b).re • x.re - (a + b).im • x.im =
          (a.re • x.re - a.im • x.im) + (b.re • x.re - b.im • x.im)
        simp only [Complex.add_re, Complex.add_im, add_smul]; abel)
    (by change (a + b).re • x.im + (a + b).im • x.re =
          (a.re • x.im + a.im • x.re) + (b.re • x.im + b.im • x.re)
        simp only [Complex.add_re, Complex.add_im, add_smul]; abel)
  zero_smul x := ext
    (by change (0 : ℂ).re • x.re - (0 : ℂ).im • x.im = 0; simp)
    (by change (0 : ℂ).re • x.im + (0 : ℂ).im • x.re = 0; simp)
  norm_smul_le c x := by
    rw [norm_def, norm_def]
    change Real.sqrt (‖c.re • x.re - c.im • x.im‖ ^ 2 + ‖c.re • x.im + c.im • x.re‖ ^ 2) ≤
      ‖c‖ * Real.sqrt (‖x.re‖ ^ 2 + ‖x.im‖ ^ 2)
    have hsq1 : ‖c.re • x.re - c.im • x.im‖ ^ 2 =
        c.re ^ 2 * ‖x.re‖ ^ 2 - 2 * c.re * c.im * inner ℝ x.re x.im + c.im ^ 2 * ‖x.im‖ ^ 2 := by
      rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow,
        mul_pow, sq_abs, sq_abs, inner_smul_left, inner_smul_right, conj_trivial]
      ring
    have hsq2 : ‖c.re • x.im + c.im • x.re‖ ^ 2 =
        c.re ^ 2 * ‖x.im‖ ^ 2 + 2 * c.re * c.im * inner ℝ x.re x.im + c.im ^ 2 * ‖x.re‖ ^ 2 := by
      rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow,
        mul_pow, sq_abs, sq_abs, inner_smul_left, inner_smul_right, conj_trivial,
        real_inner_comm x.im x.re]
      ring
    have hcnorm : ‖c‖ ^ 2 = c.re ^ 2 + c.im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    have hsum : ‖c.re • x.re - c.im • x.im‖ ^ 2 + ‖c.re • x.im + c.im • x.re‖ ^ 2 =
        ‖c‖ ^ 2 * (‖x.re‖ ^ 2 + ‖x.im‖ ^ 2) := by
      rw [hsq1, hsq2, hcnorm]; ring
    rw [hsum, Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg c)]

@[simp] theorem smul_re (c : ℂ) (x : Complexify H) :
    (c • x).re = c.re • x.re - c.im • x.im := by rfl

@[simp] theorem smul_im (c : ℂ) (x : Complexify H) :
    (c • x).im = c.re • x.im + c.im • x.re := by rfl

instance instInnerProductSpace : InnerProductSpace ℂ (Complexify H) where
  inner x y := ⟨inner ℝ x.re y.re + inner ℝ x.im y.im, inner ℝ x.re y.im - inner ℝ x.im y.re⟩
  norm_sq_eq_re_inner x := by
    rw [norm_def, Real.sq_sqrt (by positivity)]
    change ‖x.re‖ ^ 2 + ‖x.im‖ ^ 2 = inner ℝ x.re x.re + inner ℝ x.im x.im
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  conj_inner_symm x y := by
    apply Complex.ext
    · change inner ℝ y.re x.re + inner ℝ y.im x.im = inner ℝ x.re y.re + inner ℝ x.im y.im
      rw [real_inner_comm y.re x.re, real_inner_comm y.im x.im]
    · change -(inner ℝ y.re x.im - inner ℝ y.im x.re) = inner ℝ x.re y.im - inner ℝ x.im y.re
      rw [real_inner_comm y.re x.im, real_inner_comm y.im x.re]; ring
  add_left x y z := by
    apply Complex.ext
    · change inner ℝ (x.re + y.re) z.re + inner ℝ (x.im + y.im) z.im =
        (inner ℝ x.re z.re + inner ℝ x.im z.im) + (inner ℝ y.re z.re + inner ℝ y.im z.im)
      rw [inner_add_left, inner_add_left]; ring
    · change inner ℝ (x.re + y.re) z.im - inner ℝ (x.im + y.im) z.re =
        (inner ℝ x.re z.im - inner ℝ x.im z.re) + (inner ℝ y.re z.im - inner ℝ y.im z.re)
      rw [inner_add_left, inner_add_left]; ring
  smul_left x y c := by
    apply Complex.ext
    · simp only [smul_re, smul_im, Complex.mul_re, Complex.conj_re, Complex.conj_im,
        inner_sub_left, inner_add_left, inner_smul_left, conj_trivial]
      ring
    · simp only [smul_re, smul_im, Complex.mul_im, Complex.conj_re, Complex.conj_im,
        inner_sub_left, inner_add_left, inner_smul_left, conj_trivial]
      ring

theorem inner_re (x y : Complexify H) :
    (inner ℂ x y).re = inner ℝ x.re y.re + inner ℝ x.im y.im := by rfl

theorem inner_im (x y : Complexify H) :
    (inner ℂ x y).im = inner ℝ x.re y.im - inner ℝ x.im y.re := by rfl

instance instCompleteSpace [CompleteSpace H] : CompleteSpace (Complexify H) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hre_c : CauchySeq (fun n ↦ (u n).re) := by
    rw [Metric.cauchySeq_iff] at hu ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hu ε hε
    exact ⟨N, fun m hm n hn ↦ by
      rw [dist_eq_norm]
      exact (norm_re_le (u m - u n)).trans_lt (by simpa [dist_eq_norm] using hN m hm n hn)⟩
  have him_c : CauchySeq (fun n ↦ (u n).im) := by
    rw [Metric.cauchySeq_iff] at hu ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hu ε hε
    exact ⟨N, fun m hm n hn ↦ by
      rw [dist_eq_norm]
      exact (norm_im_le (u m - u n)).trans_lt (by simpa [dist_eq_norm] using hN m hm n hn)⟩
  obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete hre_c
  obtain ⟨b, hb⟩ := cauchySeq_tendsto_of_complete him_c
  refine ⟨⟨a, b⟩, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  have hε2 : 0 < ε / 2 := by positivity
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp ha (ε / 2) hε2
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hb (ε / 2) hε2
  refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  have h1 : ‖(u n).re - a‖ < ε / 2 := by
    simpa [dist_eq_norm] using hN₁ n (le_of_max_le_left hn)
  have h2 : ‖(u n).im - b‖ < ε / 2 := by
    simpa [dist_eq_norm] using hN₂ n (le_of_max_le_right hn)
  rw [dist_eq_norm, norm_def]
  have hsq : ‖(u n).re - a‖ ^ 2 + ‖(u n).im - b‖ ^ 2 < ε ^ 2 := by
    have h1' : ‖(u n).re - a‖ ^ 2 < (ε / 2) ^ 2 :=
      sq_lt_sq' (by linarith [norm_nonneg ((u n).re - a)]) h1
    have h2' : ‖(u n).im - b‖ ^ 2 < (ε / 2) ^ 2 :=
      sq_lt_sq' (by linarith [norm_nonneg ((u n).im - b)]) h2
    nlinarith
  exact (Real.sqrt_lt' hε).mpr hsq

/-- Complexification of a real bounded linear operator `T : H →L[ℝ] H`. -/
def liftCLM (T : H →L[ℝ] H) : Complexify H →L[ℂ] Complexify H :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ ⟨T x.re, T x.im⟩
      map_add' := fun x y ↦ ext (map_add T _ _) (map_add T _ _)
      map_smul' := fun c x ↦ ext
        (by simp [map_sub, map_smul])
        (by simp [map_add, map_smul]) }
    ‖T‖
    (fun x ↦ by
      change Real.sqrt (‖T x.re‖ ^ 2 + ‖T x.im‖ ^ 2) ≤ ‖T‖ * Real.sqrt (‖x.re‖ ^ 2 + ‖x.im‖ ^ 2)
      have h1 : ‖T x.re‖ ^ 2 ≤ (‖T‖ * ‖x.re‖) ^ 2 :=
        sq_le_sq'
          (by linarith [norm_nonneg (T x.re), mul_nonneg (norm_nonneg T) (norm_nonneg x.re)])
          (T.le_opNorm x.re)
      have h2 : ‖T x.im‖ ^ 2 ≤ (‖T‖ * ‖x.im‖) ^ 2 :=
        sq_le_sq'
          (by linarith [norm_nonneg (T x.im), mul_nonneg (norm_nonneg T) (norm_nonneg x.im)])
          (T.le_opNorm x.im)
      have hsq : ‖T x.re‖ ^ 2 + ‖T x.im‖ ^ 2 ≤ ‖T‖ ^ 2 * (‖x.re‖ ^ 2 + ‖x.im‖ ^ 2) := by
        nlinarith [mul_pow ‖T‖ ‖x.re‖ 2, mul_pow ‖T‖ ‖x.im‖ 2]
      calc Real.sqrt (‖T x.re‖ ^ 2 + ‖T x.im‖ ^ 2)
          ≤ Real.sqrt (‖T‖ ^ 2 * (‖x.re‖ ^ 2 + ‖x.im‖ ^ 2)) := Real.sqrt_le_sqrt hsq
        _ = ‖T‖ * Real.sqrt (‖x.re‖ ^ 2 + ‖x.im‖ ^ 2) := by
            rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg T)])

@[simp] theorem liftCLM_apply_re (T : H →L[ℝ] H) (x : Complexify H) :
    (liftCLM T x).re = T x.re := by rfl

@[simp] theorem liftCLM_apply_im (T : H →L[ℝ] H) (x : Complexify H) :
    (liftCLM T x).im = T x.im := by rfl

theorem liftCLM_zero : liftCLM (0 : H →L[ℝ] H) = 0 := by
  ext x <;> simp

theorem liftCLM_one : liftCLM (1 : H →L[ℝ] H) = 1 := by
  ext x <;> rfl

theorem liftCLM_add (S T : H →L[ℝ] H) : liftCLM (S + T) = liftCLM S + liftCLM T := by
  ext x <;> rfl

theorem liftCLM_smul (c : ℝ) (T : H →L[ℝ] H) :
    liftCLM (c • T) = (c : ℂ) • liftCLM T := by
  refine ContinuousLinearMap.ext fun x ↦ ext ?_ ?_
  · change c • T x.re = (c : ℂ).re • T x.re - (c : ℂ).im • T x.im; simp
  · change c • T x.im = (c : ℂ).re • T x.im + (c : ℂ).im • T x.re; simp

theorem liftCLM_comp (S T : H →L[ℝ] H) :
    liftCLM (S.comp T) = (liftCLM S).comp (liftCLM T) := by
  ext x <;> rfl

theorem norm_liftCLM (T : H →L[ℝ] H) : ‖liftCLM T‖ = ‖T‖ := by
  refine le_antisymm ?_ ?_
  · exact LinearMap.mkContinuous_norm_le _ (norm_nonneg T) _
  · refine ContinuousLinearMap.opNorm_le_bound T (norm_nonneg (liftCLM T)) fun v ↦ ?_
    have h1 : ‖(⟨T v, 0⟩ : Complexify H)‖ = ‖T v‖ := by
      rw [norm_def]; simp [Real.sqrt_sq (norm_nonneg (T v))]
    have h2 : ‖(⟨v, 0⟩ : Complexify H)‖ = ‖v‖ := by
      rw [norm_def]; simp [Real.sqrt_sq (norm_nonneg v)]
    have hle := (liftCLM T).le_opNorm ⟨v, 0⟩
    have hval : liftCLM T ⟨v, 0⟩ = ⟨T v, 0⟩ := ext rfl (map_zero T)
    rw [hval, h1, h2] at hle
    exact hle

theorem isSelfAdjoint_liftCLM [CompleteSpace H] (T : H →L[ℝ] H)
    (hsym : ∀ u v : H, inner ℝ (T u) v = inner ℝ u (T v)) :
    IsSelfAdjoint (liftCLM T) := by
  rw [isSelfAdjoint_iff, ContinuousLinearMap.star_eq_adjoint]
  refine ContinuousLinearMap.ext fun x ↦ ?_
  refine ext_inner_right ℂ fun y ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left]
  apply Complex.ext
  · change inner ℝ x.re (T y.re) + inner ℝ x.im (T y.im) =
      inner ℝ (T x.re) y.re + inner ℝ (T x.im) y.im
    rw [hsym x.re y.re, hsym x.im y.im]
  · change inner ℝ x.re (T y.im) - inner ℝ x.im (T y.re) =
      inner ℝ (T x.re) y.im - inner ℝ (T x.im) y.re
    rw [hsym x.re y.im, hsym x.im y.re]

/-- Package a symmetric bounded real operator on `H` as an element of
`CStarAlgebra.selfAdjointSubalgebra (Complexify H →L[ℂ] Complexify H)`. -/
def liftSelfAdjoint [CompleteSpace H] (T : H →L[ℝ] H)
    (hsym : ∀ u v : H, inner ℝ (T u) v = inner ℝ u (T v)) :
    CStarAlgebra.selfAdjointSubalgebra (Complexify H →L[ℂ] Complexify H) :=
  ⟨NormSymAlg.toNormSym ℝ (liftCLM T),
    CStarAlgebra.mem_selfAdjointSubalgebra.mpr (by
      rw [NormSymAlg.ofNormSym_toNormSym]
      exact isSelfAdjoint_liftCLM T hsym)⟩

end Basic

end Complexify

/-! ### 2. Compatible Partial-Symmetry Frame, Weyl Equivariance, and Coordinate `*-Algebra` -/

/-- A strongly connected pairwise orthogonal family of minimal projections in a JB-algebra `M`
with at least four distinct elements `e₀, e₁, e₂, e₃`. -/
structure CoordFrame.{u} (M : Type u) [JBAlgebra M] : Type u where
  /-- The underlying set of minimal projections. -/
  F : Set M
  /-- Every element of `F` is a minimal projection. -/
  hF_min : ∀ f ∈ F, IsMinimalProj f
  /-- Distinct elements of `F` are orthogonal. -/
  hF_orth : ∀ f ∈ F, ∀ g ∈ F, f ≠ g → f * g = 0
  /-- Distinct elements of `F` are strongly connected by a partial symmetry. -/
  hF_conn : ∀ f ∈ F, ∀ g ∈ F, f ≠ g →
    ∃ s : M, f * s = (1 / 2 : ℝ) • s ∧ g * s = (1 / 2 : ℝ) • s ∧ s * s = f + g
  /-- First distinguished minimal projection. -/
  e₀ : ↥F
  /-- Second distinguished minimal projection. -/
  e₁ : ↥F
  /-- Third distinguished minimal projection. -/
  e₂ : ↥F
  /-- Fourth distinguished minimal projection. -/
  e₃ : ↥F
  /-- `e₀ ≠ e₁`. -/
  h01 : e₀ ≠ e₁
  /-- `e₀ ≠ e₂`. -/
  h02 : e₀ ≠ e₂
  /-- `e₀ ≠ e₃`. -/
  h03 : e₀ ≠ e₃
  /-- `e₁ ≠ e₂`. -/
  h12 : e₁ ≠ e₂
  /-- `e₁ ≠ e₃`. -/
  h13 : e₁ ≠ e₃
  /-- `e₂ ≠ e₃`. -/
  h23 : e₂ ≠ e₃

namespace CoordFrame

section Frame

variable {M : Type*} [JBAlgebra M] (fr : CoordFrame M)

theorem min_of (f : ↥fr.F) : IsMinimalProj f.val := fr.hF_min f.val f.property

theorem idem_of (f : ↥fr.F) : f.val * f.val = f.val := (fr.min_of f).1

theorem orth_of {f g : ↥fr.F} (hfg : f ≠ g) : f.val * g.val = 0 :=
  fr.hF_orth f.val f.property g.val g.property (fun h ↦ hfg (Subtype.ext h))

/-- Peirce orthogonality: an element in `M_{1/2}(f) ∩ M_{1/2}(g)` (`f ≠ g`) is annihilated by any
third orthogonal projection `h ∈ F`. -/
theorem mul_eq_zero_of_peirceHalf_pair {f g h : ↥fr.F} (hfg : f ≠ g) (hfh : f ≠ h) (hgh : g ≠ h)
    {w : M} (hfw : f.val * w = (1 / 2 : ℝ) • w) (hgw : g.val * w = (1 / 2 : ℝ) • w) :
    h.val * w = 0 := by
  have hfg_idem : (f.val + g.val) * (f.val + g.val) = f.val + g.val := by
    rw [add_mul, mul_add, mul_add, fr.idem_of f, fr.idem_of g, fr.orth_of hfg,
      mul_comm g.val f.val, fr.orth_of hfg, add_zero, zero_add]
  have hw1 : (f.val + g.val) * w = w := by rw [add_mul, hfw, hgw]; module
  have hh0 : h.val * (f.val + g.val) = 0 := by
    rw [mul_add, mul_comm h.val f.val, fr.orth_of hfh, mul_comm h.val g.val, fr.orth_of hgh,
        add_zero]
  exact mul_eq_zero_of_orthog_proj_mem hfg_idem hh0 hw1

/-- If `v ∈ M_{1/2}(f) ∩ M_{1/2}(g)` satisfies `v * v = f + g` for orthogonal projections `f, g`,
and `(f + g) * w = (1/2) • w`, then `v * (v * w) = (1/4) • w`. -/
theorem symm_mul_mul_of_peirceHalf {f g v w : M}
    (hf : f * f = f) (hg : g * g = g) (hfg : f * g = 0)
    (hfv : f * v = (1 / 2 : ℝ) • v) (hgv : g * v = (1 / 2 : ℝ) • v) (hvv : v * v = f + g)
    (hpw : (f + g) * w = (1 / 2 : ℝ) • w) :
    v * (v * w) = (1 / 4 : ℝ) • w := by
  set p := f + g
  have hp : p * p = p := by
    dsimp only [p]; rw [add_mul, mul_add, mul_add, hf, hg, hfg, mul_comm g f, hfg]; abel
  have hpv : p * v = v := by dsimp only [p]; rw [add_mul, hfv, hgv]; module
  have hvp : v * p = v := by rw [mul_comm, hpv]
  have hvw_half : p * (v * w) = (1 / 2 : ℝ) • (v * w) := by
    rw [mul_comm v w]
    have := CommJordan.mul_mem_peirceHalf_of_mem_peirceOne ℝ hp
      ((CommJordan.mem_peirceHalf_iff ℝ).mpr (by simpa [invOf_eq_inv] using hpw))
      ((CommJordan.mem_peirceOne_iff ℝ).mpr hpv)
    simpa [invOf_eq_inv] using (CommJordan.mem_peirceHalf_iff ℝ).mp this
  have hvvw_half : p * (v * (v * w)) = (1 / 2 : ℝ) • (v * (v * w)) := by
    rw [mul_comm v (v * w)]
    have := CommJordan.mul_mem_peirceHalf_of_mem_peirceOne ℝ hp
      ((CommJordan.mem_peirceHalf_iff ℝ).mpr (by simpa [invOf_eq_inv] using hvw_half))
      ((CommJordan.mem_peirceOne_iff ℝ).mpr hpv)
    simpa [invOf_eq_inv] using (CommJordan.mem_peirceHalf_iff ℝ).mp this
  have h5 := CommJordan.mul_mul_mul_apply ℝ v p v w
  rw [hvp, hpv, hvv, hpw, mul_smul_comm, mul_smul_comm, mul_smul_comm, hpw, hvvw_half] at h5
  linear_combination (norm := module) -h5

/-- Fundamental exchange action: if `v ∈ M_{1/2}(f) ∩ M_{1/2}(g)` satisfies `v * v = f + g`, and
`w ∈ M_{1/2}(g) ∩ M_{1/2}(h)` for pairwise distinct `f, g, h ∈ F`, then the exchange symmetry
`t = (1 - f - g) + v` acts on `w` by `U_t w = 2 • (v * w) ∈ M_{1/2}(f) ∩ M_{1/2}(h)`. -/
theorem exchangeSymm_action_peirceHalf {f g h : ↥fr.F} (hfg : f ≠ g) (hfh : f ≠ h) (hgh : g ≠ h)
    {v w : M} (hfv : f.val * v = (1 / 2 : ℝ) • v) (hgv : g.val * v = (1 / 2 : ℝ) • v)
    (hvv : v * v = f.val + g.val)
    (hgw : g.val * w = (1 / 2 : ℝ) • w) (hhw : h.val * w = (1 / 2 : ℝ) • w) :
    CommJordan.quadOp ℝ ((1 - f.val - g.val) + v) w = (2 : ℝ) • (v * w) ∧
    f.val * ((2 : ℝ) • (v * w)) = (1 / 2 : ℝ) • ((2 : ℝ) • (v * w)) ∧
    h.val * ((2 : ℝ) • (v * w)) = (1 / 2 : ℝ) • ((2 : ℝ) • (v * w)) := by
  have hfw : f.val * w = 0 := fr.mul_eq_zero_of_peirceHalf_pair hgh hfg.symm hfh.symm hgw hhw
  have hhv : h.val * v = 0 := fr.mul_eq_zero_of_peirceHalf_pair hfg hfh hgh hfv hgv
  have hvw_f : f.val * (v * w) = (1 / 2 : ℝ) • (v * w) := by
    have := CommJordan.mul_mem_peirceHalf_of_mem_peirceZero ℝ (fr.idem_of f)
      ((CommJordan.mem_peirceHalf_iff ℝ).mpr (by simpa [invOf_eq_inv] using hfv))
      ((CommJordan.mem_peirceZero_iff ℝ).mpr hfw)
    simpa [invOf_eq_inv] using (CommJordan.mem_peirceHalf_iff ℝ).mp this
  have hvw_h : h.val * (v * w) = (1 / 2 : ℝ) • (v * w) := by
    rw [mul_comm v w]
    have := CommJordan.mul_mem_peirceHalf_of_mem_peirceZero ℝ (fr.idem_of h)
      ((CommJordan.mem_peirceHalf_iff ℝ).mpr (by simpa [invOf_eq_inv] using hhw))
      ((CommJordan.mem_peirceZero_iff ℝ).mpr hhv)
    simpa [invOf_eq_inv] using (CommJordan.mem_peirceHalf_iff ℝ).mp this
  have hvw_g : g.val * (v * w) = 0 :=
    fr.mul_eq_zero_of_peirceHalf_pair hfh hfg hgh.symm hvw_f hvw_h
  have hvv_w : v * (v * w) = (1 / 4 : ℝ) • w :=
    symm_mul_mul_of_peirceHalf (fr.idem_of f) (fr.idem_of g) (fr.orth_of hfg) hfv hgv hvv
      (by rw [add_mul, hfw, hgw, zero_add])
  obtain ⟨htt, _, _, _, _⟩ :=
    exchangeSymm_props (fr.idem_of f) (fr.idem_of g) (fr.orth_of hfg) hfv hgv hvv
  set t := (1 - f.val - g.val) + v
  have htw : t * w = (1 / 2 : ℝ) • w + v * w := by
    dsimp only [t]; rw [add_mul, sub_mul, sub_mul, one_mul, hfw, hgw]; module
  have ht_vw : t * (v * w) = (1 / 2 : ℝ) • (v * w) + (1 / 4 : ℝ) • w := by
    dsimp only [t]; rw [add_mul, sub_mul, sub_mul, one_mul, hvw_f, hvw_g, hvv_w]; module
  have hUt : CommJordan.quadOp ℝ t w = (2 : ℝ) • (v * w) := by
    rw [CommJordan.quadOp_apply, htt, one_mul, htw, mul_add, mul_smul_comm, htw, ht_vw]; module
  exact ⟨hUt, by rw [mul_smul_comm, hvw_f, smul_comm], by rw [mul_smul_comm, hvw_h, smul_comm]⟩

/-- Chosen base partial symmetry between `e₀` and `f` (zero if `f = e₀`). -/
def baseSymm (f : ↥fr.F) : M :=
  @dite _ (f = fr.e₀) (Classical.propDecidable _) (fun _ ↦ 0)
    (fun h ↦ (fr.hF_conn fr.e₀.val fr.e₀.property f.val f.property (fun heq ↦ h
        (Subtype.ext heq.symm))).choose)

theorem baseSymm_e0 : fr.baseSymm fr.e₀ = 0 := by simp [baseSymm]

theorem baseSymm_props {f : ↥fr.F} (hf : f ≠ fr.e₀) :
    fr.e₀.val * fr.baseSymm f = (1 / 2 : ℝ) • fr.baseSymm f ∧
    f.val * fr.baseSymm f = (1 / 2 : ℝ) • fr.baseSymm f ∧
    fr.baseSymm f * fr.baseSymm f = fr.e₀.val + f.val := by
  simp only [baseSymm, hf, ↓reduceDIte]
  exact (fr.hF_conn fr.e₀.val fr.e₀.property f.val f.property (fun heq ↦ hf
      (Subtype.ext heq.symm))).choose_spec

/-- Compatible partial-symmetry frame `s_{f, g}` across all pairs `(f, g) : ↥F × ↥F`. -/
def symmFrame (f g : ↥fr.F) : M :=
  @ite _ (f = g) (Classical.propDecidable _) 0
    (@ite _ (f = fr.e₀) (Classical.propDecidable _) (fr.baseSymm g)
      (@ite _ (g = fr.e₀) (Classical.propDecidable _) (fr.baseSymm f)
        ((2 : ℝ) • (fr.baseSymm f * fr.baseSymm g))))

theorem symmFrame_self (f : ↥fr.F) : fr.symmFrame f f = 0 := by
  simp [symmFrame]

theorem symmFrame_comm (f g : ↥fr.F) : fr.symmFrame f g = fr.symmFrame g f := by
  dsimp only [symmFrame]
  by_cases hfg : f = g
  · subst hfg; simp
  · by_cases hf0 : f = fr.e₀
    · subst hf0; simp [hfg, Ne.symm hfg]
    · by_cases hg0 : g = fr.e₀
      · subst hg0; simp [hfg, Ne.symm hfg]
      · simp [hfg, Ne.symm hfg, hf0, hg0, mul_comm]

theorem symmFrame_e0_left {g : ↥fr.F} (hg : g ≠ fr.e₀) :
    fr.symmFrame fr.e₀ g = fr.baseSymm g := by
  simp [symmFrame, hg.symm]

theorem symmFrame_e0_right {f : ↥fr.F} (hf : f ≠ fr.e₀) :
    fr.symmFrame f fr.e₀ = fr.baseSymm f := by
  rw [fr.symmFrame_comm, fr.symmFrame_e0_left hf]

theorem symmFrame_of_ne {f g : ↥fr.F} (hfg : f ≠ g) (hf0 : f ≠ fr.e₀) (hg0 : g ≠ fr.e₀) :
    fr.symmFrame f g = (2 : ℝ) • (fr.baseSymm f * fr.baseSymm g) := by
  simp [symmFrame, hfg, hf0, hg0]

theorem symmFrame_props {f g : ↥fr.F} (hfg : f ≠ g) :
    f.val * fr.symmFrame f g = (1 / 2 : ℝ) • fr.symmFrame f g ∧
    g.val * fr.symmFrame f g = (1 / 2 : ℝ) • fr.symmFrame f g ∧
    fr.symmFrame f g * fr.symmFrame f g = f.val + g.val := by
  by_cases hf0 : f = fr.e₀
  · subst hf0; rw [fr.symmFrame_e0_left hfg.symm]; exact fr.baseSymm_props hfg.symm
  · by_cases hg0 : g = fr.e₀
    · subst hg0; rw [fr.symmFrame_e0_right hf0]
      obtain ⟨h1, h2, h3⟩ := fr.baseSymm_props hf0
      exact ⟨h2, h1, by rwa [add_comm]⟩
    · rw [fr.symmFrame_of_ne hfg hf0 hg0]
      obtain ⟨he0g, hgg, hssg⟩ := fr.baseSymm_props hg0
      obtain ⟨he0f, hff, hssf⟩ := fr.baseSymm_props hf0
      obtain ⟨hUt, h1, h2⟩ := fr.exchangeSymm_action_peirceHalf hg0 hfg.symm (Ne.symm hf0)
        hgg he0g (by rwa [add_comm]) he0f hff
      obtain ⟨htt, _, hte0, _, htx⟩ :=
        exchangeSymm_props (fr.idem_of g) (fr.idem_of fr.e₀) (fr.orth_of hg0)
          hgg he0g (by rwa [add_comm])
      have htf : CommJordan.quadOp ℝ ((1 - g.val - fr.e₀.val) + fr.baseSymm g) f.val = f.val :=
        htx f.val (fr.orth_of hfg.symm) (fr.orth_of (Ne.symm hf0))
      have hsq : ((2 : ℝ) • (fr.baseSymm f * fr.baseSymm g)) *
          ((2 : ℝ) • (fr.baseSymm f * fr.baseSymm g)) = f.val + g.val := by
        rw [mul_comm (fr.baseSymm f) (fr.baseSymm g), ← hUt, ← quadOp_symm_mul_self htt,
          hssf, map_add, hte0, htf, add_comm]
      rw [mul_comm (fr.baseSymm g) (fr.baseSymm f)] at h1 h2
      exact ⟨h2, h1, hsq⟩

/-- Universal triple-product compatibility `2 • (s_{f,g} * s_{g,h}) = s_{f,h}` for all
pairwise distinct `f, g, h ∈ F`. -/
theorem two_smul_symmFrame_mul {f g h : ↥fr.F} (hfg : f ≠ g) (hgh : g ≠ h) (hfh : f ≠ h) :
    (2 : ℝ) • (fr.symmFrame f g * fr.symmFrame g h) = fr.symmFrame f h := by
  by_cases hg0 : g = fr.e₀
  · subst hg0
    rw [fr.symmFrame_e0_right hfg, fr.symmFrame_e0_left hgh.symm,
      fr.symmFrame_of_ne hfh hfg hgh.symm]
  · by_cases hf0 : f = fr.e₀
    · subst hf0
      rw [fr.symmFrame_e0_left hg0, fr.symmFrame_of_ne hgh hg0 hfh.symm,
        fr.symmFrame_e0_left hfh.symm, mul_smul_comm, smul_smul]
      obtain ⟨h1, h2, h3⟩ := fr.baseSymm_props hg0
      obtain ⟨h4, h5, _⟩ := fr.baseSymm_props hfh.symm
      have hgh0 : g.val * fr.baseSymm h = 0 :=
        fr.mul_eq_zero_of_peirceHalf_pair hfh (Ne.symm hg0) hgh.symm h4 h5
      have h4' := symm_mul_mul_of_peirceHalf (fr.idem_of fr.e₀) (fr.idem_of g) (fr.orth_of hfg)
        h1 h2 h3 (by rw [add_mul, h4, hgh0, add_zero])
      rw [h4', smul_smul]; norm_num
    · by_cases hh0 : h = fr.e₀
      · subst hh0
        rw [fr.symmFrame_e0_right hg0, fr.symmFrame_of_ne hfg hf0 hg0,
          fr.symmFrame_e0_right hf0, mul_comm (fr.baseSymm f), smul_mul_assoc,
          mul_comm _ (fr.baseSymm g), smul_smul]
        obtain ⟨h1, h2, h3⟩ := fr.baseSymm_props hg0
        obtain ⟨h4, h5, _⟩ := fr.baseSymm_props hf0
        have hgf0 : g.val * fr.baseSymm f = 0 :=
          fr.mul_eq_zero_of_peirceHalf_pair (Ne.symm hf0) (Ne.symm hg0) hfg h4 h5
        have h4' := symm_mul_mul_of_peirceHalf (fr.idem_of fr.e₀) (fr.idem_of g)
          (fr.orth_of (Ne.symm hg0)) h1 h2 h3 (by rw [add_mul, h4, hgf0, add_zero])
        rw [h4', smul_smul]; norm_num
      · obtain ⟨he0g, hgg, hssg⟩ := fr.baseSymm_props hg0
        obtain ⟨htt, _, _, _, htx⟩ :=
          exchangeSymm_props (fr.idem_of g) (fr.idem_of fr.e₀) (fr.orth_of hg0)
            hgg he0g (by rwa [add_comm])
        set t := (1 - g.val - fr.e₀.val) + fr.baseSymm g
        have hUt_f : CommJordan.quadOp ℝ t (fr.baseSymm f) = fr.symmFrame f g := by
          obtain ⟨h1, h2, _⟩ := fr.baseSymm_props hf0
          have hact := (fr.exchangeSymm_action_peirceHalf hg0 hfg.symm (Ne.symm hf0)
            hgg he0g (by rwa [add_comm]) h1 h2).1
          rw [hact, mul_comm, fr.symmFrame_of_ne hfg hf0 hg0]
        have hUt_h : CommJordan.quadOp ℝ t (fr.baseSymm h) = fr.symmFrame g h := by
          obtain ⟨h1, h2, _⟩ := fr.baseSymm_props hh0
          have hact := (fr.exchangeSymm_action_peirceHalf hg0 hgh (Ne.symm hh0)
            hgg he0g (by rwa [add_comm]) h1 h2).1
          rw [hact, fr.symmFrame_of_ne hgh hg0 hh0]
        have hUt_fh : CommJordan.quadOp ℝ t (fr.symmFrame f h) = fr.symmFrame f h := by
          obtain ⟨h1, h2, _⟩ := fr.symmFrame_props hfh
          exact htx _ (fr.mul_eq_zero_of_peirceHalf_pair hfh hfg hgh.symm h1 h2)
            (fr.mul_eq_zero_of_peirceHalf_pair hfh hf0 hh0 h1 h2)
        rw [← hUt_f, ← hUt_h, ← quadOp_symm_mul htt, ← map_smul,
          ← fr.symmFrame_of_ne hfh hf0 hh0, hUt_fh]

/-- Global exchange symmetry `swapSymm a b` swapping `a` and `b` and fixing all other `c ∈ F`. -/
def swapSymm (a b : ↥fr.F) : M :=
  @ite _ (a = b) (Classical.propDecidable _) 1 ((1 - a.val - b.val) + fr.symmFrame a b)

/-- Quadratic exchange automorphism `swapQuad a b := U_{swapSymm a b}`. -/
def swapQuad (a b : ↥fr.F) : M →ₗ[ℝ] M :=
  CommJordan.quadOp ℝ (fr.swapSymm a b)

theorem swapQuad_apply (a b : ↥fr.F) (x : M) :
    fr.swapQuad a b x = CommJordan.quadOp ℝ (fr.swapSymm a b) x := by rfl

theorem swapSymm_of_ne {a b : ↥fr.F} (hab : a ≠ b) :
    fr.swapSymm a b = (1 - a.val - b.val) + fr.symmFrame a b := by
  dsimp only [swapSymm]; simp only [hab, ↓reduceIte]

theorem swapSymm_self (a : ↥fr.F) : fr.swapSymm a a = 1 := by
  simp [swapSymm]

theorem swapSymm_comm (a b : ↥fr.F) : fr.swapSymm a b = fr.swapSymm b a := by
  dsimp only [swapSymm]
  by_cases h : a = b
  · subst h; simp
  · simp only [h, Ne.symm h, ↓reduceIte]
    rw [fr.symmFrame_comm, sub_sub, add_comm a.val b.val, ← sub_sub]

theorem swapSymm_sq (a b : ↥fr.F) : fr.swapSymm a b * fr.swapSymm a b = 1 := by
  dsimp only [swapSymm]
  by_cases h : a = b
  · simp [h]
  · simp only [h, ↓reduceIte]
    obtain ⟨h1, h2, h3⟩ := fr.symmFrame_props h
    exact (exchangeSymm_props (fr.idem_of a) (fr.idem_of b) (fr.orth_of h) h1 h2 h3).1

theorem swapQuad_self (a : ↥fr.F) (x : M) : fr.swapQuad a a x = x := by
  dsimp only [swapQuad]
  rw [fr.swapSymm_self, CommJordan.quadOp_apply, one_mul, one_mul, mul_one, one_mul, two_smul]
  abel

theorem swapQuad_comm (a b : ↥fr.F) (x : M) : fr.swapQuad a b x = fr.swapQuad b a x := by
  dsimp only [swapQuad]; rw [fr.swapSymm_comm]

theorem swapQuad_involutive (a b : ↥fr.F) (x : M) :
    fr.swapQuad a b (fr.swapQuad a b x) = x :=
  quadOp_symm_involutive (fr.swapSymm_sq a b) x

theorem swapQuad_mul (a b : ↥fr.F) (x y : M) :
    fr.swapQuad a b (x * y) = fr.swapQuad a b x * fr.swapQuad a b y :=
  quadOp_symm_mul (fr.swapSymm_sq a b) x y

theorem swapQuad_one (a b : ↥fr.F) : fr.swapQuad a b 1 = 1 := by
  dsimp only [swapQuad]; rw [quadOp_one_apply, fr.swapSymm_sq]

theorem swapQuad_fix_of_orth {a b : ↥fr.F} {x : M} (hax : a.val * x = 0) (hbx : b.val * x = 0) :
    fr.swapQuad a b x = x := by
  by_cases hab : a = b
  · subst hab; exact fr.swapQuad_self a x
  · dsimp only [swapQuad, swapSymm]; simp only [hab, ↓reduceIte]
    obtain ⟨h1, h2, h3⟩ := fr.symmFrame_props hab
    exact (exchangeSymm_props (fr.idem_of a) (fr.idem_of b) (fr.orth_of hab) h1 h2 h3).2.2.2.2
      x hax hbx

/-- Action of a list of transpositions as a composition of exchange automorphisms on `M`. -/
def listQuad (L : List (↥fr.F × ↥fr.F)) (x : M) : M :=
  L.foldr (fun p y ↦ fr.swapQuad p.1 p.2 y) x

@[simp] theorem listQuad_nil (x : M) : fr.listQuad [] x = x := by rfl

@[simp] theorem listQuad_cons (p : ↥fr.F × ↥fr.F) (L : List (↥fr.F × ↥fr.F)) (x : M) :
    fr.listQuad (p :: L) x = fr.swapQuad p.1 p.2 (fr.listQuad L x) := by rfl

theorem listQuad_append (L₁ L₂ : List (↥fr.F × ↥fr.F)) (x : M) :
    fr.listQuad (L₁ ++ L₂) x = fr.listQuad L₁ (fr.listQuad L₂ x) := by
  induction L₁ with
  | nil => simp
  | cons p rest ih => simp [ih]

variable [DecidableEq ↥fr.F]

theorem swapQuad_proj (a b c : ↥fr.F) : fr.swapQuad a b c.val = (Equiv.swap a b c).val := by
  by_cases hab : a = b
  · subst hab; simp [fr.swapQuad_self]
  · dsimp only [swapQuad, swapSymm]; simp only [hab, ↓reduceIte]
    obtain ⟨h1, h2, h3⟩ := fr.symmFrame_props hab
    obtain ⟨_, hta, htb, _, htx⟩ :=
      exchangeSymm_props (fr.idem_of a) (fr.idem_of b) (fr.orth_of hab) h1 h2 h3
    by_cases hca : c = a
    · subst c; simp [hta]
    · by_cases hcb : c = b
      · subst c; simp [htb]
      · rw [Equiv.swap_apply_of_ne_of_ne hca hcb]
        exact htx c.val (fr.orth_of (Ne.symm hca)) (fr.orth_of (Ne.symm hcb))

theorem swapQuad_symmFrame (a b c d : ↥fr.F) :
    fr.swapQuad a b (fr.symmFrame c d) =
      fr.symmFrame (Equiv.swap a b c) (Equiv.swap a b d) := by
  by_cases hab : a = b
  · subst hab; simp [fr.swapQuad_self]
  · by_cases hcd : c = d
    · subst hcd; simp [fr.symmFrame_self]
    · dsimp only [swapQuad, swapSymm]; simp only [hab, ↓reduceIte]
      obtain ⟨h1, h2, h3⟩ := fr.symmFrame_props hab
      obtain ⟨_, _, _, hts, htx⟩ :=
        exchangeSymm_props (fr.idem_of a) (fr.idem_of b) (fr.orth_of hab) h1 h2 h3
      by_cases hca : c = a
      · subst c
        by_cases hdb : d = b
        · subst d; simp [hts, fr.symmFrame_comm]
        · rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne (Ne.symm hcd) hdb]
          obtain ⟨h4, h5, _⟩ := fr.symmFrame_props hcd
          have hact := (fr.exchangeSymm_action_peirceHalf (Ne.symm hab) (Ne.symm hdb) hcd
            h2 h1 (by rwa [add_comm]) h4 h5).1
          rw [sub_sub, add_comm b.val a.val, ← sub_sub] at hact
          rw [hact, fr.symmFrame_comm a b,
            fr.two_smul_symmFrame_mul (Ne.symm hab) hcd (Ne.symm hdb)]
      · by_cases hcb : c = b
        · subst c
          by_cases hda : d = a
          · subst d; rw [Equiv.swap_apply_right, Equiv.swap_apply_left, fr.symmFrame_comm b a,
              hts, fr.symmFrame_comm]
          · rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hda (Ne.symm hcd)]
            obtain ⟨h4, h5, _⟩ := fr.symmFrame_props hcd
            have hact := (fr.exchangeSymm_action_peirceHalf hab (Ne.symm hda) hcd
              h1 h2 h3 h4 h5).1
            rw [hact, fr.two_smul_symmFrame_mul hab hcd (Ne.symm hda)]
        · by_cases hda : d = a
          · subst d
            rw [Equiv.swap_apply_of_ne_of_ne hca hcb, Equiv.swap_apply_left,
              fr.symmFrame_comm c a, fr.symmFrame_comm c b]
            obtain ⟨h4, h5, _⟩ := fr.symmFrame_props (Ne.symm hca)
            have hact := (fr.exchangeSymm_action_peirceHalf (Ne.symm hab) (Ne.symm hcb)
              (Ne.symm hca) h2 h1 (by rwa [add_comm]) h4 h5).1
            rw [sub_sub, add_comm b.val a.val, ← sub_sub] at hact
            rw [hact, fr.symmFrame_comm a b,
              fr.two_smul_symmFrame_mul (Ne.symm hab) (Ne.symm hca) (Ne.symm hcb)]
          · by_cases hdb : d = b
            · subst d
              rw [Equiv.swap_apply_of_ne_of_ne hca hcb, Equiv.swap_apply_right,
                fr.symmFrame_comm c b, fr.symmFrame_comm c a]
              obtain ⟨h4, h5, _⟩ := fr.symmFrame_props (Ne.symm hcb)
              have hact := (fr.exchangeSymm_action_peirceHalf hab (Ne.symm hca) (Ne.symm hcb)
                h1 h2 h3 h4 h5).1
              rw [hact, fr.two_smul_symmFrame_mul hab (Ne.symm hcb) (Ne.symm hca)]
            · rw [Equiv.swap_apply_of_ne_of_ne hca hcb, Equiv.swap_apply_of_ne_of_ne hda hdb]
              obtain ⟨h4, h5, _⟩ := fr.symmFrame_props hcd
              exact htx _
                (fr.mul_eq_zero_of_peirceHalf_pair hcd hca hda h4 h5)
                (fr.mul_eq_zero_of_peirceHalf_pair hcd hcb hdb h4 h5)

theorem swapQuad_swapSymm (a b c d : ↥fr.F) :
    fr.swapQuad a b (fr.swapSymm c d) =
      fr.swapSymm (Equiv.swap a b c) (Equiv.swap a b d) := by
  by_cases hcd : c = d
  · subst hcd; rw [fr.swapSymm_self, fr.swapSymm_self, fr.swapQuad_one]
  · have hne : Equiv.swap a b c ≠ Equiv.swap a b d := fun h ↦ hcd ((Equiv.swap a b).injective h)
    dsimp only [swapSymm]; simp only [hcd, hne, ↓reduceIte]
    rw [map_add, map_sub, map_sub, fr.swapQuad_one, fr.swapQuad_proj, fr.swapQuad_proj,
      fr.swapQuad_symmFrame]

/-- Universal braid relation for exchange symmetries on all of `M`. -/
theorem swapQuad_braid (a b c d : ↥fr.F) (x : M) :
    fr.swapQuad a b (fr.swapQuad c d x) =
      fr.swapQuad (Equiv.swap a b c) (Equiv.swap a b d) (fr.swapQuad a b x) := by
  have h := CommJordan.quadOp_quadOp_apply ℝ (fr.swapSymm a b) (fr.swapSymm c d)
    (fr.swapQuad a b x)
  change CommJordan.quadOp ℝ (fr.swapQuad a b (fr.swapSymm c d)) (fr.swapQuad a b x) =
    fr.swapQuad a b (fr.swapQuad c d (fr.swapQuad a b (fr.swapQuad a b x))) at h
  rw [fr.swapQuad_swapSymm, fr.swapQuad_involutive] at h
  exact h.symm

/-- Action of a list of transpositions as a permutation on `↥F`. -/
def permList (L : List (↥fr.F × ↥fr.F)) : Equiv.Perm ↥fr.F :=
  L.foldr (fun p σ ↦ Equiv.swap p.1 p.2 * σ) 1

@[simp] theorem permList_nil : fr.permList [] = 1 := by rfl

@[simp] theorem permList_cons (p : ↥fr.F × ↥fr.F) (L : List (↥fr.F × ↥fr.F)) :
    fr.permList (p :: L) = Equiv.swap p.1 p.2 * fr.permList L := by rfl

theorem permList_append (L₁ L₂ : List (↥fr.F × ↥fr.F)) :
    fr.permList (L₁ ++ L₂) = fr.permList L₁ * fr.permList L₂ := by
  induction L₁ with
  | nil => simp
  | cons p rest ih => simp [ih, mul_assoc]

/-- Predicate asserting that no transposition in `L` mentions `a`. -/
def avoids (a : ↥fr.F) (L : List (↥fr.F × ↥fr.F)) : Prop :=
  ∀ p ∈ L, p.1 ≠ a ∧ p.2 ≠ a

theorem permList_apply_of_avoids {a : ↥fr.F} {L : List (↥fr.F × ↥fr.F)}
    (h : fr.avoids a L) : fr.permList L a = a := by
  induction L with
  | nil => rfl
  | cons p rest ih =>
    have hp := h p (by simp)
    have hrest : fr.avoids a rest := fun q hq ↦ h q (by simp [hq])
    simp only [permList_cons, Equiv.Perm.mul_apply, ih hrest]
    exact Equiv.swap_apply_of_ne_of_ne hp.1.symm hp.2.symm

/-- **List-bubbling lemma**: for any `a : ↥F` and any list `L` of transpositions, `L` can be
rewritten (preserving `permList`, `listQuad`, and any already-avoided element `z`) either to a list
avoiding `a`, or to `(a, b) :: L'` with `b ≠ a` and `L'` avoiding `a`. -/
theorem bubble_avoids (a : ↥fr.F) (S : Set ↥fr.F) (L : List (↥fr.F × ↥fr.F))
    (hS : ∀ p ∈ L, p.1 ∈ S ∧ p.2 ∈ S) :
    (∃ L', fr.avoids a L' ∧ (∀ p ∈ L', p.1 ∈ S ∧ p.2 ∈ S) ∧
      fr.permList L' = fr.permList L ∧ ∀ x, fr.listQuad L' x = fr.listQuad L x) ∨
    (∃ b, b ≠ a ∧ b ∈ S ∧ ∃ L', fr.avoids a L' ∧ (∀ p ∈ L', p.1 ∈ S ∧ p.2 ∈ S) ∧
      fr.permList ((a, b) :: L') = fr.permList L ∧
      ∀ x, fr.listQuad ((a, b) :: L') x = fr.listQuad L x) := by
  induction L with
  | nil =>
    exact Or.inl ⟨[], fun _ hp ↦ False.elim (List.not_mem_nil hp),
      fun _ hp ↦ False.elim (List.not_mem_nil hp), rfl, fun _ ↦ rfl⟩
  | cons p rest ih =>
    rcases p with ⟨c, d⟩
    have hcdS : c ∈ S ∧ d ∈ S := hS (c, d) (by simp)
    have hrestS : ∀ q ∈ rest, q.1 ∈ S ∧ q.2 ∈ S := fun q hq ↦ hS q (by simp [hq])
    rcases ih hrestS with ⟨L', hL'a, hL'S, hperm, hU⟩ | ⟨b, hba, hbS, L', hL'a, hL'S, hperm, hU⟩
    · by_cases hcd : c = d
      · subst d
        refine Or.inl ⟨L', hL'a, hL'S, ?_, fun x ↦ ?_⟩
        · simp [hperm, Equiv.Perm.one_def]
        · simp [hU, fr.swapQuad_self]
      · by_cases hca : c = a
        · subst c
          exact Or.inr ⟨d, Ne.symm hcd, hcdS.2, L', hL'a, hL'S,
            by simp [hperm], fun x ↦ by simp [hU]⟩
        · by_cases hda : d = a
          · subst d
            exact Or.inr ⟨c, hcd, hcdS.1, L', hL'a, hL'S,
              by simp [hperm, Equiv.swap_comm], fun x ↦ by simp [hU, fr.swapQuad_comm]⟩
          · refine Or.inl ⟨(c, d) :: L', ?_, ?_, by simp [hperm], fun x ↦ by simp [hU]⟩
            · intro q hq
              rcases List.mem_cons.mp hq with rfl | hq
              · exact ⟨hca, hda⟩
              · exact hL'a q hq
            · intro q hq
              rcases List.mem_cons.mp hq with rfl | hq
              · exact hcdS
              · exact hL'S q hq
    · by_cases hcd : c = d
      · subst d
        exact Or.inr ⟨b, hba, hbS, L', hL'a, hL'S,
          by simp [hperm, Equiv.Perm.one_def], fun x ↦ by simp [hU, fr.swapQuad_self]⟩
      · by_cases hca : c = a
        · subst c
          by_cases hdb : d = b
          · subst d
            refine Or.inl ⟨L', hL'a, hL'S, ?_, fun x ↦ ?_⟩
            · simp [← hperm, ← mul_assoc]
            · simp only [listQuad_cons, ← hU, fr.swapQuad_involutive]
          · refine Or.inr ⟨b, hba, hbS, (b, d) :: L', ?_, ?_, ?_, fun x ↦ ?_⟩
            · intro q hq
              rcases List.mem_cons.mp hq with rfl | hq
              · exact ⟨hba, Ne.symm hcd⟩
              · exact hL'a q hq
            · intro q hq
              rcases List.mem_cons.mp hq with rfl | hq
              · exact ⟨hbS, hcdS.2⟩
              · exact hL'S q hq
            · simp only [permList_cons, ← hperm, ← mul_assoc]
              congr 1
              ext z
              simp only [Equiv.Perm.mul_apply]
              by_cases hza : z = a
              · subst z
                simp [Equiv.swap_apply_of_ne_of_ne hba (Ne.symm hdb),
                  Equiv.swap_apply_of_ne_of_ne hba.symm hcd]
              · by_cases hzb : z = b
                · subst z; simp [Equiv.swap_apply_of_ne_of_ne (Ne.symm hcd) hdb]
                · by_cases hzd : z = d
                  · subst z; simp [Equiv.swap_apply_of_ne_of_ne (Ne.symm hcd) hdb]
                  · simp [Equiv.swap_apply_of_ne_of_ne hza hzb,
                      Equiv.swap_apply_of_ne_of_ne hza hzd,
                      Equiv.swap_apply_of_ne_of_ne hzb hzd]
            · simp only [listQuad_cons, ← hU]
              have hbr := fr.swapQuad_braid a b b d (fr.listQuad L' x)
              rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne (Ne.symm hcd) hdb] at hbr
              exact hbr
        · by_cases hda : d = a
          · subst d
            by_cases hcb : c = b
            · subst c
              refine Or.inl ⟨L', hL'a, hL'S, ?_, fun x ↦ ?_⟩
              · simp [← hperm, ← mul_assoc, Equiv.swap_comm]
              · simp only [listQuad_cons, ← hU, fr.swapQuad_comm b a, fr.swapQuad_involutive]
            · refine Or.inr ⟨b, hba, hbS, (b, c) :: L', ?_, ?_, ?_, fun x ↦ ?_⟩
              · intro q hq
                rcases List.mem_cons.mp hq with rfl | hq
                · exact ⟨hba, hcd⟩
                · exact hL'a q hq
              · intro q hq
                rcases List.mem_cons.mp hq with rfl | hq
                · exact ⟨hbS, hcdS.1⟩
                · exact hL'S q hq
              · simp only [permList_cons, ← hperm, ← mul_assoc, Equiv.swap_comm c a]
                congr 1
                ext z
                simp only [Equiv.Perm.mul_apply]
                by_cases hza : z = a
                · subst z
                  simp [Equiv.swap_apply_of_ne_of_ne hba (Ne.symm hcb),
                    Equiv.swap_apply_of_ne_of_ne hba.symm (Ne.symm hcd)]
                · by_cases hzb : z = b
                  · subst z; simp [Equiv.swap_apply_of_ne_of_ne hcd hcb]
                  · by_cases hzc : z = c
                    · subst z; simp [Equiv.swap_apply_of_ne_of_ne hcd hcb]
                    · simp [Equiv.swap_apply_of_ne_of_ne hza hzb,
                        Equiv.swap_apply_of_ne_of_ne hza hzc,
                        Equiv.swap_apply_of_ne_of_ne hzb hzc]
              · simp only [listQuad_cons, ← hU, fr.swapQuad_comm c a]
                have hbr := fr.swapQuad_braid a b b c (fr.listQuad L' x)
                rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hcd hcb] at hbr
                exact hbr
          · set b' := Equiv.swap c d b
            have hb'a : b' ≠ a := fun h ↦ hba (by
              have := congrArg (Equiv.swap c d) h
              rw [Equiv.swap_apply_self, Equiv.swap_apply_of_ne_of_ne (Ne.symm hca) (Ne.symm hda)]
                at this
              exact this)
            have hb'S : b' ∈ S := by
              dsimp only [b']
              by_cases hbc : b = c
              · subst b; simp [hcdS.2]
              · by_cases hbd : b = d
                · subst b; simp [hcdS.1]
                · rw [Equiv.swap_apply_of_ne_of_ne hbc hbd]; exact hbS
            refine Or.inr ⟨b', hb'a, hb'S, (c, d) :: L', ?_, ?_, ?_, fun x ↦ ?_⟩
            · intro q hq
              rcases List.mem_cons.mp hq with rfl | hq
              · exact ⟨hca, hda⟩
              · exact hL'a q hq
            · intro q hq
              rcases List.mem_cons.mp hq with rfl | hq
              · exact hcdS
              · exact hL'S q hq
            · simp only [permList_cons, ← hperm, ← mul_assoc]
              congr 1
              have ha_fix : Equiv.swap c d a = a :=
                Equiv.swap_apply_of_ne_of_ne (Ne.symm hca) (Ne.symm hda)
              ext z
              simp only [Equiv.Perm.mul_apply, b']
              by_cases hza : z = a
              · subst hza; simp [ha_fix]
              · by_cases hzb : z = b
                · subst hzb; simp [ha_fix]
                · have h1 : Equiv.swap c d z ≠ a :=
                    fun h ↦ hza ((Equiv.swap c d).injective (h.trans ha_fix.symm))
                  have h2 : Equiv.swap c d z ≠ Equiv.swap c d b :=
                    fun h ↦ hzb ((Equiv.swap c d).injective h)
                  rw [Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne hza hzb]
            · simp only [listQuad_cons, ← hU]
              have hbr := fr.swapQuad_braid c d a b (fr.listQuad L' x)
              rw [Equiv.swap_apply_of_ne_of_ne (Ne.symm hca) (Ne.symm hda)] at hbr
              exact hbr.symm

/-- **Weyl-group equivariance on `M_{e₀, e₁}`**: if a list of transpositions fixes both `e₀` and
`e₁`, then the corresponding product of exchange automorphisms fixes every `u ∈ M_{e₀, e₁}`. -/
theorem listQuad_eq_of_fix_e0_e1 {L : List (↥fr.F × ↥fr.F)}
    (h0 : fr.permList L fr.e₀ = fr.e₀) (h1 : fr.permList L fr.e₁ = fr.e₁)
    {u : M} (hu0 : fr.e₀.val * u = (1 / 2 : ℝ) • u) (hu1 : fr.e₁.val * u = (1 / 2 : ℝ) • u) :
    fr.listQuad L u = u := by
  have hstep1 : ∃ L₁, fr.avoids fr.e₀ L₁ ∧ fr.permList L₁ = fr.permList L ∧
      ∀ x, fr.listQuad L₁ x = fr.listQuad L x := by
    rcases fr.bubble_avoids fr.e₀ Set.univ L (fun _ _ ↦ ⟨trivial, trivial⟩) with
      ⟨L₁, hL₁, _, hp, hU⟩ | ⟨b, hba, _, L₁, hL₁, _, hp, _⟩
    · exact ⟨L₁, hL₁, hp, hU⟩
    · exfalso
      have h' : fr.permList ((fr.e₀, b) :: L₁) fr.e₀ = b := by
        simp [fr.permList_apply_of_avoids hL₁]
      rw [hp, h0] at h'
      exact hba h'.symm
  obtain ⟨L₁, hL₁0, hperm1, hU1⟩ := hstep1
  have hstep2 : ∃ L₂, fr.avoids fr.e₀ L₂ ∧ fr.avoids fr.e₁ L₂ ∧
      ∀ x, fr.listQuad L₂ x = fr.listQuad L₁ x := by
    have hS1 : ∀ p ∈ L₁, p.1 ∈ {z : ↥fr.F | z ≠ fr.e₀} ∧ p.2 ∈ {z : ↥fr.F | z ≠ fr.e₀} :=
      hL₁0
    rcases fr.bubble_avoids fr.e₁ {z : ↥fr.F | z ≠ fr.e₀} L₁ hS1 with
      ⟨L₂, hL₂1, hL₂0, _, hU2⟩ | ⟨b, hba, _, L₂, hL₂1, _, hp2, _⟩
    · exact ⟨L₂, hL₂0, hL₂1, hU2⟩
    · exfalso
      have h' : fr.permList ((fr.e₁, b) :: L₂) fr.e₁ = b := by
        simp [fr.permList_apply_of_avoids hL₂1]
      rw [hp2, hperm1, h1] at h'
      exact hba h'.symm
  obtain ⟨L₂, hL₂0, hL₂1, hU2⟩ := hstep2
  rw [← hU1 u, ← hU2 u]
  clear hU1 hU2 hperm1 hL₁0 h0 h1 L L₁
  induction L₂ with
  | nil => rfl
  | cons p rest ih =>
    have hp0 := hL₂0 p (by simp)
    have hp1 := hL₂1 p (by simp)
    rw [listQuad_cons, ih (fun q hq ↦ hL₂0 q (by simp [hq])) (fun q hq ↦ hL₂1 q (by simp [hq]))]
    exact fr.swapQuad_fix_of_orth
      (fr.mul_eq_zero_of_peirceHalf_pair fr.h01 hp0.1.symm hp1.1.symm hu0 hu1)
      (fr.mul_eq_zero_of_peirceHalf_pair fr.h01 hp0.2.symm hp1.2.symm hu0 hu1)

/-- Canonical Weyl-equivariant transport `Φ f g : M → M` sending `M_{f, g}` into `M_{e₀, e₁}`. -/
def transport (f g : ↥fr.F) (w : M) : M :=
  fr.swapQuad (Equiv.swap f fr.e₀ g) fr.e₁ (fr.swapQuad f fr.e₀ w)

theorem transport_apply (f g : ↥fr.F) (w : M) :
    fr.transport f g w = fr.swapQuad (Equiv.swap f fr.e₀ g) fr.e₁ (fr.swapQuad f fr.e₀ w) := by rfl

theorem transport_zero (f g : ↥fr.F) : fr.transport f g 0 = 0 := by
  rw [transport_apply, map_zero, map_zero]

theorem transport_add (f g : ↥fr.F) (x y : M) :
    fr.transport f g (x + y) = fr.transport f g x + fr.transport f g y := by
  rw [transport_apply, transport_apply, transport_apply, map_add, map_add]

theorem transport_smul (f g : ↥fr.F) (c : ℝ) (x : M) :
    fr.transport f g (c • x) = c • fr.transport f g x := by
  rw [transport_apply, transport_apply, map_smul, map_smul]

theorem transport_mul (f g : ↥fr.F) (x y : M) :
    fr.transport f g (x * y) = fr.transport f g x * fr.transport f g y := by
  rw [transport_apply, transport_apply, transport_apply, fr.swapQuad_mul, fr.swapQuad_mul]

theorem norm_transport (f g : ↥fr.F) (x : M) : ‖fr.transport f g x‖ = ‖x‖ := by
  rw [transport_apply, fr.swapQuad_apply, fr.swapQuad_apply,
    norm_quadOp_symm (fr.swapSymm_sq _ _), norm_quadOp_symm (fr.swapSymm_sq _ _)]

theorem transport_mem_e0_e1 {f g : ↥fr.F} (hfg : f ≠ g) {w : M}
    (hfw : f.val * w = (1 / 2 : ℝ) • w) (hgw : g.val * w = (1 / 2 : ℝ) • w) :
    fr.e₀.val * fr.transport f g w = (1 / 2 : ℝ) • fr.transport f g w ∧
    fr.e₁.val * fr.transport f g w = (1 / 2 : ℝ) • fr.transport f g w := by
  set g' := Equiv.swap f fr.e₀ g
  have hg'0 : g' ≠ fr.e₀ := fun h ↦ hfg (by
    have := congrArg (Equiv.swap f fr.e₀) h
    simpa [g'] using this.symm)
  have h1 : fr.e₀.val * fr.swapQuad f fr.e₀ w = (1 / 2 : ℝ) • fr.swapQuad f fr.e₀ w := by
    have := fr.swapQuad_mul f fr.e₀ f.val w
    rw [fr.swapQuad_proj, Equiv.swap_apply_left, hfw, map_smul] at this
    exact this.symm
  have h2 : g'.val * fr.swapQuad f fr.e₀ w = (1 / 2 : ℝ) • fr.swapQuad f fr.e₀ w := by
    have := fr.swapQuad_mul f fr.e₀ g.val w
    rw [fr.swapQuad_proj, hgw, map_smul] at this
    exact this.symm
  refine ⟨?_, ?_⟩
  · have := fr.swapQuad_mul g' fr.e₁ fr.e₀.val (fr.swapQuad f fr.e₀ w)
    rw [fr.swapQuad_proj, Equiv.swap_apply_of_ne_of_ne hg'0.symm fr.h01, h1, map_smul] at this
    exact this.symm
  · have := fr.swapQuad_mul g' fr.e₁ g'.val (fr.swapQuad f fr.e₀ w)
    rw [fr.swapQuad_proj, Equiv.swap_apply_left, h2, map_smul] at this
    exact this.symm

theorem transport_e0_e1 (w : M) : fr.transport fr.e₀ fr.e₁ w = w := by
  dsimp only [transport]
  rw [Equiv.swap_self, Equiv.refl_apply, fr.swapQuad_self, fr.swapQuad_self]

theorem transport_e0_e2 (w : M) : fr.transport fr.e₀ fr.e₂ w = fr.swapQuad fr.e₁ fr.e₂ w := by
  dsimp only [transport]
  rw [Equiv.swap_self, Equiv.refl_apply, fr.swapQuad_self, fr.swapQuad_comm]

theorem transport_e2_e1 (w : M) : fr.transport fr.e₂ fr.e₁ w = fr.swapQuad fr.e₀ fr.e₂ w := by
  dsimp only [transport]
  rw [Equiv.swap_apply_of_ne_of_ne fr.h12 fr.h01.symm, fr.swapQuad_self, fr.swapQuad_comm]

theorem transport_equivariant (p q : ↥fr.F) {f g : ↥fr.F} (hfg : f ≠ g) {w : M}
    (hfw : f.val * w = (1 / 2 : ℝ) • w) (hgw : g.val * w = (1 / 2 : ℝ) • w) :
    fr.transport (Equiv.swap p q f) (Equiv.swap p q g) (fr.swapQuad p q w) =
      fr.transport f g w := by
  set τ := Equiv.swap p q
  set L : List (↥fr.F × ↥fr.F) :=
    [(Equiv.swap (τ f) fr.e₀ (τ g), fr.e₁), (τ f, fr.e₀), (p, q),
      (f, fr.e₀), (Equiv.swap f fr.e₀ g, fr.e₁)]
  have hg'0 : Equiv.swap f fr.e₀ g ≠ fr.e₀ := fun h ↦ hfg (by
    have := congrArg (Equiv.swap f fr.e₀) h; simpa using this.symm)
  have hτg'0 : Equiv.swap (τ f) fr.e₀ (τ g) ≠ fr.e₀ := fun h ↦ hfg (τ.injective (by
    have := congrArg (Equiv.swap (τ f) fr.e₀) h; simpa using this.symm))
  have hL0 : fr.permList L fr.e₀ = fr.e₀ := by
    simp only [L, permList_cons, permList_nil, mul_one, Equiv.Perm.mul_apply, τ]
    rw [Equiv.swap_apply_of_ne_of_ne hg'0.symm fr.h01, Equiv.swap_apply_right,
      Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hτg'0.symm fr.h01]
  have hL1 : fr.permList L fr.e₁ = fr.e₁ := by
    simp only [L, permList_cons, permList_nil, mul_one, Equiv.Perm.mul_apply, τ]
    rw [Equiv.swap_apply_right, Equiv.swap_apply_self, Equiv.swap_apply_left]
  obtain ⟨hu0, hu1⟩ := fr.transport_mem_e0_e1 hfg hfw hgw
  have hfix := fr.listQuad_eq_of_fix_e0_e1 hL0 hL1 hu0 hu1
  simp only [L, listQuad_cons, listQuad_nil, transport, fr.swapQuad_involutive] at hfix
  exact hfix

theorem transport_swap_eq_swapQuad_e0_e1 {f g : ↥fr.F} (hfg : f ≠ g) {w : M}
    (hfw : f.val * w = (1 / 2 : ℝ) • w) (hgw : g.val * w = (1 / 2 : ℝ) • w) :
    fr.transport g f w = fr.swapQuad fr.e₀ fr.e₁ (fr.transport f g w) := by
  set L : List (↥fr.F × ↥fr.F) :=
    [(fr.e₀, fr.e₁), (Equiv.swap g fr.e₀ f, fr.e₁), (g, fr.e₀),
      (f, fr.e₀), (Equiv.swap f fr.e₀ g, fr.e₁)]
  have hg'0 : Equiv.swap f fr.e₀ g ≠ fr.e₀ := fun h ↦ hfg (by
    have := congrArg (Equiv.swap f fr.e₀) h; simpa using this.symm)
  have hf'0 : Equiv.swap g fr.e₀ f ≠ fr.e₀ := fun h ↦ hfg (by
    have := congrArg (Equiv.swap g fr.e₀) h; simpa using this)
  have hL0 : fr.permList L fr.e₀ = fr.e₀ := by
    simp only [L, permList_cons, permList_nil, mul_one, Equiv.Perm.mul_apply]
    rw [Equiv.swap_apply_of_ne_of_ne hg'0.symm fr.h01, Equiv.swap_apply_right,
      Equiv.swap_apply_left, Equiv.swap_apply_right]
  have hL1 : fr.permList L fr.e₁ = fr.e₁ := by
    simp only [L, permList_cons, permList_nil, mul_one, Equiv.Perm.mul_apply]
    rw [Equiv.swap_apply_right, Equiv.swap_apply_self, Equiv.swap_apply_left,
      Equiv.swap_apply_of_ne_of_ne hf'0.symm fr.h01, Equiv.swap_apply_left]
  obtain ⟨hu0, hu1⟩ := fr.transport_mem_e0_e1 hfg hfw hgw
  have hfix := fr.listQuad_eq_of_fix_e0_e1 hL0 hL1 hu0 hu1
  simp only [L, listQuad_cons, listQuad_nil, transport, fr.swapQuad_involutive] at hfix
  have := congrArg (fr.swapQuad fr.e₀ fr.e₁) hfix
  rwa [fr.swapQuad_involutive] at this

theorem transport_symmFrame {f g : ↥fr.F} (hfg : f ≠ g) :
    fr.transport f g (fr.symmFrame f g) = fr.symmFrame fr.e₀ fr.e₁ := by
  dsimp only [transport]
  have hg'0 : Equiv.swap f fr.e₀ g ≠ fr.e₀ := fun h ↦ hfg (by
    have := congrArg (Equiv.swap f fr.e₀) h; simpa using this.symm)
  rw [fr.swapQuad_symmFrame, Equiv.swap_apply_left, fr.swapQuad_symmFrame,
    Equiv.swap_apply_of_ne_of_ne hg'0.symm fr.h01, Equiv.swap_apply_left]

end Frame

end CoordFrame

end PaperLib.JBAlgebra.TypeIFactorCoordFrame

end
