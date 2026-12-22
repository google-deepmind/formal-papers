/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Complex.HalfPlaneStability.Basic
public import PaperLib.Analysis.Complex.OrderedRoots
public import PaperLib.Analysis.Polynomial.PolyaFrequency.Basic
public import Mathlib.Analysis.Convex.Basic

import Mathlib.Analysis.Complex.Convex

/-!
# Complex Polynomial Hurwitz Stability and Half-Plane Foundations

Basic theory of shifted open half-planes `Complex.openLeftHalfPlaneAt` and
`Complex.openRightHalfPlaneAt`, complex Hurwitz stability `Polynomial.IsComplexHurwitzStable`,
bridges to real `PaperLib.Polynomial.IsHurwitzStable` and upper-half-plane
`Polynomial.IsHalfPlaneStable`, ordered maximum root real part `Polynomial.maxRootRe`,
and openness of the Hurwitz locus.

## Main declarations

* `Complex.openLeftHalfPlaneAt`, `Complex.openRightHalfPlaneAt`: shifted open half-planes in `ℂ`,
  with openness, convexity, and rotation characterizations.
* `Polynomial.IsComplexHurwitzStable`: predicate asserting `P ≠ 0` and all complex roots have
  strictly negative real part, with root-multiset, shift, product, and real-polynomial bridges.
* `Polynomial.IsComplexHurwitzStable.re_coeff_pred_pos_of_monic`: Vieta necessity
  `0 < (P.coeff (P.natDegree - 1)).re` for monic complex Hurwitz-stable polynomials.
* `Polynomial.maxRootRe`, `Polynomial.continuous_maxRootRe`,
  `Polynomial.isOpen_setOf_roots_mem_openLeftHalfPlaneAt`,
  `Polynomial.isOpen_setOf_isComplexHurwitzStable_monicCoeffPoly`: continuity of the maximal
  root real part and openness of the shifted and standard Hurwitz loci in `Fin n → ℂ`.

## References

* Anthony Hastir, Riccardo Muolo, *A generalized Routh-Hurwitz criterion for the stability
  analysis of polynomials with complex coefficients: application to the PI-control of vibrating
  structures*, arXiv:2307.02823 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set Topology

/-! ### 1. Open Left and Right Half-Planes -/

namespace Complex

/-- The shifted open left half-plane `{s : ℂ | s.re < ξ}`. -/
def openLeftHalfPlaneAt (ξ : ℝ) : Set ℂ := {s | s.re < ξ}

/-- Definitional unfolding of `Complex.openLeftHalfPlaneAt`. -/
theorem openLeftHalfPlaneAt_def (ξ : ℝ) : openLeftHalfPlaneAt ξ = {s : ℂ | s.re < ξ} := rfl

@[simp, grind =] theorem mem_openLeftHalfPlaneAt_iff (ξ : ℝ) (s : ℂ) :
    s ∈ openLeftHalfPlaneAt ξ ↔ s.re < ξ := Iff.rfl

/-- Every shifted open left half-plane `Complex.openLeftHalfPlaneAt ξ` is open in `ℂ`. -/
theorem isOpen_openLeftHalfPlaneAt (ξ : ℝ) : IsOpen (openLeftHalfPlaneAt ξ) :=
  isOpen_lt continuous_re continuous_const

/-- Every shifted open left half-plane `Complex.openLeftHalfPlaneAt ξ` is convex over `ℝ`. -/
theorem convex_openLeftHalfPlaneAt (ξ : ℝ) : Convex ℝ (openLeftHalfPlaneAt ξ) :=
  convex_halfSpace_re_lt ξ

/-- Monotonicity of `Complex.openLeftHalfPlaneAt` in the threshold `ξ`. -/
theorem openLeftHalfPlaneAt_mono {ξ₁ ξ₂ : ℝ} (h : ξ₁ ≤ ξ₂) :
    openLeftHalfPlaneAt ξ₁ ⊆ openLeftHalfPlaneAt ξ₂ := fun _ hs ↦ lt_of_lt_of_le hs h

theorem add_ofReal_mem_openLeftHalfPlaneAt_iff {ξ η : ℝ} {s : ℂ} :
    s + (η : ℂ) ∈ openLeftHalfPlaneAt ξ ↔ s ∈ openLeftHalfPlaneAt (ξ - η) := by
  simp [lt_sub_iff_add_lt]

theorem star_mem_openLeftHalfPlaneAt_iff {ξ : ℝ} {s : ℂ} :
    star s ∈ openLeftHalfPlaneAt ξ ↔ s ∈ openLeftHalfPlaneAt ξ := by simp

/-- The shifted open right half-plane `{s : ℂ | ξ < s.re}`. -/
def openRightHalfPlaneAt (ξ : ℝ) : Set ℂ := {s | ξ < s.re}

/-- Definitional unfolding of `Complex.openRightHalfPlaneAt`. -/
theorem openRightHalfPlaneAt_def (ξ : ℝ) : openRightHalfPlaneAt ξ = {s : ℂ | ξ < s.re} := rfl

@[simp, grind =] theorem mem_openRightHalfPlaneAt_iff (ξ : ℝ) (s : ℂ) :
    s ∈ openRightHalfPlaneAt ξ ↔ ξ < s.re := Iff.rfl

/-- Every shifted open right half-plane `Complex.openRightHalfPlaneAt ξ` is open in `ℂ`. -/
theorem isOpen_openRightHalfPlaneAt (ξ : ℝ) : IsOpen (openRightHalfPlaneAt ξ) :=
  isOpen_lt continuous_const continuous_re

/-- Every shifted open right half-plane `Complex.openRightHalfPlaneAt ξ` is convex over `ℝ`. -/
theorem convex_openRightHalfPlaneAt (ξ : ℝ) : Convex ℝ (openRightHalfPlaneAt ξ) :=
  convex_halfSpace_re_gt ξ

/-- Antitonicity of `Complex.openRightHalfPlaneAt` in the threshold `ξ`. -/
theorem openRightHalfPlaneAt_antitone {ξ₁ ξ₂ : ℝ} (h : ξ₁ ≤ ξ₂) :
    openRightHalfPlaneAt ξ₂ ⊆ openRightHalfPlaneAt ξ₁ := fun _ hs ↦ lt_of_le_of_lt h hs

theorem neg_mem_openLeftHalfPlaneAt_iff {ξ : ℝ} {s : ℂ} :
    -s ∈ openLeftHalfPlaneAt (-ξ) ↔ s ∈ openRightHalfPlaneAt ξ := by simp

theorem I_mul_mem_openLeftHalfPlaneAt_iff (ξ : ℝ) (z : ℂ) :
    I * z ∈ openLeftHalfPlaneAt ξ ↔ -ξ < z.im := by simp [neg_lt]

theorem I_mul_mem_openLeftHalfPlaneAt_zero_iff (z : ℂ) :
    I * z ∈ openLeftHalfPlaneAt 0 ↔ 0 < z.im := by simp

theorem neg_I_mul_mem_openLeftHalfPlaneAt_zero_iff (z : ℂ) :
    -(I * z) ∈ openLeftHalfPlaneAt 0 ↔ z.im < 0 := by simp

end Complex

/-! ### 2. Complex Polynomial Hurwitz Stability -/

namespace Polynomial

section ComplexHurwitz

/-- A complex polynomial `P : ℂ[X]` is **complex Hurwitz stable** if `P ≠ 0` and every complex
root `z : ℂ` of `P` has `z.re < 0`. -/
def IsComplexHurwitzStable (P : ℂ[X]) : Prop := P ≠ 0 ∧ ∀ z : ℂ, P.eval z = 0 → z.re < 0

/-- Definitional unfolding of `Polynomial.IsComplexHurwitzStable`. -/
theorem isComplexHurwitzStable_def (P : ℂ[X]) :
    P.IsComplexHurwitzStable = (P ≠ 0 ∧ ∀ z : ℂ, P.eval z = 0 → z.re < 0) := rfl

@[grind =] theorem isComplexHurwitzStable_iff (P : ℂ[X]) :
    P.IsComplexHurwitzStable ↔ P ≠ 0 ∧ ∀ z : ℂ, P.eval z = 0 → z.re < 0 := Iff.rfl

/-- Every complex Hurwitz-stable polynomial is nonzero. -/
theorem IsComplexHurwitzStable.ne_zero {P : ℂ[X]} (hP : P.IsComplexHurwitzStable) : P ≠ 0 :=
  hP.1

/-- Every complex root of a complex Hurwitz-stable polynomial has strictly negative real part. -/
theorem IsComplexHurwitzStable.re_neg_of_eval_eq_zero {P : ℂ[X]} (hP : P.IsComplexHurwitzStable)
    {z : ℂ} (hz : P.eval z = 0) : z.re < 0 := hP.2 z hz

/-- Every complex root of a complex Hurwitz-stable polynomial lies in
`Complex.openLeftHalfPlaneAt 0`. -/
theorem IsComplexHurwitzStable.mem_openLeftHalfPlaneAt_zero {P : ℂ[X]}
    (hP : P.IsComplexHurwitzStable) {z : ℂ} (hz : P.eval z = 0) :
    z ∈ Complex.openLeftHalfPlaneAt 0 := hP.re_neg_of_eval_eq_zero hz

theorem isComplexHurwitzStable_iff_roots_mem_openLeftHalfPlaneAt {P : ℂ[X]} :
    P.IsComplexHurwitzStable ↔
      P ≠ 0 ∧ ∀ z ∈ P.roots, z ∈ Complex.openLeftHalfPlaneAt 0 :=
  ⟨fun h ↦ ⟨h.1, fun z hz ↦ h.2 z ((mem_roots h.1).mp hz)⟩,
    fun ⟨h0, hr⟩ ↦ ⟨h0, fun z hz ↦ hr z ((mem_roots h0).mpr hz)⟩⟩

/-- A nonzero complex polynomial `P` is complex Hurwitz stable if and only if every root in its
root multiset has strictly negative real part. -/
theorem isComplexHurwitzStable_iff_roots_re_neg {P : ℂ[X]} (hP : P ≠ 0) :
    P.IsComplexHurwitzStable ↔ ∀ z ∈ P.roots, z.re < 0 :=
  isComplexHurwitzStable_iff_roots_mem_openLeftHalfPlaneAt.trans (and_iff_right hP)

/-- Complex Hurwitz stability in terms of nonvanishing on `{z : ℂ | 0 ≤ z.re}`. -/
theorem isComplexHurwitzStable_iff_forall {P : ℂ[X]} :
    P.IsComplexHurwitzStable ↔ ∀ z : ℂ, 0 ≤ z.re → P.eval z ≠ 0 :=
  ⟨fun h z hz hev ↦ not_lt_of_ge hz (h.re_neg_of_eval_eq_zero hev), fun h ↦
    ⟨fun h0 ↦ h 0 (by simp) (by simp [h0]), fun z hz ↦ by
      by_contra hge; push Not at hge; exact h z hge hz⟩⟩

@[simp] theorem not_isComplexHurwitzStable_zero : ¬ (0 : ℂ[X]).IsComplexHurwitzStable :=
  fun h ↦ h.ne_zero rfl

@[simp, grind =] theorem isComplexHurwitzStable_C_iff {c : ℂ} :
    (C c).IsComplexHurwitzStable ↔ c ≠ 0 := by
  rw [isComplexHurwitzStable_iff_forall]
  exact ⟨fun h hc ↦ h 0 (by simp) (by simp [hc]), fun hc _ _ ↦ by simpa using hc⟩

/-- Any nonzero constant polynomial `C c` is complex Hurwitz stable. -/
theorem isComplexHurwitzStable_C {c : ℂ} (hc : c ≠ 0) : (C c).IsComplexHurwitzStable :=
  isComplexHurwitzStable_C_iff.mpr hc

@[simp] theorem isComplexHurwitzStable_one : (1 : ℂ[X]).IsComplexHurwitzStable := by
  simpa using isComplexHurwitzStable_C one_ne_zero

@[simp, grind =] theorem isComplexHurwitzStable_X_sub_C_iff {w : ℂ} :
    (X - C w).IsComplexHurwitzStable ↔ w.re < 0 := by
  rw [isComplexHurwitzStable_iff_forall]
  refine ⟨fun h ↦ ?_, fun hw z hz heq ↦ ?_⟩
  · by_contra hle; push Not at hle; exact h w hle (by simp)
  · have hzw : z = w := sub_eq_zero.mp (by simpa using heq); rw [hzw] at hz; linarith

@[simp, grind =] theorem isComplexHurwitzStable_X_add_C_iff {w : ℂ} :
    (X + C w).IsComplexHurwitzStable ↔ 0 < w.re := by
  rw [show X + C w = X - C (-w) by simp [sub_eq_add_neg], isComplexHurwitzStable_X_sub_C_iff]; simp

@[simp, grind =] theorem isComplexHurwitzStable_mul_iff {P Q : ℂ[X]} :
    (P * Q).IsComplexHurwitzStable ↔ P.IsComplexHurwitzStable ∧ Q.IsComplexHurwitzStable := by
  simp_rw [isComplexHurwitzStable_iff_forall, eval_mul, mul_ne_zero_iff]
  exact ⟨fun h ↦ ⟨fun z hz ↦ (h z hz).1, fun z hz ↦ (h z hz).2⟩,
    fun ⟨hP, hQ⟩ z hz ↦ ⟨hP z hz, hQ z hz⟩⟩

/-- Every divisor of a complex Hurwitz-stable polynomial is complex Hurwitz stable. -/
theorem IsComplexHurwitzStable.of_dvd {P Q : ℂ[X]} (hP : P.IsComplexHurwitzStable)
    (hdvd : Q ∣ P) : Q.IsComplexHurwitzStable := by
  obtain ⟨R, rfl⟩ := hdvd; exact (isComplexHurwitzStable_mul_iff.mp hP).1

theorem isComplexHurwitzStable_pow_iff {P : ℂ[X]} {n : ℕ} (hn : n ≠ 0) :
    (P ^ n).IsComplexHurwitzStable ↔ P.IsComplexHurwitzStable := by
  induction n with
  | zero => exact (hn rfl).elim
  | succ k ih =>
    cases k with
    | zero => simp
    | succ m =>
      rw [pow_succ, isComplexHurwitzStable_mul_iff, ih (Nat.succ_ne_zero m), and_self]

@[grind =] theorem isComplexHurwitzStable_C_mul_iff {c : ℂ} (hc : c ≠ 0) (P : ℂ[X]) :
    (C c * P).IsComplexHurwitzStable ↔ P.IsComplexHurwitzStable := by
  rw [isComplexHurwitzStable_mul_iff, isComplexHurwitzStable_C_iff]; exact and_iff_right hc

/-- For `p : ℝ[X]`, `IsComplexHurwitzStable (p.map (algebraMap ℝ ℂ))` holds if and only if
`PaperLib.Polynomial.IsHurwitzStable p`. -/
theorem isComplexHurwitzStable_map_real_iff (p : ℝ[X]) :
    (p.map (algebraMap ℝ ℂ)).IsComplexHurwitzStable ↔ PaperLib.Polynomial.IsHurwitzStable p := by
  rw [isComplexHurwitzStable_iff, PaperLib.Polynomial.isHurwitzStable_iff]
  exact ⟨fun ⟨hm, hr⟩ ↦ ⟨fun hp ↦ hm (by simp [hp]),
      fun z hz ↦ hr z (by rwa [← eval₂_eq_eval_map, ← aeval_def])⟩,
    fun ⟨hp, hr⟩ ↦ ⟨fun hm ↦ hp (map_injective (algebraMap ℝ ℂ) Complex.ofReal_injective
      (by simpa using hm)), fun z hz ↦ hr z (by rwa [aeval_def, eval₂_eq_eval_map])⟩⟩

/-- Rotation by `i` maps complex Hurwitz stability to upper-half-plane root placement for
`P.comp (C Complex.I * X)`. -/
theorem isComplexHurwitzStable_iff_comp_I_mul_X {P : ℂ[X]} :
    P.IsComplexHurwitzStable ↔
      P ≠ 0 ∧ ∀ w : ℂ, (P.comp (C Complex.I * X)).eval w = 0 → 0 < w.im := by
  rw [isComplexHurwitzStable_iff]
  refine ⟨fun ⟨h0, h⟩ ↦ ⟨h0, fun w hw ↦ by
      rw [eval_comp, eval_mul, eval_C, eval_X] at hw
      simpa [Complex.I_mul_mem_openLeftHalfPlaneAt_zero_iff] using h (Complex.I * w) hw⟩,
    fun ⟨h0, h⟩ ↦ ⟨h0, fun z hz ↦ by
      have hw : (P.comp (C Complex.I * X)).eval (-Complex.I * z) = 0 := by
        rw [eval_comp, eval_mul, eval_C, eval_X, show Complex.I * (-Complex.I * z) = z by
          calc Complex.I * (-Complex.I * z) = -(Complex.I * Complex.I) * z := by ring
            _ = z := by simp]; exact hz
      simpa using h (-Complex.I * z) hw⟩⟩

/-- If `P` is complex Hurwitz stable, then `P.comp (-C Complex.I * X)` is upper-half-plane
stable. -/
theorem IsComplexHurwitzStable.isHalfPlaneStable_comp_neg_I_mul_X {P : ℂ[X]}
    (hP : P.IsComplexHurwitzStable) : (P.comp (-C Complex.I * X)).IsHalfPlaneStable := by
  rw [isHalfPlaneStable_iff_forall]; intro w _ hev
  rw [eval_comp, eval_mul, eval_neg, eval_C, eval_X] at hev
  have hre := hP.re_neg_of_eval_eq_zero hev
  simp only [neg_mul, Complex.neg_re, Complex.I_mul_re, neg_neg] at hre; linarith

/-- Equivalence between `IsComplexHurwitzStable P` and `IsHalfPlaneStable` of `P(-i X)` plus
nonvanishing on `i ℝ`. -/
theorem isComplexHurwitzStable_iff_isHalfPlaneStable_comp_neg_I_mul_X {P : ℂ[X]} :
    P.IsComplexHurwitzStable ↔
      (P.comp (-C Complex.I * X)).IsHalfPlaneStable ∧
        ∀ x : ℝ, P.eval (Complex.I * (x : ℂ)) ≠ 0 := by
  refine ⟨fun hP ↦ ⟨hP.isHalfPlaneStable_comp_neg_I_mul_X, fun x hx ↦ by
      have := hP.re_neg_of_eval_eq_zero hx; simp at this⟩,
    fun ⟨hs, haxis⟩ ↦ isComplexHurwitzStable_iff_forall.mpr fun z hz heval ↦ ?_⟩
  rcases eq_or_lt_of_le hz with hre0 | hre_pos
  · exact haxis z.im (by
      rwa [show Complex.I * (z.im : ℂ) = z from Complex.ext (by simp [← hre0]) (by simp)])
  · refine hs.eval_ne_zero (by simp [hre_pos] : 0 < (Complex.I * z).im) ?_
    rwa [eval_comp, eval_mul, eval_neg, eval_C, eval_X, show -Complex.I * (Complex.I * z) = z by
      calc -Complex.I * (Complex.I * z) = -(Complex.I * Complex.I) * z := by ring
        _ = z := by simp]

/-- Left-shift characterization of `Complex.openLeftHalfPlaneAt ξ` stability. -/
theorem isComplexHurwitzStable_comp_add_ofReal_iff {P : ℂ[X]} {ξ : ℝ} :
    (P.comp (X + C (ξ : ℂ))).IsComplexHurwitzStable ↔
      P ≠ 0 ∧ ∀ z : ℂ, P.eval z = 0 → z ∈ Complex.openLeftHalfPlaneAt ξ := by
  have hcomp0 : P.comp (X + C (ξ : ℂ)) ≠ 0 ↔ P ≠ 0 :=
    ⟨fun h hP ↦ h (by simp [hP]), fun hP h0 ↦ hP <| by
      have hc := congrArg (fun Q : ℂ[X] ↦ Q.comp (X - C (ξ : ℂ))) h0
      rwa [comp_assoc, add_comp, X_comp, C_comp, sub_add_cancel, comp_X, zero_comp] at hc⟩
  rw [isComplexHurwitzStable_iff, hcomp0]
  refine and_congr Iff.rfl ⟨fun h z hz ↦ ?_, fun h w hw ↦ ?_⟩
  · have hev := h (z - (ξ : ℂ))
      (by rw [eval_comp, eval_add, eval_X, eval_C, sub_add_cancel]; exact hz)
    rw [Complex.sub_re, Complex.ofReal_re] at hev
    rw [Complex.mem_openLeftHalfPlaneAt_iff]; linarith
  · rw [eval_comp, eval_add, eval_X, eval_C] at hw; have hmem := h (w + (ξ : ℂ)) hw
    rw [Complex.mem_openLeftHalfPlaneAt_iff, Complex.add_re, Complex.ofReal_re] at hmem; linarith

/-- Translating a complex Hurwitz-stable polynomial by `w` with `0 ≤ w.re` preserves stability. -/
theorem IsComplexHurwitzStable.comp_add_C {P : ℂ[X]} (hP : P.IsComplexHurwitzStable)
    {w : ℂ} (hw : 0 ≤ w.re) : (P.comp (X + C w)).IsComplexHurwitzStable :=
  isComplexHurwitzStable_iff_forall.mpr fun z hz hev ↦ by
    rw [eval_comp, eval_add, eval_X, eval_C] at hev
    have hre := hP.re_neg_of_eval_eq_zero hev; rw [Complex.add_re] at hre; linarith

theorem isComplexHurwitzStable_comp_add_I_mul_ofReal_iff (P : ℂ[X]) (y : ℝ) :
    (P.comp (X + C (Complex.I * (y : ℂ)))).IsComplexHurwitzStable ↔ P.IsComplexHurwitzStable := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.comp_add_C (by simp)⟩
  have h1 := h.comp_add_C (w := -(Complex.I * (y : ℂ))) (by simp)
  rwa [comp_assoc, add_comp, X_comp, C_comp, add_assoc, ← map_add, neg_add_cancel, map_zero,
    add_zero, comp_X] at h1

/-- For monic complex Hurwitz-stable `P` of degree `n ≥ 1`, `0 < (P.coeff (n - 1)).re`. -/
theorem IsComplexHurwitzStable.re_coeff_pred_pos_of_monic {P : ℂ[X]}
    (hP : P.IsComplexHurwitzStable) (hmon : P.Monic) (hn : 1 ≤ P.natDegree) :
    0 < (P.coeff (P.natDegree - 1)).re := by
  have hcard : P.roots.card = P.natDegree := (IsAlgClosed.splits P).natDegree_eq_card_roots.symm
  have aux : ∀ s : Multiset ℂ, s ≠ 0 → (∀ r ∈ s, r.re < 0) →
      0 < ((s.map fun r ↦ X - C r).prod.coeff (s.card - 1)).re := by
    intro s hs hsr; induction s using Multiset.induction_on with
    | empty => exact (hs rfl).elim
    | cons a t ih =>
      have ha := hsr a (Multiset.mem_cons_self a t); by_cases ht : t = 0
      · subst ht; simpa using ha
      · set q := (t.map fun r ↦ X - C r).prod
        have hqt : q.Monic := monic_multiset_prod_of_monic _ _ fun r _ ↦ monic_X_sub_C r
        have hdeg : q.natDegree = t.card := by
          rw [natDegree_multiset_prod_of_monic _ fun r hr ↦ by
            obtain ⟨_, _, rfl⟩ := Multiset.mem_map.mp hr; exact monic_X_sub_C _]
          simp [Multiset.map_map]
        have htc : 0 < t.card := Multiset.card_pos.mpr ht
        have ht_pos := ih ht fun r hr ↦ hsr r (Multiset.mem_cons_of_mem hr)
        rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, Nat.add_sub_cancel,
          sub_mul, coeff_sub, show t.card = (t.card - 1) + 1 by omega, coeff_X_mul,
          Nat.sub_add_cancel htc, coeff_C_mul, show q.coeff t.card = 1 from
            hdeg ▸ hqt.leadingCoeff, mul_one, Complex.sub_re]; linarith
  rw [show P.coeff (P.natDegree - 1) = (P.roots.map fun r ↦ X - C r).prod.coeff (P.roots.card - 1)
    by rw [prod_multiset_X_sub_C_of_monic_of_roots_card_eq hmon hcard, hcard]]
  exact aux P.roots (Multiset.card_pos.mp (by rw [hcard]; exact hn)) fun r hr ↦
    hP.re_neg_of_eval_eq_zero ((mem_roots hP.ne_zero).mp hr)

end ComplexHurwitz

/-! ### 3. Ordered Root Real-Part Continuity and Hurwitz Openness -/

section HurwitzOpenness

/-- The maximum real part among the `n + 1` complex roots of `Polynomial.monicCoeffPoly a`. -/
noncomputable def maxRootRe (n : ℕ) (a : Fin (n + 1) → ℂ) : ℝ :=
  Complex.orderedRootRe (n + 1) (Fin.last n) a

/-- Definitional unfolding of `Polynomial.maxRootRe`. -/
theorem maxRootRe_def (n : ℕ) (a : Fin (n + 1) → ℂ) :
    maxRootRe n a = Complex.orderedRootRe (n + 1) (Fin.last n) a := rfl

/-- Continuity of `Polynomial.maxRootRe n` on `Fin (n + 1) → ℂ`. -/
theorem continuous_maxRootRe (n : ℕ) : Continuous (maxRootRe n) :=
  Complex.continuous_orderedRootRe (n + 1) (Fin.last n)

/-- Every root `z` of `Polynomial.monicCoeffPoly a` satisfies `z.re ≤ maxRootRe n a`. -/
theorem re_le_maxRootRe_of_isRoot {n : ℕ} (a : Fin (n + 1) → ℂ) {z : ℂ}
    (hz : (monicCoeffPoly a).IsRoot z) : z.re ≤ maxRootRe n a := by
  set r := (exists_ofFn_eq_roots_monicCoeffPoly a).choose
  have hr : Multiset.ofList (List.ofFn r) = (monicCoeffPoly a).roots :=
    (exists_ofFn_eq_roots_monicCoeffPoly a).choose_spec
  have hmem : z ∈ (monicCoeffPoly a).roots := (mem_roots (monicCoeffPoly_ne_zero a)).mpr hz
  rw [← hr] at hmem; obtain ⟨i, rfl⟩ := List.mem_ofFn.mp (Multiset.mem_coe.mp hmem)
  obtain ⟨k, hk⟩ := Tuple.exists_sortedFun_eq (fun j ↦ (r j).re) i
  rw [maxRootRe_def, Complex.orderedRootRe_eq_sortedFun _ hr, ← hk]
  exact Tuple.monotone_sortedFun _ (Fin.le_last k)

/-- Attainment of `Polynomial.maxRootRe n a` by a root of `Polynomial.monicCoeffPoly a`. -/
theorem exists_isRoot_re_eq_maxRootRe (n : ℕ) (a : Fin (n + 1) → ℂ) :
    ∃ z : ℂ, (monicCoeffPoly a).IsRoot z ∧ z.re = maxRootRe n a :=
  Complex.exists_isRoot_re_eq_orderedRootRe (n + 1) (Fin.last n) a

theorem isComplexHurwitzStable_monicCoeffPoly_iff_maxRootRe_neg (n : ℕ)
    (a : Fin (n + 1) → ℂ) :
    (monicCoeffPoly a).IsComplexHurwitzStable ↔ maxRootRe n a < 0 := by
  refine ⟨fun hP ↦ ?_, fun hneg ↦ ⟨monicCoeffPoly_ne_zero a, fun z hz ↦
    lt_of_le_of_lt (re_le_maxRootRe_of_isRoot a hz) hneg⟩⟩
  obtain ⟨z, hz_root, hz_re⟩ := exists_isRoot_re_eq_maxRootRe n a
  rw [← hz_re]; exact hP.re_neg_of_eval_eq_zero hz_root

/-- For every `n : ℕ` and `ξ : ℝ`, the coefficient tuples whose monic polynomial has all roots
in `Complex.openLeftHalfPlaneAt ξ` form an open subset of `Fin n → ℂ`. -/
theorem isOpen_setOf_roots_mem_openLeftHalfPlaneAt (n : ℕ) (ξ : ℝ) :
    IsOpen {a : Fin n → ℂ |
      ∀ z : ℂ, (monicCoeffPoly a).eval z = 0 → z ∈ Complex.openLeftHalfPlaneAt ξ} := by
  cases n with
  | zero =>
    have heq : {a : Fin 0 → ℂ |
        ∀ z : ℂ, (monicCoeffPoly a).eval z = 0 → z ∈ Complex.openLeftHalfPlaneAt ξ} =
        Set.univ := by
      ext a; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      rw [eq_one_of_monic_natDegree_zero (monicCoeffPoly_monic a) (natDegree_monicCoeffPoly a)]
      simp
    rw [heq]; exact isOpen_univ
  | succ m =>
    have heq : {a : Fin (m + 1) → ℂ |
        ∀ z : ℂ, (monicCoeffPoly a).eval z = 0 → z ∈ Complex.openLeftHalfPlaneAt ξ} =
        maxRootRe m ⁻¹' Set.Iio ξ := by
      ext a; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Iio,
        Complex.mem_openLeftHalfPlaneAt_iff]
      refine ⟨fun h ↦ ?_, fun h z hz ↦ lt_of_le_of_lt (re_le_maxRootRe_of_isRoot a hz) h⟩
      obtain ⟨z, hz_root, hz_re⟩ := exists_isRoot_re_eq_maxRootRe m a
      rw [← hz_re]; exact h z hz_root
    rw [heq]; exact isOpen_Iio.preimage (continuous_maxRootRe m)

/-- For every `n : ℕ`, the Hurwitz-stable monic coefficient tuples form an open subset of
`Fin n → ℂ`. -/
theorem isOpen_setOf_isComplexHurwitzStable_monicCoeffPoly (n : ℕ) :
    IsOpen {a : Fin n → ℂ | (monicCoeffPoly a).IsComplexHurwitzStable} := by
  have heq : {a : Fin n → ℂ | (monicCoeffPoly a).IsComplexHurwitzStable} =
      {a : Fin n → ℂ |
        ∀ z : ℂ, (monicCoeffPoly a).eval z = 0 → z ∈ Complex.openLeftHalfPlaneAt 0} := by
    ext a; exact ⟨fun h _ hz ↦ h.mem_openLeftHalfPlaneAt_zero hz,
      fun h ↦ ⟨monicCoeffPoly_ne_zero a, h⟩⟩
  rw [heq]; exact isOpen_setOf_roots_mem_openLeftHalfPlaneAt n 0

end HurwitzOpenness

end Polynomial
