/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.LinearRecurrence.Minimal
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Basic.Real.Sign
public import Mathlib.NumberTheory.Real.GoldenRatio

import PaperLib.Algebra.LinearRecurrence.Lucas
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Unique Simple Dominant Roots and Asymptotics of Linear Recurrences

This module develops the theory of unique simple dominant roots for polynomials over `ℂ` and `ℚ`
and establishes generalized Binet asymptotics, nonvanishing of the dominant coefficient, uniform
ratio estimates, and sign stability for C-finite rational sequences.

## Main declarations

* `Polynomial.IsUniqueSimpleDominantRoot`, `Polynomial.subdominantNorm`: predicate for a complex
  polynomial having a unique simple root of strictly largest modulus, together with the maximum
  modulus among all remaining complex roots.
* `Polynomial.im_eq_zero_of_isUniqueSimpleDominantRoot_map`,
  `Polynomial.HasUniqueSimpleDominantRealRoot`,
  `Polynomial.exists_int_eq_of_hasUniqueSimpleDominantRealRoot_pow_eq_int`: realness of the unique
  dominant root of a rational polynomial, the real dominant-root predicate, and integrality of a
  unique simple dominant real root whose positive integer power is an integer.
* `LinearRecurrence.HasUniqueSimpleDominantRoot`, `LinearRecurrence.subdominantRootNorm`,
  `LinearRecurrence.dominantCoeff`: dominant-root predicate, subdominant root norm, and leading
  asymptotic coefficient for C-finite sequences `u : ℕ → ℚ`.
* `LinearRecurrence.dominantCoeff_ne_zero`,
  `LinearRecurrence.tendsto_div_pow_dominantCoeff`,
  `LinearRecurrence.exists_pos_abs_sub_dominantCoeff_mul_pow_le`: generalized Binet asymptotic
  expansion and nonvanishing of `dominantCoeff u α` via minimality of `minCharPoly u`.
* `LinearRecurrence.exists_ratio_sub_one_le`,
  `LinearRecurrence.exists_sign_eq_dominantCoeff_mul_pow`,
  `LinearRecurrence.exists_abs_ratio_bounds`: uniform ratio estimates, eventual sign stability, and
  multiplicative comparison bounds `|(u (m + k) : ℝ)| ≈ |α| ^ k * |(u m : ℝ)|`.
* `LinearRecurrence.minCharPoly_pow`, `LinearRecurrence.hasUniqueSimpleDominantRoot_pow`,
  `LinearRecurrence.dominantCoeff_pow`, `LinearRecurrence.minCharPoly_pow_add_const`,
  `LinearRecurrence.hasUniqueSimpleDominantRoot_pow_add_const`,
  `LinearRecurrence.dominantCoeff_pow_add_const`, `LinearRecurrence.minCharPoly_fib`,
  `LinearRecurrence.hasUniqueSimpleDominantRoot_fib`,
  `LinearRecurrence.not_hasUniqueSimpleDominantRoot_one_add_neg_one_pow`: explicit minimal
  characteristic polynomials, dominant-root constructors, and positive/negative witnesses.
-/

public section

open Filter Topology

/-! ### 1. Unique simple dominant roots of complex and rational polynomials -/

namespace Polynomial

private lemma mem_rootSet_complex_iff {P : ℂ[X]} (hP : P ≠ 0) {w : ℂ} :
    w ∈ P.rootSet ℂ ↔ P.eval w = 0 := by
  rw [mem_rootSet_of_ne hP, aeval_def, eval₂_eq_eval_map]
  change (P.map (RingHom.id ℂ)).eval w = 0 ↔ P.eval w = 0
  rw [Polynomial.map_id]

/-- A complex polynomial `P : ℂ[X]` has `z : ℂ` as its *unique simple dominant root* if `P ≠ 0`,
`z` is a simple root of `P`, and every other complex root `w` of `P` has strictly smaller modulus
`‖w‖ < ‖z‖`. -/
def IsUniqueSimpleDominantRoot (P : ℂ[X]) (z : ℂ) : Prop :=
  P ≠ 0 ∧ P.rootMultiplicity z = 1 ∧ ∀ w ∈ P.rootSet ℂ, w ≠ z → ‖w‖ < ‖z‖

/-- Definitional unfolding of `Polynomial.IsUniqueSimpleDominantRoot`. -/
theorem isUniqueSimpleDominantRoot_def (P : ℂ[X]) (z : ℂ) :
    P.IsUniqueSimpleDominantRoot z =
      (P ≠ 0 ∧ P.rootMultiplicity z = 1 ∧ ∀ w ∈ P.rootSet ℂ, w ≠ z → ‖w‖ < ‖z‖) := by
  rfl

/-- Characterization of `Polynomial.IsUniqueSimpleDominantRoot`. -/
@[simp, grind =]
theorem isUniqueSimpleDominantRoot_iff (P : ℂ[X]) (z : ℂ) :
    P.IsUniqueSimpleDominantRoot z ↔
      P ≠ 0 ∧ P.rootMultiplicity z = 1 ∧ ∀ w ∈ P.rootSet ℂ, w ≠ z → ‖w‖ < ‖z‖ := by
  rfl

/-- A complex polynomial with a unique simple dominant root is nonzero. -/
theorem IsUniqueSimpleDominantRoot.ne_zero {P : ℂ[X]} {z : ℂ}
    (h : P.IsUniqueSimpleDominantRoot z) : P ≠ 0 :=
  h.1

/-- A unique simple dominant root has root multiplicity `1`. -/
theorem IsUniqueSimpleDominantRoot.rootMultiplicity_eq_one {P : ℂ[X]} {z : ℂ}
    (h : P.IsUniqueSimpleDominantRoot z) : P.rootMultiplicity z = 1 :=
  h.2.1

/-- Every complex root of `P` distinct from its unique simple dominant root `z` has strictly smaller
modulus than `z`. -/
theorem IsUniqueSimpleDominantRoot.norm_lt {P : ℂ[X]} {z w : ℂ}
    (h : P.IsUniqueSimpleDominantRoot z) (hw : w ∈ P.rootSet ℂ) (hne : w ≠ z) :
    ‖w‖ < ‖z‖ :=
  h.2.2 w hw hne

/-- A unique simple dominant root `z` of `P : ℂ[X]` is a root of `P`. -/
theorem IsUniqueSimpleDominantRoot.isRoot {P : ℂ[X]} {z : ℂ}
    (h : P.IsUniqueSimpleDominantRoot z) : P.IsRoot z :=
  (rootMultiplicity_pos h.ne_zero).mp (h.rootMultiplicity_eq_one ▸ Nat.zero_lt_one)

/-- A unique simple dominant root `z` of `P : ℂ[X]` belongs to `P.rootSet ℂ`. -/
theorem IsUniqueSimpleDominantRoot.mem_rootSet {P : ℂ[X]} {z : ℂ}
    (h : P.IsUniqueSimpleDominantRoot z) : z ∈ P.rootSet ℂ :=
  (mem_rootSet_complex_iff h.ne_zero).mpr h.isRoot.eq_zero

/-- A unique simple dominant root `z` of `P : ℂ[X]` belongs to `P.roots`. -/
theorem IsUniqueSimpleDominantRoot.mem_roots {P : ℂ[X]} {z : ℂ}
    (h : P.IsUniqueSimpleDominantRoot z) : z ∈ P.roots :=
  (Polynomial.mem_roots h.ne_zero).mpr h.isRoot

/-- A complex polynomial has at most one unique simple dominant root. -/
theorem eq_of_isUniqueSimpleDominantRoot {P : ℂ[X]} {z₁ z₂ : ℂ}
    (h₁ : P.IsUniqueSimpleDominantRoot z₁) (h₂ : P.IsUniqueSimpleDominantRoot z₂) :
    z₁ = z₂ := by
  by_contra hne
  exact lt_asymm (h₁.norm_lt h₂.mem_rootSet (Ne.symm hne)) (h₂.norm_lt h₁.mem_rootSet hne)

/-- The linear polynomial `X - C z` has `z` as its unique simple dominant root. -/
theorem isUniqueSimpleDominantRoot_X_sub_C (z : ℂ) :
    (X - C z).IsUniqueSimpleDominantRoot z := by
  refine ⟨X_sub_C_ne_zero z, rootMultiplicity_X_sub_C_self, fun w hw hne ↦ ?_⟩
  have hroot : w - z = 0 := by
    simpa using (mem_rootSet_complex_iff (X_sub_C_ne_zero z)).mp hw
  exact absurd (sub_eq_zero.mp hroot) hne

/-- If `Q : ℂ[X]` is nonzero and every complex root of `Q` has modulus strictly less than `‖z‖`,
then `(X - C z) * Q` has `z` as its unique simple dominant root. -/
theorem isUniqueSimpleDominantRoot_X_sub_C_mul {z : ℂ} {Q : ℂ[X]} (hQ : Q ≠ 0)
    (hdom : ∀ w ∈ Q.rootSet ℂ, ‖w‖ < ‖z‖) :
    ((X - C z) * Q).IsUniqueSimpleDominantRoot z := by
  have hprod : (X - C z) * Q ≠ 0 := mul_ne_zero (X_sub_C_ne_zero z) hQ
  have hz_not_Q : ¬ Q.IsRoot z := fun hz ↦
    lt_irrefl ‖z‖ (hdom z ((mem_rootSet_complex_iff hQ).mpr hz.eq_zero))
  refine ⟨hprod, ?_, fun w hw hne ↦ ?_⟩
  · rw [rootMultiplicity_mul hprod, rootMultiplicity_X_sub_C_self,
      rootMultiplicity_eq_zero hz_not_Q, add_zero]
  · have hmul : (w - z) * Q.eval w = 0 := by
      simpa using (mem_rootSet_complex_iff hprod).mp hw
    have hQw : Q.eval w = 0 := (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hne)
    exact hdom w ((mem_rootSet_complex_iff hQ).mpr hQw)

/-- Non-tautology witness on `ℂ[X]`: `X ^ 2 - 1` has roots `1` and `-1` of equal modulus `1`, so
it has no unique simple dominant root. -/
theorem not_isUniqueSimpleDominantRoot_X_sq_sub_one (z : ℂ) :
    ¬ (X ^ 2 - 1 : ℂ[X]).IsUniqueSimpleDominantRoot z := by
  intro h
  have h1_mem : (1 : ℂ) ∈ (X ^ 2 - 1 : ℂ[X]).rootSet ℂ :=
    (mem_rootSet_complex_iff h.ne_zero).mpr (by simp)
  have hm1_mem : (-1 : ℂ) ∈ (X ^ 2 - 1 : ℂ[X]).rootSet ℂ :=
    (mem_rootSet_complex_iff h.ne_zero).mpr (by simp)
  have hz : (z - 1) * (z + 1) = 0 := by
    have hr := h.isRoot.eq_zero
    simp only [eval_sub, eval_pow, eval_X, eval_one] at hr
    linear_combination hr
  rcases mul_eq_zero.mp hz with hpos | hneg
  · have hz1 : z = 1 := sub_eq_zero.mp hpos
    have hlt := h.norm_lt hm1_mem (by rw [hz1]; norm_num)
    rw [hz1, norm_neg, norm_one] at hlt
    exact lt_irrefl 1 hlt
  · have hzm1 : z = -1 := eq_neg_of_add_eq_zero_left hneg
    have hlt := h.norm_lt h1_mem (by rw [hzm1]; norm_num)
    rw [hzm1, norm_neg, norm_one] at hlt
    exact lt_irrefl 1 hlt

/-- The maximum modulus among all complex roots of `P : ℂ[X]` distinct from `z`, or `0` if `P`
has no other complex roots. -/
noncomputable def subdominantNorm (P : ℂ[X]) (z : ℂ) : ℝ :=
  sSup (insert (0 : ℝ) (norm '' (P.rootSet ℂ \ {z})))

/-- Explicit supremum formula for `Polynomial.subdominantNorm`. -/
theorem subdominantNorm_def (P : ℂ[X]) (z : ℂ) :
    P.subdominantNorm z = sSup (insert (0 : ℝ) (norm '' (P.rootSet ℂ \ {z}))) := by
  rfl

private lemma finite_subdominantNorm_set (P : ℂ[X]) (z : ℂ) :
    (insert (0 : ℝ) (norm '' (P.rootSet ℂ \ {z}))).Finite :=
  ((P.rootSet_finite ℂ).sdiff.image norm).insert 0

private lemma bddAbove_subdominantNorm_set (P : ℂ[X]) (z : ℂ) :
    BddAbove (insert (0 : ℝ) (norm '' (P.rootSet ℂ \ {z}))) :=
  (finite_subdominantNorm_set P z).bddAbove

/-- The subdominant root norm `P.subdominantNorm z` is always nonnegative. -/
theorem subdominantNorm_nonneg (P : ℂ[X]) (z : ℂ) : 0 ≤ P.subdominantNorm z :=
  le_csSup (bddAbove_subdominantNorm_set P z) (Set.mem_insert 0 _)

/-- Every complex root `w ≠ z` of `P` satisfies `‖w‖ ≤ P.subdominantNorm z`. -/
theorem norm_le_subdominantNorm {P : ℂ[X]} {z w : ℂ} (hw : w ∈ P.rootSet ℂ) (hne : w ≠ z) :
    ‖w‖ ≤ P.subdominantNorm z :=
  le_csSup (bddAbove_subdominantNorm_set P z)
    (Set.mem_insert_of_mem 0 ⟨w, ⟨hw, hne⟩, rfl⟩)

/-- Upper-bound characterization of `P.subdominantNorm z` for nonnegative thresholds `r`. -/
theorem subdominantNorm_le_iff {P : ℂ[X]} {z : ℂ} {r : ℝ} (hr : 0 ≤ r) :
    P.subdominantNorm z ≤ r ↔ ∀ w ∈ P.rootSet ℂ, w ≠ z → ‖w‖ ≤ r := by
  rw [subdominantNorm_def,
    csSup_le_iff (bddAbove_subdominantNorm_set P z) (Set.insert_nonempty _ _)]
  simp only [Set.mem_insert_iff, Set.mem_image, Set.mem_sdiff, Set.mem_singleton_iff]
  constructor
  · intro h w hw hne
    exact h ‖w‖ (Or.inr ⟨w, ⟨hw, hne⟩, rfl⟩)
  · rintro h x (rfl | ⟨w, ⟨hw, hne⟩, rfl⟩)
    · exact hr
    · exact h w hw hne

/-- Strict upper-bound characterization of `P.subdominantNorm z` for positive thresholds `r`. -/
theorem subdominantNorm_lt_iff {P : ℂ[X]} {z : ℂ} {r : ℝ} (hr : 0 < r) :
    P.subdominantNorm z < r ↔ ∀ w ∈ P.rootSet ℂ, w ≠ z → ‖w‖ < r := by
  have hfin := finite_subdominantNorm_set P z
  have hne : (insert (0 : ℝ) (norm '' (P.rootSet ℂ \ {z}))).Nonempty := Set.insert_nonempty _ _
  have hmem : P.subdominantNorm z ∈ insert (0 : ℝ) (norm '' (P.rootSet ℂ \ {z})) := by
    rw [subdominantNorm_def]
    exact hfin.isCompact.sSup_mem hne
  constructor
  · intro hlt w hw hne'
    exact (norm_le_subdominantNorm hw hne').trans_lt hlt
  · intro h
    rcases hmem with h0 | ⟨w, ⟨hw, hne'⟩, heq⟩
    · exact h0.symm ▸ hr
    · exact heq ▸ h w hw hne'

/-- For a nonzero unique simple dominant root `z` of `P : ℂ[X]`, every remaining root norm is
strictly bounded by `‖z‖`, i.e., `P.subdominantNorm z < ‖z‖`. -/
theorem IsUniqueSimpleDominantRoot.subdominantNorm_lt_norm {P : ℂ[X]} {z : ℂ}
    (h : P.IsUniqueSimpleDominantRoot z) (hz : z ≠ 0) :
    P.subdominantNorm z < ‖z‖ :=
  (subdominantNorm_lt_iff (norm_pos_iff.mpr hz)).mpr h.2.2

/-- If a rational polynomial `P : ℚ[X]` has a unique simple dominant root `z : ℂ` over `ℂ`, then
`z` is real (`z.im = 0`). -/
theorem im_eq_zero_of_isUniqueSimpleDominantRoot_map {P : ℚ[X]} {z : ℂ}
    (h : (P.map (algebraMap ℚ ℂ)).IsUniqueSimpleDominantRoot z) :
    z.im = 0 := by
  have hconj_hom : (starRingEnd ℂ).comp (algebraMap ℚ ℂ) = algebraMap ℚ ℂ :=
    RingHom.ext_rat _ _
  have hconj_root : (P.map (algebraMap ℚ ℂ)).eval (starRingEnd ℂ z) = 0 := by
    rw [eval_map, ← hconj_hom, ← hom_eval₂, ← eval_map, h.isRoot.eq_zero, map_zero]
  have hconj_mem : starRingEnd ℂ z ∈ (P.map (algebraMap ℚ ℂ)).rootSet ℂ :=
    (mem_rootSet_complex_iff h.ne_zero).mpr hconj_root
  have hconj_eq : starRingEnd ℂ z = z := by
    by_contra hne
    have hlt := h.norm_lt hconj_mem hne
    rw [Complex.norm_conj] at hlt
    exact lt_irrefl ‖z‖ hlt
  exact Complex.conj_eq_iff_im.mp hconj_eq

/-- A rational polynomial `P : ℚ[X]` has `α : ℝ` as its *unique simple dominant real root* if
`P.map (algebraMap ℚ ℂ)` has `(α : ℂ)` as its unique simple dominant root. -/
def HasUniqueSimpleDominantRealRoot (P : ℚ[X]) (α : ℝ) : Prop :=
  (P.map (algebraMap ℚ ℂ)).IsUniqueSimpleDominantRoot (α : ℂ)

/-- Definitional unfolding of `Polynomial.HasUniqueSimpleDominantRealRoot`. -/
theorem hasUniqueSimpleDominantRealRoot_def (P : ℚ[X]) (α : ℝ) :
    P.HasUniqueSimpleDominantRealRoot α =
      (P.map (algebraMap ℚ ℂ)).IsUniqueSimpleDominantRoot (α : ℂ) := by
  rfl

/-- Characterization of `Polynomial.HasUniqueSimpleDominantRealRoot`. -/
@[simp, grind =]
theorem hasUniqueSimpleDominantRealRoot_iff (P : ℚ[X]) (α : ℝ) :
    P.HasUniqueSimpleDominantRealRoot α ↔
      (P.map (algebraMap ℚ ℂ)).IsUniqueSimpleDominantRoot (α : ℂ) := by
  rfl

/-- View `HasUniqueSimpleDominantRealRoot` over `ℂ`. -/
theorem HasUniqueSimpleDominantRealRoot.isUniqueSimpleDominantRoot {P : ℚ[X]} {α : ℝ}
    (h : P.HasUniqueSimpleDominantRealRoot α) :
    (P.map (algebraMap ℚ ℂ)).IsUniqueSimpleDominantRoot (α : ℂ) :=
  h

/-- A rational polynomial with a unique simple dominant real root is nonzero. -/
theorem HasUniqueSimpleDominantRealRoot.ne_zero {P : ℚ[X]} {α : ℝ}
    (h : P.HasUniqueSimpleDominantRealRoot α) : P ≠ 0 := fun h0 ↦
  h.isUniqueSimpleDominantRoot.ne_zero (by simp [h0])

/-- A rational polynomial has at most one unique simple dominant real root. -/
theorem eq_of_hasUniqueSimpleDominantRealRoot {P : ℚ[X]} {α₁ α₂ : ℝ}
    (h₁ : P.HasUniqueSimpleDominantRealRoot α₁) (h₂ : P.HasUniqueSimpleDominantRealRoot α₂) :
    α₁ = α₂ :=
  Complex.ofReal_injective (eq_of_isUniqueSimpleDominantRoot h₁ h₂)

/-- Every unique simple dominant complex root of a rational polynomial `P : ℚ[X]` is real and
witnesses `P.HasUniqueSimpleDominantRealRoot`. -/
theorem exists_hasUniqueSimpleDominantRealRoot_of_map {P : ℚ[X]} {z : ℂ}
    (h : (P.map (algebraMap ℚ ℂ)).IsUniqueSimpleDominantRoot z) :
    ∃ α : ℝ, (α : ℂ) = z ∧ P.HasUniqueSimpleDominantRealRoot α := by
  have him : z.im = 0 := im_eq_zero_of_isUniqueSimpleDominantRoot_map h
  have hre : (z.re : ℂ) = z := Complex.ext rfl (by simpa using him.symm)
  exact ⟨z.re, hre, hre.symm ▸ h⟩

/-- **Power integrality implies integrality of a unique simple dominant real root.**
If `α : ℝ` is the unique simple dominant real root of a rational polynomial `P : ℚ[X]` and
`α ^ k = (m : ℝ)` for some integer `m : ℤ` and exponent `1 ≤ k`, then `α` is an integer. -/
theorem exists_int_eq_of_hasUniqueSimpleDominantRealRoot_pow_eq_int {P : ℚ[X]} {α : ℝ}
    (hP : P.HasUniqueSimpleDominantRealRoot α) {k : ℕ} (hk : 1 ≤ k) {m : ℤ}
    (hpow : α ^ k = (m : ℝ)) :
    ∃ n : ℤ, α = (n : ℝ) := by
  have hP_aeval : aeval (α : ℂ) P = 0 := by
    rw [aeval_def, ← eval_map]
    exact hP.isUniqueSimpleDominantRoot.isRoot.eq_zero
  have hint : IsIntegral ℚ (α : ℂ) := by
    refine ⟨P * C P.leadingCoeff⁻¹, monic_mul_leadingCoeff_inv hP.ne_zero, ?_⟩
    rw [eval₂_mul, ← aeval_def, hP_aeval, zero_mul]
  set μ : ℚ[X] := minpoly ℚ (α : ℂ)
  have hμ_monic : μ.Monic := minpoly.monic hint
  have hμ_irred : Irreducible μ := minpoly.irreducible hint
  have hμ_sep : μ.Separable := hμ_irred.separable
  have hμ_dvd_P : μ ∣ P := minpoly.dvd ℚ (α : ℂ) hP_aeval
  have hμ_dvd_pow : μ ∣ X ^ k - C (m : ℚ) := by
    refine minpoly.dvd ℚ (α : ℂ) ?_
    simp only [map_sub, map_pow, aeval_X, aeval_C, eq_ratCast, Rat.cast_intCast]
    have hpowC : (α : ℂ) ^ k = (m : ℂ) := by exact_mod_cast hpow
    rw [hpowC, sub_self]
  set μℂ : ℂ[X] := μ.map (algebraMap ℚ ℂ)
  have hμℂ_monic : μℂ.Monic := hμ_monic.map (algebraMap ℚ ℂ)
  have hμℂ_sep : μℂ.Separable := hμ_sep.map
  have hμℂ_split : μℂ.Splits := IsAlgClosed.splits μℂ
  have hα_mem_roots : (α : ℂ) ∈ μℂ.roots := by
    rw [mem_roots hμℂ_monic.ne_zero, IsRoot.def, eval_map, ← aeval_def]
    exact minpoly.aeval ℚ (α : ℂ)
  have hroot_eq : ∀ w ∈ μℂ.roots, w = (α : ℂ) := by
    intro w hw
    have hw_eval : μℂ.eval w = 0 := (mem_roots hμℂ_monic.ne_zero).mp hw
    have hw_P : w ∈ (P.map (algebraMap ℚ ℂ)).rootSet ℂ := by
      obtain ⟨Q, hQ⟩ := hμ_dvd_P
      rw [mem_rootSet_complex_iff hP.isUniqueSimpleDominantRoot.ne_zero,
        hQ, Polynomial.map_mul, eval_mul, hw_eval, zero_mul]
    have hw_pow : w ^ k = (α : ℂ) ^ k := by
      obtain ⟨Q, hQ⟩ := hμ_dvd_pow
      have hsub : (X ^ k - C (m : ℂ)).eval w = 0 := by
        have hmap : (X ^ k - C (m : ℚ)).map (algebraMap ℚ ℂ) = X ^ k - C (m : ℂ) := by
          simp
        rw [← hmap, hQ, Polynomial.map_mul, eval_mul, hw_eval, zero_mul]
      simp only [eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] at hsub
      have hpowC : (α : ℂ) ^ k = (m : ℂ) := by exact_mod_cast hpow
      rw [hsub, hpowC]
    have hnorm : ‖w‖ = ‖(α : ℂ)‖ := by
      have hnorm_pow : ‖w‖ ^ k = ‖(α : ℂ)‖ ^ k := by
        rw [← norm_pow, ← norm_pow, hw_pow]
      exact (pow_left_inj₀ (norm_nonneg w) (norm_nonneg _) (by omega)).mp hnorm_pow
    by_contra hne
    exact lt_irrefl ‖(α : ℂ)‖ (hnorm ▸ hP.isUniqueSimpleDominantRoot.norm_lt hw_P hne)
  have hroots_eq : μℂ.roots = {(α : ℂ)} := by
    have hnodup : μℂ.roots.Nodup := nodup_roots hμℂ_sep
    have hsub : μℂ.roots ≤ {(α : ℂ)} := by
      rw [Multiset.le_iff_subset hnodup]
      intro w hw
      exact Multiset.mem_singleton.mpr (hroot_eq w hw)
    have hsup : {(α : ℂ)} ≤ μℂ.roots := Multiset.singleton_le.mpr hα_mem_roots
    exact le_antisymm hsub hsup
  have hμ_deg : μ.natDegree = 1 := by
    have hcard : μℂ.natDegree = μℂ.roots.card := hμℂ_split.natDegree_eq_card_roots
    rw [hμ_monic.natDegree_map (algebraMap ℚ ℂ), hroots_eq, Multiset.card_singleton] at hcard
    exact hcard
  have hμ_eq : μ = X + C (μ.coeff 0) := by
    have hle : μ.degree ≤ 1 := by
      rw [degree_eq_natDegree hμ_monic.ne_zero, hμ_deg]
      rfl
    have hform := eq_X_add_C_of_degree_le_one hle
    have h1 : μ.coeff 1 = 1 := by rw [← hμ_deg]; exact hμ_monic.coeff_natDegree
    rw [h1, map_one, one_mul] at hform
    exact hform
  set q : ℚ := -μ.coeff 0
  have hα_eq_q : α = (q : ℝ) := by
    have h0 : aeval (α : ℂ) μ = 0 := minpoly.aeval ℚ (α : ℂ)
    rw [hμ_eq, map_add, aeval_X, aeval_C, eq_ratCast] at h0
    have hC : (α : ℂ) = ((q : ℝ) : ℂ) := by
      simp only [q, Rat.cast_neg, Complex.ofReal_neg, Complex.ofReal_ratCast]
      exact eq_neg_of_add_eq_zero_left h0
    exact Complex.ofReal_injective hC
  have hq_pow : q ^ k = (m : ℚ) := by
    apply Rat.cast_injective (α := ℝ)
    simpa only [Rat.cast_pow, Rat.cast_intCast, ← hα_eq_q] using hpow
  have hden_eq_one : q.den = 1 := by
    have hq_mul : (q.num : ℚ) ^ k = (m : ℚ) * (q.den : ℚ) ^ k := by
      have hdiv := Rat.num_div_den q
      have hden0 : (q.den : ℚ) ^ k ≠ 0 := pow_ne_zero k (Nat.cast_ne_zero.mpr q.den_nz)
      rw [← hdiv, div_pow, div_eq_iff hden0] at hq_pow
      exact hq_pow
    have hZ : q.num ^ k = m * (q.den : ℤ) ^ k := by exact_mod_cast hq_mul
    have hN : q.num.natAbs ^ k = m.natAbs * q.den ^ k := by
      have := congrArg Int.natAbs hZ
      simpa only [Int.natAbs_pow, Int.natAbs_mul, Int.natAbs_natCast] using this
    have hdvd : q.den ^ k ∣ q.num.natAbs ^ k := ⟨m.natAbs, by rw [hN, mul_comm]⟩
    have hcop : Nat.Coprime (q.den ^ k) (q.num.natAbs ^ k) := q.reduced.symm.pow k k
    have hpow_one : q.den ^ k = 1 := Nat.eq_one_of_dvd_one (hcop.dvd_of_dvd_mul_left (by
      simpa [one_mul] using hdvd))
    exact (Nat.pow_eq_one.mp hpow_one).resolve_right (by omega)
  refine ⟨q.num, ?_⟩
  have hq' : (q.num : ℚ) = q := by
    have hdiv := Rat.num_div_den q
    rwa [hden_eq_one, Nat.cast_one, div_one] at hdiv
  have hq_int : (q : ℝ) = (q.num : ℝ) := by exact_mod_cast hq'.symm
  exact hα_eq_q.trans hq_int

end Polynomial

/-! ### 2. Dominant-root asymptotics for rational C-finite sequences -/

namespace LinearRecurrence

open Polynomial

/-- A rational sequence `u : ℕ → ℚ` has `α : ℝ` as its *unique simple dominant root* if its
minimal characteristic polynomial `minCharPoly u` has `α` as its unique simple dominant real
root. -/
def HasUniqueSimpleDominantRoot (u : ℕ → ℚ) (α : ℝ) : Prop :=
  (minCharPoly u).HasUniqueSimpleDominantRealRoot α

/-- Definitional unfolding of `LinearRecurrence.HasUniqueSimpleDominantRoot`. -/
theorem hasUniqueSimpleDominantRoot_def (u : ℕ → ℚ) (α : ℝ) :
    HasUniqueSimpleDominantRoot u α = (minCharPoly u).HasUniqueSimpleDominantRealRoot α := by
  rfl

/-- Characterization of `LinearRecurrence.HasUniqueSimpleDominantRoot`. -/
@[simp, grind =]
theorem hasUniqueSimpleDominantRoot_iff (u : ℕ → ℚ) (α : ℝ) :
    HasUniqueSimpleDominantRoot u α ↔ (minCharPoly u).HasUniqueSimpleDominantRealRoot α := by
  rfl

/-- Every rational sequence with a unique simple dominant root is C-finite. -/
theorem HasUniqueSimpleDominantRoot.isCFinite {u : ℕ → ℚ} {α : ℝ}
    (hu : HasUniqueSimpleDominantRoot u α) : IsCFinite u :=
  (minCharPoly_ne_zero_iff u).mp hu.ne_zero

/-- A rational sequence has at most one unique simple dominant root. -/
theorem eq_of_hasUniqueSimpleDominantRoot {u : ℕ → ℚ} {α₁ α₂ : ℝ}
    (h₁ : HasUniqueSimpleDominantRoot u α₁) (h₂ : HasUniqueSimpleDominantRoot u α₂) :
    α₁ = α₂ :=
  eq_of_hasUniqueSimpleDominantRealRoot h₁ h₂

/-- If `u : ℕ → ℚ` has unique simple dominant root `α` and `α ^ k = (m : ℝ)` for some integer `m`
and exponent `1 ≤ k`, then `α` is an integer. -/
theorem HasUniqueSimpleDominantRoot.exists_int_eq_of_pow_eq_int {u : ℕ → ℚ} {α : ℝ}
    (hu : HasUniqueSimpleDominantRoot u α) {k : ℕ} (hk : 1 ≤ k) {m : ℤ}
    (hpow : α ^ k = (m : ℝ)) :
    ∃ n : ℤ, α = (n : ℝ) :=
  exists_int_eq_of_hasUniqueSimpleDominantRealRoot_pow_eq_int hu hk hpow

/-- The maximum modulus among all complex roots of `minCharPoly u` other than `α`, or `0` if
`minCharPoly u` has no other complex roots. -/
noncomputable def subdominantRootNorm (u : ℕ → ℚ) (α : ℝ) : ℝ :=
  ((minCharPoly u).map (algebraMap ℚ ℂ)).subdominantNorm (α : ℂ)

/-- Explicit formula for `LinearRecurrence.subdominantRootNorm`. -/
theorem subdominantRootNorm_def (u : ℕ → ℚ) (α : ℝ) :
    subdominantRootNorm u α =
      ((minCharPoly u).map (algebraMap ℚ ℂ)).subdominantNorm (α : ℂ) := by
  rfl

/-- The subdominant root norm `subdominantRootNorm u α` is always nonnegative. -/
theorem subdominantRootNorm_nonneg (u : ℕ → ℚ) (α : ℝ) : 0 ≤ subdominantRootNorm u α :=
  Polynomial.subdominantNorm_nonneg _ _

/-- When `u` has a nonzero unique simple dominant root `α`, its subdominant root norm is strictly
less than `|α|`. -/
theorem HasUniqueSimpleDominantRoot.subdominantRootNorm_lt_abs {u : ℕ → ℚ} {α : ℝ}
    (hu : HasUniqueSimpleDominantRoot u α) (hα : α ≠ 0) :
    subdominantRootNorm u α < |α| := by
  simpa only [subdominantRootNorm_def, Complex.norm_real, Real.norm_eq_abs] using
    hu.isUniqueSimpleDominantRoot.subdominantNorm_lt_norm (Complex.ofReal_ne_zero.mpr hα)

/-- When `u` has a nonzero unique simple dominant root `α`, the subdominant ratio
`subdominantRootNorm u α / |α|` is strictly less than `1`. -/
theorem HasUniqueSimpleDominantRoot.subdominantRootNorm_div_abs_lt_one {u : ℕ → ℚ} {α : ℝ}
    (hu : HasUniqueSimpleDominantRoot u α) (hα : α ≠ 0) :
    subdominantRootNorm u α / |α| < 1 :=
  (div_lt_one (abs_pos.mpr hα)).mpr (hu.subdominantRootNorm_lt_abs hα)

/-- The dominant asymptotic coefficient `lim_{n → ∞} u(n) / α ^ n` associated to `u : ℕ → ℚ` and
`α : ℝ`. -/
noncomputable def dominantCoeff (u : ℕ → ℚ) (α : ℝ) : ℝ :=
  limUnder atTop (fun n : ℕ ↦ (u n : ℝ) / α ^ n)

/-- Explicit limit definition of `LinearRecurrence.dominantCoeff`. -/
theorem dominantCoeff_def (u : ℕ → ℚ) (α : ℝ) :
    dominantCoeff u α = limUnder atTop (fun n : ℕ ↦ (u n : ℝ) / α ^ n) := by
  rfl

/-! ### 3. Generalized Binet expansion, nonvanishing, and asymptotics -/

private lemma exists_bound_eval_mul_pow (Q : ℂ[X]) {θ : ℂ} {R : ℝ}
    (hR : 0 < R) (hθ : ‖θ‖ < R) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ, ‖Q.eval (n : ℂ) * θ ^ n‖ ≤ B * R ^ n := by
  have hr_nonneg : 0 ≤ ‖θ‖ / R := div_nonneg (norm_nonneg θ) hR.le
  have hr_lt : ‖θ‖ / R < 1 := (div_lt_one hR).mpr hθ
  have hterm : ∀ j : ℕ, Tendsto (fun n : ℕ ↦ ‖Q.coeff j‖ * ((n : ℝ) ^ j * (‖θ‖ / R) ^ n))
      atTop (nhds 0) := by
    intro j
    simpa only [mul_zero] using
      (tendsto_pow_const_mul_const_pow_of_lt_one j hr_nonneg hr_lt).const_mul ‖Q.coeff j‖
  have hsum : Tendsto (fun n : ℕ ↦
      ∑ j ∈ Finset.range (Q.natDegree + 1), ‖Q.coeff j‖ * ((n : ℝ) ^ j * (‖θ‖ / R) ^ n))
      atTop (nhds 0) := by
    induction Finset.range (Q.natDegree + 1) using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih =>
      simpa only [Finset.sum_cons, add_zero] using (hterm a).add ih
  obtain ⟨B, hB⟩ := hsum.bddAbove_range
  refine ⟨max B 0, le_max_right _ _, fun n ↦ ?_⟩
  have hQ_bound : ‖Q.eval (n : ℂ)‖ ≤
      ∑ j ∈ Finset.range (Q.natDegree + 1), ‖Q.coeff j‖ * (n : ℝ) ^ j := by
    rw [eval_eq_sum_range]
    calc
      ‖∑ j ∈ Finset.range (Q.natDegree + 1), Q.coeff j * (n : ℂ) ^ j‖
          ≤ ∑ j ∈ Finset.range (Q.natDegree + 1), ‖Q.coeff j * (n : ℂ) ^ j‖ :=
        norm_sum_le _ _
      _ = ∑ j ∈ Finset.range (Q.natDegree + 1), ‖Q.coeff j‖ * (n : ℝ) ^ j := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [norm_mul, norm_pow, Complex.norm_natCast]
  have hfrac : ‖Q.eval (n : ℂ)‖ * (‖θ‖ / R) ^ n ≤ max B 0 := by
    have h1 : ‖Q.eval (n : ℂ)‖ * (‖θ‖ / R) ^ n ≤
        (∑ j ∈ Finset.range (Q.natDegree + 1), ‖Q.coeff j‖ * (n : ℝ) ^ j) * (‖θ‖ / R) ^ n :=
      mul_le_mul_of_nonneg_right hQ_bound (pow_nonneg hr_nonneg n)
    rw [Finset.sum_mul] at h1
    have h2 : ∑ j ∈ Finset.range (Q.natDegree + 1),
        ‖Q.coeff j‖ * (n : ℝ) ^ j * (‖θ‖ / R) ^ n ≤ B := by
      have hmem : (∑ j ∈ Finset.range (Q.natDegree + 1),
          ‖Q.coeff j‖ * ((n : ℝ) ^ j * (‖θ‖ / R) ^ n)) ∈ Set.range (fun k : ℕ ↦
            ∑ j ∈ Finset.range (Q.natDegree + 1), ‖Q.coeff j‖ * ((k : ℝ) ^ j * (‖θ‖ / R) ^ k)) :=
        ⟨n, rfl⟩
      simpa only [mul_assoc] using hB hmem
    exact (h1.trans h2).trans (le_max_left B 0)
  have hRn : 0 < R ^ n := pow_pos hR n
  calc
    ‖Q.eval (n : ℂ) * θ ^ n‖ = ‖Q.eval (n : ℂ)‖ * ‖θ‖ ^ n := by rw [norm_mul, norm_pow]
    _ = ‖Q.eval (n : ℂ)‖ * (‖θ‖ / R) ^ n * R ^ n := by
      rw [div_pow, mul_assoc, div_mul_cancel₀ _ hRn.ne']
    _ ≤ max B 0 * R ^ n := mul_le_mul_of_nonneg_right hfrac hRn.le

private lemma binet_dominant_coeff_ne_zero {u : ℕ → ℚ} {α : ℝ}
    (hu : HasUniqueSimpleDominantRoot u α) (hα : α ≠ 0)
    {P : ℂ → ℂ[X]}
    (hPdeg : ∀ θ ∈ ((minRecurrence u).map (algebraMap ℚ ℂ)).charPoly.roots,
      θ ≠ 0 → (P θ).degree < ((minRecurrence u).map (algebraMap ℚ ℂ)).charPoly.rootMultiplicity θ)
    (hPeq : ∀ n : ℕ, ((minRecurrence u).map (algebraMap ℚ ℂ)).charPoly.rootMultiplicity 0 ≤ n →
      ((algebraMap ℚ ℂ) ∘ u) n =
        ∑ θ ∈ ((minRecurrence u).map (algebraMap ℚ ℂ)).charPoly.roots.toFinset.erase 0,
          (P θ).eval (n : ℂ) * θ ^ n)
    {c : ℂ} (hPα_eq : P (α : ℂ) = C c) :
    c ≠ 0 := by
  classical
  have hcf : IsCFinite u := hu.isCFinite
  set Eℂ : LinearRecurrence ℂ := (minRecurrence u).map (algebraMap ℚ ℂ)
  have hEℂ_char : Eℂ.charPoly = (minCharPoly u).map (algebraMap ℚ ℂ) := by
    rw [charPoly_map, charPoly_minRecurrence hcf]
  have hsplit : Eℂ.charPoly.Splits := IsAlgClosed.splits Eℂ.charPoly
  have hαℂ : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα
  have hdomℂ : Eℂ.charPoly.IsUniqueSimpleDominantRoot (α : ℂ) :=
    hEℂ_char ▸ hu.isUniqueSimpleDominantRoot
  intro hc0
  have hPα0 : P (α : ℂ) = 0 := by rw [hPα_eq, hc0, map_zero]
  obtain ⟨g, hg_eq⟩ := dvd_iff_isRoot.mpr hdomℂ.isRoot
  have hg_monic : g.Monic := (monic_X_sub_C (α : ℂ)).of_mul_monic_left (hg_eq ▸ Eℂ.charPoly_monic)
  have hg_split : g.Splits := hsplit.of_dvd Eℂ.charPoly_monic.ne_zero
    ⟨X - C (α : ℂ), by rw [hg_eq, mul_comm]⟩
  have hg_mult : ∀ θ : ℂ, θ ≠ (α : ℂ) →
      g.rootMultiplicity θ = Eℂ.charPoly.rootMultiplicity θ := by
    intro θ hθ
    have hlin : (X - C (α : ℂ)).rootMultiplicity θ = 0 :=
      rootMultiplicity_eq_zero (by simpa [IsRoot.def, sub_eq_zero] using hθ)
    rw [hg_eq, rootMultiplicity_mul (mul_ne_zero (X_sub_C_ne_zero _) hg_monic.ne_zero),
      hlin, zero_add]
  have hg_mult_α : g.rootMultiplicity (α : ℂ) = 0 := by
    have h1 := hdomℂ.rootMultiplicity_eq_one
    rw [hg_eq, rootMultiplicity_mul (mul_ne_zero (X_sub_C_ne_zero _) hg_monic.ne_zero),
      rootMultiplicity_X_sub_C_self] at h1
    omega
  have hg_roots_eq : g.roots.toFinset.erase 0 =
      (Eℂ.charPoly.roots.toFinset.erase 0).erase (α : ℂ) := by
    ext θ
    simp only [Finset.mem_erase, Multiset.mem_toFinset, mem_roots hg_monic.ne_zero,
      mem_roots Eℂ.charPoly_monic.ne_zero]
    constructor
    · rintro ⟨hθ0, hθg⟩
      have hθα : θ ≠ (α : ℂ) := by
        rintro rfl
        have hpos := (rootMultiplicity_pos hg_monic.ne_zero).mpr hθg
        omega
      refine ⟨hθα, hθ0, ?_⟩
      rw [IsRoot.def, hg_eq, eval_mul, hθg.eq_zero, mul_zero]
    · rintro ⟨hθα, hθ0, hθE⟩
      refine ⟨hθ0, ?_⟩
      rw [IsRoot.def, hg_eq, eval_mul, eval_sub, eval_X, eval_C] at hθE
      exact (mul_eq_zero.mp hθE).resolve_left (sub_ne_zero.mpr hθα)
  have hg_sol : (ofMonic g).IsSolution ((algebraMap ℚ ℂ) ∘ u) := by
    rw [isSolution_iff_exists_eq_sum_eval_mul_pow_of_ge_rootMultiplicity_zero (ofMonic g)
      (by rwa [charPoly_ofMonic hg_monic])]
    simp only [charPoly_ofMonic hg_monic]
    refine ⟨P, fun θ hθ hθ0 ↦ ?_, fun n hn ↦ ?_⟩
    · have hθα : θ ≠ (α : ℂ) := by
        rintro rfl
        have hpos := (rootMultiplicity_pos hg_monic.ne_zero).mpr
          ((mem_roots hg_monic.ne_zero).mp hθ)
        omega
      rw [hg_mult θ hθα]
      refine hPdeg θ ?_ hθ0
      rw [mem_roots Eℂ.charPoly_monic.ne_zero, IsRoot.def, hg_eq, eval_mul,
        ((mem_roots hg_monic.ne_zero).mp hθ).eq_zero, mul_zero]
    · rw [hg_mult 0 hαℂ.symm] at hn
      rw [hPeq n hn, hg_roots_eq]
      have hmem_α : (α : ℂ) ∈ Eℂ.charPoly.roots.toFinset.erase 0 :=
        Finset.mem_erase.mpr ⟨hαℂ, Multiset.mem_toFinset.mpr hdomℂ.mem_roots⟩
      rw [← Finset.add_sum_erase _ _ hmem_α, hPα0, eval_zero, zero_mul, zero_add]
  obtain ⟨L, hL⟩ := (Algebra.linearMap ℚ ℂ).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (algebraMap ℚ ℂ).injective)
  have hL_rat : ∀ r : ℚ, L (r : ℂ) = r := fun r ↦ by
    have := LinearMap.congr_fun hL r
    simpa [Algebra.linearMap_apply] using this
  have hL_mul_rat : ∀ (z : ℂ) (r : ℚ), L (z * (r : ℂ)) = L z * r := fun z r ↦ by
    have hsmul : z * (r : ℂ) = r • z := by
      rw [Algebra.smul_def, mul_comm, eq_ratCast]
    rw [hsmul, map_smul, smul_eq_mul, mul_comm]
  let F : LinearRecurrence ℚ := ⟨g.natDegree, fun i ↦ L (-g.coeff i)⟩
  have hF_sol : F.IsSolution u := by
    intro n
    have hstep := hg_sol n
    simp only [Function.comp_apply, ofMonic_order, eq_ratCast] at hstep
    have hL_eq := congrArg L hstep
    rw [hL_rat, map_sum] at hL_eq
    change u (n + g.natDegree) = ∑ i : Fin g.natDegree, L (-g.coeff i) * u (n + i)
    rw [hL_eq]
    exact Finset.sum_congr rfl fun i _ ↦ hL_mul_rat (-g.coeff i) (u (n + i))
  have hord_le : (minRecurrence u).order ≤ g.natDegree := minRecurrence_order_le hF_sol
  have hdeg_eq : Eℂ.charPoly.natDegree = 1 + g.natDegree := by
    rw [hg_eq, natDegree_mul (X_sub_C_ne_zero _) hg_monic.ne_zero, natDegree_X_sub_C]
  have hord_eq : (minRecurrence u).order = Eℂ.charPoly.natDegree := by
    rw [minRecurrence_order, hEℂ_char, (monic_minCharPoly hcf).natDegree_map (algebraMap ℚ ℂ)]
  omega

private lemma exists_complex_dominant_expansion {u : ℕ → ℚ} {α : ℝ}
    (hu : HasUniqueSimpleDominantRoot u α) (hα : α ≠ 0) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ q : ℝ, subdominantRootNorm u α / |α| < q →
      ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ‖(u n : ℂ) - c * (α : ℂ) ^ n‖ ≤ C * (q * |α|) ^ n := by
  classical
  have hcf : IsCFinite u := hu.isCFinite
  set Eℂ : LinearRecurrence ℂ := (minRecurrence u).map (algebraMap ℚ ℂ)
  have hEℂ_char : Eℂ.charPoly = (minCharPoly u).map (algebraMap ℚ ℂ) := by
    rw [charPoly_map, charPoly_minRecurrence hcf]
  have hEℂ_sol : Eℂ.IsSolution ((algebraMap ℚ ℂ) ∘ u) :=
    (isSolution_minRecurrence hcf).map (algebraMap ℚ ℂ)
  have hsplit : Eℂ.charPoly.Splits := IsAlgClosed.splits Eℂ.charPoly
  obtain ⟨P, hPdeg, hPeq⟩ :=
    (isSolution_iff_exists_eq_sum_eval_mul_pow_of_ge_rootMultiplicity_zero Eℂ hsplit).mp hEℂ_sol
  have hαℂ : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα
  have hdomℂ : Eℂ.charPoly.IsUniqueSimpleDominantRoot (α : ℂ) :=
    hEℂ_char ▸ hu.isUniqueSimpleDominantRoot
  have hPα_deg : (P (α : ℂ)).degree ≤ 0 := by
    have hlt := hPdeg (α : ℂ) hdomℂ.mem_roots hαℂ
    rw [hdomℂ.rootMultiplicity_eq_one] at hlt
    cases hdeg : (P (α : ℂ)).degree with
    | bot => exact bot_le
    | coe d =>
      have hd : d < 1 := WithBot.coe_lt_coe.mp (hdeg ▸ hlt)
      exact WithBot.coe_le_coe.mpr (Nat.lt_one_iff.mp hd).le
  set c : ℂ := (P (α : ℂ)).coeff 0
  have hPα_eq : P (α : ℂ) = C c := eq_C_of_degree_le_zero hPα_deg
  have hc_ne : c ≠ 0 := binet_dominant_coeff_ne_zero hu hα hPdeg hPeq hPα_eq
  refine ⟨c, hc_ne, fun q hq ↦ ?_⟩
  have hα_pos : 0 < |α| := abs_pos.mpr hα
  have hqR_gt : subdominantRootNorm u α < q * |α| := (div_lt_iff₀ hα_pos).mp hq
  have hqR_pos : 0 < q * |α| := (subdominantRootNorm_nonneg u α).trans_lt hqR_gt
  set S : Finset ℂ := (Eℂ.charPoly.roots.toFinset.erase 0).erase (α : ℂ)
  have hbound_S : ∀ θ ∈ S, ∃ B : ℝ, 0 ≤ B ∧
      ∀ n : ℕ, ‖(P θ).eval (n : ℂ) * θ ^ n‖ ≤ B * (q * |α|) ^ n := by
    intro θ hθ
    have hθα : θ ≠ (α : ℂ) := (Finset.mem_erase.mp hθ).1
    have hθr : θ ∈ Eℂ.charPoly.roots :=
      Multiset.mem_toFinset.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hθ).2).2
    have hθ_set : θ ∈ ((minCharPoly u).map (algebraMap ℚ ℂ)).rootSet ℂ := by
      rw [← hEℂ_char, mem_rootSet_of_ne Eℂ.charPoly_monic.ne_zero, aeval_def, eval₂_eq_eval_map]
      change (Eℂ.charPoly.map (RingHom.id ℂ)).eval θ = 0
      rw [Polynomial.map_id]
      exact ((mem_roots Eℂ.charPoly_monic.ne_zero).mp hθr).eq_zero
    have hθ_lt : ‖θ‖ < q * |α| :=
      (Polynomial.norm_le_subdominantNorm hθ_set hθα).trans_lt hqR_gt
    exact exists_bound_eval_mul_pow (P θ) hqR_pos hθ_lt
  choose B hB_nonneg hB_le using hbound_S
  set B₀ : ℝ := ∑ θ ∈ S.attach, B θ.val θ.property
  have hB₀_nonneg : 0 ≤ B₀ := Finset.sum_nonneg fun θ _ ↦ hB_nonneg θ.val θ.property
  set k₀ : ℕ := Eℂ.charPoly.rootMultiplicity 0
  have htail : ∀ n ≥ k₀, ‖(u n : ℂ) - c * (α : ℂ) ^ n‖ ≤ B₀ * (q * |α|) ^ n := by
    intro n hn
    have hmem_α : (α : ℂ) ∈ Eℂ.charPoly.roots.toFinset.erase 0 :=
      Finset.mem_erase.mpr ⟨hαℂ, Multiset.mem_toFinset.mpr hdomℂ.mem_roots⟩
    have hun : (u n : ℂ) = c * (α : ℂ) ^ n + ∑ θ ∈ S, (P θ).eval (n : ℂ) * θ ^ n := by
      have h := hPeq n hn
      simp only [Function.comp_apply, eq_ratCast] at h
      rw [h, ← Finset.add_sum_erase _ _ hmem_α, hPα_eq, eval_C]
    rw [hun, add_sub_cancel_left]
    calc
      ‖∑ θ ∈ S, (P θ).eval (n : ℂ) * θ ^ n‖
          ≤ ∑ θ ∈ S, ‖(P θ).eval (n : ℂ) * θ ^ n‖ := norm_sum_le _ _
      _ = ∑ θ ∈ S.attach, ‖(P θ.val).eval (n : ℂ) * θ.val ^ n‖ := (Finset.sum_attach S _).symm
      _ ≤ ∑ θ ∈ S.attach, B θ.val θ.property * (q * |α|) ^ n :=
        Finset.sum_le_sum fun θ _ ↦ hB_le θ.val θ.property n
      _ = (∑ θ ∈ S.attach, B θ.val θ.property) * (q * |α|) ^ n := (Finset.sum_mul _ _ _).symm
      _ = B₀ * (q * |α|) ^ n := rfl
  let f : ℕ → ℝ := fun n ↦ ‖(u n : ℂ) - c * (α : ℂ) ^ n‖ / (q * |α|) ^ n
  set C : ℝ := max (max B₀ 1) (∑ n ∈ Finset.range k₀, f n)
  have hC_pos : 0 < C := (zero_lt_one.trans_le (le_max_right B₀ 1)).trans_le (le_max_left _ _)
  refine ⟨C, hC_pos, fun n ↦ ?_⟩
  rcases le_or_gt k₀ n with hn | hn
  · exact (htail n hn).trans (mul_le_mul_of_nonneg_right
      ((le_max_left B₀ 1).trans (le_max_left _ _)) (pow_nonneg hqR_pos.le n))
  · have hfn_nonneg : ∀ j ∈ Finset.range k₀, 0 ≤ f j := fun j _ ↦
      div_nonneg (norm_nonneg _) (pow_nonneg hqR_pos.le j)
    have hfn_le : f n ≤ C :=
      (Finset.single_le_sum hfn_nonneg (Finset.mem_range.mpr hn)).trans (le_max_right _ _)
    have hpow_pos : 0 < (q * |α|) ^ n := pow_pos hqR_pos n
    exact (div_le_iff₀ hpow_pos).mp hfn_le

private lemma dominant_expansion_real {u : ℕ → ℚ} {α : ℝ}
    (hu : HasUniqueSimpleDominantRoot u α) (hα : α ≠ 0) :
    dominantCoeff u α ≠ 0 ∧
      Tendsto (fun n : ℕ ↦ (u n : ℝ) / α ^ n) atTop (nhds (dominantCoeff u α)) ∧
      ∀ q : ℝ, subdominantRootNorm u α / |α| < q →
        ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, |(u n : ℝ) - dominantCoeff u α * α ^ n| ≤ C * (q * |α|) ^ n := by
  obtain ⟨c, hc_ne, hbound⟩ := exists_complex_dominant_expansion hu hα
  set q₀ : ℝ := (subdominantRootNorm u α / |α| + 1) / 2
  have hrat_lt : subdominantRootNorm u α / |α| < 1 := hu.subdominantRootNorm_div_abs_lt_one hα
  have hq₀_gt : subdominantRootNorm u α / |α| < q₀ := by dsimp only [q₀]; linarith
  have hq₀_lt : q₀ < 1 := by dsimp only [q₀]; linarith
  have hq₀_nonneg : 0 ≤ q₀ :=
    (div_nonneg (subdominantRootNorm_nonneg u α) (abs_nonneg α)).trans hq₀_gt.le
  obtain ⟨C₀, _, hC₀⟩ := hbound q₀ hq₀_gt
  have hℂ : Tendsto (fun n : ℕ ↦ (u n : ℂ) / (α : ℂ) ^ n) atTop (nhds c) := by
    refine tendsto_iff_norm_sub_tendsto_zero.mpr <|
      squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
        (by simpa only [mul_zero] using
          (tendsto_pow_atTop_nhds_zero_of_lt_one hq₀_nonneg hq₀_lt).const_mul C₀)
    have hαn : (α : ℂ) ^ n ≠ 0 := pow_ne_zero n (Complex.ofReal_ne_zero.mpr hα)
    have hdiv : (u n : ℂ) / (α : ℂ) ^ n - c = ((u n : ℂ) - c * (α : ℂ) ^ n) / (α : ℂ) ^ n := by
      rw [sub_div, mul_div_cancel_right₀ _ hαn]
    rw [hdiv, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      div_le_iff₀ (pow_pos (abs_pos.mpr hα) n)]
    simpa only [mul_pow, mul_assoc] using hC₀ n
  have hcast : ∀ n : ℕ, (u n : ℂ) / (α : ℂ) ^ n = (((u n : ℝ) / α ^ n : ℝ) : ℂ) := fun n ↦ by
    push_cast
    rfl
  have hre : Tendsto (fun n : ℕ ↦ (u n : ℝ) / α ^ n) atTop (nhds c.re) :=
    ((Complex.continuous_re.continuousAt.tendsto).comp hℂ).congr fun n ↦ by
      rw [Function.comp_apply, hcast n, Complex.ofReal_re]
  have him : c.im = 0 := by
    have h0 : Tendsto (fun _ : ℕ ↦ (0 : ℝ)) atTop (nhds c.im) :=
      ((Complex.continuous_im.continuousAt.tendsto).comp hℂ).congr fun n ↦ by
        rw [Function.comp_apply, hcast n, Complex.ofReal_im]
    exact (tendsto_nhds_unique tendsto_const_nhds h0).symm
  have hdom_eq : dominantCoeff u α = c.re := by
    rw [dominantCoeff_def]
    exact hre.limUnder_eq
  have hdom_C : (dominantCoeff u α : ℂ) = c :=
    Complex.ext (by rw [Complex.ofReal_re, hdom_eq]) (by rw [Complex.ofReal_im, him])
  refine ⟨fun h0 ↦ hc_ne (by rw [← hdom_C, h0, Complex.ofReal_zero]), hdom_eq.symm ▸ hre,
    fun q hq ↦ ?_⟩
  obtain ⟨C, hC_pos, hC⟩ := hbound q hq
  refine ⟨C, hC_pos, fun n ↦ ?_⟩
  have hnorm := hC n
  rw [← hdom_C] at hnorm
  have heq : (u n : ℂ) - (dominantCoeff u α : ℂ) * (α : ℂ) ^ n =
      (((u n : ℝ) - dominantCoeff u α * α ^ n : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [heq, Complex.norm_real, Real.norm_eq_abs] at hnorm
  exact hnorm

/-- **Generalized Binet asymptotics (limit form).** If `u : ℕ → ℚ` has a nonzero unique simple
dominant root `α : ℝ`, then `u(n) / α^n` converges to `dominantCoeff u α`. -/
theorem tendsto_div_pow_dominantCoeff {u : ℕ → ℚ} {α : ℝ}
    (hu : HasUniqueSimpleDominantRoot u α) (hα : α ≠ 0) :
    Tendsto (fun n : ℕ ↦ (u n : ℝ) / α ^ n) atTop (nhds (dominantCoeff u α)) :=
  (dominant_expansion_real hu hα).2.1

/-- **Nonvanishing of the dominant coefficient.** If `u : ℕ → ℚ` has a nonzero unique simple
dominant root `α : ℝ`, then `dominantCoeff u α ≠ 0`. -/
theorem dominantCoeff_ne_zero {u : ℕ → ℚ} {α : ℝ}
    (hu : HasUniqueSimpleDominantRoot u α) (hα : α ≠ 0) :
    dominantCoeff u α ≠ 0 :=
  (dominant_expansion_real hu hα).1

/-- **Generalized Binet asymptotic error bound.** If `u : ℕ → ℚ` has a nonzero unique simple
dominant root `α : ℝ`, then for every `q > subdominantRootNorm u α / |α|` there exists `C > 0`
such that `|(u n : ℝ) - dominantCoeff u α * α ^ n| ≤ C * (q * |α|) ^ n` for all `n : ℕ`. -/
theorem exists_pos_abs_sub_dominantCoeff_mul_pow_le {u : ℕ → ℚ} {α q : ℝ}
    (hu : HasUniqueSimpleDominantRoot u α) (hα : α ≠ 0)
    (hq : subdominantRootNorm u α / |α| < q) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, |(u n : ℝ) - dominantCoeff u α * α ^ n| ≤ C * (q * |α|) ^ n :=
  (dominant_expansion_real hu hα).2.2 q hq

/-! ### 4. Uniform ratio estimates and sign stability -/

private lemma exists_relative_error_bound {u : ℕ → ℚ} {α q : ℝ}
    (hu : HasUniqueSimpleDominantRoot u α) (hα : α ≠ 0)
    (hq₀ : subdominantRootNorm u α / |α| < q) (hq₁ : q < 1) :
    ∃ (M : ℕ) (C₁ : ℝ), 0 < C₁ ∧
      (∀ n : ℕ, |(u n : ℝ) / (dominantCoeff u α * α ^ n) - 1| ≤ C₁ * q ^ n) ∧
      ∀ n ≥ M, C₁ * q ^ n ≤ 1 / 2 := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := exists_pos_abs_sub_dominantCoeff_mul_pow_le hu hα hq₀
  have hA_ne : dominantCoeff u α ≠ 0 := dominantCoeff_ne_zero hu hα
  have hA_pos : 0 < |dominantCoeff u α| := abs_pos.mpr hA_ne
  set C₁ : ℝ := C₀ / |dominantCoeff u α|
  have hC₁_pos : 0 < C₁ := div_pos hC₀_pos hA_pos
  have hq_nonneg : 0 ≤ q :=
    (div_nonneg (subdominantRootNorm_nonneg u α) (abs_nonneg α)).trans hq₀.le
  have hε : ∀ n : ℕ, |(u n : ℝ) / (dominantCoeff u α * α ^ n) - 1| ≤ C₁ * q ^ n := by
    intro n
    have hden : dominantCoeff u α * α ^ n ≠ 0 := mul_ne_zero hA_ne (pow_ne_zero n hα)
    have hdiv : (u n : ℝ) / (dominantCoeff u α * α ^ n) - 1 =
        ((u n : ℝ) - dominantCoeff u α * α ^ n) / (dominantCoeff u α * α ^ n) := by
      rw [sub_div, div_self hden]
    rw [hdiv, abs_div, abs_mul, abs_pow, div_le_iff₀ (mul_pos hA_pos (pow_pos (abs_pos.mpr hα) n))]
    calc
      |(u n : ℝ) - dominantCoeff u α * α ^ n| ≤ C₀ * (q * |α|) ^ n := hC₀ n
      _ = C₁ * q ^ n * (|dominantCoeff u α| * |α| ^ n) := by
        dsimp only [C₁]
        rw [mul_pow]
        field_simp [hA_pos.ne']
  have hlim : Tendsto (fun n : ℕ ↦ C₁ * q ^ n) atTop (nhds 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hq_nonneg hq₁).const_mul C₁
  have hev : ∀ᶠ n in atTop, C₁ * q ^ n < 1 / 2 :=
    hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  obtain ⟨M, hM⟩ := eventually_atTop.mp hev
  exact ⟨M, C₁, hC₁_pos, hε, fun n hn ↦ (hM n hn).le⟩

/-- **Uniform ratio estimate.** If `u : ℕ → ℚ` has a nonzero unique simple dominant root `α : ℝ`
and `q ∈ (subdominantRootNorm u α / |α|, 1)`, then there exist `M : ℕ` and `C > 0` such that
`u m ≠ 0` and `|(u (m + k) : ℝ) / (α ^ k * (u m : ℝ)) - 1| ≤ C * q ^ m` for all `m ≥ M` and
all `k : ℕ`. -/
theorem exists_ratio_sub_one_le {u : ℕ → ℚ} {α q : ℝ}
    (hu : HasUniqueSimpleDominantRoot u α) (hα : α ≠ 0)
    (hq₀ : subdominantRootNorm u α / |α| < q) (hq₁ : q < 1) :
    ∃ M : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ m ≥ M, ∀ k : ℕ,
      u m ≠ 0 ∧ |(u (m + k) : ℝ) / (α ^ k * (u m : ℝ)) - 1| ≤ C * q ^ m := by
  obtain ⟨M, C₁, hC₁_pos, hε, hM⟩ := exists_relative_error_bound hu hα hq₀ hq₁
  have hA_ne : dominantCoeff u α ≠ 0 := dominantCoeff_ne_zero hu hα
  have hq_nonneg : 0 ≤ q :=
    (div_nonneg (subdominantRootNorm_nonneg u α) (abs_nonneg α)).trans hq₀.le
  set ε : ℕ → ℝ := fun n ↦ (u n : ℝ) / (dominantCoeff u α * α ^ n) - 1
  have hu_eq : ∀ n : ℕ, (u n : ℝ) = dominantCoeff u α * α ^ n * (1 + ε n) := fun n ↦ by
    have hden : dominantCoeff u α * α ^ n ≠ 0 := mul_ne_zero hA_ne (pow_ne_zero n hα)
    dsimp only [ε]
    field_simp [hden]
    ring
  refine ⟨M, 4 * C₁, by positivity, fun m hm k ↦ ?_⟩
  have hεm : |ε m| ≤ 1 / 2 := (hε m).trans (hM m hm)
  have h1m_ge : (1 / 2 : ℝ) ≤ 1 + ε m := by linarith [(abs_le.mp hεm).1]
  have h1m_pos : 0 < 1 + ε m := by linarith
  have hum_ne_R : (u m : ℝ) ≠ 0 := by
    rw [hu_eq m]
    exact mul_ne_zero (mul_ne_zero hA_ne (pow_ne_zero m hα)) h1m_pos.ne'
  have hum_ne : u m ≠ 0 := fun h0 ↦ hum_ne_R (by simp [h0])
  refine ⟨hum_ne, ?_⟩
  have hratio : (u (m + k) : ℝ) / (α ^ k * (u m : ℝ)) - 1 = (ε (m + k) - ε m) / (1 + ε m) := by
    rw [hu_eq (m + k), hu_eq m, pow_add]
    have hαm : α ^ m ≠ 0 := pow_ne_zero m hα
    have hαk : α ^ k ≠ 0 := pow_ne_zero k hα
    field_simp [hA_ne, hαm, hαk, h1m_pos.ne']
    ring
  rw [hratio, abs_div, abs_of_pos h1m_pos]
  have hqmk : q ^ (m + k) ≤ q ^ m := by
    rw [pow_add]
    exact mul_le_of_le_one_right (pow_nonneg hq_nonneg m) (pow_le_one₀ hq_nonneg hq₁.le)
  calc
    |ε (m + k) - ε m| / (1 + ε m)
        ≤ (|ε (m + k)| + |ε m|) / (1 / 2) := by
          refine div_le_div₀ (by positivity) (abs_sub _ _) (by norm_num) h1m_ge
    _ = 2 * (|ε (m + k)| + |ε m|) := by ring
    _ ≤ 2 * (C₁ * q ^ (m + k) + C₁ * q ^ m) := by
      gcongr
      · exact hε (m + k)
      · exact hε m
    _ ≤ 2 * (C₁ * q ^ m + C₁ * q ^ m) := by gcongr
    _ = 4 * C₁ * q ^ m := by ring

/-- **Eventual sign stability.** If `u : ℕ → ℚ` has a nonzero unique simple dominant root `α : ℝ`,
then for all sufficiently large `m`, `u m` has the same sign as `dominantCoeff u α * α ^ m`. -/
theorem exists_sign_eq_dominantCoeff_mul_pow {u : ℕ → ℚ} {α : ℝ}
    (hu : HasUniqueSimpleDominantRoot u α) (hα : α ≠ 0) :
    ∃ M : ℕ, ∀ m ≥ M,
      Real.sign (u m : ℝ) = Real.sign (dominantCoeff u α * α ^ m) := by
  set q₀ : ℝ := (subdominantRootNorm u α / |α| + 1) / 2
  have hrat_lt : subdominantRootNorm u α / |α| < 1 := hu.subdominantRootNorm_div_abs_lt_one hα
  have hq₀_gt : subdominantRootNorm u α / |α| < q₀ := by dsimp only [q₀]; linarith
  have hq₀_lt : q₀ < 1 := by dsimp only [q₀]; linarith
  obtain ⟨M, _, _, hε, hM⟩ := exists_relative_error_bound hu hα hq₀_gt hq₀_lt
  have hA_ne : dominantCoeff u α ≠ 0 := dominantCoeff_ne_zero hu hα
  refine ⟨M, fun m hm ↦ ?_⟩
  have hεm : |(u m : ℝ) / (dominantCoeff u α * α ^ m) - 1| ≤ 1 / 2 := (hε m).trans (hM m hm)
  have hpos : 0 < (u m : ℝ) / (dominantCoeff u α * α ^ m) := by linarith [(abs_le.mp hεm).1]
  have hden : dominantCoeff u α * α ^ m ≠ 0 := mul_ne_zero hA_ne (pow_ne_zero m hα)
  have hmul : (u m : ℝ) =
      (dominantCoeff u α * α ^ m) * ((u m : ℝ) / (dominantCoeff u α * α ^ m)) :=
    (mul_div_cancel₀ _ hden).symm
  rcases lt_or_gt_of_ne hden with hneg | hpos'
  · rw [Real.sign_of_neg (hmul ▸ mul_neg_of_neg_of_pos hneg hpos), Real.sign_of_neg hneg]
  · rw [Real.sign_of_pos (hmul ▸ mul_pos hpos' hpos), Real.sign_of_pos hpos']

/-- **Uniform multiplicative ratio bounds.** If `u : ℕ → ℚ` has a nonzero unique simple dominant
root `α : ℝ`, then for every `η > 0` there exists `M : ℕ` such that for all `m ≥ M` and `k : ℕ`,
`u m ≠ 0` and `(1 - η) * |α| ^ k * |(u m : ℝ)| ≤ |(u (m + k) : ℝ)|` and
`|(u (m + k) : ℝ)| ≤ (1 + η) * |α| ^ k * |(u m : ℝ)|`. -/
theorem exists_abs_ratio_bounds {u : ℕ → ℚ} {α η : ℝ}
    (hu : HasUniqueSimpleDominantRoot u α) (hα : α ≠ 0) (hη : 0 < η) :
    ∃ M : ℕ, ∀ m ≥ M, ∀ k : ℕ,
      u m ≠ 0 ∧
        (1 - η) * |α| ^ k * |(u m : ℝ)| ≤ |(u (m + k) : ℝ)| ∧
        |(u (m + k) : ℝ)| ≤ (1 + η) * |α| ^ k * |(u m : ℝ)| := by
  set q₀ : ℝ := (subdominantRootNorm u α / |α| + 1) / 2
  have hrat_lt : subdominantRootNorm u α / |α| < 1 := hu.subdominantRootNorm_div_abs_lt_one hα
  have hq₀_gt : subdominantRootNorm u α / |α| < q₀ := by dsimp only [q₀]; linarith
  have hq₀_lt : q₀ < 1 := by dsimp only [q₀]; linarith
  have hq₀_nonneg : 0 ≤ q₀ :=
    (div_nonneg (subdominantRootNorm_nonneg u α) (abs_nonneg α)).trans hq₀_gt.le
  obtain ⟨M₁, C, _, hM₁⟩ := exists_ratio_sub_one_le hu hα hq₀_gt hq₀_lt
  have hlim : Tendsto (fun m : ℕ ↦ C * q₀ ^ m) atTop (nhds 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hq₀_nonneg hq₀_lt).const_mul C
  obtain ⟨M₂, hM₂⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds hη))
  refine ⟨max M₁ M₂, fun m hm k ↦ ?_⟩
  obtain ⟨hum_ne, hbound⟩ := hM₁ m (le_of_max_le_left hm) k
  have hCη : C * q₀ ^ m ≤ η := (hM₂ m (le_of_max_le_right hm)).le
  have hdiff : |(u (m + k) : ℝ) / (α ^ k * (u m : ℝ)) - 1| ≤ η := hbound.trans hCη
  have hrev : abs (|(u (m + k) : ℝ) / (α ^ k * (u m : ℝ))| - 1) ≤ η := by
    calc
      abs (|(u (m + k) : ℝ) / (α ^ k * (u m : ℝ))| - 1)
          = abs (|(u (m + k) : ℝ) / (α ^ k * (u m : ℝ))| - |(1 : ℝ)|) := by norm_num
      _ ≤ |(u (m + k) : ℝ) / (α ^ k * (u m : ℝ)) - 1| := abs_abs_sub_abs_le_abs_sub _ _
      _ ≤ η := hdiff
  have hpos : 0 < |α| ^ k * |(u m : ℝ)| :=
    mul_pos (pow_pos (abs_pos.mpr hα) k) (abs_pos.mpr (Rat.cast_ne_zero.mpr hum_ne))
  have habs_div : |(u (m + k) : ℝ) / (α ^ k * (u m : ℝ))| =
      |(u (m + k) : ℝ)| / (|α| ^ k * |(u m : ℝ)|) := by
    rw [abs_div, abs_mul, abs_pow]
  rw [habs_div] at hrev
  obtain ⟨hlo, hhi⟩ := abs_le.mp hrev
  refine ⟨hum_ne, ?_, ?_⟩
  · have h1 : 1 - η ≤ |(u (m + k) : ℝ)| / (|α| ^ k * |(u m : ℝ)|) := by linarith
    simpa only [mul_assoc] using (le_div_iff₀ hpos).mp h1
  · have h2 : |(u (m + k) : ℝ)| / (|α| ^ k * |(u m : ℝ)|) ≤ 1 + η := by linarith
    simpa only [mul_assoc] using (div_le_iff₀ hpos).mp h2

/-! ### 5. Explicit minimal polynomials, constructors, and witnesses -/

/-- Helper lemma: if a monic quadratic polynomial `P : K[X]` annihilates a sequence `u : ℕ → K`
satisfying `u 0 * u 2 - u 1 ^ 2 ≠ 0`, then `minCharPoly u = P`. -/
private lemma minCharPoly_eq_of_natDegree_two {K : Type*} [Field K] {u : ℕ → K} {P : K[X]}
    (hP_monic : P.Monic) (hP_deg : P.natDegree = 2) (hP_mem : P ∈ annihilatorIdeal u)
    (hdet : u 0 * u 2 - u 1 ^ 2 ≠ 0) :
    minCharPoly u = P := by
  have hdvd : minCharPoly u ∣ P := minCharPoly_dvd_iff_mem_annihilatorIdeal.mpr hP_mem
  have hcf : IsCFinite u := by
    have hsol : (ofMonic P).IsSolution u := (isSolution_ofMonic_iff hP_monic).mpr
      (mem_annihilatorIdeal_iff.mp hP_mem)
    exact hsol.isCFinite
  have hmon : (minCharPoly u).Monic := monic_minCharPoly hcf
  obtain ⟨Q, hQ⟩ := hdvd
  have hQ_monic : Q.Monic := hmon.of_mul_monic_left (hQ ▸ hP_monic)
  have hdeg_sum : (minCharPoly u).natDegree + Q.natDegree = 2 := by
    have h := congrArg natDegree hQ
    rw [hP_deg, natDegree_mul hmon.ne_zero hQ_monic.ne_zero] at h
    exact h.symm
  have hdeg_ne_zero : (minCharPoly u).natDegree ≠ 0 := by
    intro h0
    have hone : minCharPoly u = 1 := eq_one_of_monic_natDegree_zero hmon h0
    have h1_mem : (1 : K[X]) ∈ annihilatorIdeal u := by
      rw [← hone, ← minCharPoly_dvd_iff_mem_annihilatorIdeal]
    rw [mem_annihilatorIdeal_iff, map_one, one_apply_eq_self] at h1_mem
    have h0' : u 0 = 0 := congrFun h1_mem 0
    have h1' : u 1 = 0 := congrFun h1_mem 1
    exact hdet (by rw [h0', h1']; ring)
  have hdeg_ne_one : (minCharPoly u).natDegree ≠ 1 := by
    intro h1
    have hle : (minCharPoly u).degree ≤ 1 := by
      rw [degree_eq_natDegree hmon.ne_zero, h1]
      rfl
    have hform := eq_X_add_C_of_degree_le_one hle
    have hc1 : (minCharPoly u).coeff 1 = 1 := by rw [← h1]; exact hmon.coeff_natDegree
    rw [hc1, map_one, one_mul] at hform
    set r : K := -(minCharPoly u).coeff 0
    have hmem_lin : (X - C r : K[X]) ∈ annihilatorIdeal u := by
      have hlin : minCharPoly u = X - C r := by
        rw [hform, sub_eq_add_neg, ← map_neg]
        simp only [r, neg_neg]
      rw [← hlin, ← minCharPoly_dvd_iff_mem_annihilatorIdeal]
    rw [mem_annihilatorIdeal_iff] at hmem_lin
    have hstep : ∀ n : ℕ, u (n + 1) = r * u n := fun n ↦ by
      have hn := congrFun hmem_lin n
      simp only [map_sub, aeval_X, aeval_C, LinearMap.sub_apply, Pi.sub_apply, Pi.zero_apply,
        LinearMap.funLeft_apply, Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply,
        Pi.smul_apply, one_apply_eq_self, smul_eq_mul, sub_eq_zero] at hn
      exact hn
    have h1' : u 1 = r * u 0 := hstep 0
    have h2' : u 2 = r * u 1 := hstep 1
    exact hdet (by rw [h2', h1']; ring)
  have hQ_deg : Q.natDegree = 0 := by omega
  have hQ_one : Q = 1 := eq_one_of_monic_natDegree_zero hQ_monic hQ_deg
  rw [hQ, hQ_one, mul_one]

/-- The minimal characteristic polynomial of the geometric sequence `n ↦ c ^ n` over a field `K`
is `X - C c`. -/
theorem minCharPoly_pow {K : Type*} [Field K] (c : K) :
    minCharPoly (fun n : ℕ ↦ c ^ n) = X - C c := by
  set u : ℕ → K := fun n ↦ c ^ n
  have hmem : (X - C c : K[X]) ∈ annihilatorIdeal u := by
    rw [mem_annihilatorIdeal_iff]
    ext n
    simp [u, pow_succ']
  have hmon_lin : (X - C c : K[X]).Monic := monic_X_sub_C c
  have hcf : IsCFinite u := ((isSolution_ofMonic_iff hmon_lin).mpr
    (mem_annihilatorIdeal_iff.mp hmem)).isCFinite
  have hmon : (minCharPoly u).Monic := monic_minCharPoly hcf
  obtain ⟨Q, hQ⟩ := minCharPoly_dvd_iff_mem_annihilatorIdeal.mpr hmem
  have hQ_monic : Q.Monic := hmon.of_mul_monic_left (hQ ▸ hmon_lin)
  have hdeg_sum : (minCharPoly u).natDegree + Q.natDegree = 1 := by
    have h := congrArg natDegree hQ
    rw [natDegree_X_sub_C, natDegree_mul hmon.ne_zero hQ_monic.ne_zero] at h
    exact h.symm
  have hdeg_pos : 0 < (minCharPoly u).natDegree := by
    by_contra hle
    have hone : minCharPoly u = 1 :=
      eq_one_of_monic_natDegree_zero hmon (Nat.eq_zero_of_not_pos hle)
    have h1_mem : (1 : K[X]) ∈ annihilatorIdeal u := by
      rw [← hone, ← minCharPoly_dvd_iff_mem_annihilatorIdeal]
    rw [mem_annihilatorIdeal_iff, map_one, one_apply_eq_self] at h1_mem
    have hu0 : u 0 = 0 := congrFun h1_mem 0
    simp [u] at hu0
  have hQ_deg : Q.natDegree = 0 := by omega
  have hQ_one : Q = 1 := eq_one_of_monic_natDegree_zero hQ_monic hQ_deg
  rw [hQ, hQ_one, mul_one]

/-- Every geometric sequence `n ↦ c ^ n` (`c : ℚ`) has `(c : ℝ)` as its unique simple dominant
root. -/
theorem hasUniqueSimpleDominantRoot_pow (c : ℚ) :
    HasUniqueSimpleDominantRoot (fun n : ℕ ↦ c ^ n) (c : ℝ) := by
  rw [hasUniqueSimpleDominantRoot_iff, hasUniqueSimpleDominantRealRoot_iff, minCharPoly_pow]
  simpa only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, eq_ratCast,
    Complex.ofReal_ratCast] using isUniqueSimpleDominantRoot_X_sub_C (c : ℂ)

/-- For `c ≠ 0`, the geometric sequence `n ↦ c ^ n` has dominant coefficient `1`. -/
theorem dominantCoeff_pow {c : ℚ} (hc : c ≠ 0) :
    dominantCoeff (fun n : ℕ ↦ c ^ n) (c : ℝ) = 1 := by
  rw [dominantCoeff_def]
  have hfun : (fun n : ℕ ↦ (((c ^ n : ℚ) : ℝ) / (c : ℝ) ^ n)) = fun _ ↦ (1 : ℝ) := by
    ext n
    rw [Rat.cast_pow, div_self (pow_ne_zero n (Rat.cast_ne_zero.mpr hc))]
  rw [hfun]
  exact tendsto_const_nhds.limUnder_eq

/-- For `b ≠ 1` and `s ≠ 0` in a field `K`, the shifted geometric sequence `n ↦ b ^ n + s` has
minimal characteristic polynomial `(X - C b) * (X - 1)`. -/
theorem minCharPoly_pow_add_const {K : Type*} [Field K] {b s : K} (hb : b ≠ 1) (hs : s ≠ 0) :
    minCharPoly (fun n : ℕ ↦ b ^ n + s) = (X - C b) * (X - 1) := by
  set u : ℕ → K := fun n ↦ b ^ n + s
  set P : K[X] := (X - C b) * (X - 1)
  have hP_monic : P.Monic := (monic_X_sub_C b).mul (monic_X_sub_C 1)
  have hP_deg : P.natDegree = 2 := by
    dsimp only [P]
    rw [← C_1, natDegree_mul (X_sub_C_ne_zero b) (X_sub_C_ne_zero 1),
      natDegree_X_sub_C, natDegree_X_sub_C]
  have hP_char : (orderTwo (b + 1) b).charPoly = P := by
    rw [charPoly_orderTwo]
    dsimp only [P]
    rw [map_add, map_one]
    ring
  have hsol : (orderTwo (b + 1) b).IsSolution u := by
    rw [isSolution_orderTwo_iff]
    intro n
    dsimp only [u]
    ring
  have hP_mem : P ∈ annihilatorIdeal u := by
    rw [← hP_char, charPoly_mem_annihilatorIdeal_iff]
    exact hsol
  have hdet : u 0 * u 2 - u 1 ^ 2 ≠ 0 := by
    have hval : u 0 * u 2 - u 1 ^ 2 = s * (b - 1) ^ 2 := by
      simp only [u, pow_zero, pow_one]
      ring
    rw [hval]
    exact mul_ne_zero hs (pow_ne_zero 2 (sub_ne_zero.mpr hb))
  exact minCharPoly_eq_of_natDegree_two hP_monic hP_deg hP_mem hdet

/-- If `b : ℚ` satisfies `1 < |(b : ℝ)|` and `s : ℚ` is nonzero, then `n ↦ b ^ n + s` has `(b : ℝ)`
as its unique simple dominant root. -/
theorem hasUniqueSimpleDominantRoot_pow_add_const {b s : ℚ} (hb : 1 < |(b : ℝ)|) (hs : s ≠ 0) :
    HasUniqueSimpleDominantRoot (fun n : ℕ ↦ b ^ n + s) (b : ℝ) := by
  have hb1 : b ≠ 1 := by
    rintro rfl
    norm_num at hb
  rw [hasUniqueSimpleDominantRoot_iff, hasUniqueSimpleDominantRealRoot_iff,
    minCharPoly_pow_add_const hb1 hs]
  have hmap : ((X - C b) * (X - 1) : ℚ[X]).map (algebraMap ℚ ℂ) =
      (X - C (b : ℂ)) * (X - C (1 : ℂ)) := by
    simp
  rw [hmap, Complex.ofReal_ratCast]
  refine isUniqueSimpleDominantRoot_X_sub_C_mul (X_sub_C_ne_zero (1 : ℂ)) fun w hw ↦ ?_
  have hw1 : w = 1 := by
    have := (mem_rootSet_of_ne (X_sub_C_ne_zero (1 : ℂ))).mp hw
    exact sub_eq_zero.mp (by simpa using this)
  rw [hw1, norm_one]
  simpa only [← Complex.ofReal_ratCast, Complex.norm_real, Real.norm_eq_abs] using hb

/-- If `b : ℚ` satisfies `1 < |(b : ℝ)|`, then `n ↦ b ^ n + s` has dominant coefficient `1`. -/
theorem dominantCoeff_pow_add_const {b : ℚ} (s : ℚ) (hb : 1 < |(b : ℝ)|) :
    dominantCoeff (fun n : ℕ ↦ b ^ n + s) (b : ℝ) = 1 := by
  rw [dominantCoeff_def]
  have hb0 : (b : ℝ) ≠ 0 := by
    intro h0
    rw [h0, abs_zero] at hb
    linarith
  have hlim_zero : Tendsto (fun n : ℕ ↦ (s : ℝ) * ((b : ℝ)⁻¹) ^ n) atTop (nhds 0) := by
    have hnorm : ‖(b : ℝ)⁻¹‖ < 1 := by
      rw [Real.norm_eq_abs, abs_inv]
      exact inv_lt_one_of_one_lt₀ hb
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hnorm).const_mul (s : ℝ)
  have hlim : Tendsto (fun n : ℕ ↦ ((b ^ n + s : ℚ) : ℝ) / (b : ℝ) ^ n) atTop (nhds 1) := by
    have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) + (s : ℝ) * ((b : ℝ)⁻¹) ^ n) atTop (nhds (1 + 0)) :=
      tendsto_const_nhds.add hlim_zero
    rw [add_zero] at h1
    refine h1.congr fun n ↦ ?_
    rw [Rat.cast_add, Rat.cast_pow, add_div, div_self (pow_ne_zero n hb0), div_eq_mul_inv, inv_pow]
  exact hlim.limUnder_eq

/-- The Fibonacci sequence `n ↦ (Nat.fib n : ℚ)` has minimal characteristic polynomial
`X ^ 2 - X - 1`. -/
theorem minCharPoly_fib :
    minCharPoly (fun n : ℕ ↦ (Nat.fib n : ℚ)) = X ^ 2 - X - 1 := by
  set u : ℕ → ℚ := fun n ↦ (Nat.fib n : ℚ)
  set P : ℚ[X] := X ^ 2 - X - 1
  have hP_char : (orderTwo (1 : ℚ) (-1)).charPoly = P := by
    rw [charPoly_orderTwo]
    simp only [map_one, one_mul, map_neg, P]
    ring
  have hP_monic : P.Monic := hP_char ▸ (orderTwo (1 : ℚ) (-1)).charPoly_monic
  have hP_deg : P.natDegree = 2 := by
    rw [← hP_char]
    exact natDegree_eq_of_degree_eq_some (orderTwo (1 : ℚ) (-1)).charPoly_degree_eq_order
  have hsol : (orderTwo (1 : ℚ) (-1)).IsSolution u := by
    rw [isSolution_orderTwo_iff]
    intro n
    simp only [u, Nat.fib_add_two]
    push_cast
    ring
  have hP_mem : P ∈ annihilatorIdeal u := by
    rw [← hP_char, charPoly_mem_annihilatorIdeal_iff]
    exact hsol
  have hdet : u 0 * u 2 - u 1 ^ 2 ≠ 0 := by
    norm_num [u, Nat.fib_zero, Nat.fib_one, Nat.fib_two]
  exact minCharPoly_eq_of_natDegree_two hP_monic hP_deg hP_mem hdet

/-- The Fibonacci sequence `n ↦ (Nat.fib n : ℚ)` has the golden ratio `Real.goldenRatio` as its
unique simple dominant root. -/
theorem hasUniqueSimpleDominantRoot_fib :
    HasUniqueSimpleDominantRoot (fun n : ℕ ↦ (Nat.fib n : ℚ)) Real.goldenRatio := by
  rw [hasUniqueSimpleDominantRoot_iff, hasUniqueSimpleDominantRealRoot_iff, minCharPoly_fib]
  have hfactor : ((X ^ 2 - X - 1 : ℚ[X]).map (algebraMap ℚ ℂ)) =
      (X - C (Real.goldenRatio : ℂ)) * (X - C (Real.goldenConj : ℂ)) := by
    have hsum : (Real.goldenRatio : ℂ) + (Real.goldenConj : ℂ) = 1 := by
      exact_mod_cast Real.goldenRatio_add_goldenConj
    have hprod : (Real.goldenRatio : ℂ) * (Real.goldenConj : ℂ) = -1 := by
      exact_mod_cast Real.goldenRatio_mul_goldenConj
    simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one]
    calc
      (X : ℂ[X]) ^ 2 - X - 1
          = X ^ 2 - C ((Real.goldenRatio : ℂ) + (Real.goldenConj : ℂ)) * X +
              C ((Real.goldenRatio : ℂ) * (Real.goldenConj : ℂ)) := by
            rw [hsum, hprod, map_one, one_mul, map_neg, map_one, sub_eq_add_neg]
      _ = (X - C (Real.goldenRatio : ℂ)) * (X - C (Real.goldenConj : ℂ)) := by
            rw [map_add, map_mul]
            ring
  rw [hfactor]
  refine isUniqueSimpleDominantRoot_X_sub_C_mul (X_sub_C_ne_zero (Real.goldenConj : ℂ))
    fun w hw ↦ ?_
  have hw_eq : w = (Real.goldenConj : ℂ) := by
    have := (mem_rootSet_of_ne (X_sub_C_ne_zero (Real.goldenConj : ℂ))).mp hw
    exact sub_eq_zero.mp (by simpa using this)
  rw [hw_eq, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
  have hφ_gt : (1 : ℝ) < Real.goldenRatio := Real.one_lt_goldenRatio
  have hψ_neg : Real.goldenConj < 0 := Real.goldenConj_neg
  have hψ_gt : -1 < Real.goldenConj := by
    have hsum := Real.goldenRatio_add_goldenConj
    have hφ_lt : Real.goldenRatio < 2 := Real.goldenRatio_lt_two
    linarith
  rw [abs_of_neg hψ_neg, abs_of_pos (zero_lt_one.trans hφ_gt)]
  linarith

/-- Non-tautology witness on `ℚ`: the alternating sequence `n ↦ 1 + (-1) ^ n` has roots `1` and
`-1` of equal modulus `1`, so it admits no unique simple dominant root. -/
theorem not_hasUniqueSimpleDominantRoot_one_add_neg_one_pow (α : ℝ) :
    ¬ HasUniqueSimpleDominantRoot (fun n : ℕ ↦ (1 : ℚ) + (-1 : ℚ) ^ n) α := by
  have heq : (fun n : ℕ ↦ (1 : ℚ) + (-1 : ℚ) ^ n) = fun n : ℕ ↦ (-1 : ℚ) ^ n + 1 := by
    ext n
    ring
  rw [heq, hasUniqueSimpleDominantRoot_iff, hasUniqueSimpleDominantRealRoot_iff,
    minCharPoly_pow_add_const (by norm_num : (-1 : ℚ) ≠ 1) (by norm_num : (1 : ℚ) ≠ 0)]
  have hmap : (((X - C (-1 : ℚ)) * (X - 1)).map (algebraMap ℚ ℂ)) = X ^ 2 - 1 := by
    simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_neg,
      Polynomial.map_one, map_neg, map_one]
    ring
  rw [hmap]
  exact not_isUniqueSimpleDominantRoot_X_sq_sub_one (α : ℂ)

end LinearRecurrence
