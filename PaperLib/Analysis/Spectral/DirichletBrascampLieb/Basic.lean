/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Spectral.DirichletBrascampLieb.FirstEigenvalueLimit
public import PaperLib.Analysis.Spectral.DirichletMaxMin.Eigenbasis

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Minkowski Concavity Corollaries, Equality Cases, and Sharpness for Dirichlet Eigenvalues

Unconditional positivity and convex-combination closure for full-dimensional convex bodies,
corollaries of `Spectral.brascampLieb_firstDirichletEigenvalue`, exact equality on homothetic
bodies and 1D intervals, failure of Minkowski concavity for `λ_2`, and sharpness of the exponent
`-1/2` under standard Lean axioms.

## Main declarations

* `Spectral.dirichletVariationalEigenvalue_one_pos_of_isConvexBody`: strict positivity of
  `λ_1(K) = dirichletVariationalEigenvalue (Opens.interior K) 1` on any full-dimensional convex
  body `K ⊆ ℝ^N` (`N ≥ 1`).
* `Spectral.isConvexBody_convexCombination`: closure of `Convex.IsConvexBody` under Minkowski
  convex combinations `t • K + (1 - t) • L` for `t ∈ [0, 1]`.
* `Spectral.brascampLieb_firstDirichletEigenvalue'`,
  `Spectral.brascampLieb_firstDirichletEigenvalue_one_sub`,
  `Spectral.brascampLieb_firstDirichletEigenvalue_midpoint`,
  `Spectral.brascampLieb_firstDirichletEigenvalue_sqrt_midpoint`,
  `Spectral.concave_comp_firstDirichletEigenvalue`: `[NeZero N]`, `(1 - t, t)`, midpoint,
  reciprocal square-root midpoint, and monotone-concave composition corollaries.
* `Spectral.brascampLieb_homothetic_eq`, `Spectral.brascampLieb_interval_eq`: exact
  equality on homothetic convex bodies and one-dimensional compact intervals.
* `Spectral.not_brascampLieb_secondDirichletEigenvalue`,
  `Spectral.not_concave_firstDirichletEigenvalue_rpow`: counterexamples showing failure for
  `λ_2` on 2D rectangles and failure of `λ_1^α` concavity for `α < -1/2` or `α > 0`.

## References

* Trí Minh Lê, Khai-Hoan Nguyen-Dang, *Impossibility of a nontrivial Brunn--Minkowski inequality
  for higher Dirichlet eigenvalue*, arXiv:2607.04418 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace Spectral

open _root_.MeasureTheory Metric Set TauCeti.PDE TopologicalSpace
open scoped Pointwise Real Topology

/-! ### Unconditional Convex-Body Positivity and Minkowski Closure -/

/-- The first variational Dirichlet eigenvalue of the interior of any full-dimensional convex
body `K ⊆ ℝ^N` (`N ≥ 1`) is strictly positive. -/
theorem dirichletVariationalEigenvalue_one_pos_of_isConvexBody
    {N : ℕ} [NeZero N] {K : Set (EuclideanSpace ℝ (Fin N))}
    (hK : Convex.IsConvexBody K) :
    0 < dirichletVariationalEigenvalue (Opens.interior K) 1 := by
  obtain ⟨R, hKR⟩ := hK.isCompact.isBounded.subset_closedBall 0
  obtain ⟨x₀, hx₀⟩ := hK.nonempty_interior
  have hR0 : 0 ≤ R := (norm_nonneg x₀).trans (mem_closedBall_zero_iff.1 (hKR (interior_subset hx₀)))
  have hlt : -(R + 1) < R + 1 := by linarith
  have hslab : ∀ x ∈ (Opens.interior K : Set (EuclideanSpace ℝ (Fin N))),
      x 0 ∈ Set.Ioo (-(R + 1)) (R + 1) := by
    intro x hx
    have hxK : x ∈ K := interior_subset (Opens.mem_interior.1 hx)
    have hnorm : ‖x‖ ≤ R := mem_closedBall_zero_iff.1 (hKR hxK)
    have habs : |x 0| < R + 1 := by
      rw [← Real.norm_eq_abs]
      exact (PiLp.norm_apply_le x 0).trans_lt (hnorm.trans_lt (lt_add_one R))
    exact abs_lt.1 habs
  have hle : (Real.pi / ((R + 1) - -(R + 1))) ^ 2 ≤
      dirichletVariationalEigenvalue (Opens.interior K) 1 := by
    refine le_dirichletVariationalEigenvalue_one ⟨x₀, Opens.mem_interior.2 hx₀⟩ fun u hu ↦ ?_
    rw [dirichletRayleighQuotient_def, le_div_iff₀ (dirichletL2NormSq_pos_iff.2 hu)]
    exact sharp_slab_poincare_w1p0_energy hlt hslab u
  exact lt_of_lt_of_le (by positivity) hle

/-- Full-dimensional convex bodies in `ℝ^N` are closed under Minkowski convex combinations
`t • K + (1 - t) • L` for `t ∈ [0, 1]`. -/
theorem isConvexBody_convexCombination
    {N : ℕ} {K L : Set (EuclideanSpace ℝ (Fin N))}
    (hK : Convex.IsConvexBody K) (hL : Convex.IsConvexBody L)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    Convex.IsConvexBody (t • K + (1 - t) • L) := by
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · rw [zero_smul_set hK.nonempty, sub_zero, one_smul, zero_add]
    exact hL
  · rcases eq_or_lt_of_le ht.2 with rfl | ht1
    · rw [one_smul, sub_self, zero_smul_set hL.nonempty, add_zero]
      exact hK
    · exact (hK.smul ht0.ne').add (hL.smul (sub_pos.2 ht1).ne')

/-! ### Corollaries of Brascamp--Lieb Minkowski Concavity -/

/-- `[NeZero N]` form of `Spectral.brascampLieb_firstDirichletEigenvalue`. -/
theorem brascampLieb_firstDirichletEigenvalue'
    {N : ℕ} [NeZero N]
    {K L : Set (EuclideanSpace ℝ (Fin N))}
    (hK : Convex.IsConvexBody K) (hL : Convex.IsConvexBody L)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    t * (dirichletVariationalEigenvalue (Opens.interior K) 1) ^ (-(1 / 2 : ℝ)) +
      (1 - t) * (dirichletVariationalEigenvalue (Opens.interior L) 1) ^ (-(1 / 2 : ℝ)) ≤
      (dirichletVariationalEigenvalue
        (Opens.interior (t • K + (1 - t) • L)) 1) ^ (-(1 / 2 : ℝ)) :=
  brascampLieb_firstDirichletEigenvalue NeZero.one_le hK hL ht

/-- Swapped-weight `(1 - t) • K + t • L` form of
`Spectral.brascampLieb_firstDirichletEigenvalue`. -/
theorem brascampLieb_firstDirichletEigenvalue_one_sub
    {N : ℕ} (hN : 1 ≤ N)
    {K L : Set (EuclideanSpace ℝ (Fin N))}
    (hK : Convex.IsConvexBody K) (hL : Convex.IsConvexBody L)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (1 - t) * (dirichletVariationalEigenvalue (Opens.interior K) 1) ^ (-(1 / 2 : ℝ)) +
      t * (dirichletVariationalEigenvalue (Opens.interior L) 1) ^ (-(1 / 2 : ℝ)) ≤
      (dirichletVariationalEigenvalue
        (Opens.interior ((1 - t) • K + t • L)) 1) ^ (-(1 / 2 : ℝ)) := by
  have ht' : 1 - t ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.2 ht.2, sub_le_self 1 ht.1⟩
  simpa only [sub_sub_cancel] using brascampLieb_firstDirichletEigenvalue hN hK hL ht'

/-- Midpoint Minkowski concavity of `λ_1(K)^(-1/2)` on full-dimensional convex bodies. -/
theorem brascampLieb_firstDirichletEigenvalue_midpoint
    {N : ℕ} (hN : 1 ≤ N)
    {K L : Set (EuclideanSpace ℝ (Fin N))}
    (hK : Convex.IsConvexBody K) (hL : Convex.IsConvexBody L) :
    (1 / 2 : ℝ) *
      ((dirichletVariationalEigenvalue (Opens.interior K) 1) ^ (-(1 / 2 : ℝ)) +
        (dirichletVariationalEigenvalue (Opens.interior L) 1) ^ (-(1 / 2 : ℝ))) ≤
      (dirichletVariationalEigenvalue
        (Opens.interior ((1 / 2 : ℝ) • K + (1 / 2 : ℝ) • L)) 1) ^ (-(1 / 2 : ℝ)) := by
  have ht : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have h := brascampLieb_firstDirichletEigenvalue hN hK hL ht
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ← mul_add] at h
  exact h

/-- Midpoint Minkowski concavity of `λ_1(K)^(-1/2)` expressed in terms of `Real.sqrt`. -/
theorem brascampLieb_firstDirichletEigenvalue_sqrt_midpoint
    {N : ℕ} (hN : 1 ≤ N)
    {K L : Set (EuclideanSpace ℝ (Fin N))}
    (hK : Convex.IsConvexBody K) (hL : Convex.IsConvexBody L) :
    (Real.sqrt (dirichletVariationalEigenvalue (Opens.interior K) 1))⁻¹ +
      (Real.sqrt (dirichletVariationalEigenvalue (Opens.interior L) 1))⁻¹ ≤
      2 * (Real.sqrt (dirichletVariationalEigenvalue
        (Opens.interior ((1 / 2 : ℝ) • K + (1 / 2 : ℝ) • L)) 1))⁻¹ := by
  have hrpow (x : ℝ) (hx : 0 ≤ x) : x ^ (-(1 / 2 : ℝ)) = (Real.sqrt x)⁻¹ := by
    rw [Real.rpow_neg hx, ← Real.sqrt_eq_rpow]
  have h := brascampLieb_firstDirichletEigenvalue_midpoint hN hK hL
  rw [hrpow _ (dirichletVariationalEigenvalue_nonneg _ 1),
    hrpow _ (dirichletVariationalEigenvalue_nonneg _ 1),
    hrpow _ (dirichletVariationalEigenvalue_nonneg _ 1)] at h
  linarith

/-- Minkowski concavity of any reparameterization `K ↦ f (λ_1(K))` such that `r ↦ f (r^(-2))` is
concave and nondecreasing on `(0, ∞)`. -/
theorem concave_comp_firstDirichletEigenvalue
    {N : ℕ} (hN : 1 ≤ N)
    {f : ℝ → ℝ}
    (hconc : ConcaveOn ℝ (Set.Ioi 0) (fun r ↦ f (r ^ (-2 : ℝ))))
    (hmono : MonotoneOn (fun r ↦ f (r ^ (-2 : ℝ))) (Set.Ioi 0))
    {K L : Set (EuclideanSpace ℝ (Fin N))}
    (hK : Convex.IsConvexBody K) (hL : Convex.IsConvexBody L)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    t * f (dirichletVariationalEigenvalue (Opens.interior K) 1) +
      (1 - t) * f (dirichletVariationalEigenvalue (Opens.interior L) 1) ≤
      f (dirichletVariationalEigenvalue (Opens.interior (t • K + (1 - t) • L)) 1) := by
  have hneN : NeZero N := ⟨by omega⟩
  set lamK := dirichletVariationalEigenvalue (Opens.interior K) 1
  set lamL := dirichletVariationalEigenvalue (Opens.interior L) 1
  set lamM := dirichletVariationalEigenvalue (Opens.interior (t • K + (1 - t) • L)) 1
  have hKpos : 0 < lamK := dirichletVariationalEigenvalue_one_pos_of_isConvexBody hK
  have hLpos : 0 < lamL := dirichletVariationalEigenvalue_one_pos_of_isConvexBody hL
  have hMpos : 0 < lamM :=
    dirichletVariationalEigenvalue_one_pos_of_isConvexBody (isConvexBody_convexCombination hK hL ht)
  set rK := lamK ^ (-(1 / 2 : ℝ))
  set rL := lamL ^ (-(1 / 2 : ℝ))
  set rM := lamM ^ (-(1 / 2 : ℝ))
  have hrK : rK ∈ Set.Ioi 0 := Real.rpow_pos_of_pos hKpos _
  have hrL : rL ∈ Set.Ioi 0 := Real.rpow_pos_of_pos hLpos _
  have hrM : rM ∈ Set.Ioi 0 := Real.rpow_pos_of_pos hMpos _
  have hinv_sq (x : ℝ) (hx : 0 < x) : (x ^ (-(1 / 2 : ℝ))) ^ (-2 : ℝ) = x := by
    rw [← Real.rpow_mul hx.le]
    norm_num
  have hbl : t * rK + (1 - t) * rL ≤ rM := brascampLieb_firstDirichletEigenvalue hN hK hL ht
  have hcomb_mem : t * rK + (1 - t) * rL ∈ Set.Ioi 0 :=
    hconc.1 hrK hrL ht.1 (sub_nonneg.2 ht.2) (add_sub_cancel t 1)
  have h1 := hconc.2 hrK hrL ht.1 (sub_nonneg.2 ht.2) (add_sub_cancel t 1)
  have h2 := hmono hcomb_mem hrM hbl
  have hle := h1.trans h2
  dsimp only [smul_eq_mul] at hle
  rwa [hinv_sq lamK hKpos, hinv_sq lamL hLpos, hinv_sq lamM hMpos] at hle

/-! ### Exact Equality on Homothetic Bodies and 1D Intervals, and Counterexamples -/

private theorem smul_add_smul_eq_of_convex {E : Type*} [AddCommGroup E] [Module ℝ E]
    {K : Set E} (hK : Convex ℝ K) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    t • (a • K) + (1 - t) • (b • K) = (t * a + (1 - t) * b) • K := by
  have ht0 : 0 ≤ t := ht.1
  have h1t : 0 ≤ 1 - t := sub_nonneg.2 ht.2
  have hc : 0 < t * a + (1 - t) * b := by
    by_cases htz : t = 0
    · subst htz; simpa using hb
    · have ht_pos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm htz)
      positivity
  ext z
  simp only [Set.mem_add, Set.mem_smul_set]
  constructor
  · rintro ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, _, ⟨_, ⟨y, hy, rfl⟩, rfl⟩, rfl⟩
    set c := t * a + (1 - t) * b
    refine ⟨(t * a / c) • x + ((1 - t) * b / c) • y,
      hK hx hy (by positivity) (by positivity) (by field_simp [hc.ne']; ring), ?_⟩
    rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hc.ne', mul_div_cancel₀ _ hc.ne',
      smul_smul, smul_smul]
  · rintro ⟨x, hx, rfl⟩
    exact ⟨t • (a • x), ⟨a • x, ⟨x, hx, rfl⟩, rfl⟩,
      (1 - t) • (b • x), ⟨b • x, ⟨x, hx, rfl⟩, rfl⟩, by rw [smul_smul, smul_smul, ← add_smul]⟩

/-- Equality holds in `Spectral.brascampLieb_firstDirichletEigenvalue` for positive homothetic
copies `a • K` and `b • K` of any full-dimensional convex body `K`. -/
theorem brascampLieb_homothetic_eq
    {N : ℕ} (hN : 1 ≤ N)
    {K : Set (EuclideanSpace ℝ (Fin N))} (hK : Convex.IsConvexBody K)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (dirichletVariationalEigenvalue
      (Opens.interior (t • (a • K) + (1 - t) • (b • K))) 1) ^ (-(1 / 2 : ℝ)) =
      t * (dirichletVariationalEigenvalue (Opens.interior (a • K)) 1) ^ (-(1 / 2 : ℝ)) +
        (1 - t) * (dirichletVariationalEigenvalue (Opens.interior (b • K)) 1) ^ (-(1 / 2 : ℝ)) := by
  have hneN : NeZero N := ⟨by omega⟩
  have hlamK : 0 < dirichletVariationalEigenvalue (Opens.interior K) 1 :=
    dirichletVariationalEigenvalue_one_pos_of_isConvexBody hK
  have hscale (r : ℝ) (hr : 0 < r) :
      (dirichletVariationalEigenvalue (Opens.interior (r • K)) 1) ^ (-(1 / 2 : ℝ)) =
        r * (dirichletVariationalEigenvalue (Opens.interior K) 1) ^ (-(1 / 2 : ℝ)) := by
    rw [dirichletVariationalEigenvalue_interior_smul hr K 1,
      Real.mul_rpow (Real.rpow_pos_of_pos hr (-2)).le hlamK.le, ← Real.rpow_mul hr.le]
    norm_num
  have hc : 0 < t * a + (1 - t) * b := by
    by_cases ht0 : t = 0
    · subst ht0; simpa using hb
    · have ht_pos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
      have h1t : 0 ≤ 1 - t := sub_nonneg.2 ht.2
      positivity
  rw [smul_add_smul_eq_of_convex hK.convex ha hb ht, hscale _ hc, hscale a ha, hscale b hb]
  ring

private theorem openBox_eq_boxDomain {d : ℕ} (a b : Fin d → ℝ) :
    openBox a b = boxDomain a b := by
  ext x
  change x ∈ openBox a b ↔ x ∈ boxDomain a b
  rw [mem_openBox_iff, mem_boxDomain]
  simp only [Set.mem_Ioo]

private theorem dirichletVariationalEigenvalue_closedBox_finOne_rpow {a b : Fin 1 → ℝ}
    (hab : a 0 < b 0) (α : ℝ) :
    (dirichletVariationalEigenvalue (Opens.interior (closedBox a b)) 1) ^ α =
      Real.pi ^ (2 * α) * (b 0 - a 0) ^ (-2 * α) := by
  have hab' : ∀ i : Fin 1, a i < b i := Fin.forall_fin_one.2 hab
  rw [opensInterior_closedBox_eq a b, openBox_eq_boxDomain,
    dirichletVariationalEigenvalue_box_one hab', Fin.sum_univ_one]
  have hba : 0 < b 0 - a 0 := sub_pos.2 hab
  have hdiv : 0 < Real.pi / (b 0 - a 0) := div_pos Real.pi_pos hba
  rw [← Real.rpow_two (Real.pi / (b 0 - a 0)), ← Real.rpow_mul hdiv.le,
    div_eq_mul_inv, Real.mul_rpow Real.pi_pos.le (inv_pos.2 hba).le,
    Real.inv_rpow hba.le (2 * α), ← Real.rpow_neg hba.le (2 * α), neg_mul]

/-- Exact equality in `Spectral.brascampLieb_firstDirichletEigenvalue` on one-dimensional
compact intervals `closedBox a₁ b₁` and `closedBox a₂ b₂`. -/
theorem brascampLieb_interval_eq
    {a₁ b₁ a₂ b₂ : Fin 1 → ℝ} (h₁ : a₁ 0 < b₁ 0) (h₂ : a₂ 0 < b₂ 0)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (dirichletVariationalEigenvalue
      (Opens.interior (t • closedBox a₁ b₁ + (1 - t) • closedBox a₂ b₂)) 1) ^ (-(1 / 2 : ℝ)) =
      t * (dirichletVariationalEigenvalue (Opens.interior (closedBox a₁ b₁)) 1) ^ (-(1 / 2 : ℝ)) +
        (1 - t) *
          (dirichletVariationalEigenvalue
            (Opens.interior (closedBox a₂ b₂)) 1) ^ (-(1 / 2 : ℝ)) := by
  have hle₁ : a₁ ≤ b₁ := Fin.forall_fin_one.2 h₁.le
  have hle₂ : a₂ ≤ b₂ := Fin.forall_fin_one.2 h₂.le
  have h1t : 0 ≤ 1 - t := sub_nonneg.2 ht.2
  rw [smul_closedBox_of_nonneg ht.1 hle₁, smul_closedBox_of_nonneg h1t hle₂,
    closedBox_add_closedBox (smul_le_smul_of_nonneg_left hle₁ ht.1)
      (smul_le_smul_of_nonneg_left hle₂ h1t)]
  have hcomb : (t • a₁ + (1 - t) • a₂) 0 < (t • b₁ + (1 - t) • b₂) 0 := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    by_cases ht0 : t = 0
    · subst ht0; simpa using h₂
    · have ht_pos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
      exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left h₁ ht_pos)
        (mul_le_mul_of_nonneg_left h₂.le h1t)
  rw [dirichletVariationalEigenvalue_closedBox_finOne_rpow hcomb,
    dirichletVariationalEigenvalue_closedBox_finOne_rpow h₁,
    dirichletVariationalEigenvalue_closedBox_finOne_rpow h₂]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  norm_num
  ring

private theorem openBoxDirichletEigenvalue_rect_apply {b : ℝ} (hb : 0 < b) (m : Fin 2 → ℕ) :
    openBoxDirichletEigenvalue ![0, 0] ![1, b] m =
      (((m 0 + 1 : ℕ) : ℝ) ^ 2 + ((m 1 + 1 : ℕ) : ℝ) ^ 2 / b ^ 2) * Real.pi ^ 2 := by
  rw [openBoxDirichletEigenvalue_def, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero, div_one]
  field_simp [hb.ne']

private theorem dirichletVariationalEigenvalue_rect_two {b : ℝ} (hb : 0 < b) :
    dirichletVariationalEigenvalue (Opens.interior (closedBox ![0, 0] ![1, b])) 2 =
      min (4 + 1 / b ^ 2) (1 + 4 / b ^ 2) * Real.pi ^ 2 := by
  have hab : ∀ i : Fin 2, (![0, 0] : Fin 2 → ℝ) i < (![1, b] : Fin 2 → ℝ) i := fun i ↦ by
    fin_cases i <;> simp [hb]
  rw [opensInterior_closedBox_eq ![0, 0] ![1, b]]
  refine le_antisymm ?_ ?_
  · have hb2 : 0 ≤ 1 / b ^ 2 := div_nonneg zero_le_one (sq_nonneg b)
    have hle1 : dirichletVariationalEigenvalue (openBox ![0, 0] ![1, b]) (1 + 1) ≤
        (4 + 1 / b ^ 2) * Real.pi ^ 2 := by
      refine dirichletVariationalEigenvalue_openBox_le_of_finset hab
        (by decide : 1 + 1 ≤ ({![0, 0], ![1, 0]} : Finset (Fin 2 → ℕ)).card) fun m hm ↦ ?_
      rw [openBoxDirichletEigenvalue_rect_apply hb m]
      rcases Finset.mem_insert.1 hm with rfl | hm'
      · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Nat.zero_add, Nat.cast_one, one_pow]
        nlinarith [sq_nonneg Real.pi]
      · rw [Finset.mem_singleton.1 hm']
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Nat.zero_add, Nat.cast_one, one_pow]
        norm_num
    have hle2 : dirichletVariationalEigenvalue (openBox ![0, 0] ![1, b]) (1 + 1) ≤
        (1 + 4 / b ^ 2) * Real.pi ^ 2 := by
      refine dirichletVariationalEigenvalue_openBox_le_of_finset hab
        (by decide : 1 + 1 ≤ ({![0, 0], ![0, 1]} : Finset (Fin 2 → ℕ)).card) fun m hm ↦ ?_
      rw [openBoxDirichletEigenvalue_rect_apply hb m]
      rcases Finset.mem_insert.1 hm with rfl | hm'
      · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Nat.zero_add, Nat.cast_one, one_pow]
        have h14 : 1 / b ^ 2 ≤ 4 / b ^ 2 := div_le_div_of_nonneg_right (by norm_num) (sq_nonneg b)
        nlinarith [sq_nonneg Real.pi]
      · rw [Finset.mem_singleton.1 hm']
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Nat.zero_add, Nat.cast_one, one_pow]
        norm_num
    rw [min_mul_of_nonneg _ _ (sq_nonneg Real.pi)]
    exact le_min hle1 hle2
  · refine le_dirichletVariationalEigenvalue_openBox_of_finset hab
      (by decide : ({![0, 0]} : Finset (Fin 2 → ℕ)).card ≤ 1) fun m hm ↦ ?_
    rw [openBoxDirichletEigenvalue_rect_apply hb m]
    have hne : m ≠ ![0, 0] := Finset.notMem_singleton.1 hm
    have hpos_m : 1 ≤ m 0 ∨ 1 ≤ m 1 := by
      by_contra hnot
      push Not at hnot
      have h0 : m 0 = 0 := by omega
      have h1 : m 1 = 0 := by omega
      exact hne (funext fun i ↦ by fin_cases i <;> simp [h0, h1])
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg Real.pi)
    rcases hpos_m with hm0 | hm1
    · refine (min_le_left _ _).trans (add_le_add ?_ ?_)
      · have h0 : (2 : ℝ) ≤ ((m 0 + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ hm0
        nlinarith
      · have h1 : (1 : ℝ) ≤ ((m 1 + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos (m 1)
        exact div_le_div_of_nonneg_right (by nlinarith) (sq_nonneg b)
    · refine (min_le_right _ _).trans (add_le_add ?_ ?_)
      · have h0 : (1 : ℝ) ≤ ((m 0 + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos (m 0)
        nlinarith
      · have h1 : (2 : ℝ) ≤ ((m 1 + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ hm1
        exact div_le_div_of_nonneg_right (by nlinarith) (sq_nonneg b)

private theorem rpow_neg_half_mul_pi_sq {c : ℝ} (hc : 0 < c) :
    (c * Real.pi ^ 2) ^ (-(1 / 2 : ℝ)) = (Real.sqrt c)⁻¹ / Real.pi := by
  have hprod : 0 < c * Real.pi ^ 2 := mul_pos hc (sq_pos_of_pos Real.pi_pos)
  rw [Real.rpow_neg hprod.le, ← Real.sqrt_eq_rpow,
    Real.sqrt_mul hc.le, Real.sqrt_sq Real.pi_pos.le, mul_inv, div_eq_mul_inv]

/-- Brascamp--Lieb Minkowski concavity fails for the second Dirichlet eigenvalue `λ_2`, witnessed
by the rectangles `K = [0, 1] × [0, 1/2]` and `L = [0, 1] × [0, 3/2]` in `ℝ^2`. -/
theorem not_brascampLieb_secondDirichletEigenvalue :
    let K : Set (EuclideanSpace ℝ (Fin 2)) := closedBox ![0, 0] ![1, 1 / 2]
    let L : Set (EuclideanSpace ℝ (Fin 2)) := closedBox ![0, 0] ![1, 3 / 2]
    Convex.IsConvexBody K ∧ Convex.IsConvexBody L ∧
      (dirichletVariationalEigenvalue
        (Opens.interior ((1 / 2 : ℝ) • K + (1 / 2 : ℝ) • L)) 2) ^ (-(1 / 2 : ℝ)) <
        (1 / 2 : ℝ) *
          (dirichletVariationalEigenvalue (Opens.interior K) 2) ^ (-(1 / 2 : ℝ)) +
          (1 / 2 : ℝ) *
            (dirichletVariationalEigenvalue (Opens.interior L) 2) ^ (-(1 / 2 : ℝ)) := by
  intro K L
  have haK : ∀ i : Fin 2, (![0, 0] : Fin 2 → ℝ) i < (![1, 1 / 2] : Fin 2 → ℝ) i := fun i ↦ by
    fin_cases i <;> norm_num
  have haL : ∀ i : Fin 2, (![0, 0] : Fin 2 → ℝ) i < (![1, 3 / 2] : Fin 2 → ℝ) i := fun i ↦ by
    fin_cases i <;> norm_num
  refine ⟨isConvexBody_closedBox haK, isConvexBody_closedBox haL, ?_⟩
  have hmid : (1 / 2 : ℝ) • K + (1 / 2 : ℝ) • L = closedBox ![0, 0] ![1, 1] := by
    dsimp only [K, L]
    rw [smul_closedBox_of_nonneg (by norm_num) fun i ↦ (haK i).le,
      smul_closedBox_of_nonneg (by norm_num) fun i ↦ (haL i).le,
      closedBox_add_closedBox
        (smul_le_smul_of_nonneg_left (fun i ↦ (haK i).le) (by norm_num))
        (smul_le_smul_of_nonneg_left (fun i ↦ (haL i).le) (by norm_num))]
    congr 1 <;> ext i <;> fin_cases i <;> norm_num
  have hlamK : dirichletVariationalEigenvalue (Opens.interior K) 2 = 8 * Real.pi ^ 2 := by
    dsimp only [K]
    rw [dirichletVariationalEigenvalue_rect_two (by norm_num)]
    norm_num
  have hlamL : dirichletVariationalEigenvalue (Opens.interior L) 2 = (25 / 9) * Real.pi ^ 2 := by
    dsimp only [L]
    rw [dirichletVariationalEigenvalue_rect_two (by norm_num)]
    norm_num
  have hlamM : dirichletVariationalEigenvalue
      (Opens.interior ((1 / 2 : ℝ) • K + (1 / 2 : ℝ) • L)) 2 = 5 * Real.pi ^ 2 := by
    rw [hmid, dirichletVariationalEigenvalue_rect_two (by norm_num)]
    norm_num
  rw [hlamM, hlamK, hlamL, rpow_neg_half_mul_pi_sq (by norm_num),
    rpow_neg_half_mul_pi_sq (by norm_num), rpow_neg_half_mul_pi_sq (by norm_num)]
  have hsqrt25_9 : Real.sqrt (25 / 9) = 5 / 3 := by
    rw [show (25 / 9 : ℝ) = (5 / 3) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hlt5 : (Real.sqrt 5)⁻¹ < 9 / 20 := by
    have hsq : (20 : ℝ) ^ 2 < (9 * Real.sqrt 5) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    have hlt : (20 : ℝ) < 9 * Real.sqrt 5 := lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq
    rw [inv_lt_comm₀ (Real.sqrt_pos.2 (by norm_num)) (by norm_num)]
    linarith
  have hgt8 : 7 / 20 < (Real.sqrt 8)⁻¹ := by
    have hsq : (7 * Real.sqrt 8) ^ 2 < (20 : ℝ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    have hlt : 7 * Real.sqrt 8 < (20 : ℝ) := lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq
    rw [lt_inv_comm₀ (by norm_num) (Real.sqrt_pos.2 (by norm_num))]
    linarith
  rw [hsqrt25_9]
  have hnum : (Real.sqrt 5)⁻¹ < (1 / 2 : ℝ) * (Real.sqrt 8)⁻¹ + (1 / 2 : ℝ) * (5 / 3)⁻¹ := by
    linarith
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
  exact div_lt_div_of_pos_right hnum Real.pi_pos

/-- Sharpness of the exponent `-1/2` in Brascamp--Lieb Minkowski concavity: for every `α < -1/2`
and every `α > 0`, `K ↦ λ_1(K)^α` fails to be Minkowski concave on 1D compact intervals. -/
theorem not_concave_firstDirichletEigenvalue_rpow
    {α : ℝ} (hα : α < -(1 / 2 : ℝ) ∨ 0 < α) :
    ∃ K L : Set (EuclideanSpace ℝ (Fin 1)),
      Convex.IsConvexBody K ∧ Convex.IsConvexBody L ∧
        (dirichletVariationalEigenvalue
          (Opens.interior ((1 / 2 : ℝ) • K + (1 / 2 : ℝ) • L)) 1) ^ α <
          (1 / 2 : ℝ) *
            (dirichletVariationalEigenvalue (Opens.interior K) 1) ^ α +
            (1 / 2 : ℝ) *
              (dirichletVariationalEigenvalue (Opens.interior L) 1) ^ α := by
  let a₀ : Fin 1 → ℝ := fun _ ↦ 0
  let b₁ : Fin 1 → ℝ := fun _ ↦ 1
  let b₂ : Fin 1 → ℝ := fun _ ↦ 2
  let b₃ : Fin 1 → ℝ := fun _ ↦ 3 / 2
  have ha₁ : ∀ i : Fin 1, a₀ i < b₁ i := fun _ ↦ zero_lt_one
  have ha₂ : ∀ i : Fin 1, a₀ i < b₂ i := fun _ ↦ zero_lt_two
  refine ⟨closedBox a₀ b₁, closedBox a₀ b₂,
    isConvexBody_closedBox ha₁, isConvexBody_closedBox ha₂, ?_⟩
  have hmid : (1 / 2 : ℝ) • closedBox a₀ b₁ + (1 / 2 : ℝ) • closedBox a₀ b₂ =
      closedBox a₀ b₃ := by
    rw [smul_closedBox_of_nonneg (by norm_num) fun i ↦ (ha₁ i).le,
      smul_closedBox_of_nonneg (by norm_num) fun i ↦ (ha₂ i).le,
      closedBox_add_closedBox
        (smul_le_smul_of_nonneg_left (fun i ↦ (ha₁ i).le) (by norm_num))
        (smul_le_smul_of_nonneg_left (fun i ↦ (ha₂ i).le) (by norm_num))]
    congr 1 <;> ext i <;> simp [a₀, b₁, b₂, b₃]
    norm_num
  have ha₃ : a₀ 0 < b₃ 0 := by simp [a₀, b₃]
  rw [hmid,
    dirichletVariationalEigenvalue_closedBox_finOne_rpow (ha₁ 0) α,
    dirichletVariationalEigenvalue_closedBox_finOne_rpow (ha₂ 0) α,
    dirichletVariationalEigenvalue_closedBox_finOne_rpow ha₃ α]
  dsimp only [a₀, b₁, b₂, b₃]
  simp only [sub_zero]
  set p := -2 * α
  have hp : 0 < p * (p - 1) := by
    rcases hα with h | h <;> nlinarith
  have hcont : ContinuousOn (fun x : ℝ ↦ x ^ p) (Set.Ioi 0) :=
    continuousOn_id.rpow_const fun _ hx ↦ Or.inl (ne_of_gt hx)
  have hderiv2 : ∀ x ∈ interior (Set.Ioi (0 : ℝ)), 0 < (deriv^[2] (fun y : ℝ ↦ y ^ p)) x := by
    intro x hx
    have hxpos : 0 < x := interior_subset hx
    rw [Real.iter_deriv_rpow_const p x 2]
    have heval : (descPochhammer ℝ 2).eval p = p * (p - 1) := by
      simp only [descPochhammer_succ_right, descPochhammer_zero, one_mul,
        Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_sub, Polynomial.eval_one,
        Nat.cast_zero, sub_zero, Nat.cast_one]
    rw [heval]
    exact mul_pos hp (Real.rpow_pos_of_pos hxpos _)
  have hsc : StrictConvexOn ℝ (Set.Ioi 0) (fun x : ℝ ↦ x ^ p) :=
    strictConvexOn_of_deriv2_pos (convex_Ioi 0) hcont hderiv2
  have hlt := hsc.2 (by norm_num : (1 : ℝ) ∈ Set.Ioi 0) (by norm_num : (2 : ℝ) ∈ Set.Ioi 0)
    (by norm_num) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hlt
  rw [show (1 / 2 : ℝ) * 1 + (1 / 2 : ℝ) * 2 = 3 / 2 by norm_num] at hlt
  have hpi : 0 < Real.pi ^ (2 * α) := Real.rpow_pos_of_pos Real.pi_pos _
  have hmul := mul_lt_mul_of_pos_left hlt hpi
  linarith

end Spectral

end
