module

public import PaperLib.Analysis.Approximation.Jackson.Basic
public import PaperLib.NumericalAnalysis.Approximation.Lagrange
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Favard's Periodic Inequality and the Algebraic Favard–Jackson Theorem

This module proves Favard's sharp periodic uniform approximation inequality on `AddCircle` with
exact constant `π / (2 * (d + 1))` at period `2 * π` (and `T / (4 * (d + 1))` for arbitrary period
`T > 0`) by interpolating the Bernoulli sawtooth `(π - θ) / 2` at the equidistant grid
`r * π / (d + 1)` via odd trigonometric sine polynomials, and deduces both the single-derivative
Favard bound and the explicit higher-derivative algebraic Favard–Jackson theorem on `[-1, 1]`.

## Main declarations

* `AddCircle.exists_mem_trigPolySubspace_sub_le_favard`,
  `AddCircle.bestTrigError_liftPeriodic_le_favard`: periodic Favard inequality with exact constant
  `π / (2 * (d + 1))` on `AddCircle (2 * Real.pi)` and `T / (4 * (d + 1))` on `AddCircle T`.
* `Polynomial.favardFallingProd`, `Polynomial.favardFallingProd_def`,
  `Polynomial.favardFallingProd_zero`, `Polynomial.favardFallingProd_one`,
  `Polynomial.favardFallingProd_succ`, `Polynomial.favardFallingProd_succ_succ`,
  `Polynomial.favardFallingProd_pos`: the falling product `(d + 1) * d * ⋯ * (d + 2 - k)` governing
  iterated polynomial integration in the algebraic Favard–Jackson bound.
* `Polynomial.bestUniformError_le_favard`: single-derivative algebraic Favard inequality
  `E_d(f; [-1, 1]) ≤ π / (2 * (d + 1)) * M` for `f ∈ C^1([-1, 1])`.
* `Polynomial.bestUniformError_le_iteratedDeriv_favard`,
  `Polynomial.exists_degreeLE_sup_sub_le_iteratedDeriv_favard`: higher-derivative algebraic
  Favard–Jackson bound `E_d(f; [-1, 1]) ≤ (π / 2) ^ k / favardFallingProd d k * M` for `k ≤ d + 1`
  and `f ∈ C^k([-1, 1])`, together with polynomial attainment.
* `Polynomial.bestUniformError_Icc_X_le_favard_zero`: non-degenerate benchmark witness at `d = 0`
  for `f(x) = x` (`1 = E_0(x; [-1, 1]) ≤ π / 2`).

## References

* Jerry Liu, Jessica Grogan, Owen Dugan, Ashish Rao, Simran Arora, et al., *Towards Learning
  High-Precision Least Squares Algorithms with Sequence Models*, arXiv:2503.12295 (2025) (source
  licensed under CC BY 4.0).
-/

public section
noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped Finset Polynomial Real

namespace AddCircle

private def favardNode (d r : ℕ) : ℝ := (r : ℝ) * Real.pi / ((d + 1 : ℕ) : ℝ)

private lemma favardNode_zero (d : ℕ) : favardNode d 0 = 0 := by simp [favardNode]

private lemma favardNode_top (d : ℕ) : favardNode d (d + 1) = Real.pi := by
  have hN : ((d + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero d)
  rw [favardNode, mul_div_cancel_left₀ _ hN]

private lemma favardNode_strictMono (d : ℕ) : StrictMono (favardNode d) := fun r s hrs ↦ by
  have hN : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos d)
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hrs) Real.pi_pos) hN

private lemma favardNode_mem_Ioo {d r : ℕ} (hr1 : 1 ≤ r) (hrd : r ≤ d) :
    favardNode d r ∈ Set.Ioo 0 Real.pi := by
  rw [← favardNode_zero d, ← favardNode_top d]
  exact ⟨favardNode_strictMono d (by omega), favardNode_strictMono d (by omega)⟩

private lemma intervalIntegral_sum_range (n : ℕ) {f : ℕ → ℝ → ℝ} {a b : ℝ}
    (hf : ∀ k ∈ Finset.range n, IntervalIntegrable (f k) volume a b) :
    (∫ x in a..b, ∑ k ∈ Finset.range n, f k x) =
      ∑ k ∈ Finset.range n, ∫ x in a..b, f k x := by
  induction n with
  | zero => simp
  | succ m ih =>
    simp_rw [Finset.sum_range_succ]
    have hsum_int : IntervalIntegrable (fun x ↦ ∑ k ∈ Finset.range m, f k x) volume a b := by
      clear ih
      induction m with
      | zero => simp
      | succ j ihj =>
        simp_rw [Finset.sum_range_succ]
        exact (ihj fun k hk ↦ hf k (Finset.mem_range.mpr (by have := Finset.mem_range.mp hk; omega))
          ).add (hf j (Finset.mem_range.mpr (by omega)))
    rw [intervalIntegral.integral_add hsum_int (hf m (Finset.mem_range.mpr (Nat.lt_succ_self m))),
      ih fun k hk ↦ hf k (Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hk)))]

private lemma exists_sum_smul_chebyshev_U (d : ℕ) {P : ℝ[X]} (hP : P.degree < (d : WithBot ℕ)) :
    ∃ b : ℕ → ℝ, P = ∑ m ∈ Finset.range d, b m • Polynomial.Chebyshev.U ℝ (m : ℤ) := by
  induction d generalizing P with
  | zero =>
    refine ⟨fun _ ↦ 0, ?_⟩
    rw [Finset.range_zero, Finset.sum_empty]
    have h := (Polynomial.degree_lt_iff_coeff_zero P 0).mp hP
    ext n
    simpa using h n (Nat.zero_le n)
  | succ d ih =>
    set U_d : ℝ[X] := Polynomial.Chebyshev.U ℝ (d : ℤ)
    have hdegU : U_d.natDegree = d := Polynomial.Chebyshev.natDegree_U_natCast ℝ d
    have hU_ne : U_d ≠ 0 := by
      intro h0
      have := Polynomial.Chebyshev.degree_U_natCast ℝ d
      simp [U_d, h0] at this
    have hlc_ne : U_d.coeff d ≠ 0 := by
      rw [← hdegU]; exact Polynomial.leadingCoeff_ne_zero.mpr hU_ne
    set c : ℝ := P.coeff d / U_d.coeff d
    set P' : ℝ[X] := P - c • U_d
    have hP'_lt : P'.degree < (d : WithBot ℕ) := by
      rw [Polynomial.degree_lt_iff_coeff_zero]
      intro m hm
      rcases eq_or_lt_of_le hm with rfl | hgt
      · simp [P', c, div_mul_cancel₀ _ hlc_ne]
      · have hPm : P.coeff m = 0 := ((Polynomial.degree_lt_iff_coeff_zero P (d + 1)).mp hP) m
          (by omega)
        have hUm : U_d.coeff m = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        simp [P', hPm, hUm]
    obtain ⟨b', hb'⟩ := ih hP'_lt
    refine ⟨fun m ↦ if m = d then c else b' m, ?_⟩
    rw [Finset.sum_range_succ]
    simp only [↓reduceIte]
    have hsum_eq : ∑ x ∈ Finset.range d,
        (if x = d then c else b' x) • Polynomial.Chebyshev.U ℝ (x : ℤ) =
        ∑ x ∈ Finset.range d, b' x • Polynomial.Chebyshev.U ℝ (x : ℤ) :=
      Finset.sum_congr rfl fun m hm ↦ by simp [(Finset.mem_range.mp hm).ne]
    rw [hsum_eq, ← hb']
    simp [P', U_d]

private def favardRemainder (d : ℕ) (b : ℕ → ℝ) (θ : ℝ) : ℝ :=
  (Real.pi - θ) / 2 - ∑ m ∈ Finset.range d, b m * Real.sin (((m + 1 : ℕ) : ℝ) * θ)

private lemma continuous_favardRemainder (d : ℕ) (b : ℕ → ℝ) :
    Continuous (favardRemainder d b) :=
  ((continuous_const.sub continuous_id).div_const 2).sub
    (continuous_finsetSum _ fun _ _ ↦
      continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id)))

private lemma hasDerivAt_favardRemainder (d : ℕ) (b : ℕ → ℝ) (θ : ℝ) :
    HasDerivAt (favardRemainder d b)
      (-1 / 2 - ∑ m ∈ Finset.range d,
        b m * (((m + 1 : ℕ) : ℝ) * Real.cos (((m + 1 : ℕ) : ℝ) * θ))) θ := by
  unfold favardRemainder
  have h1 : HasDerivAt (fun t : ℝ ↦ (Real.pi - t) / 2) (-1 / 2) θ := by
    simpa [sub_div] using ((hasDerivAt_const θ Real.pi).sub (hasDerivAt_id θ)).div_const 2
  have h2 : HasDerivAt
      (fun t : ℝ ↦ ∑ m ∈ Finset.range d, b m * Real.sin (((m + 1 : ℕ) : ℝ) * t))
      (∑ m ∈ Finset.range d,
        b m * (((m + 1 : ℕ) : ℝ) * Real.cos (((m + 1 : ℕ) : ℝ) * θ))) θ :=
    HasDerivAt.fun_sum fun m _ ↦ by
      have hm := (Real.hasDerivAt_sin (((m + 1 : ℕ) : ℝ) * θ)).comp θ
        ((hasDerivAt_id θ).const_mul ((m + 1 : ℕ) : ℝ))
      simpa [mul_comm, mul_left_comm, mul_assoc] using hm.const_mul (b m)
  exact h1.sub h2

private lemma exists_favardSineCoeff (d : ℕ) :
    ∃ b : ℕ → ℝ, favardRemainder d b 0 = Real.pi / 2 ∧
      ∀ r : ℕ, 1 ≤ r → r ≤ d + 1 → favardRemainder d b (favardNode d r) = 0 := by
  let x : Fin d → ℝ := fun i ↦ Real.cos (favardNode d (i.val + 1))
  let y : Fin d → ℝ := fun i ↦
    ((Real.pi - favardNode d (i.val + 1)) / 2) / Real.sin (favardNode d (i.val + 1))
  have hx_inj : Set.InjOn x ↑(Finset.univ : Finset (Fin d)) := by
    intro i _ j _ hij
    have hi_mem : favardNode d (i.val + 1) ∈ Set.Icc 0 Real.pi :=
      Ioo_subset_Icc_self (favardNode_mem_Ioo (d := d) (by omega) (by omega))
    have hj_mem : favardNode d (j.val + 1) ∈ Set.Icc 0 Real.pi :=
      Ioo_subset_Icc_self (favardNode_mem_Ioo (d := d) (by omega) (by omega))
    have heq := Real.strictAntiOn_cos.injOn hi_mem hj_mem hij
    exact Fin.ext (Nat.succ_injective ((favardNode_strictMono d).injective heq))
  let P₀ : ℝ[X] := Lagrange.interpolate Finset.univ x y
  have hP₀_deg : P₀.degree < (d : WithBot ℕ) := by
    have hcard : #(Finset.univ : Finset (Fin d)) = d := by simp
    exact (Nat.cast_inj (R := WithBot ℕ)).mpr hcard ▸ Lagrange.degree_interpolate_lt y hx_inj
  obtain ⟨b, hb⟩ := exists_sum_smul_chebyshev_U d hP₀_deg
  have hsin_eq : ∀ θ : ℝ,
      (∑ m ∈ Finset.range d, b m * Real.sin (((m + 1 : ℕ) : ℝ) * θ)) =
        P₀.eval (Real.cos θ) * Real.sin θ := fun θ ↦ by
    rw [hb, Polynomial.eval_finsetSum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Polynomial.eval_smul, smul_eq_mul, mul_assoc, Polynomial.Chebyshev.U_real_cos]
    push_cast; rfl
  refine ⟨b, ?_, fun r hr1 hrd ↦ ?_⟩
  · simp [favardRemainder]
  · rcases eq_or_lt_of_le hrd with rfl | hr_lt
    · rw [favardRemainder, favardNode_top, sub_self, zero_div, hsin_eq, Real.sin_pi, mul_zero,
        sub_zero]
    · let idx : Fin d := ⟨r - 1, by omega⟩
      have hidx : idx.val + 1 = r := by dsimp [idx]; omega
      have hsin_pos : 0 < Real.sin (favardNode d r) := by
        have hmem := favardNode_mem_Ioo (d := d) hr1 (by omega)
        exact Real.sin_pos_of_pos_of_lt_pi hmem.1 hmem.2
      have heval : P₀.eval (Real.cos (favardNode d r)) =
          ((Real.pi - favardNode d r) / 2) / Real.sin (favardNode d r) := by
        have h1 := Lagrange.eval_interpolate_at_node y hx_inj (Finset.mem_univ idx)
        simpa [P₀, x, y, hidx] using h1
      rw [favardRemainder, hsin_eq, heval, div_mul_cancel₀ _ hsin_pos.ne', sub_self]

private lemma favardRemainder_zeros_and_deriv_ne (d : ℕ) (b : ℕ → ℝ)
    (h0 : favardRemainder d b 0 = Real.pi / 2)
    (hroots : ∀ r : ℕ, 1 ≤ r → r ≤ d + 1 → favardRemainder d b (favardNode d r) = 0) :
    (∀ r ≤ d, ∀ θ ∈ Set.Ioo (favardNode d r) (favardNode d (r + 1)),
        favardRemainder d b θ ≠ 0) ∧
      (∀ s : ℕ, 1 ≤ s → s ≤ d → deriv (favardRemainder d b) (favardNode d s) ≠ 0) := by
  set φ := favardRemainder d b
  have hcont : Continuous φ := continuous_favardRemainder d b
  have hdiff : Differentiable ℝ φ := fun θ ↦ (hasDerivAt_favardRemainder d b θ).differentiableAt
  let Q : ℝ[X] := Polynomial.C (-1 / 2 : ℝ) -
    ∑ m ∈ Finset.range d,
      (b m * ((m + 1 : ℕ) : ℝ)) • Polynomial.Chebyshev.T ℝ ((m + 1 : ℕ) : ℤ)
  have hQ_deg : Q.natDegree ≤ d := by
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) ?_)
    refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun m hm ↦ ?_)
    refine (Polynomial.natDegree_smul_le _ _).trans ?_
    rw [Polynomial.Chebyshev.natDegree_T, Int.natAbs_natCast]
    exact Finset.mem_range.mp hm
  have hderiv_eq : ∀ θ : ℝ, deriv φ θ = Q.eval (Real.cos θ) := fun θ ↦ by
    rw [(hasDerivAt_favardRemainder d b θ).deriv]
    simp only [Q, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_finsetSum,
      Polynomial.eval_smul, smul_eq_mul, Polynomial.Chebyshev.T_real_cos, Int.cast_natCast,
      mul_assoc]
  have hQ_ne : Q ≠ 0 := by
    intro hQ0
    obtain ⟨c, _, hc⟩ := exists_deriv_eq_slope φ Real.pi_pos hcont.continuousOn
      hdiff.differentiableOn
    have hpi : φ Real.pi = 0 := by simpa [favardNode_top] using hroots (d + 1) (by omega) le_rfl
    rw [hderiv_eq c, hQ0, Polynomial.eval_zero, hpi, h0] at hc
    have hpi_pos := Real.pi_pos
    have hpi_ne : Real.pi ≠ 0 := hpi_pos.ne'
    field_simp [hpi_ne] at hc
    linarith
  have hrolle : ∀ j : Fin d, ∃ ξ ∈ Set.Ioo (favardNode d (j.val + 1)) (favardNode d (j.val + 2)),
      deriv φ ξ = 0 := fun j ↦
    exists_deriv_eq_zero (favardNode_strictMono d (by omega)) hcont.continuousOn
      ((hroots (j.val + 1) (by omega) (by omega)).trans (hroots (j.val +
          2) (by omega) (by omega)).symm)
  choose ξ hξ_mem hξ_zero using hrolle
  have hξ_Icc : ∀ j : Fin d, ξ j ∈ Set.Icc 0 Real.pi := fun j ↦ by
    have hlo : 0 ≤ favardNode d (j.val + 1) := by
      rw [← favardNode_zero d]; exact (favardNode_strictMono d).monotone (by omega)
    have hhi : favardNode d (j.val + 2) ≤ Real.pi := by
      rw [← favardNode_top d]; exact (favardNode_strictMono d).monotone (by omega)
    exact ⟨hlo.trans (hξ_mem j).1.le, (hξ_mem j).2.le.trans hhi⟩
  have hξ_strict : StrictMono ξ := fun i j hij ↦
    lt_of_lt_of_le (hξ_mem i).2
      (((favardNode_strictMono d).monotone (by omega : i.val + 2 ≤
          j.val + 1)).trans (hξ_mem j).1.le)
  have hcos_inj : Function.Injective (fun j : Fin d ↦ Real.cos (ξ j)) := fun i j hij ↦
    hξ_strict.injective (Real.strictAntiOn_cos.injOn (hξ_Icc i) (hξ_Icc j) hij)
  have hderiv_zero_iff : ∀ θ ∈ Set.Icc 0 Real.pi, deriv φ θ = 0 → ∃ j : Fin d, θ = ξ j := by
    intro θ hθ hd0
    let S : Finset ℝ := Finset.image (fun j : Fin d ↦ Real.cos (ξ j)) Finset.univ
    have hS_card : S.card = d := by
      rw [Finset.card_image_of_injective _ hcos_inj, Finset.card_univ, Fintype.card_fin]
    have hcos_mem : Real.cos θ ∈ S := by
      by_contra hnot
      let S' : Finset ℝ := insert (Real.cos θ) S
      have hsub : S'.val ⊆ Q.roots := by
        intro z hz
        rw [Polynomial.mem_roots hQ_ne, Polynomial.IsRoot.def]
        rcases Finset.mem_insert.mp (Finset.mem_def.mpr hz) with rfl | hzS
        · rwa [← hderiv_eq θ]
        · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hzS
          rw [← hderiv_eq (ξ j)]; exact hξ_zero j
      have hle := Polynomial.card_le_degree_of_subset_roots hsub
      rw [Finset.card_insert_of_notMem hnot, hS_card] at hle
      omega
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hcos_mem
    exact ⟨j, Real.strictAntiOn_cos.injOn hθ (hξ_Icc j) hj.symm⟩
  refine ⟨fun r hrd θ hθ hφ0 ↦ ?_, fun s hs1 hsd hd0 ↦ ?_⟩
  · have hlo : 0 ≤ favardNode d r := by
      rw [← favardNode_zero d]; exact (favardNode_strictMono d).monotone (Nat.zero_le r)
    have hhi : favardNode d (r + 1) ≤ Real.pi := by
      rw [← favardNode_top d]; exact (favardNode_strictMono d).monotone (by omega)
    rcases eq_or_ne r 0 with rfl | hr0
    · obtain ⟨η, hη, hdη⟩ := exists_deriv_eq_zero hθ.2 hcont.continuousOn
        (hφ0.trans (hroots 1 le_rfl (by omega)).symm)
      obtain ⟨j, rfl⟩ := hderiv_zero_iff η ⟨hlo.trans (hθ.1.trans hη.1).le, hη.2.le.trans hhi⟩ hdη
      have : favardNode d 1 ≤ favardNode d (j.val + 1) :=
        (favardNode_strictMono d).monotone (by omega)
      linarith [(hξ_mem j).1, hη.2]
    · let j₀ : Fin d := ⟨r - 1, by omega⟩
      obtain ⟨η₁, hη₁, hdη₁⟩ := exists_deriv_eq_zero hθ.1 hcont.continuousOn
        ((hroots r (by omega) (by omega)).trans hφ0.symm)
      obtain ⟨η₂, hη₂, hdη₂⟩ := exists_deriv_eq_zero hθ.2 hcont.continuousOn
        (hφ0.trans (hroots (r + 1) (by omega) (by omega)).symm)
      obtain ⟨j₁, rfl⟩ := hderiv_zero_iff η₁
        ⟨hlo.trans hη₁.1.le, (hη₁.2.trans hθ.2).le.trans hhi⟩ hdη₁
      obtain ⟨j₂, rfl⟩ := hderiv_zero_iff η₂
        ⟨hlo.trans (hθ.1.trans hη₂.1).le, hη₂.2.le.trans hhi⟩ hdη₂
      have hj₁_eq : j₁ = j₀ := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hlt' : j₁.val < r - 1 := Fin.lt_def.mp hlt
          have : favardNode d (j₁.val + 2) ≤ favardNode d r :=
            (favardNode_strictMono d).monotone (by omega)
          linarith [(hξ_mem j₁).2, hη₁.1]
        · have hgt' : r - 1 < j₁.val := Fin.lt_def.mp hgt
          have : favardNode d (r + 1) ≤ favardNode d (j₁.val + 1) :=
            (favardNode_strictMono d).monotone (by omega)
          linarith [(hξ_mem j₁).1, hη₁.2, hθ.2]
      have hj₂_eq : j₂ = j₀ := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hlt' : j₂.val < r - 1 := Fin.lt_def.mp hlt
          have : favardNode d (j₂.val + 2) ≤ favardNode d r :=
            (favardNode_strictMono d).monotone (by omega)
          linarith [(hξ_mem j₂).2, hθ.1, hη₂.1]
        · have hgt' : r - 1 < j₂.val := Fin.lt_def.mp hgt
          have : favardNode d (r + 1) ≤ favardNode d (j₂.val + 1) :=
            (favardNode_strictMono d).monotone (by omega)
          linarith [(hξ_mem j₂).1, hη₂.2]
      subst hj₁_eq; subst hj₂_eq
      linarith [hη₁.2, hη₂.1]
  · have hs_mem := Ioo_subset_Icc_self (favardNode_mem_Ioo (d := d) hs1 hsd)
    obtain ⟨j, hj⟩ := hderiv_zero_iff (favardNode d s) hs_mem hd0
    rcases lt_or_ge (j.val + 1) s with hlt | hge
    · have : favardNode d (j.val + 2) ≤ favardNode d s :=
        (favardNode_strictMono d).monotone (by omega)
      linarith [(hξ_mem j).2, hj]
    · have : favardNode d s ≤ favardNode d (j.val + 1) :=
        (favardNode_strictMono d).monotone hge
      linarith [(hξ_mem j).1, hj]

private lemma favardRemainder_sign_on_Icc (d : ℕ) (b : ℕ → ℝ)
    (h0 : favardRemainder d b 0 = Real.pi / 2)
    (hroots : ∀ r : ℕ, 1 ≤ r → r ≤ d + 1 → favardRemainder d b (favardNode d r) = 0) :
    ∀ r ≤ d, ∀ θ ∈ Set.Icc (favardNode d r) (favardNode d (r + 1)),
      0 ≤ (-1 : ℝ) ^ r * favardRemainder d b θ := by
  set φ := favardRemainder d b
  have hcont : Continuous φ := continuous_favardRemainder d b
  have hdiff : Differentiable ℝ φ := fun θ ↦ (hasDerivAt_favardRemainder d b θ).differentiableAt
  have hcont_deriv : Continuous (deriv φ) := by
    have hform : deriv φ = fun θ ↦ -1 / 2 - ∑ m ∈ Finset.range d,
        b m * (((m + 1 : ℕ) : ℝ) * Real.cos (((m + 1 : ℕ) : ℝ) * θ)) :=
      funext fun θ ↦ (hasDerivAt_favardRemainder d b θ).deriv
    rw [hform]
    exact continuous_const.sub (continuous_finsetSum _ fun _ _ ↦
      continuous_const.mul (continuous_const.mul
        (Real.continuous_cos.comp (continuous_const.mul continuous_id))))
  obtain ⟨hno_int_zero, hderiv_node_ne⟩ := favardRemainder_zeros_and_deriv_ne d b h0 hroots
  have hpos_Ioo : ∀ r ≤ d, ∀ θ ∈ Set.Ioo (favardNode d r) (favardNode d (r + 1)),
      0 < (-1 : ℝ) ^ r * φ θ := by
    intro r
    induction r with
    | zero =>
      intro _ θ hθ
      simp only [pow_zero, one_mul]
      by_contra hle; push Not at hle
      have hlt : φ θ < 0 := lt_of_le_of_ne hle (hno_int_zero 0 (Nat.zero_le d) θ hθ)
      have h0_pos : 0 < φ (favardNode d 0) := by rw [favardNode_zero, h0]; positivity
      obtain ⟨c, hc, hφc⟩ := intermediate_value_Icc' (le_of_lt hθ.1) hcont.continuousOn
        ⟨hlt.le, h0_pos.le⟩
      have hc_gt : favardNode d 0 < c := lt_of_le_of_ne hc.1 fun h ↦ by linarith [h ▸ h0_pos]
      have hc_lt : c < θ := lt_of_le_of_ne hc.2 fun h ↦ by linarith [h ▸ hlt]
      exact hno_int_zero 0 (Nat.zero_le d) c ⟨hc_gt, hc_lt.trans hθ.2⟩ hφc
    | succ r ih =>
      intro hrd θ hθ
      set s := r + 1
      set a := favardNode d s
      let ψ : ℝ → ℝ := fun t ↦ (-1 : ℝ) ^ r * φ t
      let ψ' : ℝ → ℝ := fun t ↦ (-1 : ℝ) ^ r * deriv φ t
      have hψ_cont : Continuous ψ := continuous_const.mul hcont
      have hψ_diff : Differentiable ℝ ψ := hdiff.const_mul ((-1 : ℝ) ^ r)
      have hψ_deriv_eq : ∀ t : ℝ, deriv ψ t = ψ' t := fun t ↦
        ((hdiff t).hasDerivAt.const_mul ((-1 : ℝ) ^ r)).deriv
      have hψ'_cont : Continuous ψ' := continuous_const.mul hcont_deriv
      have hψ_a : ψ a = 0 := by simp [ψ, a, hroots s (by omega) (by omega)]
      have hψ'_ne : ψ' a ≠ 0 :=
        mul_ne_zero (pow_ne_zero r (by norm_num)) (hderiv_node_ne s (by omega) hrd)
      have hψ'_lt : ψ' a < 0 := by
        refine lt_of_le_of_ne ?_ hψ'_ne
        by_contra hpos; push Not at hpos
        obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hψ'_cont.continuousAt (ψ' a / 2)
          (by linarith)
        have hgap_l : 0 < a - favardNode d r :=
          sub_pos.mpr (favardNode_strictMono d (Nat.lt_succ_self r))
        set ε := min ((a - favardNode d r) / 2) (δ / 2)
        have hε_pos : 0 < ε := lt_min (by linarith) (by linarith)
        set t₁ := a - ε
        have ht₁_Ioo : t₁ ∈ Set.Ioo (favardNode d r) a :=
          ⟨by have := min_le_left ((a - favardNode d r) / 2) (δ / 2); linarith, by linarith⟩
        obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope ψ ht₁_Ioo.2 hψ_cont.continuousOn
          hψ_diff.differentiableOn
        have hc_dist : dist c a < δ := by
          rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hc.2)]
          have := min_le_right ((a - favardNode d r) / 2) (δ / 2)
          linarith [hc.1]
        have hψ'_c_pos : 0 < ψ' c := by
          have := hδ hc_dist
          rw [Real.dist_eq] at this
          linarith [(abs_lt.mp this).1]
        have hψ_t₁_pos : 0 < ψ t₁ := ih (by omega) t₁ ht₁_Ioo
        rw [hψ_deriv_eq c, hψ_a, zero_sub] at hslope
        have hneg_rhs : -ψ t₁ / (a - t₁) < 0 :=
          div_neg_of_neg_of_pos (neg_neg_of_pos hψ_t₁_pos) (sub_pos.mpr ht₁_Ioo.2)
        linarith
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hψ'_cont.continuousAt (-ψ' a / 2)
        (by linarith)
      have hgap_r : 0 < favardNode d (s + 1) - a :=
        sub_pos.mpr (favardNode_strictMono d (Nat.lt_succ_self s))
      set ε := min ((favardNode d (s + 1) - a) / 2) (δ / 2)
      have hε_pos : 0 < ε := lt_min (by linarith) (by linarith)
      set t₀ := a + ε
      have ht₀_Ioo : t₀ ∈ Set.Ioo a (favardNode d (s + 1)) :=
        ⟨by linarith, by have := min_le_left ((favardNode d (s + 1) - a) / 2) (δ / 2); linarith⟩
      obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope ψ ht₀_Ioo.1 hψ_cont.continuousOn
        hψ_diff.differentiableOn
      have hc_dist : dist c a < δ := by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hc.1)]
        have := min_le_right ((favardNode d (s + 1) - a) / 2) (δ / 2)
        linarith [hc.2]
      have hψ'_c_neg : ψ' c < 0 := by
        have := hδ hc_dist
        rw [Real.dist_eq] at this
        linarith [(abs_lt.mp this).2]
      rw [hψ_deriv_eq c, hψ_a, sub_zero] at hslope
      have hψ_t₀_neg : ψ t₀ < 0 := by
        have hpos_den : 0 < t₀ - a := sub_pos.mpr ht₀_Ioo.1
        have := mul_neg_of_neg_of_pos (hslope ▸ hψ'_c_neg) hpos_den
        rwa [div_mul_cancel₀ _ hpos_den.ne'] at this
      have hpos_t₀ : 0 < (-1 : ℝ) ^ s * φ t₀ := by
        have : (-1 : ℝ) ^ s * φ t₀ = -ψ t₀ := by dsimp [s, ψ]; rw [pow_succ]; ring
        linarith
      by_contra hle; push Not at hle
      have hlt : (-1 : ℝ) ^ s * φ θ < 0 := lt_of_le_of_ne hle fun h0_eq ↦
        hno_int_zero s hrd θ hθ ((mul_eq_zero.mp h0_eq).resolve_left (pow_ne_zero s (by norm_num)))
      have hcont_s : Continuous (fun t ↦ (-1 : ℝ) ^ s * φ t) := continuous_const.mul hcont
      rcases le_total t₀ θ with h_ord | h_ord
      · obtain ⟨c', hc', hc0⟩ := intermediate_value_Icc' h_ord hcont_s.continuousOn
          ⟨hlt.le, hpos_t₀.le⟩
        have hc_Ioo : c' ∈ Set.Ioo a (favardNode d (s + 1)) :=
          ⟨lt_of_lt_of_le ht₀_Ioo.1 hc'.1, lt_of_le_of_lt hc'.2 hθ.2⟩
        exact hno_int_zero s hrd c' hc_Ioo
          ((mul_eq_zero.mp hc0).resolve_left (pow_ne_zero s (by norm_num)))
      · obtain ⟨c', hc', hc0⟩ := intermediate_value_Icc h_ord hcont_s.continuousOn
          ⟨hlt.le, hpos_t₀.le⟩
        have hc_Ioo : c' ∈ Set.Ioo a (favardNode d (s + 1)) :=
          ⟨lt_of_lt_of_le hθ.1 hc'.1, lt_of_le_of_lt hc'.2 ht₀_Ioo.2⟩
        exact hno_int_zero s hrd c' hc_Ioo
          ((mul_eq_zero.mp hc0).resolve_left (pow_ne_zero s (by norm_num)))
  intro r hrd θ hθ
  rcases eq_or_lt_of_le hθ.1 with rfl | hgt
  · rcases eq_or_ne r 0 with rfl | hr0
    · rw [pow_zero, one_mul, favardNode_zero, h0]; positivity
    · rw [hroots r (by omega) (by omega), mul_zero]
  · rcases eq_or_lt_of_le hθ.2 with rfl | hlt
    · rw [hroots (r + 1) (by omega) (by omega), mul_zero]
    · exact (hpos_Ioo r hrd θ ⟨hgt, hlt⟩).le

private lemma sum_alternating_cos_sub_eq_zero {N k : ℕ} (hk1 : 1 ≤ k) (hkN : k < N) :
    ∑ r ∈ Finset.range N,
      (-1 : ℝ) ^ r * (Real.cos ((r : ℝ) * ((k : ℝ) * Real.pi / (N : ℝ))) -
        Real.cos (((r + 1 : ℕ) : ℝ) * ((k : ℝ) * Real.pi / (N : ℝ)))) = 0 := by
  set α : ℝ := (k : ℝ) * Real.pi / (N : ℝ)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hα_pos : 0 < α / 2 := by
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
    dsimp [α]; positivity
  have hα_lt : α / 2 < Real.pi / 2 := by
    have hk_lt : (k : ℝ) * Real.pi < Real.pi * (N : ℝ) := by
      have : (k : ℝ) < (N : ℝ) := Nat.cast_lt.mpr hkN
      nlinarith [Real.pi_pos]
    have : α < Real.pi := (div_lt_iff₀ hN_pos).mpr hk_lt
    linarith
  have hcos_ne : Real.cos (α / 2) ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hα_lt⟩).ne'
  let g : ℕ → ℝ := fun r ↦ (-1 : ℝ) ^ r * Real.sin ((r : ℝ) * α)
  have hstep : ∀ r : ℕ,
      (-1 : ℝ) ^ r * (Real.cos ((r : ℝ) * α) - Real.cos (((r + 1 : ℕ) : ℝ) * α)) *
        Real.cos (α / 2) = Real.sin (α / 2) * (g r - g (r + 1)) := fun r ↦ by
    set β : ℝ := α / 2
    have hα2 : α = 2 * β := by dsimp [β]; ring
    have htrig : (Real.cos ((r : ℝ) * α) - Real.cos (((r + 1 : ℕ) : ℝ) * α)) * Real.cos β =
        Real.sin β * (Real.sin ((r : ℝ) * α) + Real.sin (((r + 1 : ℕ) : ℝ) * α)) := by
      rw [show ((r + 1 : ℕ) : ℝ) * α = (r : ℝ) * α + 2 * β by push_cast; rw [hα2]; ring,
        Real.cos_add, Real.sin_add, Real.cos_two_mul, Real.sin_two_mul]
      have hsc := Real.sin_sq_add_cos_sq β
      linear_combination -2 * Real.cos ((r : ℝ) * α) * Real.cos β * hsc
    dsimp only [g]
    rw [mul_assoc, htrig, pow_succ]
    ring
  have hmul : (∑ r ∈ Finset.range N,
      (-1 : ℝ) ^ r * (Real.cos ((r : ℝ) * α) - Real.cos (((r + 1 : ℕ) : ℝ) * α))) *
        Real.cos (α / 2) = 0 := by
    rw [Finset.sum_mul, Finset.sum_congr rfl fun r _ ↦ hstep r, ← Finset.mul_sum,
      Finset.sum_range_sub' g N]
    have hg0 : g 0 = 0 := by simp [g]
    have hgN : g N = 0 := by
      dsimp [g, α]
      rw [mul_div_cancel₀ _ hN_pos.ne', Real.sin_nat_mul_pi, mul_zero]
    rw [hg0, hgN, sub_self, mul_zero]
  exact (mul_eq_zero.mp hmul).resolve_right hcos_ne

private lemma sum_alternating_linear (N : ℕ) :
    ∑ r ∈ Finset.range N, (-1 : ℝ) ^ r * (2 * ((N : ℝ) - (r : ℝ)) - 1) = (N : ℝ) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ']
    have hsum : ∑ r ∈ Finset.range N,
        (-1 : ℝ) ^ (r + 1) * (2 * (((N + 1 : ℕ) : ℝ) - ((r + 1 : ℕ) : ℝ)) - 1) =
        -(∑ r ∈ Finset.range N, (-1 : ℝ) ^ r * (2 * ((N : ℝ) - (r : ℝ)) - 1)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [pow_succ]; push_cast; ring
    rw [hsum, ih]; push_cast; ring

private lemma integral_abs_favardRemainder (d : ℕ) (b : ℕ → ℝ)
    (h0 : favardRemainder d b 0 = Real.pi / 2)
    (hroots : ∀ r : ℕ, 1 ≤ r → r ≤ d + 1 → favardRemainder d b (favardNode d r) = 0) :
    ∫ u in 0..(2 * Real.pi), |favardRemainder d b u| =
      Real.pi ^ 2 / (2 * ((d + 1 : ℕ) : ℝ)) := by
  set φ := favardRemainder d b
  set N := d + 1
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos d)
  have hcont : Continuous φ := continuous_favardRemainder d b
  have hsign := favardRemainder_sign_on_Icc d b h0 hroots
  have half_int : ∫ θ in 0..Real.pi, |φ θ| = Real.pi ^ 2 / (4 * (N : ℝ)) := by
    conv_lhs =>
      rw [← favardNode_zero d, ← favardNode_top d,
        ← intervalIntegral.sum_integral_adjacent_intervals fun r _ ↦
          hcont.abs.intervalIntegrable _ _]
    have hpiece : ∀ r ∈ Finset.range N,
        (∫ θ in favardNode d r..favardNode d (r + 1), |φ θ|) =
          (-1 : ℝ) ^ r * ∫ θ in favardNode d r..favardNode d (r + 1), φ θ := fun r hr ↦ by
      have hrd : r ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      have hle : favardNode d r ≤ favardNode d (r + 1) :=
        (favardNode_strictMono d).monotone (Nat.le_succ r)
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr ?_
      intro θ hθ
      rw [Set.uIcc_of_le hle] at hθ
      have hnonneg := hsign r hrd θ hθ
      calc |φ θ| = |(-1 : ℝ) ^ r| * |φ θ| := by simp
        _ = |(-1 : ℝ) ^ r * φ θ| := (abs_mul _ _).symm
        _ = (-1 : ℝ) ^ r * φ θ := abs_of_nonneg hnonneg
    rw [Finset.sum_congr rfl hpiece]
    have hsplit : ∀ r : ℕ,
        (∫ θ in favardNode d r..favardNode d (r + 1), φ θ) =
          (∫ θ in favardNode d r..favardNode d (r + 1), (Real.pi - θ) / 2) -
            ∑ m ∈ Finset.range d, b m *
              ∫ θ in favardNode d r..favardNode d (r + 1),
                Real.sin (((m + 1 : ℕ) : ℝ) * θ) := fun r ↦ by
      have hi1 : IntervalIntegrable (fun θ : ℝ ↦ (Real.pi - θ) / 2) volume
          (favardNode d r) (favardNode d (r + 1)) :=
        ((continuous_const.sub continuous_id).div_const 2).intervalIntegrable _ _
      have hi2 : IntervalIntegrable
          (fun θ : ℝ ↦ ∑ m ∈ Finset.range d, b m * Real.sin (((m + 1 : ℕ) : ℝ) * θ)) volume
          (favardNode d r) (favardNode d (r + 1)) :=
        (continuous_finsetSum _ fun m _ ↦
          continuous_const.mul (Real.continuous_sin.comp
            (continuous_const.mul continuous_id))).intervalIntegrable _ _
      change (∫ θ in favardNode d r..favardNode d (r + 1),
        (Real.pi - θ) / 2 - ∑ m ∈ Finset.range d, b m * Real.sin (((m + 1 : ℕ) : ℝ) * θ)) = _
      rw [intervalIntegral.integral_sub hi1 hi2,
        intervalIntegral_sum_range d (f := fun m θ ↦ b m * Real.sin (((m + 1 : ℕ) : ℝ) * θ))
          fun m _ ↦ (continuous_const.mul (Real.continuous_sin.comp
            (continuous_const.mul continuous_id))).intervalIntegrable _ _]
      simp_rw [intervalIntegral.integral_const_mul]
    simp_rw [hsplit, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hsine_zero : ∀ m ∈ Finset.range d,
        ∑ x ∈ Finset.range N, (-1 : ℝ) ^ x * (b m *
          ∫ θ in favardNode d x..favardNode d (x + 1), Real.sin (((m + 1 : ℕ) : ℝ) * θ)) = 0 := by
      intro m hm
      set k := m + 1
      have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
      have hint_sin : ∀ r : ℕ,
          (∫ θ in favardNode d r..favardNode d (r + 1), Real.sin ((k : ℝ) * θ)) =
            (Real.cos ((r : ℝ) * ((k : ℝ) * Real.pi / (N : ℝ))) -
              Real.cos (((r + 1 : ℕ) : ℝ) * ((k : ℝ) * Real.pi / (N : ℝ)))) / (k : ℝ) :=
        fun r ↦ by
          have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
            (f := fun θ : ℝ ↦ -Real.cos ((k : ℝ) * θ) / (k : ℝ))
            (f' := fun θ : ℝ ↦ Real.sin ((k : ℝ) * θ))
            (a := favardNode d r) (b := favardNode d (r + 1))
            (fun θ _ ↦ by
              have hd := ((Real.hasDerivAt_cos ((k : ℝ) * θ)).comp θ
                ((hasDerivAt_id θ).const_mul (k : ℝ))).neg.div_const (k : ℝ)
              simpa [hk_ne, mul_comm] using hd)
            ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)
          rw [hftc]
          dsimp [favardNode, N]
          rw [show (k : ℝ) * ((r : ℝ) * Real.pi / ((d + 1 : ℕ) : ℝ)) =
                (r : ℝ) * ((k : ℝ) * Real.pi / ((d + 1 : ℕ) : ℝ)) by ring,
              show (k : ℝ) * (((r + 1 : ℕ) : ℝ) * Real.pi / ((d + 1 : ℕ) : ℝ)) =
                ((r + 1 : ℕ) : ℝ) * ((k : ℝ) * Real.pi / ((d + 1 : ℕ) : ℝ)) by ring]
          ring
      simp_rw [hint_sin]
      have hfactor : ∑ x ∈ Finset.range N, (-1 : ℝ) ^ x * (b m *
          ((Real.cos ((x : ℝ) * ((k : ℝ) * Real.pi / (N : ℝ))) -
            Real.cos (((x + 1 : ℕ) : ℝ) * ((k : ℝ) * Real.pi / (N : ℝ)))) / (k : ℝ))) =
          (b m / (k : ℝ)) * ∑ x ∈ Finset.range N, (-1 : ℝ) ^ x *
            (Real.cos ((x : ℝ) * ((k : ℝ) * Real.pi / (N : ℝ))) -
              Real.cos (((x + 1 : ℕ) : ℝ) * ((k : ℝ) * Real.pi / (N : ℝ)))) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun x _ ↦ by ring
      rw [hfactor, sum_alternating_cos_sub_eq_zero (Nat.succ_le_succ (Nat.zero_le m))
        (Nat.succ_lt_succ (Finset.mem_range.mp hm)), mul_zero]
    rw [Finset.sum_eq_zero hsine_zero, sub_zero]
    have hsaw : ∀ r : ℕ,
        (∫ θ in favardNode d r..favardNode d (r + 1), (Real.pi - θ) / 2) =
          (2 * ((N : ℝ) - (r : ℝ)) - 1) * (Real.pi ^ 2 / (4 * (N : ℝ) ^ 2)) := fun r ↦ by
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun θ : ℝ ↦ -(Real.pi - θ) ^ 2 / 4)
        (f' := fun θ : ℝ ↦ (Real.pi - θ) / 2)
        (a := favardNode d r) (b := favardNode d (r + 1))
        (fun θ _ ↦ by
          have hsub_d : HasDerivAt (fun t : ℝ ↦ Real.pi - t) (0 - 1) θ :=
            (hasDerivAt_const θ Real.pi).sub (hasDerivAt_id θ)
          exact ((hsub_d.pow 2).neg.div_const 4).congr_deriv (by ring))
        (((continuous_const.sub continuous_id).div_const 2).intervalIntegrable _ _)
      rw [hftc]
      dsimp [favardNode, N]
      have hN0 : ((d + 1 : ℕ) : ℝ) ≠ 0 := hN_pos.ne'
      field_simp [hN0]
      push_cast
      ring
    simp_rw [hsaw, ← mul_assoc, ← Finset.sum_mul, sum_alternating_linear N]
    field_simp [hN_pos.ne']
  have hrefl : ∀ u : ℝ, φ (2 * Real.pi - u) = -φ u := fun u ↦ by
    dsimp [φ, favardRemainder]
    have hsin : ∀ m : ℕ, Real.sin (((m + 1 : ℕ) : ℝ) * (2 * Real.pi - u)) =
        -Real.sin (((m + 1 : ℕ) : ℝ) * u) := fun m ↦ by
      rw [show ((m + 1 : ℕ) : ℝ) * (2 * Real.pi - u) =
        -(((m + 1 : ℕ) : ℝ) * u) + ((m + 1 : ℕ) : ℕ) * (2 * Real.pi) by ring,
        Real.sin_add_nat_mul_two_pi, Real.sin_neg]
    simp_rw [hsin, mul_neg, Finset.sum_neg_distrib]
    ring
  have hsplit_2pi := (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (a := (0 : ℝ)) (b := Real.pi) (c := 2 * Real.pi)
    (hcont.abs.intervalIntegrable _ _) (hcont.abs.intervalIntegrable _ _)).symm
  rw [hsplit_2pi]
  have hsecond : (∫ u in Real.pi..(2 * Real.pi), |φ u|) = ∫ u in 0..Real.pi, |φ u| := by
    have hcomp := intervalIntegral.integral_comp_sub_left (fun v ↦ |φ v|) (2 * Real.pi)
      (a := (0 : ℝ)) (b := Real.pi)
    rw [sub_zero, show 2 * Real.pi - Real.pi = Real.pi by ring] at hcomp
    rw [← hcomp]
    refine intervalIntegral.integral_congr fun v _ ↦ ?_
    rw [hrefl v, abs_neg]
  rw [hsecond, half_int]
  dsimp [N]
  field_simp [hN_pos.ne']
  ring

private def trigSine (N : ℕ) : C(AddCircle (2 * Real.pi), ℂ) :=
  (1 / (2 * Complex.I)) •
    (fourier (T := 2 * Real.pi) N - fourier (T := 2 * Real.pi) (-(N : ℤ)))

private lemma trigSine_coe (N : ℕ) (θ : ℝ) :
    trigSine N (θ : AddCircle (2 * Real.pi)) = (Real.sin ((N : ℝ) * θ) : ℂ) := by
  rw [trigSine, smul_apply, sub_apply, fourier_coe_apply,
    fourier_coe_apply]
  have hpi : (2 * (Real.pi : ℂ)) ≠ 0 := by exact_mod_cast (mul_pos two_pos Real.pi_pos).ne'
  set ψ : ℂ := (((N : ℝ) * θ : ℝ) : ℂ)
  rw [show 2 * (Real.pi : ℂ) * Complex.I * ((N : ℕ) : ℤ) * θ / ((2 * Real.pi : ℝ) : ℂ) =
        ψ * Complex.I by dsimp [ψ]; push_cast; field_simp [hpi],
      show 2 * (Real.pi : ℂ) * Complex.I * ((-(N : ℤ) : ℤ) : ℂ) * θ / ((2 * Real.pi : ℝ) : ℂ) =
        -(ψ * Complex.I) by dsimp [ψ]; push_cast; field_simp [hpi],
      Complex.ofReal_sin, show (((N : ℝ) * θ : ℝ) : ℂ) = ψ from rfl, Complex.sin, smul_eq_mul]
  apply mul_left_cancel₀ (mul_ne_zero (two_ne_zero : (2 : ℂ) ≠ 0) Complex.I_ne_zero)
  field_simp [Complex.I_ne_zero]
  rw [Complex.I_sq]
  ring

private lemma trigSine_mem_trigPolySubspace {N d : ℕ} (hNd : N ≤ d) :
    trigSine N ∈ trigPolySubspace (2 * Real.pi) d :=
  Submodule.smul_mem _ _ (Submodule.sub_mem _
    (fourier_mem_trigPolySubspace (by simp; omega))
    (fourier_mem_trigPolySubspace (by simp; omega)))

private lemma periodic_deriv_of_contDiff {G : ℝ → ℝ} {T : ℝ} (hper : Function.Periodic G T)
    (hG : ContDiff ℝ 1 G) : Function.Periodic (deriv G) T := fun x ↦ by
  have hd : HasDerivAt (G ∘ fun t : ℝ ↦ t + T) (deriv G (x + T) * 1) x :=
    ((hG.differentiable one_ne_zero (x + T)).hasDerivAt).comp x ((hasDerivAt_id x).add_const T)
  have heq : (G ∘ fun t : ℝ ↦ t + T) = G := funext hper
  rw [heq, mul_one] at hd
  exact hd.deriv.symm

private lemma periodic_sawtooth_ibp {G : ℝ → ℝ} (hper : Function.Periodic G (2 * Real.pi))
    (hG : ContDiff ℝ 1 G) (θ : ℝ) :
    G θ - (1 / (2 * Real.pi)) * (∫ u in 0..(2 * Real.pi), G u) =
      (1 / Real.pi) * ∫ u in 0..(2 * Real.pi), ((Real.pi - u) / 2) * deriv G (θ - u) := by
  have hdiffG : Differentiable ℝ G := hG.differentiable one_ne_zero
  have hcontG' : Continuous (deriv G) := hG.continuous_deriv le_rfl
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (a := (0 : ℝ)) (b := 2 * Real.pi)
    (u := fun u : ℝ ↦ (Real.pi - u) / 2) (u' := fun _ : ℝ ↦ (-1 / 2 : ℝ))
    (v := fun u : ℝ ↦ G (θ - u)) (v' := fun u : ℝ ↦ -deriv G (θ - u))
    (fun u _ ↦ by
      simpa [sub_div] using ((hasDerivAt_const u Real.pi).sub (hasDerivAt_id u)).div_const 2)
    (fun u _ ↦ by
      have hc := (hdiffG (θ - u)).hasDerivAt.comp u ((hasDerivAt_const u θ).sub (hasDerivAt_id u))
      exact hc.congr_deriv (by ring))
    (continuous_const.intervalIntegrable _ _)
    ((hcontG'.comp (continuous_const.sub continuous_id)).neg.intervalIntegrable _ _)
  have hper_sub : G (θ - 2 * Real.pi) = G θ := by
    simpa [sub_add_cancel] using (hper (θ - 2 * Real.pi)).symm
  have hshift : (∫ u in 0..(2 * Real.pi), G (θ - u)) = ∫ u in 0..(2 * Real.pi), G u := by
    rw [intervalIntegral.integral_comp_sub_left G θ, sub_zero]
    simpa [sub_add_cancel] using hper.intervalIntegral_add_eq (θ - 2 * Real.pi) 0
  have hneg_int : (∫ u in 0..(2 * Real.pi), (Real.pi - u) / 2 * -deriv G (θ - u)) =
      -(∫ u in 0..(2 * Real.pi), (Real.pi - u) / 2 * deriv G (θ - u)) := by
    simp_rw [mul_neg, intervalIntegral.integral_neg]
  have hconst_int : (∫ u in 0..(2 * Real.pi), (-1 / 2 : ℝ) * G (θ - u)) =
      (-1 / 2 : ℝ) * ∫ u in 0..(2 * Real.pi), G u := by
    rw [intervalIntegral.integral_const_mul, hshift]
  rw [hneg_int, hper_sub, hconst_int] at hibp
  simp only [sub_zero] at hibp
  have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
  field_simp [hpi_ne] at hibp ⊢
  linarith

/-- **Periodic Favard Inequality (attained trigonometric polynomial form)**: for every `d : ℕ` and
every `2π`-periodic `C^1` function `G : ℝ → ℝ` with `∀ θ, |deriv G θ| ≤ M`, there exists
`Q ∈ AddCircle.trigPolySubspace (2 * Real.pi) d` such that
`‖(G θ : ℂ) - Q (θ : AddCircle (2 * Real.pi))‖ ≤ π / (2 * (d + 1)) * M` for all `θ : ℝ`. -/
theorem exists_mem_trigPolySubspace_sub_le_favard (d : ℕ) {G : ℝ → ℝ}
    (hper : Function.Periodic G (2 * Real.pi)) (hG : ContDiff ℝ 1 G) {M : ℝ}
    (hderiv : ∀ θ : ℝ, |deriv G θ| ≤ M) :
    ∃ Q ∈ trigPolySubspace (2 * Real.pi) d, ∀ θ : ℝ,
      ‖(G θ : ℂ) - Q (θ : AddCircle (2 * Real.pi))‖ ≤
        Real.pi / (2 * ((d : ℝ) + 1)) * M := by
  obtain ⟨b, hb0, hbroots⟩ := exists_favardSineCoeff d
  set φ := favardRemainder d b
  set T_d : ℝ → ℝ := fun u ↦ ∑ m ∈ Finset.range d, b m * Real.sin (((m + 1 : ℕ) : ℝ) * u)
  have hcontG' : Continuous (deriv G) := hG.continuous_deriv le_rfl
  have hperG' : Function.Periodic (deriv G) (2 * Real.pi) := periodic_deriv_of_contDiff hper hG
  let c₀ : ℝ := (1 / (2 * Real.pi)) * ∫ u in 0..(2 * Real.pi), G u
  let α : ℕ → ℝ := fun m ↦ (b m / Real.pi) *
    ∫ v in 0..(2 * Real.pi), Real.cos (((m + 1 : ℕ) : ℝ) * v) * deriv G v
  let β : ℕ → ℝ := fun m ↦ (b m / Real.pi) *
    ∫ v in 0..(2 * Real.pi), Real.sin (((m + 1 : ℕ) : ℝ) * v) * deriv G v
  let Q : C(AddCircle (2 * Real.pi), ℂ) :=
    (c₀ : ℂ) • (1 : C(AddCircle (2 * Real.pi), ℂ)) +
      ∑ m ∈ Finset.range d,
        ((α m : ℂ) • trigSine (m + 1) - (β m : ℂ) • trigCosine (2 * Real.pi) (m + 1))
  have hQ_mem : Q ∈ trigPolySubspace (2 * Real.pi) d := by
    refine Submodule.add_mem _ (Submodule.smul_mem _ _ (one_mem_trigPolySubspace _ _))
      (Submodule.sum_mem _ fun m hm ↦ Submodule.sub_mem _
        (Submodule.smul_mem _ _ (trigSine_mem_trigPolySubspace (Finset.mem_range.mp hm)))
        (Submodule.smul_mem _ _ (trigPolySubspace_mono (Finset.mem_range.mp hm)
          (trigCosine_mem_trigPolySubspace (m + 1)))))
  refine ⟨Q, hQ_mem, fun θ ↦ ?_⟩
  have hQ_real : Q (θ : AddCircle (2 * Real.pi)) =
      ((c₀ + (1 / Real.pi) * ∫ u in 0..(2 * Real.pi), T_d u * deriv G (θ - u) : ℝ) : ℂ) := by
    have hshift_Td : (∫ u in 0..(2 * Real.pi), T_d u * deriv G (θ - u)) =
        ∫ v in 0..(2 * Real.pi), T_d (θ - v) * deriv G v := by
      have hper_prod : Function.Periodic (fun v : ℝ ↦ T_d (θ - v) * deriv G v) (2 * Real.pi) := by
        intro v
        have hTd_per : T_d (θ - (v + 2 * Real.pi)) = T_d (θ - v) := by
          dsimp [T_d]
          refine Finset.sum_congr rfl fun m _ ↦ congrArg (b m * ·) ?_
          rw [show ((m + 1 : ℕ) : ℝ) * (θ - (v + 2 * Real.pi)) =
            ((m + 1 : ℕ) : ℝ) * (θ - v) - ((m + 1 : ℕ) : ℕ) * (2 * Real.pi) by ring,
            Real.sin_sub_nat_mul_two_pi]
        simp only [hTd_per, hperG' v]
      rw [show (∫ u in 0..(2 * Real.pi), T_d u * deriv G (θ - u)) =
          ∫ u in 0..(2 * Real.pi), (fun v ↦ T_d (θ - v) * deriv G v) (θ - u) by
            refine intervalIntegral.integral_congr fun u _ ↦ ?_; simp,
        intervalIntegral.integral_comp_sub_left (fun v ↦ T_d (θ - v) * deriv G v) θ, sub_zero]
      simpa [sub_add_cancel] using hper_prod.intervalIntegral_add_eq (θ - 2 * Real.pi) 0
    have hexpand : (1 / Real.pi) * (∫ v in 0..(2 * Real.pi), T_d (θ - v) * deriv G v) =
        ∑ m ∈ Finset.range d,
          (α m * Real.sin (((m + 1 : ℕ) : ℝ) * θ) -
            β m * Real.cos (((m + 1 : ℕ) : ℝ) * θ)) := by
      let term1 : ℕ → ℝ → ℝ := fun m v ↦
        (b m * Real.sin (((m + 1 : ℕ) : ℝ) * θ)) * (Real.cos (((m + 1 : ℕ) : ℝ) * v) * deriv G v)
      let term2 : ℕ → ℝ → ℝ := fun m v ↦
        (b m * Real.cos (((m + 1 : ℕ) : ℝ) * θ)) * (Real.sin (((m + 1 : ℕ) : ℝ) * v) * deriv G v)
      have ht1_int : ∀ m : ℕ, IntervalIntegrable (term1 m) volume 0 (2 * Real.pi) := fun m ↦
        (continuous_const.mul ((Real.continuous_cos.comp
          (continuous_const.mul continuous_id)).mul hcontG')).intervalIntegrable _ _
      have ht2_int : ∀ m : ℕ, IntervalIntegrable (term2 m) volume 0 (2 * Real.pi) := fun m ↦
        (continuous_const.mul ((Real.continuous_sin.comp
          (continuous_const.mul continuous_id)).mul hcontG')).intervalIntegrable _ _
      have hfun : (fun v : ℝ ↦ T_d (θ - v) * deriv G v) =
          fun v : ℝ ↦ ∑ m ∈ Finset.range d, (term1 m v - term2 m v) := by
        ext v; dsimp [T_d, term1, term2]; rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [mul_sub, Real.sin_sub]; ring
      rw [hfun, intervalIntegral_sum_range d (f := fun m v ↦ term1 m v - term2 m v)
        (fun m _ ↦ (ht1_int m).sub (ht2_int m)), Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [intervalIntegral.integral_sub (ht1_int m) (ht2_int m)]
      dsimp [term1, term2]
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      dsimp [α, β]; ring
    rw [hshift_Td, hexpand]
    simp only [Q, add_apply, smul_apply, one_apply,
      FunLike.coe_sum, Finset.sum_apply, sub_apply, trigSine_coe,
      trigCosine_coe, smul_eq_mul, mul_one]
    have hcos_arg : ∀ m : ℕ,
        Real.cos (2 * Real.pi * (((m + 1 : ℕ) : ℝ)) * θ / (2 * Real.pi)) =
          Real.cos (((m + 1 : ℕ) : ℝ) * θ) := fun m ↦ by
      congr 1; have hpi : 2 * Real.pi ≠ 0 := (mul_pos two_pos Real.pi_pos).ne'
      field_simp [hpi]
    simp_rw [hcos_arg]
    push_cast; rfl
  rw [hQ_real, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have hdiff_eq : G θ - (c₀ + (1 / Real.pi) * ∫ u in 0..(2 * Real.pi), T_d u * deriv G (θ - u)) =
      (1 / Real.pi) * ∫ u in 0..(2 * Real.pi), φ u * deriv G (θ - u) := by
    have hibp := periodic_sawtooth_ibp hper hG θ
    have hi_saw : IntervalIntegrable (fun u : ℝ ↦ (Real.pi - u) / 2 * deriv G (θ - u)) volume
        0 (2 * Real.pi) :=
      (((continuous_const.sub continuous_id).div_const 2).mul
        (hcontG'.comp (continuous_const.sub continuous_id))).intervalIntegrable _ _
    have hi_Td : IntervalIntegrable (fun u : ℝ ↦ T_d u * deriv G (θ - u)) volume
        0 (2 * Real.pi) :=
      ((continuous_finsetSum _ fun m _ ↦
        continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))).mul
        (hcontG'.comp (continuous_const.sub continuous_id))).intervalIntegrable _ _
    have hsub_int : (∫ u in 0..(2 * Real.pi), φ u * deriv G (θ - u)) =
        (∫ u in 0..(2 * Real.pi), (Real.pi - u) / 2 * deriv G (θ - u)) -
          ∫ u in 0..(2 * Real.pi), T_d u * deriv G (θ - u) := by
      rw [← intervalIntegral.integral_sub hi_saw hi_Td]
      exact intervalIntegral.integral_congr fun u _ ↦ by dsimp [φ, favardRemainder, T_d]; ring
    rw [hsub_int, mul_sub]
    dsimp [c₀]
    linarith
  rw [hdiff_eq, abs_mul, abs_of_pos (one_div_pos.mpr Real.pi_pos)]
  have hcont_φ : Continuous φ := continuous_favardRemainder d b
  have hbound : |∫ u in 0..(2 * Real.pi), φ u * deriv G (θ - u)| ≤
      ∫ u in 0..(2 * Real.pi), |φ u| * M := by
    refine (intervalIntegral.abs_integral_le_integral_abs (by positivity)).trans ?_
    refine intervalIntegral.integral_mono_on (by positivity)
      (((hcont_φ.mul (hcontG'.comp (continuous_const.sub continuous_id)))).abs.intervalIntegrable
        _ _)
      ((hcont_φ.abs.mul continuous_const).intervalIntegrable _ _) fun u _ ↦ ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hderiv (θ - u)) (abs_nonneg _)
  refine (mul_le_mul_of_nonneg_left hbound (by positivity)).trans_eq ?_
  rw [intervalIntegral.integral_mul_const, integral_abs_favardRemainder d b hb0 hbroots]
  have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hN_ne : ((d : ℝ) + 1) ≠ 0 := by positivity
  push_cast
  field_simp [hpi_ne, hN_ne]

/-- **Periodic Favard Inequality on `AddCircle T`**: for every period `T > 0`, degree `d : ℕ`, and
`T`-periodic `C^1` function `G : ℝ → ℝ` with `∀ x, |deriv G x| ≤ M`, the degree-`d`
best uniform trigonometric approximation error of the periodic lift of `G` satisfies
`bestTrigError d (liftPeriodic ...) ≤ T / (4 * (d + 1)) * M` (equal to `π / (2 * (d + 1)) * M` when
`T = 2 * π`). -/
theorem bestTrigError_liftPeriodic_le_favard {T : ℝ} [hT : Fact (0 < T)] (d : ℕ) {G : ℝ → ℝ}
    (hper : Function.Periodic G T) (hG : ContDiff ℝ 1 G) {M : ℝ}
    (hderiv : ∀ x : ℝ, |deriv G x| ≤ M) :
    bestTrigError d
        (liftPeriodic (T := T) ((fun r : ℝ ↦ (r : ℂ)) ∘ G) (hper.comp fun r : ℝ ↦ (r : ℂ))
          (Complex.continuous_ofReal.comp hG.continuous)) ≤
      T / (4 * ((d : ℝ) + 1)) * M := by
  let _ : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  have hM : 0 ≤ M := (abs_nonneg _).trans (hderiv 0)
  set G_lift := liftPeriodic (T := T) ((fun r : ℝ ↦ (r : ℂ)) ∘ G)
    (hper.comp fun r : ℝ ↦ (r : ℂ)) (Complex.continuous_ofReal.comp hG.continuous)
  have hT_pos : 0 < T := hT.out
  have hpi_pos : 0 < 2 * Real.pi := by positivity
  set G₀ : ℝ → ℝ := fun θ ↦ G (T * θ / (2 * Real.pi))
  have hper₀ : Function.Periodic G₀ (2 * Real.pi) := fun θ ↦ by
    dsimp [G₀]
    rw [show T * (θ + 2 * Real.pi) / (2 * Real.pi) = T * θ / (2 * Real.pi) + T by
      field_simp [hpi_pos.ne'], hper]
  have hG₀_hasDeriv : ∀ θ : ℝ,
      HasDerivAt G₀ (deriv G (T * θ / (2 * Real.pi)) * (T / (2 * Real.pi))) θ := fun θ ↦ by
    have hlin : HasDerivAt (fun s : ℝ ↦ T * s / (2 * Real.pi)) (T / (2 * Real.pi)) θ := by
      simpa [mul_div_assoc, mul_one] using
        ((hasDerivAt_id θ).const_mul T).div_const (2 * Real.pi)
    exact ((hG.differentiable one_ne_zero _).hasDerivAt).comp θ hlin
  have hG₀_cd : ContDiff ℝ 1 G₀ := contDiff_one_iff_deriv.mpr
    ⟨fun θ ↦ (hG₀_hasDeriv θ).differentiableAt, by
      have hcont_d : Continuous fun θ : ℝ ↦
          deriv G (T * θ / (2 * Real.pi)) * (T / (2 * Real.pi)) :=
        ((hG.continuous_deriv le_rfl).comp
          ((continuous_const.mul continuous_id).div_const _)).mul continuous_const
      exact hcont_d.congr fun θ ↦ ((hG₀_hasDeriv θ).deriv).symm⟩
  have hG₀_bd : ∀ θ : ℝ, |deriv G₀ θ| ≤ M * (T / (2 * Real.pi)) := fun θ ↦ by
    rw [(hG₀_hasDeriv θ).deriv, abs_mul, abs_of_pos (div_pos hT_pos hpi_pos)]
    exact mul_le_mul_of_nonneg_right (hderiv _) (by positivity)
  obtain ⟨Q₀, hQ₀_mem, hQ₀_err⟩ := exists_mem_trigPolySubspace_sub_le_favard d hper₀ hG₀_cd hG₀_bd
  let c := (trigPolyBasis (T := 2 * Real.pi) d).repr ⟨Q₀, hQ₀_mem⟩
  let Q : C(AddCircle T, ℂ) := ∑ k : Finset.Icc (-(d : ℤ)) d, c k • fourier (T := T) k.val
  have hQ_mem : Q ∈ trigPolySubspace T d :=
    Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _
      (fourier_mem_trigPolySubspace (abs_le.mpr (Finset.mem_Icc.mp k.property)))
  refine (bestTrigError_le_norm_sub G_lift hQ_mem).trans ?_
  rw [ContinuousMap.norm_le _ (by positivity)]
  intro u
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective _ u
  have hsub : (G_lift - Q) (x : AddCircle T) = (G x : ℂ) - Q (x : AddCircle T) := by
    dsimp only [G_lift]
    rw [sub_apply, liftPeriodic_coe]; rfl
  change ‖(G_lift - Q) (x : AddCircle T)‖ ≤ _
  rw [hsub]
  set θ : ℝ := 2 * Real.pi * x / T
  have hG₀_θ : G₀ θ = G x := by
    dsimp [G₀, θ]; congr 1; field_simp [hT_pos.ne', hpi_pos.ne']
  have hQ_θ : Q (x : AddCircle T) = Q₀ (θ : AddCircle (2 * Real.pi)) := by
    have hrepr := congr_arg (fun F : trigPolySubspace (2 * Real.pi) d ↦
      (F : C(AddCircle (2 * Real.pi), ℂ)) (θ : AddCircle (2 * Real.pi)))
      ((trigPolyBasis (T := 2 * Real.pi) d).sum_repr ⟨Q₀, hQ₀_mem⟩).symm
    simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, FunLike.coe_sum,
      FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      coe_trigPolyBasis] at hrepr
    rw [hrepr]
    simp only [Q, FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun k _ ↦ congrArg (c k * ·) ?_
    rw [fourier_coe_apply, fourier_coe_apply]
    congr 1
    dsimp [θ]
    have hT_c : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT_pos.ne'
    have hpi_c : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpi_pos.ne'
    push_cast at hpi_c ⊢
    field_simp [hT_c, hpi_c]
  rw [← hG₀_θ, hQ_θ]
  refine (hQ₀_err θ).trans_eq ?_
  have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hd_ne : ((d : ℝ) + 1) ≠ 0 := by positivity
  field_simp [hpi_ne, hd_ne]
  ring

end AddCircle

namespace Polynomial

/-- The **Favard falling product** `∏ j ∈ Finset.range k, ((d : ℝ) + 1 - (j : ℝ))`, equal to
`(d + 1) * d * ⋯ * (d + 2 - k)` when `k ≤ d + 1`. -/
def favardFallingProd (d k : ℕ) : ℝ :=
  ∏ j ∈ Finset.range k, ((d : ℝ) + 1 - (j : ℝ))

/-- Definitional unfolding of `Polynomial.favardFallingProd`. -/
theorem favardFallingProd_def (d k : ℕ) :
    favardFallingProd d k = ∏ j ∈ Finset.range k, ((d : ℝ) + 1 - (j : ℝ)) := by
  rfl

@[simp]
theorem favardFallingProd_zero (d : ℕ) : favardFallingProd d 0 = 1 := by
  simp [favardFallingProd]

@[simp]
theorem favardFallingProd_one (d : ℕ) : favardFallingProd d 1 = (d : ℝ) + 1 := by
  simp [favardFallingProd]

/-- Right-endpoint recurrence `favardFallingProd d (k + 1) = favardFallingProd d k * (d + 1 - k)`.
-/
theorem favardFallingProd_succ (d k : ℕ) :
    favardFallingProd d (k + 1) = favardFallingProd d k * ((d : ℝ) + 1 - (k : ℝ)) := by
  exact Finset.prod_range_succ _ k

/-- Shifted-degree recurrence
`favardFallingProd (d + 1) (k + 1) = ((d : ℝ) + 2) * favardFallingProd d k`. -/
theorem favardFallingProd_succ_succ (d k : ℕ) :
    favardFallingProd (d + 1) (k + 1) = ((d : ℝ) + 2) * favardFallingProd d k := by
  rw [favardFallingProd_def, Finset.prod_range_succ']
  have hshift : ∏ x ∈ Finset.range k, (((d + 1 : ℕ) : ℝ) + 1 - ((x + 1 : ℕ) : ℝ)) =
      favardFallingProd d k :=
    Finset.prod_congr rfl fun x _ ↦ by push_cast; ring
  rw [hshift]; push_cast; ring

/-- Strict positivity `0 < favardFallingProd d k` whenever `k ≤ d + 1`. -/
theorem favardFallingProd_pos {d k : ℕ} (hk : k ≤ d + 1) : 0 < favardFallingProd d k := by
  rw [favardFallingProd_def]
  refine Finset.prod_pos fun j hj ↦ ?_
  have hjd : (j : ℝ) < (d : ℝ) + 1 := by
    exact_mod_cast lt_of_lt_of_le (Finset.mem_range.mp hj) hk
  linarith

private lemma exists_poly_norm_sub_le_trigPoly {h : ℝ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hh : ContinuousOn h (Set.Icc (-1) 1)) {n : ℕ} {Q : C(AddCircle (2 * Real.pi), ℂ)}
    (hQ : Q ∈ AddCircle.trigPolySubspace (2 * Real.pi) n)
    (herr : ∀ θ : ℝ, ‖(h (Real.cos θ) : ℂ) - Q (θ : AddCircle (2 * Real.pi))‖ ≤ B) :
    ∃ p ∈ Polynomial.degreeLE ℝ n,
      ‖(⟨fun x ↦ h x.val, hh.comp_continuous continuous_subtypeVal fun x ↦ x.property⟩ :
          C(Set.Icc (-1 : ℝ) 1, ℝ)) - p.toContinuousMapOn (Set.Icc (-1) 1)‖ ≤ B := by
  let _ : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  let c := (AddCircle.trigPolyBasis (T := 2 * Real.pi) n).repr ⟨Q, hQ⟩
  let p : ℝ[X] := ∑ k : Finset.Icc (-(n : ℤ)) n, (c k).re • Polynomial.Chebyshev.T ℝ k.val.natAbs
  have hp_mem : p ∈ Polynomial.degreeLE ℝ n := by
    refine Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ ?_
    rw [Polynomial.mem_degreeLE, Polynomial.Chebyshev.degree_T, Int.natAbs_natCast]
    have := Finset.mem_Icc.mp k.property; exact_mod_cast (show k.val.natAbs ≤ n by omega)
  refine ⟨p, hp_mem, (ContinuousMap.norm_le _ hB).mpr fun x ↦ ?_⟩
  set θ : ℝ := Real.arccos x.val
  have hcosθ : Real.cos θ = x.val := Real.cos_arccos x.property.1 x.property.2
  have hQ_eval : ∀ φ : ℝ, Q (φ : AddCircle (2 * Real.pi)) =
      ∑ k : Finset.Icc (-(n : ℤ)) n, c k * Complex.exp ((k.val : ℂ) * (φ : ℂ) * Complex.I) := by
    intro φ
    have hrepr := congr_arg (fun F : AddCircle.trigPolySubspace (2 * Real.pi) n ↦
      (F : C(AddCircle (2 * Real.pi), ℂ)) (φ : AddCircle (2 * Real.pi)))
      ((AddCircle.trigPolyBasis (T := 2 * Real.pi) n).sum_repr ⟨Q, hQ⟩).symm
    simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, FunLike.coe_sum,
      FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      AddCircle.coe_trigPolyBasis] at hrepr
    rw [hrepr]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [AddCircle.fourier_coe_apply]; congr 2
    have hpi : (2 * (Real.pi : ℂ)) ≠ 0 := by exact_mod_cast (mul_pos two_pos Real.pi_pos).ne'
    push_cast; field_simp [hpi]
  have hp_cos : p.eval (Real.cos θ) =
      ((Q (θ : AddCircle (2 * Real.pi)) + Q ((-θ : ℝ) : AddCircle (2 * Real.pi))) / 2).re := by
    rw [hQ_eval θ, hQ_eval (-θ), ← Finset.sum_add_distrib, Finset.sum_div, Complex.re_sum]
    simp only [p, Polynomial.eval_finsetSum, Polynomial.eval_smul, smul_eq_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hT_cos : (Polynomial.Chebyshev.T ℝ k.val.natAbs).eval (Real.cos θ) =
        Real.cos ((k.val : ℝ) * θ) := by
      rw [Polynomial.Chebyshev.T_real_cos]
      rcases le_or_gt 0 k.val with hk0 | hk0
      · rw [show ((k.val.natAbs : ℤ) : ℝ) = (k.val : ℝ) by rw [Int.natAbs_of_nonneg hk0]]
      · rw [show ((k.val.natAbs : ℤ) : ℝ) = -(k.val : ℝ) by
          exact_mod_cast Int.ofNat_natAbs_of_nonpos hk0.le, neg_mul, Real.cos_neg]
    rw [hT_cos]
    have hexp_sum : (c k * Complex.exp ((k.val : ℂ) * (θ : ℂ) * Complex.I) +
          c k * Complex.exp ((k.val : ℂ) * ((-θ : ℝ) : ℂ) * Complex.I)) / 2 =
        c k * (Real.cos ((k.val : ℝ) * θ) : ℂ) := by
      rw [← mul_add, mul_div_assoc]; congr 1
      set ψ : ℂ := (((k.val : ℝ) * θ : ℝ) : ℂ)
      rw [Complex.ofReal_neg,
        show (k.val : ℂ) * (θ : ℂ) * Complex.I = ψ * Complex.I by dsimp [ψ]; push_cast; ring,
        show (k.val : ℂ) * -(θ : ℂ) * Complex.I = -ψ * Complex.I by dsimp [ψ]; push_cast; ring,
        Complex.ofReal_cos, show (((k.val : ℝ) * θ : ℝ) : ℂ) = ψ from rfl, Complex.cos]
    rw [hexp_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  have hf_sub : h x.val - p.eval x.val =
      ((((h (Real.cos θ) : ℂ) - Q (θ : AddCircle (2 * Real.pi))) +
        ((h (Real.cos (-θ)) : ℂ) - Q ((-θ : ℝ) : AddCircle (2 * Real.pi)))) / 2).re := by
    rw [← hcosθ, Real.cos_neg, hp_cos,
      show (((h (Real.cos θ) : ℂ) - Q (θ : AddCircle (2 * Real.pi))) +
          ((h (Real.cos θ) : ℂ) - Q ((-θ : ℝ) : AddCircle (2 * Real.pi)))) / 2 =
        (h (Real.cos θ) : ℂ) -
          (Q (θ : AddCircle (2 * Real.pi)) + Q ((-θ : ℝ) : AddCircle (2 * Real.pi))) / 2 by ring,
      Complex.sub_re, Complex.ofReal_re]
  simp only [sub_apply, ContinuousMap.coe_mk, Polynomial.toContinuousMapOn_apply,
    Polynomial.toContinuousMap_apply, Real.norm_eq_abs, hf_sub]
  refine ((Complex.abs_re_le_norm _).trans_eq (by rw [norm_div, Complex.norm_ofNat])).trans ?_
  exact (div_le_div_of_nonneg_right ((norm_add_le _ _).trans (add_le_add (herr θ) (herr (-θ))))
    two_pos.le).trans_eq (by ring)

/-- **Single-Derivative Algebraic Favard Inequality on `[-1, 1]`**: for every `d : ℕ` and every
`f : ℝ → ℝ` which is `C^1` on `Set.Icc (-1) 1` with `|derivWithin f (Set.Icc (-1) 1) x| ≤ M`
(`0 ≤ M`), the degree-`d` best uniform polynomial approximation error of `f` on `[-1, 1]` is
at most `π / (2 * (d + 1)) * M`. -/
theorem bestUniformError_le_favard (d : ℕ) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Set.Icc (-1) 1)) {M : ℝ} (hM : 0 ≤ M)
    (hderiv : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |derivWithin f (Set.Icc (-1) 1) x| ≤ M) :
    Polynomial.bestUniformError (-1) 1 d
      ⟨fun x ↦ f x.val, hf.continuousOn.comp_continuous continuous_subtypeVal fun x ↦ x.property⟩ ≤
      Real.pi / (2 * ((d : ℝ) + 1)) * M := by
  have hu : UniqueDiffOn ℝ (Set.Icc (-1 : ℝ) 1) := uniqueDiffOn_Icc (by norm_num)
  set G : ℝ → ℝ := fun θ ↦ f (Real.cos θ)
  have hper : Function.Periodic G (2 * Real.pi) := fun θ ↦ by simp [G, Real.cos_periodic θ]
  have hG_hasDeriv : ∀ θ : ℝ,
      HasDerivAt G (derivWithin f (Set.Icc (-1) 1) (Real.cos θ) * (-Real.sin θ)) θ := fun θ ↦ by
    have hdiff : DifferentiableOn ℝ f (Set.Icc (-1) 1) := hf.differentiableOn one_ne_zero
    have hdw := (hdiff (Real.cos θ) ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩).hasDerivWithinAt
    exact hdw.comp_hasDerivAt θ (Real.hasDerivAt_cos θ)
      (Eventually.of_forall fun s ↦ ⟨Real.neg_one_le_cos s, Real.cos_le_one s⟩)
  have hG_cd : ContDiff ℝ 1 G := contDiff_one_iff_deriv.mpr
    ⟨fun θ ↦ (hG_hasDeriv θ).differentiableAt, by
      have hcont_d : Continuous fun θ : ℝ ↦
          derivWithin f (Set.Icc (-1) 1) (Real.cos θ) * (-Real.sin θ) :=
        ((hf.continuousOn_derivWithin hu le_rfl).comp_continuous Real.continuous_cos
          fun θ ↦ ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩).mul Real.continuous_sin.neg
      exact hcont_d.congr fun θ ↦ ((hG_hasDeriv θ).deriv).symm⟩
  have hG_bd : ∀ θ : ℝ, |deriv G θ| ≤ M := fun θ ↦ by
    rw [(hG_hasDeriv θ).deriv, abs_mul, abs_neg]
    calc |derivWithin f (Set.Icc (-1) 1) (Real.cos θ)| * |Real.sin θ|
        ≤ M * 1 := mul_le_mul (hderiv (Real.cos θ) ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩)
            (Real.abs_sin_le_one θ) (abs_nonneg _) hM
      _ = M := mul_one M
  obtain ⟨Q, hQ_mem, hQ_err⟩ :=
    AddCircle.exists_mem_trigPolySubspace_sub_le_favard d hper hG_cd hG_bd
  obtain ⟨P, hP_mem, hP_err⟩ :=
    exists_poly_norm_sub_le_trigPoly (by positivity) hf.continuousOn hQ_mem hQ_err
  exact (Polynomial.bestUniformError_le_of_mem_degreeLE _ hP_mem).trans hP_err

private lemma exists_antideriv_degreeLE {d' : ℕ} {Q : ℝ[X]} (hQ : Q ∈ Polynomial.degreeLE ℝ d') :
    ∃ R ∈ Polynomial.degreeLE ℝ (d' + 1), ∀ x : ℝ, HasDerivAt (fun t ↦ R.eval t) (Q.eval x) x := by
  let R : ℝ[X] := ∑ j ∈ Finset.range (d' + 1),
    Polynomial.C (Q.coeff j / ((j : ℝ) + 1)) * Polynomial.X ^ (j + 1)
  have hR_mem : R ∈ Polynomial.degreeLE ℝ (d' + 1) := by
    rw [Polynomial.mem_degreeLE]
    refine Polynomial.degree_le_natDegree.trans (Nat.cast_le.mpr ?_)
    refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun j hj ↦ ?_)
    refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    rw [Polynomial.natDegree_X_pow]
    exact Nat.succ_le_succ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
  refine ⟨R, hR_mem, fun x ↦ ?_⟩
  have hQ_deg : Q.natDegree < d' + 1 :=
    Nat.lt_succ_of_le (Polynomial.natDegree_le_of_degree_le (Polynomial.mem_degreeLE.mp hQ))
  have hR_eval : ∀ t : ℝ, R.eval t =
      ∑ j ∈ Finset.range (d' + 1), (Q.coeff j / ((j : ℝ) + 1)) * t ^ (j + 1) := fun t ↦ by
    simp [R, Polynomial.eval_finsetSum]
  have hd_sum : HasDerivAt
      (fun t : ℝ ↦ ∑ j ∈ Finset.range (d' + 1), (Q.coeff j / ((j : ℝ) + 1)) * t ^ (j + 1))
      (∑ j ∈ Finset.range (d' + 1), Q.coeff j * x ^ j) x :=
    HasDerivAt.fun_sum fun j _ ↦ by
      have hj1 : ((j : ℝ) + 1) ≠ 0 := by positivity
      have hp := ((hasDerivAt_pow (j + 1) x).const_mul (Q.coeff j / ((j : ℝ) + 1)))
      refine hp.congr_deriv ?_
      push_cast; field_simp [hj1]
  rw [Polynomial.eval_eq_sum_range' hQ_deg x]
  exact hd_sum.congr_of_eventuallyEq (Eventually.of_forall hR_eval)

/-- **Higher-Derivative Algebraic Favard–Jackson Theorem on `[-1, 1]`**: for `k ≤ d + 1` and
`f ∈ C^k([-1, 1])` with `|iteratedDerivWithin k f (Set.Icc (-1) 1) x| ≤ M` (`0 ≤ M`), the
degree-`d` best uniform polynomial approximation error of `f` on `[-1, 1]` satisfies
`E_d(f; [-1, 1]) ≤ (π / 2) ^ k / favardFallingProd d k * M`. -/
theorem bestUniformError_le_iteratedDeriv_favard {d k : ℕ} (hk : k ≤ d + 1) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ k f (Set.Icc (-1) 1)) {M : ℝ} (hM : 0 ≤ M)
    (hderiv : ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      |iteratedDerivWithin k f (Set.Icc (-1) 1) x| ≤ M) :
    Polynomial.bestUniformError (-1) 1 d
      ⟨fun x ↦ f x.val, hf.continuousOn.comp_continuous continuous_subtypeVal fun x ↦ x.property⟩ ≤
      (Real.pi / 2) ^ k / favardFallingProd d k * M := by
  induction k generalizing d f with
  | zero =>
    simp only [pow_zero, favardFallingProd_zero, div_one, one_mul]
    refine (Polynomial.bestUniformError_le_norm (-1) 1 d _).trans ?_
    refine (ContinuousMap.norm_le _ hM).mpr fun x ↦ ?_
    simpa [Real.norm_eq_abs] using hderiv x.val x.property
  | succ k ih =>
    cases d with
    | zero =>
      have hk0 : k = 0 := by omega
      subst hk0
      have hf1 : ContDiffOn ℝ 1 f (Set.Icc (-1) 1) := by simpa using hf
      have hderiv1 : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |derivWithin f (Set.Icc (-1) 1) x| ≤ M := fun x hx ↦
        by simpa [iteratedDerivWithin_one] using hderiv x hx
      refine (bestUniformError_le_favard 0 hf1 hM hderiv1).trans_eq ?_
      simp [favardFallingProd_one]
    | succ d' =>
      set s := Set.Icc (-1 : ℝ) 1
      have hu : UniqueDiffOn ℝ s := uniqueDiffOn_Icc (by norm_num)
      set g := derivWithin f s
      have hg_cd : ContDiffOn ℝ k g s := hf.derivWithin hu (by norm_cast)
      have hg_bd : ∀ x ∈ s, |iteratedDerivWithin k g s x| ≤ M := fun x hx ↦ by
        rw [← iteratedDerivWithin_succ']
        exact hderiv x hx
      have hk' : k ≤ d' + 1 := by omega
      set g_cont : C(s, ℝ) :=
        ⟨fun x ↦ g x.val, hg_cd.continuousOn.comp_continuous continuous_subtypeVal fun x ↦
            x.property⟩
      obtain ⟨Q, hQ_mem, hQ_err⟩ := Polynomial.exists_bestUniformApproximant (-1) 1 d' g_cont
      set M' : ℝ := (Real.pi / 2) ^ k / favardFallingProd d' k * M
      have hM'_nonneg : 0 ≤ M' :=
        mul_nonneg (div_nonneg (by positivity) (favardFallingProd_pos hk').le) hM
      have hQ_le : ‖g_cont - Q.toContinuousMapOn s‖ ≤ M' :=
        hQ_err.trans_le (ih hk' hg_cd hg_bd)
      obtain ⟨R, hR_mem, hR_deriv⟩ := exists_antideriv_degreeLE hQ_mem
      set h : ℝ → ℝ := fun x ↦ f x - R.eval x
      have hf1 : ContDiffOn ℝ 1 f s :=
        hf.of_le (by norm_cast; exact Nat.le_add_left 1 k)
      have hR_cd : ContDiffOn ℝ 1 (fun x ↦ R.eval x) s :=
        (by simpa using R.contDiff_aeval (𝕜 := ℝ) 1 : ContDiff ℝ 1 (fun x ↦ R.eval x)).contDiffOn
      have hh_cd : ContDiffOn ℝ 1 h s := hf1.sub hR_cd
      have hh_bd : ∀ x ∈ s, |derivWithin h s x| ≤ M' := fun x hx ↦ by
        have hdf : DifferentiableWithinAt ℝ f s x := hf1.differentiableOn one_ne_zero x hx
        have hdR : HasDerivWithinAt (fun t ↦ R.eval t) (Q.eval x) s x :=
          (hR_deriv x).hasDerivWithinAt
        have hsub_dw : HasDerivWithinAt h (g x - Q.eval x) s x := (hdf.hasDerivWithinAt).sub hdR
        rw [hsub_dw.derivWithin (hu x hx)]
        have hpt := ContinuousMap.norm_coe_le_norm (g_cont - Q.toContinuousMapOn s) ⟨x, hx⟩
        simpa [g_cont, Real.norm_eq_abs] using hpt.trans hQ_le
      set h_cont : C(s, ℝ) :=
        ⟨fun x ↦ h x.val, hh_cd.continuousOn.comp_continuous continuous_subtypeVal fun x ↦
            x.property⟩
      set f_cont : C(s, ℝ) :=
        ⟨fun x ↦ f x.val, hf.continuousOn.comp_continuous continuous_subtypeVal fun x ↦ x.property⟩
      obtain ⟨P, hP_mem, hP_err⟩ := Polynomial.exists_bestUniformApproximant (-1) 1 (d' + 1) h_cont
      have hshift_err : Polynomial.bestUniformError (-1) 1 (d' + 1) f_cont ≤
          Polynomial.bestUniformError (-1) 1 (d' + 1) h_cont := by
        refine (Polynomial.bestUniformError_le_of_mem_degreeLE f_cont
          (add_mem hP_mem hR_mem)).trans ?_
        have heq : f_cont - (P + R).toContinuousMapOn s = h_cont - P.toContinuousMapOn s := by
          ext x; simp [f_cont, h_cont, h]; ring
        rw [heq, hP_err]
      refine hshift_err.trans ((bestUniformError_le_favard (d' + 1) hh_cd hM'_nonneg hh_bd).trans_eq
        ?_)
      rw [favardFallingProd_succ_succ, pow_succ]
      have hfp_ne : favardFallingProd d' k ≠ 0 := (favardFallingProd_pos hk').ne'
      have hd2_ne : (d' : ℝ) + 2 ≠ 0 := by positivity
      dsimp [M']
      push_cast
      field_simp [hfp_ne, hd2_ne]
      ring

/-- **Attained-Polynomial Algebraic Favard–Jackson Corollary**: under the hypotheses of
`Polynomial.bestUniformError_le_iteratedDeriv_favard`, there exists an algebraic polynomial
`P ∈ Polynomial.degreeLE ℝ d` satisfying
`|f x - P.eval x| ≤ (π / 2) ^ k / favardFallingProd d k * M` for every `x ∈ Set.Icc (-1 : ℝ) 1`. -/
theorem exists_degreeLE_sup_sub_le_iteratedDeriv_favard {d k : ℕ} (hk : k ≤ d + 1) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ k f (Set.Icc (-1) 1)) {M : ℝ} (hM : 0 ≤ M)
    (hderiv : ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      |iteratedDerivWithin k f (Set.Icc (-1) 1) x| ≤ M) :
    ∃ P ∈ Polynomial.degreeLE ℝ d, ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      |f x - P.eval x| ≤ (Real.pi / 2) ^ k / favardFallingProd d k * M := by
  set f_cont : C(Set.Icc (-1 : ℝ) 1, ℝ) :=
    ⟨fun x ↦ f x.val, hf.continuousOn.comp_continuous continuous_subtypeVal fun x ↦ x.property⟩
  obtain ⟨P, hP_mem, hP_err⟩ := Polynomial.exists_bestUniformApproximant (-1) 1 d f_cont
  have hfav := bestUniformError_le_iteratedDeriv_favard hk hf hM hderiv
  refine ⟨P, hP_mem, fun x hx ↦ ?_⟩
  have hpt := ContinuousMap.norm_coe_le_norm
    (f_cont - P.toContinuousMapOn (Set.Icc (-1 : ℝ) 1)) ⟨x, hx⟩
  simpa [f_cont, Real.norm_eq_abs] using hpt.trans (hP_err.trans_le hfav)

/-- **Non-degenerate benchmark witness at `d = 0`**: for `f(x) = x` on `Set.Icc (-1 : ℝ) 1`,
`bestUniformError (-1) 1 0` equals `1` and satisfies Favard's `k = 1` bound `1 ≤ π / 2`. -/
theorem bestUniformError_Icc_X_le_favard_zero :
    Polynomial.bestUniformError (-1) 1 0
      (Polynomial.X.toContinuousMapOn (Set.Icc (-1 : ℝ) 1)) = 1 ∧
      Polynomial.bestUniformError (-1) 1 0
        (Polynomial.X.toContinuousMapOn (Set.Icc (-1 : ℝ) 1)) ≤ Real.pi / 2 := by
  refine ⟨Polynomial.bestUniformError_Icc_X_zero, ?_⟩
  have hu : UniqueDiffOn ℝ (Set.Icc (-1 : ℝ) 1) := uniqueDiffOn_Icc (by norm_num)
  have hcd : ContDiffOn ℝ 1 (fun x : ℝ ↦ x) (Set.Icc (-1 : ℝ) 1) := contDiffOn_id
  have hfav := bestUniformError_le_favard 0 hcd zero_le_one fun x hx ↦ by
    have hd : HasDerivWithinAt (fun t : ℝ ↦ t) 1 (Set.Icc (-1 : ℝ) 1) x :=
      hasDerivWithinAt_id x (Set.Icc (-1 : ℝ) 1)
    rw [hd.derivWithin (hu x hx), abs_one]
  have heq : (⟨fun x : Set.Icc (-1 : ℝ) 1 ↦ x.val,
      hcd.continuousOn.comp_continuous continuous_subtypeVal fun x ↦ x.property⟩ :
      C(Set.Icc (-1 : ℝ) 1, ℝ)) = Polynomial.X.toContinuousMapOn (Set.Icc (-1 : ℝ) 1) := by
    ext x; simp
  rw [heq] at hfav
  refine hfav.trans_eq ?_
  push_cast
  ring

end Polynomial
