module

public import PaperLib.Analysis.Complex.LogarithmicCapacity.Basic
public import PaperLib.Analysis.Complex.LogarithmicCapacity.ExteriorCapacity
public import PaperLib.NumericalAnalysis.Approximation.Joukowsky
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Affine.Isometry

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Symmetries, Bernstein Ellipses, and Two-Disc Logarithmic Capacity Bounds

This module establishes complex-conjugation and Euclidean plane isometry invariance of logarithmic
capacity `Complex.logCapacity` via Mathlib's canonical isometric identification
`Complex.orthonormalBasisOneI.repr.symm : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ`, computes the exact
logarithmic capacity of closed Bernstein ellipses `bernsteinEllipse` and arbitrary open or
closed coordinate-aligned ellipses, and proves the Blaschke reflection capacity lower bound for two
disjoint closed unit discs.

## Main declarations

* `Complex.logCapacity_image_conj`: invariance of `Complex.logCapacity` under complex conjugation.
* `Complex.logCapacity_image_affineIsometryEquiv`: invariance of `Complex.logCapacity` under all
  affine isometries of `EuclideanSpace ℝ (Fin 2)`.
* `Complex.logCapacity_closure_bernsteinEllipse`: exact formula `ρ / 2` for the logarithmic
  capacity of the closed Bernstein ellipse `closure (bernsteinEllipse ρ)` when `1 < ρ`.
* `Complex.logCapacity_ellipse`, `Complex.logCapacity_closure_ellipse`: exact formula
  `(a₁ + a₂) / 2` for the logarithmic capacity of an open or closed ellipse with positive
  semi-axes `a₁, a₂`.
* `Complex.sqrt_norm_sub_div_two_le_logCapacity_closedBall_union`: lower bound
  `Real.sqrt (‖z₁ - z₂‖ / 2) ≤ logCapacity (Metric.closedBall z₁ 1 ∪ Metric.closedBall z₂ 1)` for
  `2 ≤ ‖z₁ - z₂‖`.

## References

* Michiel van den Berg, Andrea Malchiodi, *On some variational problems involving capacity,
  torsional rigidity, perimeter and measure*, arXiv:2109.04915 (2021) (source licensed under CC
  BY 4.0).
-/

public section

open Bornology Filter Metric Polynomial Set
open scoped ComplexConjugate Real Topology

namespace Complex

/-! ### Part 1: Private polynomial and real-isometry helpers -/

section Helpers

private lemma exists_prod_X_sub_C_of_monic :
    ∀ {n : ℕ} {P : ℂ[X]}, P.Monic → P.natDegree = n →
      ∃ ξ : Fin n → ℂ, P = ∏ i : Fin n, (X - C (ξ i))
  | 0, _, hP, hdeg => ⟨Fin.elim0, by simpa using eq_one_of_monic_natDegree_zero hP hdeg⟩
  | n + 1, P, hP, hdeg => by
    have hdeg_pos : 0 < P.degree := by
      rw [degree_eq_natDegree hP.ne_zero, hdeg]
      exact Nat.cast_pos.mpr (Nat.succ_pos n)
    obtain ⟨w, hw⟩ := Complex.exists_root hdeg_pos
    obtain ⟨Q, hPQ⟩ := dvd_iff_isRoot.mpr hw
    have hmon_w : (X - C w : ℂ[X]).Monic := monic_X_sub_C w
    have hQ_mon : Q.Monic := hmon_w.of_mul_monic_left (hPQ ▸ hP)
    have hQ_deg : Q.natDegree = n := by
      have h1 : P.natDegree = (X - C w).natDegree + Q.natDegree := by
        rw [hPQ, hmon_w.natDegree_mul hQ_mon]
      rw [hdeg, natDegree_X_sub_C] at h1
      omega
    obtain ⟨ξ, rfl⟩ := exists_prod_X_sub_C_of_monic hQ_mon hQ_deg
    exact ⟨Fin.snoc ξ w, by rw [Fin.prod_univ_castSucc]; simp [hPQ, mul_comm]⟩

private lemma chebyshevNumber_image_conj (n : ℕ) (A : Set ℂ) :
    chebyshevNumber n (starRingEnd ℂ '' A) = chebyshevNumber n A := by
  classical
  have hne_iff : (starRingEnd ℂ '' A).Nonempty ↔ A.Nonempty := Set.image_nonempty
  have hbdd_iff : IsBounded (starRingEnd ℂ '' A) ↔ IsBounded A := by
    constructor
    · intro h
      have himg : A = starRingEnd ℂ '' (starRingEnd ℂ '' A) := by
        ext z
        simp only [mem_image]
        refine ⟨fun hz ↦ ⟨conj z, ⟨z, hz, rfl⟩, conj_conj z⟩, ?_⟩
        rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
        simpa [conj_conj] using hw
      rw [himg]
      exact Complex.isometry_conj.lipschitzWith.isBounded_image h
    · exact Complex.isometry_conj.lipschitzWith.isBounded_image
  have hset :
      {r : ℝ | 0 ≤ r ∧ ∃ P : ℂ[X], P.Monic ∧ P.natDegree = n ∧
          ∀ z ∈ starRingEnd ℂ '' A, ‖P.eval z‖ ≤ r} =
        {r : ℝ | 0 ≤ r ∧ ∃ P : ℂ[X], P.Monic ∧ P.natDegree = n ∧ ∀ z ∈ A, ‖P.eval z‖ ≤ r} := by
    ext r
    refine and_congr_right fun _ ↦ ?_
    constructor
    · rintro ⟨P, hPm, hPd, hPb⟩
      refine ⟨P.map (starRingEnd ℂ), hPm.map (starRingEnd ℂ), ?_, fun z hz ↦ ?_⟩
      · rw [natDegree_map_eq_of_injective (starRingEnd ℂ).injective, hPd]
      · have hev : (P.map (starRingEnd ℂ)).eval z =
            starRingEnd ℂ (P.eval (starRingEnd ℂ z)) := by
          conv_lhs => arg 1; rw [← conj_conj z]
          exact eval_map_apply (starRingEnd ℂ) (starRingEnd ℂ z)
        rw [hev, Complex.norm_conj]
        exact hPb (starRingEnd ℂ z) ⟨z, hz, rfl⟩
    · rintro ⟨P, hPm, hPd, hPb⟩
      refine ⟨P.map (starRingEnd ℂ), hPm.map (starRingEnd ℂ), ?_, ?_⟩
      · rw [natDegree_map_eq_of_injective (starRingEnd ℂ).injective, hPd]
      · rintro _ ⟨z, hz, rfl⟩
        rw [eval_map_apply, Complex.norm_conj]
        exact hPb z hz
  rw [chebyshevNumber_def, chebyshevNumber_def, hne_iff, hbdd_iff, hset]

private lemma linearIsometry_complex_cases (T : ℂ →ₗᵢ[ℝ] ℂ) :
    ∃ u : ℂ, ‖u‖ = 1 ∧
      ((∀ z : ℂ, T z = u * z) ∨ (∀ z : ℂ, T z = u * starRingEnd ℂ z)) := by
  let u : ℂ := T 1
  let v : ℂ := T I
  have hu : ‖u‖ = 1 := by simp [u, T.norm_map]
  have hv : ‖v‖ = 1 := by simp [v, T.norm_map]
  have hu_ne : u ≠ 0 := norm_ne_zero_iff.mp (hu.symm ▸ one_ne_zero)
  have huv_sq : ‖u + v‖ ^ 2 = 2 := by
    have hsum : u + v = T (1 + I) := (T.map_add 1 I).symm
    rw [hsum, T.norm_map, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    norm_num
  let w : ℂ := v * u⁻¹
  have hw_norm : ‖w‖ = 1 := by simp [w, hv, hu]
  have hw_nsq : w.re ^ 2 + w.im ^ 2 = 1 := by
    have h : normSq w = ‖w‖ ^ 2 := normSq_eq_norm_sq w
    rw [hw_norm, one_pow, normSq_apply] at h
    nlinarith
  have h1w_sq : ‖1 + w‖ ^ 2 = 2 := by
    have hmul : (1 + w) * u = u + v := by
      dsimp only [w]
      rw [add_mul, one_mul, mul_assoc, inv_mul_cancel₀ hu_ne, mul_one, add_comm]
    have hnorm : ‖1 + w‖ = ‖u + v‖ := by
      have h1 := congrArg Norm.norm hmul
      rw [norm_mul, hu, mul_one] at h1
      exact h1
    rw [hnorm, huv_sq]
  have h1w_expand : ‖1 + w‖ ^ 2 = (1 + w.re) ^ 2 + w.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp
    ring
  have hw_re : w.re = 0 := by linarith [h1w_sq, h1w_expand, hw_nsq]
  have hw_im_sq : w.im ^ 2 = 1 := by nlinarith [hw_re, hw_nsq]
  have hw_im : w.im = 1 ∨ w.im = -1 := sq_eq_one_iff.mp hw_im_sq
  have hTz_expand : ∀ z : ℂ, T z = (z.re : ℂ) * u + (z.im : ℂ) * v := fun z ↦ by
    have hz : z = z.re • (1 : ℂ) + z.im • I := by
      rw [Complex.real_smul, Complex.real_smul, mul_one, Complex.re_add_im]
    conv_lhs => rw [hz]
    rw [T.map_add, T.map_smul, T.map_smul, Complex.real_smul, Complex.real_smul]
  refine ⟨u, hu, ?_⟩
  rcases hw_im with him | him
  · have hwI : w = I := Complex.ext hw_re him
    have hvI : v = u * I := by
      calc v = w * u := by dsimp only [w]; rw [mul_assoc, inv_mul_cancel₀ hu_ne, mul_one]
        _ = u * I := by rw [hwI, mul_comm]
    left
    intro z
    rw [hTz_expand z, hvI]
    calc (z.re : ℂ) * u + (z.im : ℂ) * (u * I)
        = u * ((z.re : ℂ) + (z.im : ℂ) * I) := by ring
      _ = u * z := by rw [Complex.re_add_im]
  · have hwI : w = -I := Complex.ext (by simpa using hw_re) (by simpa using him)
    have hvI : v = -(u * I) := by
      calc v = w * u := by dsimp only [w]; rw [mul_assoc, inv_mul_cancel₀ hu_ne, mul_one]
        _ = -(u * I) := by rw [hwI]; ring
    right
    intro z
    rw [hTz_expand z, hvI]
    have hconj : starRingEnd ℂ z = (z.re : ℂ) - (z.im : ℂ) * I := by
      apply Complex.ext <;> simp
    rw [hconj]
    ring

private lemma isBounded_bernsteinEllipse (ρ : ℝ) : IsBounded (bernsteinEllipse ρ) := by
  by_cases hρ : 1 < ρ
  · refine (isBounded_closedBall (x := (0 : ℂ)) (r := ρ)).subset ?_
    rw [bernsteinEllipse_def]
    rintro _ ⟨z, ⟨hz1, hz2⟩, rfl⟩
    rw [mem_closedBall_zero_iff, joukowsky_def, norm_div, Complex.norm_ofNat]
    have hρ0 : 0 < ρ := zero_lt_one.trans hρ
    have hz_pos : 0 < ‖z‖ := (inv_pos.mpr hρ0).trans hz1
    have hinv_le : ‖z⁻¹‖ ≤ ρ := by
      rw [norm_inv]
      exact ((inv_lt_comm₀ hρ0 hz_pos).mp hz1).le
    calc ‖z + z⁻¹‖ / 2
        ≤ (‖z‖ + ‖z⁻¹‖) / 2 := div_le_div_of_nonneg_right (norm_add_le z z⁻¹) (by norm_num)
      _ ≤ (ρ + ρ) / 2 := by linarith
      _ = ρ := by ring
  · push Not at hρ
    rw [bernsteinEllipse_eq_empty_of_le_one hρ]
    exact isBounded_empty

private lemma mem_closure_bernsteinEllipse_of_norm_eq_inv {ρ : ℝ} (hρ : 1 < ρ) {w : ℂ}
    (hw : ‖w‖ = ρ⁻¹) : joukowsky w ∈ closure (bernsteinEllipse ρ) := by
  have hρ0 : 0 < ρ := zero_lt_one.trans hρ
  have hw_ne : w ≠ 0 := norm_ne_zero_iff.mp (hw ▸ (inv_pos.mpr hρ0).ne')
  let s : ℕ → ℝ := fun j ↦ 1 + (ρ ^ 2 - 1) / ((j : ℝ) + 2)
  have hs_mem : ∀ j : ℕ, joukowsky (((s j : ℝ) : ℂ) * w) ∈ bernsteinEllipse ρ := fun j ↦ by
    have hj_gt : (1 : ℝ) < (j : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) j]
    have hρ2 : 0 < ρ ^ 2 - 1 := sub_pos.mpr (by nlinarith)
    have hs_gt : 1 < s j := lt_add_of_pos_right 1 (div_pos hρ2 (by positivity))
    have hs_lt : s j < ρ ^ 2 := by
      have hdiv : (ρ ^ 2 - 1) / ((j : ℝ) + 2) < ρ ^ 2 - 1 := div_lt_self hρ2 hj_gt
      linarith
    have hnorm : ‖((s j : ℝ) : ℂ) * w‖ = s j * ρ⁻¹ := by
      rw [norm_mul, norm_real, Real.norm_of_nonneg (zero_lt_one.trans hs_gt).le, hw]
    refine joukowsky_mem_bernsteinEllipse ?_ ?_
    · rw [hnorm]
      exact lt_mul_of_one_lt_left (inv_pos.mpr hρ0) hs_gt
    · rw [hnorm]
      calc s j * ρ⁻¹ < ρ ^ 2 * ρ⁻¹ := mul_lt_mul_of_pos_right hs_lt (inv_pos.mpr hρ0)
        _ = ρ := by field_simp [hρ0.ne']
  have hs_lim : Tendsto s atTop (𝓝 1) := by
    have h0 : Tendsto (fun j : ℕ ↦ (ρ ^ 2 - 1) / ((j : ℝ) + 2)) atTop (𝓝 0) := by
      have hdiv : Tendsto (fun j : ℕ ↦ ((j : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp
          ((tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop))
      simpa [div_eq_mul_inv] using tendsto_const_nhds.mul hdiv
    simpa [s] using tendsto_const_nhds.add h0
  have hz_lim : Tendsto (fun j : ℕ ↦ ((s j : ℝ) : ℂ) * w) atTop (𝓝 w) := by
    simpa using (Complex.continuous_ofReal.continuousAt.tendsto.comp hs_lim).mul tendsto_const_nhds
  exact mem_closure_of_tendsto ((differentiableAt_joukowsky hw_ne).continuousAt.tendsto.comp hz_lim)
    (Eventually.of_forall hs_mem)

private lemma prod_max_one_norm_sub_le_of_forall_sphere {n : ℕ} {P : ℂ[X]} {ζ : Fin n → ℂ}
    (hP : P = ∏ i : Fin n, (X - C (ζ i))) (c : ℂ) {r : ℝ}
    (hb : ∀ z ∈ Metric.sphere c 1, ‖P.eval z‖ ≤ r) :
    ∏ i : Fin n, max 1 ‖ζ i - c‖ ≤ r := by
  classical
  let S : Finset (Fin n) := Finset.univ.filter fun i ↦ ‖ζ i - c‖ < 1
  let Q : ℂ[X] :=
    (∏ i ∈ S, (1 - C (conj (ζ i - c)) * (X - C c))) *
      (∏ i ∈ Sᶜ, (X - C (ζ i)))
  have hQ_eval_c : ‖Q.eval c‖ = ∏ i : Fin n, max 1 ‖ζ i - c‖ := by
    have h1 : (∏ i ∈ S, (1 - C (conj (ζ i - c)) * (X - C c))).eval c = 1 := by
      rw [eval_prod]
      exact Finset.prod_eq_one fun i _ ↦ by simp
    have h2 : ‖(∏ i ∈ Sᶜ, (X - C (ζ i))).eval c‖ = ∏ i ∈ Sᶜ, ‖ζ i - c‖ := by
      rw [eval_prod, norm_prod]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      simp [norm_sub_rev]
    rw [eval_mul, norm_mul, h1, norm_one, one_mul, h2, ← Finset.prod_filter_mul_prod_filter_not
      Finset.univ (fun i : Fin n ↦ ‖ζ i - c‖ < 1) (fun i ↦ max 1 ‖ζ i - c‖)]
    have hS : (∏ i ∈ S, max 1 ‖ζ i - c‖) = 1 := Finset.prod_eq_one fun i hi ↦
      max_eq_left (Finset.mem_filter.mp hi).2.le
    have hSc : (∏ i ∈ Sᶜ, max 1 ‖ζ i - c‖) = ∏ i ∈ Sᶜ, ‖ζ i - c‖ := by
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      have hge : 1 ≤ ‖ζ i - c‖ := by simpa [S] using hi
      exact max_eq_right hge
    have hSc_eq : Finset.univ.filter (fun i : Fin n ↦ ¬‖ζ i - c‖ < 1) = Sᶜ := by
      ext i; simp [S]
    change ∏ i ∈ Sᶜ, ‖ζ i - c‖ =
      (∏ i ∈ S, max 1 ‖ζ i - c‖) *
        (∏ i ∈ Finset.univ.filter (fun i ↦ ¬‖ζ i - c‖ < 1), max 1 ‖ζ i - c‖)
    rw [hSc_eq, hS, one_mul, hSc]
  have hQ_sphere : ∀ z ∈ Metric.sphere c 1, ‖Q.eval z‖ ≤ r := fun z hz ↦ by
    have hzc : ‖z - c‖ = 1 := mem_sphere_iff_norm.mp hz
    have hmul_conj : (z - c) * conj (z - c) = 1 := by
      rw [mul_conj, normSq_eq_norm_sq, hzc, one_pow, ofReal_one]
    have hrefl : ∀ i : Fin n, ‖1 - conj (ζ i - c) * (z - c)‖ = ‖z - ζ i‖ := fun i ↦ by
      have hid : 1 - conj (ζ i - c) * (z - c) = (z - c) * conj (z - ζ i) := by
        calc 1 - conj (ζ i - c) * (z - c)
            = (z - c) * conj (z - c) - (z - c) * conj (ζ i - c) := by rw [hmul_conj]; ring
          _ = (z - c) * (conj (z - c) - conj (ζ i - c)) := by ring
          _ = (z - c) * conj ((z - c) - (ζ i - c)) := by rw [← map_sub]
          _ = (z - c) * conj (z - ζ i) := by ring_nf
      rw [hid, norm_mul, hzc, one_mul, Complex.norm_conj]
    have hQ_eq : ‖Q.eval z‖ = ‖P.eval z‖ := by
      rw [eval_mul, norm_mul, eval_prod, norm_prod, eval_prod, norm_prod]
      have hS_eq : (∏ i ∈ S, ‖(1 - C (conj (ζ i - c)) * (X - C c)).eval z‖) =
          ∏ i ∈ S, ‖z - ζ i‖ := by
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        simp only [eval_sub, eval_one, eval_mul, eval_C, eval_X]
        exact hrefl i
      have hSc_eq : (∏ i ∈ Sᶜ, ‖(X - C (ζ i)).eval z‖) = ∏ i ∈ Sᶜ, ‖z - ζ i‖ := by
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        simp
      rw [hS_eq, hSc_eq, ← Finset.prod_union (disjoint_compl_right : Disjoint S Sᶜ),
        Finset.union_compl, hP, eval_prod, norm_prod]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      simp
    exact hQ_eq.le.trans (hb z hz)
  rw [← hQ_eval_c]
  exact Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
    ⟨Q.differentiable.differentiableOn, Q.continuous.continuousOn⟩
    (fun z hz ↦ hQ_sphere z (frontier_ball_subset_sphere hz))
    (subset_closure (mem_ball_self zero_lt_one))

end Helpers

/-! ### Part 2: Conjugation invariance and planar Euclidean isometry invariance -/

section Symmetries

/-- Complex conjugation preserves logarithmic capacity of bounded planar sets:
`logCapacity (starRingEnd ℂ '' A) = logCapacity A`. -/
theorem logCapacity_image_conj {A : Set ℂ} (hA : Bornology.IsBounded A) :
    logCapacity (starRingEnd ℂ '' A) = logCapacity A := by
  have hbdd_conj : IsBounded (starRingEnd ℂ '' A) :=
    Complex.isometry_conj.lipschitzWith.isBounded_image hA
  classical
  rw [logCapacity_def, logCapacity_def]
  simp only [hbdd_conj, hA, ↓reduceIte]
  simp_rw [chebyshevNumber_image_conj]

/-- Logarithmic capacity is invariant under arbitrary affine isometries of
`EuclideanSpace ℝ (Fin 2)` transported to `ℂ` via `Complex.orthonormalBasisOneI.repr.symm`. -/
theorem logCapacity_image_affineIsometryEquiv
    (g : EuclideanSpace ℝ (Fin 2) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2))
    {A : Set (EuclideanSpace ℝ (Fin 2))} (hA : Bornology.IsBounded A) :
    logCapacity (Complex.orthonormalBasisOneI.repr.symm '' (g '' A)) =
      logCapacity (Complex.orthonormalBasisOneI.repr.symm '' A) := by
  let e := Complex.orthonormalBasisOneI.repr.symm
  let T : ℂ ≃ₗᵢ[ℝ] ℂ := e.symm.trans (g.linearIsometryEquiv.trans e)
  let b : ℂ := e (g 0)
  have hg_eq : ∀ x : EuclideanSpace ℝ (Fin 2), e (g x) = b + T (e x) := fun x ↦ by
    have hmap : g x = g.linearIsometryEquiv x + g 0 := by
      simpa [vadd_eq_add] using g.map_vadd 0 x
    rw [hmap, e.map_add, add_comm]
    simp [T, b]
  have himg : e '' (g '' A) = (b + ·) '' (T '' (e '' A)) := by
    ext w
    simp only [mem_image]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨T (e x), ⟨e x, ⟨x, hx, rfl⟩, rfl⟩, (hg_eq x).symm⟩
    · rintro ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩
      exact ⟨g x, ⟨x, hx, rfl⟩, hg_eq x⟩
  have hB : IsBounded (e '' A) := e.lipschitzWith.isBounded_image hA
  have hTB : IsBounded (T '' (e '' A)) := T.lipschitzWith.isBounded_image hB
  rw [himg, logCapacity_image_add_left b hTB]
  obtain ⟨u, hu, hcases⟩ := linearIsometry_complex_cases T.toLinearIsometry
  rcases hcases with hmul | hconj
  · have hmul' : ∀ z : ℂ, T z = u * z := hmul
    have himgT : T '' (e '' A) = (u * ·) '' (e '' A) := by
      ext w
      simp only [mem_image]
      constructor
      · rintro ⟨z, hz, rfl⟩; exact ⟨z, hz, (hmul' z).symm⟩
      · rintro ⟨z, hz, rfl⟩; exact ⟨z, hz, hmul' z⟩
    rw [himgT, logCapacity_image_mul_left u hB, hu, one_mul]
  · have hconj' : ∀ z : ℂ, T z = u * starRingEnd ℂ z := hconj
    have himgT : T '' (e '' A) = (u * ·) '' (starRingEnd ℂ '' (e '' A)) := by
      ext w
      simp only [mem_image]
      constructor
      · rintro ⟨z, hz, rfl⟩; exact ⟨conj z, ⟨z, hz, rfl⟩, (hconj' z).symm⟩
      · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; exact ⟨z, hz, hconj' z⟩
    rw [himgT,
      logCapacity_image_mul_left u (Complex.isometry_conj.lipschitzWith.isBounded_image hB),
      hu, one_mul, logCapacity_image_conj hB]

end Symmetries

/-! ### Part 3: Logarithmic capacity of Bernstein ellipses and general ellipses -/

section Ellipses

/-- Exact logarithmic capacity of the closed Bernstein ellipse: for every `ρ > 1`,
`logCapacity (closure (bernsteinEllipse ρ)) = ρ / 2`. -/
theorem logCapacity_closure_bernsteinEllipse {ρ : ℝ} (hρ : 1 < ρ) :
    logCapacity (closure (bernsteinEllipse ρ)) = ρ / 2 := by
  have hρ0 : 0 < ρ := zero_lt_one.trans hρ
  have hB_bdd : IsBounded (bernsteinEllipse ρ) := isBounded_bernsteinEllipse ρ
  have hK_bdd : IsBounded (closure (bernsteinEllipse ρ)) := hB_bdd.closure
  have hK_comp : IsCompact (closure (bernsteinEllipse ρ)) :=
    isCompact_of_isClosed_isBounded isClosed_closure hK_bdd
  have hK_ne : (closure (bernsteinEllipse ρ)).Nonempty :=
    ⟨0, subset_closure (zero_mem_bernsteinEllipse hρ)⟩
  refine le_antisymm ?_ ?_
  · rw [logCapacity_closure]
    have hbound_m : ∀ m : ℕ,
        logCapacity (bernsteinEllipse ρ) ≤ (2 * (ρ / 2) ^ (m + 1)) ^ (((m + 1 : ℕ) : ℝ)⁻¹) := by
      intro m
      let n : ℕ := m + 1
      let P : ℂ[X] := C ((2⁻¹ : ℂ) ^ m) * Polynomial.Chebyshev.T ℂ (n : ℤ)
      have hc_ne : ((2⁻¹ : ℂ) ^ m) ≠ 0 := pow_ne_zero m (inv_ne_zero two_ne_zero)
      have hT_deg : (Polynomial.Chebyshev.T ℂ (n : ℤ)).natDegree = n := by
        rw [Polynomial.Chebyshev.natDegree_T]
        rfl
      have hT_lc : (Polynomial.Chebyshev.T ℂ (n : ℤ)).leadingCoeff = 2 ^ m := by
        rw [Polynomial.Chebyshev.leadingCoeff_T]
        have hsub : (n : ℤ).natAbs - 1 = m := by dsimp [n]; omega
        rw [hsub]
      have hP_deg : P.natDegree = n := by rw [natDegree_C_mul hc_ne, hT_deg]
      have hP_mon : P.Monic := by
        rw [Monic, leadingCoeff_mul, leadingCoeff_C, hT_lc, ← mul_pow,
          inv_mul_cancel₀ two_ne_zero, one_pow]
      have hle := logCapacity_le_of_monic hB_bdd hP_mon (by omega)
        (show 0 ≤ 2 * (ρ / 2) ^ n by positivity) ?_
      · rwa [hP_deg] at hle
      · rw [bernsteinEllipse_def]
        rintro _ ⟨z, ⟨hz1, hz2⟩, rfl⟩
        have hz_pos : 0 < ‖z‖ := (inv_pos.mpr hρ0).trans hz1
        have hz_ne : z ≠ 0 := norm_ne_zero_iff.mp hz_pos.ne'
        have hz_inv_le : ‖z⁻¹‖ ≤ ρ := by
          rw [norm_inv]
          exact ((inv_lt_comm₀ hρ0 hz_pos).mp hz1).le
        rw [eval_mul, eval_C, eval_chebyshevT_joukowsky hz_ne (n : ℤ), norm_mul, norm_pow,
          norm_inv, Complex.norm_ofNat]
        have hpow_sum : ‖(z ^ (n : ℤ) + z ^ (-(n : ℤ))) / 2‖ ≤ ρ ^ n := by
          rw [norm_div, Complex.norm_ofNat, zpow_natCast, zpow_neg, zpow_natCast, ← inv_pow]
          have htri : ‖z ^ n + (z⁻¹) ^ n‖ ≤ ‖z‖ ^ n + ‖z⁻¹‖ ^ n := by
            simpa [norm_pow] using norm_add_le (z ^ n) ((z⁻¹) ^ n)
          have hpow1 : ‖z‖ ^ n ≤ ρ ^ n := pow_le_pow_left₀ hz_pos.le hz2.le n
          have hpow2 : ‖z⁻¹‖ ^ n ≤ ρ ^ n := pow_le_pow_left₀ (norm_nonneg _) hz_inv_le n
          linarith
        calc (2⁻¹ : ℝ) ^ m * ‖(z ^ (n : ℤ) + z ^ (-(n : ℤ))) / 2‖
            ≤ (2⁻¹ : ℝ) ^ m * ρ ^ n := mul_le_mul_of_nonneg_left hpow_sum (by positivity)
          _ = 2 * (ρ / 2) ^ n := by
            dsimp only [n]
            rw [div_pow, pow_succ (2 : ℝ) m, inv_eq_one_div, div_pow]
            ring
    have hexp : Tendsto (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    have h2_lim : Tendsto (fun m : ℕ ↦ (2 : ℝ) ^ (((m + 1 : ℕ) : ℝ)⁻¹)) atTop (𝓝 1) := by
      have h0 := (Real.continuousAt_const_rpow (a := (2 : ℝ)) (by norm_num)).tendsto.comp hexp
      rw [Real.rpow_zero] at h0
      exact h0.congr fun _ ↦ rfl
    have hrhs : Tendsto (fun m : ℕ ↦ (2 * (ρ / 2) ^ (m + 1)) ^ (((m + 1 : ℕ) : ℝ)⁻¹))
        atTop (𝓝 (ρ / 2)) := by
      have hcongr : (fun m : ℕ ↦ (2 * (ρ / 2) ^ (m + 1)) ^ (((m + 1 : ℕ) : ℝ)⁻¹)) =
          fun m : ℕ ↦ (2 : ℝ) ^ (((m + 1 : ℕ) : ℝ)⁻¹) * (ρ / 2) := by
        ext m
        rw [Real.mul_rpow (by norm_num) (by positivity),
          Real.pow_rpow_inv_natCast (by positivity) (Nat.succ_ne_zero m)]
      rw [hcongr]
      simpa using h2_lim.mul tendsto_const_nhds
    exact ge_of_tendsto hrhs (Eventually.of_forall hbound_m)
  · classical
    rw [logCapacity_def]
    simp only [hK_bdd, ↓reduceIte]
    refine le_ciInf fun m ↦ ?_
    let n : ℕ := m + 1
    obtain ⟨P, hPmon, hPdeg, hPr⟩ := exists_monic_chebyshevPolynomial hK_comp hK_ne n
    set r : ℝ := chebyshevNumber n (closure (bernsteinEllipse ρ))
    let Q : ℂ[X] := ∑ k ∈ Finset.range (n + 1),
      C (P.coeff k) * (2 * X) ^ (n - k) * (X ^ 2 + 1) ^ k
    have hQ0 : Q.eval 0 = 1 := by
      have hlow : ∑ k ∈ Finset.range n,
          evalRingHom 0 (C (P.coeff k) * (2 * X) ^ (n - k) * (X ^ 2 + 1) ^ k) = 0 := by
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        have hnk : n - k ≠ 0 := by have := Finset.mem_range.mp hk; omega
        simp [zero_pow hnk]
      have hPn : P.coeff n = 1 := by rw [← hPdeg, coeff_natDegree, hPmon.leadingCoeff]
      rw [← coe_evalRingHom, map_sum, Finset.sum_range_succ, hlow, zero_add]
      simp [hPn]
    have hQ_eval : ∀ w : ℂ, w ≠ 0 → Q.eval w = (2 * w) ^ n * P.eval (joukowsky w) := fun w hw ↦ by
      have h2w : 2 * w ≠ 0 := mul_ne_zero two_ne_zero hw
      have hjw : joukowsky w = (w ^ 2 + 1) / (2 * w) := by
        rw [joukowsky_def]
        field_simp [hw]
      rw [← coe_evalRingHom, map_sum, eval_eq_sum_range' (Nat.lt_succ_of_le hPdeg.le),
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkle : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      simp only [coe_evalRingHom, eval_mul, eval_C, eval_pow, eval_ofNat, eval_X, eval_add,
        eval_one, hjw]
      rw [div_pow, show (2 * w) ^ n = (2 * w) ^ (n - k) * (2 * w) ^ k by
        rw [← pow_add, Nat.sub_add_cancel hkle]]
      field_simp [pow_ne_zero k h2w]
    have hQ_front : ∀ w ∈ frontier (Metric.ball (0 : ℂ) ρ⁻¹), ‖Q.eval w‖ ≤ (2 / ρ) ^ n * r := by
      intro w hw
      have hws : w ∈ Metric.sphere (0 : ℂ) ρ⁻¹ := frontier_ball_subset_sphere hw
      have hw_norm : ‖w‖ = ρ⁻¹ := mem_sphere_zero_iff_norm.mp hws
      have hw_ne : w ≠ 0 := norm_ne_zero_iff.mp (hw_norm ▸ (inv_pos.mpr hρ0).ne')
      have hj_mem : joukowsky w ∈ closure (bernsteinEllipse ρ) :=
        mem_closure_bernsteinEllipse_of_norm_eq_inv hρ hw_norm
      rw [hQ_eval w hw_ne, norm_mul, norm_pow, norm_mul, Complex.norm_ofNat, hw_norm,
        ← div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (hPr (joukowsky w) hj_mem) (by positivity)
    have h0_mem : (0 : ℂ) ∈ closure (Metric.ball (0 : ℂ) ρ⁻¹) :=
      subset_closure (mem_ball_self (inv_pos.mpr hρ0))
    have hmax := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
      ⟨Q.differentiable.differentiableOn, Q.continuous.continuousOn⟩ hQ_front h0_mem
    rw [hQ0, norm_one] at hmax
    have hcheb : (ρ / 2) ^ n ≤ r := by
      have hinv : (ρ / 2) ^ n = ((2 / ρ) ^ n)⁻¹ := by rw [← inv_pow, inv_div]
      calc (ρ / 2) ^ n = ((2 / ρ) ^ n)⁻¹ * 1 := by rw [hinv, mul_one]
        _ ≤ ((2 / ρ) ^ n)⁻¹ * ((2 / ρ) ^ n * r) :=
          mul_le_mul_of_nonneg_left hmax (by positivity)
        _ = r := by rw [← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
    exact (Real.pow_rpow_inv_natCast (by positivity) (Nat.succ_ne_zero m)).symm.trans_le
      (Real.rpow_le_rpow (by positivity) hcheb (by positivity))

/-- Exact logarithmic capacity of an open ellipse
`{z : ℂ | (z.re / a₁) ^ 2 + (z.im / a₂) ^ 2 < 1}` for positive semi-axes `a₁, a₂ > 0`:
`(a₁ + a₂) / 2`. -/
theorem logCapacity_ellipse {a₁ a₂ : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) :
    logCapacity {z : ℂ | (z.re / a₁) ^ 2 + (z.im / a₂) ^ 2 < 1} = (a₁ + a₂) / 2 := by
  have hgt : ∀ {p q : ℝ}, 0 < q → q < p →
      logCapacity {z : ℂ | (z.re / p) ^ 2 + (z.im / q) ^ 2 < 1} = (p + q) / 2 := by
    intro p q hq hpq
    have hp : 0 < p := hq.trans hpq
    let c : ℝ := Real.sqrt (p ^ 2 - q ^ 2)
    have hdiff_pos : 0 < p ^ 2 - q ^ 2 := sub_pos.mpr (by nlinarith)
    have hc_pos : 0 < c := Real.sqrt_pos.mpr hdiff_pos
    have hc_sq : c ^ 2 = p ^ 2 - q ^ 2 := Real.sq_sqrt hdiff_pos.le
    let ρ : ℝ := (p + q) / c
    have hρ_gt : 1 < ρ := by
      rw [one_lt_div hc_pos]
      have hsq_lt : c ^ 2 < (p + q) ^ 2 := by nlinarith
      nlinarith [sq_nonneg (p + q - c)]
    have hc_mul_a : c * bernsteinSemiMajor ρ = p := by
      rw [bernsteinSemiMajor_def]
      dsimp only [ρ]
      field_simp [hc_pos.ne']
      linarith [hc_sq]
    have hc_mul_b : c * bernsteinSemiMinor ρ = q := by
      rw [bernsteinSemiMinor_def]
      dsimp only [ρ]
      field_simp [hc_pos.ne']
      linarith [hc_sq]
    have himg : {z : ℂ | (z.re / p) ^ 2 + (z.im / q) ^ 2 < 1} =
        ((c : ℂ) * ·) '' bernsteinEllipse ρ := by
      ext z
      rw [mem_image]
      constructor
      · intro hz
        refine ⟨((c⁻¹ : ℝ) : ℂ) * z, ?_, ?_⟩
        · have ha_ne : bernsteinSemiMajor ρ ≠ 0 :=
            (bernsteinSemiMajor_pos (zero_lt_one.trans hρ_gt)).ne'
          have hb_ne : bernsteinSemiMinor ρ ≠ 0 := (bernsteinSemiMinor_pos hρ_gt).ne'
          rw [mem_bernsteinEllipse_iff hρ_gt, re_ofReal_mul, im_ofReal_mul,
            show c⁻¹ * z.re / bernsteinSemiMajor ρ = z.re / p by
              rw [← hc_mul_a]; field_simp [hc_pos.ne', ha_ne],
            show c⁻¹ * z.im / bernsteinSemiMinor ρ = z.im / q by
              rw [← hc_mul_b]; field_simp [hc_pos.ne', hb_ne]]
          exact hz
        · rw [← mul_assoc, ← ofReal_mul, mul_inv_cancel₀ hc_pos.ne', ofReal_one, one_mul]
      · rintro ⟨w, hw, rfl⟩
        rw [mem_bernsteinEllipse_iff hρ_gt] at hw
        have ha_ne : bernsteinSemiMajor ρ ≠ 0 :=
          (bernsteinSemiMajor_pos (zero_lt_one.trans hρ_gt)).ne'
        have hb_ne : bernsteinSemiMinor ρ ≠ 0 := (bernsteinSemiMinor_pos hρ_gt).ne'
        rw [mem_ofPred_eq, re_ofReal_mul, im_ofReal_mul,
          show c * w.re / p = w.re / bernsteinSemiMajor ρ by
            rw [← hc_mul_a]; field_simp [hc_pos.ne', ha_ne],
          show c * w.im / q = w.im / bernsteinSemiMinor ρ by
            rw [← hc_mul_b]; field_simp [hc_pos.ne', hb_ne]]
        exact hw
    rw [himg, logCapacity_image_mul_left (c : ℂ) (isBounded_bernsteinEllipse ρ), norm_real,
      Real.norm_of_nonneg hc_pos.le, ← logCapacity_closure (bernsteinEllipse ρ),
      logCapacity_closure_bernsteinEllipse hρ_gt]
    dsimp only [ρ]
    field_simp [hc_pos.ne']
  rcases lt_trichotomy a₁ a₂ with hlt | rfl | hgt_dir
  · have himg : {z : ℂ | (z.re / a₁) ^ 2 + (z.im / a₂) ^ 2 < 1} =
        (I * ·) '' {z : ℂ | (z.re / a₂) ^ 2 + (z.im / a₁) ^ 2 < 1} := by
      ext z
      rw [mem_image]
      constructor
      · intro hz
        refine ⟨-I * z, ?_, ?_⟩
        · simpa [neg_mul, I_mul_re, I_mul_im, neg_div, neg_sq, add_comm] using hz
        · rw [← mul_assoc, mul_neg, I_mul_I, neg_neg, one_mul]
      · rintro ⟨w, hw, rfl⟩
        simpa [I_mul_re, I_mul_im, neg_div, neg_sq, add_comm] using hw
    have hbdd_swap : IsBounded {z : ℂ | (z.re / a₂) ^ 2 + (z.im / a₁) ^ 2 < 1} := by
      refine (isBounded_closedBall (x := (0 : ℂ)) (r := Real.sqrt (a₂ ^ 2 + a₁ ^ 2))).subset ?_
      intro z hz
      rw [mem_closedBall_zero_iff]
      have hz' : z.re ^ 2 / a₂ ^ 2 + z.im ^ 2 / a₁ ^ 2 < 1 := by simpa [div_pow] using hz
      have hre : z.re ^ 2 ≤ a₂ ^ 2 := by
        have : z.re ^ 2 / a₂ ^ 2 ≤ 1 := by linarith [div_nonneg (sq_nonneg z.im) (sq_nonneg a₁)]
        exact (div_le_one (sq_pos_of_pos ha₂)).mp this
      have him : z.im ^ 2 ≤ a₁ ^ 2 := by
        have : z.im ^ 2 / a₁ ^ 2 ≤ 1 := by linarith [div_nonneg (sq_nonneg z.re) (sq_nonneg a₂)]
        exact (div_le_one (sq_pos_of_pos ha₁)).mp this
      rw [← Real.sqrt_sq (norm_nonneg z)]
      refine Real.sqrt_le_sqrt ?_
      have hnsq : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        ring
      linarith
    rw [himg, logCapacity_image_mul_left I hbdd_swap, norm_I, one_mul, hgt ha₁ hlt, add_comm]
  · have hball : {z : ℂ | (z.re / a₁) ^ 2 + (z.im / a₁) ^ 2 < 1} = Metric.ball (0 : ℂ) a₁ := by
      ext z
      have hnsq : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        ring
      rw [mem_ofPred_eq, mem_ball_zero_iff, div_pow, div_pow, ← add_div,
        div_lt_one (sq_pos_of_pos ha₁), hnsq, sq_lt_sq, abs_of_nonneg (norm_nonneg z),
        abs_of_pos ha₁]
    rw [hball, ← logCapacity_closure, closure_ball 0 ha₁.ne', logCapacity_closedBall 0 ha₁.le]
    ring
  · exact hgt ha₂ hgt_dir

/-- Exact logarithmic capacity of a closed ellipse: for positive semi-axes `a₁, a₂ > 0`,
`logCapacity (closure {z : ℂ | (z.re / a₁) ^ 2 + (z.im / a₂) ^ 2 < 1}) = (a₁ + a₂) / 2`. -/
theorem logCapacity_closure_ellipse {a₁ a₂ : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) :
    logCapacity (closure {z : ℂ | (z.re / a₁) ^ 2 + (z.im / a₂) ^ 2 < 1}) = (a₁ + a₂) / 2 := by
  rw [logCapacity_closure, logCapacity_ellipse ha₁ ha₂]

end Ellipses

/-! ### Part 4: Disjoint two-disc logarithmic capacity lower bound -/

section TwoDiscs

/-- **Two-disc logarithmic capacity lower bound**: if `2 ≤ ‖z₁ - z₂‖`, then
`Real.sqrt (‖z₁ - z₂‖ / 2) ≤ logCapacity (Metric.closedBall z₁ 1 ∪ Metric.closedBall z₂ 1)`. -/
theorem sqrt_norm_sub_div_two_le_logCapacity_closedBall_union {z₁ z₂ : ℂ}
    (hz : 2 ≤ ‖z₁ - z₂‖) :
    Real.sqrt (‖z₁ - z₂‖ / 2) ≤
      logCapacity (Metric.closedBall z₁ 1 ∪ Metric.closedBall z₂ 1) := by
  let K : Set ℂ := Metric.closedBall z₁ 1 ∪ Metric.closedBall z₂ 1
  have hK_comp : IsCompact K := (isCompact_closedBall z₁ 1).union (isCompact_closedBall z₂ 1)
  have hK_bdd : IsBounded K := hK_comp.isBounded
  have hK_ne : K.Nonempty := ⟨z₁, Or.inl (mem_closedBall_self zero_le_one)⟩
  classical
  rw [logCapacity_def]
  split_ifs with h
  · refine le_ciInf fun m ↦ ?_
    let n : ℕ := m + 1
    obtain ⟨P, hPmon, hPdeg, hPr⟩ := exists_monic_chebyshevPolynomial hK_comp hK_ne n
    obtain ⟨ζ, hP⟩ := exists_prod_X_sub_C_of_monic hPmon hPdeg
    set r : ℝ := chebyshevNumber n K
    have hr_nn : 0 ≤ r := chebyshevNumber_nonneg n K
    have hb1 : ∏ i : Fin n, max 1 ‖ζ i - z₁‖ ≤ r :=
      prod_max_one_norm_sub_le_of_forall_sphere hP z₁ fun z hz1 ↦
        hPr z (Or.inl (sphere_subset_closedBall hz1))
    have hb2 : ∏ i : Fin n, max 1 ‖ζ i - z₂‖ ≤ r :=
      prod_max_one_norm_sub_le_of_forall_sphere hP z₂ fun z hz2 ↦
        hPr z (Or.inr (sphere_subset_closedBall hz2))
    have hprod : ∏ i : Fin n, (max 1 ‖ζ i - z₁‖ * max 1 ‖ζ i - z₂‖) ≤ r ^ 2 := by
      rw [Finset.prod_mul_distrib, sq]
      exact mul_le_mul hb1 hb2 (Finset.prod_nonneg fun _ _ ↦ by positivity) hr_nn
    have hterm : ∀ i : Fin n, ‖z₁ - z₂‖ / 2 ≤ max 1 ‖ζ i - z₁‖ * max 1 ‖ζ i - z₂‖ :=
      fun i ↦ by
        let X : ℝ := max 1 ‖ζ i - z₁‖
        let Y : ℝ := max 1 ‖ζ i - z₂‖
        have hX : 1 ≤ X := le_max_left 1 _
        have hY : 1 ≤ Y := le_max_left 1 _
        have hXY_prod : X + Y - 1 ≤ X * Y := by nlinarith
        have hsub : z₁ - z₂ = (ζ i - z₂) - (ζ i - z₁) := by ring
        have htri : ‖z₁ - z₂‖ ≤ ‖ζ i - z₁‖ + ‖ζ i - z₂‖ := by
          rw [hsub]
          exact (norm_sub_le _ _).trans_eq (add_comm _ _)
        have hsum : ‖z₁ - z₂‖ ≤ X + Y :=
          htri.trans (add_le_add (le_max_right _ _) (le_max_right _ _))
        linarith
    have hpow : (‖z₁ - z₂‖ / 2) ^ n ≤ r ^ 2 := by
      calc (‖z₁ - z₂‖ / 2) ^ n = ∏ _i : Fin n, (‖z₁ - z₂‖ / 2) := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        _ ≤ ∏ i : Fin n, (max 1 ‖ζ i - z₁‖ * max 1 ‖ζ i - z₂‖) :=
            Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun i _ ↦ hterm i
        _ ≤ r ^ 2 := hprod
    have hsqrt_pow : (Real.sqrt (‖z₁ - z₂‖ / 2)) ^ n ≤ r := by
      have hsq : ((Real.sqrt (‖z₁ - z₂‖ / 2)) ^ n) ^ 2 ≤ r ^ 2 := by
        calc ((Real.sqrt (‖z₁ - z₂‖ / 2)) ^ n) ^ 2
            = ((Real.sqrt (‖z₁ - z₂‖ / 2)) ^ 2) ^ n := by ring
          _ = (‖z₁ - z₂‖ / 2) ^ n := by rw [Real.sq_sqrt (by positivity)]
          _ ≤ r ^ 2 := hpow
      exact le_of_pow_le_pow_left₀ two_ne_zero hr_nn hsq
    exact (Real.pow_rpow_inv_natCast (Real.sqrt_nonneg _) (Nat.succ_ne_zero m)).symm.trans_le
      (Real.rpow_le_rpow (by positivity) hsqrt_pow (by positivity))
  · exact absurd hK_bdd h

end TwoDiscs

end Complex
