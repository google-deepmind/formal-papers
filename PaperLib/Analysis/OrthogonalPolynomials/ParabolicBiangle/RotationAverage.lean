module

public import PaperLib.Analysis.OrthogonalPolynomials.ParabolicBiangle.ProductTranslate
public import PaperLib.Analysis.OrthogonalPolynomials.ParabolicBiangle.SphericalAverage

import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import PaperLib.Algebra.Polynomial.BinomialPoly
import PaperLib.Analysis.HarmonicAnalysis.SphericalPolynomialAverage
import PaperLib.Analysis.MvPolynomial.SphericalHarmonic
import PaperLib.Analysis.MvPolynomial.ZonalHarmonicGeneral
import PaperLib.Analysis.OrthogonalPolynomials.GegenbauerAddition
import PaperLib.Analysis.OrthogonalPolynomials.ParabolicBiangle.RadialMoments
import TauCeti.RingTheory.MvPolynomial.Harmonic.Orthogonal

/-!
# Rotation Averaging and Half-Integer Radial–Polar Product Formula

This module implements the spherical-harmonic rotation-averaging proof of the Koornwinder–Schwartz
radial–polar product formula at half-integer parameters $b = p / 2 - 1$ and $a = r / 2 - 1$ for
integers $4 \le p < r$, formalized under standard Lean axioms.

## Main results

* `PaperLib.ParabolicBiangle.integral_parabolicRadial_polar1_basis_half_int`: the two-dimensional
  Koornwinder–Schwartz radial–polar product formula on $(0, 1)^2$ for half-integer parameters
  $b = p / 2 - 1$ and $a = r / 2 - 1$ ($4 \le p < r$).

## References

* T. H. Koornwinder and A. L. Schwartz, *Product formulas and associated hypergroups for orthogonal
  polynomials on the simplex and on a parabolic biangle*, Constructive Approximation 13 (1997),
  537–567.
* Yuan Xu, *Fourier orthogonal series on a paraboloid*, arXiv:2108.00247 (2021) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

open Finset MeasureTheory ParabolicBiangle PaperLib.Polynomial PaperLib.MvPolynomial
open scoped Topology ENNReal Polynomial RealInnerProductSpace

namespace PaperLib.ParabolicBiangle

section RotationAverageAndMainProof

open _root_.MvPolynomial
open scoped RealInnerProductSpace

private lemma vec_sum_sq {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    ∑ i : Fin n, v.ofLp i ^ 2 = ‖v‖ ^ 2 := by
  simpa [Real.norm_eq_abs, sq_abs] using (EuclideanSpace.norm_sq_eq v).symm

private lemma sphere_sum_sq {n : ℕ} (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    ∑ i : Fin n, ((u : EuclideanSpace ℝ (Fin n)).ofLp i) ^ 2 = 1 := by
  rw [vec_sum_sq]; simp

private lemma exists_linearIsometryEquiv_map_eq_fixing {n : ℕ}
    (u v w : EuclideanSpace ℝ (Fin n)) (hnorm : ‖u‖ = ‖v‖) (hw : inner ℝ w u = inner ℝ w v) :
    ∃ R : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n), R u = v ∧ R w = w := by
  by_cases huv : u = v
  · exact ⟨LinearIsometryEquiv.refl ℝ _, huv, rfl⟩
  · set K : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := (ℝ ∙ (u - v))ᗮ
    refine ⟨K.reflection, ?_, ?_⟩
    · have hsum_mem : ((1 / 2 : ℝ) • (u + v)) ∈ K := by
        rw [Submodule.mem_orthogonal_singleton_iff_inner_left, inner_smul_left]
        have : inner ℝ (u + v) (u - v) = ‖u‖ ^ 2 - ‖v‖ ^ 2 := by
          rw [inner_add_left, inner_sub_right, inner_sub_right, real_inner_self_eq_norm_sq,
            real_inner_self_eq_norm_sq, real_inner_comm v u]; ring
        rw [this, hnorm, sub_self, mul_zero]
      have hdiff_mem : ((1 / 2 : ℝ) • (u - v)) ∈ ℝ ∙ (u - v) :=
        Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
      have hu_eq : u = (1 / 2 : ℝ) • (u + v) + (1 / 2 : ℝ) • (u - v) := by
        rw [smul_add, smul_sub]; module
      calc K.reflection u
          = K.reflection ((1 / 2 : ℝ) • (u + v)) + K.reflection ((1 / 2 : ℝ) • (u - v)) := by
            rw [← map_add, ← hu_eq]
        _ = (1 / 2 : ℝ) • (u + v) - (1 / 2 : ℝ) • (u - v) := by
            rw [Submodule.reflection_mem_subspace_eq_self hsum_mem,
              Submodule.reflection_mem_subspace_orthogonal_precomplement_eq_neg hdiff_mem,
              ← sub_eq_add_neg]
        _ = v := by rw [smul_add, smul_sub]; module
    · refine Submodule.reflection_mem_subspace_eq_self ?_
      rw [Submodule.mem_orthogonal_singleton_iff_inner_left, inner_sub_right, hw, sub_self]

private lemma integral_jacobiPoly_sphere_product {p : ℕ} (hp : 4 ≤ p) (k : ℕ)
    (ζ₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (p - 1))) 1)
    {x y s t : ℝ} (hxs : x ^ 2 + s ^ 2 = 1) (hyt : y ^ 2 + t ^ 2 = 1) :
    ∫ ζ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (p - 1))) 1,
        (Polynomial.jacobiPoly ℝ ((p : ℝ) / 2 - 3 / 2) ((p : ℝ) / 2 - 3 / 2) k).eval
          (x * y + s * t *
            inner ℝ (ζ₀ : EuclideanSpace ℝ (Fin (p - 1))) (ζ : EuclideanSpace ℝ (Fin (p - 1))))
      ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin (p - 1))) =
      (Polynomial.jacobiPoly ℝ ((p : ℝ) / 2 - 3 / 2) ((p : ℝ) / 2 - 3 / 2) k).eval x *
      (Polynomial.jacobiPoly ℝ ((p : ℝ) / 2 - 3 / 2) ((p : ℝ) / 2 - 3 / 2) k).eval y /
      (Polynomial.jacobiPoly ℝ ((p : ℝ) / 2 - 3 / 2) ((p : ℝ) / 2 - 3 / 2) k).eval 1 := by
  obtain ⟨m', rfl⟩ : ∃ m', p = m' + 2 := ⟨p - 2, by omega⟩
  have hm'1 : 1 ≤ m' := by omega
  set lam : ℝ := ((m' + 2 : ℕ) : ℝ) / 2 - 1
  have hlam1 : (1 : ℝ) ≤ lam := by
    have : (2 : ℝ) ≤ (m' : ℝ) := by exact_mod_cast (show 2 ≤ m' by omega)
    dsimp only [lam]; push_cast; linarith
  have hexp : (((m' : ℝ) - 2) / 2) = lam - 1 := by dsimp only [lam]; push_cast; ring
  have hlam_sub : lam - 1 / 2 = ((m' + 2 : ℕ) : ℝ) / 2 - 3 / 2 := by dsimp only [lam]; ring
  have hcont_w : ContinuousOn (fun u : ℝ ↦ (1 - u ^ 2) ^ (lam - 1)) (Set.Icc (-1) 1) :=
    ContinuousOn.rpow_const (continuous_const.sub (continuous_pow 2)).continuousOn fun _ _ ↦
      Or.inr (by linarith)
  have hint_w : IntervalIntegrable (fun u : ℝ ↦ (1 : ℝ) * (1 - u ^ 2) ^ (((m' : ℝ) - 2) / 2))
      volume (-1) 1 := by
    rw [hexp]; simpa using hcont_w.intervalIntegrable_of_Icc (μ := volume) (by norm_num)
  have hint_P : IntervalIntegrable
      (fun u : ℝ ↦ (Polynomial.jacobiPoly ℝ (lam - 1 / 2) (lam - 1 / 2) k).eval
        (x * y + s * t * u) * (1 - u ^ 2) ^ (((m' : ℝ) - 2) / 2)) volume (-1) 1 := by
    rw [hexp]
    have hcont_P : ContinuousOn
        (fun u : ℝ ↦ (Polynomial.jacobiPoly ℝ (lam - 1 / 2) (lam - 1 / 2) k).eval
          (x * y + s * t * u)) (Set.Icc (-1) 1) :=
      ((Polynomial.continuous _).comp
        (continuous_const.add (continuous_const.mul continuous_id))).continuousOn
    exact (hcont_P.mul hcont_w).intervalIntegrable_of_Icc (μ := volume) (by norm_num)
  have h1 := integral_toSphere_comp_inner (n := m') hm'1 ζ₀ hint_w
  have h2 := integral_toSphere_comp_inner (n := m') hm'1 ζ₀ hint_P
  rw [toSphere_volume_fin_succ_eq_smul_uniformSphereMeasure m', integral_smul_measure,
    ENNReal.toReal_ofReal (TauCeti.roundSphereVolume_pos m').le, smul_eq_mul] at h1 h2
  simp only [integral_const, probReal_univ, one_smul, one_mul, hexp] at h1 h2
  have hV_pos : 0 < TauCeti.roundSphereVolume m' := TauCeti.roundSphereVolume_pos m'
  have hprod := Polynomial.integral_gegenbauerPoly_mul_add_mul (by linarith : (1 / 2 : ℝ) < lam)
    k hxs hyt
  have hgeg := Polynomial.gegenbauerPoly_eq_C_mul_jacobiPoly (by linarith : 0 < lam) k
  set c := Ring.choose ((k : ℝ) + 2 * lam - 1) k / Ring.choose ((k : ℝ) + lam - 1 / 2) k
  have hc_pos : 0 < c := by
    have hch (z : ℝ) (hz : (k : ℝ) - 1 < z) : 0 < Ring.choose z k := by
      rw [← eval_choosePoly, choosePoly_def, _root_.Polynomial.eval_mul,
        _root_.Polynomial.eval_C, _root_.Polynomial.eval_prod]
      refine mul_pos (inv_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos k))) (prod_pos fun j hj ↦ ?_)
      have hj1 : j + 1 ≤ k := mem_range.mp hj
      have : (j : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hj1
      simp only [_root_.Polynomial.eval_sub, _root_.Polynomial.eval_X, _root_.Polynomial.eval_C]
      linarith
    exact div_pos (hch _ (by linarith)) (hch _ (by linarith))
  have hP1_pos : 0 < (Polynomial.jacobiPoly ℝ (lam - 1 / 2) (lam - 1 / 2) k).eval 1 := by
    rw [hlam_sub]; exact eval_harmonicGegenbauerPoly_pos (by omega) k
  simp only [hgeg, Polynomial.eval_mul, Polynomial.eval_C] at hprod
  have hprod_l : ∫ u in (-1 : ℝ)..1,
      c * (Polynomial.jacobiPoly ℝ (lam - 1 / 2) (lam - 1 / 2) k).eval (x * y + s * t * u) *
        (1 - u ^ 2) ^ (lam - 1) =
      c * ∫ u in (-1 : ℝ)..1,
        (Polynomial.jacobiPoly ℝ (lam - 1 / 2) (lam - 1 / 2) k).eval (x * y + s * t * u) *
          (1 - u ^ 2) ^ (lam - 1) := by
    simpa only [mul_assoc] using intervalIntegral.integral_const_mul c
      (fun u ↦ (Polynomial.jacobiPoly ℝ (lam - 1 / 2) (lam - 1 / 2) k).eval
        (x * y + s * t * u) * (1 - u ^ 2) ^ (lam - 1))
  rw [hprod_l] at hprod
  have hprod' : ∫ u in (-1 : ℝ)..1,
      (Polynomial.jacobiPoly ℝ (lam - 1 / 2) (lam - 1 / 2) k).eval (x * y + s * t * u) *
        (1 - u ^ 2) ^ (lam - 1) =
      (∫ u in (-1 : ℝ)..1, (1 - u ^ 2) ^ (lam - 1)) *
        ((Polynomial.jacobiPoly ℝ (lam - 1 / 2) (lam - 1 / 2) k).eval x *
         (Polynomial.jacobiPoly ℝ (lam - 1 / 2) (lam - 1 / 2) k).eval y /
         (Polynomial.jacobiPoly ℝ (lam - 1 / 2) (lam - 1 / 2) k).eval 1) := by
    apply mul_left_cancel₀ hc_pos.ne'
    rw [hprod]; field_simp [hc_pos.ne', hP1_pos.ne']
  rw [← hlam_sub]
  apply mul_left_cancel₀ hV_pos.ne'
  change TauCeti.roundSphereVolume m' *
      ∫ ζ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m' + 1))) 1,
        (Polynomial.jacobiPoly ℝ (lam - 1 / 2) (lam - 1 / 2) k).eval
          (x * y + s * t * ⟪(ζ₀.val : EuclideanSpace ℝ (Fin (m' + 1))),
            (ζ : EuclideanSpace ℝ (Fin (m' + 1)))⟫)
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin (m' + 1))) = _
  rw [h2, hprod', ← mul_assoc, ← h1, mul_one]

private def rotMatrix (p r : ℕ) (_hpr : p ≤ r) (cθ sθ : ℝ) : Matrix (Fin (p + r)) (Fin (p + r)) ℝ :=
  Matrix.of fun i j ↦
    if i.val < p then
      if j.val = i.val then cθ else if j.val = p + i.val then sθ else 0
    else if i.val < 2 * p then
      if j.val = i.val - p then -sθ else if j.val = i.val then cθ else 0
    else
      if j.val = i.val then 1 else 0

private lemma rotMatrix_mul_transpose {p r : ℕ} (hpr : p ≤ r) {cθ sθ : ℝ}
    (hcs : cθ ^ 2 + sθ ^ 2 = 1) :
    rotMatrix p r hpr cθ sθ * (rotMatrix p r hpr cθ sθ).transpose = 1 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, rotMatrix, Matrix.of_apply]
  by_cases hi1 : i.val < p
  · have hne : (⟨i.val, by omega⟩ : Fin (p + r)) ≠ ⟨p + i.val, by omega⟩ := fun h ↦ by
      have := congrArg Fin.val h; simp at this; omega
    rw [sum_eq_add (⟨i.val, by omega⟩ : Fin (p + r)) ⟨p + i.val, by omega⟩ hne]
    · simp only [hi1, ↓reduceIte, show p + i.val ≠ i.val by omega]
      split_ifs <;> first
        | (exfalso; have := congrArg Fin.val ‹i = j›; omega)
        | (exfalso; exact ‹i ≠ j› (Fin.ext (by omega)))
        | linarith
    · intro l _ ⟨hl1, hl2⟩
      simp [hi1, show l.val ≠ i.val from fun h ↦ hl1 (Fin.ext h),
        show l.val ≠ p + i.val from fun h ↦ hl2 (Fin.ext h)]
    · intro h; exact absurd (mem_univ _) h
    · intro h; exact absurd (mem_univ _) h
  · by_cases hi2 : i.val < 2 * p
    · have hne : (⟨i.val - p, by omega⟩ : Fin (p + r)) ≠ i := fun h ↦ by
        have := congrArg Fin.val h; simp at this; omega
      rw [sum_eq_add (⟨i.val - p, by omega⟩ : Fin (p + r)) i hne]
      · simp only [hi1, hi2, ↓reduceIte, show i.val ≠ i.val - p by omega]
        split_ifs <;> first
          | (exfalso; have := congrArg Fin.val ‹i = j›; omega)
          | (exfalso; exact ‹i ≠ j› (Fin.ext (by omega)))
          | linarith
      · intro l _ ⟨hl1, hl2⟩
        simp [hi1, hi2, show l.val ≠ i.val - p from fun h ↦ hl1 (Fin.ext h),
          show l.val ≠ i.val from fun h ↦ hl2 (Fin.ext h)]
      · intro h; exact absurd (mem_univ _) h
      · intro h; exact absurd (mem_univ _) h
    · rw [sum_eq_single i]
      · simp only [hi1, hi2, ↓reduceIte, one_mul]
        split_ifs <;> first
          | (exfalso; have := congrArg Fin.val ‹i = j›; omega)
          | (exfalso; exact ‹i ≠ j› (Fin.ext (by omega)))
          | rfl
      · intro l _ hl; simp [hi1, hi2, Fin.ext_iff.not.mp hl]
      · intro h; exact absurd (mem_univ _) h

private lemma rotMatrix_mulVec_append {p r : ℕ} (hpr : p ≤ r) (cθ sθ : ℝ)
    (u : Fin p → ℝ) (v : Fin r → ℝ) :
    (∀ i : Fin p, (rotMatrix p r hpr cθ sθ).mulVec (Fin.append u v) (Fin.castAdd r i) =
      cθ * u i + sθ * v (Fin.castLE hpr i)) ∧
    (∀ j : Fin r, (rotMatrix p r hpr cθ sθ).mulVec (Fin.append u v) (Fin.natAdd p j) =
      if h : j.val < p then -sθ * u ⟨j.val, h⟩ + cθ * v j else v j) := by
  refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
  · simp only [Matrix.mulVec, dotProduct, rotMatrix, Matrix.of_apply, Fin.val_castAdd,
      i.isLt, ↓reduceIte]
    have hp0 : 0 < p := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
    have hne : Fin.castAdd r i ≠ Fin.natAdd p (Fin.castLE hpr i) := fun h ↦ by
      have := congrArg Fin.val h; simp at this; omega
    rw [sum_eq_add (Fin.castAdd r i) (Fin.natAdd p (Fin.castLE hpr i)) hne]
    · simp [Fin.append_left, Fin.append_right, show p ≠ 0 by omega]
    · intro l _ ⟨hl1, hl2⟩
      simp [show l.val ≠ i.val from fun h ↦ hl1 (Fin.ext (by simpa using h)),
        show l.val ≠ p + i.val from fun h ↦ hl2 (Fin.ext (by simpa using h))]
    · intro h; exact absurd (mem_univ _) h
    · intro h; exact absurd (mem_univ _) h
  · simp only [Matrix.mulVec, dotProduct, rotMatrix, Matrix.of_apply, Fin.val_natAdd,
      show ¬ p + j.val < p by omega, ↓reduceIte]
    by_cases hj : j.val < p
    · have hj2 : p + j.val < 2 * p := by omega
      have hne : Fin.castAdd r ⟨j.val, hj⟩ ≠ Fin.natAdd p j := fun h ↦ by
        have := congrArg Fin.val h; simp at this; omega
      simp only [hj2, hj, ↓reduceIte, ↓reduceDIte, Nat.add_sub_cancel_left]
      rw [sum_eq_add (Fin.castAdd r ⟨j.val, hj⟩) (Fin.natAdd p j) hne]
      · have hL := Fin.append_left u v ⟨j.val, hj⟩
        have hR := Fin.append_right u v j
        simp only [Fin.val_castAdd, Fin.val_natAdd, ↓reduceIte,
          show p + j.val ≠ j.val by omega, hL, hR]
      · intro l _ ⟨hl1, hl2⟩
        simp [show l.val ≠ j.val from fun h ↦ hl1 (Fin.ext (by simpa using h)),
          show l.val ≠ p + j.val from fun h ↦ hl2 (Fin.ext (by simpa using h))]
      · intro h; exact absurd (mem_univ _) h
      · intro h; exact absurd (mem_univ _) h
    · simp only [show ¬ p + j.val < 2 * p by omega, hj, ↓reduceIte, ↓reduceDIte]
      rw [sum_eq_single (Fin.natAdd p j)]
      · simp [Fin.append_right]
      · intro l _ hl; simp [show l.val ≠ p + j.val from fun h ↦ hl (Fin.ext (by simpa using h))]
      · intro h; exact absurd (mem_univ _) h

private lemma sum_filter_lt_eq {p r : ℕ} (hpr : p ≤ r) (f : Fin r → ℝ) :
    ∑ j ∈ univ.filter (fun j : Fin r ↦ j.val < p), f j = ∑ i : Fin p, f (Fin.castLE hpr i) :=
  sum_bij (fun j hj ↦ ⟨j.val, (mem_filter.mp hj).2⟩) (fun _ _ ↦ mem_univ _)
    (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
    (fun i _ ↦ ⟨Fin.castLE hpr i, mem_filter.mpr ⟨mem_univ _, i.isLt⟩, rfl⟩) fun _ _ ↦ rfl

private lemma norm_sq_rotMatrix_mulVec {p r : ℕ} (hpr : p ≤ r) {cθ sθ : ℝ}
    (hcs : cθ ^ 2 + sθ ^ 2 = 1) (u : Fin p → ℝ) (v : Fin r → ℝ) :
    ∑ i : Fin p, ((rotMatrix p r hpr cθ sθ).mulVec (Fin.append u v) (Fin.castAdd r i)) ^ 2 +
      ∑ j : Fin r, ((rotMatrix p r hpr cθ sθ).mulVec (Fin.append u v) (Fin.natAdd p j)) ^ 2 =
      ∑ i : Fin p, u i ^ 2 + ∑ j : Fin r, v j ^ 2 := by
  have hmv := rotMatrix_mulVec_append hpr cθ sθ u v
  simp_rw [hmv.1, hmv.2]
  have h1 : (∑ j : Fin r,
      (if h : j.val < p then -sθ * u ⟨j.val, h⟩ + cθ * v j else v j) ^ 2) =
      (∑ i : Fin p, (-sθ * u i + cθ * v (Fin.castLE hpr i)) ^ 2) +
        ∑ j ∈ univ.filter (fun j : Fin r ↦ ¬ j.val < p), v j ^ 2 := by
    rw [← sum_filter_add_sum_filter_not univ (fun j : Fin r ↦ j.val < p),
      sum_filter_lt_eq hpr]
    exact congrArg₂ (· + ·) (sum_congr rfl fun i _ ↦ by simp [i.isLt])
      (sum_congr rfl fun j hj ↦ by simp [(mem_filter.mp hj).2])
  have h2 : (∑ j : Fin r, v j ^ 2) = (∑ i : Fin p, v (Fin.castLE hpr i) ^ 2) +
      ∑ j ∈ univ.filter (fun j : Fin r ↦ ¬ j.val < p), v j ^ 2 := by
    rw [← sum_filter_add_sum_filter_not univ (fun j : Fin r ↦ j.val < p), sum_filter_lt_eq hpr]
  rw [h1, h2, ← add_assoc, ← sum_add_distrib, ← add_assoc, ← sum_add_distrib]
  congr 1; refine sum_congr rfl fun i _ ↦ ?_
  linear_combination (u i ^ 2 + v (Fin.castLE hpr i) ^ 2) * hcs

private def extendIsometry {p r : ℕ} (hpr : p ≤ r)
    (R : EuclideanSpace ℝ (Fin p) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin p)) :
    EuclideanSpace ℝ (Fin r) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin r) :=
  let proj (v : EuclideanSpace ℝ (Fin r)) : EuclideanSpace ℝ (Fin p) :=
    WithLp.toLp 2 fun i : Fin p ↦ v.ofLp (Fin.castLE hpr i)
  let mk (f : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
      (v : EuclideanSpace ℝ (Fin r)) : EuclideanSpace ℝ (Fin r) :=
    WithLp.toLp 2 fun j : Fin r ↦ if h : j.val < p then (f (proj v)).ofLp ⟨j.val, h⟩ else v.ofLp j
  { toLinearEquiv :=
      { toFun := mk R, invFun := mk R.symm
        map_add' := fun x y ↦ by
          ext j; simp only [mk, PiLp.add_apply]; split_ifs with h
          · have : proj (x + y) = proj x + proj y := rfl
            rw [this, map_add]; rfl
          · rfl
        map_smul' := fun c x ↦ by
          ext j; simp only [mk, PiLp.smul_apply, RingHom.id_apply]; split_ifs with h
          · have : proj (c • x) = c • proj x := rfl
            rw [this, map_smul]; rfl
          · rfl
        left_inv := fun v ↦ by
          ext j; dsimp only [mk]; split_ifs with h
          · have : proj (mk R v) = R (proj v) := by ext i; simp [proj, mk, i.isLt]
            rw [this, R.symm_apply_apply]; rfl
          · rfl
        right_inv := fun v ↦ by
          ext j; dsimp only [mk]; split_ifs with h
          · have : proj (mk R.symm v) = R.symm (proj v) := by ext i; simp [proj, mk, i.isLt]
            rw [this, R.apply_symm_apply]; rfl
          · rfl }
    norm_map' := fun v ↦ by
      have hsq : ‖mk R v‖ ^ 2 = ‖v‖ ^ 2 := by
        rw [← vec_sum_sq, ← vec_sum_sq,
          ← sum_filter_add_sum_filter_not univ (fun j : Fin r ↦ j.val < p),
          ← sum_filter_add_sum_filter_not univ (fun j : Fin r ↦ j.val < p),
          sum_filter_lt_eq hpr, sum_filter_lt_eq hpr]
        congr 1
        · calc ∑ i : Fin p, (mk R v).ofLp (Fin.castLE hpr i) ^ 2
              = ∑ i : Fin p, (R (proj v)).ofLp i ^ 2 :=
                sum_congr rfl fun i _ ↦ by simp [mk, i.isLt]
            _ = ‖R (proj v)‖ ^ 2 := vec_sum_sq _
            _ = ‖proj v‖ ^ 2 := by rw [R.norm_map]
            _ = ∑ i : Fin p, v.ofLp (Fin.castLE hpr i) ^ 2 := (vec_sum_sq _).symm
        · exact sum_congr rfl fun j hj ↦ by simp [mk, (mem_filter.mp hj).2]
      change ‖mk R v‖ = ‖v‖; nlinarith [norm_nonneg v, norm_nonneg (mk R v)] }

private lemma integral_harmonicGegenbauer_eq_mul {p : ℕ} (hp : 4 ≤ p) (k : ℕ)
    {x s : ℝ} (hxs : x ^ 2 + s ^ 2 = 1) (w : EuclideanSpace ℝ (Fin p)) :
    let Pk := Polynomial.jacobiPoly ℝ ((p : ℝ) / 2 - 3 / 2) ((p : ℝ) / 2 - 3 / 2) k
    let v_of : Metric.sphere (0 : EuclideanSpace ℝ (Fin (p - 1))) 1 → EuclideanSpace ℝ (Fin p) :=
      fun ζ ↦ WithLp.toLp 2 fun i : Fin p ↦
        if _h : i.val = 0 then x
        else s * (ζ : EuclideanSpace ℝ (Fin (p - 1))).ofLp ⟨i.val - 1, by omega⟩
    ∫ ζ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (p - 1))) 1,
        (∑ j ∈ range (k / 2 + 1),
          Pk.coeff (k - 2 * j) * inner ℝ (v_of ζ) w ^ (k - 2 * j) * (‖w‖ ^ 2) ^ j)
      ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin (p - 1))) =
      (Pk.eval x / Pk.eval 1) * eval w.ofLp (harmonicGegenbauerPoly p k) := by
  intro Pk v_of
  have hp0 : 0 < p := by omega
  have : NeZero (p - 1) := ⟨by omega⟩
  set H := harmonicGegenbauerPoly p k
  have hP1_pos : 0 < Pk.eval 1 := eval_harmonicGegenbauerPoly_pos (by omega) k
  by_cases hw0 : w = 0
  · have hK0 (ζ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (p - 1))) 1) :
        (∑ j ∈ range (k / 2 + 1),
          Pk.coeff (k - 2 * j) * inner ℝ (v_of ζ) w ^ (k - 2 * j) * (‖w‖ ^ 2) ^ j) =
          eval w.ofLp H := by
      rw [hw0, show H = harmonicGegenbauerPoly p k from rfl]
      simp only [harmonicGegenbauerPoly_def, hp0, ↓reduceDIte, map_sum]
      refine sum_congr rfl fun j _ ↦ ?_
      have h0n : eval (0 : EuclideanSpace ℝ (Fin p)).ofLp (normSq (Fin p) ℝ) = 0 := by
        rw [eval_normSq]; simp
      simp only [map_mul, map_pow, eval_C, eval_X, h0n, inner_zero_right, norm_zero,
        zero_pow two_ne_zero]; rfl
    simp_rw [hK0]; rw [integral_const, probReal_univ, one_smul]
    cases k with
    | zero => simp [Pk, Polynomial.jacobiPoly_zero]
    | succ k' =>
      have h00 : eval (0 : Fin p → ℝ) (harmonicGegenbauerPoly p (k' + 1)) = 0 := by
        simpa using (isHomogeneous_harmonicGegenbauerPoly p (k' + 1)).eval_smul 0 (0 : Fin p → ℝ)
      rw [hw0, show (0 : EuclideanSpace ℝ (Fin p)).ofLp = 0 from rfl, h00, mul_zero]
  · set nw := ‖w‖
    have hnw : 0 < nw := norm_pos_iff.mpr hw0
    set y := w.ofLp ⟨0, hp0⟩ / nw
    let wperp : EuclideanSpace ℝ (Fin (p - 1)) :=
      WithLp.toLp 2 fun l : Fin (p - 1) ↦ w.ofLp ⟨l.val + 1, by omega⟩
    set t' := ‖wperp‖ / nw
    have hw_sq : w.ofLp ⟨0, hp0⟩ ^ 2 + ‖wperp‖ ^ 2 = nw ^ 2 := by
      have h1 := (vec_sum_sq w).symm
      rw [← add_sum_erase _ _ (mem_univ (⟨0, hp0⟩ : Fin p)), sum_erase_zero_eq hp0] at h1
      have h2 : ∑ l : Fin (p - 1), w.ofLp ⟨l.val + 1, by omega⟩ ^ 2 = ‖wperp‖ ^ 2 :=
        vec_sum_sq wperp
      dsimp only [nw]; linarith
    have hyt : y ^ 2 + t' ^ 2 = 1 := by dsimp only [y, t']; field_simp [hnw.ne']; linarith
    have hK_eq (ζ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (p - 1))) 1) :
        (∑ j ∈ range (k / 2 + 1),
          Pk.coeff (k - 2 * j) * inner ℝ (v_of ζ) w ^ (k - 2 * j) * (nw ^ 2) ^ j) =
          nw ^ k * Pk.eval (inner ℝ (v_of ζ) w / nw) := by
      rw [eval_jacobiPoly_symm_eq_sum, mul_sum]
      refine sum_congr rfl fun j hj ↦ ?_
      have hj' : 2 * j ≤ k := by have := mem_range.mp hj; omega
      have hpow : nw ^ k = nw ^ (k - 2 * j) * (nw ^ 2) ^ j := by
        rw [← pow_mul, ← pow_add, show k - 2 * j + 2 * j = k by omega]
      have hrat : nw ^ k * (inner ℝ (v_of ζ) w / nw) ^ (k - 2 * j) =
          inner ℝ (v_of ζ) w ^ (k - 2 * j) * (nw ^ 2) ^ j := by
        rw [div_pow, hpow, mul_comm (nw ^ (k - 2 * j)), mul_assoc,
          mul_div_cancel₀ _ (pow_ne_zero _ hnw.ne')]; ring
      calc Pk.coeff (k - 2 * j) * inner ℝ (v_of ζ) w ^ (k - 2 * j) * (nw ^ 2) ^ j
          = Pk.coeff (k - 2 * j) * (inner ℝ (v_of ζ) w ^ (k - 2 * j) * (nw ^ 2) ^ j) := by
            ring
        _ = nw ^ k * (Pk.coeff (k - 2 * j) * (inner ℝ (v_of ζ) w / nw) ^ (k - 2 * j)) := by
            rw [← hrat]; ring
    have hH_eq : eval w.ofLp H = nw ^ k * Pk.eval y := by
      have hsc : w.ofLp = nw • (nw⁻¹ • w.ofLp) := by ext i; simp [hnw.ne']
      rw [hsc, (isHomogeneous_harmonicGegenbauerPoly p k).eval_smul]
      congr 1; rw [eval_harmonicGegenbauerPoly_unit hp0]
      · simp only [Pi.smul_apply, smul_eq_mul, ← div_eq_inv_mul]; rfl
      · simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← mul_sum, vec_sum_sq]
        dsimp only [nw]; field_simp [hnw.ne']
    have hinner (ζ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (p - 1))) 1) :
        inner ℝ (v_of ζ) w = x * w.ofLp ⟨0, hp0⟩ +
          s * inner ℝ (ζ : EuclideanSpace ℝ (Fin (p - 1))) wperp := by
      rw [PiLp.inner_apply, ← add_sum_erase _ _ (mem_univ (⟨0, hp0⟩ : Fin p)),
        sum_erase_zero_eq hp0, PiLp.inner_apply, mul_sum]
      refine congrArg₂ (· + ·) (by simp [v_of, mul_comm]) (sum_congr rfl fun l _ ↦ ?_)
      simp only [v_of, wperp, show l.val + 1 ≠ 0 from Nat.succ_ne_zero _, ↓reduceDIte,
        Nat.add_sub_cancel, RCLike.inner_apply, conj_trivial]; ring
    simp_rw [hK_eq, integral_const_mul, hH_eq]
    rw [show (Pk.eval x / Pk.eval 1) * (nw ^ k * Pk.eval y) =
        nw ^ k * (Pk.eval x * Pk.eval y / Pk.eval 1) by ring]
    congr 1
    by_cases hwp : wperp = 0
    · have hy_sq : y ^ 2 = 1 := by
        have ht0 : t' = 0 := by simp [t', hwp]
        nlinarith
      have harg (ζ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (p - 1))) 1) :
          inner ℝ (v_of ζ) w / nw = x * y := by
        rw [hinner, hwp, inner_zero_right, mul_zero, add_zero, mul_div_assoc]
      simp_rw [harg]; rw [integral_const, probReal_univ, one_smul]
      rcases sq_eq_one_iff.mp hy_sq with hy1 | hy1
      · rw [hy1, mul_one, mul_div_cancel_right₀ _ hP1_pos.ne']
      · rw [hy1, mul_neg_one]
        have hneg (z : ℝ) : Pk.eval (-z) = (-1 : ℝ) ^ k * Pk.eval z := by
          simpa [Pk, Polynomial.eval_comp] using congrArg (Polynomial.eval z)
            (Polynomial.jacobiPoly_comp_neg_X (K := ℝ)
              ((p : ℝ) / 2 - 3 / 2) ((p : ℝ) / 2 - 3 / 2) k)
        rw [hneg x, hneg 1]; field_simp [hP1_pos.ne']
    · have hwp_pos : 0 < ‖wperp‖ := norm_pos_iff.mpr hwp
      let ζ₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (p - 1))) 1 :=
        ⟨‖wperp‖⁻¹ • wperp, by simp [norm_smul, hwp_pos.ne']⟩
      have harg (ζ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (p - 1))) 1) :
          inner ℝ (v_of ζ) w / nw = x * y + s * t' *
            inner ℝ (ζ₀ : EuclideanSpace ℝ (Fin (p - 1)))
              (ζ : EuclideanSpace ℝ (Fin (p - 1))) := by
        rw [hinner, real_inner_comm wperp (ζ : EuclideanSpace ℝ (Fin (p - 1))),
          show inner ℝ wperp (ζ : EuclideanSpace ℝ (Fin (p - 1))) = ‖wperp‖ *
            inner ℝ (ζ₀ : EuclideanSpace ℝ (Fin (p - 1)))
              (ζ : EuclideanSpace ℝ (Fin (p - 1))) by
            simp only [ζ₀, inner_smul_left, RCLike.conj_to_real]; field_simp [hwp_pos.ne']]
        dsimp only [y, t']; ring
      simp_rw [harg]
      exact integral_jacobiPoly_sphere_product hp k ζ₀ hxs hyt

private lemma avgV_rot_factor {p r : ℕ} (hp : 4 ≤ p) (hpr : p < r) (k m : ℕ)
    {cθ sθ : ℝ} (hcs : cθ ^ 2 + sθ ^ 2 = 1)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1) (t : ℝ) (ht : 0 ≤ t) :
    eval (Fin.append (u : EuclideanSpace ℝ (Fin p)).ofLp (t • (e0Vec r (by omega)).ofLp))
      (avgV p r (linearSubst (rotMatrix p r hpr.le cθ sθ) (jacobiUVPoly p r k m))) =
      (eval (u : EuclideanSpace ℝ (Fin p)).ofLp (harmonicGegenbauerPoly p k) /
        (Polynomial.jacobiPoly ℝ ((p : ℝ) / 2 - 3 / 2) ((p : ℝ) / 2 - 3 / 2) k).eval 1) *
        eval (Fin.append (e0Vec p (by omega)).ofLp (t • (e0Vec r (by omega)).ofLp))
          (avgV p r (linearSubst (rotMatrix p r hpr.le cθ sθ) (jacobiUVPoly p r k m))) := by
  have hp0 : 0 < p := by omega
  have hr0 : 0 < r := by omega
  have hr1 : 1 ≤ r := by omega
  have : NeZero (p - 1) := ⟨by omega⟩
  have : NeZero r := ⟨by omega⟩
  set a : ℝ := (r : ℝ) / 2 - 1; set b : ℝ := (p : ℝ) / 2 - 1
  set M := rotMatrix p r hpr.le cθ sθ
  set P_θ : MvPolynomial (Fin (p + r)) ℝ := linearSubst M (jacobiUVPoly p r k m)
  set F_θ : MvPolynomial (Fin (p + r)) ℝ := avgV p r P_θ
  set H := harmonicGegenbauerPoly p k
  set Pk := Polynomial.jacobiPoly ℝ ((p : ℝ) / 2 - 3 / 2) ((p : ℝ) / 2 - 3 / 2) k
  have hu_sq : ∑ i : Fin p, ((u : EuclideanSpace ℝ (Fin p)).ofLp i) ^ 2 = 1 := sphere_sum_sq u
  set x := (u : EuclideanSpace ℝ (Fin p)).ofLp ⟨0, hp0⟩
  have hx_le : x ^ 2 ≤ 1 := by
    have hle : x ^ 2 ≤ ∑ i : Fin p, ((u : EuclideanSpace ℝ (Fin p)).ofLp i) ^ 2 :=
      single_le_sum (f := fun i : Fin p ↦ ((u : EuclideanSpace ℝ (Fin p)).ofLp i) ^ 2)
        (fun _ _ ↦ sq_nonneg _) (mem_univ (⟨0, hp0⟩ : Fin p))
    linarith
  set s := Real.sqrt (1 - x ^ 2)
  have hxs : x ^ 2 + s ^ 2 = 1 := by rw [Real.sq_sqrt (by linarith)]; ring
  have hev_t : ‖(WithLp.toLp 2 (t • (e0Vec r hr0).ofLp) : EuclideanSpace ℝ (Fin r))‖ = t := by
    have : (WithLp.toLp 2 (t • (e0Vec r hr0).ofLp) : EuclideanSpace ℝ (Fin r)) = t • e0Vec r hr0 :=
      rfl
    rw [this, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht, norm_e0Vec, mul_one]
  obtain ⟨Ru, hRu_e0, _⟩ := exists_linearIsometryEquiv_map_eq_fixing (e0Vec p hp0)
    (u : EuclideanSpace ℝ (Fin p)) 0 (by rw [norm_e0Vec]; simp) (by simp)
  set v₀ := Ru.symm (e0Vec p hp0)
  have hv₀_norm : ‖v₀‖ = 1 := by rw [LinearIsometryEquiv.norm_map, norm_e0Vec]
  have hv₀_inner : inner ℝ (e0Vec p hp0) v₀ = x := by
    rw [← Ru.inner_map_map, hRu_e0, Ru.apply_symm_apply, PiLp.inner_apply, sum_eq_single ⟨0, hp0⟩]
    · simp [e0Vec_apply, x]
    · intro i _ hi; simp [e0Vec_apply, Fin.ext_iff.not.mp hi]
    · intro h; exact absurd (mem_univ _) h
  let v_of (ζ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (p - 1))) 1) : EuclideanSpace ℝ (Fin p) :=
    WithLp.toLp 2 fun i : Fin p ↦
      if h : i.val = 0 then x
      else s * (ζ : EuclideanSpace ℝ (Fin (p - 1))).ofLp ⟨i.val - 1, by omega⟩
  have hv_norm (ζ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (p - 1))) 1) : ‖v_of ζ‖ = 1 := by
    have hsq : ‖v_of ζ‖ ^ 2 = 1 := by
      rw [← vec_sum_sq, ← add_sum_erase _ _ (mem_univ (⟨0, hp0⟩ : Fin p)), sum_erase_zero_eq hp0]
      have hrest : ∑ l : Fin (p - 1), (v_of ζ).ofLp ⟨l.val + 1, by omega⟩ ^ 2 = s ^ 2 := by
        simp only [v_of, show ∀ l : Fin (p - 1), l.val + 1 ≠ 0 from fun _ ↦ Nat.succ_ne_zero _,
          ↓reduceDIte, Nat.add_sub_cancel, mul_pow, ← mul_sum, sphere_sum_sq ζ, mul_one]
      simp only [v_of, ↓reduceDIte] at hrest ⊢; linarith
    nlinarith [norm_nonneg (v_of ζ)]
  have hv_inner (ζ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (p - 1))) 1) :
      inner ℝ (e0Vec p hp0) (v_of ζ) = x := by
    rw [PiLp.inner_apply, sum_eq_single ⟨0, hp0⟩]
    · simp [e0Vec_apply, v_of]
    · intro i _ hi; simp [e0Vec_apply, Fin.ext_iff.not.mp hi]
    · intro h; exact absurd (mem_univ _) h
  let w_fn (η : Metric.sphere (0 : EuclideanSpace ℝ (Fin r)) 1) : EuclideanSpace ℝ (Fin p) :=
    WithLp.toLp 2 fun i : Fin p ↦
      cθ * (e0Vec p hp0).ofLp i +
        sθ * (t * (η : EuclideanSpace ℝ (Fin r)).ofLp (Fin.castLE hpr.le i))
  let J_fn (η : Metric.sphere (0 : EuclideanSpace ℝ (Fin r)) 1) : ℝ :=
    ∑ i ∈ range (m + 1), jacobiUVCoeff a b k m i * (‖w_fn η‖ ^ 2) ^ i *
      (1 + t ^ 2 - ‖w_fn η‖ ^ 2) ^ (m - i)
  let K_fn (ζ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (p - 1))) 1)
      (η : Metric.sphere (0 : EuclideanSpace ℝ (Fin r)) 1) : ℝ :=
    ∑ j ∈ range (k / 2 + 1), Pk.coeff (k - 2 * j) * inner ℝ (v_of ζ) (w_fn η) ^ (k - 2 * j) *
      (‖w_fn η‖ ^ 2) ^ j
  have heval_const (ζ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (p - 1))) 1) :
      eval (Fin.append (u : EuclideanSpace ℝ (Fin p)).ofLp (t • (e0Vec r hr0).ofLp)) F_θ =
        ∫ η : Metric.sphere (0 : EuclideanSpace ℝ (Fin r)) 1, J_fn η * K_fn ζ η
          ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin r)) := by
    obtain ⟨Sζ, hSζ_v, hSζ_e0⟩ := exists_linearIsometryEquiv_map_eq_fixing (v_of ζ) v₀ (e0Vec p hp0)
      (by rw [hv_norm, hv₀_norm]) (by rw [hv_inner, hv₀_inner])
    set Rζ : EuclideanSpace ℝ (Fin p) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin p) := Sζ.trans Ru
    have hRζ_e0 : Rζ (e0Vec p hp0) = (u : EuclideanSpace ℝ (Fin p)) := by simp [Rζ, hSζ_e0, hRu_e0]
    have hRζ_inv : Rζ.symm (e0Vec p hp0) = v_of ζ := by
      change Sζ.symm v₀ = v_of ζ; rw [← hSζ_v, Sζ.symm_apply_apply]
    set Rext := extendIsometry hpr.le Rζ
    rw [eval_avgV hr1, hev_t]
    have hcont : Continuous (fun η : Metric.sphere (0 : EuclideanSpace ℝ (Fin r)) 1 ↦
        eval (Fin.append (u : EuclideanSpace ℝ (Fin p)).ofLp
          (t • (η : EuclideanSpace ℝ (Fin r)).ofLp)) P_θ) := by
      have heq : (fun η : Metric.sphere (0 : EuclideanSpace ℝ (Fin r)) 1 ↦
          eval (Fin.append (u : EuclideanSpace ℝ (Fin p)).ofLp
            (t • (η : EuclideanSpace ℝ (Fin r)).ofLp)) P_θ) =
          fun η : Metric.sphere (0 : EuclideanSpace ℝ (Fin r)) 1 ↦
            ∑ α ∈ P_θ.support, P_θ.coeff α * ∏ idx : Fin (p + r),
              (Fin.append (u : EuclideanSpace ℝ (Fin p)).ofLp
                (t • (η : EuclideanSpace ℝ (Fin r)).ofLp) idx) ^ (α idx) := by
        ext η; rw [eval_eq']
      rw [heq]; fun_prop
    conv_lhs => rw [← Rext.map_uniformSphereMeasure]
    rw [integral_map (Rext.continuous.subtype_map _).measurable.aemeasurable
      hcont.aestronglyMeasurable]
    refine integral_congr_ae (ae_of_all _ fun η ↦ ?_)
    simp only [P_θ, eval_linearSubst, jacobiUVPoly_def, map_mul, eval_rename]
    set v' := t • (Rext (η : EuclideanSpace ℝ (Fin r))).ofLp
    set x' := M.mulVec (Fin.append (u : EuclideanSpace ℝ (Fin p)).ofLp v')
    have hx'U : (fun i : Fin p ↦ x' (Fin.castAdd r i)) = (Rζ (w_fn η)).ofLp := by
      ext i; dsimp only [x']; rw [(rotMatrix_mulVec_append hpr.le cθ sθ _ _).1 i]
      have hv'i : v' (Fin.castLE hpr.le i) = t * (Rζ (WithLp.toLp 2 fun l : Fin p ↦
          (η : EuclideanSpace ℝ (Fin r)).ofLp (Fin.castLE hpr.le l))).ofLp i := by
        simp [v', Rext, extendIsometry, i.isLt]
      have hw_eq : w_fn η = cθ • e0Vec p hp0 + (sθ * t) •
          WithLp.toLp 2 (fun l : Fin p ↦ (η : EuclideanSpace ℝ (Fin r)).ofLp (Fin.castLE hpr.le l))
            := by
        ext l; simp [w_fn, mul_assoc]
      rw [hv'i, ← hRζ_e0, hw_eq, map_add, map_smul, map_smul]; simp [mul_assoc]
    have hU_sq : eval x' (uSq p r) = ‖w_fn η‖ ^ 2 := by
      simp only [uSq_def, eval_rename, eval_normSq, Function.comp_def, hx'U, vec_sum_sq,
        Rζ.norm_map]
    have hV_sq : eval x' (vSq p r) = 1 + t ^ 2 - ‖w_fn η‖ ^ 2 := by
      have htot := norm_sq_rotMatrix_mulVec hpr.le hcs (u : EuclideanSpace ℝ (Fin p)).ofLp v'
      have hv'_sq : ∑ j : Fin r, v' j ^ 2 = t ^ 2 := by
        have h1 := vec_sum_sq (t • Rext (η : EuclideanSpace ℝ (Fin r)))
        rw [norm_smul, Rext.norm_map, Real.norm_eq_abs, abs_of_nonneg ht,
          show ‖(η : EuclideanSpace ℝ (Fin r))‖ = 1 by simp, mul_one] at h1
        exact h1
      have hV_ev : eval x' (vSq p r) = ∑ j : Fin r, x' (Fin.natAdd p j) ^ 2 := by
        simp [vSq_def, eval_rename, eval_normSq, Function.comp_def]
      have hU_ev : eval x' (uSq p r) = ∑ i : Fin p, x' (Fin.castAdd r i) ^ 2 := by
        simp [uSq_def, eval_rename, eval_normSq, Function.comp_def]
      linarith
    have hJ_eq : eval x' (∑ i ∈ range (m + 1), C (jacobiUVCoeff a b k m i) *
        uSq p r ^ i * vSq p r ^ (m - i)) = J_fn η := by
      simp only [map_sum, map_mul, map_pow, eval_C, hU_sq, hV_sq, J_fn]
    have hH_eq : eval (x' ∘ Fin.castAdd r) H = K_fn ζ η := by
      have hcomp : x' ∘ Fin.castAdd r = (Rζ (w_fn η)).ofLp := hx'U
      rw [hcomp, show H = harmonicGegenbauerPoly p k from rfl]
      simp only [harmonicGegenbauerPoly_def, hp0, ↓reduceDIte, map_sum]
      refine sum_congr rfl fun j _ ↦ ?_
      have h0_eq : (Rζ (w_fn η)).ofLp ⟨0, hp0⟩ = inner ℝ (v_of ζ) (w_fn η) := by
        have h1 : (Rζ (w_fn η)).ofLp ⟨0, hp0⟩ = inner ℝ (e0Vec p hp0) (Rζ (w_fn η)) := by
          rw [PiLp.inner_apply, sum_eq_single ⟨0, hp0⟩]
          · simp [e0Vec_apply]
          · intro i _ hi; simp [e0Vec_apply, Fin.ext_iff.not.mp hi]
          · intro h; exact absurd (mem_univ _) h
        rw [h1, ← Rζ.symm.inner_map_map, Rζ.symm_apply_apply, hRζ_inv]
      have hN_eq : eval (Rζ (w_fn η)).ofLp (normSq (Fin p) ℝ) = ‖w_fn η‖ ^ 2 := by
        rw [eval_normSq, vec_sum_sq, Rζ.norm_map]
      simp only [map_mul, map_pow, eval_C, eval_X, h0_eq, hN_eq]; rfl
    change eval x' _ * eval (x' ∘ Fin.castAdd r) H = J_fn η * K_fn ζ η
    rw [hJ_eq, hH_eq]
  have hK_avg (η : Metric.sphere (0 : EuclideanSpace ℝ (Fin r)) 1) :
      ∫ ζ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (p - 1))) 1, K_fn ζ η
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin (p - 1))) =
        (Pk.eval x / Pk.eval 1) * eval (w_fn η).ofLp H :=
    integral_harmonicGegenbauer_eq_mul hp k hxs (w_fn η)
  have hcont_JK : Continuous (Function.uncurry fun
      (ζ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (p - 1))) 1)
      (η : Metric.sphere (0 : EuclideanSpace ℝ (Fin r)) 1) ↦ J_fn η * K_fn ζ η) := by
    have hw_cont : Continuous w_fn := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦
      continuous_const.add (continuous_const.mul (continuous_const.mul
        ((EuclideanSpace.proj (Fin.castLE hpr.le i)).continuous.comp continuous_subtypeVal))))
    have hv_cont : Continuous v_of := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ by
      split_ifs with h
      · exact continuous_const
      · exact continuous_const.mul ((EuclideanSpace.proj _).continuous.comp continuous_subtypeVal))
    have hJ_cont : Continuous J_fn := by dsimp only [J_fn]; fun_prop
    have hK_cont : Continuous (Function.uncurry K_fn) := by
      change Continuous (fun q : _ × _ ↦ K_fn q.1 q.2); dsimp only [K_fn]; fun_prop
    exact (hJ_cont.comp continuous_snd).mul hK_cont
  have hswap := integral_integral_swap
    (μ := TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin (p - 1))))
    (ν := TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin r)))
    (hcont_JK.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  have hlhs_avg :
      eval (Fin.append (u : EuclideanSpace ℝ (Fin p)).ofLp (t • (e0Vec r hr0).ofLp)) F_θ =
      ∫ ζ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (p - 1))) 1,
        ∫ η : Metric.sphere (0 : EuclideanSpace ℝ (Fin r)) 1, J_fn η * K_fn ζ η
          ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin r))
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin (p - 1))) := by
    conv_rhs => arg 2; ext ζ; rw [← heval_const ζ]
    rw [integral_const, probReal_univ, one_smul]
  have he0_eval : eval (Fin.append (e0Vec p hp0).ofLp (t • (e0Vec r hr0).ofLp)) F_θ =
      ∫ η : Metric.sphere (0 : EuclideanSpace ℝ (Fin r)) 1, J_fn η * eval (w_fn η).ofLp H
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin r)) := by
    rw [eval_avgV hr1, hev_t]
    refine integral_congr_ae (ae_of_all _ fun η ↦ ?_)
    simp only [P_θ, eval_linearSubst, jacobiUVPoly_def, map_mul, eval_rename]
    set v' := t • (η : EuclideanSpace ℝ (Fin r)).ofLp
    set x' := M.mulVec (Fin.append (e0Vec p hp0).ofLp v')
    have hx'U : x' ∘ Fin.castAdd r = (w_fn η).ofLp := funext fun i ↦ by
      dsimp only [Function.comp_apply, x']
      rw [(rotMatrix_mulVec_append hpr.le cθ sθ _ _).1 i]; rfl
    have hU_sq : eval x' (uSq p r) = ‖w_fn η‖ ^ 2 := by
      simp only [uSq_def, eval_rename, eval_normSq, hx'U, vec_sum_sq]
    have hV_sq : eval x' (vSq p r) = 1 + t ^ 2 - ‖w_fn η‖ ^ 2 := by
      have htot := norm_sq_rotMatrix_mulVec hpr.le hcs (e0Vec p hp0).ofLp v'
      have hv'_sq : ∑ j : Fin r, v' j ^ 2 = t ^ 2 := by
        have h1 := vec_sum_sq (t • (η : EuclideanSpace ℝ (Fin r)))
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht,
          show ‖(η : EuclideanSpace ℝ (Fin r))‖ = 1 by simp, mul_one] at h1
        exact h1
      have hV_ev : eval x' (vSq p r) = ∑ j : Fin r, x' (Fin.natAdd p j) ^ 2 := by
        simp [vSq_def, eval_rename, eval_normSq, Function.comp_def]
      have hU_ev : eval x' (uSq p r) = ∑ i : Fin p, x' (Fin.castAdd r i) ^ 2 := by
        simp [uSq_def, eval_rename, eval_normSq, Function.comp_def]
      have he0_sq := e0Vec_sum_sq hp0
      linarith
    have hJ_eq : eval x' (∑ i ∈ range (m + 1), C (jacobiUVCoeff a b k m i) *
        uSq p r ^ i * vSq p r ^ (m - i)) = J_fn η := by
      simp only [map_sum, map_mul, map_pow, eval_C, hU_sq, hV_sq, J_fn]
    rw [hJ_eq, hx'U]
  rw [hlhs_avg, hswap, eval_harmonicGegenbauerPoly_unit hp0 k hu_sq, he0_eval, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun η ↦ ?_)
  dsimp only; rw [integral_const_mul, hK_avg η]; ring

private lemma avgV_rot_exists_const {p r : ℕ} (hp : 4 ≤ p) (hpr : p < r)
    (k m : ℕ) {cθ sθ : ℝ} (hcs : cθ ^ 2 + sθ ^ 2 = 1) :
    ∃ c_const : ℝ,
      avgV p r (linearSubst (rotMatrix p r hpr.le cθ sθ) (jacobiUVPoly p r k m)) =
        C c_const * jacobiUVPoly p r k m := by
  have hp0 : 0 < p := by omega
  have hr0 : 0 < r := by omega
  have hr1 : 1 ≤ r := by omega
  set M := rotMatrix p r hpr.le cθ sθ
  have hM : M * M.transpose = 1 := rotMatrix_mul_transpose hpr.le hcs
  set P_θ : MvPolynomial (Fin (p + r)) ℝ := linearSubst M (jacobiUVPoly p r k m)
  set F_θ : MvPolynomial (Fin (p + r)) ℝ := avgV p r P_θ
  set H := harmonicGegenbauerPoly p k
  set Pk := Polynomial.jacobiPoly ℝ ((p : ℝ) / 2 - 3 / 2) ((p : ℝ) / 2 - 3 / 2) k
  have hP1_pos : 0 < Pk.eval 1 := eval_harmonicGegenbauerPoly_pos (by omega) k
  have hP_lap : laplacian P_θ = 0 := by
    rw [laplacian_linearSubst_of_mul_transpose_eq_one hM, laplacian_jacobiUVPoly, map_zero]
  have hF_lap : laplacian F_θ = 0 := by rw [laplacian_avgV hr1, hP_lap, avgV_zero]
  have hP_hom : P_θ.IsHomogeneous (2 * m + k) := by
    have hmem : jacobiUVPoly p r k m ∈ harmonicSubmodule (Fin (p + r)) ℝ (2 * m + k) :=
      mem_harmonicSubmodule_iff.mpr
        ⟨isHomogeneous_jacobiUVPoly p r k m, laplacian_jacobiUVPoly p r k m⟩
    exact (mem_harmonicSubmodule_iff.mp (linearSubst_mem_harmonicSubmodule hM hmem)).1
  obtain ⟨Fj, hFj_hom, hF_decomp⟩ := avgV_homog_decomp hr1 hP_hom
  have hfact := avgV_rot_factor hp hpr k m hcs
  have hFj_sphere (j : ℕ) (hj : j ≤ m + k / 2)
      (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1) :
      eval (u : EuclideanSpace ℝ (Fin p)).ofLp (Fj j) =
        (eval (e0Vec p hp0).ofLp (Fj j) / Pk.eval 1) *
          eval (u : EuclideanSpace ℝ (Fin p)).ofLp H := by
    let pL : ℝ[X] := ∑ l ∈ range (m + k / 2 + 1),
      _root_.Polynomial.C (eval (u : EuclideanSpace ℝ (Fin p)).ofLp (Fj l)) *
        _root_.Polynomial.X ^ l
    let pR : ℝ[X] := ∑ l ∈ range (m + k / 2 + 1),
      _root_.Polynomial.C ((eval (u : EuclideanSpace ℝ (Fin p)).ofLp H / Pk.eval 1) *
        eval (e0Vec p hp0).ofLp (Fj l)) * _root_.Polynomial.X ^ l
    have hpeq : pL = pR := by
      by_contra hne
      have hne' : pL - pR ≠ 0 := sub_ne_zero.mpr hne
      have hroots : Set.Ioi (0 : ℝ) ⊆ {z : ℝ | (pL - pR).IsRoot z} := fun z hz ↦ by
        change (pL - pR).eval z = 0
        rw [_root_.Polynomial.eval_sub, sub_eq_zero]
        have hev_p (f : ℕ → ℝ) :
            (∑ l ∈ range (m + k / 2 + 1),
                _root_.Polynomial.C (f l) * _root_.Polynomial.X ^ l).eval z =
              ∑ l ∈ range (m + k / 2 + 1), f l * z ^ l := by
          rw [← _root_.Polynomial.coe_evalRingHom, map_sum]
          exact sum_congr rfl fun l _ ↦ by simp
        rw [hev_p, hev_p]
        have hf := hfact u (Real.sqrt z) (Real.sqrt_nonneg z)
        have hV_eval (w : Fin p → ℝ) :
            eval (Fin.append w (Real.sqrt z • (e0Vec r hr0).ofLp)) (vSq p r) = z := by
          simp only [vSq_def, eval_rename, eval_normSq, Function.comp_def, Fin.append_right]
          have h1 := vec_sum_sq (Real.sqrt z • e0Vec r hr0)
          rw [norm_smul, norm_e0Vec, mul_one, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg z),
            Real.sq_sqrt (le_of_lt hz)] at h1
          exact h1
        have hcast (w : Fin p → ℝ) :
            Fin.append w (Real.sqrt z • (e0Vec r hr0).ofLp) ∘ Fin.castAdd r = w :=
          funext fun i ↦ Fin.append_left _ _ i
        change eval _ (avgV p r P_θ) = _ * eval _ (avgV p r P_θ) at hf
        rw [hF_decomp] at hf
        simp only [map_sum, map_mul, map_pow, eval_rename, hcast, hV_eval, mul_sum] at hf
        dsimp only [H, Pk]; simpa only [mul_assoc] using hf
      exact (Set.Ioi_infinite (0 : ℝ))
        ((_root_.Polynomial.finite_setOfPred_isRoot hne').subset hroots)
    have hpc (f : ℕ → ℝ) :
        (∑ l ∈ range (m + k / 2 + 1),
          _root_.Polynomial.C (f l) * _root_.Polynomial.X ^ l).coeff j = f j := by
      simp [mem_range.mpr (Nat.lt_succ_of_le hj)]
    have hc := congrArg (fun q : ℝ[X] ↦ q.coeff j) hpeq
    rw [hpc, hpc] at hc; rw [hc]; ring
  have hH_sq_ne : sphereAvg (H * H) ≠ 0 := by
    intro h0
    rw [sphereAvg_def, MeasureTheory.average_eq] at h0
    have hint0 : ∫ η : Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1,
        sphereEval (H * H) η ∂(volume : Measure (EuclideanSpace ℝ (Fin p))).toSphere = 0 := by
      have hne_area :
          ((volume : Measure (EuclideanSpace ℝ (Fin p))).toSphere.real Set.univ)⁻¹ ≠ 0 := by
        obtain ⟨p', hp'⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by omega⟩
        subst hp'
        rw [toSphere_volume_fin_succ_real_univ p']
        exact inv_ne_zero (TauCeti.roundSphereVolume_pos p').ne'
      exact smul_eq_zero.mp h0 |>.resolve_left hne_area
    have h1 := (integral_eq_zero_iff_of_nonneg
      (fun η : Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1 ↦ by
        change 0 ≤ sphereEval (H * H) η; simp [sphereEval_apply, mul_self_nonneg])
      (integrable_sphereEval (H * H))).mp hint0
    have h2 := (Continuous.ae_eq_iff_eq _ (sphereEval (H * H)).continuous continuous_const).mp h1
    let e0s : Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1 := ⟨e0Vec p hp0, by simp [norm_e0Vec]⟩
    have h3 : eval (e0Vec p hp0).ofLp H * eval (e0Vec p hp0).ofLp H = 0 := by
      have h2e := congrFun h2 e0s
      dsimp only [e0s] at h2e
      rw [sphereEval_apply, map_mul] at h2e
      exact h2e
    have h3' : eval (e0Vec p hp0).ofLp H = 0 := mul_self_eq_zero.mp h3
    rw [eval_harmonicGegenbauerPoly_unit hp0 k (e0Vec_sum_sq hp0), e0Vec_apply] at h3'
    simp only [↓reduceIte] at h3'
    exact hP1_pos.ne' h3'
  have hFj_zero_gt (j : ℕ) (hj : j ≤ m + k / 2) (hjm : m < j) : Fj j = 0 := by
    set c := eval (e0Vec p hp0).ofLp (Fj j) / Pk.eval 1
    have horth : sphereAvg (Fj j * H) = 0 := by
      have hmem : Fj j ∈ homogeneousSubmodule (Fin p) ℝ (2 * m + k - 2 * j) := hFj_hom j hj
      rw [homogeneousSubmodule_eq_iSup_map_mulLeft_normSq_pow] at hmem
      let S : Submodule ℝ (MvPolynomial (Fin p) ℝ) :=
        { carrier := {Q | sphereAvg (Q * H) = 0}
          add_mem' := fun {a b} ha hb ↦ by
            change sphereAvg (a * H) = 0 at ha; change sphereAvg (b * H) = 0 at hb
            change sphereAvg ((a + b) * H) = 0; rw [add_mul, sphereAvg_add, ha, hb, add_zero]
          zero_mem' := by change sphereAvg (0 * H) = 0; simp
          smul_mem' := fun s {Q} hQ ↦ by
            change sphereAvg (Q * H) = 0 at hQ; change sphereAvg ((s • Q) * H) = 0
            rw [smul_mul_assoc, sphereAvg_smul, hQ, mul_zero] }
      have hle : (⨆ l ≤ (2 * m + k - 2 * j) / 2,
          (harmonicSubmodule (Fin p) ℝ (2 * m + k - 2 * j - 2 * l)).map
            (LinearMap.mulLeft ℝ (normSq (Fin p) ℝ ^ l))) ≤ S := by
        refine iSup₂_le fun l hl ↦ Submodule.map_le_iff_le_comap.mpr fun h hh ↦ ?_
        change sphereAvg (normSq (Fin p) ℝ ^ l * h * H) = 0
        rw [mul_assoc, sphereAvg_normSq_pow_mul]
        have hH_mem : H ∈ harmonicSubmodule (Fin p) ℝ k :=
          mem_harmonicSubmodule_iff.mpr ⟨isHomogeneous_harmonicGegenbauerPoly p k,
            laplacian_harmonicGegenbauerPoly p k⟩
        rw [sphereAvg_def, MeasureTheory.average_eq]
        have hint0 : ∫ η : Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1,
            sphereEval (h * H) η ∂(volume : Measure (EuclideanSpace ℝ (Fin p))).toSphere = 0 := by
          have heq : (fun η : Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1 ↦
                sphereEval (h * H) η) =
              (fun η : Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1 ↦
                sphereEval h η * sphereEval H η) := by
            ext η; simp [sphereEval_apply, map_mul]
          rw [heq]
          exact integral_sphereEval_mul_toSphere_eq_zero_of_ne hh hH_mem (by omega)
        rw [hint0, smul_zero]
      exact hle hmem
    have havg_eq : sphereAvg (Fj j * H) = c * sphereAvg (H * H) := by
      rw [sphereAvg_def, sphereAvg_def, ← average_const_mul]
      refine average_congr (ae_of_all _ fun u ↦ ?_)
      change (sphereEval (Fj j * H)) u = c * (sphereEval (H * H)) u
      rw [sphereEval_apply, sphereEval_apply, map_mul, map_mul]
      simp only [Algebra.algebraMap_self, RingHom.id_apply]
      rw [hFj_sphere j hj u]; ring
    have hc0 : c = 0 := (mul_eq_zero.mp (havg_eq.symm.trans horth)).resolve_right hH_sq_ne
    refine mvPoly_eq_zero_of_homog_of_sphere hp0 (hFj_hom j hj) fun u ↦ ?_
    rw [hFj_sphere j hj u]; change c * _ = 0; rw [hc0, zero_mul]
  have hFj_eq_le (j : ℕ) (hj : j ≤ m) :
      Fj j = C (eval (e0Vec p hp0).ofLp (Fj j) / Pk.eval 1) * normSq (Fin p) ℝ ^ (m - j) * H := by
    set c := eval (e0Vec p hp0).ofLp (Fj j) / Pk.eval 1
    set D := Fj j - C c * normSq (Fin p) ℝ ^ (m - j) * H
    have hD_hom : D.IsHomogeneous (2 * m + k - 2 * j) := by
      refine (hFj_hom j (by omega)).sub ?_
      have h1 : (normSq (Fin p) ℝ ^ (m - j)).IsHomogeneous (2 * (m - j)) := by
        simpa [mul_comm] using (isHomogeneous_normSq (Fin p) ℝ).pow (m - j)
      convert ((isHomogeneous_C _ _).mul h1).mul (isHomogeneous_harmonicGegenbauerPoly p k) using 1
      omega
    refine sub_eq_zero.mp (mvPoly_eq_zero_of_homog_of_sphere hp0 hD_hom fun u ↦ ?_)
    dsimp only [D, c]
    simp only [map_sub, map_mul, map_pow, eval_C, eval_normSq, sphere_sum_sq u, one_pow,
      mul_one, hFj_sphere j (by omega) u, sub_self]
  let g : ℕ → ℝ := fun i ↦ eval (e0Vec p hp0).ofLp (Fj (m - i)) / Pk.eval 1
  have hF_form : F_θ = (∑ i ∈ range (m + 1), C (g i) * uSq p r ^ i * vSq p r ^ (m - i)) *
      rename (Fin.castAdd r) H := by
    dsimp only [F_θ]; rw [hF_decomp, sum_mul]
    have htrunc : (∑ j ∈ range (m + k / 2 + 1), rename (Fin.castAdd r) (Fj j) * vSq p r ^ j) =
        ∑ j ∈ range (m + 1), rename (Fin.castAdd r) (Fj j) * vSq p r ^ j :=
      (sum_subset (range_mono (by omega)) fun j hj hnot ↦ by
        rw [mem_range] at hj hnot
        rw [hFj_zero_gt j (by omega) (by omega), map_zero, zero_mul]).symm
    rw [htrunc]
    refine sum_bij (fun j _ ↦ m - j) (fun j hj ↦ mem_range.mpr (by have := mem_range.mp hj; omega))
      (fun j₁ h₁ j₂ h₂ h ↦ by have := mem_range.mp h₁; have := mem_range.mp h₂; omega)
      (fun i hi ↦ ⟨m - i, mem_range.mpr (by have := mem_range.mp hi; omega),
        by have := mem_range.mp hi; omega⟩) fun j hj ↦ ?_
    rw [hFj_eq_le j (Nat.lt_succ_iff.mp (mem_range.mp hj))]
    simp only [g, uSq_def, map_mul, rename_C, map_pow,
      show m - (m - j) = j by have := mem_range.mp hj; omega]; ring
  rw [hF_form] at hF_lap
  obtain ⟨c_const, hc_const⟩ :=
    coeff_eq_const_mul_jacobiUVCoeff_of_laplacian (by omega) (by omega) k m g hF_lap
  refine ⟨c_const, ?_⟩
  rw [hF_form, jacobiUVPoly_def, ← mul_assoc]; congr 1; rw [mul_sum]
  refine sum_congr rfl fun i hi ↦ ?_
  rw [hc_const i (Nat.lt_succ_iff.mp (mem_range.mp hi)), map_mul]; ring

private lemma avgV_rot_eq_const_mul_jacobiUVPoly {p r : ℕ} (hp : 4 ≤ p) (hpr : p < r)
    (k m : ℕ) {y₂ : ℝ} (hy₂ : y₂ ∈ Set.Ioo (0 : ℝ) 1) :
    avgV p r (linearSubst (rotMatrix p r hpr.le (Real.sqrt y₂) (Real.sqrt (1 - y₂)))
        (jacobiUVPoly p r k m)) =
      C (y₂ ^ ((k : ℝ) / 2) *
          (Polynomial.jacobiPoly ℝ ((p : ℝ) / 2 - 1 + (k : ℝ)) ((r : ℝ) / 2 - 1) m).eval
            (1 - 2 * y₂) /
          (Polynomial.jacobiPoly ℝ ((p : ℝ) / 2 - 1 + (k : ℝ)) ((r : ℝ) / 2 - 1) m).eval (-1)) *
        jacobiUVPoly p r k m := by
  have hp0 : 0 < p := by omega
  have hr0 : 0 < r := by omega
  have hr1 : 1 ≤ r := by omega
  set a : ℝ := (r : ℝ) / 2 - 1; set b : ℝ := (p : ℝ) / 2 - 1
  set cθ : ℝ := Real.sqrt y₂; set sθ : ℝ := Real.sqrt (1 - y₂)
  have hcs : cθ ^ 2 + sθ ^ 2 = 1 := by
    rw [Real.sq_sqrt hy₂.1.le, Real.sq_sqrt (by linarith [hy₂.2])]; ring
  set M := rotMatrix p r hpr.le cθ sθ
  set P_θ : MvPolynomial (Fin (p + r)) ℝ := linearSubst M (jacobiUVPoly p r k m)
  set F_θ : MvPolynomial (Fin (p + r)) ℝ := avgV p r P_θ
  set Pk := Polynomial.jacobiPoly ℝ ((p : ℝ) / 2 - 3 / 2) ((p : ℝ) / 2 - 3 / 2) k
  have hP1_pos : 0 < Pk.eval 1 := eval_harmonicGegenbauerPoly_pos (by omega) k
  obtain ⟨c_const, hF_eq_c⟩ := avgV_rot_exists_const hp hpr k m hcs
  change F_θ = _ at hF_eq_c
  have hc_val : c_const = y₂ ^ ((k : ℝ) / 2) *
      (Polynomial.jacobiPoly ℝ (b + (k : ℝ)) a m).eval (1 - 2 * y₂) /
      (Polynomial.jacobiPoly ℝ (b + (k : ℝ)) a m).eval (-1) := by
    have hev := congrArg (eval (Fin.append (e0Vec p hp0).ofLp (0 : Fin r → ℝ))) hF_eq_c
    have he0_sq := e0Vec_sum_sq hp0
    have hrhs : eval (Fin.append (e0Vec p hp0).ofLp (0 : Fin r → ℝ))
          (C c_const * jacobiUVPoly p r k m) =
        c_const * (Polynomial.jacobiPoly ℝ (b + (k : ℝ)) a m).eval (-1) * Pk.eval 1 := by
      rw [jacobiUVPoly_def, map_mul, eval_C, map_mul,
        eval_jacobiUV_sum a b p r k m _ _ (by simp [he0_sq]), eval_rename,
        show Fin.append (e0Vec p hp0).ofLp (0 : Fin r → ℝ) ∘ Fin.castAdd r =
            (e0Vec p hp0).ofLp from funext fun i ↦ Fin.append_left _ _ i,
        eval_harmonicGegenbauerPoly_unit hp0 k he0_sq, he0_sq, e0Vec_apply,
        show (1 : ℝ) - 2 * 1 = -1 by norm_num]
      simp only [↓reduceIte]; dsimp only [Pk]; ring
    have hlhs : eval (Fin.append (e0Vec p hp0).ofLp (0 : Fin r → ℝ)) F_θ =
        y₂ ^ ((k : ℝ) / 2) * (Polynomial.jacobiPoly ℝ (b + (k : ℝ)) a m).eval (1 - 2 * y₂) *
          Pk.eval 1 := by
      have : Nonempty (Fin r) := ⟨⟨0, hr0⟩⟩
      rw [eval_avgV hr1]
      have hzero : ‖(WithLp.toLp 2 (0 : Fin r → ℝ) : EuclideanSpace ℝ (Fin r))‖ = 0 := by
        change ‖(0 : EuclideanSpace ℝ (Fin r))‖ = 0; simp
      rw [hzero]
      simp only [zero_smul, integral_const, probReal_univ, one_smul, P_θ, eval_linearSubst]
      set x' := M.mulVec (Fin.append (e0Vec p hp0).ofLp (0 : Fin r → ℝ))
      have hx'U_i (i : Fin p) : x' (Fin.castAdd r i) = cθ * (e0Vec p hp0).ofLp i := by
        simpa [x', M, Pi.zero_apply] using
          (rotMatrix_mulVec_append hpr.le cθ sθ (e0Vec p hp0).ofLp (0 : Fin r → ℝ)).1 i
      have hx'U : (fun i : Fin p ↦ x' (Fin.castAdd r i)) = cθ • (e0Vec p hp0).ofLp :=
        funext fun i ↦ hx'U_i i
      have hx'uSq : ∑ i : Fin p, x' (Fin.castAdd r i) ^ 2 = y₂ := by
        simp_rw [hx'U_i]
        simp only [mul_pow, ← mul_sum, he0_sq, mul_one, cθ, Real.sq_sqrt hy₂.1.le]
      have hx'tot : ∑ i : Fin p, x' (Fin.castAdd r i) ^ 2 +
          ∑ j : Fin r, x' (Fin.natAdd p j) ^ 2 = 1 := by
        rw [norm_sq_rotMatrix_mulVec hpr.le hcs]; simp [he0_sq]
      have hx'_eq : x' = Fin.append (fun i : Fin p ↦ x' (Fin.castAdd r i))
          (fun j : Fin r ↦ x' (Fin.natAdd p j)) :=
        funext fun idx ↦ Fin.addCases (fun i ↦ by simp) (fun j ↦ by simp) idx
      rw [jacobiUVPoly_def, map_mul]
      conv_lhs => arg 1; rw [hx'_eq]
      rw [eval_jacobiUV_sum a b p r k m _ _ hx'tot, hx'uSq, eval_rename,
        show x' ∘ Fin.castAdd r = cθ • (e0Vec p hp0).ofLp from hx'U,
        (isHomogeneous_harmonicGegenbauerPoly p k).eval_smul,
        eval_harmonicGegenbauerPoly_unit hp0 k he0_sq, e0Vec_apply]
      have hc_pow : cθ ^ k = y₂ ^ ((k : ℝ) / 2) := by
        dsimp only [cθ]; rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hy₂.1.le]
        ring_nf
      simp only [↓reduceIte, hc_pow]; ring
    rw [hlhs, hrhs] at hev
    have hne_m := eval_neg_one_jacobiPoly_ne_zero (a := a) (b := b) (by
      have hp4 : (4 : ℝ) ≤ (p : ℝ) := Nat.cast_le.mpr hp
      have hpr' : (p : ℝ) < (r : ℝ) := Nat.cast_lt.mpr hpr
      dsimp only [a]; linarith) k m
    exact (eq_div_iff hne_m).mpr (mul_right_cancel₀ hP1_pos.ne' hev).symm
  rw [← hc_val]; exact hF_eq_c

private lemma avgV_rot_eval_polar_integral {p r : ℕ} (hp : 4 ≤ p) (hpr : p < r)
    (k m : ℕ) {x₂ y₂ : ℝ} (hx₂ : x₂ ∈ Set.Ioo (0 : ℝ) 1) (hy₂ : y₂ ∈ Set.Ioo (0 : ℝ) 1) :
    eval (Fin.append (Real.sqrt x₂ • (e0Vec p (by omega)).ofLp)
        (Real.sqrt (1 - x₂) • (e0Vec r (by omega)).ofLp))
      (avgV p r (linearSubst (rotMatrix p r hpr.le (Real.sqrt y₂) (Real.sqrt (1 - y₂)))
        (jacobiUVPoly p r k m))) =
      ∫ u, ∫ φ,
          (Polynomial.jacobiPoly ℝ ((p : ℝ) / 2 - 1 + (k : ℝ)) ((r : ℝ) / 2 - 1) m).eval
            (1 - 2 * (x₂ * y₂ + u ^ 2 * (1 - x₂) * (1 - y₂) +
              2 * u * Real.sqrt (x₂ * y₂) * Real.sqrt ((1 - x₂) * (1 - y₂)) * Real.cos φ)) *
          parabolicHarmonicPoly ((p : ℝ) / 2 - 1) k
            (Real.sqrt (x₂ * y₂) + u * Real.sqrt ((1 - x₂) * (1 - y₂)) * Real.cos φ)
            (u * Real.sqrt ((1 - x₂) * (1 - y₂)) * Real.sin φ)
        ∂(parabolicPolarMeasure1 ((p : ℝ) / 2 - 1))
        ∂(parabolicRadialMeasure ((r : ℝ) / 2 - 1) ((p : ℝ) / 2 - 1)) := by
  have hp0 : 0 < p := by omega
  have hr0 : 0 < r := by omega
  have hr1 : 1 ≤ r := by omega
  set a : ℝ := (r : ℝ) / 2 - 1; set b : ℝ := (p : ℝ) / 2 - 1
  set cθ := Real.sqrt y₂; set sθ := Real.sqrt (1 - y₂)
  set sx := Real.sqrt x₂; set tx := Real.sqrt (1 - x₂)
  have hcs : cθ ^ 2 + sθ ^ 2 = 1 := by
    rw [Real.sq_sqrt hy₂.1.le, Real.sq_sqrt (by linarith [hy₂.2])]; ring
  set M := rotMatrix p r hpr.le cθ sθ
  set P_θ : MvPolynomial (Fin (p + r)) ℝ := linearSubst M (jacobiUVPoly p r k m)
  set s0 := Real.sqrt (x₂ * y₂); set t0 := Real.sqrt ((1 - x₂) * (1 - y₂))
  have hs0 : s0 = sx * cθ := Real.sqrt_mul hx₂.1.le y₂
  have ht0 : t0 = tx * sθ := Real.sqrt_mul (by linarith [hx₂.2]) (1 - y₂)
  set Q2 := integrandPolyReal a b k m s0 t0
  have he0_sq := e0Vec_sum_sq hp0
  have hQ2_eval (η : Metric.sphere (0 : EuclideanSpace ℝ (Fin r)) 1) :
      eval (Fin.append (sx • (e0Vec p hp0).ofLp) (tx • (η : EuclideanSpace ℝ (Fin r)).ofLp)) P_θ =
        eval ![∑ i : Fin p, ((η : EuclideanSpace ℝ (Fin r)).ofLp (Fin.castLE hpr.le i)) ^ 2,
          (η : EuclideanSpace ℝ (Fin r)).ofLp ⟨0, hr0⟩] Q2 := by
    dsimp only [P_θ, Q2]
    rw [eval_integrandPolyReal, eval_linearSubst, jacobiUVPoly_def, map_mul]
    set x' := M.mulVec (Fin.append (sx • (e0Vec p hp0).ofLp)
      (tx • (η : EuclideanSpace ℝ (Fin r)).ofLp))
    have hx'U (i : Fin p) : x' (Fin.castAdd r i) = cθ * (sx * (e0Vec p hp0).ofLp i) +
        sθ * (tx * (η : EuclideanSpace ℝ (Fin r)).ofLp (Fin.castLE hpr.le i)) := by
      simpa [x', M, Pi.smul_apply, smul_eq_mul] using
        (rotMatrix_mulVec_append hpr.le cθ sθ (sx • (e0Vec p hp0).ofLp)
          (tx • (η : EuclideanSpace ℝ (Fin r)).ofLp)).1 i
    have hx'uSq : ∑ i : Fin p, x' (Fin.castAdd r i) ^ 2 =
        s0 ^ 2 + t0 ^ 2 * (∑ i : Fin p,
          ((η : EuclideanSpace ℝ (Fin r)).ofLp (Fin.castLE hpr.le i)) ^ 2) +
          2 * s0 * t0 * (η : EuclideanSpace ℝ (Fin r)).ofLp ⟨0, hr0⟩ := by
      simp_rw [hx'U]
      have hsum_e : ∑ i : Fin p,
          (e0Vec p hp0).ofLp i * (η : EuclideanSpace ℝ (Fin r)).ofLp (Fin.castLE hpr.le i) =
          (η : EuclideanSpace ℝ (Fin r)).ofLp ⟨0, hr0⟩ := by
        rw [sum_eq_single (⟨0, hp0⟩ : Fin p)]
        · simp [e0Vec_apply]
        · intro i _ hi; simp [e0Vec_apply, Fin.ext_iff.not.mp hi]
        · intro h; exact absurd (mem_univ _) h
      have hstep : ∑ i : Fin p, (cθ * (sx * (e0Vec p hp0).ofLp i) +
            sθ * (tx * (η : EuclideanSpace ℝ (Fin r)).ofLp (Fin.castLE hpr.le i))) ^ 2 =
          (sx * cθ) ^ 2 * (∑ i : Fin p, ((e0Vec p hp0).ofLp i) ^ 2) +
          (tx * sθ) ^ 2 * (∑ i : Fin p,
            ((η : EuclideanSpace ℝ (Fin r)).ofLp (Fin.castLE hpr.le i)) ^ 2) +
          2 * (sx * cθ) * (tx * sθ) * (∑ i : Fin p,
            (e0Vec p hp0).ofLp i * (η : EuclideanSpace ℝ (Fin r)).ofLp (Fin.castLE hpr.le i)) := by
        simp_rw [mul_sum, ← sum_add_distrib]
        refine sum_congr rfl fun i _ ↦ by ring
      rw [hstep, he0_sq, hsum_e, ← hs0, ← ht0]; ring
    have hx'tot : ∑ i : Fin p, x' (Fin.castAdd r i) ^ 2 + ∑ j : Fin r, x' (Fin.natAdd p j) ^ 2 =
      1 := by
      rw [norm_sq_rotMatrix_mulVec hpr.le hcs]
      have hsx2 : sx ^ 2 = x₂ := Real.sq_sqrt hx₂.1.le
      have htx2 : tx ^ 2 = 1 - x₂ := Real.sq_sqrt (by linarith [hx₂.2])
      simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← mul_sum, he0_sq, sphere_sum_sq η,
        mul_one, hsx2, htx2]; ring
    have hx'_eq : x' = Fin.append (fun i : Fin p ↦ x' (Fin.castAdd r i))
        (fun j : Fin r ↦ x' (Fin.natAdd p j)) :=
      funext fun idx ↦ Fin.addCases (fun i ↦ by simp) (fun j ↦ by simp) idx
    congr 1
    · rw [hx'_eq, eval_jacobiUV_sum a b p r k m _ _ hx'tot, hx'uSq]
    · simp only [eval_rename, harmonicGegenbauerPoly_def, hp0, ↓reduceDIte]
      rw [map_sum]; refine sum_congr rfl fun j _ ↦ ?_
      have h0_val : (x' ∘ Fin.castAdd r) ⟨0, hp0⟩ =
          s0 + t0 * (η : EuclideanSpace ℝ (Fin r)).ofLp ⟨0, hr0⟩ := by
        simp only [Function.comp_apply, hx'U, e0Vec_apply, ↓reduceIte, mul_one, hs0, ht0]
        have : Fin.castLE hpr.le ⟨0, hp0⟩ = (⟨0, hr0⟩ : Fin r) := rfl
        rw [this]; ring
      have hN_val : eval (x' ∘ Fin.castAdd r) (normSq (Fin p) ℝ) =
          s0 ^ 2 + t0 ^ 2 * (∑ i : Fin p,
            ((η : EuclideanSpace ℝ (Fin r)).ofLp (Fin.castLE hpr.le i)) ^ 2) +
            2 * s0 * t0 * (η : EuclideanSpace ℝ (Fin r)).ofLp ⟨0, hr0⟩ := by
        rw [eval_normSq]; exact hx'uSq
      simp only [map_mul, map_pow, eval_C, eval_X, h0_val, hN_val, b]
      congr 2; congr 1; ring_nf
  have htx_norm : ‖(WithLp.toLp 2 (tx • (e0Vec r hr0).ofLp) : EuclideanSpace ℝ (Fin r))‖ = tx := by
    have : (WithLp.toLp 2 (tx • (e0Vec r hr0).ofLp) : EuclideanSpace ℝ (Fin r)) =
      tx • e0Vec r hr0 :=
      rfl
    rw [this, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), norm_e0Vec, mul_one]
  rw [eval_avgV hr1, htx_norm]
  simp_rw [hQ2_eval]
  have hP_eval : (∫ η : Metric.sphere (0 : EuclideanSpace ℝ (Fin r)) 1,
      eval ![∑ i : Fin p, ((η : EuclideanSpace ℝ (Fin r)).ofLp (Fin.castLE hpr.le i)) ^ 2,
        (η : EuclideanSpace ℝ (Fin r)).ofLp ⟨0, hr0⟩] Q2
      ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin r))) =
      sphereAvg (∑ d ∈ Q2.support, Q2.coeff d •
        ((∑ i : Fin p, X (Fin.castLE hpr.le i) ^ 2) ^ (d 0) * X (⟨0, hr0⟩ : Fin r) ^ (d 1))) := by
    rw [sphereAvg_def, MeasureTheory.average_eq', TauCeti.Probability.uniformSphereMeasure_def]
    refine integral_congr_ae (ae_of_all _ fun η ↦ ?_)
    dsimp only
    rw [eval_eq', sphereEval_apply, map_sum]
    refine sum_congr rfl fun d _ ↦ by
      simp [Fin.prod_univ_two, map_mul, map_pow, map_sum]
  have hb0 : 0 ≤ b := by have : (4 : ℝ) ≤ (p : ℝ) := Nat.cast_le.mpr hp; dsimp only [b]; linarith
  have hba : b ≤ a := by
    have : (p : ℝ) < (r : ℝ) := Nat.cast_lt.mpr hpr; dsimp only [a, b]; linarith
  rw [hP_eval, sphereAvg_sum]
  have hcg : (∫ u, ∫ φ,
      (Polynomial.jacobiPoly ℝ (b + (k : ℝ)) a m).eval
        (1 - 2 * (x₂ * y₂ + u ^ 2 * (1 - x₂) * (1 - y₂) + 2 * u * s0 * t0 * Real.cos φ)) *
      parabolicHarmonicPoly b k (s0 + u * t0 * Real.cos φ) (u * t0 * Real.sin φ)
      ∂(parabolicPolarMeasure1 b) ∂(parabolicRadialMeasure a b)) =
      ∫ u, ∫ φ, eval ![u ^ 2, u * Real.cos φ] Q2
        ∂(parabolicPolarMeasure1 b) ∂(parabolicRadialMeasure a b) :=
    integral_congr_ae (ae_of_all _ fun u ↦ integral_congr_ae (ae_of_all _ fun φ ↦
      (eval_integrandPolyReal_polar a b k m ⟨hx₂.1.le, hx₂.2.le⟩ ⟨hy₂.1.le, hy₂.2.le⟩ u φ).symm))
  rw [hcg, integral_parabolicRadial_polar1_eval_mvPoly hb0 hba]
  refine sum_congr rfl fun d _ ↦ by rw [sphereAvg_smul, sphereAvg_RW_moment hp hpr (d 0) (d 1)]

/-- **Koornwinder–Schwartz radial–polar product formula at half-integer parameters**:
for integers `4 ≤ p < r`, degrees `k, m : ℕ`, and `x₂, y₂ ∈ (0, 1)`, the radial–polar
integral of the 2D Jacobi–Gegenbauer parabolic basis function with parameters
`b = p / 2 - 1` and `a = r / 2 - 1` factorizes into the product of 1D basis values. -/
theorem integral_parabolicRadial_polar1_basis_half_int {p r : ℕ} (hp : 4 ≤ p) (hpr : p < r)
    (k m : ℕ) {x₂ y₂ : ℝ} (hx₂ : x₂ ∈ Set.Ioo (0 : ℝ) 1) (hy₂ : y₂ ∈ Set.Ioo (0 : ℝ) 1) :
    ∫ u, ∫ φ,
        (Polynomial.jacobiPoly ℝ ((p : ℝ) / 2 - 1 + (k : ℝ)) ((r : ℝ) / 2 - 1) m).eval
          (1 - 2 * (x₂ * y₂ + u ^ 2 * (1 - x₂) * (1 - y₂) +
            2 * u * Real.sqrt (x₂ * y₂) * Real.sqrt ((1 - x₂) * (1 - y₂)) * Real.cos φ)) *
        parabolicHarmonicPoly ((p : ℝ) / 2 - 1) k
          (Real.sqrt (x₂ * y₂) + u * Real.sqrt ((1 - x₂) * (1 - y₂)) * Real.cos φ)
          (u * Real.sqrt ((1 - x₂) * (1 - y₂)) * Real.sin φ)
      ∂(parabolicPolarMeasure1 ((p : ℝ) / 2 - 1))
      ∂(parabolicRadialMeasure ((r : ℝ) / 2 - 1) ((p : ℝ) / 2 - 1)) =
      (x₂ * y₂) ^ ((k : ℝ) / 2) *
        (Polynomial.jacobiPoly ℝ ((p : ℝ) / 2 - 1 + (k : ℝ)) ((r : ℝ) / 2 - 1) m).eval
          (1 - 2 * x₂) *
        (Polynomial.jacobiPoly ℝ ((p : ℝ) / 2 - 1 + (k : ℝ)) ((r : ℝ) / 2 - 1) m).eval
          (1 - 2 * y₂) *
        ((Polynomial.jacobiPoly ℝ ((p : ℝ) / 2 - 1 - 1 / 2) ((p : ℝ) / 2 - 1 - 1 / 2) k).eval 1 /
          (Polynomial.jacobiPoly ℝ ((p : ℝ) / 2 - 1 + (k : ℝ)) ((r : ℝ) / 2 - 1) m).eval (-1)) := by
  have hp0 : 0 < p := by omega
  have hr0 : 0 < r := by omega
  set a : ℝ := (r : ℝ) / 2 - 1; set b : ℝ := (p : ℝ) / 2 - 1
  set sx := Real.sqrt x₂; set tx := Real.sqrt (1 - x₂)
  have hev := congrArg (eval (Fin.append (sx • (e0Vec p hp0).ofLp) (tx • (e0Vec r hr0).ofLp)))
    (avgV_rot_eq_const_mul_jacobiUVPoly hp hpr k m hy₂)
  rw [avgV_rot_eval_polar_integral hp hpr k m hx₂ hy₂] at hev
  rw [hev]
  have he0_sq := e0Vec_sum_sq hp0
  have he0r_sq := e0Vec_sum_sq hr0
  have hsx2 : sx ^ 2 = x₂ := Real.sq_sqrt hx₂.1.le
  have htx2 : tx ^ 2 = 1 - x₂ := Real.sq_sqrt (by linarith [hx₂.2])
  have hsum_x : ∑ i : Fin p, ((sx • (e0Vec p hp0).ofLp) i) ^ 2 +
      ∑ j : Fin r, ((tx • (e0Vec r hr0).ofLp) j) ^ 2 = 1 := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← mul_sum, he0_sq, he0r_sq, mul_one,
      hsx2, htx2]; ring
  have hux_sq : ∑ i : Fin p, ((sx • (e0Vec p hp0).ofLp) i) ^ 2 = x₂ := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← mul_sum, he0_sq, mul_one, hsx2]
  rw [jacobiUVPoly_def, map_mul, eval_C, map_mul,
    eval_jacobiUV_sum a b p r k m (sx • (e0Vec p hp0).ofLp) (tx • (e0Vec r hr0).ofLp) hsum_x,
    hux_sq, eval_rename,
    show Fin.append (sx • (e0Vec p hp0).ofLp) (tx • (e0Vec r hr0).ofLp) ∘ Fin.castAdd r =
      sx • (e0Vec p hp0).ofLp from funext fun i ↦ Fin.append_left _ _ i,
    (isHomogeneous_harmonicGegenbauerPoly p k).eval_smul,
    eval_harmonicGegenbauerPoly_unit hp0 k he0_sq, e0Vec_apply]
  have hsx_pow : sx ^ k = x₂ ^ ((k : ℝ) / 2) := by
    dsimp only [sx]; rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hx₂.1.le]; ring_nf
  have hpar : (p : ℝ) / 2 - 3 / 2 = b - 1 / 2 := by dsimp only [b]; ring
  simp only [↓reduceIte, hsx_pow, hpar, Real.mul_rpow hx₂.1.le hy₂.1.le]; ring

end RotationAverageAndMainProof

end PaperLib.ParabolicBiangle
