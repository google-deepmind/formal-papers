module

public import PaperLib.Probability.RandomMatrix.WishartJointChart
public import TauCeti.Probability.Distributions.Wishart.Nonsingular

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Analysis.InnerProductSpace.CourantFischer.Basic
import TauCeti.Analysis.InnerProductSpace.CourantFischer.MinMax
import TauCeti.Analysis.InnerProductSpace.Spectrum
import TauCeti.Analysis.Matrix.Eigenvalues.Continuous
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Probability.Distributions.Wishart.Congruence

/-!
# Second-Smallest Eigenvalue Tail Bound for a Standard Real Wishart Matrix

Under standard Lean axioms, this module builds on the joint Householder–stereographic pullback in
`PaperLib.Probability.RandomMatrix.WishartJointChart` to prove the sharp quartic
hard-edge tail bound $\mathbb{P}(\lambda_2(W) \le r^2) \le \frac{s(s - 1)}{12} r^4$ for square
standard real nonsingular Wishart matrices (`TauCeti.Probability.nonsingularWishartMeasure`),
together with a non-degenerate two-dimensional witness.

## Main declarations

* `ProbabilityTheory.measureReal_secondMinEigenvalue_le_nonsingularWishartMeasure_le`: sharp
  quartic tail bound for the second-smallest eigenvalue of a square standard Wishart matrix.
* `ProbabilityTheory.wishartSecondMinEigenvalue_witness_finTwo`: non-degenerate two-dimensional
  diagonal witness and concrete tail-bound checks.

## References

* Christian E. Häggblom, *Gaussian Critical-Threshold Instability in Real Phase Retrieval*,
  arXiv:2609.28198 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Matrix Real Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace ProbabilityTheory

private abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

private abbrev Sym (n : ℕ) := selfAdjoint.submodule ℝ (Mat n)

/-! ### Sharp quartic tail bound for the second-smallest eigenvalue -/

section SecondEigenvalueTailBound

private lemma det_sub_smul_div_det_eq_prod {k : ℕ} {B : Sym k} {lam : ℝ}
    (hBlam : ((B : Mat k) - lam • 1).PosDef) :
    ((B : Mat k) - lam • 1).det / (B : Mat k).det =
      ∏ i : Fin k, (((selfAdjoint.isHermitian_coe B).eigenvalues i - lam) /
        (selfAdjoint.isHermitian_coe B).eigenvalues i) ∧
    ∀ i : Fin k, lam < (selfAdjoint.isHermitian_coe B).eigenvalues i := by
  have hB := selfAdjoint.isHermitian_coe B; let U : Mat k := (hB.eigenvectorUnitary : Mat k)
  have hUU : Uᴴ * U = 1 := Unitary.coe_star_mul_self hB.eigenvectorUnitary
  have hdetU : Uᴴ.det * U.det = 1 := by rw [← Matrix.det_mul, hUU, Matrix.det_one]
  have hspec : (B : Mat k) = U * Matrix.diagonal hB.eigenvalues * Uᴴ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using hB.spectral_theorem
  have hdiag : Uᴴ * ((B : Mat k) - lam • 1) * U =
      Matrix.diagonal (fun i : Fin k ↦ hB.eigenvalues i - lam) := by
    have h1 : Uᴴ * (B : Mat k) * U = Matrix.diagonal hB.eigenvalues := by
      conv_lhs => rw [hspec]
      simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ U, hUU, Matrix.one_mul, Matrix.mul_one]
    rw [Matrix.mul_sub, Matrix.sub_mul, h1, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUU]
    ext i j; by_cases hij : i = j <;> simp [hij]
  have hdet_sub : ((B : Mat k) - lam • 1).det = ∏ i : Fin k, (hB.eigenvalues i - lam) := by
    have h := congrArg Matrix.det hdiag
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal] at h
    linear_combination h - ((B : Mat k) - lam • 1).det * hdetU
  refine ⟨by rw [hdet_sub, hB.det_eq_prod_eigenvalues, Finset.prod_div_distrib]; rfl, fun i ↦ ?_⟩
  let v : Fin k → ℝ := ⇑(hB.eigenvectorBasis i)
  have hv1 : dotProduct v v = 1 := by
    rw [show dotProduct v v = ∑ j, (hB.eigenvectorBasis i j) ^ 2 by simp [v, dotProduct, sq],
      ← EuclideanSpace.real_norm_sq_eq, hB.eigenvectorBasis.orthonormal.1 i, one_pow]
  have hpos : 0 < dotProduct v (((B : Mat k) - lam • 1) *ᵥ v) := by
    simpa [star_trivial] using hBlam.dotProduct_mulVec_pos (fun h0 ↦ by simp [h0] at hv1)
  rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul, Matrix.one_mulVec,
    smul_eq_mul, show (B : Mat k) *ᵥ v = hB.eigenvalues i • v from hB.mulVec_eigenvectorBasis i,
    dotProduct_smul, smul_eq_mul, hv1, mul_one, mul_one] at hpos; linarith

private lemma det_sub_smul_div_det_le_one {k : ℕ} {B : Sym k} {lam : ℝ}
    (hlam : 0 < lam) (hBlam : ((B : Mat k) - lam • 1).PosDef) :
    ((B : Mat k) - lam • 1).det / (B : Mat k).det ≤ 1 := by
  obtain ⟨hprod, heig⟩ := det_sub_smul_div_det_eq_prod hBlam; rw [hprod]
  exact Finset.prod_le_one₀ (fun i _ ↦ div_nonneg (by linarith [heig i]) (by linarith [heig i]))
    (fun i _ ↦ (div_le_one (by linarith [heig i])).mpr (by linarith [heig i]))

private lemma det_sub_smul_div_det_le_minEig {m : ℕ} {B : Sym (m + 1)} {lam : ℝ}
    (hlam : 0 < lam) (hBlam : ((B : Mat (m + 1)) - lam • 1).PosDef) :
    ((B : Mat (m + 1)) - lam • 1).det / (B : Mat (m + 1)).det ≤
      (wishartMinEigenvalue B - lam) / wishartMinEigenvalue B ∧ lam < wishartMinEigenvalue B := by
  have hB := selfAdjoint.isHermitian_coe B
  obtain ⟨hprod, heig⟩ := det_sub_smul_div_det_eq_prod hBlam
  let i0 : Fin (m + 1) := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin (m + 1))))
    (Fin.cast (Fintype.card_fin (m + 1)).symm (Fin.last m))
  have hi0 : hB.eigenvalues i0 = wishartMinEigenvalue B := by
    rw [wishartMinEigenvalue_succ]; exact Matrix.IsHermitian.eigenvalues_apply_equivOfCardEq hB _
  have hgt : lam < wishartMinEigenvalue B := hi0 ▸ heig i0; refine ⟨?_, hgt⟩
  rw [hprod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i0), hi0]
  have hrest : ∏ x ∈ Finset.univ.erase i0, ((hB.eigenvalues x - lam) / hB.eigenvalues x) ≤ 1 :=
    Finset.prod_le_one₀ (fun i _ ↦ div_nonneg (by linarith [heig i]) (by linarith [heig i]))
      (fun i _ ↦ (div_le_one (by linarith [heig i])).mpr (by linarith [heig i]))
  exact (mul_le_mul_of_nonneg_left hrest (div_nonneg (by linarith) (by linarith))).trans_eq
    (mul_one _)

private lemma gamma_prefactor_mul_eq (m : ℕ) :
    (2 ^ ((((0 : ℕ) : ℝ) - 1) / 2) * Real.Gamma ((((m + 2 : ℕ) : ℝ) + 1) / 2) /
      (Real.Gamma (((m + 2 : ℕ) : ℝ) / 2) * Real.Gamma ((0 : ℝ) + 1))) *
    (2 ^ ((((2 : ℕ) : ℝ) - 1) / 2) * Real.Gamma ((((m : ℝ) + 1 + (2 : ℕ)) + 1) / 2) /
      (Real.Gamma (((m : ℝ) + 1) / 2) * Real.Gamma (((2 : ℕ) : ℝ) + 1))) =
    ((m + 2 : ℕ) : ℝ) * (((m + 2 : ℕ) : ℝ) - 1) / 8 := by
  set s : ℝ := ((m + 2 : ℕ) : ℝ); have hs : 2 ≤ s := by simp only [s]; norm_cast; omega
  have hs1 : 0 < (s - 1) / 2 := by linarith
  have hs2 : 0 < s / 2 := by linarith
  have hG3 : Real.Gamma (3 : ℝ) = 2 := by
    rw [show (3 : ℝ) = (2 : ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]; norm_num
  have hGs1 : Real.Gamma ((s + 1) / 2) = ((s - 1) / 2) * Real.Gamma ((s - 1) / 2) := by
    rw [show (s + 1) / 2 = (s - 1) / 2 + 1 by ring, Real.Gamma_add_one hs1.ne']
  have hGs2 : Real.Gamma ((s + 2) / 2) = (s / 2) * Real.Gamma (s / 2) := by
    rw [show (s + 2) / 2 = s / 2 + 1 by ring, Real.Gamma_add_one hs2.ne']
  have h2pow : (2 : ℝ) ^ (((0 : ℝ) - 1) / 2) * (2 : ℝ) ^ (((2 : ℝ) - 1) / 2) = 1 := by
    rw [← Real.rpow_add two_pos]; norm_num
  rw [show (((m : ℝ) + 1 + (2 : ℕ)) + 1) / 2 = (s + 2) / 2 by simp only [s]; push_cast; ring,
    show ((m : ℝ) + 1) / 2 = (s - 1) / 2 by simp only [s]; push_cast; ring,
    Nat.cast_zero, Nat.cast_ofNat, zero_add, show (2 : ℝ) + 1 = 3 by norm_num,
    Real.Gamma_one, hG3, hGs1, hGs2]
  have h1 := (Real.Gamma_pos_of_pos hs1).ne'; have h2 := (Real.Gamma_pos_of_pos hs2).ne'
  rw [show (2 ^ (((0 : ℝ) - 1) / 2) * ((s - 1) / 2 * Real.Gamma ((s - 1) / 2)) /
        (Real.Gamma (s / 2) * 1)) * (2 ^ (((2 : ℝ) - 1) / 2) * (s / 2 * Real.Gamma (s / 2)) /
        (Real.Gamma ((s - 1) / 2) * 2)) =
      (2 ^ (((0 : ℝ) - 1) / 2) * 2 ^ (((2 : ℝ) - 1) / 2)) * (s * (s - 1) / 8) *
        (Real.Gamma ((s - 1) / 2) / Real.Gamma ((s - 1) / 2)) *
        (Real.Gamma (s / 2) / Real.Gamma (s / 2)) by ring, h2pow, div_self h1, div_self h2]; ring

private lemma lintegral_hard_edge_triangle {r : ℝ} (hr : 0 < r) :
    ∫⁻ lam in Set.Ioo (0 : ℝ) (r ^ 2), ENNReal.ofReal (lam ^ (-(1 : ℝ) / 2)) *
        ∫⁻ mu in Set.Ioo lam (r ^ 2), ENNReal.ofReal (((mu - lam) / mu) * mu ^ ((1 : ℝ) / 2)) =
      ENNReal.ofReal ((2 / 3 : ℝ) * r ^ 4) := by
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
  have hr2_h : (r ^ 2) ^ ((1 : ℝ) / 2) = r := by rw [← Real.sqrt_eq_rpow, Real.sqrt_sq hr.le]
  have hr2_3 : (r ^ 2) ^ ((3 : ℝ) / 2) = r ^ 3 := by
    rw [show (3 : ℝ) / 2 = 1 / 2 + 1 by norm_num, Real.rpow_add hr2, hr2_h, Real.rpow_one]; ring
  have hsp : ∀ {lam mu : ℝ}, 0 < mu → ((mu - lam) / mu) * mu ^ ((1 : ℝ) / 2) =
      mu ^ ((1 : ℝ) / 2) - lam * mu ^ (-(1 : ℝ) / 2) := fun {lam mu} h0 ↦ by
    have hp : mu⁻¹ * mu ^ ((1 : ℝ) / 2) = mu ^ (-(1 : ℝ) / 2) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add h0]; congr 1; ring
    rw [← hp]; field_simp [h0.ne']
  have hin : ∀ lam ∈ Set.Ioo (0 : ℝ) (r ^ 2),
      ∫⁻ mu in Set.Ioo lam (r ^ 2), ENNReal.ofReal (((mu - lam) / mu) * mu ^ ((1 : ℝ) / 2)) =
      ENNReal.ofReal ((2 / 3 : ℝ) * r ^ 3 - 2 * r * lam + (4 / 3 : ℝ) * lam ^ ((3 : ℝ) / 2)) := by
    intro lam ⟨h0, hlr⟩
    have h1 := intervalIntegral.intervalIntegrable_rpow' (a := lam) (b := r ^ 2) (r := 1 / 2)
      (by norm_num)
    have h2 := (intervalIntegral.intervalIntegrable_rpow' (a := lam) (b := r ^ 2) (r := -1 / 2)
      (by norm_num)).const_mul lam
    have hnn : ∀ᵐ mu ∂volume.restrict (Set.Ioc lam (r ^ 2)),
        0 ≤ mu ^ ((1 : ℝ) / 2) - lam * mu ^ (-(1 : ℝ) / 2) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with mu ⟨hm, _⟩
      have hm0 := h0.trans hm; rw [← hsp hm0]
      exact mul_nonneg (div_nonneg (by linarith) hm0.le) (Real.rpow_nonneg hm0.le _)
    rw [setLIntegral_congr_fun measurableSet_Ioo (fun _ hm ↦ congrArg ENNReal.ofReal
        (hsp (h0.trans hm.1))), setLIntegral_congr Ioo_ae_eq_Ioc,
      ← ofReal_integral_eq_lintegral_ofReal (h1.sub h2).1 hnn,
      ← intervalIntegral.integral_of_le hlr.le, intervalIntegral.integral_sub h1 h2,
      intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by norm_num)),
      integral_rpow (Or.inl (by norm_num)), show (1 : ℝ) / 2 + 1 = 3 / 2 by norm_num,
      show -(1 : ℝ) / 2 + 1 = 1 / 2 by norm_num, hr2_3, hr2_h]
    congr 1
    have hlam32 : lam * lam ^ ((1 : ℝ) / 2) = lam ^ ((3 : ℝ) / 2) := by
      rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add h0, Real.rpow_one]
    linear_combination 2 * hlam32
  have hrew : ∀ {lam : ℝ}, 0 < lam → lam ^ (-(1 : ℝ) / 2) *
        ((2 / 3 : ℝ) * r ^ 3 - 2 * r * lam + (4 / 3 : ℝ) * lam ^ ((3 : ℝ) / 2)) =
      ((2 / 3 : ℝ) * r ^ 3) * lam ^ (-(1 : ℝ) / 2) -
        (2 * r) * lam ^ ((1 : ℝ) / 2) + (4 / 3 : ℝ) * lam ^ (1 : ℝ) := fun {lam} h0 ↦ by
    have h1 : lam ^ (-(1 : ℝ) / 2) * lam = lam ^ ((1 : ℝ) / 2) := by
      conv_lhs => rhs; rw [← Real.rpow_one lam]
      rw [← Real.rpow_add h0]; congr 1; ring
    have h2 : lam ^ (-(1 : ℝ) / 2) * lam ^ ((3 : ℝ) / 2) = lam ^ (1 : ℝ) := by
      rw [← Real.rpow_add h0]; congr 1; ring
    linear_combination -(2 * r) * h1 + (4 / 3 : ℝ) * h2
  rw [setLIntegral_congr_fun measurableSet_Ioo (fun _ h ↦ by
    rw [hin _ h, ← ENNReal.ofReal_mul (Real.rpow_nonneg h.1.le _), hrew h.1])]
  have hi1 := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := r ^ 2) (r := -1 / 2)
    (by norm_num)).const_mul ((2 / 3 : ℝ) * r ^ 3)
  have hi2 := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := r ^ 2) (r := 1 / 2)
    (by norm_num)).const_mul (2 * r)
  have hi3 := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := r ^ 2) (r := 1)
    (by norm_num)).const_mul (4 / 3 : ℝ)
  have hnn : ∀ᵐ lam ∂volume.restrict (Set.Ioc (0 : ℝ) (r ^ 2)),
      0 ≤ ((2 / 3 : ℝ) * r ^ 3) * lam ^ (-(1 : ℝ) / 2) -
        (2 * r) * lam ^ ((1 : ℝ) / 2) + (4 / 3 : ℝ) * lam ^ (1 : ℝ) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with lam ⟨h0, _⟩
    rw [← hrew h0]; refine mul_nonneg (Real.rpow_nonneg h0.le _) ?_
    set t := Real.sqrt lam; have ht2 : t ^ 2 = lam := Real.sq_sqrt h0.le
    rw [show lam ^ ((3 : ℝ) / 2) = t ^ 3 by
      rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add h0, Real.rpow_one,
        ← Real.sqrt_eq_rpow, ← ht2, Real.sqrt_sq (Real.sqrt_nonneg lam)]; ring, ← ht2]
    have := Real.sqrt_nonneg lam
    linarith [show 0 ≤ (2 / 3 : ℝ) * (r - t) ^ 2 * (r + 2 * t) by positivity]
  rw [setLIntegral_congr Ioo_ae_eq_Ioc,
    ← ofReal_integral_eq_lintegral_ofReal ((hi1.sub hi2).add hi3).1 hnn,
    ← intervalIntegral.integral_of_le hr2.le, intervalIntegral.integral_add (hi1.sub hi2) hi3,
    intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_rpow (Or.inl (by norm_num)), integral_rpow (Or.inl (by norm_num)),
    integral_rpow (Or.inl (by norm_num)), show -(1 : ℝ) / 2 + 1 = 1 / 2 by norm_num,
    show (1 : ℝ) / 2 + 1 = 3 / 2 by norm_num, show (1 : ℝ) + 1 = 2 by norm_num, hr2_h, hr2_3,
    Real.zero_rpow (by norm_num), Real.zero_rpow (by norm_num), Real.zero_rpow (by norm_num),
    show (r ^ 2) ^ (2 : ℝ) = r ^ 4 by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring]
  congr 1; ring

/-- **Sharp quartic hard-edge tail bound for the second-smallest eigenvalue of a standard square
Wishart matrix.** For every `s ≥ 2` and `r ≥ 0`,
$$\mathbb{P}(\lambda_2(W) \le r^2) \le \frac{s(s - 1)}{12}\, r^4$$
under `TauCeti.Probability.nonsingularWishartMeasure (s : ℝ) 1`. -/
theorem measureReal_secondMinEigenvalue_le_nonsingularWishartMeasure_le {s : ℕ} (hs : 2 ≤ s)
    {r : ℝ} (hr : 0 ≤ r) :
    (TauCeti.Probability.nonsingularWishartMeasure (s : ℝ)
        (1 : Matrix (Fin s) (Fin s) ℝ)).real
      {W | wishartSecondMinEigenvalue W ≤ r ^ 2} ≤
    (s : ℝ) * ((s : ℝ) - 1) / 12 * r ^ 4 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hs
  set μ := nonsingularWishartMeasure ((m + 2 : ℕ) : ℝ) (1 : Mat (m + 2))
  set ν1 := nonsingularWishartMeasure (((m + 2 : ℕ) : ℝ) + 1) (1 : Mat (m + 1))
  set ν2 := nonsingularWishartMeasure (((m : ℝ) + 1 + (2 : ℕ)) + 1) (1 : Mat m)
  set S1 : ℝ → Set (Sym (m + 1)) := fun lam ↦ {B | ((B : Mat (m + 1)) - lam • 1).PosDef}
  set S2 : ℝ → Set (Sym m) := fun mu ↦ {B' | ((B' : Mat m) - mu • 1).PosDef}
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hprob2 : IsProbabilityMeasure ν2 :=
    isProbabilityMeasure_nonsingularWishartMeasure Matrix.PosDef.one (by push_cast; linarith)
  rcases hr.eq_or_lt with rfl | hrpos
  · have hzero : μ {W | wishartSecondMinEigenvalue W ≤ (0 : ℝ) ^ 2} = 0 :=
      measure_mono_null (t := {W : Sym (m + 2) | (W : Mat (m + 2)).PosDef}ᶜ) (fun W hW hpos ↦ by
        dsimp only [Set.mem_ofPred_eq] at hW
        linarith [wishartMinEigenvalue_pos hpos,
          wishartMinEigenvalue_le_wishartSecondMinEigenvalue (by omega : 2 ≤ m + 2) W,
          show (0 : ℝ) ^ 2 = 0 by norm_num]) (nonsingularWishartMeasure_compl_posDef _ _)
    rw [Measure.real, hzero]; simp
  let g : ℝ → ℝ → ℝ≥0∞ := fun _ mu ↦ if mu ≤ r ^ 2 then 1 else 0
  have hg : Measurable (Function.uncurry g) := Measurable.ite
    (measurableSet_le measurable_snd measurable_const) measurable_const measurable_const
  set K1 : ℝ := 2 ^ ((((0 : ℕ) : ℝ) - 1) / 2) * Real.Gamma ((((m + 2 : ℕ) : ℝ) + 1) / 2) /
    (Real.Gamma (((m + 2 : ℕ) : ℝ) / 2) * Real.Gamma ((0 : ℝ) + 1))
  set K2 : ℝ := 2 ^ ((((2 : ℕ) : ℝ) - 1) / 2) * Real.Gamma ((((m : ℝ) + 1 + (2 : ℕ)) + 1) / 2) /
    (Real.Gamma (((m : ℝ) + 1) / 2) * Real.Gamma (((2 : ℕ) : ℝ) + 1))
  have hK1_nn : 0 ≤ K1 := by
    have := Real.Gamma_pos_of_pos (show 0 < (((m + 2 : ℕ) : ℝ) + 1) / 2 by push_cast; linarith)
    have := Real.Gamma_pos_of_pos (show 0 < ((m + 2 : ℕ) : ℝ) / 2 by push_cast; linarith)
    have := Real.Gamma_pos_of_pos (show (0 : ℝ) < (0 : ℝ) + 1 by norm_num); positivity
  have hK2_nn : 0 ≤ K2 := by
    have := Real.Gamma_pos_of_pos (show 0 < (((m : ℝ) + 1 + (2 : ℕ)) + 1) / 2 by
      push_cast; linarith)
    have := Real.Gamma_pos_of_pos (show 0 < ((m : ℝ) + 1) / 2 by linarith)
    have := Real.Gamma_pos_of_pos (show (0 : ℝ) < ((2 : ℕ) : ℝ) + 1 by norm_num); positivity
  let I1 : ℝ → ℝ≥0∞ := fun lam ↦ ∫⁻ B in S1 lam, g lam (wishartMinEigenvalue B) *
    ENNReal.ofReal (((B : Mat (m + 1)) - lam • 1).det / (B : Mat (m + 1)).det) ∂ν1
  have hstep1 : μ {W | wishartSecondMinEigenvalue W ≤ r ^ 2} = ENNReal.ofReal K1 *
      ∫⁻ lam in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (lam ^ ((((0 : ℕ) : ℝ) - 1) / 2) * Real.exp (-lam / 2)) * I1 lam := by
    have hμ_eq : μ {W | wishartSecondMinEigenvalue W ≤ r ^ 2} =
        ∫⁻ W : Sym (m + 2), g (wishartMinEigenvalue W) (wishartSecondMinEigenvalue W) ∂μ := by
      rw [← lintegral_indicator_one
        (measurableSet_le (measurable_wishartSecondMinEigenvalue (m + 2)) measurable_const)]
      exact lintegral_congr fun W ↦ by by_cases hW : wishartSecondMinEigenvalue W ≤ r ^ 2 <;>
        simp [g, hW]
    have h := lintegral_minTwoEigenvalues_nonsingularWishartMeasure_eq (m := m) (p := 0) hg
    simp only [Nat.cast_zero, add_zero] at h; rw [hμ_eq, h]; simp [K1, ν1, S1, I1]
  have hS_meas : ∀ (k : ℕ) (t : ℝ),
      MeasurableSet {A : Sym k | ((A : Mat k) - t • 1).PosDef} := fun k t ↦
    ((isOpen_posDefMatrix k).preimage (continuous_id.sub (continuous_const : Continuous fun _ ↦
      t • (⟨1, Matrix.isHermitian_one⟩ : Sym k)))).measurableSet
  have hinner_le : ∀ lam ∈ Set.Ioi (0 : ℝ), I1 lam ≤ ENNReal.ofReal K2 *
      (if lam < r ^ 2 then
        ∫⁻ mu in Set.Ioo lam (r ^ 2), ENNReal.ofReal (((mu - lam) / mu) * mu ^ ((1 : ℝ) / 2))
      else 0) := by
    intro lam (hlam : 0 < lam)
    let g2 : ℝ → ℝ≥0∞ := fun mu ↦
      if lam < mu ∧ mu ≤ r ^ 2 then ENNReal.ofReal ((mu - lam) / mu) else 0
    have hg2 : Measurable g2 := Measurable.ite
      ((measurableSet_lt measurable_const measurable_id).inter
        (measurableSet_le measurable_id measurable_const))
      (((measurable_id.sub measurable_const).div measurable_id).ennreal_ofReal) measurable_const
    have hB_le : I1 lam ≤ ∫⁻ B : Sym (m + 1), g2 (wishartMinEigenvalue B) ∂ν1 := by
      refine (setLIntegral_mono_ae' (hS_meas _ lam)
        (Filter.Eventually.of_forall fun B hB ↦ ?_)).trans (setLIntegral_le_lintegral _ _)
      obtain ⟨hd, hgt⟩ := det_sub_smul_div_det_le_minEig hlam hB
      by_cases hle : wishartMinEigenvalue B ≤ r ^ 2
      · simp only [g, g2, hle, hgt, and_self, ↓reduceIte, one_mul]
        exact ENNReal.ofReal_le_ofReal hd
      · simp [g, hle]
    refine hB_le.trans ?_
    rw [show ν1 = nonsingularWishartMeasure ((m : ℝ) + 1 + (2 : ℕ)) 1 by
        simp only [ν1]; congr 1; push_cast; ring,
      lintegral_minEigenvalue_nonsingularWishartMeasure_eq (m := m) (p := 2) hg2]
    gcongr
    by_cases hlr : lam < r ^ 2
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hlr h), setLIntegral_congr Ioo_ae_eq_Ioc,
        ← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioc]
      refine lintegral_mono fun mu ↦ ?_
      by_cases hmu : mu ∈ Set.Ioc lam (r ^ 2)
      · have hmu_pos : 0 < mu := hlam.trans hmu.1
        rw [Set.indicator_of_mem hmu_pos, Set.indicator_of_mem hmu]
        have hB'_le : ∫⁻ B' in S2 mu,
              ENNReal.ofReal (((B' : Mat m) - mu • 1).det / (B' : Mat m).det) ∂ν2 ≤ 1 :=
          (setLIntegral_mono_ae' (g := fun _ ↦ (1 : ℝ≥0∞)) (hS_meas _ mu)
            (Filter.Eventually.of_forall fun B' hB' ↦ by
              rw [← ENNReal.ofReal_one]
              exact ENNReal.ofReal_le_ofReal (det_sub_smul_div_det_le_one hmu_pos hB'))).trans
            (by simpa using (prob_le_one (μ := ν2) (s := S2 mu)))
        have hmu_le : mu ^ ((((2 : ℕ) : ℝ) - 1) / 2) * Real.exp (-mu / 2) ≤
            mu ^ ((1 : ℝ) / 2) := by
          rw [show (((2 : ℕ) : ℝ) - 1) / 2 = (1 : ℝ) / 2 by norm_num]
          exact mul_le_of_le_one_right (Real.rpow_nonneg hmu_pos.le _)
            (Real.exp_le_one_iff.mpr (by linarith))
        calc g2 mu * ENNReal.ofReal (mu ^ ((((2 : ℕ) : ℝ) - 1) / 2) * Real.exp (-mu / 2)) *
              ∫⁻ B' in S2 mu,
                ENNReal.ofReal (((B' : Mat m) - mu • 1).det / (B' : Mat m).det) ∂ν2
            ≤ g2 mu * ENNReal.ofReal (mu ^ ((1 : ℝ) / 2)) * 1 := by gcongr
          _ = ENNReal.ofReal (((mu - lam) / mu) * mu ^ ((1 : ℝ) / 2)) := by
              simp only [g2, hmu.1, hmu.2, and_self, ↓reduceIte, mul_one]
              rw [← ENNReal.ofReal_mul (div_nonneg (by linarith [hmu.1]) hmu_pos.le)]
      · rw [Set.indicator_of_notMem hmu]
        have hg20 : g2 mu = 0 := by simp only [g2, ite_eq_right_iff]; exact fun h ↦ (hmu h).elim
        by_cases hmu0 : mu ∈ Set.Ioi (0 : ℝ) <;> simp [hmu0, hg20]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hlr)]
      have hg20 : ∀ mu : ℝ, g2 mu = 0 := fun mu ↦ by
        simp only [g2, ite_eq_right_iff]; exact fun ⟨h1, h2⟩ ↦ absurd (h1.trans_le h2) hlr
      simp [hg20]
  have hlam_bound : ∫⁻ lam in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (lam ^ ((((0 : ℕ) : ℝ) - 1) / 2) * Real.exp (-lam / 2)) * I1 lam ≤
      ENNReal.ofReal K2 * ENNReal.ofReal ((2 / 3 : ℝ) * r ^ 4) := by
    rw [← lintegral_hard_edge_triangle hrpos, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioo]
    refine lintegral_mono fun lam ↦ ?_
    by_cases hlam : lam ∈ Set.Ioi (0 : ℝ)
    · rw [Set.indicator_of_mem hlam]
      have h1 : ENNReal.ofReal (lam ^ ((((0 : ℕ) : ℝ) - 1) / 2) * Real.exp (-lam / 2)) * I1 lam ≤
          ENNReal.ofReal (lam ^ ((((0 : ℕ) : ℝ) - 1) / 2) * Real.exp (-lam / 2)) *
            (ENNReal.ofReal K2 * (if lam < r ^ 2 then
              ∫⁻ mu in Set.Ioo lam (r ^ 2), ENNReal.ofReal (((mu - lam) / mu) * mu ^ ((1 : ℝ) / 2))
            else 0)) := by gcongr; exact hinner_le lam hlam
      by_cases hlr : lam < r ^ 2
      · rw [Set.indicator_of_mem (show lam ∈ Set.Ioo (0 : ℝ) (r ^ 2) from ⟨hlam, hlr⟩)]
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hlr h)] at h1
        have hlp : lam ^ ((((0 : ℕ) : ℝ) - 1) / 2) * Real.exp (-lam / 2) ≤
            lam ^ (-(1 : ℝ) / 2) := by
          rw [show (((0 : ℕ) : ℝ) - 1) / 2 = -(1 : ℝ) / 2 by norm_num]
          exact mul_le_of_le_one_right (Real.rpow_nonneg hlam.out.le _)
            (Real.exp_le_one_iff.mpr (by linarith [hlam.out]))
        refine h1.trans ?_; rw [mul_left_comm]; gcongr
      · rw [Set.indicator_of_notMem (show lam ∉ Set.Ioo (0 : ℝ) (r ^ 2) from fun h ↦ hlr h.2)]
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hlr), mul_zero, mul_zero] at h1; exact h1
    · rw [Set.indicator_of_notMem hlam]; exact zero_le
  have hmain_enn : μ {W | wishartSecondMinEigenvalue W ≤ r ^ 2} ≤
      ENNReal.ofReal (((m + 2 : ℕ) : ℝ) * (((m + 2 : ℕ) : ℝ) - 1) / 12 * r ^ 4) := by
    calc μ {W | wishartSecondMinEigenvalue W ≤ r ^ 2}
        ≤ ENNReal.ofReal K1 * (ENNReal.ofReal K2 * ENNReal.ofReal ((2 / 3 : ℝ) * r ^ 4)) := by
          rw [hstep1]; gcongr
      _ = ENNReal.ofReal ((K1 * K2) * ((2 / 3 : ℝ) * r ^ 4)) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul hK1_nn,
            ← ENNReal.ofReal_mul (mul_nonneg hK1_nn hK2_nn)]
      _ = ENNReal.ofReal (((m + 2 : ℕ) : ℝ) * (((m + 2 : ℕ) : ℝ) - 1) / 12 * r ^ 4) := by
          rw [gamma_prefactor_mul_eq m]; congr 1; ring
  have hrhs_nn : 0 ≤ ((m + 2 : ℕ) : ℝ) * (((m + 2 : ℕ) : ℝ) - 1) / 12 * r ^ 4 := by
    have : (0 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) - 1 := by push_cast; linarith
    positivity
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hmain_enn).trans_eq
    (ENNReal.toReal_ofReal hrhs_nn)

end SecondEigenvalueTailBound

/-! ### Non-degenerate two-dimensional witness -/

section Witness

/-- Non-degenerate two-dimensional witness: the diagonal symmetric matrix $\mathrm{diag}(1, 4)$
has smallest eigenvalue $1$ and second-smallest eigenvalue $4$, the tail probability at $r = 0$
vanishes, and at $s = 2, r = 1$ the quartic tail bound yields
$\mathbb{P}(\lambda_2(W) \le 1) \le 1/6$. -/
theorem wishartSecondMinEigenvalue_witness_finTwo :
    let D : selfAdjoint.submodule ℝ (Matrix (Fin 2) (Fin 2) ℝ) :=
      ⟨Matrix.diagonal ![1, 4],
        Matrix.isHermitian_diagonal_of_self_adjoint _ (IsSelfAdjoint.all _)⟩
    TauCeti.Probability.wishartMinEigenvalue D = 1 ∧
      wishartSecondMinEigenvalue D = 4 ∧
      (TauCeti.Probability.nonsingularWishartMeasure (2 : ℝ)
          (1 : Matrix (Fin 2) (Fin 2) ℝ)).real
        {W | wishartSecondMinEigenvalue W ≤ (0 : ℝ) ^ 2} = 0 ∧
      (TauCeti.Probability.nonsingularWishartMeasure (2 : ℝ)
          (1 : Matrix (Fin 2) (Fin 2) ℝ)).real
        {W | wishartSecondMinEigenvalue W ≤ (1 : ℝ) ^ 2} ≤ 1 / 6 := by
  intro D; have hDs := Matrix.isSymmetric_toEuclideanLin_iff.mpr (selfAdjoint.isHermitian_coe D)
  let e : OrthonormalBasis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) :=
    (EuclideanSpace.basisFun (Fin 2) ℝ).reindex (Equiv.swap (0 : Fin 2) 1)
  let μ : Fin 2 → ℝ := ![4, 1]
  have hμ_anti : Antitone μ := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp [μ] at hij ⊢
  have heig : ∀ i : Fin 2, Matrix.toEuclideanLin (D : Mat 2) (e i) = μ i • e i := fun i ↦ by
    fin_cases i <;>
      · ext j; fin_cases j <;> simp [e, μ, D, Matrix.toLpLin_apply, EuclideanSpace.basisFun_apply]
  have heq := hDs.eigenvalues_eq_of_eigenbasis finrank_euclideanSpace_fin e.toBasis hμ_anti heig
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [wishartMinEigenvalue_succ, Matrix.IsHermitian.eigenvalues₀,
      hDs.eigenvalues_cast finrank_euclideanSpace finrank_euclideanSpace_fin (Fintype.card_fin 2),
      show Fin.cast (Fintype.card_fin 2) (Fin.cast (Fintype.card_fin 2).symm (Fin.last 1)) = 1 by
        ext; simp, heq]; rfl
  · rw [wishartSecondMinEigenvalue_add_two, Matrix.IsHermitian.eigenvalues₀,
      hDs.eigenvalues_cast finrank_euclideanSpace finrank_euclideanSpace_fin (Fintype.card_fin 2),
      show Fin.cast (Fintype.card_fin 2) (Fin.cast (Fintype.card_fin 2).symm ⟨0, by omega⟩) = 0 by
        ext; simp, heq]; rfl
  · exact le_antisymm ((measureReal_secondMinEigenvalue_le_nonsingularWishartMeasure_le
      (s := 2) (by omega) (r := 0) le_rfl).trans_eq (by norm_num)) MeasureTheory.measureReal_nonneg
  · exact (measureReal_secondMinEigenvalue_le_nonsingularWishartMeasure_le
      (s := 2) (by omega) (r := 1) zero_le_one).trans_eq (by norm_num)

end Witness

end ProbabilityTheory
