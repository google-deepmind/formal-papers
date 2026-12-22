module

public import PaperLib.Probability.BrownianMotion.Parabolic.Gaussian
public import TauCeti.Probability.Distributions.Gaussian.Conditional.Basic

import PaperLib.Probability.BrownianMotion.Parabolic.Residual
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence

/-!
# Fine-to-Coarse Gaussian Conditioning and Law Invariance for Parabolic Brownian Coefficients

Two-level Gaussian conditioning and law invariance for piecewise parabolic Brownian approximations
on uniform grids (`N` coarse steps, `q` fine substeps): cell increments/integrals, covariances,
Schur-complement conditioning, conditioned coefficients, Brownian decompositions, and pathwise
`IdentDistrib` invariance.

*
:
.

## References

* Josselin Garnier, Laurent Mertz, *A control variate method based on polynomial approximation
  of Brownian path*, arXiv:2511.08021 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace ProbabilityTheory

/-! ### Fine-to-coarse cell increments, integrals, and covariances -/

section CellDefinitions

variable {Ω : Type*}

/-- Fine cell increment `B (t_{i*q+j+1}) ω - B (t_{i*q+j}) ω` inside coarse cell `i`. -/
def parabolicFineInc (B : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (N q i j : ℕ) (ω : Ω) : ℝ :=
  B (parabolicGridPt T (N * q) (i * q + j + 1)) ω - B (parabolicGridPt T (N * q) (i * q + j)) ω

/-- Definitional expansion of `parabolicFineInc`. -/
theorem parabolicFineInc_def (B : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (N q i j : ℕ) :
    parabolicFineInc B T N q i j = fun ω ↦ B (parabolicGridPt T (N * q) (i * q + j + 1)) ω -
      B (parabolicGridPt T (N * q) (i * q + j)) ω := by rfl

/-- Pointwise evaluation of `parabolicFineInc`. -/
@[simp, grind =] theorem parabolicFineInc_apply (B : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (N q i j : ℕ)
    (ω : Ω) : parabolicFineInc B T N q i j ω = B (parabolicGridPt T (N * q) (i * q + j + 1)) ω -
      B (parabolicGridPt T (N * q) (i * q + j)) ω := by rfl

/-- Coarse cell increment `B (t_{i+1}) ω - B (t_i) ω` on the `N`-step uniform grid. -/
def parabolicCoarseInc (B : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (N i : ℕ) (ω : Ω) : ℝ :=
  B (parabolicGridPt T N (i + 1)) ω - B (parabolicGridPt T N i) ω

/-- Definitional expansion of `parabolicCoarseInc`. -/
theorem parabolicCoarseInc_def (B : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (N i : ℕ) :
    parabolicCoarseInc B T N i = fun ω ↦
      B (parabolicGridPt T N (i + 1)) ω - B (parabolicGridPt T N i) ω := by rfl

/-- Pointwise evaluation of `parabolicCoarseInc`. -/
@[simp, grind =] theorem parabolicCoarseInc_apply (B : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (N i : ℕ) (ω : Ω) :
    parabolicCoarseInc B T N i ω =
      B (parabolicGridPt T N (i + 1)) ω - B (parabolicGridPt T N i) ω := by rfl

/-- Coarse centered cell integral `∫ u in t_i..t_{i+1}, (B u.toNNReal ω - B t_i ω)`. -/
def parabolicCoarseInt (B : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (N i : ℕ) (ω : Ω) : ℝ :=
  ∫ u in (parabolicGridPt T N i : ℝ)..(parabolicGridPt T N (i + 1) : ℝ),
    (B u.toNNReal ω - B (parabolicGridPt T N i) ω)

/-- Definitional expansion of `parabolicCoarseInt`. -/
theorem parabolicCoarseInt_def (B : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (N i : ℕ) :
    parabolicCoarseInt B T N i = fun ω ↦ ∫ u in (parabolicGridPt T N i : ℝ)..
      (parabolicGridPt T N (i + 1) : ℝ), (B u.toNNReal ω - B (parabolicGridPt T N i) ω) := by rfl

/-- Pointwise evaluation of `parabolicCoarseInt`. -/
@[simp, grind =] theorem parabolicCoarseInt_apply (B : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (N i : ℕ) (ω : Ω) :
    parabolicCoarseInt B T N i ω = ∫ u in (parabolicGridPt T N i : ℝ)..
      (parabolicGridPt T N (i + 1) : ℝ), (B u.toNNReal ω - B (parabolicGridPt T N i) ω) := by rfl

/-- Pathwise decomposition of the coarse increment into the sum of `q` fine increments. -/
theorem parabolicCoarseInc_eq_sum_parabolicFineInc (B : ℝ≥0 → Ω → ℝ) (T : ℝ≥0)
    {N q : ℕ} (hq : q ≠ 0) (i : ℕ) (ω : Ω) :
    parabolicCoarseInc B T N i ω = ∑ j : Fin q, parabolicFineInc B T N q i j ω := by
  rw [parabolicCoarseInc_apply, coarseIncrement_eq_sum_fineIncrement B T hq i ω,
    ← Fin.sum_univ_eq_sum_range]; simp only [parabolicFineInc_apply]

/-- Linear identity for `parabolicCoarseInt` via `parabolicTilt` and `parabolicCoarseInc`. -/
theorem parabolicCoarseInt_eq_tilt_add_inc (B : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) {N : ℕ} (hN : N ≠ 0)
    (i : ℕ) (ω : Ω) : parabolicCoarseInt B T N i ω =
      ((T : ℝ) / N) * parabolicTilt B (parabolicGridPt T N i) (parabolicGridPt T N (i + 1)) ω +
      (((T : ℝ) / N) / 2) * parabolicCoarseInc B T N i ω := by
  rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ T) with rfl | hT
  · simp [parabolicCoarseInt_apply, parabolicCoarseInc_apply, parabolicGridPt_def]
  have hh : (T : ℝ) / N ≠ 0 := div_ne_zero (NNReal.coe_pos.mpr hT).ne' (Nat.cast_ne_zero.mpr hN)
  rw [parabolicCoarseInt_apply, parabolicCoarseInc_apply, parabolicTilt_apply,
    coe_parabolicGridPt_sub T hN i]; field_simp [hh]; ring

/-- Pathwise decomposition of `parabolicCoarseInt` into fine tilts and fine increments. -/
theorem parabolicCoarseInt_eq_sum_fine_of_continuous {B : ℝ≥0 → Ω → ℝ} {T : ℝ≥0} (hT : 0 < T)
    {N q : ℕ} (hN : N ≠ 0) (hq : q ≠ 0) (i : ℕ) {ω : Ω} (hcont : Continuous (fun u ↦ B u ω)) :
    parabolicCoarseInt B T N i ω = ((T : ℝ) / (N * q)) * ∑ j : Fin q,
      (parabolicTilt B (parabolicGridPt T (N * q) (i * q + j))
          (parabolicGridPt T (N * q) (i * q + j + 1)) ω +
        ((q : ℝ) + 1 / 2 - ((j : ℝ) + 1)) * parabolicFineInc B T N q i j ω) := by
  rw [parabolicCoarseInt_apply, coarseIntegral_eq_sum_fine hT hN hq i hcont,
    ← Fin.sum_univ_eq_sum_range]; simp only [parabolicFineInc_apply]

end CellDefinitions

section CellCovariances

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

private lemma parabolicCoarseInt_eq_fun (B : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) {N : ℕ} (hN : N ≠ 0) (i : ℕ) :
    parabolicCoarseInt B T N i = (fun ω ↦ ((T : ℝ) / N) * parabolicTilt B
      (parabolicGridPt T N i) (parabolicGridPt T N (i + 1)) ω) +
      (fun ω ↦ (((T : ℝ) / N) / 2) * parabolicCoarseInc B T N i ω) :=
  funext (parabolicCoarseInt_eq_tilt_add_inc B T hN i)

/-- Each fine increment `parabolicFineInc B T N q i j` lies in `L²(P)`. -/
theorem IsBrownianReal.memLp_parabolicFineInc (hB : IsBrownianReal B P) (T : ℝ≥0)
    (N q i j : ℕ) : MemLp (parabolicFineInc B T N q i j) 2 P := by
  have h u := (hB.toIsPreBrownianReal.hasLaw_eval u).memLp (memLp_id_gaussianReal 2)
  rw [parabolicFineInc_def]; exact (h _).sub (h _)

/-- Each coarse increment `parabolicCoarseInc B T N i` lies in `L²(P)`. -/
theorem IsBrownianReal.memLp_parabolicCoarseInc (hB : IsBrownianReal B P) (T : ℝ≥0) (N i : ℕ) :
    MemLp (parabolicCoarseInc B T N i) 2 P := by
  have h u := (hB.toIsPreBrownianReal.hasLaw_eval u).memLp (memLp_id_gaussianReal 2)
  rw [parabolicCoarseInc_def]; exact (h _).sub (h _)

/-- Each coarse cell integral `parabolicCoarseInt B T N i` lies in `L²(P)` for `0 < N`. -/
theorem IsBrownianReal.memLp_parabolicCoarseInt (hB : IsBrownianReal B P) (T : ℝ≥0)
    {N : ℕ} (hN : 0 < N) (i : ℕ) : MemLp (parabolicCoarseInt B T N i) 2 P := by
  rw [parabolicCoarseInt_eq_fun B T hN.ne' i]
  exact ((hB.memLp_parabolicTilt _ _ (p := 2) (by simp)).const_mul _).add
    ((hB.memLp_parabolicCoarseInc T N i).const_mul _)

/-- Every fine increment `parabolicFineInc B T N q i j` has expectation `0`. -/
theorem IsBrownianReal.integral_parabolicFineInc (hB : IsBrownianReal B P) (T : ℝ≥0)
    (N q i j : ℕ) : P[parabolicFineInc B T N q i j] = 0 := by
  have hi u := hB.toIsPreBrownianReal.integrable_eval u
  have he u := hB.toIsPreBrownianReal.integral_eval u
  simp only [parabolicFineInc_def]; rw [integral_sub (hi _) (hi _), he, he, sub_self]

/-- Every coarse increment `parabolicCoarseInc B T N i` has expectation `0`. -/
theorem IsBrownianReal.integral_parabolicCoarseInc (hB : IsBrownianReal B P) (T : ℝ≥0)
    (N i : ℕ) : P[parabolicCoarseInc B T N i] = 0 := by
  have hi u := hB.toIsPreBrownianReal.integrable_eval u
  have he u := hB.toIsPreBrownianReal.integral_eval u
  simp only [parabolicCoarseInc_def]; rw [integral_sub (hi _) (hi _), he, he, sub_self]

/-- Every coarse cell integral `parabolicCoarseInt B T N i` has expectation `0` for `0 < N`. -/
theorem IsBrownianReal.integral_parabolicCoarseInt (hB : IsBrownianReal B P) (T : ℝ≥0)
    {N : ℕ} (hN : 0 < N) (i : ℕ) : P[parabolicCoarseInt B T N i] = 0 := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  rw [parabolicCoarseInt_eq_fun B T hN.ne' i]; dsimp only [Pi.add_apply]
  rw [integral_add (((hB.memLp_parabolicTilt _ _ (p := 2) (by simp)).integrable
      one_le_two).const_mul _) (((hB.memLp_parabolicCoarseInc T N i).integrable
      one_le_two).const_mul _), integral_const_mul, integral_const_mul,
    hB.integral_parabolicTilt, hB.integral_parabolicCoarseInc]; ring

/-- Exact covariance of two fine increments in the same coarse cell. -/
theorem IsBrownianReal.covariance_parabolicFineInc (hB : IsBrownianReal B P) (T : ℝ≥0)
    {N : ℕ} (hN : 0 < N) {q : ℕ} (hq : 0 < q) (i j k : ℕ) :
    cov[parabolicFineInc B T N q i j, parabolicFineInc B T N q i k; P] =
      if j = k then (T : ℝ) / (N * q) else 0 := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  have hm (u : ℝ≥0) := (hB.toIsPreBrownianReal.hasLaw_eval u).memLp (memLp_id_gaussianReal 2)
  have hmono {a b : ℕ} (hab : a ≤ b) :
      (parabolicGridPt T (N * q) a : ℝ) ≤ parabolicGridPt T (N * q) b :=
    NNReal.coe_le_coe.mpr (parabolicGridPt_mono T (N * q) hab)
  have hlt {a b : ℕ} (hab : a < b) :
      cov[parabolicFineInc B T N q i a, parabolicFineInc B T N q i b; P] = 0 := by
    simp only [parabolicFineInc_def]
    rw [covariance_fun_sub_fun_sub (hm _) (hm _) (hm _) (hm _)]
    simp_rw [hB.toIsPreBrownianReal.covariance_eval]
    simp only [NNReal.coe_min, min_eq_left (hmono (by omega : i * q + a + 1 ≤ i * q + b)),
      min_eq_left (hmono (by omega : i * q + a + 1 ≤ i * q + b + 1)),
      min_eq_left (hmono (by omega : i * q + a ≤ i * q + b)),
      min_eq_left (hmono (by omega : i * q + a ≤ i * q + b + 1))]; ring
  rcases lt_trichotomy j k with hjk | rfl | hkj
  · simp [hjk.ne, hlt hjk]
  · simp only [↓reduceIte, parabolicFineInc_def]
    rw [hB.toIsPreBrownianReal.covariance_sub_left_of_le
        (parabolicGridPt_mono T (N * q) (Nat.le_succ _)) le_rfl,
      coe_parabolicGridPt_sub T (Nat.mul_ne_zero hN.ne' hq.ne') (i * q + j), Nat.cast_mul]
  · simp only [hkj.ne', ↓reduceIte]; rw [covariance_comm]; exact hlt hkj

/-- Covariance of a fine increment (`j < q`) with its enclosing coarse increment. -/
theorem IsBrownianReal.covariance_parabolicFineInc_parabolicCoarseInc (hB : IsBrownianReal B P)
    (T : ℝ≥0) {N : ℕ} (hN : 0 < N) {q : ℕ} (hq : 0 < q) (i : ℕ) {j : ℕ} (hj : j < q) :
    cov[parabolicFineInc B T N q i j, parabolicCoarseInc B T N i; P] = (T : ℝ) / (N * q) := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  rw [show parabolicCoarseInc B T N i = fun ω ↦ ∑ k : Fin q, parabolicFineInc B T N q i k.val ω from
      funext (parabolicCoarseInc_eq_sum_parabolicFineInc B T hq.ne' i),
    covariance_fun_sum_right (fun k : Fin q ↦ hB.memLp_parabolicFineInc T N q i k.val)
      (hB.memLp_parabolicFineInc T N q i j)]
  simp_rw [hB.covariance_parabolicFineInc T hN hq i j _]
  rw [Finset.sum_eq_single ⟨j, hj⟩
    (fun k _ hk ↦ ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext h.symm) hk)
    (fun h ↦ absurd (Finset.mem_univ _) h), ite_eq_left_iff.mpr fun h ↦ absurd rfl h]

/-- Covariance of a fine increment (`j < q`) with its enclosing coarse integral. -/
theorem IsBrownianReal.covariance_parabolicFineInc_parabolicCoarseInt (hB : IsBrownianReal B P)
    {T : ℝ≥0} (hT : 0 < T) {N : ℕ} (hN : 0 < N) {q : ℕ} (hq : 0 < q) (i : ℕ) {j : ℕ}
    (hj : j < q) : cov[parabolicFineInc B T N q i j, parabolicCoarseInt B T N i; P] =
      ((T : ℝ) / (N * q)) ^ 2 * ((q : ℝ) + 1 / 2 - ((j : ℝ) + 1)) := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  let t₀ (k : ℕ) := parabolicGridPt T (N * q) (i * q + k)
  let t₁ (k : ℕ) := parabolicGridPt T (N * q) (i * q + k + 1)
  let w (k : ℕ) : ℝ := (q : ℝ) + 1 / 2 - ((k : ℝ) + 1)
  let term (k : Fin q) : Ω → ℝ := fun ω ↦
    parabolicTilt B (t₀ k) (t₁ k) ω + w k * parabolicFineInc B T N q i k ω
  have hae : parabolicCoarseInt B T N i =ᵐ[P] fun ω ↦
      ((T : ℝ) / (N * q)) * ∑ k : Fin q, term k ω :=
    hB.cont.mono fun _ h ↦ parabolicCoarseInt_eq_sum_fine_of_continuous hT hN.ne' hq.ne' i h
  have hm_fine (k : ℕ) := hB.memLp_parabolicFineInc T N q i k
  have hm_tilt (k : ℕ) := hB.memLp_parabolicTilt (t₀ k) (t₁ k) (p := 2) (by simp)
  have hm_term (k : Fin q) : MemLp (term k) 2 P := (hm_tilt k).add ((hm_fine k).const_mul (w k))
  have hcov_tilt (k : Fin q) :
      cov[parabolicFineInc B T N q i j, parabolicTilt B (t₀ k) (t₁ k); P] = 0 := by
    have h1 := parabolicGridPt_mono T (N * q) (Nat.le_succ (i * q + j))
    have h2 := parabolicGridPt_mono T (N * q) (Nat.le_succ (i * q + k))
    rw [parabolicFineInc_def]; rcases lt_trichotomy j (k : ℕ) with hjk | rfl | hkj
    · exact hB.covariance_sub_parabolicTilt_of_le_le h1 (parabolicGridPt_mono _ _ (by omega)) h2
    · exact hB.covariance_sub_parabolicTilt_self h1
    · exact hB.covariance_sub_parabolicTilt_of_le_ge h2 (parabolicGridPt_mono _ _ (by omega)) h1
  have hcov_term (k : Fin q) : cov[parabolicFineInc B T N q i j, term k; P] =
      if (k : ℕ) = j then w j * ((T : ℝ) / (N * q)) else 0 := by
    rw [show term k = parabolicTilt B (t₀ k) (t₁ k) +
          fun ω ↦ w k * parabolicFineInc B T N q i k ω from rfl,
      covariance_add_right (hm_fine j) (hm_tilt k) ((hm_fine k).const_mul _), hcov_tilt k,
      zero_add, covariance_const_mul_right, hB.covariance_parabolicFineInc T hN hq i j k]
    rcases eq_or_ne (k : ℕ) j with hkj | hkj <;> simp [hkj, Ne.symm]
  rw [TauCeti.covariance_congr_ae EventuallyEq.rfl hae, covariance_const_mul_right,
    covariance_fun_sum_right hm_term (hm_fine j), Finset.sum_eq_single ⟨j, hj⟩
      (fun k _ hk ↦ by rw [hcov_term, ite_eq_right (Fin.ext_iff.not.mp hk)])
      (fun h ↦ absurd (Finset.mem_univ _) h), hcov_term]; simp [w]; ring

/-- Variance of a coarse increment: `cov[ΔW_i, ΔW_i; P] = T / N`. -/
theorem IsBrownianReal.covariance_parabolicCoarseInc_self (hB : IsBrownianReal B P)
    (T : ℝ≥0) {N : ℕ} (hN : 0 < N) (i : ℕ) :
    cov[parabolicCoarseInc B T N i, parabolicCoarseInc B T N i; P] = (T : ℝ) / N := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure; simp only [parabolicCoarseInc_def]
  rw [hB.toIsPreBrownianReal.covariance_sub_left_of_le
    (parabolicGridPt_mono T N (Nat.le_succ i)) le_rfl, coe_parabolicGridPt_sub T hN.ne' i]

/-- Cross-covariance of coarse increment and coarse integral: `(T / N) ^ 2 / 2`. -/
theorem IsBrownianReal.covariance_parabolicCoarseInc_parabolicCoarseInt (hB : IsBrownianReal B P)
    (T : ℝ≥0) {N : ℕ} (hN : 0 < N) (i : ℕ) :
    cov[parabolicCoarseInc B T N i, parabolicCoarseInt B T N i; P] = ((T : ℝ) / N) ^ 2 / 2 := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  have ht := hB.memLp_parabolicTilt (parabolicGridPt T N i) (parabolicGridPt T N (i + 1))
    (p := 2) (by simp)
  have hinc := hB.memLp_parabolicCoarseInc T N i
  rw [parabolicCoarseInt_eq_fun B T hN.ne' i,
    covariance_add_right hinc (ht.const_mul _) (hinc.const_mul _), covariance_const_mul_right,
    covariance_const_mul_right, parabolicCoarseInc_def, hB.covariance_sub_parabolicTilt_self
      (parabolicGridPt_mono T N (Nat.le_succ i)), mul_zero, zero_add, ← parabolicCoarseInc_def,
    hB.covariance_parabolicCoarseInc_self T hN i]; ring

/-- Variance of the coarse integral: `(T / N) ^ 3 / 3`. -/
theorem IsBrownianReal.covariance_parabolicCoarseInt_self (hB : IsBrownianReal B P)
    (T : ℝ≥0) {N : ℕ} (hN : 0 < N) (i : ℕ) :
    cov[parabolicCoarseInt B T N i, parabolicCoarseInt B T N i; P] = ((T : ℝ) / N) ^ 3 / 3 := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  let f₁ : Ω → ℝ := fun ω ↦
    ((T : ℝ) / N) * parabolicTilt B (parabolicGridPt T N i) (parabolicGridPt T N (i + 1)) ω
  let f₂ : Ω → ℝ := fun ω ↦ (((T : ℝ) / N) / 2) * parabolicCoarseInc B T N i ω
  have hle := parabolicGridPt_mono T N (Nat.le_succ i)
  have hf₁ : MemLp f₁ 2 P := (hB.memLp_parabolicTilt _ _ (p := 2) (by simp)).const_mul _
  have hf₂ : MemLp f₂ 2 P := (hB.memLp_parabolicCoarseInc T N i).const_mul _
  rw [parabolicCoarseInt_eq_fun B T hN.ne' i, covariance_add_left hf₁ hf₂ (hf₁.add hf₂),
    covariance_add_right hf₁ hf₁ hf₂, covariance_add_right hf₂ hf₁ hf₂]
  simp only [f₁, f₂, covariance_const_mul_left, covariance_const_mul_right]
  rw [hB.covariance_parabolicTilt_self hle, coe_parabolicGridPt_sub T hN.ne' i, covariance_comm,
    parabolicCoarseInc_def, hB.covariance_sub_parabolicTilt_self hle, ← parabolicCoarseInc_def,
    hB.covariance_parabolicCoarseInc_self T hN i]; ring

end CellCovariances

/-! ### Joint cell Gaussian vector and Schur-complement conditioning -/

section CellConditioning

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

/-- Exact `(2 + q) × (2 + q)` covariance matrix of `(ΔW, ΔI, δW₀, ..., δW_{q-1})`. -/
def parabolicCellCov (T : ℝ≥0) (N q : ℕ) : Matrix (Fin 2 ⊕ Fin q) (Fin 2 ⊕ Fin q) ℝ :=
  Matrix.of fun a b ↦
    let h : ℝ := (T : ℝ) / N; let h' : ℝ := (T : ℝ) / (N * q)
    match a, b with
    | Sum.inl 0, Sum.inl 0 => h
    | Sum.inl 0, Sum.inl 1 | Sum.inl 1, Sum.inl 0 => h ^ 2 / 2
    | Sum.inl 1, Sum.inl 1 => h ^ 3 / 3
    | Sum.inl 0, Sum.inr _ | Sum.inr _, Sum.inl 0 => h'
    | Sum.inl 1, Sum.inr j | Sum.inr j, Sum.inl 1 => h' ^ 2 * ((q : ℝ) + 1 / 2 - ((j : ℝ) + 1))
    | Sum.inr j, Sum.inr k => if j = k then h' else 0

/-- Definitional expansion of `parabolicCellCov`. -/
theorem parabolicCellCov_def (T : ℝ≥0) (N q : ℕ) :
    parabolicCellCov T N q = Matrix.of fun a b ↦
      let h : ℝ := (T : ℝ) / N; let h' : ℝ := (T : ℝ) / (N * q)
      match a, b with
      | Sum.inl 0, Sum.inl 0 => h
      | Sum.inl 0, Sum.inl 1 | Sum.inl 1, Sum.inl 0 => h ^ 2 / 2
      | Sum.inl 1, Sum.inl 1 => h ^ 3 / 3
      | Sum.inl 0, Sum.inr _ | Sum.inr _, Sum.inl 0 => h'
      | Sum.inl 1, Sum.inr j | Sum.inr j, Sum.inl 1 => h' ^ 2 * ((q : ℝ) + 1 / 2 - ((j : ℝ) + 1))
      | Sum.inr j, Sum.inr k => if j = k then h' else 0 := by rfl

@[simp, grind =] theorem parabolicCellCov_inl_0_0 (T : ℝ≥0) (N q : ℕ) :
    parabolicCellCov T N q (Sum.inl 0) (Sum.inl 0) = (T : ℝ) / N := by rfl

@[simp, grind =] theorem parabolicCellCov_inl_0_1 (T : ℝ≥0) (N q : ℕ) :
    parabolicCellCov T N q (Sum.inl 0) (Sum.inl 1) = ((T : ℝ) / N) ^ 2 / 2 := by rfl

@[simp, grind =] theorem parabolicCellCov_inl_1_0 (T : ℝ≥0) (N q : ℕ) :
    parabolicCellCov T N q (Sum.inl 1) (Sum.inl 0) = ((T : ℝ) / N) ^ 2 / 2 := by rfl

@[simp, grind =] theorem parabolicCellCov_inl_1_1 (T : ℝ≥0) (N q : ℕ) :
    parabolicCellCov T N q (Sum.inl 1) (Sum.inl 1) = ((T : ℝ) / N) ^ 3 / 3 := by rfl

@[simp, grind =] theorem parabolicCellCov_inl_0_inr (T : ℝ≥0) (N q : ℕ) (j : Fin q) :
    parabolicCellCov T N q (Sum.inl 0) (Sum.inr j) = (T : ℝ) / (N * q) := by rfl

@[simp, grind =] theorem parabolicCellCov_inl_1_inr (T : ℝ≥0) (N q : ℕ) (j : Fin q) :
    parabolicCellCov T N q (Sum.inl 1) (Sum.inr j) =
      ((T : ℝ) / (N * q)) ^ 2 * ((q : ℝ) + 1 / 2 - ((j : ℝ) + 1)) := by rfl

@[simp, grind =] theorem parabolicCellCov_inr_inl_0 (T : ℝ≥0) (N q : ℕ) (j : Fin q) :
    parabolicCellCov T N q (Sum.inr j) (Sum.inl 0) = (T : ℝ) / (N * q) := by rfl

@[simp, grind =] theorem parabolicCellCov_inr_inl_1 (T : ℝ≥0) (N q : ℕ) (j : Fin q) :
    parabolicCellCov T N q (Sum.inr j) (Sum.inl 1) =
      ((T : ℝ) / (N * q)) ^ 2 * ((q : ℝ) + 1 / 2 - ((j : ℝ) + 1)) := by rfl

@[simp, grind =] theorem parabolicCellCov_inr_inr (T : ℝ≥0) (N q : ℕ) (j k : Fin q) :
    parabolicCellCov T N q (Sum.inr j) (Sum.inr k) = if j = k then (T : ℝ) / (N * q) else 0 := by
  rfl

/-- Joint `(2 + q)`-dimensional cell vector `(ΔW, ΔI, δW₀, ..., δW_{q-1})`. -/
def parabolicCellVec (B : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (N q i : ℕ) (ω : Ω) :
    EuclideanSpace ℝ (Fin 2 ⊕ Fin q) := EuclideanSpace.sumEquivProd.symm
  (WithLp.toLp 2 (fun k : Fin 2 ↦
      if k = 0 then parabolicCoarseInc B T N i ω else parabolicCoarseInt B T N i ω),
    WithLp.toLp 2 (fun j : Fin q ↦ parabolicFineInc B T N q i j ω))

/-- Definitional expansion of `parabolicCellVec`. -/
theorem parabolicCellVec_def (B : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (N q i : ℕ) :
    parabolicCellVec B T N q i = fun ω ↦ EuclideanSpace.sumEquivProd.symm
      (WithLp.toLp 2 (fun k : Fin 2 ↦
          if k = 0 then parabolicCoarseInc B T N i ω else parabolicCoarseInt B T N i ω),
        WithLp.toLp 2 (fun j : Fin q ↦ parabolicFineInc B T N q i j ω)) := by rfl

/-- Pointwise evaluation of `parabolicCellVec`. -/
@[simp, grind =] theorem parabolicCellVec_apply (B : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (N q i : ℕ) (ω : Ω) :
    parabolicCellVec B T N q i ω = EuclideanSpace.sumEquivProd.symm
      (WithLp.toLp 2 (fun k : Fin 2 ↦
          if k = 0 then parabolicCoarseInc B T N i ω else parabolicCoarseInt B T N i ω),
        WithLp.toLp 2 (fun j : Fin q ↦ parabolicFineInc B T N q i j ω)) := by rfl

/-- Coarse-increment coordinate of `parabolicCellVec`. -/
theorem parabolicCellVec_eval_inl_zero (B : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (N q i : ℕ) (ω : Ω) :
    parabolicCellVec B T N q i ω (Sum.inl 0) = parabolicCoarseInc B T N i ω := by rfl

/-- Coarse-integral coordinate of `parabolicCellVec`. -/
theorem parabolicCellVec_eval_inl_one (B : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (N q i : ℕ) (ω : Ω) :
    parabolicCellVec B T N q i ω (Sum.inl 1) = parabolicCoarseInt B T N i ω := by rfl

/-- Fine-increment coordinate of `parabolicCellVec`. -/
theorem parabolicCellVec_eval_inr (B : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (N q i : ℕ) (j : Fin q)
    (ω : Ω) : parabolicCellVec B T N q i ω (Sum.inr j) = parabolicFineInc B T N q i j ω := by rfl

/-- First block (`Fin 2`) of `EuclideanSpace.sumEquivProd` applied to `parabolicCellVec`. -/
theorem sumEquivProd_fst_parabolicCellVec (B : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (N q i : ℕ)
    (ω : Ω) : (EuclideanSpace.sumEquivProd (parabolicCellVec B T N q i ω)).1 = WithLp.toLp 2
      (fun k : Fin 2 ↦
        if k = 0 then parabolicCoarseInc B T N i ω else parabolicCoarseInt B T N i ω) := by
  rw [parabolicCellVec_apply, ContinuousLinearEquiv.apply_symm_apply]

/-- Second block (`Fin q`) of `EuclideanSpace.sumEquivProd` applied to `parabolicCellVec`. -/
theorem sumEquivProd_snd_parabolicCellVec (B : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (N q i : ℕ)
    (ω : Ω) : (EuclideanSpace.sumEquivProd (parabolicCellVec B T N q i ω)).2 =
      WithLp.toLp 2 (fun j : Fin q ↦ parabolicFineInc B T N q i j ω) := by
  rw [parabolicCellVec_apply, ContinuousLinearEquiv.apply_symm_apply]

private lemma sum_range_cast_lin (n : ℕ) :
    ∑ j ∈ Finset.range n, (j : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
  induction n with | zero => simp | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

private lemma sum_range_cast_sq (n : ℕ) :
    ∑ j ∈ Finset.range n, (j : ℝ) ^ 2 = (n : ℝ) * ((n : ℝ) - 1) * (2 * (n : ℝ) - 1) / 6 := by
  induction n with | zero => simp | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

/-- The observed fine-increment block of `parabolicCellCov` is `((T : ℝ) / (N * q)) • 1`. -/
theorem parabolicCellCov_submatrix_inr (T : ℝ≥0) (N q : ℕ) :
    (parabolicCellCov T N q).submatrix Sum.inr Sum.inr =
      ((T : ℝ) / (N * q)) • (1 : Matrix (Fin q) (Fin q) ℝ) := by
  ext j k; simp [Matrix.one_apply]

/-- The fine-increment block `(parabolicCellCov T N q).submatrix Sum.inr Sum.inr` is positive
definite whenever `0 < T`, `0 < N`, and `0 < q`. -/
theorem posDef_parabolicCellCov_submatrix_inr {T : ℝ≥0} (hT : 0 < T) {N : ℕ} (hN : 0 < N)
    {q : ℕ} (hq : 0 < q) : ((parabolicCellCov T N q).submatrix Sum.inr Sum.inr).PosDef := by
  rw [parabolicCellCov_submatrix_inr]; exact Matrix.PosDef.one.smul
    (div_pos (NNReal.coe_pos.mpr hT) (mul_pos (Nat.cast_pos.mpr hN) (Nat.cast_pos.mpr hq)))

private lemma parabolicCellCov_submatrix_inr_inv {T : ℝ≥0} (hT : 0 < T) {N : ℕ} (hN : 0 < N)
    {q : ℕ} (hq : 0 < q) : ((parabolicCellCov T N q).submatrix Sum.inr Sum.inr)⁻¹ =
      (((T : ℝ) / (N * q))⁻¹) • (1 : Matrix (Fin q) (Fin q) ℝ) := by
  have hh' : (T : ℝ) / (N * q) ≠ 0 := by positivity
  rw [parabolicCellCov_submatrix_inr]; exact Matrix.inv_eq_right_inv (by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.one_mul, mul_inv_cancel₀ hh',
      one_smul])

/-- Exact Schur-complement conditional mean of `(ΔW, ΔI)` given `x₂`. -/
theorem gaussianCondMean_parabolicCellCov {T : ℝ≥0} (hT : 0 < T) {N : ℕ} (hN : 0 < N)
    {q : ℕ} (hq : 0 < q) (x₂ : EuclideanSpace ℝ (Fin q)) :
    EuclideanSpace.gaussianCondMean 0 (parabolicCellCov T N q) x₂ =
      WithLp.toLp 2 (fun k : Fin 2 ↦
        if k = 0 then ∑ j : Fin q, x₂ j
        else ((T : ℝ) / (N * q)) *
          ∑ j : Fin q, ((q : ℝ) + 1 / 2 - ((j : ℝ) + 1)) * x₂ j) := by
  have hh' : (T : ℝ) / (N * q) ≠ 0 := by positivity
  have hofLp (M : Matrix (Fin 2) (Fin q) ℝ) : (M.toEuclideanLin x₂).ofLp = M.mulVec x₂.ofLp :=
    Matrix.ofLp_toLpLin (p := 2) (q := 2) M x₂
  rw [EuclideanSpace.gaussianCondMean_of_posDef 0
      (posDef_parabolicCellCov_submatrix_inr hT hN hq),
    parabolicCellCov_submatrix_inr_inv hT hN hq]
  ext k
  simp only [map_zero, Prod.fst_zero, Prod.snd_zero, zero_add, sub_zero, hofLp,
    Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mulVec]
  fin_cases k
  · simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, Fin.zero_eta, Fin.isValue,
      Pi.smul_apply, smul_eq_mul, ↓reduceIte, Matrix.submatrix_apply, parabolicCellCov_inl_0_inr]
    exact Finset.sum_congr rfl fun j _ ↦ by field_simp [hh']
  · simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, Fin.mk_one, Fin.isValue,
      Pi.smul_apply, smul_eq_mul, one_ne_zero, ↓reduceIte, Matrix.submatrix_apply,
      parabolicCellCov_inl_1_inr]
    exact Finset.sum_congr rfl fun j _ ↦ by field_simp [hh']

/-- Exact Schur-complement conditional covariance matrix `diag(0, q * h' ^ 3 / 12)`. -/
theorem gaussianCondCov_parabolicCellCov {T : ℝ≥0} (hT : 0 < T) {N : ℕ} (hN : 0 < N)
    {q : ℕ} (hq : 0 < q) : Matrix.gaussianCondCov (parabolicCellCov T N q) =
      Matrix.diagonal (fun k : Fin 2 ↦
        if k = 0 then 0 else (q : ℝ) * ((T : ℝ) / (N * q)) ^ 3 / 12) := by
  have hh' : (T : ℝ) / (N * q) ≠ 0 := by positivity
  have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [Matrix.gaussianCondCov_of_posDef (posDef_parabolicCellCov_submatrix_inr hT hN hq),
    parabolicCellCov_submatrix_inr_inv hT hN hq, Matrix.mul_smul, Matrix.mul_one]
  ext a b
  simp only [Matrix.sub_apply, Matrix.submatrix_apply, Matrix.mul_apply, Matrix.smul_apply,
    smul_eq_mul, Matrix.diagonal_apply]
  have hsum1 : ∑ j : Fin q, ((q : ℝ) + 1 / 2 - ((j : ℝ) + 1)) = (q : ℝ) ^ 2 / 2 := by
    rw [Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ (q : ℝ) + 1 / 2 - ((j : ℝ) + 1))]
    simp_rw [show ∀ j : ℕ, (q : ℝ) + 1 / 2 - ((j : ℝ) + 1) = ((q : ℝ) - 1 / 2) - (j : ℝ) from
      fun _ ↦ by ring, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, sum_range_cast_lin]; ring
  have hsum2 : ∑ j : Fin q, ((q : ℝ) + 1 / 2 - ((j : ℝ) + 1)) ^ 2 =
      (q : ℝ) * (4 * (q : ℝ) ^ 2 - 1) / 12 := by
    rw [Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ ((q : ℝ) + 1 / 2 - ((j : ℝ) + 1)) ^ 2)]
    simp_rw [show ∀ j : ℕ, ((q : ℝ) + 1 / 2 - ((j : ℝ) + 1)) ^ 2 = ((q : ℝ) - 1 / 2) ^ 2 -
        (2 * ((q : ℝ) - 1 / 2)) * (j : ℝ) + (j : ℝ) ^ 2 from fun _ ↦ by ring,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, sum_range_cast_lin, sum_range_cast_sq]; ring
  fin_cases a <;> fin_cases b <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, zero_ne_one,
      one_ne_zero, ↓reduceIte, parabolicCellCov_inl_0_0, parabolicCellCov_inl_0_1,
      parabolicCellCov_inl_1_0, parabolicCellCov_inl_1_1, parabolicCellCov_inl_0_inr,
      parabolicCellCov_inl_1_inr, parabolicCellCov_inr_inl_0, parabolicCellCov_inr_inl_1]
  · simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    field_simp [hh', hq_ne, hN_ne]; ring
  · simp_rw [mul_assoc]; rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, hsum1]
    field_simp [hh', hN_ne, hq_ne]; ring
  · rw [← Finset.sum_mul, ← Finset.mul_sum, ← Finset.mul_sum, hsum1]
    field_simp [hh', hN_ne, hq_ne]; ring
  · have hq3 : ∀ j : Fin q, ((T : ℝ) / (N * q))⁻¹ *
        (((T : ℝ) / (N * q)) ^ 2 * ((q : ℝ) + 1 / 2 - ((j : ℝ) + 1))) *
        (((T : ℝ) / (N * q)) ^ 2 * ((q : ℝ) + 1 / 2 - ((j : ℝ) + 1))) =
        ((T : ℝ) / (N * q)) ^ 3 * ((q : ℝ) + 1 / 2 - ((j : ℝ) + 1)) ^ 2 := fun _ ↦ by
      field_simp [hh']
    simp_rw [hq3, ← Finset.mul_sum, hsum2]; field_simp [hN_ne, hq_ne]; ring

/-- The joint vector `parabolicCellVec B T N q i` has a Gaussian law (`HasGaussianLaw`). -/
theorem IsBrownianReal.hasGaussianLaw_parabolicCellVec (hB : IsBrownianReal B P)
    (T : ℝ≥0) {N : ℕ} (hN : 0 < N) (q i : ℕ) : HasGaussianLaw (parabolicCellVec B T N q i) P := by
  classical
  let t₀ := parabolicGridPt T N i; let t₁ := parabolicGridPt T N (i + 1)
  have hdiff (a b : ℝ≥0) : ∃ I : Finset (ℝ≥0 ⊕ ℝ≥0 ⊕ ℝ≥0 × ℝ≥0),
      ∃ L : (I → ℝ) →L[ℝ] ℝ, ∀ ω, B b ω - B a ω = L (I.restrict fun x ↦
        Sum.elim B (Sum.elim (integratedBrownian B) fun p ↦ parabolicTilt B p.1 p.2) x ω) :=
    ⟨{Sum.inl a, Sum.inl b}, LinearMap.toContinuousLinearMap
      { toFun x := x ⟨Sum.inl b, by simp⟩ - x ⟨Sum.inl a, by simp⟩
        map_add' _ _ := by simp; ring, map_smul' _ _ := by simp; ring }, fun _ ↦ rfl⟩
  have hgp :
      IsGaussianProcess (fun (a : Fin 2 ⊕ Fin q) ω ↦ parabolicCellVec B T N q i ω a) P := by
    refine hB.isGaussianProcess_sum_elim_parabolicTilt.of_isGaussianProcess fun a ↦ ?_
    rcases a with k | j
    · fin_cases k
      · exact hdiff t₀ t₁
      · refine ⟨{Sum.inl t₀, Sum.inl t₁, Sum.inr (.inr (t₀, t₁))}, LinearMap.toContinuousLinearMap
          { toFun x := ((T : ℝ) / N) * x ⟨Sum.inr (.inr (t₀, t₁)), by simp⟩ +
              (((T : ℝ) / N) / 2) * (x ⟨Sum.inl t₁, by simp⟩ - x ⟨Sum.inl t₀, by simp⟩)
            map_add' _ _ := by simp; ring, map_smul' _ _ := by simp; ring }, fun ω ↦ ?_⟩
        simp only [Fin.mk_one, parabolicCellVec_eval_inl_one]
        rw [parabolicCoarseInt_eq_tilt_add_inc B T hN.ne' i ω]; simp [t₀, t₁]
    · exact hdiff _ _
  convert (((hgp.hasGaussianLaw Finset.univ).map
    { toFun := fun x a ↦ x ⟨a, Finset.mem_univ a⟩
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }).toLp_pi 2) using 1
  ext ω (k | j) <;> [fin_cases k <;> rfl; rfl]

/-- Covariance matrix of `P.map (parabolicCellVec B T N q i)` is `parabolicCellCov T N q`. -/
theorem IsBrownianReal.covMatrix_map_parabolicCellVec (hB : IsBrownianReal B P)
    {T : ℝ≥0} (hT : 0 < T) {N : ℕ} (hN : 0 < N) {q : ℕ} (hq : 0 < q) (i : ℕ) :
    TauCeti.covMatrix (P.map (parabolicCellVec B T N q i)) = parabolicCellCov T N q := by
  have hG := hB.hasGaussianLaw_parabolicCellVec T hN q i
  have h01 := hB.covariance_parabolicCoarseInc_parabolicCoarseInt T hN i
  have h0j (m : Fin q) := hB.covariance_parabolicFineInc_parabolicCoarseInc T hN hq i m.isLt
  have h1j (m : Fin q) := hB.covariance_parabolicFineInc_parabolicCoarseInt hT hN hq i m.isLt
  ext a b
  rw [TauCeti.covMatrix_apply, covariance_map (by fun_prop) (by fun_prop) hG.aemeasurable]
  simp only [Function.comp_def]
  rcases a with a | j <;> rcases b with b | k
  · fin_cases a <;> fin_cases b
    · simpa only [Fin.zero_eta, parabolicCellVec_eval_inl_zero, parabolicCellCov_inl_0_0] using
        hB.covariance_parabolicCoarseInc_self T hN i
    · simpa only [Fin.zero_eta, Fin.mk_one, parabolicCellVec_eval_inl_zero,
        parabolicCellVec_eval_inl_one, parabolicCellCov_inl_0_1] using h01
    · rw [covariance_comm]; simpa only [Fin.zero_eta, Fin.mk_one, parabolicCellVec_eval_inl_zero,
        parabolicCellVec_eval_inl_one, parabolicCellCov_inl_1_0] using h01
    · simpa only [Fin.mk_one, parabolicCellVec_eval_inl_one, parabolicCellCov_inl_1_1] using
        hB.covariance_parabolicCoarseInt_self T hN i
  · fin_cases a
    · rw [covariance_comm]; simpa only [Fin.zero_eta, parabolicCellVec_eval_inl_zero,
        parabolicCellVec_eval_inr, parabolicCellCov_inl_0_inr] using h0j k
    · rw [covariance_comm]; simpa only [Fin.mk_one, parabolicCellVec_eval_inl_one,
        parabolicCellVec_eval_inr, parabolicCellCov_inl_1_inr] using h1j k
  · fin_cases b
    · simpa only [Fin.zero_eta, parabolicCellVec_eval_inl_zero, parabolicCellVec_eval_inr,
        parabolicCellCov_inr_inl_0] using h0j j
    · simpa only [Fin.mk_one, parabolicCellVec_eval_inl_one, parabolicCellVec_eval_inr,
        parabolicCellCov_inr_inl_1] using h1j j
  · simpa only [parabolicCellVec_eval_inr, parabolicCellCov_inr_inr, Fin.ext_iff] using
      hB.covariance_parabolicFineInc T hN hq i j.val k.val

/-- `parabolicCellCov T N q` is positive semidefinite whenever `0 < T`, `0 < N`, and `0 < q`. -/
theorem posSemidef_parabolicCellCov {T : ℝ≥0} (hT : 0 < T) {N : ℕ} (hN : 0 < N)
    {q : ℕ} (hq : 0 < q) : (parabolicCellCov T N q).PosSemidef := by
  have hB := isBrownianReal_gluedWienerProcess
  have : IsGaussian (stdWienerInfinitePi.map (parabolicCellVec gluedWienerProcess T N q 0)) :=
    (hB.hasGaussianLaw_parabolicCellVec T hN q 0).isGaussian_map
  rw [← hB.covMatrix_map_parabolicCellVec hT hN hq 0]
  exact TauCeti.posSemidef_covMatrix _ IsGaussian.memLp_two_id

/-- **Joint Gaussian law of the cell vector**: `parabolicCellVec B T N q i` has law
`multivariateGaussian 0 (parabolicCellCov T N q)` under `P`. -/
theorem IsBrownianReal.hasLaw_parabolicCellVec (hB : IsBrownianReal B P)
    {T : ℝ≥0} (hT : 0 < T) {N : ℕ} (hN : 0 < N) {q : ℕ} (hq : 0 < q) (i : ℕ) :
    HasLaw (parabolicCellVec B T N q i) (multivariateGaussian 0 (parabolicCellCov T N q)) P := by
  have hG := hB.hasGaussianLaw_parabolicCellVec T hN q i
  have : IsGaussian (P.map (parabolicCellVec B T N q i)) := hG.isGaussian_map
  have hm_proj (b : Fin 2 ⊕ Fin q) : MemLp (fun x : EuclideanSpace ℝ (Fin 2 ⊕ Fin q) ↦ x b) 2
      (P.map (parabolicCellVec B T N q i)) := by
    simpa only [id_eq, EuclideanSpace.coe_proj] using
      IsGaussian.memLp_two_id.continuousLinearMap_comp
        (EuclideanSpace.proj b : EuclideanSpace ℝ (Fin 2 ⊕ Fin q) →L[ℝ] ℝ)
  refine ⟨hG.aemeasurable, IsGaussian.ext ?_ ?_⟩
  · simp only [id_eq, integral_id_multivariateGaussian]; ext a
    rw [eval_integral_piLp (q := 2) (fun b ↦ (hm_proj b).integrable one_le_two) a,
      integral_map hG.aemeasurable (by fun_prop)]
    rcases a with a | j
    · fin_cases a <;>
        [simpa only [Fin.zero_eta, parabolicCellVec_eval_inl_zero, PiLp.zero_apply] using
          hB.integral_parabolicCoarseInc T N i;
         simpa only [Fin.mk_one, parabolicCellVec_eval_inl_one, PiLp.zero_apply] using
          hB.integral_parabolicCoarseInt T hN i]
    · simpa only [parabolicCellVec_eval_inr, PiLp.zero_apply] using
        hB.integral_parabolicFineInc T N q i j
  · ext x y
    rw [TauCeti.covarianceBilin_eq_covMatrix _ IsGaussian.memLp_two_id,
      hB.covMatrix_map_parabolicCellVec hT hN hq i,
      covarianceBilin_multivariateGaussian (posSemidef_parabolicCellCov hT hN hq)]
    have hx : ((parabolicCellCov T N q).toEuclideanLin y).ofLp =
        Matrix.mulVec (parabolicCellCov T N q) y.ofLp :=
      Matrix.ofLp_toLpLin (p := 2) (q := 2) (parabolicCellCov T N q) y
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, hx, dotProduct, mul_comm]

/-- **Conditional Gaussian distribution of `(ΔW, ΔI)` given `δW`**:
`condDistrib` agrees almost everywhere with `gaussianCondKernel 0 (parabolicCellCov T N q)`. -/
theorem IsBrownianReal.condDistrib_parabolicCell [IsFiniteMeasure P] (hB : IsBrownianReal B P)
    {T : ℝ≥0} (hT : 0 < T) {N : ℕ} (hN : 0 < N) {q : ℕ} (hq : 0 < q) (i : ℕ) :
    condDistrib (fun ω ↦ (EuclideanSpace.sumEquivProd (parabolicCellVec B T N q i ω)).1)
        (fun ω ↦ (EuclideanSpace.sumEquivProd (parabolicCellVec B T N q i ω)).2) P =ᵐ[
      P.map (fun ω ↦ (EuclideanSpace.sumEquivProd (parabolicCellVec B T N q i ω)).2)]
      EuclideanSpace.gaussianCondKernel 0 (parabolicCellCov T N q) :=
  TauCeti.Probability.condDistrib_multivariateGaussian (parabolicCellVec B T N q i) 0
    (hB.hasLaw_parabolicCellVec hT hN hq i) (posSemidef_parabolicCellCov hT hN hq)

/-- **Independence of the cell regression residual from fine increments**. -/
theorem IsBrownianReal.indepFun_parabolicCellResidual (hB : IsBrownianReal B P)
    {T : ℝ≥0} (hT : 0 < T) {N : ℕ} (hN : 0 < N) {q : ℕ} (hq : 0 < q) (i : ℕ) :
    IndepFun
      (fun ω ↦ (EuclideanSpace.sumEquivProd (parabolicCellVec B T N q i ω)).1 -
        EuclideanSpace.gaussianCondMean 0 (parabolicCellCov T N q)
          (EuclideanSpace.sumEquivProd (parabolicCellVec B T N q i ω)).2)
      (fun ω ↦ (EuclideanSpace.sumEquivProd (parabolicCellVec B T N q i ω)).2) P := by
  convert (hB.hasLaw_parabolicCellVec hT hN hq i).indepFun_gaussianResidual using 1; ext ω k
  simp [EuclideanSpace.gaussianCondMean_def]

/-- **Scalar conditional integral residual independence**:
`ΔI - h' * ∑ j : Fin q, (q + 1 / 2 - (j + 1)) * δW_j` is independent of `(δW_j)_{j : Fin q}`. -/
theorem IsBrownianReal.indepFun_parabolicCoarseInt_sub_condMean (hB : IsBrownianReal B P)
    {T : ℝ≥0} (hT : 0 < T) {N : ℕ} (hN : 0 < N) {q : ℕ} (hq : 0 < q) (i : ℕ) :
    IndepFun
      (fun ω ↦ parabolicCoarseInt B T N i ω -
        ((T : ℝ) / (N * q)) * ∑ j : Fin q,
          ((q : ℝ) + 1 / 2 - ((j : ℝ) + 1)) * parabolicFineInc B T N q i j ω)
      (fun ω (j : Fin q) ↦ parabolicFineInc B T N q i j ω) P := by
  convert (hB.indepFun_parabolicCellResidual hT hN hq i).comp
    (φ := fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1)
    (ψ := fun x : EuclideanSpace ℝ (Fin q) ↦ x.ofLp) (by fun_prop) (by fun_prop) using 1 <;>
    ext ω <;> simp [Function.comp_apply, gaussianCondMean_parabolicCellCov hT hN hq]

end CellConditioning

/-! ### Two-level conditioned parabolic coefficients and law invariance -/

section ConditionedCoefficients

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

/-- Orthogonality weight sum `∑ j : Fin q, (1 + (1 - 2 * (j + 1)) / q) = 0` for `0 < q`. -/
theorem sum_parabolicCondWeight_eq_zero {q : ℕ} (hq : 0 < q) :
    ∑ j : Fin q, (1 + (1 - 2 * ((j : ℝ) + 1)) / q) = 0 := by
  have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ 1 + (1 - 2 * ((j : ℝ) + 1)) / q),
    Finset.sum_congr rfl fun j (_ : j ∈ Finset.range q) ↦ show 1 + (1 - 2 * ((j : ℝ) + 1)) / q =
      ((q : ℝ) - 1 - 2 * (j : ℝ)) / q by field_simp [hq_ne]; ring, ← Finset.sum_div]
  simp_rw [sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul, sum_range_cast_lin]
  field_simp [hq_ne]; ring

/-- Normalization `(3 / q) * ∑ j : Fin q, (1 + (1 - 2 * (j + 1)) / q) ^ 2 + 1 / q ^ 2 = 1`. -/
theorem sum_parabolicCondWeight_sq {q : ℕ} (hq : 0 < q) :
    (3 / (q : ℝ)) * ∑ j : Fin q, (1 + (1 - 2 * ((j : ℝ) + 1)) / q) ^ 2 + 1 / (q : ℝ) ^ 2 = 1 := by
  have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have hsum : 3 * ∑ j ∈ Finset.range q, ((q : ℝ) - 1 - 2 * (j : ℝ)) ^ 2 + q = (q : ℝ) ^ 3 := by
    simp_rw [show ∀ j : ℕ, ((q : ℝ) - 1 - 2 * (j : ℝ)) ^ 2 = ((q : ℝ) - 1) ^ 2 -
        4 * ((q : ℝ) - 1) * (j : ℝ) + 4 * (j : ℝ) ^ 2 from fun _ ↦ by ring,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, sum_range_cast_lin, sum_range_cast_sq]; ring
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ (1 + (1 - 2 * ((j : ℝ) + 1)) / q) ^ 2),
    Finset.sum_congr rfl fun j (_ : j ∈ Finset.range q) ↦ show
      (1 + (1 - 2 * ((j : ℝ) + 1)) / q) ^ 2 = ((q : ℝ) - 1 - 2 * (j : ℝ)) ^ 2 / (q : ℝ) ^ 2 by
      field_simp [hq_ne]; ring, ← Finset.sum_div]
  field_simp [hq_ne]; linarith

/-- Block index bound `i.1 * q + j.1 < N * q` for `i : Fin N` and `j : Fin q`. -/
theorem parabolicFineBlock_lt {N q : ℕ} (i : Fin N) (j : Fin q) : i.val * q + j.val < N * q :=
  (Nat.add_lt_add_left j.isLt (i.val * q)).trans_le
    (by simpa only [Nat.succ_mul] using Nat.mul_le_mul_right q i.isLt)

private lemma fine_block_inj {N q : ℕ} {i₁ i₂ : Fin N} {j₁ j₂ : Fin q}
    (h : i₁.val * q + j₁.val = i₂.val * q + j₂.val) : i₁ = i₂ ∧ j₁ = j₂ := by
  have hi : i₁.val = i₂.val := by
    by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt <;> nlinarith [j₁.isLt, j₂.isLt]
  exact ⟨Fin.ext hi, Fin.ext (by nlinarith)⟩

/-- Conditioned coarse increment coefficient from fine increments `g : Fin (N * q) → Ω → ℝ`. -/
def parabolicCondInc (N q : ℕ) (g : Fin (N * q) → Ω → ℝ) (i : Fin N) (ω : Ω) : ℝ :=
  (∑ j : Fin q, g ⟨i.val * q + j.val, parabolicFineBlock_lt i j⟩ ω) / Real.sqrt q

/-- Definitional expansion of `parabolicCondInc`. -/
theorem parabolicCondInc_def (N q : ℕ) (g : Fin (N * q) → Ω → ℝ) (i : Fin N) :
    parabolicCondInc N q g i = fun ω ↦
      (∑ j : Fin q, g ⟨i.val * q + j.val, parabolicFineBlock_lt i j⟩ ω) / Real.sqrt q := by rfl

/-- Pointwise evaluation of `parabolicCondInc`. -/
@[simp, grind =] theorem parabolicCondInc_apply (N q : ℕ) (g : Fin (N * q) → Ω → ℝ) (i : Fin N)
    (ω : Ω) : parabolicCondInc N q g i ω =
      (∑ j : Fin q, g ⟨i.val * q + j.val, parabolicFineBlock_lt i j⟩ ω) / Real.sqrt q := by rfl

/-- Conditioned coarse parabolic tilt coefficient from fine increments `g` and residual `gHat`. -/
def parabolicCondTilt (N q : ℕ) (g : Fin (N * q) → Ω → ℝ) (gHat : Fin N → Ω → ℝ)
    (i : Fin N) (ω : Ω) : ℝ := (Real.sqrt 3 / Real.sqrt q) *
  ((∑ j : Fin q, (1 + (1 - 2 * ((j : ℝ) + 1)) / q) *
      g ⟨i.val * q + j.val, parabolicFineBlock_lt i j⟩ ω) + gHat i ω / Real.sqrt (3 * q))

/-- Definitional expansion of `parabolicCondTilt`. -/
theorem parabolicCondTilt_def (N q : ℕ) (g : Fin (N * q) → Ω → ℝ) (gHat : Fin N → Ω → ℝ)
    (i : Fin N) : parabolicCondTilt N q g gHat i = fun ω ↦ (Real.sqrt 3 / Real.sqrt q) *
      ((∑ j : Fin q, (1 + (1 - 2 * ((j : ℝ) + 1)) / q) *
          g ⟨i.val * q + j.val, parabolicFineBlock_lt i j⟩ ω) +
        gHat i ω / Real.sqrt (3 * q)) := by rfl

/-- Pointwise evaluation of `parabolicCondTilt`. -/
@[simp, grind =] theorem parabolicCondTilt_apply (N q : ℕ) (g : Fin (N * q) → Ω → ℝ)
    (gHat : Fin N → Ω → ℝ) (i : Fin N) (ω : Ω) :
    parabolicCondTilt N q g gHat i ω = (Real.sqrt 3 / Real.sqrt q) *
      ((∑ j : Fin q, (1 + (1 - 2 * ((j : ℝ) + 1)) / q) *
          g ⟨i.val * q + j.val, parabolicFineBlock_lt i j⟩ ω) +
        gHat i ω / Real.sqrt (3 * q)) := by rfl

/-- Conditioned coarse parabolic tilt coefficient from fine increments `g` and fine tilts `f`. -/
def parabolicCondTiltFull (N q : ℕ) (g f : Fin (N * q) → Ω → ℝ) (i : Fin N) (ω : Ω) : ℝ :=
  (Real.sqrt 3 / Real.sqrt q) * ((∑ j : Fin q, (1 + (1 - 2 * ((j : ℝ) + 1)) / q) *
      g ⟨i.val * q + j.val, parabolicFineBlock_lt i j⟩ ω) +
    (∑ j : Fin q, f ⟨i.val * q + j.val, parabolicFineBlock_lt i j⟩ ω) / (Real.sqrt 3 * q))

/-- Definitional expansion of `parabolicCondTiltFull`. -/
theorem parabolicCondTiltFull_def (N q : ℕ) (g f : Fin (N * q) → Ω → ℝ) (i : Fin N) :
    parabolicCondTiltFull N q g f i = fun ω ↦ (Real.sqrt 3 / Real.sqrt q) *
      ((∑ j : Fin q, (1 + (1 - 2 * ((j : ℝ) + 1)) / q) *
          g ⟨i.val * q + j.val, parabolicFineBlock_lt i j⟩ ω) +
        (∑ j : Fin q, f ⟨i.val * q + j.val, parabolicFineBlock_lt i j⟩ ω) /
          (Real.sqrt 3 * q)) := by rfl

/-- Pointwise evaluation of `parabolicCondTiltFull`. -/
@[simp, grind =] theorem parabolicCondTiltFull_apply (N q : ℕ) (g f : Fin (N * q) → Ω → ℝ)
    (i : Fin N) (ω : Ω) : parabolicCondTiltFull N q g f i ω = (Real.sqrt 3 / Real.sqrt q) *
      ((∑ j : Fin q, (1 + (1 - 2 * ((j : ℝ) + 1)) / q) *
          g ⟨i.val * q + j.val, parabolicFineBlock_lt i j⟩ ω) +
        (∑ j : Fin q, f ⟨i.val * q + j.val, parabolicFineBlock_lt i j⟩ ω) /
          (Real.sqrt 3 * q)) := by rfl

/-- `parabolicCondTiltFull` equals `parabolicCondTilt` at the block average of `f`. -/
theorem parabolicCondTiltFull_eq_parabolicCondTilt (N q : ℕ) (g f : Fin (N * q) → Ω → ℝ)
    (i : Fin N) (ω : Ω) : parabolicCondTiltFull N q g f i ω = parabolicCondTilt N q g
      (fun i' ω' ↦ (∑ j : Fin q, f ⟨i'.val * q + j.val, parabolicFineBlock_lt i' j⟩ ω') /
        Real.sqrt q) i ω := by
  rw [parabolicCondTiltFull_apply, parabolicCondTilt_apply, div_div,
    ← Real.sqrt_mul (Nat.cast_nonneg q), show (q : ℝ) * (3 * q) = 3 * (q : ℝ) ^ 2 by ring,
    Real.sqrt_mul (by norm_num), Real.sqrt_sq (Nat.cast_nonneg q)]

/-- Pathwise Brownian decomposition of `parabolicStdInc W T N i` into fine increments. -/
theorem parabolicCondInc_parabolicStdInc (W : ℝ≥0 → Ω → ℝ) {T : ℝ≥0} (hT : 0 < T)
    {N q : ℕ} (hN : 0 < N) (hq : 0 < q) (i : Fin N) (ω : Ω) :
    parabolicCondInc N q (fun k ω ↦ parabolicStdInc W T (N * q) k ω) i ω =
      parabolicStdInc W T N i ω := by
  have hsqrt : Real.sqrt ((T : ℝ) / (N * q)) * Real.sqrt q = Real.sqrt ((T : ℝ) / N) := by
    rw [← Real.sqrt_mul (by positivity)]; congr 1; field_simp [(Nat.cast_pos.mpr hq).ne']
  rw [parabolicCondInc_apply]; simp only [parabolicStdInc_def, Nat.cast_mul]
  rw [← Finset.sum_div, Fin.sum_univ_eq_sum_range (fun j : ℕ ↦
      W (parabolicGridPt T (N * q) (i.val * q + j + 1)) ω -
        W (parabolicGridPt T (N * q) (i.val * q + j)) ω),
    ← coarseIncrement_eq_sum_fineIncrement W T hq.ne' i.val ω, div_div, hsqrt]

/-- Pathwise Brownian decomposition of `parabolicStdTilt W T N i` via `parabolicCondTiltFull`. -/
theorem parabolicCondTiltFull_parabolicStdCoeffs {W : ℝ≥0 → Ω → ℝ} {T : ℝ≥0} (hT : 0 < T)
    {N q : ℕ} (hN : 0 < N) (hq : 0 < q) (i : Fin N) {ω : Ω}
    (hcont : Continuous (fun u ↦ W u ω)) :
    parabolicCondTiltFull N q (fun k ω ↦ parabolicStdInc W T (N * q) k ω)
        (fun k ω ↦ parabolicStdTilt W T (N * q) k ω) i ω = parabolicStdTilt W T N i ω := by
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have h12 : Real.sqrt 12 = 2 * Real.sqrt 3 := by
    rw [show (12 : ℝ) = 2 ^ 2 * 3 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  have hsqrt : Real.sqrt ((T : ℝ) / (N * q)) * Real.sqrt q = Real.sqrt ((T : ℝ) / N) := by
    rw [← Real.sqrt_mul (by positivity)]; congr 1; field_simp [hq_pos.ne']
  rw [parabolicCondTiltFull_apply, parabolicStdTilt_def]; dsimp only
  rw [coarseTilt_eq_sum_fine hT hN.ne' hq.ne' i.val hcont, h12, ← hsqrt,
    Fin.sum_univ_eq_sum_range (fun j : ℕ ↦
      (1 + (1 - 2 * ((j : ℝ) + 1)) / q) * parabolicStdInc W T (N * q) (i.val * q + j) ω),
    Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ parabolicStdTilt W T (N * q) (i.val * q + j) ω)]
  field_simp [(Real.sqrt_pos.mpr (by positivity : 0 < (T : ℝ) / ((N : ℝ) * q))).ne',
    (Real.sqrt_pos.mpr hq_pos).ne', (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne']

/-- Pathwise Brownian decomposition of `parabolicStdTilt W T N i` via `parabolicCondTilt`. -/
theorem parabolicCondTilt_parabolicStdCoeffs {W : ℝ≥0 → Ω → ℝ} {T : ℝ≥0} (hT : 0 < T)
    {N q : ℕ} (hN : 0 < N) (hq : 0 < q) (i : Fin N) {ω : Ω}
    (hcont : Continuous (fun u ↦ W u ω)) :
    parabolicCondTilt N q (fun k ω ↦ parabolicStdInc W T (N * q) k ω)
        (fun i' ω' ↦ (∑ j : Fin q,
          parabolicStdTilt W T (N * q) (i'.val * q + j.val) ω') / Real.sqrt q) i ω =
      parabolicStdTilt W T N i ω :=
  (parabolicCondTiltFull_eq_parabolicCondTilt N q _ _ i ω).symm.trans
    (parabolicCondTiltFull_parabolicStdCoeffs hT hN hq i hcont)

private lemma memLp_block_sum {N q : ℕ} {X : Fin (N * q) → Ω → ℝ} (hm : ∀ k, MemLp (X k) 2 P)
    (u : Fin q → ℝ) (i : Fin N) : MemLp
      (fun ω ↦ ∑ j : Fin q, u j * X ⟨i.val * q + j.val, parabolicFineBlock_lt i j⟩ ω) 2 P := by
  have h := memLp_finsetSum' (Finset.univ : Finset (Fin q)) fun j _ ↦
    (hm ⟨i.val * q + j.val, parabolicFineBlock_lt i j⟩).const_mul (u j)
  have h' : (∑ j : Fin q, fun ω ↦ u j * X ⟨i.val * q + j.val, parabolicFineBlock_lt i j⟩ ω) =
      fun ω ↦ ∑ j : Fin q, u j * X ⟨i.val * q + j.val, parabolicFineBlock_lt i j⟩ ω :=
    funext fun ω ↦ Finset.sum_apply ω Finset.univ _
  exact h' ▸ h

private lemma cov_block_sum [IsProbabilityMeasure P] {N q : ℕ} {X : Fin (N * q) → Ω → ℝ}
    (hm : ∀ k, MemLp (X k) 2 P) (hcov : ∀ k₁ k₂, cov[X k₁, X k₂; P] = if k₁ = k₂ then 1 else 0)
    (w₁ w₂ : Fin q → ℝ) (i₁ i₂ : Fin N) :
    cov[fun ω ↦ ∑ j : Fin q, w₁ j * X ⟨i₁.val * q + j.val, parabolicFineBlock_lt i₁ j⟩ ω,
      fun ω ↦ ∑ m : Fin q, w₂ m * X ⟨i₂.val * q + m.val, parabolicFineBlock_lt i₂ m⟩ ω; P] =
      if i₁ = i₂ then ∑ j : Fin q, w₁ j * w₂ j else 0 := by
  rw [covariance_fun_sum_fun_sum (fun j ↦ (hm _).const_mul _) (fun m ↦ (hm _).const_mul _)]
  have hterm (j m : Fin q) :
      cov[fun ω ↦ w₁ j * X ⟨i₁.val * q + j.val, parabolicFineBlock_lt i₁ j⟩ ω,
        fun ω ↦ w₂ m * X ⟨i₂.val * q + m.val, parabolicFineBlock_lt i₂ m⟩ ω; P] =
        if i₁ = i₂ ∧ j = m then w₁ j * w₂ j else 0 := by
    have hidx : (⟨i₁.val * q + j.val, parabolicFineBlock_lt i₁ j⟩ : Fin (N * q)) =
        ⟨i₂.val * q + m.val, parabolicFineBlock_lt i₂ m⟩ ↔ i₁ = i₂ ∧ j = m :=
      ⟨fun h ↦ fine_block_inj (Fin.ext_iff.mp h), by rintro ⟨rfl, rfl⟩; rfl⟩
    rw [covariance_const_mul_left, covariance_const_mul_right, hcov]; simp only [hidx]
    split_ifs with h <;> [obtain ⟨_, rfl⟩ := h; simp]; ring
  simp_rw [hterm]; split_ifs with hi
  · subst hi; exact Finset.sum_congr rfl fun j _ ↦ by simp
  · exact Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun m _ ↦ by simp [hi]

private lemma cov_iIndepFun_std {ι : Type*} [DecidableEq ι]
    {w : ι → Ω → ℝ} (hind : iIndepFun w P) (hw : ∀ i, HasLaw (w i) (gaussianReal 0 1) P)
    (i₁ i₂ : ι) : cov[w i₁, w i₂; P] = if i₁ = i₂ then 1 else 0 := by
  have hm (i : ι) : MemLp (w i) 2 P := by simpa using (hw i).memLp (memLp_id_gaussianReal 2)
  rcases eq_or_ne i₁ i₂ with rfl | h
  · simp [covariance_self (hw i₁).aemeasurable, (hw i₁).variance_eq, variance_id_gaussianReal]
  · simp [h, (hind.indepFun h).covariance_eq_zero (hm i₁) (hm i₂)]

/-- Bridge equivalence between `Fin M × Bool` and `Fin M ⊕ Fin M` independence. -/
theorem iIndepFun_sumElim_iff_prod_bool {M : ℕ} (u v : Fin M → Ω → ℝ) :
    iIndepFun (Sum.elim u v) P ↔
      iIndepFun (fun p : Fin M × Bool ↦ if p.2 then u p.1 else v p.1) P := by
  let e : Fin M ⊕ Fin M ≃ Fin M × Bool :=
    { toFun := Sum.elim (fun k ↦ (k, true)) (fun k ↦ (k, false))
      invFun p := if p.2 then Sum.inl p.1 else Sum.inr p.1
      left_inv x := by rcases x with k | k <;> simp
      right_inv p := by rcases p with ⟨k, false | true⟩ <;> simp }
  rw [show Sum.elim u v = fun x ↦ (fun p : Fin M × Bool ↦ if p.2 then u p.1 else v p.1) (e x) by
    ext x ω; rcases x with k | k <;> simp [e]]
  exact ⟨fun h ↦ h.of_precomp e.surjective, fun h ↦ h.precomp e.injective⟩

private lemma iIndepFun_sumElim_blockAvg [IsProbabilityMeasure P] {N q : ℕ} (hq : 0 < q)
    {g f : Fin (N * q) → Ω → ℝ} (hind : iIndepFun (Sum.elim g f) P)
    (hg : ∀ k, HasLaw (g k) (gaussianReal 0 1) P)
    (hf : ∀ k, HasLaw (f k) (gaussianReal 0 1) P) :
    let fHat : Fin N → Ω → ℝ := fun i ω ↦
      (∑ j : Fin q, f ⟨i.val * q + j.val, parabolicFineBlock_lt i j⟩ ω) / Real.sqrt q
    iIndepFun (Sum.elim g fHat) P ∧ ∀ i : Fin N, HasLaw (fHat i) (gaussianReal 0 1) P := by
  intro fHat
  let L : ((Fin (N * q) ⊕ Fin (N * q)) → ℝ) →ₗ[ℝ] ((Fin (N * q) ⊕ Fin N) → ℝ) :=
    { toFun x := Sum.elim (fun k ↦ x (.inl k)) fun i ↦
        (∑ j : Fin q, x (.inr ⟨i.val * q + j.val, parabolicFineBlock_lt i j⟩)) / Real.sqrt q
      map_add' _ _ := by ext (k | i) <;> [rfl; simp [Finset.sum_add_distrib, add_div]]
      map_smul' _ _ := by ext (k | i) <;> [rfl; simp [← Finset.mul_sum, mul_div_assoc]] }
  have hhat_law : HasGaussianLaw (fun ω a ↦ Sum.elim g fHat a ω) P := by
    convert (hind.hasGaussianLaw (by rintro (k | k) <;>
      [exact (hg k).hasGaussianLaw; exact (hf k).hasGaussianLaw])).map L.toContinuousLinearMap
      using 1; ext ω (k | i) <;> rfl
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hm_g (k) : MemLp (g k) 2 P := by simpa using (hg k).memLp (memLp_id_gaussianReal 2)
  have hm_f (k) : MemLp (f k) 2 P := by simpa using (hf k).memLp (memLp_id_gaussianReal 2)
  have hcov_in := cov_iIndepFun_std hind (by rintro (k | k) <;> [exact hg k; exact hf k])
  have hcov_all (a b : Fin (N * q) ⊕ Fin N) :
      cov[Sum.elim g fHat a, Sum.elim g fHat b; P] = if a = b then 1 else 0 := by
    have hcross (k : Fin (N * q)) (i : Fin N) : cov[g k, fHat i; P] = 0 := by
      dsimp only [fHat]
      rw [covariance_fun_div_right, covariance_fun_sum_right (fun j ↦ hm_f _) (hm_g k)]
      simp [show ∀ k', cov[g k, f k'; P] = 0 from
        fun k' ↦ by simpa using hcov_in (.inl k) (.inr k')]
    rcases a with k₁ | i₁ <;> rcases b with k₂ | i₂
    · simpa [Sum.inl.inj_iff] using hcov_in (.inl k₁) (.inl k₂)
    · simpa using hcross k₁ i₂
    · rw [covariance_comm]; simpa using hcross k₂ i₁
    · dsimp only [Sum.elim_inr, fHat]
      have h1 (i : Fin N) :
          (fun ω ↦ ∑ j : Fin q, f ⟨i.val * q + j.val, parabolicFineBlock_lt i j⟩ ω) =
            fun ω ↦ ∑ j : Fin q, (1 : ℝ) * f ⟨i.val * q + j.val, parabolicFineBlock_lt i j⟩ ω :=
        funext fun ω ↦ Finset.sum_congr rfl fun j _ ↦ (one_mul _).symm
      rw [covariance_fun_div_left, covariance_fun_div_right, h1 i₁, h1 i₂, cov_block_sum hm_f
        (fun k₁ k₂ ↦ by simpa using hcov_in (.inr k₁) (.inr k₂)) (fun _ ↦ 1) (fun _ ↦ 1) i₁ i₂]
      simp only [Sum.inr.inj_iff, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]
      split_ifs <;> [rw [div_div, Real.mul_self_sqrt hq_pos.le, div_self hq_pos.ne']; simp]
  refine ⟨hhat_law.iIndepFun_of_covariance_eq_zero fun a b hab ↦
      by simpa [hab] using hcov_all a b,
    fun i ↦ ⟨(hhat_law.eval (.inr i)).aemeasurable, ?_⟩⟩
  change Measure.map (fun ω ↦ Sum.elim g fHat (.inr i) ω) P = gaussianReal 0 1
  rw [(hhat_law.eval (.inr i)).map_eq_gaussianReal,
    show (∫ x, Sum.elim g fHat (.inr i) x ∂P) = 0 by
      dsimp only [Sum.elim_inr, fHat]
      rw [integral_div, integral_finsetSum _ fun j _ ↦ (hm_f _).integrable one_le_two]
      simp [(hf _).integral_eq],
    ← covariance_self (hhat_law.eval (.inr i)).aemeasurable,
    show cov[Sum.elim g fHat (.inr i), Sum.elim g fHat (.inr i); P] = 1 by
      simpa using hcov_all (.inr i) (.inr i), Real.toNNReal_one]

/-- Joint i.i.d. `gaussianReal 0 1` law of `(gStd, gHatStd)` for `IsBrownianReal B P`. -/
theorem IsBrownianReal.iIndepFun_parabolicStdInc_hatTilt (hB : IsBrownianReal B P)
    {T : ℝ≥0} (hT : 0 < T) {N : ℕ} (hN : 0 < N) {q : ℕ} (hq : 0 < q) :
    let gStd : Fin (N * q) → Ω → ℝ := fun k ω ↦ parabolicStdInc B T (N * q) k ω
    let gHatStd : Fin N → Ω → ℝ := fun i ω ↦
      (∑ j : Fin q, parabolicStdTilt B T (N * q) (i.val * q + j.val) ω) / Real.sqrt q
    iIndepFun (Sum.elim gStd gHatStd) P ∧
      (∀ k : Fin (N * q), HasLaw (gStd k) (gaussianReal 0 1) P) ∧
      (∀ i : Fin N, HasLaw (gHatStd i) (gaussianReal 0 1) P) := by
  intro gStd gHatStd; have := (hB.hasLaw_eval 0).isProbabilityMeasure
  have hcoeff := hB.iIndepFun_parabolicStdCoeffs hT (Nat.mul_pos hN hq)
  have havg := iIndepFun_sumElim_blockAvg hq
    ((iIndepFun_sumElim_iff_prod_bool gStd (fun k ω ↦ parabolicStdTilt B T (N * q) k ω)).mpr
      hcoeff.1) (fun k ↦ hcoeff.2 (k, true)) (fun k ↦ hcoeff.2 (k, false))
  exact ⟨havg.1, fun k ↦ hcoeff.2 (k, true), havg.2⟩

/-- Almost-sure Brownian decomposition identity via `parabolicCondTilt`. -/
theorem IsBrownianReal.ae_parabolicCondTilt_eq_parabolicStdTilt (hB : IsBrownianReal B P)
    {T : ℝ≥0} (hT : 0 < T) {N : ℕ} (hN : 0 < N) {q : ℕ} (hq : 0 < q) (i : Fin N) :
    ∀ᵐ ω ∂P, parabolicCondTilt N q (fun k ω ↦ parabolicStdInc B T (N * q) k ω)
        (fun i' ω' ↦ (∑ j : Fin q,
          parabolicStdTilt B T (N * q) (i'.val * q + j.val) ω') / Real.sqrt q) i ω =
      parabolicStdTilt B T N i ω :=
  hB.cont.mono fun _ h ↦ parabolicCondTilt_parabolicStdCoeffs hT hN hq i h

/-- Almost-sure Brownian decomposition identity via `parabolicCondTiltFull`. -/
theorem IsBrownianReal.ae_parabolicCondTiltFull_eq_parabolicStdTilt (hB : IsBrownianReal B P)
    {T : ℝ≥0} (hT : 0 < T) {N : ℕ} (hN : 0 < N) {q : ℕ} (hq : 0 < q) (i : Fin N) :
    ∀ᵐ ω ∂P, parabolicCondTiltFull N q (fun k ω ↦ parabolicStdInc B T (N * q) k ω)
        (fun k ω ↦ parabolicStdTilt B T (N * q) k ω) i ω = parabolicStdTilt B T N i ω :=
  hB.cont.mono fun _ h ↦ parabolicCondTiltFull_parabolicStdCoeffs hT hN hq i h

private lemma hasGaussianLaw_parabolicCondCoeffs {N q : ℕ}
    {g : Fin (N * q) → Ω → ℝ} {gHat : Fin N → Ω → ℝ}
    (hind : iIndepFun (Sum.elim g gHat) P) (hg : ∀ k, HasLaw (g k) (gaussianReal 0 1) P)
    (hgHat : ∀ i, HasLaw (gHat i) (gaussianReal 0 1) P) :
    HasGaussianLaw (fun ω (p : Fin N × Bool) ↦
      (if p.2 then parabolicCondInc N q g p.1 else parabolicCondTilt N q g gHat p.1) ω) P := by
  let L : ((Fin (N * q) ⊕ Fin N) → ℝ) →ₗ[ℝ] ((Fin N × Bool) → ℝ) :=
    { toFun x p := if p.2 then
        (∑ j : Fin q, x (.inl ⟨p.1.val * q + j.val, parabolicFineBlock_lt p.1 j⟩)) / Real.sqrt q
      else (Real.sqrt 3 / Real.sqrt q) * ((∑ j : Fin q, (1 + (1 - 2 * ((j : ℝ) + 1)) / q) *
        x (.inl ⟨p.1.val * q + j.val, parabolicFineBlock_lt p.1 j⟩)) +
        x (.inr p.1) / Real.sqrt (3 * q))
      map_add' x y := by
        ext ⟨i, false | true⟩ <;> [simp [Finset.sum_add_distrib, mul_add, add_div];
          simp [Finset.sum_add_distrib, add_div]]; ring
      map_smul' c x := by
        ext ⟨i, false | true⟩ <;> simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
          Bool.false_eq_true, ↓reduceIte, ← Finset.mul_sum]
        · simp_rw [mul_left_comm _ c _, ← Finset.mul_sum]; ring
        · ring }
  convert (hind.hasGaussianLaw (by rintro (k | i) <;>
    [exact (hg k).hasGaussianLaw; exact (hgHat i).hasGaussianLaw])).map L.toContinuousLinearMap
    using 1; ext ω ⟨i, false | true⟩ <;> simp [L]

/-- Conditioned coefficients `(parabolicCondInc, parabolicCondTilt)` form an `IsGaussianProcess`.
-/
theorem isGaussianProcess_parabolicCondCoeffs (N q : ℕ)
    {g : Fin (N * q) → Ω → ℝ} {gHat : Fin N → Ω → ℝ}
    (hind : iIndepFun (Sum.elim g gHat) P) (hg : ∀ k, HasLaw (g k) (gaussianReal 0 1) P)
    (hgHat : ∀ i, HasLaw (gHat i) (gaussianReal 0 1) P) :
    IsGaussianProcess (fun p : Fin N × Bool ↦
      if p.2 then parabolicCondInc N q g p.1 else parabolicCondTilt N q g gHat p.1) P where
  hasGaussianLaw I := (hasGaussianLaw_parabolicCondCoeffs hind hg hgHat).map
    ({ toFun x p := x p.val, map_add' _ _ := rfl, map_smul' _ _ := rfl } :
      ((Fin N × Bool) → ℝ) →ₗ[ℝ] (I → ℝ)).toContinuousLinearMap

/-- Covariance matrix of conditioned coefficients for independent standard Gaussians `(g, gHat)`.
-/
theorem covariance_parabolicCondCoeffs [IsProbabilityMeasure P] {N q : ℕ} (hq : 0 < q)
    {g : Fin (N * q) → Ω → ℝ} {gHat : Fin N → Ω → ℝ}
    (hind : iIndepFun (Sum.elim g gHat) P) (hg : ∀ k, HasLaw (g k) (gaussianReal 0 1) P)
    (hgHat : ∀ i, HasLaw (gHat i) (gaussianReal 0 1) P) (p p' : Fin N × Bool) :
    cov[if p.2 then parabolicCondInc N q g p.1 else parabolicCondTilt N q g gHat p.1,
      if p'.2 then parabolicCondInc N q g p'.1 else parabolicCondTilt N q g gHat p'.1; P] =
      if p = p' then 1 else 0 := by
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq; have hq_ne : (q : ℝ) ≠ 0 := hq_pos.ne'
  have hm_g (k) : MemLp (g k) 2 P := by simpa using (hg k).memLp (memLp_id_gaussianReal 2)
  have hm_gHat (i) : MemLp (gHat i) 2 P := by
    simpa using (hgHat i).memLp (memLp_id_gaussianReal 2)
  have hcov_all := cov_iIndepFun_std hind (by rintro (k | i) <;> [exact hg k; exact hgHat i])
  have hcov_gg (k₁ k₂) : cov[g k₁, g k₂; P] = if k₁ = k₂ then 1 else 0 := by
    simpa using hcov_all (.inl k₁) (.inl k₂)
  let w : Fin q → ℝ := fun j ↦ 1 + (1 - 2 * ((j : ℝ) + 1)) / q
  let B (u : Fin q → ℝ) (i : Fin N) : Ω → ℝ := fun ω ↦
    ∑ j : Fin q, u j * g ⟨i.val * q + j.val, parabolicFineBlock_lt i j⟩ ω
  let R (i : Fin N) : Ω → ℝ := fun ω ↦ gHat i ω / Real.sqrt (3 * q)
  have hinc (i) : parabolicCondInc N q g i = fun ω ↦ B (fun _ ↦ 1) i ω / Real.sqrt q := by
    ext ω; simp [B]
  have htilt (i) : parabolicCondTilt N q g gHat i = fun ω ↦
      (Real.sqrt 3 / Real.sqrt q) * (B w i + R i) ω := by rfl
  have hm_R (i) : MemLp (R i) 2 P := by
    rw [show R i = fun ω ↦ (Real.sqrt (3 * q))⁻¹ * gHat i ω from
      funext fun ω ↦ by simp [R, div_eq_mul_inv, mul_comm]]
    exact (hm_gHat i).const_mul _
  have hcov_BR (u : Fin q → ℝ) (i₁ i₂ : Fin N) : cov[B u i₁, R i₂; P] = 0 := by
    rw [show R i₂ = fun ω ↦ gHat i₂ ω / Real.sqrt (3 * q) from rfl, covariance_fun_div_right,
      covariance_fun_sum_left (fun j ↦ (hm_g _).const_mul _) (hm_gHat i₂),
      Finset.sum_eq_zero fun j _ ↦ by
        rw [covariance_const_mul_left, show cov[g _, gHat i₂; P] = 0 from by
          simpa using hcov_all (.inl _) (.inr i₂), mul_zero], zero_div]
  have hcov_inc_tilt (i₁ i₂ : Fin N) :
      cov[parabolicCondInc N q g i₁, parabolicCondTilt N q g gHat i₂; P] = 0 := by
    rw [hinc i₁, htilt i₂, covariance_fun_div_left, covariance_const_mul_right,
      covariance_add_right (memLp_block_sum hm_g _ i₁) (memLp_block_sum hm_g w i₂) (hm_R i₂),
      hcov_BR, add_zero, cov_block_sum hm_g hcov_gg _ w i₁ i₂]
    simp [w, sum_parabolicCondWeight_eq_zero hq]
  have hcov_tilt (i₁ i₂ : Fin N) :
      cov[parabolicCondTilt N q g gHat i₁, parabolicCondTilt N q g gHat i₂; P] =
        if i₁ = i₂ then 1 else 0 := by
    have hRR : cov[R i₁, R i₂; P] = (if i₁ = i₂ then 1 else 0) / (3 * (q : ℝ)) := by
      dsimp only [R]; rw [covariance_fun_div_left, covariance_fun_div_right,
        show cov[gHat i₁, gHat i₂; P] = if i₁ = i₂ then 1 else 0 from by
          simpa using hcov_all (.inr i₁) (.inr i₂),
        div_div, Real.mul_self_sqrt (by positivity)]
    rw [htilt i₁, htilt i₂, covariance_const_mul_left, covariance_const_mul_right,
      covariance_add_left (memLp_block_sum hm_g w i₁) (hm_R i₁)
        ((memLp_block_sum hm_g w i₂).add (hm_R i₂)),
      covariance_add_right (memLp_block_sum hm_g w i₁) (memLp_block_sum hm_g w i₂) (hm_R i₂),
      covariance_add_right (hm_R i₁) (memLp_block_sum hm_g w i₂) (hm_R i₂),
      cov_block_sum hm_g hcov_gg w w i₁ i₂, hcov_BR, covariance_comm (R i₁) (B w i₂),
      hcov_BR, hRR]
    by_cases hi : i₁ = i₂
    · subst hi; simp only [↓reduceIte, add_zero, zero_add]
      rw [← mul_assoc, ← sq, div_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt hq_pos.le,
        mul_add]; simp_rw [← sq]
      rw [show (3 / (q : ℝ)) * (1 / (3 * (q : ℝ))) = 1 / (q : ℝ) ^ 2 by field_simp [hq_ne]]
      exact sum_parabolicCondWeight_sq hq
    · simp [hi]
  rcases p with ⟨i₁, false | true⟩ <;> rcases p' with ⟨i₂, false | true⟩
  · simpa [Prod.ext_iff] using hcov_tilt i₁ i₂
  · simp [covariance_comm, hcov_inc_tilt i₂ i₁]
  · simp [hcov_inc_tilt i₁ i₂]
  · simp only [↓reduceIte, Prod.ext_iff, and_true]
    rw [hinc i₁, hinc i₂, covariance_fun_div_left, covariance_fun_div_right,
      cov_block_sum hm_g hcov_gg _ _ i₁ i₂]
    simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]
    split_ifs <;> [rw [div_div, Real.mul_self_sqrt hq_pos.le, div_self hq_ne]; simp]

/-- Joint independence and `gaussianReal 0 1` law of `(parabolicCondInc, parabolicCondTilt)`. -/
theorem iIndepFun_parabolicCondCoeffs [IsProbabilityMeasure P] {N q : ℕ} (hq : 0 < q)
    {g : Fin (N * q) → Ω → ℝ} {gHat : Fin N → Ω → ℝ}
    (hind : iIndepFun (Sum.elim g gHat) P) (hg : ∀ k, HasLaw (g k) (gaussianReal 0 1) P)
    (hgHat : ∀ i, HasLaw (gHat i) (gaussianReal 0 1) P) :
    iIndepFun (fun p : Fin N × Bool ↦
      if p.2 then parabolicCondInc N q g p.1 else parabolicCondTilt N q g gHat p.1) P ∧
      ∀ p : Fin N × Bool,
        HasLaw (if p.2 then parabolicCondInc N q g p.1 else parabolicCondTilt N q g gHat p.1)
          (gaussianReal 0 1) P := by
  have hG := hasGaussianLaw_parabolicCondCoeffs hind hg hgHat
  have hm_g (k) := ((hg k).memLp (memLp_id_gaussianReal 2)).integrable one_le_two
  have hm_gHat (i) := ((hgHat i).memLp (memLp_id_gaussianReal 2)).integrable one_le_two
  refine ⟨hG.iIndepFun_of_covariance_eq_zero fun p p' hpp ↦ by
      simpa [hpp] using covariance_parabolicCondCoeffs hq hind hg hgHat p p',
    fun ⟨i, b⟩ ↦ ⟨(hG.eval (i, b)).aemeasurable, ?_⟩⟩
  rw [(hG.eval (i, b)).map_eq_gaussianReal, ← covariance_self (hG.eval (i, b)).aemeasurable,
    show cov[_, _; P] = 1 by
      simpa using covariance_parabolicCondCoeffs hq hind hg hgHat (i, b) (i, b),
    Real.toNNReal_one]
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, parabolicCondTilt_def,
    parabolicCondInc_def]
  · rw [integral_const_mul, integral_add (integrable_finsetSum _ fun j _ ↦ (hm_g _).const_mul _)
        ((hm_gHat i).div_const _), integral_finsetSum _ fun j _ ↦ (hm_g _).const_mul _,
      integral_div]; simp [integral_const_mul, (hg _).integral_eq, (hgHat i).integral_eq]
  · rw [integral_div, integral_finsetSum _ fun j _ ↦ hm_g _]; simp [(hg _).integral_eq]

private lemma identDistrib_of_iid_std {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'}
    {N : ℕ} {c₁ c₂ : Fin N → Ω → ℝ} {g₀ g₀' : Fin N → Ω' → ℝ}
    (hc : iIndepFun (fun p : Fin N × Bool ↦ if p.2 then c₁ p.1 else c₂ p.1) P ∧
      ∀ p : Fin N × Bool, HasLaw (if p.2 then c₁ p.1 else c₂ p.1) (gaussianReal 0 1) P)
    (hind₀ : iIndepFun (fun p : Fin N × Bool ↦ if p.2 then g₀ p.1 else g₀' p.1) P')
    (hg₀ : ∀ i, HasLaw (g₀ i) (gaussianReal 0 1) P')
    (hg₀' : ∀ i, HasLaw (g₀' i) (gaussianReal 0 1) P') :
    IdentDistrib (fun ω (p : Fin N × Bool) ↦ if p.2 then c₁ p.1 ω else c₂ p.1 ω)
      (fun ω' (p : Fin N × Bool) ↦ if p.2 then g₀ p.1 ω' else g₀' p.1 ω') P P' := by
  convert (hc.1.hasLaw_pi hc.2).identDistrib
      (hind₀.hasLaw_pi fun ⟨i, b⟩ ↦ by cases b <;> simp [hg₀, hg₀']) using 1 <;>
    [ext ω ⟨i, false | true⟩ <;> rfl; ext ω' ⟨i, false | true⟩ <;> rfl]

private lemma identDistrib_unitPath_of_coeffs {Ω' : Type*} {mΩ' : MeasurableSpace Ω'}
    {P' : Measure Ω'} {N : ℕ} {c₁ c₂ : Fin N → Ω → ℝ} {g₀ g₀' : Fin N → Ω' → ℝ}
    (hjoint : IdentDistrib (fun ω (p : Fin N × Bool) ↦ if p.2 then c₁ p.1 ω else c₂ p.1 ω)
      (fun ω' (p : Fin N × Bool) ↦ if p.2 then g₀ p.1 ω' else g₀' p.1 ω') P P') :
    IdentDistrib (fun ω ↦ parabolicUnitPath 0 (fun i ↦ c₁ i ω) (fun i ↦ c₂ i ω))
      (fun ω' ↦ parabolicUnitPath 0 (fun i ↦ g₀ i ω') (fun i ↦ g₀' i ω')) P P' := by
  let Φ : ((Fin N × Bool) → ℝ) → C(unitInterval, ℝ) :=
    fun x ↦ parabolicUnitPath 0 (fun i ↦ x (i, true)) (fun i ↦ x (i, false))
  simpa only [Φ, Function.comp_def, ↓reduceIte, Bool.false_eq_true] using
    hjoint.comp (show Measurable Φ by fun_prop)

/-- **Joint law invariance of `(parabolicCondInc, parabolicCondTilt)`**. -/
theorem identDistrib_parabolicCondCoeffs {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'}
    [IsProbabilityMeasure P] {N q : ℕ} (hq : 0 < q)
    {g : Fin (N * q) → Ω → ℝ} {gHat : Fin N → Ω → ℝ} {g₀ g₀' : Fin N → Ω' → ℝ}
    (hind : iIndepFun (Sum.elim g gHat) P) (hg : ∀ k, HasLaw (g k) (gaussianReal 0 1) P)
    (hgHat : ∀ i, HasLaw (gHat i) (gaussianReal 0 1) P)
    (hind₀ : iIndepFun (fun p : Fin N × Bool ↦ if p.2 then g₀ p.1 else g₀' p.1) P')
    (hg₀ : ∀ i, HasLaw (g₀ i) (gaussianReal 0 1) P')
    (hg₀' : ∀ i, HasLaw (g₀' i) (gaussianReal 0 1) P') :
    IdentDistrib (fun ω (p : Fin N × Bool) ↦
        if p.2 then parabolicCondInc N q g p.1 ω else parabolicCondTilt N q g gHat p.1 ω)
      (fun ω' (p : Fin N × Bool) ↦ if p.2 then g₀ p.1 ω' else g₀' p.1 ω') P P' :=
  identDistrib_of_iid_std (iIndepFun_parabolicCondCoeffs hq hind hg hgHat) hind₀ hg₀ hg₀'

/-- **Path-space law invariance of `parabolicUnitPath 0`** via `parabolicCondTilt`. -/
theorem identDistrib_parabolicUnitPath_parabolicCond {Ω' : Type*} {mΩ' : MeasurableSpace Ω'}
    {P' : Measure Ω'} [IsProbabilityMeasure P] {N q : ℕ} (hq : 0 < q)
    {g : Fin (N * q) → Ω → ℝ} {gHat : Fin N → Ω → ℝ} {g₀ g₀' : Fin N → Ω' → ℝ}
    (hind : iIndepFun (Sum.elim g gHat) P) (hg : ∀ k, HasLaw (g k) (gaussianReal 0 1) P)
    (hgHat : ∀ i, HasLaw (gHat i) (gaussianReal 0 1) P)
    (hind₀ : iIndepFun (fun p : Fin N × Bool ↦ if p.2 then g₀ p.1 else g₀' p.1) P')
    (hg₀ : ∀ i, HasLaw (g₀ i) (gaussianReal 0 1) P')
    (hg₀' : ∀ i, HasLaw (g₀' i) (gaussianReal 0 1) P') :
    IdentDistrib (fun ω ↦ parabolicUnitPath 0 (fun i ↦ parabolicCondInc N q g i ω)
        (fun i ↦ parabolicCondTilt N q g gHat i ω))
      (fun ω' ↦ parabolicUnitPath 0 (fun i ↦ g₀ i ω') (fun i ↦ g₀' i ω')) P P' :=
  identDistrib_unitPath_of_coeffs
    (identDistrib_parabolicCondCoeffs hq hind hg hgHat hind₀ hg₀ hg₀')

/-- Joint independence and `gaussianReal 0 1` marginals for `parabolicCondTiltFull`. -/
theorem iIndepFun_parabolicCondFullCoeffs [IsProbabilityMeasure P] {N q : ℕ} (hq : 0 < q)
    {g f : Fin (N * q) → Ω → ℝ} (hind : iIndepFun (Sum.elim g f) P)
    (hg : ∀ k, HasLaw (g k) (gaussianReal 0 1) P) (hf : ∀ k, HasLaw (f k) (gaussianReal 0 1) P) :
    iIndepFun (fun p : Fin N × Bool ↦
      if p.2 then parabolicCondInc N q g p.1 else parabolicCondTiltFull N q g f p.1) P ∧
      ∀ p : Fin N × Bool,
        HasLaw (if p.2 then parabolicCondInc N q g p.1 else parabolicCondTiltFull N q g f p.1)
          (gaussianReal 0 1) P := by
  let fHat : Fin N → Ω → ℝ := fun i ω ↦
    (∑ j : Fin q, f ⟨i.val * q + j.val, parabolicFineBlock_lt i j⟩ ω) / Real.sqrt q
  have hfHat := iIndepFun_sumElim_blockAvg hq hind hg hf
  have heq (p : Fin N × Bool) : (if p.2 then parabolicCondInc N q g p.1
        else parabolicCondTiltFull N q g f p.1) =
      if p.2 then parabolicCondInc N q g p.1 else parabolicCondTilt N q g fHat p.1 := by
    rcases p with ⟨i, false | true⟩ <;>
      [exact funext (parabolicCondTiltFull_eq_parabolicCondTilt N q g f i); rfl]
  simpa only [heq] using iIndepFun_parabolicCondCoeffs hq hfHat.1 hg hfHat.2

/-- **Joint law invariance for `(parabolicCondInc, parabolicCondTiltFull)`**. -/
theorem identDistrib_parabolicCondFullCoeffs {Ω' : Type*} {mΩ' : MeasurableSpace Ω'}
    {P' : Measure Ω'} [IsProbabilityMeasure P] {N q : ℕ} (hq : 0 < q)
    {g f : Fin (N * q) → Ω → ℝ} {g₀ g₀' : Fin N → Ω' → ℝ} (hind : iIndepFun (Sum.elim g f) P)
    (hg : ∀ k, HasLaw (g k) (gaussianReal 0 1) P) (hf : ∀ k, HasLaw (f k) (gaussianReal 0 1) P)
    (hind₀ : iIndepFun (fun p : Fin N × Bool ↦ if p.2 then g₀ p.1 else g₀' p.1) P')
    (hg₀ : ∀ i, HasLaw (g₀ i) (gaussianReal 0 1) P')
    (hg₀' : ∀ i, HasLaw (g₀' i) (gaussianReal 0 1) P') :
    IdentDistrib (fun ω (p : Fin N × Bool) ↦
        if p.2 then parabolicCondInc N q g p.1 ω else parabolicCondTiltFull N q g f p.1 ω)
      (fun ω' (p : Fin N × Bool) ↦ if p.2 then g₀ p.1 ω' else g₀' p.1 ω') P P' :=
  identDistrib_of_iid_std (iIndepFun_parabolicCondFullCoeffs hq hind hg hf) hind₀ hg₀ hg₀'

/-- **Path-space law invariance for `parabolicUnitPath 0`** via `parabolicCondTiltFull`. -/
theorem identDistrib_parabolicUnitPath_parabolicCondFull {Ω' : Type*} {mΩ' : MeasurableSpace Ω'}
    {P' : Measure Ω'} [IsProbabilityMeasure P] {N q : ℕ} (hq : 0 < q)
    {g f : Fin (N * q) → Ω → ℝ} {g₀ g₀' : Fin N → Ω' → ℝ} (hind : iIndepFun (Sum.elim g f) P)
    (hg : ∀ k, HasLaw (g k) (gaussianReal 0 1) P) (hf : ∀ k, HasLaw (f k) (gaussianReal 0 1) P)
    (hind₀ : iIndepFun (fun p : Fin N × Bool ↦ if p.2 then g₀ p.1 else g₀' p.1) P')
    (hg₀ : ∀ i, HasLaw (g₀ i) (gaussianReal 0 1) P')
    (hg₀' : ∀ i, HasLaw (g₀' i) (gaussianReal 0 1) P') :
    IdentDistrib (fun ω ↦ parabolicUnitPath 0 (fun i ↦ parabolicCondInc N q g i ω)
        (fun i ↦ parabolicCondTiltFull N q g f i ω))
      (fun ω' ↦ parabolicUnitPath 0 (fun i ↦ g₀ i ω') (fun i ↦ g₀' i ω')) P P' :=
  identDistrib_unitPath_of_coeffs
    (identDistrib_parabolicCondFullCoeffs hq hind hg hf hind₀ hg₀ hg₀')

end ConditionedCoefficients

/-! ### Domain-authentic Wiener-space witness -/

section Witness

/-- Canonical Wiener-space witness for two-level parabolic conditioning (`T = 1, N = 2, q = 2`).
-/
theorem exists_gluedWiener_parabolicConditioning_witness :
    let gStd : Fin 4 → (ℕ → C(unitInterval, ℝ)) → ℝ :=
      fun k ω ↦ parabolicStdInc gluedWienerProcess 1 4 k ω
    let gHatStd : Fin 2 → (ℕ → C(unitInterval, ℝ)) → ℝ := fun i ω ↦
      (∑ j : Fin 2, parabolicStdTilt gluedWienerProcess 1 4 (i.val * 2 + j.val) ω) / Real.sqrt 2
    Nontrivial (ℕ → C(unitInterval, ℝ)) ∧
      HasLaw (parabolicCellVec gluedWienerProcess 1 2 2 0)
        (multivariateGaussian 0 (parabolicCellCov 1 2 2)) stdWienerInfinitePi ∧
      condDistrib (fun ω ↦ (EuclideanSpace.sumEquivProd
          (parabolicCellVec gluedWienerProcess 1 2 2 0 ω)).1)
        (fun ω ↦ (EuclideanSpace.sumEquivProd (parabolicCellVec gluedWienerProcess 1 2 2 0 ω)).2)
        stdWienerInfinitePi =ᵐ[stdWienerInfinitePi.map fun ω ↦
          (EuclideanSpace.sumEquivProd (parabolicCellVec gluedWienerProcess 1 2 2 0 ω)).2]
        EuclideanSpace.gaussianCondKernel 0 (parabolicCellCov 1 2 2) ∧
      (iIndepFun (Sum.elim gStd gHatStd) stdWienerInfinitePi ∧
        (∀ k : Fin 4, HasLaw (gStd k) (gaussianReal 0 1) stdWienerInfinitePi) ∧
        (∀ i : Fin 2, HasLaw (gHatStd i) (gaussianReal 0 1) stdWienerInfinitePi)) ∧
      IdentDistrib
        (fun ω ↦ parabolicUnitPath 0 (fun i ↦ parabolicCondInc 2 2 gStd i ω)
          (fun i ↦ parabolicCondTilt 2 2 gStd gHatStd i ω))
        (fun ω ↦ parabolicUnitPath 0 (fun i : Fin 2 ↦ parabolicStdInc gluedWienerProcess 1 2 i ω)
          (fun i : Fin 2 ↦ parabolicStdTilt gluedWienerProcess 1 2 i ω))
        stdWienerInfinitePi stdWienerInfinitePi := by
  have hB := isBrownianReal_gluedWienerProcess; have h2 : (0 : ℕ) < 2 := by decide
  have hdec := hB.iIndepFun_parabolicStdInc_hatTilt zero_lt_one h2 h2
  have h0 := hB.iIndepFun_parabolicStdCoeffs zero_lt_one h2
  refine ⟨inferInstance, hB.hasLaw_parabolicCellVec zero_lt_one h2 h2 0,
    hB.condDistrib_parabolicCell zero_lt_one h2 h2 0, hdec,
    identDistrib_parabolicUnitPath_parabolicCond h2 hdec.1 hdec.2.1 hdec.2.2 h0.1
      (fun i ↦ h0.2 (i, true)) (fun i ↦ h0.2 (i, false))⟩

end Witness

end ProbabilityTheory
