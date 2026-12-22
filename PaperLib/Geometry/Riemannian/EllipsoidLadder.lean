module
public import PaperLib.Geometry.Riemannian.EllipsoidGeometry
public import PaperLib.Geometry.Riemannian.SphereMoments
import Mathlib.Algebra.MvPolynomial.Coeff
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import TauCeti.Analysis.MvPolynomial.Jacobian
/-!
# Complex `so(3)` Ladder Polynomials and Orthonormal Real Spherical Harmonics on `S²`

Explicit `so(3)` ladder construction of complex solid harmonics `solidHarmPoly l k` and normalized
real spherical harmonics `realHarmCos l m`, `realHarmSin l m`, and `realHarmLp l` on `S² ⊂ ℝ³`,
establishing commutators, the angular-momentum Casimir identity, Gaussian/sphere adjointness, exact
`L²(uniformSphereMeasure)` norm recurrences, reflection and planar rotation equivariance, and full
`L²` orthonormality and spanning of `MvPolynomial.sphericalHarmonicLpSubmodule (Fin 3) l` for the
perturbative spectral analysis of ellipsoids (S. Eswarathasan and T. Kolokolnikov, *IMA J. Appl.
Math.* **87**(1), 20--49, 2022, DOI `10.1093/imamat/hxab045`).

## References

* Anandateertha Mangasuli, Aditya Tiwari, *On the eigenvalues of the Laplacian on ellipsoids
  obtained as perturbation of unit sphere*, arXiv:2201.07015 (2022) (source licensed under CC0
  1.0).
-/
@[expose] public section
noncomputable section
open MeasureTheory Metric Module MvPolynomial TauCeti.Probability
open PaperLib.Geometry.Riemannian (coordReflectionSphereIsometry isometry_reflection_coord_sphere)
open scoped ComplexConjugate ContDiff ENNReal InnerProductSpace Manifold Matrix
  RealInnerProductSpace TauCeti
namespace TauCeti.Manifold
local notation "sphMeas" => uniformSphereMeasure EllipsoidAmbient
/-! ### 1. Complex `so(3)` Ladder Operators, Commutators, Casimir, and Solid Harmonics -/
/-- Infinitesimal rotation operator `D_{a,b} P = X_a ∂_b P - X_b ∂_a P` on `ℂ[X_0, X_1, X_2]`. -/
def angMomPoly (a b : Fin 3) : MvPolynomial (Fin 3) ℂ →ₗ[ℂ] MvPolynomial (Fin 3) ℂ :=
  Derivation.toLinearMap
    ((X a : MvPolynomial (Fin 3) ℂ) • pderiv b - (X b : MvPolynomial (Fin 3) ℂ) • pderiv a)
@[scoped simp] private theorem angMomPoly_apply (a b : Fin 3) (P : MvPolynomial (Fin 3) ℂ) :
    angMomPoly a b P = X a * pderiv b P - X b * pderiv a P := by
  simp [angMomPoly]
/-- Lowering differential operator `L_-` on `ℂ[X_0, X_1, X_2]`. -/
def ladderMinusPoly : MvPolynomial (Fin 3) ℂ →ₗ[ℂ] MvPolynomial (Fin 3) ℂ := -angMomPoly 2 0 +
  Complex.I • angMomPoly 2 1
@[scoped simp] private theorem ladderMinusPoly_apply (P : MvPolynomial (Fin 3) ℂ) :
    ladderMinusPoly P = -(X 2 * pderiv 0 P - X 0 * pderiv 2 P) + C Complex.I * (X 2 * pderiv 1 P - X
      1 * pderiv 2 P) := by
  simp [ladderMinusPoly, smul_eq_C_mul]
/-- Raising differential operator `L_+` on `ℂ[X_0, X_1, X_2]`. -/
def ladderPlusPoly : MvPolynomial (Fin 3) ℂ →ₗ[ℂ] MvPolynomial (Fin 3) ℂ := angMomPoly 2 0 +
  Complex.I • angMomPoly 2 1
@[scoped simp] private theorem ladderPlusPoly_apply (P : MvPolynomial (Fin 3) ℂ) :
    ladderPlusPoly P = (X 2 * pderiv 0 P - X 0 * pderiv 2 P) + C Complex.I * (X 2 * pderiv 1 P - X 1
      * pderiv 2 P) := by
  simp [ladderPlusPoly, smul_eq_C_mul]
/-- Axial angular-momentum operator `L_z` on `ℂ[X_0, X_1, X_2]`. -/
def ladderZPoly : MvPolynomial (Fin 3) ℂ →ₗ[ℂ] MvPolynomial (Fin 3) ℂ := (-Complex.I) • angMomPoly 0
  1
@[scoped simp] private theorem ladderZPoly_apply (P : MvPolynomial (Fin 3) ℂ) :
    ladderZPoly P = -C Complex.I * (X 0 * pderiv 1 P - X 1 * pderiv 0 P) := by
  simp [ladderZPoly, smul_eq_C_mul, neg_mul]
/-- Unnormalized complex solid harmonic polynomial `(L_-)^k ((X_0 + i X_1)^l)`. -/
def solidHarmPoly (l k : ℕ) : MvPolynomial (Fin 3) ℂ := (ladderMinusPoly^[k]) ((X 0 + C Complex.I *
  X 1) ^ l)
@[scoped simp] private theorem solidHarmPoly_zero_right (l : ℕ) :
    solidHarmPoly l 0 = (X 0 + C Complex.I * X 1) ^ l := rfl
@[scoped simp] private theorem solidHarmPoly_succ (l k : ℕ) :
    solidHarmPoly l (k + 1) = ladderMinusPoly (solidHarmPoly l k) := Function.iterate_succ_apply'
      ladderMinusPoly k _
/-- Coefficientwise real-part map `ℂ[X_0, X_1, X_2] → ℝ[X_0, X_1, X_2]`. -/
def reMvPoly (P : MvPolynomial (Fin 3) ℂ) : MvPolynomial (Fin 3) ℝ := ∑ s ∈ P.support, monomial s
  (P.coeff s).re
/-- Coefficientwise imaginary-part map `ℂ[X_0, X_1, X_2] → ℝ[X_0, X_1, X_2]`. -/
def imMvPoly (P : MvPolynomial (Fin 3) ℂ) : MvPolynomial (Fin 3) ℝ := ∑ s ∈ P.support, monomial s
  (P.coeff s).im
@[scoped simp] private theorem coeff_reMvPoly (P : MvPolynomial (Fin 3) ℂ) (s : Fin 3 →₀ ℕ) :
    (reMvPoly P).coeff s = (P.coeff s).re := if hs : s ∈ P.support then by simp [reMvPoly, hs]
  else by simp [reMvPoly, hs, notMem_support_iff.mp hs]
@[scoped simp] private theorem coeff_imMvPoly (P : MvPolynomial (Fin 3) ℂ) (s : Fin 3 →₀ ℕ) :
    (imMvPoly P).coeff s = (P.coeff s).im := if hs : s ∈ P.support then by simp [imMvPoly, hs]
  else by simp [imMvPoly, hs, notMem_support_iff.mp hs]
/-- Unique `ℝ`-polynomial real/imaginary decomposition `P = reMvPoly P + i imMvPoly P`. -/
theorem reMvPoly_imMvPoly_decomp (P : MvPolynomial (Fin 3) ℂ) :
    P = map Complex.ofRealHom (reMvPoly P) + C Complex.I * map Complex.ofRealHom (imMvPoly P) ∧ ∀ A
      B : MvPolynomial (Fin 3) ℝ,
        P = map Complex.ofRealHom A + C Complex.I * map Complex.ofRealHom B → reMvPoly P = A ∧
          imMvPoly P = B := ⟨MvPolynomial.ext _ _ fun s ↦ by simp [MvPolynomial.coeff_map, mul_comm
          Complex.I],
    fun _ _ h ↦ ⟨MvPolynomial.ext _ _ fun s ↦ by
          simpa [MvPolynomial.coeff_map] using congrArg (fun R ↦ (R.coeff s).re) h,
        MvPolynomial.ext _ _ fun s ↦ by
          simpa [MvPolynomial.coeff_map] using congrArg (fun R ↦ (R.coeff s).im) h⟩⟩
private theorem eval_ofReal_eq_re_add_I_im (x : Fin 3 → ℝ) (P : MvPolynomial (Fin 3) ℂ) :
    eval (fun i ↦ (x i : ℂ)) P = (eval x (reMvPoly P) : ℂ) + (eval x (imMvPoly P) : ℂ) * Complex.I
      := by
  have hm (Q : MvPolynomial (Fin 3) ℝ) :
      eval (fun i ↦ (x i : ℂ)) (map Complex.ofRealHom Q) = (eval x Q : ℂ) := (eval_map
        Complex.ofRealHom _ Q).trans
      (eval₂_comp_left Complex.ofRealHom (RingHom.id ℝ) x Q).symm
  conv_lhs => rw [(reMvPoly_imMvPoly_decomp P).1]
  simp only [map_add, map_mul, eval_C, hm, mul_comm Complex.I]
private theorem C_I_sq : (C Complex.I : MvPolynomial (Fin 3) ℂ) * C Complex.I = -1 := by
  rw [← map_mul, Complex.I_mul_I, map_neg, map_one]
private theorem C_I_pow_add_one : (C Complex.I : MvPolynomial (Fin 3) ℂ) ^ 2 + 1 = 0 := by
  rw [sq, C_I_sq, neg_add_cancel]
private theorem pderiv_X_fin3 (a b : Fin 3) :
    pderiv a (X b : MvPolynomial (Fin 3) ℂ) = if b = a then 1 else 0 := if hba : b = a then by simp
      [hba]
  else by rw [pderiv_X, Pi.single_eq_of_ne hba, ite_eq_right hba]
private theorem pderiv_eq_zero_of_homog_zero {R : Type*} [CommSemiring R]
    {P : MvPolynomial (Fin 3) R} (hP : P.IsHomogeneous 0) (a : Fin 3) : pderiv a P = 0 := by
  rw [← totalDegree_zero_iff_isHomogeneous, totalDegree_eq_zero_iff_eq_C] at hP
  rw [hP, pderiv_C]
private theorem isHomogeneous_angMom {R : Type*} [CommRing R] {l : ℕ} {P : MvPolynomial (Fin 3) R}
    (hP : P.IsHomogeneous l) (a b : Fin 3) :
    (X a * pderiv b P - X b * pderiv a P).IsHomogeneous l := by
  rcases eq_or_ne l 0 with rfl | hl
  · rw [pderiv_eq_zero_of_homog_zero hP, pderiv_eq_zero_of_homog_zero hP, mul_zero, mul_zero,
      sub_self]
    exact isHomogeneous_zero (Fin 3) R 0
  · have h (i j : Fin 3) : (X i * pderiv j P).IsHomogeneous l := by
      simpa [Nat.add_sub_cancel' (Nat.one_le_iff_ne_zero.mpr hl)] using (isHomogeneous_X R i).mul
        (hP.pderiv (i := j))
    exact (h a b).sub (h b a)
private theorem laplacian_pderiv_comm {R : Type*} [CommSemiring R] (a : Fin 3)
    (P : MvPolynomial (Fin 3) R) : laplacian (pderiv a P) = pderiv a (laplacian P) := by
  rw [laplacian_apply, laplacian_apply, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [pderiv_comm i a P, pderiv_comm i a (pderiv i P)]
private theorem pderiv_pow_fin3 (a : Fin 3) (Q : MvPolynomial (Fin 3) ℂ) (l : ℕ) :
    pderiv a (Q ^ l) = (l : MvPolynomial (Fin 3) ℂ) * Q ^ (l - 1) * pderiv a Q := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [pow_succ, pderiv_mul, ih]
    cases l with
    | zero => simp
    | succ m =>
      rw [Nat.add_sub_cancel, Nat.add_sub_cancel, pow_succ]
      push_cast
      ring
/-- Homogeneity, harmonicity, and real/imaginary `harmonicSubmodule` membership of `solidHarmPoly`.
-/
theorem solidHarmPoly_homog_laplacian_mem (l k : ℕ) :
    (solidHarmPoly l k).IsHomogeneous l ∧ laplacian (solidHarmPoly l k) = 0 ∧ reMvPoly
      (solidHarmPoly l k) ∈ harmonicSubmodule (Fin 3) ℝ l ∧ imMvPoly (solidHarmPoly l k) ∈
      harmonicSubmodule (Fin 3) ℝ l := by
  have hhom : (solidHarmPoly l k).IsHomogeneous l := by
    induction k with
    | zero =>
      simpa using ((isHomogeneous_X ℂ (0 : Fin 3)).add
        ((isHomogeneous_X ℂ (1 : Fin 3)).C_mul Complex.I)).pow l
    | succ j ih =>
      rw [solidHarmPoly_succ, ladderMinusPoly_apply]
      exact (isHomogeneous_angMom ih 2 0).neg.add ((isHomogeneous_angMom ih 2 1).C_mul Complex.I)
  have hlap_all (j : ℕ) : laplacian (solidHarmPoly l j) = 0 := by
    have hmul (c d : Fin 3) (P : MvPolynomial (Fin 3) ℂ) :
        laplacian (X c * pderiv d P) = 2 * pderiv c (pderiv d P) + X c * pderiv d (laplacian P) :=
          by
      rw [laplacian_mul, laplacian_X, zero_mul, zero_add, laplacian_pderiv_comm,
        Finset.sum_eq_single c (fun i _ hic ↦ by rw [pderiv_X_of_ne hic.symm, zero_mul])
          (fun hc ↦ False.elim (hc (Finset.mem_univ c))), pderiv_X_self, one_mul]
    have hang (a b : Fin 3) (P : MvPolynomial (Fin 3) ℂ) :
        laplacian (X a * pderiv b P - X b * pderiv a P) = X a * pderiv b (laplacian P) - X b *
          pderiv a (laplacian P) := by
      rw [map_sub, hmul a b, hmul b a, pderiv_comm b a P]
      ring
    have hCI (Q : MvPolynomial (Fin 3) ℂ) : laplacian (C Complex.I * Q) = C Complex.I * laplacian Q
      := by
      simp only [laplacian_apply, Finset.mul_sum, pderiv_C_mul]
    induction j with
    | zero =>
      have hp1 (m : ℕ) :
          pderiv 1 ((X 0 + C Complex.I * X 1 : MvPolynomial (Fin 3) ℂ) ^ m) = C Complex.I * pderiv 0
            ((X 0 + C Complex.I * X 1) ^ m) := by
        rw [pderiv_pow_fin3, pderiv_pow_fin3]
        simp only [map_add, pderiv_C_mul, pderiv_X_fin3, Fin.isValue, Fin.reduceEq, ↓reduceIte,
          mul_one, mul_zero, zero_add, add_zero]
        ring
      rw [solidHarmPoly_zero_right, laplacian_apply, Fin.sum_univ_three, hp1, pderiv_C_mul,
        pderiv_comm 1 0, hp1, pderiv_C_mul, ← mul_assoc, C_I_sq, neg_one_mul, add_neg_cancel,
        zero_add, pderiv_pow_fin3]
      simp only [map_add, pderiv_C_mul, pderiv_X_fin3, Fin.isValue, Fin.reduceEq, ↓reduceIte,
        mul_zero, add_zero, map_zero]
    | succ j ih =>
      rw [solidHarmPoly_succ, ladderMinusPoly_apply, map_add, map_neg, hCI, hang 2 0, hang 2 1, ih]
      simp
  have hlap := hlap_all k
  have hsplit :
      laplacian (solidHarmPoly l k) = map Complex.ofRealHom (laplacian (reMvPoly (solidHarmPoly l
        k))) + C Complex.I * map Complex.ofRealHom (laplacian (imMvPoly (solidHarmPoly l k))) := by
    conv_lhs => rw [(reMvPoly_imMvPoly_decomp (solidHarmPoly l k)).1]
    simp only [laplacian_apply, map_add, map_sum, Finset.mul_sum, pderiv_C_mul, pderiv_map]
  obtain ⟨hre0, him0⟩ := (reMvPoly_imMvPoly_decomp 0).2 _ _ (hlap.symm.trans hsplit)
  exact ⟨hhom, hlap,
    mem_harmonicSubmodule_iff.mpr ⟨fun s hs ↦ hhom fun h0 ↦ hs (by simp [h0]),
      hre0.symm.trans (by simp [reMvPoly])⟩,
    mem_harmonicSubmodule_iff.mpr ⟨fun s hs ↦ hhom fun h0 ↦ hs (by simp [h0]),
      him0.symm.trans (by simp [imMvPoly])⟩⟩
/-- `so(3)` ladder commutators `[L_+, L_-] = 2 • L_z` and `[L_z, L_-] = -L_-`. -/
theorem comm_ladderPlusPoly_and_Z_ladderMinusPoly (P : MvPolynomial (Fin 3) ℂ) :
    ladderPlusPoly (ladderMinusPoly P) - ladderMinusPoly (ladderPlusPoly P) = (2 : ℂ) • ladderZPoly
      P ∧ ladderZPoly (ladderMinusPoly P) - ladderMinusPoly (ladderZPoly P) = -ladderMinusPoly P :=
      ⟨by
    simp only [ladderPlusPoly_apply, ladderMinusPoly_apply, ladderZPoly_apply, smul_eq_C_mul,
      map_ofNat, map_add, map_sub, map_neg, pderiv_mul, pderiv_C, pderiv_X_fin3, Fin.isValue,
      Fin.reduceEq, ↓reduceIte, one_mul, zero_mul, zero_add, pderiv_comm 1 0 P, pderiv_comm 2 0 P,
      pderiv_comm 2 1 P]
    ring,
   by
    simp only [ladderZPoly_apply, ladderMinusPoly_apply, map_add, map_sub, map_neg, neg_mul,
      pderiv_mul, pderiv_C, pderiv_X_fin3, Fin.isValue, Fin.reduceEq, ↓reduceIte, one_mul, zero_mul,
      zero_add, pderiv_comm 1 0 P, pderiv_comm 2 0 P, pderiv_comm 2 1 P]
    linear_combination (X 0 * pderiv 2 P - X 2 * pderiv 0 P) * C_I_pow_add_one⟩
/-- Casimir `(D_{0,1}² + D_{1,2}² + D_{2,0}²) P = -(l (l + 1)) • P` on harmonic degree `l`. -/
theorem casimir_angMomPoly_eq_neg_mul {l : ℕ} {P : MvPolynomial (Fin 3) ℂ}
    (hP : P.IsHomogeneous l) (hΔ : laplacian P = 0) :
    angMomPoly 0 1 (angMomPoly 0 1 P) + angMomPoly 1 2 (angMomPoly 1 2 P) + angMomPoly 2 0
      (angMomPoly 2 0 P) = (-((l : ℂ) * ((l : ℂ) + 1))) • P := by
  have hlap0 : pderiv 0 (pderiv 0 P) + pderiv 1 (pderiv 1 P) + pderiv 2 (pderiv 2 P) = 0 := by
    simpa [laplacian_apply, Fin.sum_univ_three] using hΔ
  have hE :
      X 0 * pderiv 0 P + X 1 * pderiv 1 P + X 2 * pderiv 2 P = (l : MvPolynomial (Fin 3) ℂ) * P :=
        by
    simpa [Fin.sum_univ_three, nsmul_eq_mul] using hP.sum_X_mul_pderiv
  have hE2 (j : Fin 3) :
      X 0 * pderiv 0 (pderiv j P) + X 1 * pderiv 1 (pderiv j P) + X 2 * pderiv 2 (pderiv j P) = ((l
        : MvPolynomial (Fin 3) ℂ) - 1) * pderiv j P := by
    rcases eq_or_ne l 0 with rfl | hl
    · simp [pderiv_eq_zero_of_homog_zero hP]
    · have he := (hP.pderiv (i := j)).sum_X_mul_pderiv
      rw [Fin.sum_univ_three, nsmul_eq_mul, Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hl),
        Nat.cast_one] at he
      exact he
  have h0 := hE2 0
  have h1 := hE2 1
  have h2 := hE2 2
  rw [pderiv_comm 1 0 P, pderiv_comm 2 0 P] at h0
  rw [pderiv_comm 2 1 P] at h1
  rw [smul_eq_C_mul, map_neg, map_mul, map_add, map_natCast, map_one]
  simp only [angMomPoly_apply, map_sub, pderiv_mul, pderiv_X_fin3, Fin.isValue, Fin.reduceEq,
    ↓reduceIte, one_mul, zero_mul, zero_add, pderiv_comm 1 0 P, pderiv_comm 2 0 P,
    pderiv_comm 2 1 P]
  linear_combination (X 0 ^ 2 + X 1 ^ 2 + X 2 ^ 2) * hlap0 - X 0 * h0 - X 1 * h1 - X 2 * h2 - ((l :
    MvPolynomial (Fin 3) ℂ) + 1) * hE
/-- Commutators of `ladderMinusPoly` with `∂_- = ∂_0 - i ∂_1`, `∂_2`, and `∂_+ = ∂_0 + i ∂_1`. -/
theorem comm_ladderMinusPoly_pderiv (P : MvPolynomial (Fin 3) ℂ) :
    ladderMinusPoly (pderiv 0 P - C Complex.I * pderiv 1 P) = pderiv 0 (ladderMinusPoly P) - C
      Complex.I * pderiv 1 (ladderMinusPoly P) ∧ ladderMinusPoly (pderiv 2 P) - pderiv 2
      (ladderMinusPoly P) = pderiv 0 P - C Complex.I * pderiv 1 P ∧ ladderMinusPoly (pderiv 0 P + C
      Complex.I * pderiv 1 P) - (pderiv 0 (ladderMinusPoly P) + C Complex.I * pderiv 1
      (ladderMinusPoly P)) = -(2 : MvPolynomial (Fin 3) ℂ) * pderiv 2 P := ⟨by
    simp only [ladderMinusPoly_apply, map_add, map_sub, map_neg, pderiv_mul, pderiv_C,
      pderiv_X_fin3, Fin.isValue, Fin.reduceEq, ↓reduceIte, one_mul, zero_mul, zero_add,
      pderiv_comm 1 0 P, pderiv_comm 2 0 P, pderiv_comm 2 1 P]
    linear_combination (-pderiv 2 P) * C_I_pow_add_one,
   by
    simp only [ladderMinusPoly_apply, map_add, map_sub, map_neg, pderiv_mul, pderiv_C,
      pderiv_X_fin3, Fin.isValue, Fin.reduceEq, ↓reduceIte, one_mul, zero_mul, zero_add,
      pderiv_comm 2 0 P, pderiv_comm 2 1 P]
    ring,
   by
    simp only [ladderMinusPoly_apply, map_add, map_sub, map_neg, pderiv_mul, pderiv_C,
      pderiv_X_fin3, Fin.isValue, Fin.reduceEq, ↓reduceIte, one_mul, zero_mul, zero_add,
      pderiv_comm 1 0 P, pderiv_comm 2 0 P, pderiv_comm 2 1 P]
    linear_combination (pderiv 2 P) * C_I_pow_add_one⟩
private theorem ladderZPoly_solidHarmPoly (l k : ℕ) :
    ladderZPoly (solidHarmPoly l k) = ((l : ℂ) - (k : ℂ)) • solidHarmPoly l k := by
  induction k with
  | zero =>
    rw [solidHarmPoly_zero_right, Nat.cast_zero, sub_zero, ladderZPoly_apply, pderiv_pow_fin3,
      pderiv_pow_fin3, smul_eq_C_mul, map_natCast]
    cases l with
    | zero => simp
    | succ m =>
      simp only [map_add, pderiv_C_mul, pderiv_X_fin3, Fin.isValue, Fin.reduceEq, ↓reduceIte,
        mul_one, mul_zero, zero_add, add_zero, Nat.add_sub_cancel, pow_succ, Nat.cast_add,
        Nat.cast_one]
      linear_combination
        (-X 0 * ((m : MvPolynomial (Fin 3) ℂ) + 1) * (X 0 + C Complex.I * X 1) ^ m) *
          C_I_pow_add_one
  | succ k ih =>
    rw [solidHarmPoly_succ, sub_eq_iff_eq_add.mp (comm_ladderPlusPoly_and_Z_ladderMinusPoly _).2,
      ih, map_smul, ← neg_one_smul ℂ (ladderMinusPoly (solidHarmPoly l k)), ← add_smul]
    exact congrArg (· • _) (by
      push_cast
      ring)
/-- At `k = l` (`m = 0`), `solidHarmPoly l l` is annihilated by `ladderZPoly`. -/
@[scoped simp] theorem ladderZPoly_solidHarmPoly_self (l : ℕ) :
    ladderZPoly (solidHarmPoly l l) = 0 := by
  rw [ladderZPoly_solidHarmPoly, sub_self, zero_smul]
private theorem ladderPlusPoly_solidHarmPoly_zero (l : ℕ) :
    ladderPlusPoly (solidHarmPoly l 0) = 0 := by
  rw [solidHarmPoly_zero_right, ladderPlusPoly_apply, pderiv_pow_fin3, pderiv_pow_fin3,
    pderiv_pow_fin3]
  simp only [map_add, pderiv_C_mul, pderiv_X_fin3, Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_one,
    mul_zero, add_zero, zero_add, sub_zero]
  linear_combination
    (X 2 * (l : MvPolynomial (Fin 3) ℂ) * (X 0 + C Complex.I * X 1) ^ (l - 1)) * C_I_pow_add_one
private theorem ladderPlusPoly_solidHarmPoly_succ (l k : ℕ) :
    ladderPlusPoly (solidHarmPoly l (k + 1)) = (((k + 1 : ℕ) : ℂ) * (2 * (l : ℂ) - (k : ℂ))) •
      solidHarmPoly l k := by
  induction k with
  | zero =>
    rw [solidHarmPoly_succ, sub_eq_iff_eq_add.mp (comm_ladderPlusPoly_and_Z_ladderMinusPoly _).1,
      ladderPlusPoly_solidHarmPoly_zero, map_zero, add_zero, ladderZPoly_solidHarmPoly]
    simp [smul_smul]
  | succ k ih =>
    rw [solidHarmPoly_succ l (k + 1),
      sub_eq_iff_eq_add.mp (comm_ladderPlusPoly_and_Z_ladderMinusPoly _).1, ih, map_smul,
      ladderZPoly_solidHarmPoly, ← solidHarmPoly_succ l k, smul_smul, ← add_smul]
    exact congrArg (· • _) (by
      push_cast
      ring)
/-- Actions of `∂_-`, `∂_2`, and `∂_+` on `solidHarmPoly l k`. -/
theorem pderiv_solidHarmPoly (l k : ℕ) :
    pderiv 0 (solidHarmPoly l k) - C Complex.I * pderiv 1 (solidHarmPoly l k) = (2 * (l : ℂ)) •
      solidHarmPoly (l - 1) k ∧ pderiv 2 (solidHarmPoly l k) = (-(2 * (l : ℂ) * (k : ℂ))) •
      solidHarmPoly (l - 1) (k - 1) ∧ pderiv 0 (solidHarmPoly l k) + C Complex.I * pderiv 1
      (solidHarmPoly l k) = (-(2 * (l : ℂ) * (k : ℂ) * ((k : ℂ) - 1))) • solidHarmPoly (l - 1) (k -
      2) := by
  have hm (j : ℕ) :
      pderiv 0 (solidHarmPoly l j) - C Complex.I * pderiv 1 (solidHarmPoly l j) = (2 * (l : ℂ)) •
        solidHarmPoly (l - 1) j := by
    induction j with
    | zero =>
      rw [solidHarmPoly_zero_right, solidHarmPoly_zero_right, pderiv_pow_fin3, pderiv_pow_fin3,
        smul_eq_C_mul, map_mul, map_ofNat, map_natCast]
      simp only [map_add, pderiv_C_mul, pderiv_X_fin3, Fin.isValue, Fin.reduceEq, ↓reduceIte,
        mul_one, mul_zero, add_zero, zero_add]
      linear_combination
        (-((l : MvPolynomial (Fin 3) ℂ) * (X 0 + C Complex.I * X 1) ^ (l - 1))) * C_I_pow_add_one
    | succ j ih =>
      rw [solidHarmPoly_succ, ← (comm_ladderMinusPoly_pderiv _).1, ih, map_smul,
        ← solidHarmPoly_succ]
  have h2 (j : ℕ) :
      pderiv 2 (solidHarmPoly l j) = (-(2 * (l : ℂ) * (j : ℂ))) • solidHarmPoly (l - 1) (j - 1) :=
        by
    induction j with
    | zero =>
      rw [solidHarmPoly_zero_right, pderiv_pow_fin3]
      simp only [map_add, pderiv_C_mul, pderiv_X_fin3, Fin.isValue, Fin.reduceEq, ↓reduceIte,
        mul_zero, add_zero, Nat.cast_zero, neg_zero, zero_smul]
    | succ j ih =>
      have hcomm :
          pderiv 2 (ladderMinusPoly (solidHarmPoly l j)) = ladderMinusPoly (pderiv 2 (solidHarmPoly
            l j)) - (pderiv 0 (solidHarmPoly l j) - C Complex.I * pderiv 1 (solidHarmPoly l j)) :=
            by
        linear_combination -(comm_ladderMinusPoly_pderiv (solidHarmPoly l j)).2.1
      rw [solidHarmPoly_succ, hcomm, ih, map_smul, hm, Nat.add_sub_cancel]
      cases j with
      | zero => simp [neg_smul]
      | succ i =>
        rw [Nat.add_sub_cancel, ← solidHarmPoly_succ, ← sub_smul]
        exact congrArg (· • _) (by
          push_cast
          ring)
  refine ⟨hm k, h2 k, ?_⟩
  induction k with
  | zero =>
    rw [solidHarmPoly_zero_right, pderiv_pow_fin3, pderiv_pow_fin3]
    simp only [map_add, pderiv_C_mul, pderiv_X_fin3, Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_one,
      mul_zero, add_zero, zero_add, Nat.cast_zero, zero_mul, neg_zero, zero_smul]
    linear_combination
      ((l : MvPolynomial (Fin 3) ℂ) * (X 0 + C Complex.I * X 1) ^ (l - 1)) * C_I_pow_add_one
  | succ k ih =>
    have heq :
        pderiv 0 (ladderMinusPoly (solidHarmPoly l k)) + C Complex.I * pderiv 1 (ladderMinusPoly
          (solidHarmPoly l k)) = ladderMinusPoly
            (pderiv 0 (solidHarmPoly l k) + C Complex.I * pderiv 1 (solidHarmPoly l k)) + 2 * pderiv
              2 (solidHarmPoly l k) := by
      linear_combination -(comm_ladderMinusPoly_pderiv (solidHarmPoly l k)).2.2
    rw [solidHarmPoly_succ, heq, ih, map_smul, h2]
    rcases eq_or_ne k 0 with rfl | hk0
    · simp
    · rcases eq_or_ne k 1 with rfl | hk1
      · simp only [Nat.cast_one, sub_self, mul_zero, neg_zero, zero_smul, zero_add, mul_one,
          Nat.sub_self, solidHarmPoly_zero_right, Nat.reduceAdd, smul_eq_C_mul, map_neg, map_mul,
          map_ofNat, map_natCast, map_sub, map_one, Nat.cast_ofNat]
        ring
      · obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
        rw [Nat.add_sub_cancel, show j + 2 - 1 = j + 1 from rfl,
          show j + 2 + 1 - 2 = j + 1 from rfl, ← solidHarmPoly_succ (l - 1) j, smul_eq_C_mul,
          smul_eq_C_mul, smul_eq_C_mul]
        simp only [map_neg, map_mul, map_sub, map_add, map_ofNat, map_natCast, map_one,
          Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
        ring
/-! ### 2. Sphere Pairings, Gaussian Integration by Parts, Adjointness, and Norm Recurrences -/
private theorem integrable_sphereEval_mul (P Q : MvPolynomial (Fin 3) ℝ) :
    Integrable (fun u : UnitSphereTwo ↦ sphereEval P u * sphereEval Q u) sphMeas := ((sphereEval
      P).continuous.mul (sphereEval Q).continuous).integrable_of_hasCompactSupport
    (.of_compactSpace _)
private def rSphereInner : MvPolynomial (Fin 3) ℝ →ₗ[ℝ] MvPolynomial (Fin 3) ℝ →ₗ[ℝ] ℝ where
  toFun P := {
    toFun Q := ∫ u : UnitSphereTwo, sphereEval P u * sphereEval Q u ∂sphMeas
    map_add' A B := (integral_congr_ae (.of_forall fun _ ↦ by simp [mul_add])).trans
      (integral_add (integrable_sphereEval_mul P A) (integrable_sphereEval_mul P B))
    map_smul' c A := (integral_congr_ae (.of_forall fun _ ↦ by simp [mul_left_comm])).trans
      (integral_const_mul c _) }
  map_add' A B := LinearMap.ext fun Q ↦ (integral_congr_ae (.of_forall fun _ ↦ by
    simp [add_mul])).trans
      (integral_add (integrable_sphereEval_mul A Q) (integrable_sphereEval_mul B Q))
  map_smul' c A := LinearMap.ext fun Q ↦ (integral_congr_ae (.of_forall fun _ ↦ by
    simp [mul_assoc])).trans (integral_const_mul c _)
private theorem rSphereInner_comm (P Q : MvPolynomial (Fin 3) ℝ) :
    rSphereInner P Q = rSphereInner Q P := integral_congr_ae (.of_forall fun _ ↦ mul_comm _ _)
private theorem re_im_smul (c : ℂ) (A : MvPolynomial (Fin 3) ℂ) :
    reMvPoly (c • A) = c.re • reMvPoly A - c.im • imMvPoly A ∧ imMvPoly (c • A) = c.re • imMvPoly A
      + c.im • reMvPoly A := (reMvPoly_imMvPoly_decomp (c • A)).2 _ _ (by
    conv_lhs => rw [smul_eq_C_mul, (reMvPoly_imMvPoly_decomp A).1, ← Complex.re_add_im c]
    simp only [smul_eq_C_mul, map_add, map_sub, map_mul, map_C]
    exact (by
      linear_combination
        (C (c.im : ℂ) : MvPolynomial (Fin 3) ℂ) * map Complex.ofRealHom (imMvPoly A) * (by rw [←
          map_mul, Complex.I_mul_I, map_neg, map_one] :
            (C Complex.I : MvPolynomial (Fin 3) ℂ) * C Complex.I = -1)))
private def cSphereInner : MvPolynomial (Fin 3) ℂ →ₗ⋆[ℂ] MvPolynomial (Fin 3) ℂ →ₗ[ℂ] ℂ where
  toFun P := {
    toFun Q := ((rSphereInner (reMvPoly P) (reMvPoly Q) + rSphereInner (imMvPoly P) (imMvPoly Q) :
      ℝ) : ℂ) + ((rSphereInner (reMvPoly P) (imMvPoly Q) - rSphereInner (imMvPoly P) (reMvPoly Q) :
      ℝ) : ℂ) * Complex.I
    map_add' A B := by
      have hre := (reMvPoly_imMvPoly_decomp (A + B)).2 (reMvPoly A + reMvPoly B)
        (imMvPoly A + imMvPoly B) (by
          conv_lhs => rw [(reMvPoly_imMvPoly_decomp A).1, (reMvPoly_imMvPoly_decomp B).1]
          simp only [map_add]
          ring)
      rw [hre.1, hre.2]
      simp only [map_add, Complex.ofReal_add, Complex.ofReal_sub]
      ring
    map_smul' c A := by
      rw [(re_im_smul c A).1, (re_im_smul c A).2, RingHom.id_apply]
      conv_rhs => rw [← Complex.re_add_im c]
      simp only [map_add, map_sub, map_smul, smul_eq_mul, Complex.ofReal_add, Complex.ofReal_sub,
        Complex.ofReal_mul]
      linear_combination
        (c.im : ℂ) * ((rSphereInner (reMvPoly P) (imMvPoly A) : ℂ) - (rSphereInner (imMvPoly P)
          (reMvPoly A) : ℂ)) * (-Complex.I_sq) }
  map_add' A B := LinearMap.ext fun Q ↦ by
    have hre := (reMvPoly_imMvPoly_decomp (A + B)).2 (reMvPoly A + reMvPoly B)
      (imMvPoly A + imMvPoly B) (by
        conv_lhs => rw [(reMvPoly_imMvPoly_decomp A).1, (reMvPoly_imMvPoly_decomp B).1]
        simp only [map_add]
        ring)
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
    rw [hre.1, hre.2]
    simp only [map_add, LinearMap.add_apply, Complex.ofReal_add, Complex.ofReal_sub]
    ring
  map_smul' c A := LinearMap.ext fun Q ↦ by
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply]
    rw [(re_im_smul c A).1, (re_im_smul c A).2,
      show starRingEnd ℂ c = (c.re : ℂ) - (c.im : ℂ) * Complex.I by
        conv_lhs => rw [← Complex.re_add_im c]
        rw [map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I]
        ring]
    simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.smul_apply, smul_eq_mul, Complex.ofReal_add, Complex.ofReal_sub,
      Complex.ofReal_mul]
    linear_combination
      -(c.im : ℂ) * ((rSphereInner (reMvPoly A) (imMvPoly Q) : ℂ) - (rSphereInner (imMvPoly A)
        (reMvPoly Q) : ℂ)) * (-Complex.I_sq)
private theorem cSphereInner_eq_integral (P Q : MvPolynomial (Fin 3) ℂ) :
    cSphereInner P Q = ∫ u : UnitSphereTwo,
        star (eval (fun i : Fin 3 ↦ (u.val i : ℂ)) P) * eval (fun i : Fin 3 ↦ (u.val i : ℂ)) Q
        ∂sphMeas := by
  have hpt :
      (fun u : UnitSphereTwo ↦ star (eval (fun i : Fin 3 ↦ (u.val i : ℂ)) P) * eval (fun i : Fin 3 ↦
        (u.val i : ℂ)) Q) = fun u ↦ (((sphereEval (reMvPoly P) u * sphereEval (reMvPoly Q) u +
        sphereEval (imMvPoly P) u * sphereEval (imMvPoly Q) u : ℝ) : ℂ) + ((sphereEval (reMvPoly P)
        u * sphereEval (imMvPoly Q) u - sphereEval (imMvPoly P) u * sphereEval (reMvPoly Q) u : ℝ) :
        ℂ) * Complex.I) := funext fun u ↦ by
      rw [eval_ofReal_eq_re_add_I_im u.val P, eval_ofReal_eq_re_add_I_im u.val Q, Complex.star_def]
      simp only [sphereEval_apply]
      simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_add,
        Complex.ofReal_sub, Complex.ofReal_mul]
      linear_combination
        (eval u.val (imMvPoly P) : ℂ) * (eval u.val (imMvPoly Q) : ℂ) * (-Complex.I_sq)
  have hi1 :
      Integrable (fun u : UnitSphereTwo ↦ ((sphereEval (reMvPoly P) u * sphereEval (reMvPoly Q) u +
        sphereEval (imMvPoly P) u * sphereEval (imMvPoly Q) u : ℝ) : ℂ)) sphMeas :=
        Continuous.integrable_of_hasCompactSupport (by fun_prop) (.of_compactSpace _)
  have hi2 :
      Integrable (fun u : UnitSphereTwo ↦ ((sphereEval (reMvPoly P) u * sphereEval (imMvPoly Q) u -
        sphereEval (imMvPoly P) u * sphereEval (reMvPoly Q) u : ℝ) : ℂ) * Complex.I) sphMeas :=
        Continuous.integrable_of_hasCompactSupport (by fun_prop) (.of_compactSpace _)
  rw [hpt, integral_add hi1 hi2, integral_mul_const, integral_complex_ofReal,
    integral_complex_ofReal,
    integral_add (integrable_sphereEval_mul _ _) (integrable_sphereEval_mul _ _),
    integral_sub (integrable_sphereEval_mul _ _) (integrable_sphereEval_mul _ _)]
  rfl
private theorem re_cSphereInner_self (P : MvPolynomial (Fin 3) ℂ) :
    (cSphereInner P P).re =
        ∫ u : UnitSphereTwo, ‖eval (fun i : Fin 3 ↦ (u.val i : ℂ)) P‖ ^ 2 ∂sphMeas
      := by
  rw [cSphereInner_eq_integral]
  simp_rw [show ∀ u : UnitSphereTwo,
      star (eval (fun i : Fin 3 ↦ (u.val i : ℂ)) P) * eval (fun i : Fin 3 ↦ (u.val i : ℂ)) P =
          ((‖eval
        (fun i : Fin 3 ↦ (u.val i : ℂ)) P‖ ^ 2 : ℝ) : ℂ)
    from fun u ↦ by rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]]
  rw [integral_complex_ofReal, Complex.ofReal_re]
private theorem integrable_eval_exp_fin3 (R : MvPolynomial (Fin 3) ℝ) :
    Integrable (fun x : EllipsoidAmbient ↦ eval x R * Real.exp (-‖x‖ ^ 2)) volume :=
      (integrable_eval_mul_eval_mul_exp_neg_norm_sq R 1).congr (.of_forall fun _ ↦ by simp)
private def gInt : MvPolynomial (Fin 3) ℝ →ₗ[ℝ] ℝ where
  toFun R := ∫ x : EllipsoidAmbient, eval x R * Real.exp (-‖x‖ ^ 2)
  map_add' A B := (integral_congr_ae (.of_forall fun _ ↦ by simp [add_mul])).trans
    (integral_add (integrable_eval_exp_fin3 A) (integrable_eval_exp_fin3 B))
  map_smul' c A := (integral_congr_ae (.of_forall fun _ ↦ by simp [mul_assoc])).trans
    (integral_const_mul c _)
private def gWave (R : MvPolynomial (Fin 3) ℝ) (x : EllipsoidAmbient) : ℝ := eval x R * Real.exp
  (-‖x‖ ^ 2 / 2)
private theorem gaussian_ibp_X_mul (a : Fin 3) (P Q : MvPolynomial (Fin 3) ℝ) :
    2 * gInt (P * (X a * Q)) = gInt (pderiv a P * Q + P * pderiv a Q) := by
  have hexp (x : EllipsoidAmbient) :
      Real.exp (-‖x‖ ^ 2 / 2) * Real.exp (-‖x‖ ^ 2 / 2) = Real.exp (-‖x‖ ^ 2) := (Real.exp_add _
        _).symm.trans (congrArg Real.exp (by ring))
  have hcE (R : MvPolynomial (Fin 3) ℝ) :
      ContDiff ℝ (1 : WithTop ℕ∞) (fun y : EllipsoidAmbient ↦ eval y R) :=
        (AnalyticOnNhd.eval_continuousLinearMap
      (EuclideanSpace.equiv (Fin 3) ℝ).toContinuousLinearMap R).contDiff
  have h1 (x : EllipsoidAmbient) :
      HasFDerivAt (fun y : EllipsoidAmbient ↦ -‖y‖ ^ 2 / 2)
        (-(1 / 2 : ℝ) • (2 • innerSL ℝ x)) x := by
    simpa [neg_div, div_eq_inv_mul] using (hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul (-(1 /
      2 : ℝ))
  have hhas (R : MvPolynomial (Fin 3) ℝ) (x : EllipsoidAmbient) := ((hcE R).differentiable
    one_ne_zero x).hasFDerivAt.fun_mul (h1 x).exp
  have hfd (A B : MvPolynomial (Fin 3) ℝ) :
      (fun x : EllipsoidAmbient ↦ gWave A x * fderiv ℝ (gWave B) x (EuclideanSpace.single a 1)) =
        fun x : EllipsoidAmbient ↦ eval x (A * pderiv a B - A * (X a * B)) * Real.exp (-‖x‖ ^ 2) :=
        funext fun x ↦ by
      rw [show gWave B = fun y : EllipsoidAmbient ↦ eval y B * Real.exp (-‖y‖ ^ 2 / 2) from rfl,
        (hhas B x).fderiv]
      simp only [gWave, add_apply, smul_apply, fderiv_eval_euclidean_single, innerSL_apply_apply,
        EuclideanSpace.inner_single_right, one_mul, starRingEnd_apply, star_trivial, smul_eq_mul,
        map_sub, map_mul, eval_X]
      linear_combination (eval x A * eval x (pderiv a B) - eval x A * (x a * eval x B)) * hexp x
  have h2 := (funext fun x : EllipsoidAmbient ↦ mul_comm (fderiv ℝ (gWave P) x
    (EuclideanSpace.single a 1)) (gWave Q x)).trans (hfd Q P)
  have hint_uv : Integrable (fun x : EllipsoidAmbient ↦ gWave P x * gWave Q x) volume :=
    (integrable_eval_exp_fin3 (P * Q)).congr (.of_forall fun x ↦ by
      simp only [gWave, eval_mul]
      linear_combination eval x P * eval x Q * (hexp x).symm)
  have hibp := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (h2.symm ▸ integrable_eval_exp_fin3 _) ((hfd P Q).symm ▸ integrable_eval_exp_fin3 _) hint_uv
    (fun x _ ↦ (hhas P x).differentiableAt) (fun x _ ↦ (hhas Q x).differentiableAt)
  rw [hfd P Q, h2] at hibp
  change gInt (P * pderiv a Q - P * (X a * Q)) = -gInt (Q * pderiv a P - Q * (X a * P)) at hibp
  rw [show Q * pderiv a P = pderiv a P * Q by ring, show Q * (X a * P) = P * (X a * Q) by ring,
    map_sub, map_sub] at hibp
  rw [map_add]
  linarith
private def sphVol : ℝ := 2 * Real.pi ^ ((3 : ℝ) / 2) / Real.Gamma ((3 : ℝ) / 2)
private theorem sphVol_pos : 0 < sphVol := div_pos (mul_pos two_pos (Real.rpow_pos_of_pos
  Real.pi_pos _))
    (Real.Gamma_pos_of_pos (by norm_num))
private theorem gInt_homog_eq {d₁ d₂ : ℕ} {A B : MvPolynomial (Fin 3) ℝ}
    (hA : A.IsHomogeneous d₁) (hB : B.IsHomogeneous d₂) :
    gInt (A * B) = (1 / 2 : ℝ) * sphVol * Real.Gamma ((3 + (d₁ : ℝ) + (d₂ : ℝ)) / 2) * rSphereInner
      A B := by
  have huniv : rSphereInner A B = sphVol⁻¹ * ∫ u : UnitSphereTwo,
      sphereEval A u * sphereEval B u ∂(volume : Measure EllipsoidAmbient).toSphere := by
    change (∫ u : UnitSphereTwo, sphereEval A u * sphereEval B u ∂sphMeas) = _
    rw [uniformSphereMeasure_def, integral_smul_measure, smul_eq_mul,
      TauCeti.toSphere_volume_apply_univ, finrank_euclideanSpace_fin, Nat.cast_ofNat, ← sphVol,
      ENNReal.toReal_inv, ENNReal.toReal_ofReal sphVol_pos.le]
  change (∫ x : EllipsoidAmbient, eval x (A * B) * Real.exp (-‖x‖ ^ 2)) = _
  rw [(integral_congr_ae (.of_forall fun _ ↦ by simp [mul_assoc]) :
      _ = ∫ x : EllipsoidAmbient, eval x A * eval x B * Real.exp (-‖x‖ ^ 2)),
    integral_eval_mul_eval_mul_exp_neg_norm_sq hA hB, Fintype.card_fin, Nat.cast_ofNat, huniv]
  field_simp [sphVol_pos.ne']
/-- Kelvin--Gaussian sphere adjointness for `R ∈ harmonicSubmodule (l + 1)` and `P ∈ H_l`. -/
theorem integral_harmonic_mul_coord_mul (l : ℕ) (a : Fin 3) {R P : MvPolynomial (Fin 3) ℝ}
    (hR : R ∈ harmonicSubmodule (Fin 3) ℝ (l + 1)) (hP : P ∈ harmonicSubmodule (Fin 3) ℝ l) :
    ∫ u : UnitSphereTwo, sphereEval R u * (u.val a * sphereEval P u) ∂sphMeas =
        (2 * (l : ℝ) + 3)⁻¹ *
      ∫ u : UnitSphereTwo, sphereEval (pderiv a R) u * sphereEval P u ∂sphMeas := by
  obtain ⟨hRhom, _⟩ := mem_harmonicSubmodule_iff.mp hR
  obtain ⟨hPhom, hPΔ⟩ := mem_harmonicSubmodule_iff.mp hP
  have hvanish : gInt (R * pderiv a P) = 0 := by
    cases l with
    | zero => rw [pderiv_eq_zero_of_homog_zero hPhom a, mul_zero, map_zero]
    | succ m =>
      change ∫ x : EllipsoidAmbient, eval x (R * pderiv a P) * Real.exp (-‖x‖ ^ 2) = 0
      simp_rw [eval_mul]
      exact integral_eval_mul_eval_mul_exp_neg_norm_sq_eq_zero_of_ne hR
        (mem_harmonicSubmodule_iff.mpr ⟨hPhom.pderiv (i := a),
          by rw [laplacian_pderiv_comm, hPΔ, map_zero]⟩) (by omega)
  have hibp := gaussian_ibp_X_mul a R P
  have hpos_s : 0 < (3 + (l : ℝ) + (l : ℝ)) / 2 := by positivity
  have hΓpos : 0 < Real.Gamma ((3 + (l : ℝ) + (l : ℝ)) / 2) := Real.Gamma_pos_of_pos hpos_s
  rw [map_add, hvanish, add_zero,
    gInt_homog_eq hRhom (by simpa [Nat.add_comm 1 l] using (isHomogeneous_X ℝ a).mul hPhom),
    gInt_homog_eq (Nat.add_sub_cancel l 1 ▸ hRhom.pderiv (i := a)) hPhom,
    show (3 + ((l + 1 : ℕ) : ℝ) + ((l + 1 : ℕ) : ℝ)) / 2 = (3 + (l : ℝ) + (l : ℝ)) / 2 + 1 by
      push_cast
      ring, Real.Gamma_add_one hpos_s.ne'] at hibp
  have hrel : (2 * (l : ℝ) + 3) * rSphereInner R (X a * P) = rSphereInner (pderiv a R) P :=
    mul_left_cancel₀ (mul_pos sphVol_pos hΓpos).ne' (by linarith)
  have heq :
      (∫ u : UnitSphereTwo, sphereEval R u * (u.val a * sphereEval P u) ∂sphMeas) =
          rSphereInner R (X
        a * P) := integral_congr_ae (.of_forall fun _ ↦ by simp [sphereEval_apply])
  rw [heq]
  change rSphereInner R (X a * P) = (2 * (l : ℝ) + 3)⁻¹ * rSphereInner (pderiv a R) P
  rw [← hrel]
  field_simp
private theorem rSphereInner_X_mul_harm {l : ℕ} (a : Fin 3) {R P : MvPolynomial (Fin 3) ℝ}
    (hR : R ∈ harmonicSubmodule (Fin 3) ℝ (l + 1)) (hP : P ∈ harmonicSubmodule (Fin 3) ℝ l) :
    rSphereInner R (X a * P) = (2 * (l : ℝ) + 3)⁻¹ * rSphereInner (pderiv a R) P :=
      (integral_congr_ae (.of_forall fun _ ↦ by simp [sphereEval_apply])).trans
    (integral_harmonic_mul_coord_mul l a hR hP)
private theorem cSphereInner_angMomPoly (a b : Fin 3) (P Q : MvPolynomial (Fin 3) ℂ) :
    cSphereInner P (angMomPoly a b Q) = -cSphereInner (angMomPoly a b P) Q := by
  let D : MvPolynomial (Fin 3) ℝ →ₗ[ℝ] MvPolynomial (Fin 3) ℝ := Derivation.toLinearMap
      ((X a : MvPolynomial (Fin 3) ℝ) • pderiv b - (X b : MvPolynomial (Fin 3) ℝ) • pderiv a)
  have hD (R : MvPolynomial (Fin 3) ℝ) : D R = X a * pderiv b R - X b * pderiv a R := by simp [D]
  have hhom {d₁ d₂ : ℕ} {A B : MvPolynomial (Fin 3) ℝ}
      (hA : A.IsHomogeneous d₁) (hB : B.IsHomogeneous d₂) :
      rSphereInner A (D B) = -rSphereInner (D A) B := by
    have hg0 :
        gInt ((pderiv a A * pderiv b B + A * pderiv a (pderiv b B)) - (pderiv b A * pderiv a B + A *
          pderiv b (pderiv a B)) + ((pderiv a B * pderiv b A + B * pderiv a (pderiv b A)) - (pderiv
          b B * pderiv a A + B * pderiv b (pderiv a A)))) = 0 := by
      rw [pderiv_comm b a B, pderiv_comm b a A]
      exact (congrArg gInt (by ring)).trans gInt.map_zero
    rw [map_add, map_sub, map_sub] at hg0
    have hskew : 2 * gInt (A * D B) = -(2 * gInt (D A * B)) := by
      rw [show A * D B = A * (X a * pderiv b B) - A * (X b * pderiv a B) by
            rw [hD]
            ring,
          show D A * B = B * (X a * pderiv b A) - B * (X b * pderiv a A) by
            rw [hD]
            ring,
          map_sub, map_sub, mul_sub, mul_sub, gaussian_ibp_X_mul, gaussian_ibp_X_mul,
          gaussian_ibp_X_mul, gaussian_ibp_X_mul]
      linarith
    rw [gInt_homog_eq hA (hD B ▸ isHomogeneous_angMom hB a b),
      gInt_homog_eq (hD A ▸ isHomogeneous_angMom hA a b) hB] at hskew
    have hcpos : 0 < (1 / 2 : ℝ) * sphVol * Real.Gamma ((3 + (d₁ : ℝ) + (d₂ : ℝ)) / 2) := mul_pos
      (mul_pos (by norm_num) sphVol_pos) (Real.Gamma_pos_of_pos (by positivity))
    nlinarith
  have hr (A B : MvPolynomial (Fin 3) ℝ) : rSphereInner A (D B) = -rSphereInner (D A) B := by
    conv_lhs => rw [← sum_homogeneousComponent (φ := A)]
    conv_rhs => rw [← sum_homogeneousComponent (φ := A)]
    simp only [map_sum, LinearMap.sum_apply, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    conv_lhs => rw [← sum_homogeneousComponent (φ := B)]
    conv_rhs => rw [← sum_homogeneousComponent (φ := B)]
    simp only [map_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ hhom (homogeneousComponent_isHomogeneous i A)
      (homogeneousComponent_isHomogeneous j B)
  have hre_im (R : MvPolynomial (Fin 3) ℂ) :
      reMvPoly (angMomPoly a b R) = D (reMvPoly R) ∧ imMvPoly (angMomPoly a b R) = D (imMvPoly R) :=
        (reMvPoly_imMvPoly_decomp _).2 _ _ (by
      conv_lhs => rw [(reMvPoly_imMvPoly_decomp R).1]
      rw [map_add, ← smul_eq_C_mul, map_smul, smul_eq_C_mul]
      exact congrArg₂ (· + C Complex.I * ·)
        (by simp [hD, pderiv_map (φ := Complex.ofRealHom)])
        (by simp [hD, pderiv_map (φ := Complex.ofRealHom)]))
  dsimp only [cSphereInner, LinearMap.coe_mk, AddHom.coe_mk]
  rw [(hre_im Q).1, (hre_im Q).2, (hre_im P).1, (hre_im P).2, hr, hr, hr, hr]
  simp only [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_neg]
  ring
/-- `L²(uniformSphereMeasure)` adjointness of `(L_+, L_-)` and self-adjointness of `L_z`. -/
theorem integral_conj_mul_ladder (P Q : MvPolynomial (Fin 3) ℂ) :
    (∫ u : UnitSphereTwo,
        star (eval (fun i : Fin 3 ↦ (u.val i : ℂ)) P) * eval (fun i : Fin 3 ↦ (u.val i : ℂ))
          (ladderPlusPoly Q) ∂sphMeas) = (∫ u : UnitSphereTwo,
        star (eval (fun i : Fin 3 ↦ (u.val i : ℂ)) (ladderMinusPoly P)) * eval (fun i : Fin 3 ↦
            (u.val i
          : ℂ)) Q ∂sphMeas) ∧ (∫ u : UnitSphereTwo,
        star (eval (fun i : Fin 3 ↦ (u.val i : ℂ)) P) * eval (fun i : Fin 3 ↦ (u.val i : ℂ))
          (ladderZPoly Q) ∂sphMeas) = ∫ u : UnitSphereTwo,
        star (eval (fun i : Fin 3 ↦ (u.val i : ℂ)) (ladderZPoly P)) * eval (fun i : Fin 3 ↦
            (u.val i :
          ℂ)) Q ∂sphMeas := by
  simp_rw [← cSphereInner_eq_integral]
  refine ⟨?_, ?_⟩
  · rw [show ladderPlusPoly Q = angMomPoly 2 0 Q + Complex.I • angMomPoly 2 1 Q from rfl,
      show ladderMinusPoly P = (-1 : ℂ) • angMomPoly 2 0 P + Complex.I • angMomPoly 2 1 P by
        simp [ladderMinusPoly],
      map_add, map_smul, map_add, map_smulₛₗ, map_smulₛₗ]
    simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      cSphereInner_angMomPoly 2 0 P Q, cSphereInner_angMomPoly 2 1 P Q,
      Complex.conj_I, map_neg, map_one]
    ring
  · rw [show ladderZPoly Q = (-Complex.I) • angMomPoly 0 1 Q from rfl,
      show ladderZPoly P = (-Complex.I) • angMomPoly 0 1 P from rfl, map_smul, map_smulₛₗ]
    simp only [LinearMap.smul_apply, smul_eq_mul,
      cSphereInner_angMomPoly 0 1 P Q, map_neg, Complex.conj_I]
    ring
/-- `L²(uniformSphereMeasure)` orthogonality of `solidHarmPoly l k₁` and `solidHarmPoly l k₂`. -/
theorem integral_conj_solidHarmPoly_mul_eq_zero_of_ne (l : ℕ) {k₁ k₂ : ℕ} (hne : k₁ ≠ k₂) :
    ∫ u : UnitSphereTwo,
        star (eval (fun i : Fin 3 ↦ (u.val i : ℂ)) (solidHarmPoly l k₁)) * eval (fun i : Fin 3 ↦
            (u.val
          i : ℂ)) (solidHarmPoly l k₂) ∂sphMeas = 0 := by
  rw [← cSphereInner_eq_integral]
  have hadj :
      cSphereInner (solidHarmPoly l k₁) (ladderZPoly (solidHarmPoly l k₂)) = cSphereInner
        (ladderZPoly (solidHarmPoly l k₁)) (solidHarmPoly l k₂) := by
    simpa only [cSphereInner_eq_integral] using (integral_conj_mul_ladder (solidHarmPoly l k₁)
      (solidHarmPoly l k₂)).2
  rw [ladderZPoly_solidHarmPoly, ladderZPoly_solidHarmPoly, map_smul, map_smulₛₗ,
    LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, map_sub,
    Complex.conj_natCast, Complex.conj_natCast] at hadj
  exact (mul_eq_zero.mp (by linear_combination hadj :
    ((k₁ : ℂ) - (k₂ : ℂ)) * cSphereInner (solidHarmPoly l k₁) (solidHarmPoly l k₂) =
      0)).resolve_left
      (sub_ne_zero.mpr (Nat.cast_injective.ne hne))
/-- Exact `L²(uniformSphereMeasure)` squared norm at `k = 0`, step `k → k + 1`, and positivity. -/
theorem integral_norm_sq_solidHarmPoly (l k : ℕ) :
    (∫ u : UnitSphereTwo, ‖eval (fun i : Fin 3 ↦ (u.val i : ℂ)) (solidHarmPoly l 0)‖ ^ 2 ∂sphMeas) =
      (∏ r ∈ Finset.range l, (2 * ((r : ℝ) + 1)) / (2 * ((r : ℝ) + 1) + 1)) ∧ (∫ u : UnitSphereTwo,
        ‖eval (fun i : Fin 3 ↦ (u.val i : ℂ)) (solidHarmPoly l (k + 1))‖ ^ 2 ∂sphMeas) =
            ((k : ℝ) + 1)
          * (2 * (l : ℝ) - (k : ℝ)) * (∫ u : UnitSphereTwo,
          ‖eval (fun i : Fin 3 ↦ (u.val i : ℂ)) (solidHarmPoly l k)‖ ^ 2 ∂sphMeas) ∧
              (k ≤ 2 * l → 0 <
            ∫ u : UnitSphereTwo,
        ‖eval (fun i : Fin 3 ↦ (u.val i : ℂ)) (solidHarmPoly l k)‖ ^ 2 ∂sphMeas) := by
  have hcX (m : ℕ) (a : Fin 3) {R P : MvPolynomial (Fin 3) ℂ}
      (hR : reMvPoly R ∈ harmonicSubmodule (Fin 3) ℝ (m + 1) ∧ imMvPoly R ∈ harmonicSubmodule (Fin
        3) ℝ (m + 1))
      (hP : reMvPoly P ∈ harmonicSubmodule (Fin 3) ℝ m ∧ imMvPoly P ∈ harmonicSubmodule (Fin 3) ℝ m)
        :
      cSphereInner R (X a * P) = (((2 * (m : ℝ) + 3)⁻¹ : ℝ) : ℂ) * cSphereInner (pderiv a R) P := by
    have hX := (reMvPoly_imMvPoly_decomp (X a * P)).2 (X a * reMvPoly P) (X a * imMvPoly P) (by
      conv_lhs => rw [(reMvPoly_imMvPoly_decomp P).1]
      rw [mul_add, map_mul, map_mul, map_X]
      ring)
    have hp := (reMvPoly_imMvPoly_decomp (pderiv a R)).2 (pderiv a (reMvPoly R))
      (pderiv a (imMvPoly R)) (by
      conv_lhs => rw [(reMvPoly_imMvPoly_decomp R).1]
      rw [map_add, pderiv_C_mul, pderiv_map, pderiv_map])
    dsimp only [cSphereInner, LinearMap.coe_mk, AddHom.coe_mk]
    rw [hX.1, hX.2, hp.1, hp.2, rSphereInner_X_mul_harm a hR.1 hP.1,
      rSphereInner_X_mul_harm a hR.2 hP.2, rSphereInner_X_mul_harm a hR.1 hP.2,
      rSphereInner_X_mul_harm a hR.2 hP.1]
    simp only [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul]
    ring
  have hz (m : ℕ) :
      (∫ u : UnitSphereTwo, ‖eval (fun i : Fin 3 ↦ (u.val i : ℂ))
          (solidHarmPoly m 0)‖ ^ 2 ∂sphMeas) =
        ∏ r ∈ Finset.range m, (2 * ((r : ℝ) + 1)) / (2 * ((r : ℝ) + 1) + 1) := by
    induction m with
    | zero => simp
    | succ m ih =>
      have hRP :
          solidHarmPoly (m + 1) 0 = X 0 * solidHarmPoly m 0 + Complex.I • (X 1 * solidHarmPoly m 0)
            := by
        simp only [solidHarmPoly_zero_right, pow_succ', smul_eq_C_mul]
        ring
      have hsplit :
          cSphereInner (solidHarmPoly (m + 1) 0) (solidHarmPoly (m + 1) 0) = (((2 * (m : ℝ) + 3)⁻¹ :
            ℝ) : ℂ) * cSphereInner (pderiv 0 (solidHarmPoly (m + 1) 0) - C Complex.I * pderiv 1
            (solidHarmPoly (m + 1) 0)) (solidHarmPoly m 0) := by
        conv_lhs =>
          rw [show cSphereInner (solidHarmPoly (m + 1) 0) (solidHarmPoly (m + 1) 0) = cSphereInner
            (solidHarmPoly (m + 1) 0)
                (X 0 * solidHarmPoly m 0 + Complex.I • (X 1 * solidHarmPoly m 0)) by rw [← hRP]]
        rw [map_add, map_smul,
          hcX m 0 (solidHarmPoly_homog_laplacian_mem (m + 1) 0).2.2
            (solidHarmPoly_homog_laplacian_mem m 0).2.2,
          hcX m 1 (solidHarmPoly_homog_laplacian_mem (m + 1) 0).2.2
            (solidHarmPoly_homog_laplacian_mem m 0).2.2,
          ← smul_eq_C_mul, map_sub, map_smulₛₗ]
        simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, Complex.conj_I]
        ring
      rw [(pderiv_solidHarmPoly (m + 1) 0).1, Nat.add_sub_cancel, map_smulₛₗ, LinearMap.smul_apply,
        smul_eq_mul, map_mul, map_ofNat, Complex.conj_natCast] at hsplit
      have hre := congrArg Complex.re hsplit
      rw [re_cSphereInner_self,
        show (2 * ((m + 1 : ℕ) : ℂ)) = ((2 * ((m : ℝ) + 1) : ℝ) : ℂ) by simp [Nat.cast_add],
        ← mul_assoc, ← Complex.ofReal_mul, Complex.re_ofReal_mul, re_cSphereInner_self, ih] at hre
      rw [hre, Finset.prod_range_succ, show 2 * ((m : ℝ) + 1) + 1 = 2 * (m : ℝ) + 3 by ring]
      ring
  have hs (j : ℕ) :
      (∫ u : UnitSphereTwo,
          ‖eval (fun i : Fin 3 ↦ (u.val i : ℂ)) (solidHarmPoly l (j + 1))‖ ^ 2 ∂sphMeas) =
              ((j : ℝ) +
            1) * (2 * (l : ℝ) - (j : ℝ)) * ∫ u : UnitSphereTwo,
            ‖eval (fun i : Fin 3 ↦ (u.val i : ℂ)) (solidHarmPoly l j)‖ ^ 2 ∂sphMeas := by
    rw [← re_cSphereInner_self, ← re_cSphereInner_self]
    have hadj :
        cSphereInner (solidHarmPoly l j) (ladderPlusPoly (solidHarmPoly l (j + 1))) = cSphereInner
          (ladderMinusPoly (solidHarmPoly l j)) (solidHarmPoly l (j + 1)) := by
      simpa only [cSphereInner_eq_integral] using (integral_conj_mul_ladder (solidHarmPoly l j)
        (solidHarmPoly l (j + 1))).1
    rw [← solidHarmPoly_succ l j, ladderPlusPoly_solidHarmPoly_succ, map_smul, smul_eq_mul] at hadj
    rw [← hadj,
      show (((j + 1 : ℕ) : ℂ) * (2 * (l : ℂ) - (j : ℂ))) = ((((j : ℝ) + 1) * (2 * (l : ℝ) - (j : ℝ))
        : ℝ) : ℂ) by simp [Nat.cast_add],
      Complex.re_ofReal_mul]
  refine ⟨hz l, hs k, fun hk ↦ ?_⟩
  induction k with
  | zero =>
    rw [hz l]
    exact Finset.prod_pos fun _ _ ↦ by positivity
  | succ j ih =>
    rw [hs j]
    have hlt : (j : ℝ) < 2 * (l : ℝ) := by exact_mod_cast (show j < 2 * l by omega)
    exact mul_pos (mul_pos (by positivity) (by linarith)) (ih (by omega))
/-- `L²(uniformSphereMeasure)` norm of `solidHarmPoly l k`. -/
def solidHarmNorm (l k : ℕ) : ℝ := Real.sqrt (∫ u : UnitSphereTwo,
    ‖eval (fun i : Fin 3 ↦ (u.val i : ℂ)) (solidHarmPoly l k)‖ ^ 2 ∂sphMeas)
/-- Definitional unfolding of `solidHarmNorm`. -/
theorem solidHarmNorm_def (l k : ℕ) :
    solidHarmNorm l k = Real.sqrt (∫ u : UnitSphereTwo,
        ‖eval (fun i : Fin 3 ↦ (u.val i : ℂ)) (solidHarmPoly l k)‖ ^ 2 ∂sphMeas) := rfl
@[scoped simp] private theorem solidHarmNorm_sq (l k : ℕ) :
    solidHarmNorm l k ^ 2 = ∫ u : UnitSphereTwo,
        ‖eval (fun i : Fin 3 ↦ (u.val i : ℂ)) (solidHarmPoly l k)‖ ^ 2 ∂sphMeas := Real.sq_sqrt
          (integral_nonneg fun _ ↦ sq_nonneg _)
private theorem solidHarmNorm_pos {l k : ℕ} (hk : k ≤ 2 * l) : 0 < solidHarmNorm l k :=
  Real.sqrt_pos.mpr ((integral_norm_sq_solidHarmPoly l k).2.2 hk)
private theorem cSphereInner_solidHarmPoly (l j₁ j₂ : ℕ) :
    cSphereInner (solidHarmPoly l j₁) (solidHarmPoly l j₂) = if j₁ = j₂ then ((solidHarmNorm l j₁ ^
      2 : ℝ) : ℂ) else 0 := by
  rw [cSphereInner_eq_integral]
  exact if heq : j₁ = j₂ then by
    subst heq
    rw [ite_eq_left rfl, solidHarmNorm_sq]
    exact (integral_congr_ae (.of_forall fun _ ↦ by
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq])).trans
        integral_complex_ofReal
  else by rw [ite_eq_right heq, integral_conj_solidHarmPoly_mul_eq_zero_of_ne l heq]
/-! ### 3. Symmetries, Conjugation, Normalized Real Harmonics, Orthonormality, and Span -/
private theorem pderiv_aeval_fin3 (f : Fin 3 → MvPolynomial (Fin 3) ℂ) (a : Fin 3)
    (Q : MvPolynomial (Fin 3) ℂ) :
    pderiv a (aeval f Q) = ∑ j : Fin 3, pderiv a (f j) * aeval f (pderiv j Q) := by
  induction Q using MvPolynomial.induction_on with
  | C c => simp [algHom_C, algebraMap_eq]
  | add A B hA hB =>
    rw [map_add, map_add, hA, hB, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [map_add, map_add, mul_add]
  | mul_X A k hA =>
    rw [map_mul, pderiv_mul, hA, aeval_X]
    have hsum :
        (∑ j : Fin 3, pderiv a (f j) * aeval f (pderiv j (A * X k))) = (∑ j : Fin 3, pderiv a (f j)
          * (aeval f (pderiv j A) * f k)) + pderiv a (f k) * aeval f A := by
      simp_rw [pderiv_mul, map_add, map_mul, aeval_X, mul_add, Finset.sum_add_distrib]
      refine congrArg (_ + ·) ?_
      rw [Finset.sum_eq_single k
          (fun j _ hjk ↦ by rw [pderiv_X_of_ne hjk.symm, map_zero, mul_zero, mul_zero])
          (fun hk' ↦ False.elim (hk' (Finset.mem_univ k))),
        pderiv_X_self, map_one, mul_one]
    rw [hsum, show (∑ j : Fin 3, pderiv a (f j) * (aeval f (pderiv j A) * f k)) = (∑ j : Fin 3,
      pderiv a (f j) * aeval f (pderiv j A)) * f k by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring]
    ring
private def conjReflect (P : MvPolynomial (Fin 3) ℂ) : MvPolynomial (Fin 3) ℂ := aeval (fun i : Fin
  3 ↦ if i = 1 then (-X 1 : MvPolynomial (Fin 3) ℂ) else X i)
    (map (starRingEnd ℂ) P)
/-- Conjugate-`y`-reflection symmetry of `solidHarmPoly`. -/
theorem eval_yReflect_solidHarmPoly (l k : ℕ) (x : Fin 3 → ℝ) :
    eval (fun i : Fin 3 ↦ ((if i = 1 then -x 1 else x i : ℝ) : ℂ)) (solidHarmPoly l k) = star (eval
      (fun i : Fin 3 ↦ (x i : ℂ)) (solidHarmPoly l k)) := by
  have hp (a : Fin 3) (P : MvPolynomial (Fin 3) ℂ) :
      pderiv a (conjReflect P) = (if a = 1 then -1 else 1) * conjReflect (pderiv a P) := by
    rw [conjReflect, pderiv_aeval_fin3, Fin.sum_univ_three]
    exact if h0 : a = 0 then by simp [h0, conjReflect, pderiv_map (φ := starRingEnd ℂ)]
      else if h1 : a = 1 then by simp [h1, conjReflect, pderiv_map (φ := starRingEnd ℂ)]
      else by simp [show a = 2 by omega, conjReflect, pderiv_map (φ := starRingEnd ℂ)]
  have hcr : conjReflect (solidHarmPoly l k) = solidHarmPoly l k := by
    induction k with
    | zero =>
      simp only [conjReflect, solidHarmPoly_zero_right, map_pow, map_add, map_mul, map_C,
        Complex.conj_I, map_neg, map_X, algHom_C, algebraMap_eq, aeval_X, Fin.isValue, Fin.reduceEq,
        ↓reduceIte]
      exact congrArg (· ^ l) (by ring)
    | succ k ih =>
      conv_rhs => rw [solidHarmPoly_succ, ← ih, ladderMinusPoly_apply]
      have hca (A B : MvPolynomial (Fin 3) ℂ) :
          conjReflect (A + B) = conjReflect A + conjReflect B := by simp [conjReflect]
      have hcs (A B : MvPolynomial (Fin 3) ℂ) :
          conjReflect (A - B) = conjReflect A - conjReflect B := by simp [conjReflect]
      have hcn (A : MvPolynomial (Fin 3) ℂ) : conjReflect (-A) = -conjReflect A := by
        simp [conjReflect]
      have hcm (A B : MvPolynomial (Fin 3) ℂ) :
          conjReflect (A * B) = conjReflect A * conjReflect B := by simp [conjReflect]
      have hcI : conjReflect (C Complex.I) = -C Complex.I := by
        simp [conjReflect, algHom_C, algebraMap_eq]
      have hcX (i : Fin 3) : conjReflect (X i) = if i = 1 then -X 1 else X i := by
        simp [conjReflect]
      rw [solidHarmPoly_succ, ladderMinusPoly_apply, hca, hcn, hcs, hcm, hcm, hcm, hcs, hcm, hcm,
        hcI, hcX 0, hcX 1, hcX 2, hp 0, hp 1, hp 2]
      simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte]
      ring
  have heval (P : MvPolynomial (Fin 3) ℂ) :
      eval (fun i : Fin 3 ↦ ((if i = 1 then -x 1 else x i : ℝ) : ℂ)) (conjReflect P) = star (eval
        (fun i : Fin 3 ↦ (x i : ℂ)) P) := by
    induction P using MvPolynomial.induction_on with
    | C c => simp [conjReflect, algHom_C, algebraMap_eq]
    | add A B hA hB =>
      rw [show conjReflect (A + B) = conjReflect A + conjReflect B by simp [conjReflect], map_add,
        hA, hB, map_add, star_add]
    | mul_X A i hA =>
      rw [show conjReflect (A * X i) = conjReflect A * conjReflect (X i) by simp [conjReflect],
        map_mul, hA, map_mul, star_mul']
      refine congrArg (star (eval (fun j ↦ (x j : ℂ)) A) * ·) ?_
      exact if h1 : i = 1 then by simp [h1, conjReflect] else by simp [h1, conjReflect]
  conv_lhs => rw [← hcr]
  exact heval (solidHarmPoly l k)
/-- Ambient planar `(x_0, x_1)`-rotation by angle `θ` as a linear isometry equivalence. -/
def xyRotEquiv (θ : ℝ) : EllipsoidAmbient ≃ₗᵢ[ℝ] EllipsoidAmbient where
  toLinearEquiv := {
    toFun := fun x ↦ WithLp.toLp 2 fun i : Fin 3 ↦ if i = 0 then x 0 * Real.cos θ - x 1 * Real.sin θ
      else if i = 1 then x 0 * Real.sin θ + x 1 * Real.cos θ else x 2
    map_add' := fun x y ↦ PiLp.ext fun i ↦ if h0 : i = 0 then by
      simp only [PiLp.add_apply, h0, Fin.isValue, ↓reduceIte]
      ring
    else if h1 : i = 1 then by
      simp only [PiLp.add_apply, h1, Fin.isValue, Fin.reduceEq, ↓reduceIte]
      ring
    else by simp [PiLp.add_apply, h0, h1]
    map_smul' := fun c x ↦ PiLp.ext fun i ↦ if h0 : i = 0 then by
      simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, h0, Fin.isValue, ↓reduceIte]
      ring
    else if h1 : i = 1 then by
      simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, h1, Fin.isValue, Fin.reduceEq,
        ↓reduceIte]
      ring
    else by simp [PiLp.smul_apply, h0, h1]
    invFun := fun x ↦ WithLp.toLp 2 fun i : Fin 3 ↦ if i = 0 then x 0 * Real.cos (-θ) - x 1 *
      Real.sin (-θ)
      else if i = 1 then x 0 * Real.sin (-θ) + x 1 * Real.cos (-θ) else x 2
    left_inv := fun x ↦ PiLp.ext fun i ↦ if h0 : i = 0 then by
      simp only [h0, Fin.isValue, Fin.reduceEq, ↓reduceIte, Real.cos_neg, Real.sin_neg]
      linear_combination x 0 * Real.sin_sq_add_cos_sq θ
    else if h1 : i = 1 then by
      simp only [h1, Fin.isValue, Fin.reduceEq, ↓reduceIte, Real.cos_neg, Real.sin_neg]
      linear_combination x 1 * Real.sin_sq_add_cos_sq θ
    else by simp [show i = 2 by omega]
    right_inv := fun x ↦ PiLp.ext fun i ↦ if h0 : i = 0 then by
      simp only [h0, Fin.isValue, Fin.reduceEq, ↓reduceIte, Real.cos_neg, Real.sin_neg]
      linear_combination x 0 * Real.sin_sq_add_cos_sq θ
    else if h1 : i = 1 then by
      simp only [h1, Fin.isValue, Fin.reduceEq, ↓reduceIte, Real.cos_neg, Real.sin_neg]
      linear_combination x 1 * Real.sin_sq_add_cos_sq θ
    else by simp [show i = 2 by omega] }
  norm_map' x := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    simp only [Fin.sum_univ_three, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
      PiLp.toLp_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte, Real.norm_eq_abs, sq_abs]
    linear_combination (x 0 ^ 2 + x 1 ^ 2) * Real.sin_sq_add_cos_sq θ
/-- Evaluation of `xyRotEquiv θ` on coordinates `i : Fin 3`. -/
@[scoped simp] theorem xyRotEquiv_apply (θ : ℝ) (x : EllipsoidAmbient) (i : Fin 3) :
    xyRotEquiv θ x i = if i = 0 then x 0 * Real.cos θ - x 1 * Real.sin θ
      else if i = 1 then x 0 * Real.sin θ + x 1 * Real.cos θ else x 2 := by
  simp [xyRotEquiv]
private def xyRotPoly (θ : ℝ) : MvPolynomial (Fin 3) ℂ →ₐ[ℂ] MvPolynomial (Fin 3) ℂ := aeval fun i :
  Fin 3 ↦ if i = 0 then C (Real.cos θ : ℂ) * X 0 - C (Real.sin θ : ℂ) * X 1
    else if i = 1 then C (Real.sin θ : ℂ) * X 0 + C (Real.cos θ : ℂ) * X 1 else X 2
/-- Phase-rotation equivariance of `solidHarmPoly l k` under `xyRotEquiv θ`. -/
theorem eval_xyRotEquiv_solidHarmPoly (l k : ℕ) (θ : ℝ) (x : EllipsoidAmbient) :
    eval (fun i : Fin 3 ↦ ((xyRotEquiv θ x i : ℝ) : ℂ)) (solidHarmPoly l k) = Complex.exp ((((l : ℤ)
      - (k : ℤ) : ℤ) : ℂ) * (θ : ℂ) * Complex.I) * eval (fun i : Fin 3 ↦ (x i : ℂ)) (solidHarmPoly l
      k) := by
  have hLm (P : MvPolynomial (Fin 3) ℂ) :
      xyRotPoly θ (ladderMinusPoly P) = C (Complex.exp (-(θ : ℂ) * Complex.I)) * ladderMinusPoly
        (xyRotPoly θ P) := by
    have hX (i : Fin 3) :
        xyRotPoly θ (X i) = if i = 0 then C (Real.cos θ : ℂ) * X 0 - C (Real.sin θ : ℂ) * X 1
          else if i = 1 then C (Real.sin θ : ℂ) * X 0 + C (Real.cos θ : ℂ) * X 1 else X 2 := by
      simp [xyRotPoly]
    have hp (a : Fin 3) :
        pderiv a (xyRotPoly θ P) = ∑ j : Fin 3, pderiv a (xyRotPoly θ (X j)) * xyRotPoly θ (pderiv j
          P) := by
      simpa only [xyRotPoly, aeval_X] using pderiv_aeval_fin3 _ a P
    have hp0 := hp 0
    have hp1 := hp 1
    have hp2 := hp 2
    rw [Fin.sum_univ_three] at hp0 hp1 hp2
    simp only [hX, Fin.isValue, ↓reduceIte, Fin.reduceEq, map_sub, map_add, pderiv_C_mul,
      pderiv_X_fin3, mul_one, mul_zero, sub_zero, add_zero, zero_add, zero_mul] at hp0 hp1 hp2
    rw [ladderMinusPoly_apply, ladderMinusPoly_apply, hp0, hp1, hp2]
    simp only [map_add, map_sub, map_neg, map_mul, algHom_C, algebraMap_eq, hX, Fin.isValue,
      ↓reduceIte, Fin.reduceEq]
    have hexp :
        Complex.exp (-(θ : ℂ) * Complex.I) = (Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I := by
      rw [show -(θ : ℂ) * Complex.I = ((-θ : ℝ) : ℂ) * Complex.I by rw [Complex.ofReal_neg],
        Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg,
        Complex.ofReal_neg]
      ring
    have hcs0 :
        (C (Real.sin θ : ℂ) : MvPolynomial (Fin 3) ℂ) ^ 2 + C (Real.cos θ : ℂ) ^ 2 - 1 = 0 := by
      rw [← map_pow, ← map_pow, ← map_add, ← map_one (C : ℂ →+* MvPolynomial (Fin 3) ℂ), ← map_sub,
        (by exact_mod_cast sub_eq_zero.mpr (Real.sin_sq_add_cos_sq θ) :
          (Real.sin θ : ℂ) ^ 2 + (Real.cos θ : ℂ) ^ 2 - 1 = 0), map_zero]
    rw [hexp, map_sub, map_mul]
    linear_combination
      (X 2 * xyRotPoly θ (pderiv 0 P) - C Complex.I * X 2 * xyRotPoly θ (pderiv 1 P)) * hcs0 + (-C
        (Real.sin θ : ℂ) ^ 2 * X 2 * xyRotPoly θ (pderiv 0 P) + C (Real.cos θ : ℂ) * C (Real.sin θ :
        ℂ) * X 2 * xyRotPoly θ (pderiv 1 P) - C (Real.sin θ : ℂ) * X 1 * xyRotPoly θ (pderiv 2 P)) *
        C_I_pow_add_one
  have hev (P : MvPolynomial (Fin 3) ℂ) :
      eval (fun i : Fin 3 ↦ (x i : ℂ)) (xyRotPoly θ P) = eval (fun i : Fin 3 ↦ ((xyRotEquiv θ x i :
        ℝ) : ℂ)) P := by
    induction P using MvPolynomial.induction_on with
    | C c => simp [xyRotPoly]
    | add A B hA hB => simp [hA, hB]
    | mul_X A i hA =>
      rw [map_mul, eval_mul, hA, map_mul, xyRotPoly, aeval_X, eval_X, xyRotEquiv_apply]
      refine congrArg (_ * ·) ?_
      exact if h0 : i = 0 then by
        simp only [h0, ↓reduceIte, map_sub, map_mul, eval_C, eval_X, Complex.ofReal_sub,
          Complex.ofReal_mul]
        ring
      else if h1 : i = 1 then by
        simp only [h1, Fin.isValue, Fin.reduceEq, ↓reduceIte, map_add, map_mul, eval_C, eval_X,
          Complex.ofReal_add, Complex.ofReal_mul]
        ring
      else by simp [h0, h1]
  have hpoly :
      xyRotPoly θ (solidHarmPoly l k) = C (Complex.exp ((((l : ℤ) - (k : ℤ) : ℤ) : ℂ) * (θ : ℂ) *
        Complex.I)) * solidHarmPoly l k := by
    induction k with
    | zero =>
      rw [solidHarmPoly_zero_right, Int.ofNat_zero, sub_zero, Int.cast_natCast, map_pow]
      have hbase :
          xyRotPoly θ (X 0 + C Complex.I * X 1) = C (Complex.exp ((θ : ℂ) * Complex.I)) * (X 0 + C
            Complex.I * X 1) := by
        rw [map_add, map_mul, algHom_C, algebraMap_eq, xyRotPoly, aeval_X, aeval_X, ite_eq_left rfl,
          ite_eq_right (by omega : (1 : Fin 3) ≠ 0), ite_eq_left rfl, Complex.exp_mul_I,
          ← Complex.ofReal_cos, ← Complex.ofReal_sin, map_add, map_mul]
        linear_combination (-C (Real.sin θ : ℂ) * X 1) * C_I_pow_add_one
      rw [hbase, mul_pow, ← map_pow, ← Complex.exp_natCast_mul]
      exact congrArg (fun z ↦ C (Complex.exp z) * _) (by ring)
    | succ k ih =>
      rw [solidHarmPoly_succ, hLm, ih]
      simp only [← smul_eq_C_mul, map_smul, smul_smul, ← Complex.exp_add]
      exact congrArg (fun z : ℂ ↦ Complex.exp z • _) (by
        push_cast
        ring)
  rw [← hev, hpoly, map_mul, eval_C]
/-- At `k = l` (`m = 0`), `solidHarmPoly l l` has zero imaginary part (`imMvPoly = 0`). -/
theorem imMvPoly_solidHarmPoly_self (l : ℕ) : imMvPoly (solidHarmPoly l l) = 0 := by
  refine (mem_harmonicSubmodule_iff.mp
    (solidHarmPoly_homog_laplacian_mem l l).2.2.2).1.eq_zero_of_forall_eval_eq_zero fun x ↦ ?_
  set z : ℂ := (x 0 : ℂ) + (x 1 : ℂ) * Complex.I
  let y : EllipsoidAmbient := xyRotEquiv (-z.arg) (WithLp.toLp 2 x)
  have hy1 : y 1 = 0 := by
    rw [show y 1 = x 0 * Real.sin (-z.arg) + x 1 * Real.cos (-z.arg) by simp [y], Real.sin_neg,
      Real.cos_neg,
      ← (by simp [z] : ‖z‖ * Real.cos z.arg = x 0),
      ← (by simp [z] : ‖z‖ * Real.sin z.arg = x 1)]
    ring
  have h1 :
      eval (fun i : Fin 3 ↦ (y i : ℂ)) (solidHarmPoly l l) = eval (fun i : Fin 3 ↦ (x i : ℂ))
        (solidHarmPoly l l) := by
    have h := eval_xyRotEquiv_solidHarmPoly l l (-z.arg) (WithLp.toLp 2 x)
    simpa only [y, sub_self, Int.cast_zero, zero_mul, Complex.exp_zero, one_mul,
      PiLp.toLp_apply] using h
  have hpt :
      (fun i : Fin 3 ↦ (y i : ℂ)) = fun i : Fin 3 ↦ ((if i = 1 then -y 1 else y i : ℝ) : ℂ) :=
        funext fun i ↦ if hi : i = 1 then by simp [hi, hy1] else by simp [hi]
  have hreal :
      eval (fun i : Fin 3 ↦ (y i : ℂ)) (solidHarmPoly l l) = star (eval (fun i : Fin 3 ↦ (y i : ℂ))
        (solidHarmPoly l l)) := by
    conv_lhs => rw [hpt]
    exact eval_yReflect_solidHarmPoly l l fun i ↦ y i
  have him0 := congrArg Complex.im (h1.symm.trans (hreal.trans (congrArg star h1)))
  rw [eval_ofReal_eq_re_add_I_im, Complex.star_def, Complex.conj_im] at him0
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_re,
    mul_zero, Complex.I_im, mul_one, add_zero, zero_add] at him0
  linarith
/-- Coefficientwise conjugation links `solidHarmPoly l (l - m)` to `solidHarmPoly l (l + m)`. -/
theorem map_conj_solidHarmPoly (l m : ℕ) :
    map (starRingEnd ℂ) (solidHarmPoly l l) = solidHarmPoly l l ∧ (1 ≤ l → map (starRingEnd ℂ)
      (solidHarmPoly l (l - 1)) = (-(((l : ℝ) * ((l : ℝ) + 1))⁻¹ : ℝ) : ℂ) • solidHarmPoly l (l +
      1)) ∧ (m ≤ l → ∃ c : ℝ, map (starRingEnd ℂ) (solidHarmPoly l (l - m)) = (c : ℂ) •
      solidHarmPoly l (l + m)) := by
  have hself : map (starRingEnd ℂ) (solidHarmPoly l l) = solidHarmPoly l l := by
    conv_lhs => rw [(reMvPoly_imMvPoly_decomp (solidHarmPoly l l)).1]
    conv_rhs => rw [(reMvPoly_imMvPoly_decomp (solidHarmPoly l l)).1]
    rw [imMvPoly_solidHarmPoly_self, map_zero, mul_zero, add_zero, map_map,
      show (starRingEnd ℂ).comp Complex.ofRealHom = Complex.ofRealHom from RingHom.ext fun _ ↦
        Complex.conj_ofReal _]
  have hLm (P : MvPolynomial (Fin 3) ℂ) :
      ladderMinusPoly (map (starRingEnd ℂ) P) = -map (starRingEnd ℂ) (ladderPlusPoly P) := by
    rw [ladderMinusPoly_apply, ladderPlusPoly_apply]
    simp only [map_add, map_sub, map_neg, map_mul, map_C, map_X, Complex.conj_I,
      pderiv_map (φ := starRingEnd ℂ)]
    ring
  refine ⟨hself, fun hl ↦ ?_, fun hm ↦ ?_⟩
  · have h := congrArg ladderMinusPoly hself
    set a : ℝ := (l : ℝ) * ((l : ℝ) + 1)
    have ha_pos : 0 < a := by positivity
    have hane : (a : ℂ) ≠ 0 := by exact_mod_cast ha_pos.ne'
    rw [hLm, ← solidHarmPoly_succ,
      show solidHarmPoly l l = solidHarmPoly l ((l - 1) + 1) from congrArg (solidHarmPoly l) (by
        omega),
      ladderPlusPoly_solidHarmPoly_succ, smul_eq_C_mul, map_mul, map_C, ← smul_eq_C_mul, ← neg_smul,
      show -((starRingEnd ℂ) (((l - 1 + 1 : ℕ) : ℂ) * (2 * (l : ℂ) - ((l - 1 : ℕ) : ℂ)))) = -(a : ℂ)
        by
        rw [show l - 1 + 1 = l by omega, Nat.cast_sub hl, Nat.cast_one]
        simp only [a, map_mul, map_sub, map_ofNat, map_one, Complex.conj_natCast,
          Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_one]
        ring] at h
    refine (smul_right_inj (neg_ne_zero.mpr hane)).mp ?_
    conv_lhs => rw [h, ← one_smul ℂ (solidHarmPoly l (l + 1))]
    rw [smul_smul]
    exact congrArg (fun z : ℂ ↦ z • solidHarmPoly l (l + 1)) (by
      rw [Complex.ofReal_inv, neg_mul_neg, mul_inv_cancel₀ hane])
  · induction m with
    | zero => exact ⟨1, by simp [hself]⟩
    | succ m ih =>
      obtain ⟨c, hc⟩ := ih (by omega)
      have hstep := congrArg ladderMinusPoly hc
      have hsub : l - m = (l - (m + 1)) + 1 := by omega
      set a : ℝ := ((l - m : ℕ) : ℝ) * ((l + m + 1 : ℕ) : ℝ)
      have ha_pos : 0 < a := by
        have : 0 < l - m := by omega
        positivity
      have hane : (a : ℂ) ≠ 0 := by exact_mod_cast ha_pos.ne'
      rw [hLm, hsub, ladderPlusPoly_solidHarmPoly_succ, smul_eq_C_mul, map_mul, map_C,
        ← smul_eq_C_mul, ← neg_smul, map_smul, ← solidHarmPoly_succ,
        show (l + m) + 1 = l + (m + 1) by omega,
        show -((starRingEnd ℂ)
            (((l - (m + 1) + 1 : ℕ) : ℂ) * (2 * (l : ℂ) - ((l - (m + 1) : ℕ) : ℂ)))) = -(a : ℂ) by
          rw [← hsub, show (2 * (l : ℂ) : ℂ) = ((2 * l : ℕ) : ℂ) by simp [Nat.cast_mul],
            ← Nat.cast_sub (by omega : l - (m + 1) ≤ 2 * l),
            show 2 * l - (l - (m + 1)) = l + m + 1 by omega]
          simp [a]] at hstep
      exact ⟨-(c / a), (smul_right_inj (neg_ne_zero.mpr hane)).mp (by
        rw [hstep, smul_smul]
        exact congrArg (fun z : ℂ ↦ z • solidHarmPoly l (l + (m + 1))) (by
          rw [Complex.ofReal_neg, Complex.ofReal_div, neg_mul_neg, mul_div_cancel₀ _ hane]))⟩
private theorem re_im_map_conj (P : MvPolynomial (Fin 3) ℂ) :
    reMvPoly (map (starRingEnd ℂ) P) = reMvPoly P ∧ imMvPoly (map (starRingEnd ℂ) P) = -imMvPoly P
      := (reMvPoly_imMvPoly_decomp _).2 _ _ (by
    conv_lhs => rw [(reMvPoly_imMvPoly_decomp P).1]
    simp only [map_add, map_mul, map_C, Complex.conj_I, map_neg, map_map,
      show (starRingEnd ℂ).comp Complex.ofRealHom = Complex.ofRealHom from RingHom.ext fun _ ↦
        Complex.conj_ofReal _]
    ring)
private theorem rSphereInner_re_im_eq (P Q : MvPolynomial (Fin 3) ℂ) :
    rSphereInner (reMvPoly P) (reMvPoly Q) = 2⁻¹ * ((cSphereInner P Q).re + (cSphereInner (map
      (starRingEnd ℂ) P) Q).re) ∧ rSphereInner (imMvPoly P) (imMvPoly Q) = 2⁻¹ * ((cSphereInner P
      Q).re - (cSphereInner (map (starRingEnd ℂ) P) Q).re) := by
  have hS : (cSphereInner P Q).re = rSphereInner (reMvPoly P) (reMvPoly Q) + rSphereInner (imMvPoly
    P) (imMvPoly Q) := by
    simp [cSphereInner]
  have hT : (cSphereInner (map (starRingEnd ℂ) P) Q).re = rSphereInner (reMvPoly P) (reMvPoly Q) -
    rSphereInner (imMvPoly P) (imMvPoly Q) := by
    simp [cSphereInner, (re_im_map_conj P).1, (re_im_map_conj P).2, sub_eq_add_neg]
  exact ⟨by linarith, by linarith⟩
private theorem sqrt2_norm_cancel {N : ℝ} (hN : N ≠ 0) (a : ℝ) :
    Real.sqrt 2 * N⁻¹ * (Real.sqrt 2 * N⁻¹) * (2⁻¹ * (a * N ^ 2)) = a := by
  calc Real.sqrt 2 * N⁻¹ * (Real.sqrt 2 * N⁻¹) * (2⁻¹ * (a * N ^ 2))
      = (Real.sqrt 2 * Real.sqrt 2) * 2⁻¹ * (N⁻¹ ^ 2 * N ^ 2) * a := by ring
    _ = a := by
        rw [Real.mul_self_sqrt (by norm_num)]
        field_simp [hN]
/-- Normalized cosine-branch real harmonic polynomial of degree `l` and axial order `m`. -/
def realHarmCos (l m : ℕ) : MvPolynomial (Fin 3) ℝ := if l < m then 0
  else if m = 0 then (solidHarmNorm l l)⁻¹ • reMvPoly (solidHarmPoly l l)
  else (Real.sqrt 2 * (solidHarmNorm l (l - m))⁻¹) • reMvPoly (solidHarmPoly l (l - m))
/-- Definitional unfolding of `realHarmCos`. -/
theorem realHarmCos_def (l m : ℕ) :
    realHarmCos l m = if l < m then 0
      else if m = 0 then (solidHarmNorm l l)⁻¹ • reMvPoly (solidHarmPoly l l)
      else (Real.sqrt 2 * (solidHarmNorm l (l - m))⁻¹) • reMvPoly (solidHarmPoly l (l - m)) := rfl
/-- Normalized sine-branch real harmonic polynomial of degree `l` and axial order `m`. -/
def realHarmSin (l m : ℕ) : MvPolynomial (Fin 3) ℝ := if m = 0 ∨ l < m then 0
  else (Real.sqrt 2 * (solidHarmNorm l (l - m))⁻¹) • imMvPoly (solidHarmPoly l (l - m))
/-- Definitional unfolding of `realHarmSin`. -/
theorem realHarmSin_def (l m : ℕ) :
    realHarmSin l m = if m = 0 ∨ l < m then 0
      else (Real.sqrt 2 * (solidHarmNorm l (l - m))⁻¹) • imMvPoly (solidHarmPoly l (l - m)) := rfl
private def cosFactor (l m : ℕ) : ℝ := if l < m then 0 else if m = 0 then (solidHarmNorm l l)⁻¹ else
  Real.sqrt 2 * (solidHarmNorm l (l - m))⁻¹
private def sinFactor (l m : ℕ) : ℝ := if m = 0 ∨ l < m then 0 else Real.sqrt 2 * (solidHarmNorm l
  (l - m))⁻¹
private theorem realHarmCos_eq_smul (l m : ℕ) :
    realHarmCos l m = cosFactor l m • reMvPoly (solidHarmPoly l (l - m)) := by
  dsimp only [realHarmCos, cosFactor]
  exact if h1 : l < m then by simp [h1]
    else if h2 : m = 0 then by simp [h2] else by simp [h1, h2]
private theorem realHarmSin_eq_smul (l m : ℕ) :
    realHarmSin l m = sinFactor l m • imMvPoly (solidHarmPoly l (l - m)) := by
  dsimp only [realHarmSin, sinFactor]
  exact if h : m = 0 ∨ l < m then by simp [h] else by simp [h]
private theorem realHarmCos_zero_zero : realHarmCos 0 0 = 1 := by
  have hn1 : solidHarmNorm 0 0 = 1 := by simp [solidHarmNorm, solidHarmPoly]
  rw [realHarmCos]
  simp only [lt_self_iff_false, ↓reduceIte, hn1, inv_one, one_smul, solidHarmPoly,
    Function.iterate_zero_apply, pow_zero]
  exact ((reMvPoly_imMvPoly_decomp 1).2 1 0 (by simp)).1
/-- Membership of `realHarmCos l m` and `realHarmSin l m` in `harmonicSubmodule (Fin 3) ℝ l`. -/
theorem realHarm_mem_harmonicSubmodule (l m : ℕ) :
    realHarmCos l m ∈ harmonicSubmodule (Fin 3) ℝ l ∧ realHarmSin l m ∈ harmonicSubmodule (Fin 3) ℝ
      l := by
  rw [realHarmCos_eq_smul, realHarmSin_eq_smul]
  exact ⟨Submodule.smul_mem _ _ (solidHarmPoly_homog_laplacian_mem l (l - m)).2.2.1,
    Submodule.smul_mem _ _ (solidHarmPoly_homog_laplacian_mem l (l - m)).2.2.2⟩
/-- `y`-reflection parity of `realHarmCos` (even) and `realHarmSin` (odd). -/
theorem sphereEval_realHarm_yReflect (l m : ℕ) (u : UnitSphereTwo) :
    sphereEval (realHarmCos l m) (coordReflectionSphereIsometry 1 u) = sphereEval (realHarmCos l m)
      u ∧ sphereEval (realHarmSin l m) (coordReflectionSphereIsometry 1 u) = -sphereEval
      (realHarmSin l m) u := by
  set v : EllipsoidAmbient := (coordReflectionSphereIsometry 1 u : UnitSphereTwo).val
  have hpt :
      (fun i : Fin 3 ↦ (v i : ℂ)) = fun i : Fin 3 ↦ ((if i =
          1 then -u.val 1 else u.val i : ℝ) : ℂ) :=
        funext fun i ↦ by simp [v]
  have hev := eval_yReflect_solidHarmPoly l (l - m) u.val
  rw [← hpt, eval_ofReal_eq_re_add_I_im v, eval_ofReal_eq_re_add_I_im u.val,
    Complex.star_def] at hev
  have hre : eval v (reMvPoly (solidHarmPoly l (l - m))) =
      eval u.val (reMvPoly (solidHarmPoly l (l -
    m))) := by
    simpa using congrArg Complex.re hev
  have him : eval v (imMvPoly (solidHarmPoly l (l - m))) =
      -eval u.val (imMvPoly (solidHarmPoly l (l -
    m))) := by
    simpa using congrArg Complex.im hev
  rw [realHarmCos_eq_smul, realHarmSin_eq_smul]
  simp only [map_smul, smul_apply, smul_eq_mul, sphereEval_apply, Algebra.algebraMap_self,
    RingHom.id_apply]
  exact ⟨congrArg (cosFactor l m * ·) hre, by rw [him, mul_neg]⟩
/-- Ambient `xy`-rotation equivariance of `realHarmCos l 0`, `realHarmCos l m`, `realHarmSin l m`.
-/
theorem sphereEval_realHarm_xyRot (l m : ℕ) (θ : ℝ) (u : UnitSphereTwo) :
    sphereEval (realHarmCos l 0) ((xyRotEquiv θ).unitSphereEquiv u) = sphereEval (realHarmCos l 0) u
      ∧ sphereEval (realHarmCos l m) ((xyRotEquiv θ).unitSphereEquiv u) = Real.cos ((m : ℝ) * θ) *
      sphereEval (realHarmCos l m) u - Real.sin ((m : ℝ) * θ) * sphereEval (realHarmSin l m) u ∧
      sphereEval (realHarmSin l m) ((xyRotEquiv θ).unitSphereEquiv u) = Real.sin ((m : ℝ) * θ) *
      sphereEval (realHarmCos l m) u + Real.cos ((m : ℝ) * θ) * sphereEval (realHarmSin l m) u := by
  set v : UnitSphereTwo := (xyRotEquiv θ).unitSphereEquiv u
  have hv : (v : EllipsoidAmbient) = xyRotEquiv θ u.val := by simp [v]
  have h0 : sphereEval (realHarmCos l 0) v = sphereEval (realHarmCos l 0) u := by
    have h := eval_xyRotEquiv_solidHarmPoly l l θ u.val
    rw [sub_self, Int.cast_zero, zero_mul, zero_mul, Complex.exp_zero, one_mul, ← hv,
      eval_ofReal_eq_re_add_I_im v.val, eval_ofReal_eq_re_add_I_im u.val] at h
    have hre : eval v.val (reMvPoly (solidHarmPoly l l)) =
        eval u.val (reMvPoly (solidHarmPoly l l)) :=
      by
      simpa using congrArg Complex.re h
    rw [realHarmCos, ite_eq_right (Nat.not_lt_zero l), ite_eq_left rfl]
    simp only [map_smul, smul_apply, smul_eq_mul, sphereEval_apply, Algebra.algebraMap_self,
      RingHom.id_apply, hre]
  refine ⟨h0, ?_⟩
  by_cases hlm : l < m
  · simp [realHarmCos, realHarmSin, hlm]
  rcases eq_or_ne m 0 with rfl | hm0
  · simp [h0, realHarmSin]
  have h := eval_xyRotEquiv_solidHarmPoly l (l - m) θ u.val
  rw [show ((l : ℤ) - ((l - m : ℕ) : ℤ)) = (m : ℤ) by omega, Int.cast_natCast,
    ← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.exp_mul_I, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin, ← hv, eval_ofReal_eq_re_add_I_im v.val,
    eval_ofReal_eq_re_add_I_im u.val] at h
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, add_zero, zero_add,
    sub_zero] at hre him
  rw [realHarmCos, ite_eq_right hlm, ite_eq_right hm0, realHarmSin, ite_eq_right (by omega)]
  simp only [map_smul, smul_apply, smul_eq_mul, sphereEval_apply, Algebra.algebraMap_self,
    RingHom.id_apply, hre, him]
  exact ⟨by ring, by ring⟩
private theorem cSphereInner_map_conj_pos {l m₁ m₂ : ℕ} (hm₁ : m₁ ≤ l) (hm₂ : m₂ ≤ l)
    (hpos : 0 < m₁ + m₂) :
    cSphereInner (map (starRingEnd ℂ) (solidHarmPoly l (l - m₁))) (solidHarmPoly l (l - m₂)) = 0 :=
      by
  obtain ⟨c, hc⟩ := (map_conj_solidHarmPoly l m₁).2.2 hm₁
  rw [hc, map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul, cSphereInner_solidHarmPoly,
    ite_eq_right (by omega), mul_zero]
/-- `L²(uniformSphereMeasure)` orthonormality across `realHarmCos` and `realHarmSin`. -/
theorem integral_realHarm_orthonormal (l m₁ m₂ : ℕ) :
    (∫ u : UnitSphereTwo, sphereEval (realHarmCos l m₁) u * sphereEval (realHarmSin l m₂) u
        ∂sphMeas) = 0 ∧ (m₁ ≤ l → m₂ ≤ l → (∫ u : UnitSphereTwo, sphereEval (realHarmCos l m₁) u *
          sphereEval (realHarmCos l m₂) u
          ∂sphMeas) = if m₁ = m₂ then 1 else 0) ∧ (1 ≤ m₁ → m₁ ≤ l → 1 ≤ m₂ → m₂ ≤ l → (∫ u :
            UnitSphereTwo, sphereEval (realHarmSin l m₁) u * sphereEval (realHarmSin l m₂) u
          ∂sphMeas) = if m₁ = m₂ then 1 else 0) := by
  refine ⟨?_, fun hm₁ hm₂ ↦ ?_, fun hm₁1 hm₁ hm₂1 hm₂ ↦ ?_⟩
  · set I := ∫ u : UnitSphereTwo,
      sphereEval (realHarmCos l m₁) u * sphereEval (realHarmSin l m₂) u ∂sphMeas
    let me := (coordReflectionSphereIsometry (d := 2)
      1).toDiffeomorph.toHomeomorph.toMeasurableEquiv
    have hmp := (isometry_reflection_coord_sphere (d := 2) 1).2.2.1.integral_comp
      me.measurableEmbedding fun u : UnitSphereTwo ↦ sphereEval (realHarmCos l m₁) u * sphereEval
        (realHarmSin l m₂) u
    have hneg :
        (∫ u : UnitSphereTwo,
            sphereEval (realHarmCos l m₁) (coordReflectionSphereIsometry 1 u) * sphereEval
              (realHarmSin l m₂) (coordReflectionSphereIsometry 1 u) ∂sphMeas) = -I := by
      simp_rw [(sphereEval_realHarm_yReflect l m₁ _).1, (sphereEval_realHarm_yReflect l m₂ _).2,
        mul_neg]
      exact integral_neg _
    change _ = I at hmp
    linarith
  · change rSphereInner (realHarmCos l m₁) (realHarmCos l m₂) = _
    rw [realHarmCos_eq_smul, realHarmCos_eq_smul, map_smul, map_smul, LinearMap.smul_apply,
      smul_eq_mul, smul_eq_mul, (rSphereInner_re_im_eq _ _).1, cSphereInner_solidHarmPoly]
    rcases eq_or_ne m₁ m₂ with rfl | heq
    · rw [ite_eq_left rfl, ite_eq_left rfl, cosFactor, ite_eq_right (by omega), Complex.ofReal_re]
      rcases eq_or_ne m₁ 0 with rfl | hz
      · rw [ite_eq_left rfl, Nat.sub_zero, (map_conj_solidHarmPoly l 0).1,
          cSphereInner_solidHarmPoly, ite_eq_left rfl, Complex.ofReal_re]
        have hne : solidHarmNorm l l ≠ 0 := (solidHarmNorm_pos (by omega)).ne'
        field_simp [hne]
        ring
      · rw [ite_eq_right hz, cSphereInner_map_conj_pos hm₁ hm₁ (by omega), Complex.zero_re,
          add_zero]
        simpa [mul_assoc] using sqrt2_norm_cancel (solidHarmNorm_pos (by omega)).ne' 1
    · rw [ite_eq_right (by omega), ite_eq_right heq, cSphereInner_map_conj_pos hm₁ hm₂ (by omega)]
      simp
  · change rSphereInner (realHarmSin l m₁) (realHarmSin l m₂) = _
    rw [realHarmSin, ite_eq_right (by omega), realHarmSin, ite_eq_right (by omega), map_smul,
      map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, (rSphereInner_re_im_eq _ _).2,
      cSphereInner_solidHarmPoly, cSphereInner_map_conj_pos hm₁ hm₂ (by omega), Complex.zero_re,
      sub_zero]
    rcases eq_or_ne m₁ m₂ with rfl | heq
    · rw [ite_eq_left rfl, ite_eq_left rfl, Complex.ofReal_re]
      simpa [mul_assoc] using sqrt2_norm_cancel (solidHarmNorm_pos (by omega)).ne' 1
    · rw [ite_eq_right (by omega), ite_eq_right heq]
      simp
/-- Indexed `(2 * l + 1)`-element real spherical harmonic family in `sphericalHarmonicLpSubmodule`.
-/
def realHarmLp (l : ℕ) (j : Fin (2 * l + 1)) : sphericalHarmonicLpSubmodule (Fin 3) l :=
  sphericalHarmonicEquivLp l
    (if j.val ≤ l then
      ⟨sphereEval (realHarmCos l j.val),
        sphereEval_mem_sphericalHarmonicSubmodule (realHarm_mem_harmonicSubmodule l j.val).1⟩
    else
      ⟨sphereEval (realHarmSin l (j.val - l)),
        sphereEval_mem_sphericalHarmonicSubmodule (realHarm_mem_harmonicSubmodule l (j.val - l)).2⟩)
/-- Definitional unfolding of `realHarmLp`. -/
theorem realHarmLp_apply (l : ℕ) (j : Fin (2 * l + 1)) :
    realHarmLp l j = sphericalHarmonicEquivLp l
        (if j.val ≤ l then
          ⟨sphereEval (realHarmCos l j.val),
            sphereEval_mem_sphericalHarmonicSubmodule (realHarm_mem_harmonicSubmodule l j.val).1⟩
        else
          ⟨sphereEval (realHarmSin l (j.val - l)),
            sphereEval_mem_sphericalHarmonicSubmodule
              (realHarm_mem_harmonicSubmodule l (j.val - l)).2⟩) := rfl
/-- `L²(uniformSphereMeasure)` orthonormality and spanning of `realHarmLp l`. -/
theorem orthonormal_and_span_realHarmLp (l : ℕ) :
    Orthonormal ℝ (realHarmLp l) ∧ Submodule.span ℝ (Set.range (realHarmLp l)) = ⊤ := by
  have horth : Orthonormal ℝ (realHarmLp l) := orthonormal_iff_ite.mpr fun i j ↦ by
    rw [realHarmLp, realHarmLp, inner_sphericalHarmonicEquivLp_eq_integral]
    exact if hi : i.val ≤ l then if hj : j.val ≤ l then by
      rw [ite_eq_left hi, ite_eq_left hj]
      dsimp only
      rw [(integral_realHarm_orthonormal l i.val j.val).2.1 hi hj]
      exact if hij : i = j then by simp [hij]
        else by rw [ite_eq_right hij, ite_eq_right fun h ↦ hij (Fin.ext h)]
    else by
      rw [ite_eq_left hi, ite_eq_right hj, ite_eq_right fun h : i = j ↦ hj (h ▸ hi)]
      exact (integral_realHarm_orthonormal l i.val (j.val - l)).1
    else if hj : j.val ≤ l then by
      rw [ite_eq_right hi, ite_eq_left hj, ite_eq_right fun h : i = j ↦ hi (h ▸ hj)]
      exact (rSphereInner_comm _ _).trans (integral_realHarm_orthonormal l j.val (i.val - l)).1
    else by
      rw [ite_eq_right hi, ite_eq_right hj]
      dsimp only
      have hj2 := j.isLt
      have hi2 := i.isLt
      rw [(integral_realHarm_orthonormal l (i.val - l) (j.val -
          l)).2.2 (by omega) (by omega) (by omega)
        (by omega)]
      exact if hij : i = j then by simp [hij] else by
        have hne : i.val ≠ j.val := fun h ↦ hij (Fin.ext h)
        rw [ite_eq_right hij, ite_eq_right (by omega)]
  refine ⟨horth, Submodule.eq_top_of_finrank_eq ?_⟩
  rw [finrank_span_eq_card horth.linearIndependent, Fintype.card_fin,
    finrank_sphericalHarmonicLpSubmodule_fin_three]
/-! ### 4. Closed Ground Producers and Concrete Witnesses -/
/-- Closed ground producer for `angMomPoly` (`a = 0, b = 1`). -/
def angMomBase : MvPolynomial (Fin 3) ℂ →ₗ[ℂ] MvPolynomial (Fin 3) ℂ := angMomPoly 0 1
/-- Closed ground producer for `solidHarmPoly` (`l = 1, k = 0`). -/
def solidHarmBase : MvPolynomial (Fin 3) ℂ := solidHarmPoly 1 0
/-- Closed ground producer for `ladderMinusPoly`. -/
def ladderMinusBase : MvPolynomial (Fin 3) ℂ := ladderMinusPoly solidHarmBase
/-- Closed ground producer for `ladderPlusPoly`. -/
def ladderPlusBase : MvPolynomial (Fin 3) ℂ := ladderPlusPoly solidHarmBase
/-- Closed ground producer for `ladderZPoly`. -/
def ladderZBase : MvPolynomial (Fin 3) ℂ := ladderZPoly solidHarmBase
/-- Closed ground producer for `reMvPoly`. -/
def reHarmBase : MvPolynomial (Fin 3) ℝ := reMvPoly solidHarmBase
/-- Closed ground producer for `imMvPoly`. -/
def imHarmBase : MvPolynomial (Fin 3) ℝ := imMvPoly solidHarmBase
/-- Closed ground producer for `solidHarmNorm` (`l = 0, k = 0`). -/
def solidNormBase : ℝ := solidHarmNorm 0 0
/-- Closed ground producer for `xyRotEquiv` (`θ = 0`). -/
def xyRotBase : EllipsoidAmbient ≃ₗᵢ[ℝ] EllipsoidAmbient := xyRotEquiv 0
/-- Closed ground producer for `realHarmCos` (`l = 0, m = 0`). -/
def harmCosBase : MvPolynomial (Fin 3) ℝ := realHarmCos 0 0
/-- Closed ground producer for `realHarmSin` (`l = 1, m = 1`). -/
def harmSinBase : MvPolynomial (Fin 3) ℝ := realHarmSin 1 1
/-- Closed ground producer for `realHarmLp` (`l = 0, j = 0`). -/
def harmLpBase : sphericalHarmonicLpSubmodule (Fin 3) 0 := realHarmLp 0 0
/-- Concrete evaluations of the complex ladder operator ground producers on `solidHarmBase`. -/
theorem ground_producers_ladder_ops :
    angMomBase solidHarmBase = Complex.I • solidHarmBase ∧ laplacian ladderMinusBase = 0 ∧
      ladderPlusBase = 0 ∧ ladderZBase = solidHarmBase := ⟨by
    rw [angMomBase, solidHarmBase, solidHarmPoly_zero_right, pow_one, angMomPoly_apply,
      smul_eq_C_mul]
    simp only [map_add, pderiv_C_mul, pderiv_X_fin3, Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_one,
      mul_zero, zero_add, add_zero]
    linear_combination (-X 1) * C_I_pow_add_one,
   (solidHarmPoly_homog_laplacian_mem 1 1).2.1,
   ladderPlusPoly_solidHarmPoly_zero 1,
   by simpa [ladderZBase, solidHarmBase] using ladderZPoly_solidHarmPoly 1 0⟩
/-- Harmonic submodule memberships of `reHarmBase`, `imHarmBase`, and `harmSinBase`. -/
theorem ground_producers_ladder_harm_mem :
    reHarmBase ∈ harmonicSubmodule (Fin 3) ℝ 1 ∧ imHarmBase ∈ harmonicSubmodule (Fin 3) ℝ 1 ∧
      harmSinBase ∈ harmonicSubmodule (Fin 3) ℝ 1 := ⟨(solidHarmPoly_homog_laplacian_mem 1 0).2.2.1,
   (solidHarmPoly_homog_laplacian_mem 1 0).2.2.2,
   (realHarm_mem_harmonicSubmodule 1 1).2⟩
/-- Concrete evaluations of `solidNormBase`, `harmCosBase`, `xyRotBase`, and `harmLpBase`. -/
theorem ground_producers_ladder_norm_rot (x : EllipsoidAmbient) :
    solidNormBase = 1 ∧ harmCosBase = 1 ∧ xyRotBase x = x ∧ ‖harmLpBase‖ = 1 := ⟨by simp
      [solidNormBase, solidHarmNorm, solidHarmPoly],
   realHarmCos_zero_zero,
   PiLp.ext fun i ↦ if h0 : i = 0 then by simp [h0, xyRotBase]
     else if h1 : i = 1 then by simp [h1, xyRotBase]
     else by simp [show i = 2 by omega, xyRotBase],
   (orthonormal_and_span_realHarmLp 0).1.1 0⟩
end TauCeti.Manifold
