module

public import PaperLib.Geometry.Lorentzian.KerrCurvature
public import PaperLib.Geometry.Lorentzian.PetrovTypeD

import TauCeti.LinearAlgebra.Matrix.Determinant.FinFour

/-!
# Ingoing Kerr--NUT Self-Dual Weyl Curvature, Complex Scalars, and Petrov Type D

Closed-form self-dual Weyl algebra of the three-parameter ingoing Kerr--NUT family
`ingoingKerrNUTMetric M₀ a₀ n₀` on `kerrNUTDomain a₀ n₀`:

1. **Complex Weyl eigenvalue**: defines `kerrNUTWeylW = -(M₀ + i n₀) / (r + i ρ)^3`, relates it
   to `kerrNUTN1 + i kerrNUTN2`, and characterizes its non-vanishing locus `M₀ ≠ 0 ∨ n₀ ≠ 0`.
2. **Penrose--Rindler Weyl tensor and right Hodge dual**: closed-form evaluations
   `penroseWeylTensor_kerrNUTLorentzBasis` and `weylRightDual_kerrNUTLorentzBasis`.
3. **Self-dual Weyl rank-`1` expansion, complex scalars, and Petrov type D**: proves the rank-`1`
   eigen-bivector expansion `selfDualWeyl_ingoingKerrNUTMetric_eq`, computes
   `weylScalarA = 24 w^2`, `weylScalarB = -48 w^3`, `weylScalarW`, `petrovTensorD = 0`, and
   `IsPetrovTypeDAt ... ↔ M₀ ≠ 0 ∨ n₀ ≠ 0`.

## References

* A. García-Parrado, *An ideal conformally covariant characterization of the Kerr conformal
  structure*, arXiv:2308.04783 (2023) (source licensed under CC BY 4.0).
-/

public section

open Bundle LinearMap.BilinForm Manifold TauCeti.Manifold
open scoped ContDiff Manifold Topology

noncomputable section

namespace Lorentzian

local notation "E4" => EuclideanSpace ℝ (Fin 4)

private lemma fin4_cases (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> decide

private lemma ord4_cases {a b : Fin 4} (h : a < b) :
    (a = 0 ∧ b = 1) ∨ (a = 0 ∧ b = 2) ∨ (a = 0 ∧ b = 3) ∨
      (a = 1 ∧ b = 2) ∨ (a = 1 ∧ b = 3) ∨ (a = 2 ∧ b = 3) := by omega

private def mux4 {α : Type*} (a₀ a₁ a₂ a₃ : α) : Fin 4 → α
  | 0 => a₀ | 1 => a₁ | 2 => a₂ | 3 => a₃

private lemma sig_val_pos {a₀ n₀ : ℝ} (x : kerrNUTDomain a₀ n₀) :
    0 < kerrNUTSigma a₀ n₀ x.val := kerrNUTSigma_pos x.property

private lemma sig_val_ne {a₀ n₀ : ℝ} (x : kerrNUTDomain a₀ n₀) :
    kerrNUTSigma a₀ n₀ x.val ≠ 0 := kerrNUTSigma_ne_zero x.property

private lemma P_val_pos {a₀ n₀ : ℝ} (x : kerrNUTDomain a₀ n₀) :
    0 < kerrNUTP x.val := kerrNUTP_pos x.property

/-! ### 1. Complex Weyl Scalar `kerrNUTWeylW` -/

/-- Exact complex Weyl eigenvalue `w = -(M₀ + i n₀) / (r + i ρ)^3` of
`ingoingKerrNUTMetric M₀ a₀ n₀`. -/
def kerrNUTWeylW (M₀ a₀ n₀ : ℝ) (z : E4) : ℂ :=
  -((M₀ : ℂ) + Complex.I * (n₀ : ℂ)) / ((z 1 : ℂ) + Complex.I * (kerrNUTRho a₀ n₀ z : ℂ)) ^ 3

theorem kerrNUTWeylW_def (M₀ a₀ n₀ : ℝ) (z : E4) :
    kerrNUTWeylW M₀ a₀ n₀ z =
      -((M₀ : ℂ) + Complex.I * (n₀ : ℂ)) /
        ((z 1 : ℂ) + Complex.I * (kerrNUTRho a₀ n₀ z : ℂ)) ^ 3 := by rfl

private lemma cplx_r_add_I_rho_ne_zero {a₀ n₀ : ℝ} (x : kerrNUTDomain a₀ n₀) :
    (x.val 1 : ℂ) + Complex.I * (kerrNUTRho a₀ n₀ x.val : ℂ) ≠ 0 := by
  intro h; have hs := sig_val_pos x
  rw [kerrNUTSigma_def, show x.val 1 = 0 by simpa using congrArg Complex.re h,
    show kerrNUTRho a₀ n₀ x.val = 0 by simpa using congrArg Complex.im h] at hs
  norm_num at hs

/-- Algebraic expansion `kerrNUTWeylW = -(N₁ + i N₂) / Σ^3` on `kerrNUTDomain a₀ n₀`. -/
theorem kerrNUTWeylW_eq_N1_N2 (M₀ a₀ n₀ : ℝ) (x : kerrNUTDomain a₀ n₀) :
    kerrNUTWeylW M₀ a₀ n₀ x.val =
      -((kerrNUTN1 M₀ a₀ n₀ x.val : ℂ) + Complex.I * (kerrNUTN2 M₀ a₀ n₀ x.val : ℂ)) /
        (kerrNUTSigma a₀ n₀ x.val : ℂ) ^ 3 := by
  have hz := cplx_r_add_I_rho_ne_zero x
  have hs : (kerrNUTSigma a₀ n₀ x.val : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sig_val_ne x)
  rw [kerrNUTWeylW_def, div_eq_div_iff (pow_ne_zero 3 hz) (pow_ne_zero 3 hs),
    kerrNUTN1_def, kerrNUTN2_def, kerrNUTSigma_def]
  push_cast; apply Complex.ext <;> simp [pow_succ] <;> ring

/-- On `kerrNUTDomain a₀ n₀`, `kerrNUTWeylW` is nonzero iff `M₀ ≠ 0 ∨ n₀ ≠ 0`. -/
theorem kerrNUTWeylW_ne_zero_iff (M₀ a₀ n₀ : ℝ) (x : kerrNUTDomain a₀ n₀) :
    kerrNUTWeylW M₀ a₀ n₀ x.val ≠ 0 ↔ M₀ ≠ 0 ∨ n₀ ≠ 0 := by
  have hz := pow_ne_zero 3 (cplx_r_add_I_rho_ne_zero x)
  rw [kerrNUTWeylW_def, div_ne_zero_iff, and_iff_left hz, neg_ne_zero]
  constructor
  · intro h; by_contra hMn; push Not at hMn; apply h; simp [hMn.1, hMn.2]
  · intro hMn h0
    exact hMn.elim (fun h ↦ h (by simpa using congrArg Complex.re h0))
      (fun h ↦ h (by simpa using congrArg Complex.im h0))

/-! ### 2. Penrose--Rindler Weyl Tensor and Right Hodge Dual on `kerrNUTLorentzBasis` -/

private def lorentzSignZ (i : Fin 4) : ℤ := match i with | 0 => -1 | _ => 1

private lemma lorentzSignZ_cast (i : Fin 4) : (lorentzSignZ i : ℝ) = lorentzSign4 i := by
  fin_cases i <;> simp [lorentzSignZ]

private lemma lorentzSignZ_castC (i : Fin 4) : (lorentzSignZ i : ℂ) = (lorentzSign4 i : ℂ) := by
  fin_cases i <;> simp [lorentzSignZ]

private def sumFin4 {α : Type*} [Add α] (f : Fin 4 → α) : α := f 0 + f 1 + f 2 + f 3

private def delta4Z (i j k l r c : Fin 4) : ℤ := if ![i, j, k, l] c = r then 1 else 0

private def cmpZ (a b : Fin 4) : ℤ := if a < b then 1 else if b < a then -1 else 0

private lemma cmpZ_of_lt {a b : Fin 4} (h : a < b) : cmpZ a b = 1 := by simp [cmpZ, h]

private lemma cmpZ_castR (a b : Fin 4) :
    (cmpZ a b : ℝ) = if a < b then 1 else if b < a then -1 else 0 := by
  simp only [cmpZ]; split_ifs <;> norm_num

private lemma cmpZ_castC (a b : Fin 4) :
    (cmpZ a b : ℂ) = if a < b then 1 else if b < a then -1 else 0 := by
  simp only [cmpZ]; split_ifs <;> norm_num

private def etaZ (i j k l : Fin 4) : ℤ :=
  cmpZ i j * cmpZ i k * cmpZ i l * cmpZ j k * cmpZ j l * cmpZ k l

private lemma basis_det_eq_etaZ {V : Type*} [AddCommGroup V] [Module ℝ V]
    (e : Module.Basis (Fin 4) ℝ V) (i j k l : Fin 4) :
    e.det ![e i, e j, e k, e l] = (etaZ i j k l : ℝ) := by
  have hdet : ∀ a b c d : Fin 4, (Matrix.of (delta4Z a b c d)).det = etaZ a b c d := by
    intro a b c d; rw [Matrix.det_fin_four]; revert a b c d; decide
  rw [e.det_apply, show e.toMatrix ![e i, e j, e k, e l] =
      (Int.castRingHom ℝ).mapMatrix (Matrix.of (delta4Z i j k l)) by
    ext r c; have hv : ![e i, e j, e k, e l] c = e (![i, j, k, l] c) := by fin_cases c <;> rfl
    simp [Module.Basis.toMatrix_apply, hv, delta4Z, Finsupp.single_apply, eq_comm],
    ← RingHom.map_det (Int.castRingHom ℝ), Int.coe_castRingHom, hdet]

private def bivZ (i j k l : Fin 4) : ℤ :=
  (if i = k then lorentzSignZ i else 0) * (if j = l then lorentzSignZ j else 0) -
    (if i = l then lorentzSignZ i else 0) * (if j = k then lorentzSignZ j else 0)

private def czMul (a b : ℤ × ℤ) : ℤ × ℤ := (a.1 * b.1 - a.2 * b.2, a.1 * b.2 + a.2 * b.1)

private def czSum4 (f : Fin 4 → ℤ × ℤ) : ℤ × ℤ :=
  (sumFin4 fun i ↦ (f i).1, sumFin4 fun i ↦ (f i).2)

private def cplxZ (a : ℤ × ℤ) : ℂ := (a.1 : ℂ) + Complex.I * (a.2 : ℂ)

private lemma cplxZ_mul (a b : ℤ × ℤ) : cplxZ (czMul a b) = cplxZ a * cplxZ b := by
  simp only [cplxZ, czMul, Int.cast_sub, Int.cast_add, Int.cast_mul]
  linear_combination -(a.2 : ℂ) * (b.2 : ℂ) * Complex.I_sq

private lemma cplxZ_sq (a : ℤ × ℤ) : cplxZ a ^ 2 = cplxZ (czMul a a) := by rw [sq, cplxZ_mul]

private lemma cplxZ_smul (k : ℤ) (a : ℤ × ℤ) : cplxZ (k * a.1, k * a.2) = (k : ℂ) * cplxZ a := by
  simp only [cplxZ, Int.cast_mul]; ring

private lemma cplxZ_sum4 (f : Fin 4 → ℤ × ℤ) : ∑ i : Fin 4, cplxZ (f i) = cplxZ (czSum4 f) := by
  simp only [Fin.sum_univ_four, czSum4, sumFin4, cplxZ, Int.cast_add]; ring

private def g01Z (a b : Fin 4) : ℤ × ℤ := (bivZ 0 1 a b, -etaZ 0 1 a b)

private def knSDZ (a b c d : Fin 4) : ℤ × ℤ :=
  (bivZ a b c d + 3 * (czMul (g01Z a b) (g01Z c d)).1,
    -etaZ a b c d + 3 * (czMul (g01Z a b) (g01Z c d)).2)

private def knMatchZ : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℤ × ℤ :=
  let z4 : Fin 4 → ℤ × ℤ := mux4 (0, 0) (0, 0) (0, 0) (0, 0); let z44 := mux4 z4 z4 z4 z4
  mux4
    (mux4 z44 (mux4 (mux4 (0, 0) (2, 0) (0, 0) (0, 0)) z4 (mux4 (0, 0) (0, 0) (0, 0) (0, 2)) z4)
      (mux4 (mux4 (0, 0) (0, 0) (-1, 0) (0, 0)) (mux4 (0, 0) (0, 0) (0, 0) (0, 1)) z4 z4)
      (mux4 (mux4 (0, 0) (0, 0) (0, 0) (-1, 0)) (mux4 (0, 0) (0, 0) (0, -1) (0, 0)) z4 z4))
    (mux4 z44 z44
      (mux4 (mux4 (0, 0) (0, 0) (0, 0) (0, -1)) (mux4 (0, 0) (0, 0) (1, 0) (0, 0)) z4 z4)
      (mux4 (mux4 (0, 0) (0, 0) (0, 1) (0, 0)) (mux4 (0, 0) (0, 0) (0, 0) (1, 0)) z4 z4))
    (mux4 z44 z44 z44
      (mux4 (mux4 (0, 0) (0, 2) (0, 0) (0, 0)) z4 (mux4 (0, 0) (0, 0) (0, 0) (-2, 0)) z4))
    (mux4 z44 z44 z44 z44)

private def knSDTab (a b c d : Fin 4) : ℤ × ℤ :=
  let s := cmpZ a b * cmpZ c d; let z := knMatchZ (min a b) (max a b) (min c d) (max c d)
  (s * z.1, s * z.2)

private lemma knSDZ_eq_tab : ∀ a b c d : Fin 4, knSDZ a b c d = knSDTab a b c d := by decide

private def knCompZ (i j k l : Fin 4) : ℤ × ℤ :=
  (8 * bivZ i j k l - 4 * (knSDTab i j k l).1, -8 * etaZ i j k l - 4 * (knSDTab i j k l).2)

private lemma knMatchZ_lt {a b c d : Fin 4} (hab : a < b) (hcd : c < d) :
    knMatchZ a b c d = match a, b, c, d with
      | 0, 1, 0, 1 => (2, 0) | 2, 3, 2, 3 => (-2, 0) | 0, 1, 2, 3 | 2, 3, 0, 1 => (0, 2)
      | 0, 2, 0, 2 | 0, 3, 0, 3 => (-1, 0) | 1, 2, 1, 2 | 1, 3, 1, 3 => (1, 0)
      | 0, 2, 1, 3 | 1, 3, 0, 2 => (0, 1) | 0, 3, 1, 2 | 1, 2, 0, 3 => (0, -1)
      | _, _, _, _ => (0, 0) := by
  rcases ord4_cases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases ord4_cases hcd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl

private lemma penroseWeyl_rational (M₀ a₀ n₀ : ℝ) (x : kerrNUTDomain a₀ n₀) (i j k l : Fin 4) :
    penroseWeylTensor (ingoingKerrNUTMetric M₀ a₀ n₀) x (kerrNUTRationalFrame a₀ n₀ i x)
        (kerrNUTRationalFrame a₀ n₀ j x) (kerrNUTRationalFrame a₀ n₀ k x)
        (kerrNUTRationalFrame a₀ n₀ l x) = -kerrNUTRiemannFrame M₀ a₀ n₀ i j k l x := by
  rw [penroseWeylTensor_ingoingKerrNUTMetric_eq_neg_riemann, riemannTensor_kerrNUTRationalFrame]

private def knFrameCoeff (sig del Px : ℝ) (i j : Fin 4) : ℝ :=
  match i, j with
  | 0, 0 => (Real.sqrt 2)⁻¹ * sig⁻¹
  | 0, 1 => (Real.sqrt 2)⁻¹ * (del / (2 * sig) - 1)
  | 1, 0 => (Real.sqrt 2)⁻¹ * sig⁻¹
  | 1, 1 => (Real.sqrt 2)⁻¹ * (del / (2 * sig) + 1)
  | 2, 2 => Real.sqrt (Px / sig)
  | 3, 3 => (Real.sqrt (Px * sig))⁻¹
  | _, _ => 0

private lemma kerrNUTLorentzFrame_eq_sum (M₀ a₀ n₀ : ℝ) (i : Fin 4) (x : kerrNUTDomain a₀ n₀) :
    kerrNUTLorentzFrame M₀ a₀ n₀ i x =
      ∑ j : Fin 4, knFrameCoeff (kerrNUTSigma a₀ n₀ x.val) (kerrNUTDelta M₀ a₀ n₀ x.val)
        (kerrNUTP x.val) i j • kerrNUTRationalFrame a₀ n₀ j x := by
  simp only [Fin.sum_univ_four, kerrNUTLorentzFrame_def, knFrameCoeff, one_div]
  rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
    simp [smul_add, smul_smul]

private def knHalfPenrose (sig del Px : ℝ) (p q c d : Fin 4)
    (U : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) : ℝ :=
  (if p < q then (1 : ℝ) else if q < p then -1 else 0) *
    match min p q, max p q with
    | 0, 1 => sig⁻¹ * U 0 1 c d
    | 0, 2 => (Real.sqrt 2)⁻¹ * Real.sqrt (Px / sig) *
        (sig⁻¹ * U 0 2 c d + (del / (2 * sig) - 1) * U 1 2 c d)
    | 0, 3 => (Real.sqrt 2)⁻¹ * (Real.sqrt (Px * sig))⁻¹ *
        (sig⁻¹ * U 0 3 c d + (del / (2 * sig) - 1) * U 1 3 c d)
    | 1, 2 => (Real.sqrt 2)⁻¹ * Real.sqrt (Px / sig) *
        (sig⁻¹ * U 0 2 c d + (del / (2 * sig) + 1) * U 1 2 c d)
    | 1, 3 => (Real.sqrt 2)⁻¹ * (Real.sqrt (Px * sig))⁻¹ *
        (sig⁻¹ * U 0 3 c d + (del / (2 * sig) + 1) * U 1 3 c d)
    | 2, 3 => sig⁻¹ * U 2 3 c d
    | _, _ => 0

private lemma knHalfPenrose_contract (sig del Px : ℝ) (hs_pos : 0 < sig) (hP_pos : 0 < Px)
    (U : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (hU_a1 : ∀ a b c d, U a b c d = -U b a c d)
    (hU_s1 : ∀ a c d, U a a c d = 0)
    (p q c d : Fin 4) :
    (∑ a : Fin 4, ∑ b : Fin 4,
      knFrameCoeff sig del Px p a * knFrameCoeff sig del Px q b * U a b c d) =
      knHalfPenrose sig del Px p q c d U := by
  have hs_ne := hs_pos.ne'; have hP_ne := hP_pos.ne'
  have h2_sq : (Real.sqrt 2)⁻¹ ^ 2 = (1 / 2 : ℝ) := by
    rw [inv_pow, Real.sq_sqrt (by norm_num), one_div]
  have hP : Real.sqrt (Px * sig⁻¹) * (Real.sqrt (Px * sig))⁻¹ = sig⁻¹ := by
    have hp : 0 ≤ Real.sqrt (Px * sig⁻¹) * (Real.sqrt (Px * sig))⁻¹ := by positivity
    rw [← Real.sqrt_sq hp, mul_pow, inv_pow,
      Real.sq_sqrt (mul_nonneg hP_pos.le (inv_nonneg.mpr hs_pos.le)),
      Real.sq_sqrt (mul_pos hP_pos hs_pos).le,
      show (Px * sig⁻¹) * (Px * sig)⁻¹ = (sig⁻¹) ^ 2 by field_simp [hs_ne, hP_ne],
      Real.sqrt_sq (inv_nonneg.mpr hs_pos.le)]
  have hP' : (Real.sqrt (Px * sig))⁻¹ * Real.sqrt (Px * sig⁻¹) = sig⁻¹ := by
    rw [mul_comm, hP]
  rcases fin4_cases p with rfl | rfl | rfl | rfl <;>
    rcases fin4_cases q with rfl | rfl | rfl | rfl <;>
    (simp only [Fin.sum_univ_four, knFrameCoeff, knHalfPenrose, hU_s1, hU_a1 1 0, hU_a1 2 0,
      hU_a1 2 1, hU_a1 3 0, hU_a1 3 1, hU_a1 3 2, zero_mul, mul_zero, add_zero, zero_add,
      Fin.isValue, Fin.reduceLT, ↓reduceIte, min_def, max_def, Fin.reduceLE]
     try (ring; done))
  · trans ((Real.sqrt 2)⁻¹ ^ 2 * 2) * (sig⁻¹ * U 0 1 c d)
    · ring
    · rw [h2_sq]; ring
  · trans (-((Real.sqrt 2)⁻¹ ^ 2 * 2)) * (sig⁻¹ * U 0 1 c d)
    · ring
    · rw [h2_sq]; ring
  · simp only [div_eq_mul_inv]
    rw [hP, one_mul]
  · simp only [div_eq_mul_inv]
    rw [mul_neg, hP']; ring

private def knRiemannAlg (sig del Px N₁ N₂ : ℝ) (i j k l : Fin 4) : ℝ :=
  let f (a b c d : Fin 4) : ℝ := match a, b, c, d with
    | 0, 1, 0, 1 => -2 * N₁ / sig | 0, 1, 2, 3 => 2 * N₂ / sig
    | 0, 2, 0, 2 => del * N₁ / (Px * sig) | 0, 2, 1, 2 => -N₁ / (Px * sig)
    | 0, 2, 1, 3 => N₂ / sig | 0, 3, 0, 3 => Px * del * N₁ / sig
    | 0, 3, 1, 2 => -N₂ / sig | 0, 3, 1, 3 => -Px * N₁ / sig
    | 1, 2, 0, 2 => -N₁ / (Px * sig) | 1, 2, 0, 3 => -N₂ / sig
    | 1, 3, 0, 2 => N₂ / sig | 1, 3, 0, 3 => -Px * N₁ / sig
    | 2, 3, 0, 1 => 2 * N₂ / sig | 2, 3, 2, 3 => 2 * N₁ / sig | _, _, _, _ => 0
  (if i < j then (1 : ℝ) else if j < i then -1 else 0) *
    (if k < l then (1 : ℝ) else if l < k then -1 else 0) *
    f (min i j) (max i j) (min k l) (max k l)

private def knMatchVal {α : Type*} (z0101 z2323 z0123 z0202 z1212 z0213 z0312 z0 : α)
    (a b c d : Fin 4) : α :=
  match a, b, c, d with
  | 0, 1, 0, 1 => z0101 | 2, 3, 2, 3 => z2323
  | 0, 1, 2, 3 | 2, 3, 0, 1 => z0123
  | 0, 2, 0, 2 | 0, 3, 0, 3 => z0202 | 1, 2, 1, 2 | 1, 3, 1, 3 => z1212
  | 0, 2, 1, 3 | 1, 3, 0, 2 => z0213 | 0, 3, 1, 2 | 1, 2, 0, 3 => z0312
  | _, _, _, _ => z0

private lemma knHalfPenrose_eval_lt (sig del Px N₁ N₂ : ℝ)
    {p q : Fin 4} (hpq : p < q) (c d : Fin 4) :
    knHalfPenrose sig del Px p q c d (knRiemannAlg sig del Px N₁ N₂) =
      match p, q with
      | 0, 1 =>
          (if c < d then (1 : ℝ) else if d < c then -1 else 0) *
            knMatchVal (-2 * N₁ / sig ^ 2) 0 (2 * N₂ / sig ^ 2) 0 0 0 0 0
              0 1 (min c d) (max c d)
      | 0, 2 => (Real.sqrt 2)⁻¹ * Real.sqrt (Px / sig) *
          (sig⁻¹ * knRiemannAlg sig del Px N₁ N₂ 0 2 c d +
            (del / (2 * sig) - 1) * knRiemannAlg sig del Px N₁ N₂ 1 2 c d)
      | 0, 3 => (Real.sqrt 2)⁻¹ * (Real.sqrt (Px * sig))⁻¹ *
          (sig⁻¹ * knRiemannAlg sig del Px N₁ N₂ 0 3 c d +
            (del / (2 * sig) - 1) * knRiemannAlg sig del Px N₁ N₂ 1 3 c d)
      | 1, 2 => (Real.sqrt 2)⁻¹ * Real.sqrt (Px / sig) *
          (sig⁻¹ * knRiemannAlg sig del Px N₁ N₂ 0 2 c d +
            (del / (2 * sig) + 1) * knRiemannAlg sig del Px N₁ N₂ 1 2 c d)
      | 1, 3 => (Real.sqrt 2)⁻¹ * (Real.sqrt (Px * sig))⁻¹ *
          (sig⁻¹ * knRiemannAlg sig del Px N₁ N₂ 0 3 c d +
            (del / (2 * sig) + 1) * knRiemannAlg sig del Px N₁ N₂ 1 3 c d)
      | 2, 3 =>
          (if c < d then (1 : ℝ) else if d < c then -1 else 0) *
            knMatchVal 0 (2 * N₁ / sig ^ 2) (2 * N₂ / sig ^ 2) 0 0 0 0 0
              2 3 (min c d) (max c d)
      | _, _ => 0 := by
  rcases ord4_cases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rcases fin4_cases c with rfl | rfl | rfl | rfl <;>
      rcases fin4_cases d with rfl | rfl | rfl | rfl <;>
      · simp only [knHalfPenrose, knRiemannAlg, knMatchVal, Fin.isValue, Fin.reduceLT, ↓reduceIte,
          min_def, max_def, Fin.reduceLE]; ring
  · simp only [knHalfPenrose, Fin.isValue, Fin.reduceLT, ↓reduceIte, min_def, max_def,
      Fin.reduceLE]; ring
  · simp only [knHalfPenrose, Fin.isValue, Fin.reduceLT, ↓reduceIte, min_def, max_def,
      Fin.reduceLE]; ring
  · simp only [knHalfPenrose, Fin.isValue, Fin.reduceLT, ↓reduceIte, min_def, max_def,
      Fin.reduceLE]; ring
  · simp only [knHalfPenrose, Fin.isValue, Fin.reduceLT, ↓reduceIte, min_def, max_def,
      Fin.reduceLE]; ring
  · rcases fin4_cases c with rfl | rfl | rfl | rfl <;>
      rcases fin4_cases d with rfl | rfl | rfl | rfl <;>
      · simp only [knHalfPenrose, knRiemannAlg, knMatchVal, Fin.isValue, Fin.reduceLT, ↓reduceIte,
          min_def, max_def, Fin.reduceLE]; ring

private lemma knDoubleHalfPenrose_lt (sig del Px N₁ N₂ : ℝ) (hs_pos : 0 < sig) (hP_pos : 0 < Px)
    {a b c d : Fin 4} (hab : a < b) (hcd : c < d) :
    knHalfPenrose sig del Px a b 0 0
      (fun p q _ _ ↦ knHalfPenrose sig del Px c d p q (knRiemannAlg sig del Px N₁ N₂)) =
      (-((knSDTab a b c d).1 : ℝ) * N₁ + ((knSDTab a b c d).2 : ℝ) * N₂) / sig ^ 3 := by
  have hs_ne := hs_pos.ne'; have hP_ne := hP_pos.ne'
  have hsqrt_ne : Real.sqrt (Px * sig) ≠ 0 := (Real.sqrt_pos.mpr (mul_pos hP_pos hs_pos)).ne'
  have hsqrt_mul : sig * Real.sqrt (Px / sig) = Real.sqrt (Px * sig) := by
    rw [Real.sqrt_div hP_pos.le]
    have hs0 : Real.sqrt sig ≠ 0 := (Real.sqrt_pos.mpr hs_pos).ne'
    calc sig * (Real.sqrt Px / Real.sqrt sig)
        = (Real.sqrt sig * Real.sqrt sig) * (Real.sqrt Px / Real.sqrt sig) := by
          rw [Real.mul_self_sqrt hs_pos.le]
      _ = Real.sqrt Px * Real.sqrt sig := by field_simp [hs0]
      _ = Real.sqrt (Px * sig) := (Real.sqrt_mul hP_pos.le sig).symm
  have hsqrt_div : Real.sqrt (Px / sig) = Real.sqrt (Px * sig) * sig⁻¹ := by
    rw [← hsqrt_mul]; field_simp [hs_ne]
  have hrt2_ne : Real.sqrt 2 ≠ 0 := by positivity
  simp_rw [knHalfPenrose_eval_lt sig del Px N₁ N₂ hcd]
  rcases ord4_cases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases ord4_cases hcd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    · simp only [knHalfPenrose, knMatchVal, knRiemannAlg, knSDTab, knMatchZ, cmpZ, mux4,
        Fin.isValue, Fin.reduceLT, ↓reduceIte, min_def, max_def, Fin.reduceLE,
        Int.reduceNeg, hsqrt_div]
      field_simp [hs_ne, hP_ne, hsqrt_ne, hrt2_ne]
      try simp only [Real.sq_sqrt (mul_pos hP_pos hs_pos).le,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      ring

private lemma knDoubleHalfPenrose_eq (sig del Px N₁ N₂ : ℝ) (hs_pos : 0 < sig) (hP_pos : 0 < Px)
    (i j k l : Fin 4) :
    knHalfPenrose sig del Px i j 0 0
      (fun a b _ _ ↦ knHalfPenrose sig del Px k l a b (knRiemannAlg sig del Px N₁ N₂)) =
      (-((knSDTab i j k l).1 : ℝ) * N₁ + ((knSDTab i j k l).2 : ℝ) * N₂) / sig ^ 3 := by
  have hs_a1 : ∀ a b c d : Fin 4,
      knSDTab a b c d = (-(knSDTab b a c d).1, -(knSDTab b a c d).2) := by decide
  have hs_a2 : ∀ a b c d : Fin 4,
      knSDTab a b c d = (-(knSDTab a b d c).1, -(knSDTab a b d c).2) := by decide
  have hs_s1 : ∀ a c d : Fin 4, knSDTab a a c d = (0, 0) := by decide
  have hs_s2 : ∀ a b c : Fin 4, knSDTab a b c c = (0, 0) := by decide
  have hhp_a1 (p q a b : Fin 4) :
      knHalfPenrose sig del Px p q a b (knRiemannAlg sig del Px N₁ N₂) =
        -knHalfPenrose sig del Px q p a b (knRiemannAlg sig del Px N₁ N₂) := by
    simp only [knHalfPenrose, min_comm p q, max_comm p q]
    rcases lt_trichotomy p q with hpq | rfl | hpq
    · simp only [hpq, ↓reduceIte, Fin.lt_asymm hpq]; ring
    · simp
    · simp only [hpq, ↓reduceIte, Fin.lt_asymm hpq]; ring
  have hl {a b : Fin 4} (hab : a < b) :
      knHalfPenrose sig del Px a b 0 0
        (fun p q _ _ ↦ knHalfPenrose sig del Px k l p q (knRiemannAlg sig del Px N₁ N₂)) =
        (-((knSDTab a b k l).1 : ℝ) * N₁ + ((knSDTab a b k l).2 : ℝ) * N₂) / sig ^ 3 := by
    rcases lt_trichotomy k l with hkl | rfl | hkl
    · exact knDoubleHalfPenrose_lt sig del Px N₁ N₂ hs_pos hP_pos hab hkl
    · simp only [knHalfPenrose, lt_self_iff_false, ↓reduceIte, zero_mul, mul_zero, add_zero,
        hs_s2, Int.cast_zero, neg_zero, zero_div]
      rcases ord4_cases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
    · have hswap :
          knHalfPenrose sig del Px a b 0 0
            (fun p q _ _ ↦ knHalfPenrose sig del Px k l p q (knRiemannAlg sig del Px N₁ N₂)) =
          -knHalfPenrose sig del Px a b 0 0
            (fun p q _ _ ↦ knHalfPenrose sig del Px l k p q (knRiemannAlg sig del Px N₁ N₂)) := by
        simp_rw [hhp_a1 k l]
        rcases ord4_cases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
            ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          simp only [knHalfPenrose, Fin.isValue, Fin.reduceLT, ↓reduceIte, min_def, max_def,
            Fin.reduceLE] <;> ring
      rw [hswap, knDoubleHalfPenrose_lt sig del Px N₁ N₂ hs_pos hP_pos hab hkl, hs_a2 a b k l]
      simp; ring
  rcases lt_trichotomy i j with hij | rfl | hij
  · exact hl hij
  · simp only [knHalfPenrose, lt_self_iff_false, ↓reduceIte, zero_mul, hs_s1, Int.cast_zero,
      neg_zero, add_zero, zero_div]
  · have hswap :
        knHalfPenrose sig del Px i j 0 0
          (fun p q _ _ ↦ knHalfPenrose sig del Px k l p q (knRiemannAlg sig del Px N₁ N₂)) =
        -knHalfPenrose sig del Px j i 0 0
          (fun p q _ _ ↦ knHalfPenrose sig del Px k l p q (knRiemannAlg sig del Px N₁ N₂)) := by
      simp only [knHalfPenrose, min_comm i j, max_comm i j, hij, ↓reduceIte, Fin.lt_asymm hij]
      ring
    rw [hswap, hl hij, hs_a1 i j k l]; simp; ring

private lemma knRiemannAlg_swap (sig del Px N₁ N₂ : ℝ) (a b c d : Fin 4) :
    knRiemannAlg sig del Px N₁ N₂ a b c d = knRiemannAlg sig del Px N₁ N₂ c d a b := by
  have hlt {p q r s : Fin 4} (hpq : p < q) (hrs : r < s) :
      knRiemannAlg sig del Px N₁ N₂ p q r s = knRiemannAlg sig del Px N₁ N₂ r s p q := by
    rcases ord4_cases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases ord4_cases hrs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp [knRiemannAlg]
  have has1 (p q r s : Fin 4) :
      knRiemannAlg sig del Px N₁ N₂ p q r s = -knRiemannAlg sig del Px N₁ N₂ q p r s := by
    rcases lt_trichotomy p q with hpq | rfl | hpq
    · simp only [knRiemannAlg, min_comm p q, max_comm p q, hpq, Fin.lt_asymm hpq, ↓reduceIte]; ring
    · simp only [knRiemannAlg, lt_self_iff_false, ↓reduceIte, zero_mul, neg_zero]
    · simp only [knRiemannAlg, min_comm p q, max_comm p q, hpq, Fin.lt_asymm hpq, ↓reduceIte]; ring
  have has2 (p q r s : Fin 4) :
      knRiemannAlg sig del Px N₁ N₂ p q r s = -knRiemannAlg sig del Px N₁ N₂ p q s r := by
    rcases lt_trichotomy r s with hrs | rfl | hrs
    · simp only [knRiemannAlg, min_comm r s, max_comm r s, hrs, Fin.lt_asymm hrs, ↓reduceIte]; ring
    · simp only [knRiemannAlg, lt_self_iff_false, ↓reduceIte, mul_zero, zero_mul, neg_zero]
    · simp only [knRiemannAlg, min_comm r s, max_comm r s, hrs, Fin.lt_asymm hrs, ↓reduceIte]; ring
  rcases lt_trichotomy a b with hab | rfl | hab
  · rcases lt_trichotomy c d with hcd | rfl | hcd
    · exact hlt hab hcd
    · simp [knRiemannAlg]
    · rw [has2 a b c d, has1 c d a b, hlt hab hcd]
  · simp [knRiemannAlg]
  · rcases lt_trichotomy c d with hcd | rfl | hcd
    · rw [has1 a b c d, has2 c d a b, hlt hab hcd]
    · simp [knRiemannAlg]
    · rw [has1 a b c d, has2 b a c d, has1 c d a b, has2 d c a b, hlt hab hcd]

private lemma kerrNUTRiemannFrame_eq_neg_knRiemannAlg (M₀ a₀ n₀ : ℝ) (x : kerrNUTDomain a₀ n₀)
    (a b c d : Fin 4) :
    kerrNUTRiemannFrame M₀ a₀ n₀ a b c d x =
      -knRiemannAlg (kerrNUTSigma a₀ n₀ x.val) (kerrNUTDelta M₀ a₀ n₀ x.val) (kerrNUTP x.val)
        (kerrNUTN1 M₀ a₀ n₀ x.val) (kerrNUTN2 M₀ a₀ n₀ x.val) a b c d := by
  by_cases hab : a = b
  · subst hab; simp [kerrNUTRiemannFrame_def, knRiemannAlg]
  by_cases hcd : c = d
  · subst hcd; simp [kerrNUTRiemannFrame_def, knRiemannAlg]
  have hpqm : min a b < max a b := min_lt_max.mpr hab
  have hrsm : min c d < max c d := min_lt_max.mpr hcd
  have hmatch (sig del P N₁ N₂ : ℝ) (p q r s : Fin 4) :
      p < q → r < s →
      (match p, q, r, s with
      | 0, 1, 0, 1 => 2 * N₁ / sig | 0, 1, 2, 3 => -2 * N₂ / sig
      | 0, 2, 0, 2 => -del * N₁ / (P * sig) | 0, 2, 1, 2 => N₁ / (P * sig)
      | 0, 2, 1, 3 => -N₂ / sig | 0, 3, 0, 3 => -P * del * N₁ / sig
      | 0, 3, 1, 2 => N₂ / sig | 0, 3, 1, 3 => P * N₁ / sig
      | 1, 2, 0, 2 => N₁ / (P * sig) | 1, 2, 0, 3 => N₂ / sig
      | 1, 3, 0, 2 => -N₂ / sig | 1, 3, 0, 3 => P * N₁ / sig
      | 2, 3, 0, 1 => -2 * N₂ / sig | 2, 3, 2, 3 => -2 * N₁ / sig | _, _, _, _ => 0) =
      -(match p, q, r, s with
      | 0, 1, 0, 1 => -2 * N₁ / sig | 0, 1, 2, 3 => 2 * N₂ / sig
      | 0, 2, 0, 2 => del * N₁ / (P * sig) | 0, 2, 1, 2 => -N₁ / (P * sig)
      | 0, 2, 1, 3 => N₂ / sig | 0, 3, 0, 3 => P * del * N₁ / sig
      | 0, 3, 1, 2 => -N₂ / sig | 0, 3, 1, 3 => -P * N₁ / sig
      | 1, 2, 0, 2 => -N₁ / (P * sig) | 1, 2, 0, 3 => -N₂ / sig
      | 1, 3, 0, 2 => N₂ / sig | 1, 3, 0, 3 => -P * N₁ / sig
      | 2, 3, 0, 1 => 2 * N₂ / sig | 2, 3, 2, 3 => 2 * N₁ / sig | _, _, _, _ => 0) := by
    intro hpq hrs
    rcases ord4_cases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases ord4_cases hrs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      · simp only [Fin.isValue]; ring
  rw [kerrNUTRiemannFrame_def]
  simp only [knRiemannAlg, ← mul_neg]
  congr 1
  exact hmatch (kerrNUTSigma a₀ n₀ x.val) (kerrNUTDelta M₀ a₀ n₀ x.val) (kerrNUTP x.val)
    (kerrNUTN1 M₀ a₀ n₀ x.val) (kerrNUTN2 M₀ a₀ n₀ x.val)
    (min a b) (max a b) (min c d) (max c d) hpqm hrsm

private lemma penroseWeyl_lorentz_eq (M₀ a₀ n₀ : ℝ) (x : kerrNUTDomain a₀ n₀)
    (i j k l : Fin 4) :
    penroseWeylTensor (ingoingKerrNUTMetric M₀ a₀ n₀) x (kerrNUTLorentzFrame M₀ a₀ n₀ i x)
        (kerrNUTLorentzFrame M₀ a₀ n₀ j x) (kerrNUTLorentzFrame M₀ a₀ n₀ k x)
        (kerrNUTLorentzFrame M₀ a₀ n₀ l x) =
      (-((knSDTab i j k l).1 : ℝ) * kerrNUTN1 M₀ a₀ n₀ x.val +
        ((knSDTab i j k l).2 : ℝ) * kerrNUTN2 M₀ a₀ n₀ x.val) / kerrNUTSigma a₀ n₀ x.val ^ 3 := by
  have hs_pos := sig_val_pos x; have hP_pos := P_val_pos x
  rw [kerrNUTLorentzFrame_eq_sum M₀ a₀ n₀ i x, kerrNUTLorentzFrame_eq_sum M₀ a₀ n₀ j x,
    kerrNUTLorentzFrame_eq_sum M₀ a₀ n₀ k x, kerrNUTLorentzFrame_eq_sum M₀ a₀ n₀ l x]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    penroseWeyl_rational]
  have hmc :=
    (ingoingKerrNUTMetric M₀ a₀ n₀).isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible
  have hU_a1 (a b c d : Fin 4) :
      kerrNUTRiemannFrame M₀ a₀ n₀ a b c d x = -kerrNUTRiemannFrame M₀ a₀ n₀ b a c d x := by
    have h1 := penroseWeyl_rational M₀ a₀ n₀ x a b c d
    have h2 := penroseWeyl_rational M₀ a₀ n₀ x b a c d
    simp only [penroseWeylTensor_ingoingKerrNUTMetric_eq_neg_riemann] at h1 h2
    rw [(ingoingKerrNUTMetric M₀ a₀ n₀).riemannTensor_antisymm_first] at h1
    linarith
  have hU_a2 (a b c d : Fin 4) :
      kerrNUTRiemannFrame M₀ a₀ n₀ a b c d x = -kerrNUTRiemannFrame M₀ a₀ n₀ a b d c x := by
    have h1 := penroseWeyl_rational M₀ a₀ n₀ x a b c d
    have h2 := penroseWeyl_rational M₀ a₀ n₀ x a b d c
    simp only [penroseWeylTensor_ingoingKerrNUTMetric_eq_neg_riemann] at h1 h2
    rw [hmc.riemannTensor_antisymm_last] at h1
    linarith
  have hU_s1 (a c d : Fin 4) : kerrNUTRiemannFrame M₀ a₀ n₀ a a c d x = 0 := by
    linarith [hU_a1 a a c d]
  have hU_s2 (a b c : Fin 4) : kerrNUTRiemannFrame M₀ a₀ n₀ a b c c x = 0 := by
    linarith [hU_a2 a b c c]
  have hsum_reorder :
      (∑ x_1 : Fin 4,
        knFrameCoeff (kerrNUTSigma a₀ n₀ x.val) (kerrNUTDelta M₀ a₀ n₀ x.val)
            (kerrNUTP x.val) l x_1 *
          ∑ x_2 : Fin 4,
            knFrameCoeff (kerrNUTSigma a₀ n₀ x.val) (kerrNUTDelta M₀ a₀ n₀ x.val)
                (kerrNUTP x.val) k x_2 *
              ∑ x_3 : Fin 4,
                knFrameCoeff (kerrNUTSigma a₀ n₀ x.val) (kerrNUTDelta M₀ a₀ n₀ x.val)
                  (kerrNUTP x.val) j x_3 *
                  ∑ x_4 : Fin 4,
                    knFrameCoeff (kerrNUTSigma a₀ n₀ x.val) (kerrNUTDelta M₀ a₀ n₀ x.val)
                      (kerrNUTP x.val) i x_4 *
                      -kerrNUTRiemannFrame M₀ a₀ n₀ x_4 x_3 x_2 x_1 x) =
      ∑ a : Fin 4, ∑ b : Fin 4,
        knFrameCoeff (kerrNUTSigma a₀ n₀ x.val) (kerrNUTDelta M₀ a₀ n₀ x.val) (kerrNUTP x.val) i a *
        knFrameCoeff (kerrNUTSigma a₀ n₀ x.val) (kerrNUTDelta M₀ a₀ n₀ x.val) (kerrNUTP x.val) j b *
        (∑ c : Fin 4, ∑ d : Fin 4,
          knFrameCoeff (kerrNUTSigma a₀ n₀ x.val) (kerrNUTDelta M₀ a₀ n₀ x.val)
              (kerrNUTP x.val) k c *
          knFrameCoeff (kerrNUTSigma a₀ n₀ x.val) (kerrNUTDelta M₀ a₀ n₀ x.val)
              (kerrNUTP x.val) l d *
            (-kerrNUTRiemannFrame M₀ a₀ n₀ a b c d x)) := by
    simp only [Fin.sum_univ_four]; ring
  rw [hsum_reorder]
  have hinner (a b : Fin 4) :
      (∑ c : Fin 4, ∑ d : Fin 4,
        knFrameCoeff (kerrNUTSigma a₀ n₀ x.val) (kerrNUTDelta M₀ a₀ n₀ x.val) (kerrNUTP x.val) k c *
        knFrameCoeff (kerrNUTSigma a₀ n₀ x.val) (kerrNUTDelta M₀ a₀ n₀ x.val) (kerrNUTP x.val) l d *
          (-kerrNUTRiemannFrame M₀ a₀ n₀ a b c d x)) =
        -knHalfPenrose (kerrNUTSigma a₀ n₀ x.val) (kerrNUTDelta M₀ a₀ n₀ x.val) (kerrNUTP x.val)
          k l a b (fun c d p q ↦ kerrNUTRiemannFrame M₀ a₀ n₀ p q c d x) := by
    have h := knHalfPenrose_contract (kerrNUTSigma a₀ n₀ x.val) (kerrNUTDelta M₀ a₀ n₀ x.val)
      (kerrNUTP x.val) hs_pos hP_pos (fun c d p q ↦ kerrNUTRiemannFrame M₀ a₀ n₀ p q c d x)
      (fun c d p q ↦ hU_a2 p q c d) (fun c p q ↦ hU_s2 p q c) k l a b
    rw [← neg_inj, neg_neg]
    convert h using 1
    simp only [← Finset.sum_neg_distrib, neg_neg, mul_neg]
  simp_rw [hinner]
  have houter := knHalfPenrose_contract (kerrNUTSigma a₀ n₀ x.val) (kerrNUTDelta M₀ a₀ n₀ x.val)
    (kerrNUTP x.val) hs_pos hP_pos
    (fun a b _ _ ↦ knHalfPenrose (kerrNUTSigma a₀ n₀ x.val) (kerrNUTDelta M₀ a₀ n₀ x.val)
      (kerrNUTP x.val) k l a b (fun c d p q ↦ kerrNUTRiemannFrame M₀ a₀ n₀ p q c d x))
    (fun a b _ _ ↦ by
      simp only [knHalfPenrose]
      rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
        rcases fin4_cases l with rfl | rfl | rfl | rfl <;>
        simp only [Fin.isValue, Fin.reduceLT, ↓reduceIte, min_def, max_def, Fin.reduceLE,
          hU_a1 a b] <;> ring)
    (fun a _ _ ↦ by
      simp only [knHalfPenrose]
      rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
        rcases fin4_cases l with rfl | rfl | rfl | rfl <;>
        simp only [Fin.isValue, Fin.reduceLT, ↓reduceIte, min_def, max_def, Fin.reduceLE,
          hU_s1 a] <;> ring)
    i j 0 0
  have houter_neg :
      (∑ a : Fin 4, ∑ b : Fin 4,
        knFrameCoeff (kerrNUTSigma a₀ n₀ x.val) (kerrNUTDelta M₀ a₀ n₀ x.val) (kerrNUTP x.val) i a *
        knFrameCoeff (kerrNUTSigma a₀ n₀ x.val) (kerrNUTDelta M₀ a₀ n₀ x.val) (kerrNUTP x.val) j b *
          -knHalfPenrose (kerrNUTSigma a₀ n₀ x.val) (kerrNUTDelta M₀ a₀ n₀ x.val) (kerrNUTP x.val)
            k l a b (fun c d p q ↦ kerrNUTRiemannFrame M₀ a₀ n₀ p q c d x)) =
      -knHalfPenrose (kerrNUTSigma a₀ n₀ x.val) (kerrNUTDelta M₀ a₀ n₀ x.val)
          (kerrNUTP x.val) i j 0 0
        (fun a b _ _ ↦ knHalfPenrose (kerrNUTSigma a₀ n₀ x.val) (kerrNUTDelta M₀ a₀ n₀ x.val)
          (kerrNUTP x.val) k l a b (fun c d p q ↦ kerrNUTRiemannFrame M₀ a₀ n₀ p q c d x)) := by
    rw [← neg_inj, neg_neg]
    convert houter using 1
    simp only [← Finset.sum_neg_distrib, neg_neg, mul_neg]
  rw [houter_neg]
  let Ralg := knRiemannAlg (kerrNUTSigma a₀ n₀ x.val) (kerrNUTDelta M₀ a₀ n₀ x.val) (kerrNUTP x.val)
    (kerrNUTN1 M₀ a₀ n₀ x.val) (kerrNUTN2 M₀ a₀ n₀ x.val)
  have hRalg_eq (a b c d : Fin 4) :
      kerrNUTRiemannFrame M₀ a₀ n₀ a b c d x = -Ralg c d a b := by
    rw [kerrNUTRiemannFrame_eq_neg_knRiemannAlg, knRiemannAlg_swap]
  have hinner_alg (a b : Fin 4) :
      knHalfPenrose (kerrNUTSigma a₀ n₀ x.val) (kerrNUTDelta M₀ a₀ n₀ x.val)
        (kerrNUTP x.val) k l a b (fun c d p q ↦ kerrNUTRiemannFrame M₀ a₀ n₀ p q c d x) =
      -knHalfPenrose (kerrNUTSigma a₀ n₀ x.val) (kerrNUTDelta M₀ a₀ n₀ x.val)
        (kerrNUTP x.val) k l a b Ralg := by
    simp_rw [hRalg_eq]
    rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
      rcases fin4_cases l with rfl | rfl | rfl | rfl <;>
      (simp only [knHalfPenrose, Fin.isValue, Fin.reduceLT, ↓reduceIte, min_def, max_def,
        Fin.reduceLE]; ring)
  have hcongr :
      -(knHalfPenrose (kerrNUTSigma a₀ n₀ x.val) (kerrNUTDelta M₀ a₀ n₀ x.val)
          (kerrNUTP x.val) i j 0 0
        (fun a b _ _ ↦ knHalfPenrose (kerrNUTSigma a₀ n₀ x.val) (kerrNUTDelta M₀ a₀ n₀ x.val)
          (kerrNUTP x.val) k l a b (fun c d p q ↦ kerrNUTRiemannFrame M₀ a₀ n₀ p q c d x))) =
      knHalfPenrose (kerrNUTSigma a₀ n₀ x.val) (kerrNUTDelta M₀ a₀ n₀ x.val)
          (kerrNUTP x.val) i j 0 0
        (fun a b _ _ ↦ knHalfPenrose (kerrNUTSigma a₀ n₀ x.val) (kerrNUTDelta M₀ a₀ n₀ x.val)
          (kerrNUTP x.val) k l a b Ralg) := by
    simp_rw [hinner_alg]
    rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
      rcases fin4_cases j with rfl | rfl | rfl | rfl <;>
      (simp only [knHalfPenrose, Fin.isValue, Fin.reduceLT, ↓reduceIte, min_def, max_def,
        Fin.reduceLE]; ring)
  rw [hcongr, knDoubleHalfPenrose_eq (kerrNUTSigma a₀ n₀ x.val) (kerrNUTDelta M₀ a₀ n₀ x.val)
    (kerrNUTP x.val) (kerrNUTN1 M₀ a₀ n₀ x.val) (kerrNUTN2 M₀ a₀ n₀ x.val) hs_pos hP_pos]

private lemma knMatchVal_real_penrose (N₁ N₂ S3 : ℝ) {a b c d : Fin 4} (hab : a < b) (hcd : c < d) :
    (-((knMatchZ a b c d).1 : ℝ) * N₁ + ((knMatchZ a b c d).2 : ℝ) * N₂) / S3 =
      knMatchVal (-2 * N₁ / S3) (2 * N₁ / S3) (2 * N₂ / S3) (N₁ / S3) (-N₁ / S3)
        (N₂ / S3) (-N₂ / S3) 0 a b c d := by
  rcases ord4_cases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases ord4_cases hcd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    (simp only [knMatchZ, knMatchVal, mux4, Int.reduceNeg, Int.cast_neg, Int.cast_ofNat,
      Int.cast_zero, Int.cast_one]; ring)

private lemma knMatchVal_real_dual (N₁ N₂ S3 : ℝ) {a b c d : Fin 4} (hab : a < b) (hcd : c < d) :
    (((knMatchZ a b c d).2 : ℝ) * N₁ + ((knMatchZ a b c d).1 : ℝ) * N₂) / S3 =
      knMatchVal (2 * N₂ / S3) (-2 * N₂ / S3) (2 * N₁ / S3) (-N₂ / S3) (N₂ / S3)
        (N₁ / S3) (-N₁ / S3) 0 a b c d := by
  rcases ord4_cases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases ord4_cases hcd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    (simp only [knMatchZ, knMatchVal, mux4, Int.reduceNeg, Int.cast_neg, Int.cast_ofNat,
      Int.cast_zero, Int.cast_one]; ring)

private lemma knMatchVal_cplx_sd {a b c d : Fin 4} (hab : a < b) (hcd : c < d) :
    (1 / 2 : ℂ) * cplxZ (knMatchZ a b c d) =
      knMatchVal (1 : ℂ) (-1 : ℂ) Complex.I (-(1 / 2 : ℂ)) (1 / 2 : ℂ)
        ((1 / 2 : ℂ) * Complex.I) (-(1 / 2 : ℂ) * Complex.I) 0 a b c d := by
  rcases ord4_cases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases ord4_cases hcd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    (simp only [knMatchZ, knMatchVal, mux4, cplxZ, Int.reduceNeg, Int.cast_neg, Int.cast_ofNat,
      Int.cast_zero, Int.cast_one]; ring)

/-- Closed-form Penrose--Rindler Weyl tensor components of `ingoingKerrNUTMetric M₀ a₀ n₀` on
`kerrNUTLorentzBasis`. -/
theorem penroseWeylTensor_kerrNUTLorentzBasis (M₀ a₀ n₀ : ℝ) (x : kerrNUTDomain a₀ n₀)
    (i j k l : Fin 4) :
    penroseWeylTensor (ingoingKerrNUTMetric M₀ a₀ n₀) x (kerrNUTLorentzBasis M₀ a₀ n₀ x i)
        (kerrNUTLorentzBasis M₀ a₀ n₀ x j) (kerrNUTLorentzBasis M₀ a₀ n₀ x k)
        (kerrNUTLorentzBasis M₀ a₀ n₀ x l) =
      ((if i < j then (1 : ℝ) else if j < i then -1 else 0) *
        (if k < l then (1 : ℝ) else if l < k then -1 else 0)) *
        let N₁ := kerrNUTN1 M₀ a₀ n₀ x.val; let N₂ := kerrNUTN2 M₀ a₀ n₀ x.val
        let S3 := kerrNUTSigma a₀ n₀ x.val ^ 3
        match min i j, max i j, min k l, max k l with
        | 0, 1, 0, 1 => -2 * N₁ / S3 | 2, 3, 2, 3 => 2 * N₁ / S3
        | 0, 1, 2, 3 | 2, 3, 0, 1 => 2 * N₂ / S3
        | 0, 2, 0, 2 | 0, 3, 0, 3 => N₁ / S3 | 1, 2, 1, 2 | 1, 3, 1, 3 => -N₁ / S3
        | 0, 2, 1, 3 | 1, 3, 0, 2 => N₂ / S3 | 0, 3, 1, 2 | 1, 2, 0, 3 => -N₂ / S3
        | _, _, _, _ => 0 := by
  simp only [kerrNUTLorentzBasis_apply, penroseWeyl_lorentz_eq]
  by_cases hij : i = j
  · subst hij; simp [knSDTab, cmpZ]
  by_cases hkl : k = l
  · subst hkl; simp [knSDTab, cmpZ]
  have hab : min i j < max i j := min_lt_max.mpr hij
  have hcd : min k l < max k l := min_lt_max.mpr hkl
  simp only [knSDTab, Int.cast_mul, cmpZ_castR]
  generalize min i j = a at hab ⊢; generalize max i j = b at hab ⊢
  generalize min k l = c at hcd ⊢; generalize max k l = d at hcd ⊢
  have hfac :
      (-(((if i < j then (1 : ℝ) else if j < i then -1 else 0) *
          (if k < l then (1 : ℝ) else if l < k then -1 else 0)) *
          ((knMatchZ a b c d).1 : ℝ)) * kerrNUTN1 M₀ a₀ n₀ x.val +
        ((if i < j then (1 : ℝ) else if j < i then -1 else 0) *
          (if k < l then (1 : ℝ) else if l < k then -1 else 0)) *
          ((knMatchZ a b c d).2 : ℝ) * kerrNUTN2 M₀ a₀ n₀ x.val) /
          kerrNUTSigma a₀ n₀ x.val ^ 3 =
      ((if i < j then (1 : ℝ) else if j < i then -1 else 0) *
        (if k < l then (1 : ℝ) else if l < k then -1 else 0)) *
        ((-((knMatchZ a b c d).1 : ℝ) * kerrNUTN1 M₀ a₀ n₀ x.val +
          ((knMatchZ a b c d).2 : ℝ) * kerrNUTN2 M₀ a₀ n₀ x.val) /
          kerrNUTSigma a₀ n₀ x.val ^ 3) := by ring
  rw [hfac, knMatchVal_real_penrose (kerrNUTN1 M₀ a₀ n₀ x.val) (kerrNUTN2 M₀ a₀ n₀ x.val)
    (kerrNUTSigma a₀ n₀ x.val ^ 3) hab hcd]
  rfl

private lemma weylRightDual_lorentz_eq (M₀ a₀ n₀ : ℝ) (x : kerrNUTDomain a₀ n₀)
    (i j k l : Fin 4) :
    weylRightDual (ingoingKerrNUTMetric M₀ a₀ n₀) (kerrNUTOrientation a₀ n₀) x
        (kerrNUTLorentzFrame M₀ a₀ n₀ i x) (kerrNUTLorentzFrame M₀ a₀ n₀ j x)
        (kerrNUTLorentzFrame M₀ a₀ n₀ k x) (kerrNUTLorentzFrame M₀ a₀ n₀ l x) =
      (((knSDTab i j k l).2 : ℝ) * kerrNUTN1 M₀ a₀ n₀ x.val +
        ((knSDTab i j k l).1 : ℝ) * kerrNUTN2 M₀ a₀ n₀ x.val) / kerrNUTSigma a₀ n₀ x.val ^ 3 := by
  let b := kerrNUTLorentzBasis M₀ a₀ n₀ x
  have h1 := weylRightDual_eq_sum_lorentzBasis (ingoingKerrNUTMetric M₀ a₀ n₀)
    (kerrNUTOrientation a₀ n₀) x b (ingoingKerrNUTMetric_lorentzBasis M₀ a₀ n₀ x)
    (b i) (b j) (b k) (b l)
  rw [lorentzianVolumeForm_eq_det_of_lorentzBasis _ _ _ b
    (kerrNUTLorentzBasis_orientation M₀ a₀ n₀ x)
    (ingoingKerrNUTMetric_lorentzBasis M₀ a₀ n₀ x)] at h1
  simp_rw [basis_det_eq_etaZ] at h1
  simp only [b, kerrNUTLorentzBasis_apply, penroseWeyl_lorentz_eq] at h1
  have hz1 : ∀ a b c d : Fin 4, sumFin4 (fun p ↦ sumFin4 fun q ↦
      lorentzSignZ p * lorentzSignZ q * etaZ c d p q * (-(knSDTab a b p q).1)) =
      2 * (knSDTab a b c d).2 := by decide
  have hz2 : ∀ a b c d : Fin 4, sumFin4 (fun p ↦ sumFin4 fun q ↦
      lorentzSignZ p * lorentzSignZ q * etaZ c d p q * (knSDTab a b p q).2) =
      2 * (knSDTab a b c d).1 := by decide
  have hc1 := congrArg (fun z : ℤ ↦ (1 / 2 : ℝ) * ((z : ℝ) *
    kerrNUTN1 M₀ a₀ n₀ x.val / kerrNUTSigma a₀ n₀ x.val ^ 3)) (hz1 i j k l)
  have hc2 := congrArg (fun z : ℤ ↦ (1 / 2 : ℝ) * ((z : ℝ) *
    kerrNUTN2 M₀ a₀ n₀ x.val / kerrNUTSigma a₀ n₀ x.val ^ 3)) (hz2 i j k l)
  simp only [sumFin4, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_ofNat,
    lorentzSignZ_cast] at hc1 hc2
  rw [h1]; simp only [Fin.sum_univ_four] at *; linear_combination hc1 + hc2

/-- Closed-form right Hodge dual Weyl tensor components of `ingoingKerrNUTMetric M₀ a₀ n₀` on
`kerrNUTLorentzBasis`. -/
theorem weylRightDual_kerrNUTLorentzBasis (M₀ a₀ n₀ : ℝ) (x : kerrNUTDomain a₀ n₀)
    (i j k l : Fin 4) :
    weylRightDual (ingoingKerrNUTMetric M₀ a₀ n₀) (kerrNUTOrientation a₀ n₀) x
        (kerrNUTLorentzBasis M₀ a₀ n₀ x i) (kerrNUTLorentzBasis M₀ a₀ n₀ x j)
        (kerrNUTLorentzBasis M₀ a₀ n₀ x k) (kerrNUTLorentzBasis M₀ a₀ n₀ x l) =
      ((if i < j then (1 : ℝ) else if j < i then -1 else 0) *
        (if k < l then (1 : ℝ) else if l < k then -1 else 0)) *
        let N₁ := kerrNUTN1 M₀ a₀ n₀ x.val; let N₂ := kerrNUTN2 M₀ a₀ n₀ x.val
        let S3 := kerrNUTSigma a₀ n₀ x.val ^ 3
        match min i j, max i j, min k l, max k l with
        | 0, 1, 0, 1 => 2 * N₂ / S3 | 2, 3, 2, 3 => -2 * N₂ / S3
        | 0, 1, 2, 3 | 2, 3, 0, 1 => 2 * N₁ / S3
        | 0, 2, 0, 2 | 0, 3, 0, 3 => -N₂ / S3 | 1, 2, 1, 2 | 1, 3, 1, 3 => N₂ / S3
        | 0, 2, 1, 3 | 1, 3, 0, 2 => N₁ / S3 | 0, 3, 1, 2 | 1, 2, 0, 3 => -N₁ / S3
        | _, _, _, _ => 0 := by
  simp only [kerrNUTLorentzBasis_apply, weylRightDual_lorentz_eq]
  by_cases hij : i = j
  · subst hij; simp [knSDTab, cmpZ]
  by_cases hkl : k = l
  · subst hkl; simp [knSDTab, cmpZ]
  have hab : min i j < max i j := min_lt_max.mpr hij
  have hcd : min k l < max k l := min_lt_max.mpr hkl
  simp only [knSDTab, Int.cast_mul, cmpZ_castR]
  generalize min i j = a at hab ⊢; generalize max i j = b at hab ⊢
  generalize min k l = c at hcd ⊢; generalize max k l = d at hcd ⊢
  have hfac :
      (((if i < j then (1 : ℝ) else if j < i then -1 else 0) *
          (if k < l then (1 : ℝ) else if l < k then -1 else 0)) *
          ((knMatchZ a b c d).2 : ℝ) * kerrNUTN1 M₀ a₀ n₀ x.val +
        ((if i < j then (1 : ℝ) else if j < i then -1 else 0) *
          (if k < l then (1 : ℝ) else if l < k then -1 else 0)) *
          ((knMatchZ a b c d).1 : ℝ) * kerrNUTN2 M₀ a₀ n₀ x.val) /
          kerrNUTSigma a₀ n₀ x.val ^ 3 =
      ((if i < j then (1 : ℝ) else if j < i then -1 else 0) *
        (if k < l then (1 : ℝ) else if l < k then -1 else 0)) *
        ((((knMatchZ a b c d).2 : ℝ) * kerrNUTN1 M₀ a₀ n₀ x.val +
          ((knMatchZ a b c d).1 : ℝ) * kerrNUTN2 M₀ a₀ n₀ x.val) /
          kerrNUTSigma a₀ n₀ x.val ^ 3) := by ring
  rw [hfac, knMatchVal_real_dual (kerrNUTN1 M₀ a₀ n₀ x.val) (kerrNUTN2 M₀ a₀ n₀ x.val)
    (kerrNUTSigma a₀ n₀ x.val ^ 3) hab hcd]
  rfl

/-! ### 3. Self-Dual Weyl Expansion, Complex Scalars, and Petrov Type D -/

private lemma selfDualWeyl_lorentz_eq_cplxZ (M₀ a₀ n₀ : ℝ) (x : kerrNUTDomain a₀ n₀)
    (i j k l : Fin 4) :
    selfDualWeyl (ingoingKerrNUTMetric M₀ a₀ n₀) (kerrNUTOrientation a₀ n₀) x
        (kerrNUTLorentzFrame M₀ a₀ n₀ i x) (kerrNUTLorentzFrame M₀ a₀ n₀ j x)
        (kerrNUTLorentzFrame M₀ a₀ n₀ k x) (kerrNUTLorentzFrame M₀ a₀ n₀ l x) =
      (1 / 2 : ℂ) * kerrNUTWeylW M₀ a₀ n₀ x.val * cplxZ (knSDTab i j k l) := by
  rw [selfDualWeyl_apply, penroseWeyl_lorentz_eq, weylRightDual_lorentz_eq, kerrNUTWeylW_eq_N1_N2]
  simp only [cplxZ]; push_cast; ring_nf; simp only [Complex.I_sq]; ring

/-- Closed-form self-dual Weyl curvature components of `ingoingKerrNUTMetric M₀ a₀ n₀` on
`kerrNUTLorentzBasis`. -/
theorem selfDualWeyl_kerrNUTLorentzBasis (M₀ a₀ n₀ : ℝ) (x : kerrNUTDomain a₀ n₀)
    (i j k l : Fin 4) :
    selfDualWeyl (ingoingKerrNUTMetric M₀ a₀ n₀) (kerrNUTOrientation a₀ n₀) x
        (kerrNUTLorentzBasis M₀ a₀ n₀ x i) (kerrNUTLorentzBasis M₀ a₀ n₀ x j)
        (kerrNUTLorentzBasis M₀ a₀ n₀ x k) (kerrNUTLorentzBasis M₀ a₀ n₀ x l) =
      ((if i < j then (1 : ℂ) else if j < i then -1 else 0) *
        (if k < l then (1 : ℂ) else if l < k then -1 else 0)) *
        kerrNUTWeylW M₀ a₀ n₀ x.val *
          match min i j, max i j, min k l, max k l with
          | 0, 1, 0, 1 => 1 | 2, 3, 2, 3 => -1 | 0, 1, 2, 3 | 2, 3, 0, 1 => Complex.I
          | 0, 2, 0, 2 | 0, 3, 0, 3 => -(1 / 2 : ℂ) | 1, 2, 1, 2 | 1, 3, 1, 3 => (1 / 2 : ℂ)
          | 0, 2, 1, 3 | 1, 3, 0, 2 => (1 / 2 : ℂ) * Complex.I
          | 0, 3, 1, 2 | 1, 2, 0, 3 => -(1 / 2 : ℂ) * Complex.I
          | _, _, _, _ => 0 := by
  simp only [kerrNUTLorentzBasis_apply, selfDualWeyl_lorentz_eq_cplxZ]
  by_cases hij : i = j
  · subst hij; simp [knSDTab, cmpZ, cplxZ]
  by_cases hkl : k = l
  · subst hkl; simp [knSDTab, cmpZ, cplxZ]
  have hab : min i j < max i j := min_lt_max.mpr hij
  have hcd : min k l < max k l := min_lt_max.mpr hkl
  simp only [knSDTab, cplxZ, Int.cast_mul, cmpZ_castC]
  generalize min i j = a at hab ⊢; generalize max i j = b at hab ⊢
  generalize min k l = c at hcd ⊢; generalize max k l = d at hcd ⊢
  have hfac :
      (1 / 2 : ℂ) * kerrNUTWeylW M₀ a₀ n₀ x.val *
          (((if i < j then (1 : ℂ) else if j < i then -1 else 0) *
              (if k < l then (1 : ℂ) else if l < k then -1 else 0)) *
              ((knMatchZ a b c d).1 : ℂ) +
            Complex.I * (((if i < j then (1 : ℂ) else if j < i then -1 else 0) *
              (if k < l then (1 : ℂ) else if l < k then -1 else 0)) *
              ((knMatchZ a b c d).2 : ℂ))) =
        ((if i < j then (1 : ℂ) else if j < i then -1 else 0) *
          (if k < l then (1 : ℂ) else if l < k then -1 else 0)) *
          kerrNUTWeylW M₀ a₀ n₀ x.val * ((1 / 2 : ℂ) * cplxZ (knMatchZ a b c d)) := by
    simp only [cplxZ]; ring
  rw [hfac, knMatchVal_cplx_sd hab hcd]
  rfl

private lemma selfDualMetricG_kerrNUTLorentzFrame (M₀ a₀ n₀ : ℝ) (x : kerrNUTDomain a₀ n₀)
    (i j k l : Fin 4) :
    selfDualMetricG (ingoingKerrNUTMetric M₀ a₀ n₀) (kerrNUTOrientation a₀ n₀) x
        (kerrNUTLorentzFrame M₀ a₀ n₀ i x) (kerrNUTLorentzFrame M₀ a₀ n₀ j x)
        (kerrNUTLorentzFrame M₀ a₀ n₀ k x) (kerrNUTLorentzFrame M₀ a₀ n₀ l x) =
      (1 / 2 : ℂ) * cplxZ (bivZ i j k l, -etaZ i j k l) := by
  let B := kerrNUTLorentzBasis M₀ a₀ n₀ x; simp_rw [← kerrNUTLorentzBasis_apply M₀ a₀ n₀ x]
  rw [selfDualMetricG_apply, lorentzianVolumeForm_eq_det_of_lorentzBasis _ _ _ B
    (kerrNUTLorentzBasis_orientation M₀ a₀ n₀ x) (ingoingKerrNUTMetric_lorentzBasis M₀ a₀ n₀ x),
    basis_det_eq_etaZ]
  simp only [kerrNUTLorentzBasis_apply, bivectorMetricG_apply, ingoingKerrNUTMetric_lorentzFrame,
    cplxZ, ← lorentzSignZ_cast, bivZ]
  split_ifs <;> push_cast <;> ring

/-- Relation `G(e₀, e₁, u, v) = Σ⁻¹ G(U₀, U₁, u, v)` linking the Lorentzian basis bivector
`(e₀, e₁)` to the square-root-free rational frame bivector `(U₀, U₁)`. -/
theorem selfDualMetricG_kerrNUTRationalFrame_01 (M₀ a₀ n₀ : ℝ) (x : kerrNUTDomain a₀ n₀)
    (u v : TangentSpace 𝓘(ℝ, E4) x) :
    selfDualMetricG (ingoingKerrNUTMetric M₀ a₀ n₀) (kerrNUTOrientation a₀ n₀) x
        (kerrNUTLorentzBasis M₀ a₀ n₀ x 0) (kerrNUTLorentzBasis M₀ a₀ n₀ x 1) u v =
      (kerrNUTSigma a₀ n₀ x.val : ℂ)⁻¹ *
        selfDualMetricG (ingoingKerrNUTMetric M₀ a₀ n₀) (kerrNUTOrientation a₀ n₀) x
          (kerrNUTRationalFrame a₀ n₀ 0 x) (kerrNUTRationalFrame a₀ n₀ 1 x) u v := by
  let g := ingoingKerrNUTMetric M₀ a₀ n₀; let o := kerrNUTOrientation a₀ n₀
  let M := selfDualMetricG g o x; let η := lorentzianVolumeForm g o x
  have hself (p : TangentSpace 𝓘(ℝ, E4) x) : M p p u v = 0 := by
    simp only [M, selfDualMetricG_apply, bivectorMetricG_apply]
    rw [η.map_eq_zero_of_eq ![p, p, u, v] (i := 0) (j := 1) rfl (by decide)]; simp; ring
  have hswap : M (kerrNUTRationalFrame a₀ n₀ 1 x) (kerrNUTRationalFrame a₀ n₀ 0 x) u v =
      -M (kerrNUTRationalFrame a₀ n₀ 0 x) (kerrNUTRationalFrame a₀ n₀ 1 x) u v := by
    simp only [M, selfDualMetricG_apply, bivectorMetricG_apply]
    have hs : ![kerrNUTRationalFrame a₀ n₀ 1 x, kerrNUTRationalFrame a₀ n₀ 0 x, u, v] =
        ![kerrNUTRationalFrame a₀ n₀ 0 x, kerrNUTRationalFrame a₀ n₀ 1 x, u, v] ∘
          Equiv.swap (0 : Fin 4) 1 := by ext i; fin_cases i <;> rfl
    rw [hs, η.map_swap _ (by decide : (0 : Fin 4) ≠ 1)]; simp; ring
  have hrt2 : (Real.sqrt 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hs2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hsig : (kerrNUTSigma a₀ n₀ x.val : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sig_val_ne x)
  simp only [kerrNUTLorentzBasis_apply, kerrNUTLorentzFrame_def]; change M _ _ u v = _
  simp only [map_smul, map_add, LinearMap.smul_apply, LinearMap.add_apply, Complex.real_smul,
    hself, hswap, mul_zero, add_zero, zero_add]
  push_cast; field_simp [hrt2, hsig]; rw [hs2]; ring

private lemma sum_lorentz_quad4 {V : Type*} [AddCommGroup V] [Module ℝ V]
    (B : Module.Basis (Fin 4) ℝ V) (W G : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℂ)
    (z : V →ₗ[ℝ] V →ₗ[ℝ] ℂ) (w0 : ℂ) (h : ∀ i j k l : Fin 4, W (B i) (B j) (B k) (B l) =
      w0 * (G (B i) (B j) (B k) (B l) + 6 * z (B i) (B j) * z (B k) (B l)))
    (a b c d : V) : W a b c d = w0 * (G a b c d + 6 * z a b * z c d) := by
  let D : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℂ := LinearMap.mk₂ ℝ (fun u v ↦ LinearMap.mk₂ ℝ
    (fun p q ↦ W u v p q - w0 * (G u v p q + 6 * z u v * z p q))
    (fun _ _ _ ↦ by simp [map_add, mul_add]; ring) (fun _ _ _ ↦ by simp [Complex.real_smul]; ring)
    (fun _ _ _ ↦ by simp [map_add, mul_add]; ring) (fun _ _ _ ↦ by simp [Complex.real_smul]; ring))
    (fun _ _ _ ↦ by ext; simp [map_add]; ring) (fun _ _ _ ↦ by ext; simp [Complex.real_smul]; ring)
    (fun _ _ _ ↦ by ext; simp [map_add]; ring) (fun _ _ _ ↦ by ext; simp [Complex.real_smul]; ring)
  have hD : D = 0 := B.ext fun i ↦ B.ext fun j ↦ B.ext fun k ↦ B.ext fun l ↦ by simp [D, h i j k l]
  have h0 : D a b c d = 0 := by rw [hD]; simp
  exact sub_eq_zero.mp h0

/-- Canonical Petrov type D rank-`1` eigen-bivector expansion of `selfDualWeyl` on
`ingoingKerrNUTMetric` in terms of the Lorentzian basis `(e₀, e₁)`. -/
theorem selfDualWeyl_ingoingKerrNUTMetric_lorentz_eq (M₀ a₀ n₀ : ℝ) (x : kerrNUTDomain a₀ n₀)
    (a b c d : TangentSpace 𝓘(ℝ, E4) x) :
    let g := ingoingKerrNUTMetric M₀ a₀ n₀; let o := kerrNUTOrientation a₀ n₀
    let e := kerrNUTLorentzBasis M₀ a₀ n₀ x
    selfDualWeyl g o x a b c d =
      kerrNUTWeylW M₀ a₀ n₀ x.val *
        (selfDualMetricG g o x a b c d +
          6 * selfDualMetricG g o x (e 0) (e 1) a b * selfDualMetricG g o x (e 0) (e 1) c d) := by
  let g := ingoingKerrNUTMetric M₀ a₀ n₀; let o := kerrNUTOrientation a₀ n₀
  let B := kerrNUTLorentzBasis M₀ a₀ n₀ x
  refine sum_lorentz_quad4 B (selfDualWeyl g o x) (selfDualMetricG g o x)
    (selfDualMetricG g o x (B 0) (B 1)) (kerrNUTWeylW M₀ a₀ n₀ x.val) ?_ a b c d
  intro i j k l
  simp only [B, kerrNUTLorentzBasis_apply, g, o, selfDualWeyl_lorentz_eq_cplxZ,
    selfDualMetricG_kerrNUTLorentzFrame]
  have hsd := congrArg cplxZ (knSDZ_eq_tab i j k l)
  have hm := cplxZ_mul (bivZ 0 1 i j, -etaZ 0 1 i j) (bivZ 0 1 k l, -etaZ 0 1 k l)
  simp only [knSDZ, g01Z, cplxZ] at hsd hm ⊢; rw [← hsd]
  trans kerrNUTWeylW M₀ a₀ n₀ x.val *
    ((1 / 2 : ℂ) * ((bivZ i j k l : ℂ) + Complex.I * ((-etaZ i j k l : ℤ) : ℂ)) +
      (3 / 2 : ℂ) * (((bivZ 0 1 i j : ℂ) + Complex.I * ((-etaZ 0 1 i j : ℤ) : ℂ)) *
        ((bivZ 0 1 k l : ℂ) + Complex.I * ((-etaZ 0 1 k l : ℤ) : ℂ))))
  · rw [← hm]; simp only [Int.cast_add, Int.cast_mul, Int.cast_ofNat]; ring
  · simp only [Int.cast_neg]; ring

/-- Global square-root-free Petrov type D eigen-bivector expansion of `selfDualWeyl` on
`ingoingKerrNUTMetric` in terms of `kerrNUTRationalFrame` `(U₀, U₁)`. -/
theorem selfDualWeyl_ingoingKerrNUTMetric_eq (M₀ a₀ n₀ : ℝ) (x : kerrNUTDomain a₀ n₀)
    (a b c d : TangentSpace 𝓘(ℝ, E4) x) :
    let g := ingoingKerrNUTMetric M₀ a₀ n₀; let o := kerrNUTOrientation a₀ n₀
    let U := fun k ↦ kerrNUTRationalFrame a₀ n₀ k x
    selfDualWeyl g o x a b c d =
      kerrNUTWeylW M₀ a₀ n₀ x.val *
        (selfDualMetricG g o x a b c d +
          (6 / (kerrNUTSigma a₀ n₀ x.val : ℂ) ^ 2) *
            selfDualMetricG g o x (U 0) (U 1) a b * selfDualMetricG g o x (U 0) (U 1) c d) := by
  dsimp only
  rw [selfDualWeyl_ingoingKerrNUTMetric_lorentz_eq,
    selfDualMetricG_kerrNUTRationalFrame_01 M₀ a₀ n₀ x a b,
    selfDualMetricG_kerrNUTRationalFrame_01 M₀ a₀ n₀ x c d]; ring

/-- Exact quadratic complex Weyl scalar `a = 24 * kerrNUTWeylW^2` of `ingoingKerrNUTMetric`. -/
theorem weylScalarA_ingoingKerrNUTMetric (M₀ a₀ n₀ : ℝ) (x : kerrNUTDomain a₀ n₀) :
    weylScalarA (ingoingKerrNUTMetric M₀ a₀ n₀) (kerrNUTOrientation a₀ n₀) x =
      24 * kerrNUTWeylW M₀ a₀ n₀ x.val ^ 2 := by
  rw [weylScalarA_eq_sum_lorentzBasis _ _ _ (kerrNUTLorentzBasis M₀ a₀ n₀ x)
    (ingoingKerrNUTMetric_lorentzBasis M₀ a₀ n₀ x)]
  simp only [kerrNUTLorentzBasis_apply, selfDualWeyl_lorentz_eq_cplxZ, mul_assoc, mul_pow, cplxZ_sq]
  have h96 : czSum4 (fun i ↦ czSum4 fun j ↦ czSum4 fun k ↦ czSum4 fun l ↦
      let c := lorentzSignZ i * lorentzSignZ j * lorentzSignZ k * lorentzSignZ l
      let z := czMul (knSDTab i j k l) (knSDTab i j k l); (c * z.1, c * z.2)) = (96, 0) := by
    decide
  have hc := congrArg cplxZ h96
  simp only [← cplxZ_sum4, cplxZ_smul, Int.cast_mul, lorentzSignZ_castC] at hc
  rw [show cplxZ (96, 0) = 96 from by simp [cplxZ]] at hc
  trans ((1 / 2 : ℂ) ^ 2 * kerrNUTWeylW M₀ a₀ n₀ x.val ^ 2) * 96
  · rw [← hc]; simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  · ring

/-- `weylScalarA` of `ingoingKerrNUTMetric` is nonzero iff `M₀ ≠ 0 ∨ n₀ ≠ 0`. -/
theorem weylScalarA_ingoingKerrNUTMetric_ne_zero_iff (M₀ a₀ n₀ : ℝ) (x : kerrNUTDomain a₀ n₀) :
    weylScalarA (ingoingKerrNUTMetric M₀ a₀ n₀) (kerrNUTOrientation a₀ n₀) x ≠ 0 ↔
      M₀ ≠ 0 ∨ n₀ ≠ 0 := by
  rw [weylScalarA_ingoingKerrNUTMetric, mul_ne_zero_iff, pow_ne_zero_iff (by norm_num),
    iff_true_intro (by norm_num : (24 : ℂ) ≠ 0), true_and, kerrNUTWeylW_ne_zero_iff]

private lemma selfDualWeylCompose_kerrNUTLorentzFrame (M₀ a₀ n₀ : ℝ) (x : kerrNUTDomain a₀ n₀)
    (i j k l : Fin 4) :
    selfDualWeylCompose (ingoingKerrNUTMetric M₀ a₀ n₀) (kerrNUTOrientation a₀ n₀) x
        (kerrNUTLorentzFrame M₀ a₀ n₀ i x) (kerrNUTLorentzFrame M₀ a₀ n₀ j x)
        (kerrNUTLorentzFrame M₀ a₀ n₀ k x) (kerrNUTLorentzFrame M₀ a₀ n₀ l x) =
      ((1 / 2 : ℂ) * kerrNUTWeylW M₀ a₀ n₀ x.val) ^ 2 * cplxZ (knCompZ i j k l) := by
  rw [selfDualWeylCompose_eq_sum_lorentzBasis _ _ _ (kerrNUTLorentzBasis M₀ a₀ n₀ x)
    (ingoingKerrNUTMetric_lorentzBasis M₀ a₀ n₀ x)]
  simp only [kerrNUTLorentzBasis_apply, selfDualWeyl_lorentz_eq_cplxZ]
  have hcomp : ∀ a b c d : Fin 4, czSum4 (fun p ↦ czSum4 fun q ↦
      let s := lorentzSignZ p * lorentzSignZ q; let z := czMul (knSDTab a b p q) (knSDTab p q c d)
      (s * z.1, s * z.2)) = knCompZ a b c d := by decide
  have hc := congrArg cplxZ (hcomp i j k l)
  simp only [← cplxZ_sum4, cplxZ_smul, cplxZ_mul, Int.cast_mul, lorentzSignZ_castC] at hc
  rw [← hc]; simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma dualBasis_kerrNUTLorentzBasis (M₀ a₀ n₀ : ℝ) (x : kerrNUTDomain a₀ n₀)
    (i : Fin 4) : ((ingoingKerrNUTMetric M₀ a₀ n₀ x).toBilinForm.dualBasis
      ((ingoingKerrNUTMetric M₀ a₀ n₀).nondegenerate x) (kerrNUTLorentzBasis M₀ a₀ n₀ x)) i =
      lorentzSign4 i • kerrNUTLorentzFrame M₀ a₀ n₀ i x := by
  refine congrFun (((ingoingKerrNUTMetric M₀ a₀ n₀ x).toBilinForm.dualBasis_eq_iff
    ((ingoingKerrNUTMetric M₀ a₀ n₀).nondegenerate x) (kerrNUTLorentzBasis M₀ a₀ n₀ x)
    fun k ↦ lorentzSign4 k • kerrNUTLorentzFrame M₀ a₀ n₀ k x).2 fun k j ↦ ?_) i
  simp only [ContinuousLinearMap.toBilinForm_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
    kerrNUTLorentzBasis_apply, ingoingKerrNUTMetric_lorentzFrame]
  by_cases hkj : k = j <;> simp [hkj, eq_comm, ← sq, lorentzSign4_sq]

/-- Exact cubic complex Weyl scalar `b = -48 * kerrNUTWeylW^3` of `ingoingKerrNUTMetric`. -/
theorem weylScalarB_ingoingKerrNUTMetric (M₀ a₀ n₀ : ℝ) (x : kerrNUTDomain a₀ n₀) :
    weylScalarB (ingoingKerrNUTMetric M₀ a₀ n₀) (kerrNUTOrientation a₀ n₀) x =
      -48 * kerrNUTWeylW M₀ a₀ n₀ x.val ^ 3 := by
  rw [weylScalarB_eq_sum_compose_dualBasis _ _ _ (kerrNUTLorentzBasis M₀ a₀ n₀ x)]
  simp only [dualBasis_kerrNUTLorentzBasis, kerrNUTLorentzBasis_apply, map_smul,
    LinearMap.smul_apply, Complex.real_smul, selfDualWeylCompose_kerrNUTLorentzFrame,
    selfDualWeyl_lorentz_eq_cplxZ]
  have hm384 : czSum4 (fun i ↦ czSum4 fun j ↦ czSum4 fun p ↦ czSum4 fun q ↦
      let s := lorentzSignZ i * lorentzSignZ j * lorentzSignZ p * lorentzSignZ q
      let z := czMul (knCompZ i j p q) (knSDTab p q i j); (s * z.1, s * z.2)) = (-384, 0) := by
    decide
  have hc := congrArg cplxZ hm384
  simp only [← cplxZ_sum4, cplxZ_smul, cplxZ_mul, Int.cast_mul, lorentzSignZ_castC] at hc
  rw [show cplxZ (-384, 0) = -384 from by simp [cplxZ]] at hc
  trans ((1 / 2 : ℂ) * kerrNUTWeylW M₀ a₀ n₀ x.val) ^ 3 * (-384)
  · rw [← hc]; simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  · ring

/-- Exact complex Weyl eigenvalue scalar `weylScalarW = -b / (2a)` of `ingoingKerrNUTMetric`. -/
theorem weylScalarW_ingoingKerrNUTMetric (M₀ a₀ n₀ : ℝ) (x : kerrNUTDomain a₀ n₀) :
    weylScalarW (ingoingKerrNUTMetric M₀ a₀ n₀) (kerrNUTOrientation a₀ n₀) x =
      if M₀ = 0 ∧ n₀ = 0 then 0 else kerrNUTWeylW M₀ a₀ n₀ x.val := by
  rw [weylScalarW_def, weylScalarA_ingoingKerrNUTMetric, weylScalarB_ingoingKerrNUTMetric]
  by_cases hMn : M₀ = 0 ∧ n₀ = 0
  · simp [hMn, kerrNUTWeylW_def]
  · have hw : kerrNUTWeylW M₀ a₀ n₀ x.val ≠ 0 :=
      (kerrNUTWeylW_ne_zero_iff M₀ a₀ n₀ x).mpr (not_and_or.mp hMn)
    rw [ite_eq_right_iff.mpr fun h ↦ (hMn h).elim]; field_simp [hw]; ring

/-- Closed-form complex Weyl eigenvalue scalar `weylScalarW` in disjunctive non-vanishing form. -/
theorem weylScalarW_ingoingKerrNUTMetric_formula (M₀ a₀ n₀ : ℝ) (x : kerrNUTDomain a₀ n₀) :
    weylScalarW (ingoingKerrNUTMetric M₀ a₀ n₀) (kerrNUTOrientation a₀ n₀) x =
      if M₀ ≠ 0 ∨ n₀ ≠ 0 then kerrNUTWeylW M₀ a₀ n₀ x.val else 0 := by
  rw [weylScalarW_ingoingKerrNUTMetric]
  by_cases hM : M₀ = 0 <;> by_cases hn : n₀ = 0 <;> simp [hM, hn]

/-- For ALL `(M₀, a₀, n₀)`, `ingoingKerrNUTMetric M₀ a₀ n₀` satisfies `petrovTensorD = 0`. -/
theorem petrovTensorD_ingoingKerrNUTMetric_eq_zero (M₀ a₀ n₀ : ℝ) (x : kerrNUTDomain a₀ n₀) :
    petrovTensorD (ingoingKerrNUTMetric M₀ a₀ n₀) (kerrNUTOrientation a₀ n₀) x = 0 := by
  let B := kerrNUTLorentzBasis M₀ a₀ n₀ x
  refine B.ext fun i ↦ B.ext fun j ↦ B.ext fun k ↦ B.ext fun l ↦ ?_
  rw [petrovTensorD_apply]
  simp only [B, kerrNUTLorentzBasis_apply, LinearMap.zero_apply,
    selfDualWeylCompose_kerrNUTLorentzFrame, weylScalarA_ingoingKerrNUTMetric,
    weylScalarB_ingoingKerrNUTMetric, selfDualWeyl_lorentz_eq_cplxZ,
    selfDualMetricG_kerrNUTLorentzFrame M₀ a₀ n₀]
  by_cases hMn : M₀ = 0 ∧ n₀ = 0
  · simp [hMn, kerrNUTWeylW_def]
  · have hw : kerrNUTWeylW M₀ a₀ n₀ x.val ≠ 0 :=
      (kerrNUTWeylW_ne_zero_iff M₀ a₀ n₀ x).mpr (not_and_or.mp hMn)
    simp only [knCompZ, cplxZ, Int.cast_sub, Int.cast_mul, Int.cast_neg, Int.cast_ofNat]
    field_simp [hw]; ring

/-- `ingoingKerrNUTMetric M₀ a₀ n₀` is of Petrov type D at `x` iff `M₀ ≠ 0 ∨ n₀ ≠ 0`. -/
theorem isPetrovTypeDAt_ingoingKerrNUTMetric_iff (M₀ a₀ n₀ : ℝ) (x : kerrNUTDomain a₀ n₀) :
    IsPetrovTypeDAt (ingoingKerrNUTMetric M₀ a₀ n₀) (kerrNUTOrientation a₀ n₀) x ↔
      M₀ ≠ 0 ∨ n₀ ≠ 0 := by
  rw [isPetrovTypeDAt_iff_of_isLorentzianMetric (ingoingKerrNUTMetric M₀ a₀ n₀)
      (kerrNUTOrientation a₀ n₀) (isLorentzianMetric_ingoingKerrNUTMetric M₀ a₀ n₀),
    weylScalarA_ingoingKerrNUTMetric_ne_zero_iff,
    iff_true_intro (petrovTensorD_ingoingKerrNUTMetric_eq_zero M₀ a₀ n₀ x), and_true]

/-- Whenever `M₀ ≠ 0 ∨ n₀ ≠ 0`, `ingoingKerrNUTMetric M₀ a₀ n₀` is globally of Petrov type D. -/
theorem isPetrovTypeD_ingoingKerrNUTMetric {M₀ a₀ n₀ : ℝ} (hMn : M₀ ≠ 0 ∨ n₀ ≠ 0) :
    IsPetrovTypeD (ingoingKerrNUTMetric M₀ a₀ n₀) (kerrNUTOrientation a₀ n₀) :=
  (isPetrovTypeD_def _ _).mpr fun x ↦ (isPetrovTypeDAt_ingoingKerrNUTMetric_iff M₀ a₀ n₀ x).mpr hMn

end Lorentzian

end
