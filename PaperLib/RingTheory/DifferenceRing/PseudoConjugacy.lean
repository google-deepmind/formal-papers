module

public import PaperLib.RingTheory.DifferenceRing.PseudoOperator
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Conjugacy and Triple-Product Integrability for Formal Pseudo-Difference Operators

Building on the formal Taylor and Laurent pseudo-difference operator rings
`DifferenceRing.TaylorDiffOp R σ` and `DifferenceRing.LaurentDiffOp R σ` from
`PaperLib.RingTheory.DifferenceRing.PseudoOperator`, this module develops the low-order
coefficient extraction, matrix determinant and trace conservation laws, and local 3-term
triple-product expansions for operator conjugacy:

- **Formal Taylor conjugacy (`DifferenceRing.TaylorDiffOp`)**:
  - `DifferenceRing.TaylorDiffOp.conjugacy_coeff_neg_one`: first-order conjugacy equation
    $\tau(R_{-1}) = G_0^{-1} R_{-1} \sigma^{-1}(G_0)$ under $G_T \tau(\mathfrak{R}_T) =
    \mathfrak{R}_T G_T$ when $G_0 \in R^\times$.
  - `DifferenceRing.TaylorDiffOp.conjugacy_coeff_zero`: repaired second-order conjugacy equation
    $\tau(R_0) - G_0^{-1} R_0 G_0 = G_0^{-1} R_{-1} \sigma^{-1}(G_1) - G_0^{-1} G_1
    \sigma(G_0^{-1} R_{-1} \sigma^{-1}(G_1)) G_1^{-1} G_0$ when $G_0, G_1 \in R^\times$.
  - `DifferenceRing.TaylorDiffOp.det_conjugacy_coeff_neg_one`,
    `DifferenceRing.TaylorDiffOp.trace_conjugacy_coeff_zero`: determinant and repaired trace
    conservation identities over any commutative difference ring.
  - `DifferenceRing.TaylorDiffOp.localTriple_coeffs`: exact $S^{-3}$, $S^{-2}$, and $S^{-1}$
    coefficients of a singular local 3-term triple product $A \mathfrak{R}_T B$.
- **Formal Laurent conjugacy (`DifferenceRing.LaurentDiffOp`)**:
  - `DifferenceRing.LaurentDiffOp.conjugacy_coeff_one`,
    `DifferenceRing.LaurentDiffOp.conjugacy_coeff_zero`: first- and second-order Laurent conjugacy
    equations under $B_L \tau(\mathfrak{R}_L) = \mathfrak{R}_L B_L$.
  - `DifferenceRing.LaurentDiffOp.det_conjugacy_coeff_one`,
    `DifferenceRing.LaurentDiffOp.trace_conjugacy_coeff_zero`: determinant and trace conservation
    identities over any commutative difference ring.
  - `DifferenceRing.LaurentDiffOp.localTriple_coeffs`: exact $S^3$, $S^2$, and $S^1$ coefficients
    of a singular local 3-term triple product $A \mathfrak{R}_L B$.

## Main declarations

- `DifferenceRing.TaylorDiffOp.mul_taylor_order_neg_one_coeffs`,
  `DifferenceRing.TaylorDiffOp.mul_taylor_conj_order_neg_one_coeffs`
- `DifferenceRing.TaylorDiffOp.conjugacy_coeff_neg_one`,
  `DifferenceRing.TaylorDiffOp.conjugacy_coeff_zero`
- `DifferenceRing.TaylorDiffOp.det_conjugacy_coeff_neg_one`,
  `DifferenceRing.TaylorDiffOp.trace_conjugacy_coeff_zero`
- `DifferenceRing.TaylorDiffOp.localTriple_coeffs`
- `DifferenceRing.LaurentDiffOp.conjugacy_coeff_one`,
  `DifferenceRing.LaurentDiffOp.conjugacy_coeff_zero`
- `DifferenceRing.LaurentDiffOp.det_conjugacy_coeff_one`,
  `DifferenceRing.LaurentDiffOp.trace_conjugacy_coeff_zero`
- `DifferenceRing.LaurentDiffOp.localTriple_coeffs`

## References

* Louis Brady, Pavlos Xenitidis, *Systems of difference equations, symmetries and integrability
  conditions*, arXiv:2209.00524 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped BigOperators

namespace DifferenceRing

private lemma zpow_neg_two_apply {R : Type*} [Ring R] (σ : R ≃+* R) (r : R) :
    (σ ^ (-2 : ℤ)) r = σ.symm (σ.symm r) := by
  have hz : (-2 : ℤ) = (-1 : ℤ) + (-1 : ℤ) := by omega
  rw [hz, zpow_add, zpow_neg_one]
  rfl

namespace TaylorDiffOp

section TaylorConjugacyIntegrability

variable {R : Type*} [Ring R] {σ : R ≃+* R}

/-- Extraction of the `S⁻¹` and `S⁰` coefficients of the formal Taylor product `R_T * G_T`
where `R_T` has Taylor order `≥ -1` and `G_T` has Taylor order `≥ 0`. -/
theorem mul_taylor_order_neg_one_coeffs (R_T G_T : TaylorDiffOp R σ)
    (hR : ∀ i < (-1 : ℤ), R_T.coeff i = 0) (hG : ∀ j < (0 : ℤ), G_T.coeff j = 0) :
    (R_T * G_T).coeff (-1) = R_T.coeff (-1) * σ.symm (G_T.coeff 0) ∧
      (R_T * G_T).coeff 0 = R_T.coeff (-1) * σ.symm (G_T.coeff 1) + R_T.coeff 0 * G_T.coeff 0 := by
  constructor
  · rw [coeff_mul_eq_sum_Icc R_T G_T hR hG (-1)]
    have hz : (-1 : ℤ) - 0 = -1 := by omega
    have hn : (-1 : ℤ) - (-1) = 0 := by omega
    rw [hz, Finset.Icc_self, Finset.sum_singleton, hn, zpow_neg_one]
    rfl
  · rw [coeff_mul_eq_sum_Icc R_T G_T hR hG 0]
    have hI : Finset.Icc (-1 : ℤ) ((0 : ℤ) - 0) = {-1, 0} := by ext z; simp; omega
    have h1 : (0 : ℤ) - (-1) = 1 := by omega
    have h0 : (0 : ℤ) - 0 = 0 := by omega
    rw [hI, Finset.sum_pair (by omega), h1, h0, zpow_neg_one, zpow_zero]
    rfl

/-- Extraction of the `S⁻¹` and `S⁰` coefficients of the formal Taylor product `G_T * τ(R_T)`
where `G_T` has Taylor order `≥ 0` and `R_T` has Taylor order `≥ -1`. -/
theorem mul_taylor_conj_order_neg_one_coeffs (G_T R_T : TaylorDiffOp R σ)
    (τ : R ≃+* R) (hcomm : ∀ r : R, τ (σ r) = σ (τ r))
    (hG : ∀ i < (0 : ℤ), G_T.coeff i = 0) (hR : ∀ j < (-1 : ℤ), R_T.coeff j = 0) :
    (G_T * mapRingHom τ hcomm R_T).coeff (-1) = G_T.coeff 0 * τ (R_T.coeff (-1)) ∧
      (G_T * mapRingHom τ hcomm R_T).coeff 0 =
        G_T.coeff 0 * τ (R_T.coeff 0) + G_T.coeff 1 * σ (τ (R_T.coeff (-1))) := by
  have hτR : ∀ j < (-1 : ℤ), (mapRingHom τ hcomm R_T).coeff j = 0 :=
    fun j hj ↦ by simp [hR j hj]
  constructor
  · rw [coeff_mul_eq_sum_Icc G_T (mapRingHom τ hcomm R_T) hG hτR (-1)]
    have hz : (-1 : ℤ) - (-1) = 0 := by omega
    have hn : (-1 : ℤ) - 0 = -1 := by omega
    rw [hz, Finset.Icc_self, Finset.sum_singleton, hn, zpow_zero]
    rfl
  · rw [coeff_mul_eq_sum_Icc G_T (mapRingHom τ hcomm R_T) hG hτR 0]
    have hI : Finset.Icc (0 : ℤ) ((0 : ℤ) - (-1)) = {0, 1} := by ext z; simp; omega
    have h0 : (0 : ℤ) - 0 = 0 := by omega
    have h1 : (0 : ℤ) - 1 = -1 := by omega
    rw [hI, Finset.sum_pair (by omega), h0, h1, zpow_zero, zpow_one]
    rfl

/-- First Taylor conjugacy integrability condition: if `G_T * τ(R_T) = R_T * G_T` with
`R_T` of Taylor order `≥ -1`, `G_T` of Taylor order `≥ 0`, and `G_0 ∈ Rˣ`, then
`τ(R_{-1}) = G_0⁻¹ * R_{-1} * σ⁻¹(G_0)`. -/
theorem conjugacy_coeff_neg_one (G_T R_T : TaylorDiffOp R σ)
    (τ : R ≃+* R) (hcomm : ∀ r : R, τ (σ r) = σ (τ r))
    (hG : ∀ i < (0 : ℤ), G_T.coeff i = 0) (hR : ∀ j < (-1 : ℤ), R_T.coeff j = 0)
    (hconj : G_T * mapRingHom τ hcomm R_T = R_T * G_T)
    (G0 : Rˣ) (hG0 : G_T.coeff 0 = G0.val) :
    τ (R_T.coeff (-1)) = G0.inv * R_T.coeff (-1) * σ.symm G0.val := by
  have h1 := (mul_taylor_conj_order_neg_one_coeffs G_T R_T τ hcomm hG hR).1
  have h2 := (mul_taylor_order_neg_one_coeffs R_T G_T hR hG).1
  have h12 : G_T.coeff 0 * τ (R_T.coeff (-1)) = R_T.coeff (-1) * σ.symm (G_T.coeff 0) :=
    h1.symm.trans ((congrArg (fun P : TaylorDiffOp R σ ↦ P.coeff (-1)) hconj).trans h2)
  rw [hG0] at h12
  calc
    τ (R_T.coeff (-1))
        = (G0.inv * G0.val) * τ (R_T.coeff (-1)) := by rw [G0.inv_val, one_mul]
    _ = G0.inv * (G0.val * τ (R_T.coeff (-1))) := mul_assoc _ _ _
    _ = G0.inv * (R_T.coeff (-1) * σ.symm G0.val) := by rw [h12]
    _ = G0.inv * R_T.coeff (-1) * σ.symm G0.val := (mul_assoc _ _ _).symm

/-- Repaired second Taylor conjugacy integrability condition: under `G_T * τ(R_T) = R_T * G_T`,
`τ(R_0) - G_0⁻¹ * R_0 * G_0 =
G_0⁻¹ * R_{-1} * σ⁻¹(G_1) - G_0⁻¹ * G_1 * σ(G_0⁻¹ * R_{-1} * σ⁻¹(G_1)) * G_1⁻¹ * G_0`
whenever `G_0, G_1 ∈ Rˣ`. -/
theorem conjugacy_coeff_zero (G_T R_T : TaylorDiffOp R σ)
    (τ : R ≃+* R) (hcomm : ∀ r : R, τ (σ r) = σ (τ r))
    (hG : ∀ i < (0 : ℤ), G_T.coeff i = 0) (hR : ∀ j < (-1 : ℤ), R_T.coeff j = 0)
    (hconj : G_T * mapRingHom τ hcomm R_T = R_T * G_T)
    (G0 G1 : Rˣ) (hG0 : G_T.coeff 0 = G0.val) (hG1 : G_T.coeff 1 = G1.val) :
    τ (R_T.coeff 0) - G0.inv * R_T.coeff 0 * G0.val =
      G0.inv * R_T.coeff (-1) * σ.symm G1.val -
        G0.inv * G1.val * σ (G0.inv * R_T.coeff (-1) * σ.symm G1.val) * G1.inv * G0.val := by
  have h1 := (mul_taylor_conj_order_neg_one_coeffs G_T R_T τ hcomm hG hR).2
  have h2 := (mul_taylor_order_neg_one_coeffs R_T G_T hR hG).2
  have h0 : G_T.coeff 0 * τ (R_T.coeff 0) + G_T.coeff 1 * σ (τ (R_T.coeff (-1))) =
      R_T.coeff (-1) * σ.symm (G_T.coeff 1) + R_T.coeff 0 * G_T.coeff 0 :=
    h1.symm.trans ((congrArg (fun P : TaylorDiffOp R σ ↦ P.coeff 0) hconj).trans h2)
  have hlead := conjugacy_coeff_neg_one G_T R_T τ hcomm hG hR hconj G0 hG0
  rw [hG0, hG1] at h0
  have hmult : G0.inv * (G0.val * τ (R_T.coeff 0) + G1.val * σ (τ (R_T.coeff (-1)))) =
      G0.inv * (R_T.coeff (-1) * σ.symm G1.val + R_T.coeff 0 * G0.val) :=
    congrArg (G0.inv * ·) h0
  rw [mul_add, mul_add, ← mul_assoc G0.inv G0.val, G0.inv_val, one_mul] at hmult
  have ha := eq_sub_of_add_eq hmult
  have hsub : τ (R_T.coeff 0) - G0.inv * R_T.coeff 0 * G0.val =
      G0.inv * R_T.coeff (-1) * σ.symm G1.val - G0.inv * (G1.val * σ (τ (R_T.coeff (-1)))) := by
    rw [ha, ← mul_assoc G0.inv (R_T.coeff (-1)) (σ.symm G1.val),
      ← mul_assoc G0.inv (R_T.coeff 0) G0.val]
    abel
  rw [hsub, hlead]
  congr 1
  calc
    G0.inv * (G1.val * σ (G0.inv * R_T.coeff (-1) * σ.symm G0.val))
        = G0.inv * (G1.val * (σ G0.inv * σ (R_T.coeff (-1)) * G0.val)) := by
          simp only [map_mul, σ.apply_symm_apply]
    _ = G0.inv * G1.val * σ G0.inv * σ (R_T.coeff (-1)) * G0.val := by
          simp only [mul_assoc]
    _ = G0.inv * G1.val * σ G0.inv * σ (R_T.coeff (-1)) * (G1.val * G1.inv) * G0.val := by
          rw [G1.val_inv, mul_one]
    _ = G0.inv * G1.val * σ (G0.inv * R_T.coeff (-1) * σ.symm G1.val) * G1.inv * G0.val := by
          simp only [map_mul, σ.apply_symm_apply, mul_assoc]

/-- Determinant conservation law for Taylor conjugacy: over any commutative ring `K` equipped with
commuting automorphisms `σ, τ`, if `G_T * τ(R_T) = R_T * G_T`, then
`τ(det(R_{-1})) * det(G_0) = det(R_{-1}) * σ⁻¹(det(G_0))`. -/
theorem det_conjugacy_coeff_neg_one {K : Type*} [CommRing K] {σ : K ≃+* K} {k : ℕ}
    (G_T R_T : TaylorDiffOp (Matrix (Fin k) (Fin k) K) σ.mapMatrix)
    (τ : K ≃+* K) (hcomm : ∀ r : K, τ (σ r) = σ (τ r))
    (hG : ∀ i < (0 : ℤ), G_T.coeff i = 0) (hR : ∀ j < (-1 : ℤ), R_T.coeff j = 0)
    (hconj : G_T * mapRingHom τ.mapMatrix
      (fun M ↦ by ext i j; exact hcomm (M i j)) R_T = R_T * G_T) :
    τ (R_T.coeff (-1)).det * (G_T.coeff 0).det =
      (R_T.coeff (-1)).det * σ.symm (G_T.coeff 0).det := by
  have h1 := (mul_taylor_conj_order_neg_one_coeffs G_T R_T τ.mapMatrix
    (fun M ↦ by ext i j; exact hcomm (M i j)) hG hR).1
  have h2 := (mul_taylor_order_neg_one_coeffs R_T G_T hR hG).1
  have h12 : G_T.coeff 0 * τ.mapMatrix (R_T.coeff (-1)) =
      R_T.coeff (-1) * (σ.mapMatrix :
        Matrix (Fin k) (Fin k) K ≃+* Matrix (Fin k) (Fin k) K).symm (G_T.coeff 0) :=
    h1.symm.trans ((congrArg (fun P : TaylorDiffOp _ _ ↦ P.coeff (-1)) hconj).trans h2)
  have hdet := congrArg Matrix.det h12
  have hsymm : ((σ.mapMatrix :
      Matrix (Fin k) (Fin k) K ≃+* Matrix (Fin k) (Fin k) K).symm (G_T.coeff 0)).det =
      σ.symm (G_T.coeff 0).det := by
    have hs : (σ.mapMatrix :
        Matrix (Fin k) (Fin k) K ≃+* Matrix (Fin k) (Fin k) K).symm = σ.symm.mapMatrix := by
      ext A i j; simp
    rw [hs, ← RingEquiv.map_det]
  rw [Matrix.det_mul, Matrix.det_mul, ← RingEquiv.map_det, hsymm,
    mul_comm (G_T.coeff 0).det] at hdet
  exact hdet

/-- Repaired trace conservation law for Taylor conjugacy: over any commutative ring `K` equipped
with commuting automorphisms `σ, τ`, if `G_T * τ(R_T) = R_T * G_T` with `G_0` invertible, then
`τ(Tr(R_0)) - Tr(R_0) = -(σ - 1) Tr(G_0⁻¹ * R_{-1} * σ⁻¹(G_1))`. -/
theorem trace_conjugacy_coeff_zero {K : Type*} [CommRing K] {σ : K ≃+* K} {k : ℕ}
    (G_T R_T : TaylorDiffOp (Matrix (Fin k) (Fin k) K) σ.mapMatrix)
    (τ : K ≃+* K) (hcomm : ∀ r : K, τ (σ r) = σ (τ r))
    (hG : ∀ i < (0 : ℤ), G_T.coeff i = 0) (hR : ∀ j < (-1 : ℤ), R_T.coeff j = 0)
    (hconj : G_T * mapRingHom τ.mapMatrix
      (fun M ↦ by ext i j; exact hcomm (M i j)) R_T = R_T * G_T)
    (G0 : (Matrix (Fin k) (Fin k) K)ˣ) (hG0 : G_T.coeff 0 = G0.val) :
    τ (R_T.coeff 0).trace - (R_T.coeff 0).trace =
      -(σ (G0.inv * R_T.coeff (-1) * (σ.mapMatrix :
        Matrix (Fin k) (Fin k) K ≃+* Matrix (Fin k) (Fin k) K).symm (G_T.coeff 1)).trace -
        (G0.inv * R_T.coeff (-1) * (σ.mapMatrix :
          Matrix (Fin k) (Fin k) K ≃+* Matrix (Fin k) (Fin k) K).symm (G_T.coeff 1)).trace) := by
  let τM : Matrix (Fin k) (Fin k) K ≃+* Matrix (Fin k) (Fin k) K := τ.mapMatrix
  let σM : Matrix (Fin k) (Fin k) K ≃+* Matrix (Fin k) (Fin k) K := σ.mapMatrix
  have hcommM : ∀ M, τM (σM M) = σM (τM M) := fun M ↦ by ext i j; exact hcomm (M i j)
  have h1 := (mul_taylor_conj_order_neg_one_coeffs G_T R_T τM hcommM hG hR).2
  have h2 := (mul_taylor_order_neg_one_coeffs R_T G_T hR hG).2
  have h0 : G_T.coeff 0 * τM (R_T.coeff 0) + G_T.coeff 1 * σM (τM (R_T.coeff (-1))) =
      R_T.coeff (-1) * σM.symm (G_T.coeff 1) + R_T.coeff 0 * G_T.coeff 0 :=
    h1.symm.trans ((congrArg (fun P : TaylorDiffOp _ _ ↦ P.coeff 0) hconj).trans h2)
  have hlead := conjugacy_coeff_neg_one G_T R_T τM hcommM hG hR hconj G0 hG0
  rw [hG0] at h0
  have hmult : G0.inv * (G0.val * τM (R_T.coeff 0) + G_T.coeff 1 * σM (τM (R_T.coeff (-1)))) =
      G0.inv * (R_T.coeff (-1) * σM.symm (G_T.coeff 1) + R_T.coeff 0 * G0.val) :=
    congrArg (G0.inv * ·) h0
  rw [mul_add, mul_add, ← mul_assoc G0.inv G0.val, G0.inv_val, one_mul] at hmult
  have htr : (τM (R_T.coeff 0) + G0.inv * (G_T.coeff 1 * σM (τM (R_T.coeff (-1))))).trace =
      (G0.inv * (R_T.coeff (-1) * σM.symm (G_T.coeff 1)) +
        G0.inv * (R_T.coeff 0 * G0.val)).trace :=
    congrArg Matrix.trace hmult
  rw [Matrix.trace_add, Matrix.trace_add] at htr
  have htr1 : (τM (R_T.coeff 0)).trace = τ (R_T.coeff 0).trace := by
    change (τ.mapMatrix (R_T.coeff 0)).trace = _
    rw [RingEquiv.mapMatrix_apply, ← AddMonoidHom.map_trace]
  have htr2 : (G0.inv * (R_T.coeff 0 * G0.val)).trace = (R_T.coeff 0).trace := by
    rw [← mul_assoc G0.inv (R_T.coeff 0) G0.val, Matrix.trace_mul_cycle G0.inv (R_T.coeff 0) G0.val,
      G0.val_inv, one_mul]
  have htr3 : (G0.inv * (G_T.coeff 1 * σM (τM (R_T.coeff (-1))))).trace =
      σ (G0.inv * R_T.coeff (-1) * σM.symm (G_T.coeff 1)).trace := by
    rw [hlead]
    have hss : σM (σM.symm G0.val) = G0.val := σM.apply_symm_apply G0.val
    rw [map_mul, map_mul, hss]
    have hcy :
        (G0.inv * (G_T.coeff 1 * (σM G0.inv * σM (R_T.coeff (-1)) * G0.val))).trace =
          (σM G0.inv * σM (R_T.coeff (-1)) * G_T.coeff 1).trace := by
      let mid := G_T.coeff 1 * (σM G0.inv * σM (R_T.coeff (-1)))
      calc
        (G0.inv * (G_T.coeff 1 * (σM G0.inv * σM (R_T.coeff (-1)) * G0.val))).trace
            = (G0.inv * mid * G0.val).trace := by
              simp only [mid, mul_assoc]
        _ = (G0.val * G0.inv * mid).trace :=
              Matrix.trace_mul_cycle G0.inv mid G0.val
        _ = mid.trace := by
              rw [G0.val_inv, one_mul]
        _ = (σM G0.inv * σM (R_T.coeff (-1)) * G_T.coeff 1).trace :=
              Matrix.trace_mul_comm _ _
    rw [hcy]
    have hmap : σM (G0.inv * R_T.coeff (-1) * σM.symm (G_T.coeff 1)) =
        σM G0.inv * σM (R_T.coeff (-1)) * G_T.coeff 1 := by
      simp [map_mul]
    rw [← hmap]
    change (σ.mapMatrix (G0.inv * R_T.coeff (-1) * σM.symm (G_T.coeff 1))).trace = _
    rw [RingEquiv.mapMatrix_apply, ← AddMonoidHom.map_trace]
  rw [htr1, htr2, htr3, ← mul_assoc G0.inv (R_T.coeff (-1))] at htr
  change τ (R_T.coeff 0).trace - (R_T.coeff 0).trace =
    -(σ (G0.inv * R_T.coeff (-1) * σM.symm (G_T.coeff 1)).trace -
      (G0.inv * R_T.coeff (-1) * σM.symm (G_T.coeff 1)).trace)
  rw [neg_sub]
  exact sub_eq_sub_iff_add_eq_add.mpr htr

end TaylorConjugacyIntegrability

section LocalTripleTaylor

variable {R : Type*} [Ring R] {σ : R ≃+* R}

/-- Exact low-order coefficients (`S⁻³`, `S⁻²`, and `S⁻¹`) of a triple product `A * R_T * B` in
`TaylorDiffOp R σ` where `A, B` are supported in `{-1, 0, 1}` and `R_T` has Taylor order `≥ -1`. -/
theorem localTriple_coeffs (A R_T B : TaylorDiffOp R σ)
    (hA : ∀ i, i < -1 ∨ 1 < i → A.coeff i = 0)
    (hB : ∀ k, k < -1 ∨ 1 < k → B.coeff k = 0)
    (hR : ∀ j < (-1 : ℤ), R_T.coeff j = 0) :
    (A * R_T * B).coeff (-3) =
        A.coeff (-1) * σ.symm (R_T.coeff (-1)) * σ.symm (σ.symm (B.coeff (-1))) ∧
      (A * R_T * B).coeff (-2) =
        A.coeff (-1) * σ.symm (R_T.coeff (-1)) * σ.symm (σ.symm (B.coeff 0)) +
          (A.coeff 0 * R_T.coeff (-1) + A.coeff (-1) * σ.symm (R_T.coeff 0)) *
            σ.symm (B.coeff (-1)) ∧
      (A * R_T * B).coeff (-1) =
        A.coeff (-1) * σ.symm (R_T.coeff (-1)) * σ.symm (σ.symm (B.coeff 1)) +
          (A.coeff 0 * R_T.coeff (-1) + A.coeff (-1) * σ.symm (R_T.coeff 0)) *
            σ.symm (B.coeff 0) +
          (A.coeff (-1) * σ.symm (R_T.coeff 1) + A.coeff 0 * R_T.coeff 0 +
            A.coeff 1 * σ (R_T.coeff (-1))) * B.coeff (-1) := by
  have hA_lo : ∀ i < (-1 : ℤ), A.coeff i = 0 := fun i hi ↦ hA i (Or.inl hi)
  have hB_lo : ∀ k < (-1 : ℤ), B.coeff k = 0 := fun k hk ↦ hB k (Or.inl hk)
  have hAR_lo : ∀ m < (-2 : ℤ), (A * R_T).coeff m = 0 := by
    intro m hm
    rw [coeff_mul_eq_sum_Icc A R_T hA_lo hR m]
    have hempty : Finset.Icc (-1 : ℤ) (m - (-1)) = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hempty, Finset.sum_empty]
  have hAR_m2 : (A * R_T).coeff (-2) = A.coeff (-1) * σ.symm (R_T.coeff (-1)) := by
    rw [coeff_mul_eq_sum_Icc A R_T hA_lo hR (-2), show (-2 : ℤ) - (-1) = -1 from rfl,
      Finset.Icc_self, Finset.sum_singleton, show (-2 : ℤ) - (-1) = -1 from rfl, zpow_neg_one]
    rfl
  have hAR_m1 : (A * R_T).coeff (-1) =
      A.coeff 0 * R_T.coeff (-1) + A.coeff (-1) * σ.symm (R_T.coeff 0) := by
    rw [coeff_mul_eq_sum_Icc A R_T hA_lo hR (-1)]
    have hI : Finset.Icc (-1 : ℤ) ((-1 : ℤ) - (-1)) = {-1, 0} := by ext z; simp; omega
    have hsub1 : (-1 : ℤ) - (-1) = 0 := by omega
    have hsub0 : (-1 : ℤ) - 0 = -1 := by omega
    rw [hI, Finset.sum_pair (by omega), hsub1, hsub0, zpow_neg_one, zpow_zero]
    change A.coeff (-1) * σ.symm (R_T.coeff 0) + A.coeff 0 * R_T.coeff (-1) = _
    abel
  have hAR_0 : (A * R_T).coeff 0 =
      A.coeff (-1) * σ.symm (R_T.coeff 1) + A.coeff 0 * R_T.coeff 0 +
        A.coeff 1 * σ (R_T.coeff (-1)) := by
    rw [coeff_mul_eq_sum_Icc A R_T hA_lo hR 0]
    have hI : Finset.Icc (-1 : ℤ) ((0 : ℤ) - (-1)) = insert 1 ({-1, 0} : Finset ℤ) := by
      ext z; simp; omega
    have hm1 : (0 : ℤ) - (-1) = 1 := by omega
    have hm0 : (0 : ℤ) - 0 = 0 := by omega
    have hm1' : (0 : ℤ) - 1 = -1 := by omega
    rw [hI, Finset.sum_insert (by simp), Finset.sum_pair (by omega), hm1, hm0, hm1',
      zpow_one, zpow_neg_one, zpow_zero]
    change A.coeff 1 * σ (R_T.coeff (-1)) +
        (A.coeff (-1) * σ.symm (R_T.coeff 1) + A.coeff 0 * R_T.coeff 0) = _
    abel
  refine ⟨?_, ?_, ?_⟩
  · rw [coeff_mul_eq_sum_Icc (A * R_T) B hAR_lo hB_lo (-3), show (-3 : ℤ) - (-1) = -2 from rfl,
      Finset.Icc_self, Finset.sum_singleton, show (-3 : ℤ) - (-2) = -1 from rfl, hAR_m2,
      zpow_neg_two_apply]
  · rw [coeff_mul_eq_sum_Icc (A * R_T) B hAR_lo hB_lo (-2),
      show (-2 : ℤ) - (-1) = -1 from rfl]
    have hI : Finset.Icc (-2 : ℤ) (-1) = {-2, -1} := by ext z; simp; omega
    rw [hI, Finset.sum_pair (by omega), show (-2 : ℤ) - (-2) = 0 from rfl,
      show (-2 : ℤ) - (-1) = -1 from rfl, hAR_m2, hAR_m1, zpow_neg_two_apply, zpow_neg_one]
    rfl
  · rw [coeff_mul_eq_sum_Icc (A * R_T) B hAR_lo hB_lo (-1),
      show (-1 : ℤ) - (-1) = 0 from rfl]
    have hI : Finset.Icc (-2 : ℤ) 0 = insert 0 ({-2, -1} : Finset ℤ) := by
      ext z; simp; omega
    rw [hI, Finset.sum_insert (by simp), Finset.sum_pair (by omega),
      show (-1 : ℤ) - 0 = -1 from rfl, show (-1 : ℤ) - (-2) = 1 from rfl,
      show (-1 : ℤ) - (-1) = 0 from rfl, hAR_m2, hAR_m1, hAR_0, zpow_neg_two_apply,
      zpow_neg_one, zpow_zero]
    change (A.coeff (-1) * σ.symm (R_T.coeff 1) + A.coeff 0 * R_T.coeff 0 +
          A.coeff 1 * σ (R_T.coeff (-1))) * B.coeff (-1) +
        (A.coeff (-1) * σ.symm (R_T.coeff (-1)) * σ.symm (σ.symm (B.coeff 1)) +
          (A.coeff 0 * R_T.coeff (-1) + A.coeff (-1) * σ.symm (R_T.coeff 0)) *
            σ.symm (B.coeff 0)) = _
    abel

end LocalTripleTaylor

end TaylorDiffOp

namespace LaurentDiffOp

section LaurentConjugacyIntegrability

variable {R : Type*} [Ring R] {σ : R ≃+* R}

private lemma equivTaylor_mapRingHom (τ : R ≃+* R) (hcomm : ∀ r : R, τ (σ r) = σ (τ r))
    (P : LaurentDiffOp R σ) :
    equivTaylor (mapRingHom τ hcomm P) =
      TaylorDiffOp.mapRingHom τ
        (fun r ↦ by apply σ.injective; rw [σ.apply_symm_apply, ← hcomm, σ.apply_symm_apply])
        (equivTaylor P) := by
  ext n
  simp

private def retypeTaylor {σ₁ σ₂ : R ≃+* R} (h : σ₁ = σ₂) :
    TaylorDiffOp R σ₁ ≃+* TaylorDiffOp R σ₂ where
  toFun P := ⟨P.coeff, P.bddBelow_support'⟩
  invFun P := ⟨P.coeff, P.bddBelow_support'⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' P Q := by subst h; rfl
  map_add' P Q := by subst h; rfl

@[simp]
private theorem retypeTaylor_coeff {σ₁ σ₂ : R ≃+* R} (h : σ₁ = σ₂)
    (P : TaylorDiffOp R σ₁) (n : ℤ) :
    (retypeTaylor h P).coeff n = P.coeff n := rfl

/-- First Laurent conjugacy integrability condition: if `B_L * τ(R_L) = R_L * B_L` with
`R_L` of Laurent order `≤ 1`, `B_L` of Laurent order `≤ 0`, and `B_0 ∈ Rˣ`, then
`τ(R_1) = B_0⁻¹ * R_1 * σ(B_0)`. -/
theorem conjugacy_coeff_one (B_L R_L : LaurentDiffOp R σ)
    (τ : R ≃+* R) (hcomm : ∀ r : R, τ (σ r) = σ (τ r))
    (hB : ∀ i > (0 : ℤ), B_L.coeff i = 0) (hR : ∀ j > (1 : ℤ), R_L.coeff j = 0)
    (hconj : B_L * mapRingHom τ hcomm R_L = R_L * B_L)
    (B0 : Rˣ) (hB0 : B_L.coeff 0 = B0.val) :
    τ (R_L.coeff 1) = B0.inv * R_L.coeff 1 * σ B0.val := by
  have hcomm' : ∀ r : R, τ (σ.symm r) = σ.symm (τ r) := fun r ↦ by
    apply σ.injective; rw [σ.apply_symm_apply, ← hcomm, σ.apply_symm_apply]
  have hconjT : equivTaylor B_L * TaylorDiffOp.mapRingHom τ hcomm' (equivTaylor R_L) =
      equivTaylor R_L * equivTaylor B_L := by
    rw [← equivTaylor_mapRingHom τ hcomm R_L, ← map_mul, ← map_mul, hconj]
  have hB0' : (equivTaylor B_L).coeff 0 = B0.val := hB0
  simpa using TaylorDiffOp.conjugacy_coeff_neg_one (equivTaylor B_L) (equivTaylor R_L)
    τ hcomm'
    (fun i hi ↦ by rw [equivTaylor_apply, toTaylor_coeff]; exact hB (-i) (by omega))
    (fun j hj ↦ by rw [equivTaylor_apply, toTaylor_coeff]; exact hR (-j) (by omega))
    hconjT B0 hB0'

/-- Second Laurent conjugacy integrability condition: under `B_L * τ(R_L) = R_L * B_L`,
`τ(R_0) - B_0⁻¹ * R_0 * B_0 =
B_0⁻¹ * R_1 * σ(B_{-1}) - B_0⁻¹ * B_{-1} * σ⁻¹(B_0⁻¹ * R_1 * σ(B_{-1})) * B_{-1}⁻¹ * B_0`
whenever `B_0, B_{-1} ∈ Rˣ`. -/
theorem conjugacy_coeff_zero (B_L R_L : LaurentDiffOp R σ)
    (τ : R ≃+* R) (hcomm : ∀ r : R, τ (σ r) = σ (τ r))
    (hB : ∀ i > (0 : ℤ), B_L.coeff i = 0) (hR : ∀ j > (1 : ℤ), R_L.coeff j = 0)
    (hconj : B_L * mapRingHom τ hcomm R_L = R_L * B_L)
    (B0 Bm1 : Rˣ) (hB0 : B_L.coeff 0 = B0.val) (hBm1 : B_L.coeff (-1) = Bm1.val) :
    τ (R_L.coeff 0) - B0.inv * R_L.coeff 0 * B0.val =
      B0.inv * R_L.coeff 1 * σ Bm1.val -
        B0.inv * Bm1.val * σ.symm (B0.inv * R_L.coeff 1 * σ Bm1.val) * Bm1.inv * B0.val := by
  have hcomm' : ∀ r : R, τ (σ.symm r) = σ.symm (τ r) := fun r ↦ by
    apply σ.injective; rw [σ.apply_symm_apply, ← hcomm, σ.apply_symm_apply]
  have hconjT : equivTaylor B_L * TaylorDiffOp.mapRingHom τ hcomm' (equivTaylor R_L) =
      equivTaylor R_L * equivTaylor B_L := by
    rw [← equivTaylor_mapRingHom τ hcomm R_L, ← map_mul, ← map_mul, hconj]
  have hB0' : (equivTaylor B_L).coeff 0 = B0.val := hB0
  have hBm1' : (equivTaylor B_L).coeff 1 = Bm1.val := hBm1
  simpa using TaylorDiffOp.conjugacy_coeff_zero (equivTaylor B_L) (equivTaylor R_L)
    τ hcomm'
    (fun i hi ↦ by rw [equivTaylor_apply, toTaylor_coeff]; exact hB (-i) (by omega))
    (fun j hj ↦ by rw [equivTaylor_apply, toTaylor_coeff]; exact hR (-j) (by omega))
    hconjT B0 Bm1 hB0' hBm1'

/-- Determinant conservation law for Laurent conjugacy: over any commutative ring `K` equipped with
commuting automorphisms `σ, τ`, if `B_L * τ(R_L) = R_L * B_L`, then
`τ(det(R_1)) * det(B_0) = det(R_1) * σ(det(B_0))`. -/
theorem det_conjugacy_coeff_one {K : Type*} [CommRing K] {σ : K ≃+* K} {k : ℕ}
    (B_L R_L : LaurentDiffOp (Matrix (Fin k) (Fin k) K) σ.mapMatrix)
    (τ : K ≃+* K) (hcomm : ∀ r : K, τ (σ r) = σ (τ r))
    (hB : ∀ i > (0 : ℤ), B_L.coeff i = 0) (hR : ∀ j > (1 : ℤ), R_L.coeff j = 0)
    (hconj : B_L * mapRingHom τ.mapMatrix
      (fun M ↦ by ext i j; exact hcomm (M i j)) R_L = R_L * B_L) :
    τ (R_L.coeff 1).det * (B_L.coeff 0).det =
      (R_L.coeff 1).det * σ (B_L.coeff 0).det := by
  have hcommM : ∀ M : Matrix (Fin k) (Fin k) K,
      τ.mapMatrix (σ.mapMatrix M) = σ.mapMatrix (τ.mapMatrix M) :=
    fun M ↦ by ext i j; exact hcomm (M i j)
  have hsymm : (σ.mapMatrix :
      Matrix (Fin k) (Fin k) K ≃+* Matrix (Fin k) (Fin k) K).symm = σ.symm.mapMatrix := by
    ext M i j; simp
  let e : LaurentDiffOp (Matrix (Fin k) (Fin k) K) σ.mapMatrix ≃+*
      TaylorDiffOp (Matrix (Fin k) (Fin k) K) σ.symm.mapMatrix :=
    equivTaylor.trans (retypeTaylor hsymm)
  have he_coeff : ∀ P n, (e P).coeff n = P.coeff (-n) := fun _ _ ↦ rfl
  have hcommM' : ∀ r : K, τ (σ.symm r) = σ.symm (τ r) := fun r ↦ by
    apply σ.injective; rw [σ.apply_symm_apply, ← hcomm, σ.apply_symm_apply]
  have hcommM_T : ∀ M : Matrix (Fin k) (Fin k) K,
      τ.mapMatrix (σ.symm.mapMatrix M) = σ.symm.mapMatrix (τ.mapMatrix M) :=
    fun M ↦ by ext i j; exact hcommM' (M i j)
  have he_map : e (mapRingHom τ.mapMatrix hcommM R_L) =
      TaylorDiffOp.mapRingHom τ.mapMatrix hcommM_T (e R_L) :=
    TaylorDiffOp.ext (funext fun n ↦ by
      rw [he_coeff, coeff_mapRingHom, TaylorDiffOp.coeff_mapRingHom, he_coeff])
  have hconjT : e B_L * TaylorDiffOp.mapRingHom τ.mapMatrix hcommM_T (e R_L) =
      e R_L * e B_L := by
    rw [← he_map, ← map_mul, ← map_mul, hconj]
  simpa [he_coeff] using TaylorDiffOp.det_conjugacy_coeff_neg_one (e B_L) (e R_L) τ hcommM'
    (fun i hi ↦ hB (-i) (by omega)) (fun j hj ↦ hR (-j) (by omega)) hconjT

/-- Trace conservation law for Laurent conjugacy: over any commutative ring `K` equipped with
commuting automorphisms `σ, τ`, if `B_L * τ(R_L) = R_L * B_L` with `B_0` invertible, then
`τ(Tr(R_0)) - Tr(R_0) = (σ - 1) σ⁻¹(Tr(B_0⁻¹ * R_1 * σ(B_{-1})))`. -/
theorem trace_conjugacy_coeff_zero {K : Type*} [CommRing K] {σ : K ≃+* K} {k : ℕ}
    (B_L R_L : LaurentDiffOp (Matrix (Fin k) (Fin k) K) σ.mapMatrix)
    (τ : K ≃+* K) (hcomm : ∀ r : K, τ (σ r) = σ (τ r))
    (hB : ∀ i > (0 : ℤ), B_L.coeff i = 0) (hR : ∀ j > (1 : ℤ), R_L.coeff j = 0)
    (hconj : B_L * mapRingHom τ.mapMatrix
      (fun M ↦ by ext i j; exact hcomm (M i j)) R_L = R_L * B_L)
    (B0 : (Matrix (Fin k) (Fin k) K)ˣ) (hB0 : B_L.coeff 0 = B0.val) :
    τ (R_L.coeff 0).trace - (R_L.coeff 0).trace =
      σ (σ.symm (B0.inv * R_L.coeff 1 * σ.mapMatrix (B_L.coeff (-1))).trace) -
        σ.symm (B0.inv * R_L.coeff 1 * σ.mapMatrix (B_L.coeff (-1))).trace := by
  have hcommM : ∀ M : Matrix (Fin k) (Fin k) K,
      τ.mapMatrix (σ.mapMatrix M) = σ.mapMatrix (τ.mapMatrix M) :=
    fun M ↦ by ext i j; exact hcomm (M i j)
  have hsymm : (σ.mapMatrix :
      Matrix (Fin k) (Fin k) K ≃+* Matrix (Fin k) (Fin k) K).symm = σ.symm.mapMatrix := by
    ext M i j; simp
  let e : LaurentDiffOp (Matrix (Fin k) (Fin k) K) σ.mapMatrix ≃+*
      TaylorDiffOp (Matrix (Fin k) (Fin k) K) σ.symm.mapMatrix :=
    equivTaylor.trans (retypeTaylor hsymm)
  have he_coeff : ∀ P n, (e P).coeff n = P.coeff (-n) := fun _ _ ↦ rfl
  have hcommM' : ∀ r : K, τ (σ.symm r) = σ.symm (τ r) := fun r ↦ by
    apply σ.injective; rw [σ.apply_symm_apply, ← hcomm, σ.apply_symm_apply]
  have hcommM_T : ∀ M : Matrix (Fin k) (Fin k) K,
      τ.mapMatrix (σ.symm.mapMatrix M) = σ.symm.mapMatrix (τ.mapMatrix M) :=
    fun M ↦ by ext i j; exact hcommM' (M i j)
  have he_map : e (mapRingHom τ.mapMatrix hcommM R_L) =
      TaylorDiffOp.mapRingHom τ.mapMatrix hcommM_T (e R_L) :=
    TaylorDiffOp.ext (funext fun n ↦ by
      rw [he_coeff, coeff_mapRingHom, TaylorDiffOp.coeff_mapRingHom, he_coeff])
  have hconjT : e B_L * TaylorDiffOp.mapRingHom τ.mapMatrix hcommM_T (e R_L) =
      e R_L * e B_L := by
    rw [← he_map, ← map_mul, ← map_mul, hconj]
  have htr := TaylorDiffOp.trace_conjugacy_coeff_zero (e B_L) (e R_L) τ hcommM'
    (fun i hi ↦ hB (-i) (by omega)) (fun j hj ↦ hR (-j) (by omega)) hconjT B0 hB0
  have hsymm_apply : (σ.symm.mapMatrix :
      Matrix (Fin k) (Fin k) K ≃+* Matrix (Fin k) (Fin k) K).symm (B_L.coeff (-1)) =
      σ.mapMatrix (B_L.coeff (-1)) := by
    ext i j; simp
  have hcancel :
      σ (σ.symm (B0.inv * R_L.coeff 1 * σ.mapMatrix (B_L.coeff (-1))).trace) =
        (B0.inv * R_L.coeff 1 * σ.mapMatrix (B_L.coeff (-1))).trace :=
    σ.apply_symm_apply _
  rw [hcancel]
  simpa [he_coeff, hsymm_apply] using htr

end LaurentConjugacyIntegrability

section LocalTripleLaurent

variable {R : Type*} [Ring R] {σ : R ≃+* R}

/-- Exact high-order coefficients (`S³`, `S²`, and `S¹`) of a triple product `A * R_L * B` in
`LaurentDiffOp R σ` where `A, B` are supported in `{-1, 0, 1}` and `R_L` has Laurent order `≤ 1`. -/
theorem localTriple_coeffs (A R_L B : LaurentDiffOp R σ)
    (hA : ∀ i, i < -1 ∨ 1 < i → A.coeff i = 0)
    (hB : ∀ k, k < -1 ∨ 1 < k → B.coeff k = 0)
    (hR : ∀ j > (1 : ℤ), R_L.coeff j = 0) :
    (A * R_L * B).coeff 3 =
        A.coeff 1 * σ (R_L.coeff 1) * σ (σ (B.coeff 1)) ∧
      (A * R_L * B).coeff 2 =
        A.coeff 1 * σ (R_L.coeff 1) * σ (σ (B.coeff 0)) +
          (A.coeff 0 * R_L.coeff 1 + A.coeff 1 * σ (R_L.coeff 0)) * σ (B.coeff 1) ∧
      (A * R_L * B).coeff 1 =
        A.coeff 1 * σ (R_L.coeff 1) * σ (σ (B.coeff (-1))) +
          (A.coeff 0 * R_L.coeff 1 + A.coeff 1 * σ (R_L.coeff 0)) * σ (B.coeff 0) +
          (A.coeff (-1) * σ.symm (R_L.coeff 1) + A.coeff 0 * R_L.coeff 0 +
            A.coeff 1 * σ (R_L.coeff (-1))) * B.coeff 1 := by
  have h := TaylorDiffOp.localTriple_coeffs (equivTaylor A) (equivTaylor R_L) (equivTaylor B)
    (fun i hi ↦ by rw [equivTaylor_apply, toTaylor_coeff]; exact hA (-i) (by omega))
    (fun k hk ↦ by rw [equivTaylor_apply, toTaylor_coeff]; exact hB (-k) (by omega))
    (fun j hj ↦ by rw [equivTaylor_apply, toTaylor_coeff]; exact hR (-j) (by omega))
  have hc3 : (A * R_L * B).coeff 3 =
      (equivTaylor A * equivTaylor R_L * equivTaylor B).coeff (-3) := by
    rw [equivTaylor_apply, equivTaylor_apply, equivTaylor_apply, ← toTaylor_mul, ← toTaylor_mul,
      toTaylor_coeff]
    simp
  have hc2 : (A * R_L * B).coeff 2 =
      (equivTaylor A * equivTaylor R_L * equivTaylor B).coeff (-2) := by
    rw [equivTaylor_apply, equivTaylor_apply, equivTaylor_apply, ← toTaylor_mul, ← toTaylor_mul,
      toTaylor_coeff]
    simp
  have hc1 : (A * R_L * B).coeff 1 =
      (equivTaylor A * equivTaylor R_L * equivTaylor B).coeff (-1) := by
    rw [equivTaylor_apply, equivTaylor_apply, equivTaylor_apply, ← toTaylor_mul, ← toTaylor_mul,
      toTaylor_coeff]
    simp
  simp only [equivTaylor_apply, toTaylor_coeff, RingEquiv.symm_symm, neg_neg, neg_zero] at h
  refine ⟨?_, ?_, ?_⟩
  · simpa [hc3] using h.1
  · simpa [hc2] using h.2.1
  · rw [hc1, equivTaylor_apply, equivTaylor_apply, equivTaylor_apply, h.2.2]
    abel_nf

end LocalTripleLaurent

end LaurentDiffOp

end DifferenceRing
