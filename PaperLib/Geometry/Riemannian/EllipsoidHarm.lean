module
public import PaperLib.Geometry.Riemannian.EllipsoidLadder
import Mathlib.Algebra.MvPolynomial.Coeff
/-!
# Kelvin Harmonic Decomposition and Ellipsoid Rayleigh Perturbation Entries

Kelvin harmonic projection `kelvinHarmPoly` on `ℝ[X_0, X_1, X_2]` and exact closed-form evaluation
of the first-order ellipsoid Rayleigh perturbation bilinear form `harmPertEntry α β γ l` on the
orthonormal real spherical harmonic basis `realHarmCos` and `realHarmSin` across `l = 0`, cross
cosine/sine blocks, non-adjacent axial orders, biaxial shifts (`α = β`), and all four triaxial
tridiagonal blocks (S. Eswarathasan and T. Kolokolnikov, *IMA J. Appl. Math.* **87**(1), 20--49,
2022, DOI `10.1093/imamat/hxab045`).

## References

* Anandateertha Mangasuli, Aditya Tiwari, *On the eigenvalues of the Laplacian on ellipsoids
  obtained as perturbation of unit sphere*, arXiv:2201.07015 (2022) (source licensed under CC0
  1.0).
-/
@[expose] public section
noncomputable section
open MeasureTheory Metric Module MvPolynomial TauCeti.Probability
open scoped ComplexConjugate ContDiff ENNReal InnerProductSpace Manifold Matrix
  RealInnerProductSpace TauCeti
namespace TauCeti.Manifold
local notation "sphMeas" => uniformSphereMeasure EllipsoidAmbient
/-! ### 1. Local Sphere Inner Helpers and Kelvin Harmonic Decomposition -/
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

private theorem rSphereInner_X_mul_harm {l : ℕ} (a : Fin 3) {R P : MvPolynomial (Fin 3) ℝ}
    (hR : R ∈ harmonicSubmodule (Fin 3) ℝ (l + 1)) (hP : P ∈ harmonicSubmodule (Fin 3) ℝ l) :
    rSphereInner R (X a * P) = (2 * (l : ℝ) + 3)⁻¹ * rSphereInner (pderiv a R) P :=
      (integral_congr_ae (.of_forall fun _ ↦ by simp [sphereEval_apply])).trans
    (integral_harmonic_mul_coord_mul l a hR hP)

private theorem re_im_smul (c : ℂ) (A : MvPolynomial (Fin 3) ℂ) :
    reMvPoly (c • A) = c.re • reMvPoly A - c.im • imMvPoly A ∧ imMvPoly (c • A) = c.re • imMvPoly A
      + c.im • reMvPoly A := (reMvPoly_imMvPoly_decomp (c • A)).2 _ _ (by
    conv_lhs => rw [smul_eq_C_mul, (reMvPoly_imMvPoly_decomp A).1, ← Complex.re_add_im c]
    simp only [smul_eq_C_mul, map_add, map_sub, map_mul, map_C]
    linear_combination
      (C (c.im : ℂ) : MvPolynomial (Fin 3) ℂ) * map Complex.ofRealHom (imMvPoly A) * (by rw [←
        map_mul, Complex.I_mul_I, map_neg, map_one] :
          (C Complex.I : MvPolynomial (Fin 3) ℂ) * C Complex.I = -1))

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

private theorem cSphereInner_conj_symm (P Q : MvPolynomial (Fin 3) ℂ) :
    cSphereInner Q P = star (cSphereInner P Q) := by
  dsimp only [cSphereInner, LinearMap.coe_mk, AddHom.coe_mk]
  rw [rSphereInner_comm (reMvPoly Q), rSphereInner_comm (imMvPoly Q),
    rSphereInner_comm (reMvPoly Q), rSphereInner_comm (imMvPoly Q), Complex.star_def]
  simp only [map_add, map_sub, map_mul, Complex.conj_ofReal, Complex.conj_I,
    Complex.ofReal_add, Complex.ofReal_sub]
  ring

private theorem cSphereInner_eq_integral (P Q : MvPolynomial (Fin 3) ℂ) :
    cSphereInner P Q = ∫ u : UnitSphereTwo,
        star (eval (fun i : Fin 3 ↦ (u.val i : ℂ)) P) * eval (fun i : Fin 3 ↦ (u.val i : ℂ)) Q
        ∂sphMeas := by
  have hev (u : UnitSphereTwo) (R : MvPolynomial (Fin 3) ℂ) :
      eval (fun i : Fin 3 ↦ (u.val i : ℂ)) R =
          (sphereEval (reMvPoly R) u : ℂ) + (sphereEval (imMvPoly
        R) u : ℂ) * Complex.I := by
    have hm (S : MvPolynomial (Fin 3) ℝ) :
        eval (fun i : Fin 3 ↦ (u.val i : ℂ)) (map Complex.ofRealHom S) = (sphereEval S u : ℂ) :=
          (eval_map Complex.ofRealHom _ S).trans
        ((eval₂_comp_left Complex.ofRealHom (RingHom.id ℝ) u.val S).symm.trans
          (by simp [sphereEval_apply]))
    conv_lhs => rw [(reMvPoly_imMvPoly_decomp R).1]
    simp only [map_add, map_mul, eval_C, hm, mul_comm Complex.I]
  have hpt :
      (fun u : UnitSphereTwo ↦ star (eval (fun i : Fin 3 ↦ (u.val i : ℂ)) P) * eval (fun i : Fin 3 ↦
        (u.val i : ℂ)) Q) = fun u ↦ (((sphereEval (reMvPoly P) u * sphereEval (reMvPoly Q) u +
        sphereEval (imMvPoly P) u * sphereEval (imMvPoly Q) u : ℝ) : ℂ) + ((sphereEval (reMvPoly P)
        u * sphereEval (imMvPoly Q) u - sphereEval (imMvPoly P) u * sphereEval (reMvPoly Q) u : ℝ) :
        ℂ) * Complex.I) := funext fun u ↦ by
      rw [hev u P, hev u Q, Complex.star_def]
      simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_add,
        Complex.ofReal_sub, Complex.ofReal_mul]
      linear_combination
        (sphereEval (imMvPoly P) u : ℂ) * (sphereEval (imMvPoly Q) u : ℂ) * (-Complex.I_sq)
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

private theorem pderiv_eq_zero_of_homog_zero {P : MvPolynomial (Fin 3) ℝ}
    (hP : P.IsHomogeneous 0) (a : Fin 3) : pderiv a P = 0 := by
  rw [← totalDegree_zero_iff_isHomogeneous, totalDegree_eq_zero_iff_eq_C] at hP
  rw [hP, pderiv_C]

private theorem laplacian_pderiv_comm (a : Fin 3) (P : MvPolynomial (Fin 3) ℝ) :
    laplacian (pderiv a P) = pderiv a (laplacian P) := by
  rw [laplacian_apply, laplacian_apply, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [pderiv_comm i a P, pderiv_comm i a (pderiv i P)]

/-- Kelvin harmonic projection `K_a(P) = X_a P - (2 l + 1)⁻¹ ‖X‖² ∂_a P` into `H_{l+1}`. -/
def kelvinHarmPoly (l : ℕ) (a : Fin 3) (P : MvPolynomial (Fin 3) ℝ) : MvPolynomial (Fin 3) ℝ := X a
  * P - C ((2 * (l : ℝ) + 1)⁻¹) * normSq (Fin 3) ℝ * pderiv a P

private theorem rSphereInner_harm_pderiv_zero {l : ℕ} (a : Fin 3) {R P : MvPolynomial (Fin 3) ℝ}
    (hR : R ∈ harmonicSubmodule (Fin 3) ℝ (l + 1)) (hP : P ∈ harmonicSubmodule (Fin 3) ℝ l) :
    rSphereInner R (pderiv a P) = 0 := by
  obtain ⟨hPhom, hPΔ⟩ := mem_harmonicSubmodule_iff.mp hP
  cases l with
  | zero => rw [pderiv_eq_zero_of_homog_zero hPhom a, map_zero]
  | succ m =>
    exact integral_sphereEval_mul_uniformSphereMeasure_eq_zero_of_ne hR
      (mem_harmonicSubmodule_iff.mpr ⟨hPhom.pderiv (i := a),
        by rw [laplacian_pderiv_comm, hPΔ, map_zero]⟩) (by omega)

/-- Kelvin `H_{l+1}` membership and `UnitSphereTwo` adjointness
`⟨R, K_a(P)⟩_σ = (2 l + 3)⁻¹ ⟨∂_a R, P⟩_σ`. -/
theorem kelvinHarmPoly_mem_and_adjoint (l : ℕ) (a : Fin 3) {R P : MvPolynomial (Fin 3) ℝ}
    (hP : P ∈ harmonicSubmodule (Fin 3) ℝ l) :
    kelvinHarmPoly l a P ∈ harmonicSubmodule (Fin 3) ℝ (l + 1) ∧ (R ∈ harmonicSubmodule (Fin 3) ℝ (l
      + 1) → ∫ u : UnitSphereTwo, sphereEval R u * sphereEval (kelvinHarmPoly l a P) u ∂sphMeas = (2
      * (l : ℝ) + 3)⁻¹ * ∫ u : UnitSphereTwo, sphereEval (pderiv a R) u * sphereEval P u ∂sphMeas)
      := by
  refine ⟨?_, fun hR ↦ ?_⟩
  · obtain ⟨hPhom, hPΔ⟩ := mem_harmonicSubmodule_iff.mp hP
    have hXP : (X a * P).IsHomogeneous (l + 1) := by
      simpa [Nat.add_comm 1 l] using (isHomogeneous_X ℝ a).mul hPhom
    cases l with
    | zero =>
      rw [show kelvinHarmPoly 0 a P = X a * P by
            simp [kelvinHarmPoly, pderiv_eq_zero_of_homog_zero hPhom a],
          harmonicSubmodule_eq_of_le_one le_rfl]
      exact hXP
    | succ m =>
      have hp_hom : (pderiv a P).IsHomogeneous m := hPhom.pderiv (i := a)
      have hp_Δ : laplacian (pderiv a P) = 0 := by rw [laplacian_pderiv_comm, hPΔ, map_zero]
      have h2_hom :
          (C ((2 * ((m + 1 : ℕ) : ℝ) + 1)⁻¹) * normSq (Fin 3) ℝ * pderiv a P).IsHomogeneous
            (m + 1 + 1) := by
        rw [mul_assoc]
        simpa [show 2 + m = m + 1 + 1 by omega] using ((isHomogeneous_normSq (Fin 3) ℝ).mul
          hp_hom).C_mul _
      refine mem_harmonicSubmodule_iff.mpr ⟨hXP.sub h2_hom, ?_⟩
      have hlap1 : laplacian (X a * P) = 2 * pderiv a P := by
        rw [laplacian_mul, laplacian_X, zero_mul, zero_add, hPΔ, mul_zero, add_zero,
          Finset.sum_eq_single a (fun i _ hia ↦ by rw [pderiv_X_of_ne hia.symm, zero_mul])
            (fun ha ↦ False.elim (ha (Finset.mem_univ a))), pderiv_X_self, one_mul]
      have hlapC (r : ℝ) (Q : MvPolynomial (Fin 3) ℝ) : laplacian (C r * Q) = C r * laplacian Q :=
        by
        simp only [laplacian_apply, Finset.mul_sum, pderiv_C_mul]
      rw [kelvinHarmPoly, map_sub, hlap1, mul_assoc, hlapC, laplacian_normSq_mul hp_hom, hp_Δ,
        mul_zero, zero_add, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
        show C ((2 * ((m + 1 : ℕ) : ℝ) + 1)⁻¹) * ((2 * 3 + 4 * m : ℕ) : MvPolynomial (Fin 3) ℝ) = 2
          by
          rw [← map_natCast (C : ℝ →+* MvPolynomial (Fin 3) ℝ), ← map_mul,
            ← map_ofNat (C : ℝ →+* MvPolynomial (Fin 3) ℝ) 2]
          exact congrArg C (by
            simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
            field_simp
            ring),
        sub_self]
  · have hpt :
        rSphereInner R (kelvinHarmPoly l a P) = rSphereInner R (X a * P) - (2 * (l : ℝ) + 1)⁻¹ *
          rSphereInner R (pderiv a P) := by
      rw [kelvinHarmPoly, map_sub]
      refine congrArg (rSphereInner R (X a * P) - ·) ?_
      have hc :
          rSphereInner R (C ((2 * (l : ℝ) + 1)⁻¹) * normSq (Fin 3) ℝ * pderiv a P) = rSphereInner R
            (((2 * (l : ℝ) + 1)⁻¹) • pderiv a P) := integral_congr_ae (.of_forall fun _ ↦ by simp
            [sphereEval_normSq, smul_eq_mul, mul_assoc])
      rw [hc, map_smul, smul_eq_mul]
    change rSphereInner R (kelvinHarmPoly l a P) = (2 * (l : ℝ) + 3)⁻¹ * rSphereInner (pderiv a R) P
    rw [hpt, rSphereInner_harm_pderiv_zero a hR hP, mul_zero, sub_zero, rSphereInner_X_mul_harm a hR
      hP]

/-! ### 2. Exact Closed-Form Evaluation of Ellipsoid Rayleigh Perturbation Entries -/

/-- First-order ellipsoid Rayleigh perturbation bilinear entry at spherical harmonic degree `l`. -/
def harmPertEntry (α β γ : ℝ) (l : ℕ) (P Q : MvPolynomial (Fin 3) ℝ) : ℝ := ∑ k : Fin 3,
  ellipsoidWeight α β γ k * ∫ u : UnitSphereTwo,
      ((2 * (l : ℝ) ^ 2 + 6 * (l : ℝ) + 3) * (u : EllipsoidAmbient) k ^ 2 * sphereEval P u *
        sphereEval Q u - (2 * (l : ℝ) + 1) * sphereEval P u * sphereEval Q u - 2 * sphereEval
        (pderiv k P) u * sphereEval (pderiv k Q) u) ∂sphMeas

/-- Definitional unfolding of `harmPertEntry`. -/
theorem harmPertEntry_def (α β γ : ℝ) (l : ℕ) (P Q : MvPolynomial (Fin 3) ℝ) :
    harmPertEntry α β γ l P Q = ∑ k : Fin 3, ellipsoidWeight α β γ k * ∫ u : UnitSphereTwo,
          ((2 * (l : ℝ) ^ 2 + 6 * (l : ℝ) + 3) * (u : EllipsoidAmbient) k ^ 2 * sphereEval P u *
            sphereEval Q u - (2 * (l : ℝ) + 1) * sphereEval P u * sphereEval Q u - 2 * sphereEval
            (pderiv k P) u * sphereEval (pderiv k Q) u) ∂sphMeas := rfl

private theorem harmPertEntry_symm (α β γ : ℝ) (l : ℕ) (P Q : MvPolynomial (Fin 3) ℝ) :
    harmPertEntry α β γ l P Q = harmPertEntry α β γ l Q P := Finset.sum_congr rfl fun k _ ↦ congrArg
      (ellipsoidWeight α β γ k * ·) (integral_congr_ae (.of_forall fun _ ↦ by ring))

private theorem harmPertEntry_smul (α β γ : ℝ) (l : ℕ) (c₁ c₂ : ℝ) (P Q : MvPolynomial (Fin 3) ℝ) :
    harmPertEntry α β γ l (c₁ • P) (c₂ • Q) = c₁ * c₂ * harmPertEntry α β γ l P Q := by
  rw [harmPertEntry, harmPertEntry, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hiint :
      (∫ u : UnitSphereTwo,
          ((2 * (l : ℝ) ^ 2 + 6 * (l : ℝ) +
              3) * u.val k ^ 2 * sphereEval (c₁ • P) u * sphereEval (c₂
            • Q) u - (2 * (l : ℝ) + 1) * sphereEval (c₁ • P) u * sphereEval (c₂ • Q) u - 2 *
            sphereEval (pderiv k (c₁ • P)) u * sphereEval (pderiv k (c₂ • Q)) u) ∂sphMeas) = (c₁ *
            c₂) * ∫ u : UnitSphereTwo,
          ((2 * (l : ℝ) ^ 2 + 6 * (l : ℝ) +
              3) * u.val k ^ 2 * sphereEval P u * sphereEval Q u - (2 *
            (l : ℝ) + 1) * sphereEval P u * sphereEval Q u - 2 * sphereEval (pderiv k P) u *
            sphereEval (pderiv k Q) u) ∂sphMeas := by
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun _ ↦ ?_)
    simp only [Derivation.map_smul, map_smul, smul_apply, smul_eq_mul]
    ring
  rw [hiint]
  ring

private theorem harmPertEntry_eq_of_harmonic (α β γ : ℝ) {l : ℕ} {P Q : MvPolynomial (Fin 3) ℝ}
    (hP : P ∈ harmonicSubmodule (Fin 3) ℝ l) (hQ : Q ∈ harmonicSubmodule (Fin 3) ℝ l) :
    harmPertEntry α β γ l P Q = -(2 * (l : ℝ) * ((l : ℝ) + 1) / (2 * (l : ℝ) + 3)) * (α + β + γ) *
      rSphereInner P Q - (4 * (l : ℝ) * ((l : ℝ) + 1) / ((2 * (l : ℝ) + 1) * (2 * (l : ℝ) + 3))) * ∑
      a : Fin 3, ellipsoidWeight α β γ a * rSphereInner (pderiv a P) (pderiv a Q) := by
  have hcsq (a : Fin 3) :
      (∫ u : UnitSphereTwo, u.val a ^ 2 * sphereEval P u * sphereEval Q u ∂sphMeas) = (2 * (l : ℝ) +
        3)⁻¹ * rSphereInner P Q + (2 / ((2 * (l : ℝ) + 1) * (2 * (l : ℝ) + 3))) * rSphereInner
        (pderiv a P) (pderiv a Q) := by
    obtain ⟨hPhom, _⟩ := mem_harmonicSubmodule_iff.mp hP
    obtain ⟨hQhom, hQΔ⟩ := mem_harmonicSubmodule_iff.mp hQ
    have hXp :
        rSphereInner P (X a * pderiv a Q) = (2 * (l : ℝ) + 1)⁻¹ * rSphereInner (pderiv a P) (pderiv
          a Q) := by
      cases l with
      | zero =>
        rw [pderiv_eq_zero_of_homog_zero hQhom a, mul_zero, map_zero, map_zero, mul_zero]
      | succ m =>
        rw [rSphereInner_X_mul_harm a hP
            (mem_harmonicSubmodule_iff.mpr ⟨hQhom.pderiv (i := a),
              by rw [laplacian_pderiv_comm, hQΔ, map_zero]⟩),
          show 2 * ((m + 1 : ℕ) : ℝ) + 1 = 2 * (m : ℝ) + 3 by
            push_cast
            ring]
    have hsplit :
        (∫ u : UnitSphereTwo, u.val a ^ 2 * sphereEval P u * sphereEval Q u ∂sphMeas) = rSphereInner
          (kelvinHarmPoly l a Q) (X a * P) + (2 * (l : ℝ) + 1)⁻¹ * rSphereInner P (X a * pderiv a Q)
          := by
      change _ = (∫ u : UnitSphereTwo, sphereEval (kelvinHarmPoly l a Q) u * sphereEval (X a * P) u
        ∂sphMeas) + (2 * (l : ℝ) + 1)⁻¹ * ∫ u : UnitSphereTwo, sphereEval P u * sphereEval (X a *
        pderiv a Q) u ∂sphMeas
      rw [← integral_const_mul,
        ← integral_add (integrable_sphereEval_mul _ _)
          ((integrable_sphereEval_mul _ _).const_mul _)]
      exact integral_congr_ae (.of_forall fun u ↦ by
        simp only [kelvinHarmPoly, map_sub, map_mul, sphereEval_normSq, sub_apply,
          mul_apply, one_apply, sphereEval_apply, eval_X, eval_C, Algebra.algebraMap_self,
          RingHom.id_apply]
        ring)
    have hpKQ :
        pderiv a (kelvinHarmPoly l a Q) = Q + (1 - 2 * (2 * (l : ℝ) + 1)⁻¹) • (X a * pderiv a Q) - C
          ((2 * (l : ℝ) + 1)⁻¹) * normSq (Fin 3) ℝ * pderiv a (pderiv a Q) := by
      rw [kelvinHarmPoly, map_sub, pderiv_mul, pderiv_X_self, one_mul, mul_assoc, pderiv_C_mul,
        pderiv_mul, pderiv_normSq, smul_eq_C_mul, map_sub, map_one, map_mul, map_ofNat]
      ring
    have horth_p2 :
        rSphereInner (C ((2 * (l : ℝ) + 1)⁻¹) * normSq (Fin 3) ℝ * pderiv a (pderiv a Q)) P = 0 :=
          by
      have hcongr :
          rSphereInner (C ((2 * (l : ℝ) + 1)⁻¹) * normSq (Fin 3) ℝ * pderiv a (pderiv a Q)) P =
            rSphereInner (((2 * (l : ℝ) + 1)⁻¹) • pderiv a (pderiv a Q)) P := integral_congr_ae
            (.of_forall fun _ ↦ by simp [sphereEval_normSq, smul_eq_mul, mul_assoc])
      rw [hcongr, map_smul, LinearMap.smul_apply, smul_eq_mul, rSphereInner_comm]
      cases l with
      | zero => rw [pderiv_eq_zero_of_homog_zero hQhom a, map_zero, map_zero, mul_zero]
      | succ m =>
        rw [rSphereInner_harm_pderiv_zero a hP
          (mem_harmonicSubmodule_iff.mpr ⟨hQhom.pderiv (i := a),
            by rw [laplacian_pderiv_comm, hQΔ, map_zero]⟩), mul_zero]
    rw [hsplit, rSphereInner_X_mul_harm a (kelvinHarmPoly_mem_and_adjoint l a (R := 0) hQ).1 hP,
      hpKQ,
      map_sub, LinearMap.sub_apply, horth_p2, sub_zero, map_add, map_smul, LinearMap.add_apply,
      LinearMap.smul_apply, smul_eq_mul, rSphereInner_comm Q P,
      rSphereInner_comm (X a * pderiv a Q) P, hXp]
    field_simp
    ring
  have hterm (k : Fin 3) :
      (∫ u : UnitSphereTwo,
          ((2 * (l : ℝ) ^ 2 + 6 * (l : ℝ) +
              3) * u.val k ^ 2 * sphereEval P u * sphereEval Q u - (2 *
            (l : ℝ) + 1) * sphereEval P u * sphereEval Q u - 2 * sphereEval (pderiv k P) u *
            sphereEval (pderiv k Q) u) ∂sphMeas) = -(2 * (l : ℝ) * ((l : ℝ) + 1) / (2 * (l : ℝ) +
            3)) * rSphereInner P Q - (4 * (l : ℝ) * ((l : ℝ) + 1) / ((2 * (l : ℝ) + 1) * (2 * (l :
            ℝ) + 3))) * rSphereInner (pderiv k P) (pderiv k Q) := by
    have hi1 :
        Integrable (fun u : UnitSphereTwo ↦ (2 * (l : ℝ) ^ 2 + 6 * (l : ℝ) + 3) * (u.val k ^ 2 *
          sphereEval P u * sphereEval Q u))
          sphMeas := Continuous.integrable_of_hasCompactSupport (by fun_prop) (.of_compactSpace _)
    have hi2 := (integrable_sphereEval_mul P Q).const_mul (2 * (l : ℝ) + 1)
    have hi3 := (integrable_sphereEval_mul (pderiv k P) (pderiv k Q)).const_mul 2
    have hi12 :
        Integrable (fun u : UnitSphereTwo ↦ (2 * (l : ℝ) ^ 2 + 6 * (l : ℝ) + 3) * (u.val k ^ 2 *
          sphereEval P u * sphereEval Q u) - (2 * (l : ℝ) + 1) * (sphereEval P u * sphereEval Q u))
          sphMeas := hi1.sub hi2
    have heq_int :
        (∫ u : UnitSphereTwo,
          ((2 * (l : ℝ) ^ 2 + 6 * (l : ℝ) +
              3) * u.val k ^ 2 * sphereEval P u * sphereEval Q u - (2 *
            (l : ℝ) + 1) * sphereEval P u * sphereEval Q u - 2 * sphereEval (pderiv k P) u *
            sphereEval (pderiv k Q) u) ∂sphMeas) = ∫ u : UnitSphereTwo,
          ((2 * (l : ℝ) ^ 2 + 6 * (l : ℝ) +
              3) * (u.val k ^ 2 * sphereEval P u * sphereEval Q u) - (2
            * (l : ℝ) + 1) * (sphereEval P u * sphereEval Q u) - 2 * (sphereEval (pderiv k P) u *
            sphereEval (pderiv k Q) u)) ∂sphMeas := integral_congr_ae (.of_forall fun _ ↦ by ring)
    rw [heq_int, integral_sub hi12 hi3, integral_sub hi1 hi2, integral_const_mul,
      integral_const_mul, integral_const_mul, hcsq k]
    change _ * (_ + _) - _ * rSphereInner P Q - 2 * rSphereInner (pderiv k P) (pderiv k Q) = _
    field_simp
    ring
  rw [harmPertEntry]
  change ∑ k : Fin 3, ellipsoidWeight α β γ k * ∫ u : UnitSphereTwo, _ ∂sphMeas = _
  simp_rw [hterm]
  simp only [Fin.sum_univ_three, ellipsoidWeight_zero, ellipsoidWeight_one, ellipsoidWeight_two]
  ring

/-- At `l = 0`, `harmPertEntry α β γ 0 (realHarmCos 0 0) (realHarmCos 0 0) = 0`. -/
@[scoped simp] theorem harmPertEntry_zero_realHarmCos (α β γ : ℝ) :
    harmPertEntry α β γ 0 (realHarmCos 0 0) (realHarmCos 0 0) = 0 := by
  rw [harmPertEntry_eq_of_harmonic α β γ (realHarm_mem_harmonicSubmodule 0 0).1
    (realHarm_mem_harmonicSubmodule 0 0).1]
  simp

private theorem two_mul_sub_one_ne_zero {l : ℕ} (hl : 1 ≤ l) : 2 * (l : ℝ) - 1 ≠ 0 := by
  have : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
  linarith

private theorem solidHarmNorm_sq (l k : ℕ) :
    solidHarmNorm l k ^ 2 = ∫ u : UnitSphereTwo,
        ‖eval (fun i : Fin 3 ↦ (u.val i : ℂ)) (solidHarmPoly l k)‖ ^ 2 ∂sphMeas := by
  rw [solidHarmNorm_def]
  exact Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)

private theorem solidHarmNorm_pos {l k : ℕ} (hk : k ≤ 2 * l) : 0 < solidHarmNorm l k :=
  Real.sqrt_pos.mpr ((integral_norm_sq_solidHarmPoly l k).2.2 hk)

private theorem solidHarmNorm_succ_sq (l k : ℕ) :
    solidHarmNorm l (k + 1) ^ 2 = ((k : ℝ) + 1) * (2 * (l : ℝ) - (k : ℝ)) * solidHarmNorm l k ^ 2 :=
      by
  rw [solidHarmNorm_sq, (integral_norm_sq_solidHarmPoly l k).2.1, ← solidHarmNorm_sq]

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

private theorem solidHarmNorm_pred_sq {l : ℕ} (hl : 1 ≤ l) (k : ℕ) :
    4 * (l : ℝ) ^ 2 * solidHarmNorm (l - 1) k ^ 2 = ((2 * (l : ℝ) + 1) / (2 * (l : ℝ) - 1)) * (2 *
      (l : ℝ) - (k : ℝ)) * (2 * (l : ℝ) - 1 - (k : ℝ)) * solidHarmNorm l k ^ 2 := by
  induction k with
  | zero =>
    obtain ⟨m, rfl⟩ : ∃ m, l = m + 1 := ⟨l - 1, by omega⟩
    rw [Nat.add_sub_cancel, solidHarmNorm_sq, solidHarmNorm_sq,
      (integral_norm_sq_solidHarmPoly (m + 1) 0).1, Finset.prod_range_succ,
      ← (integral_norm_sq_solidHarmPoly m 0).1]
    simp only [Nat.cast_zero, sub_zero, Nat.cast_add, Nat.cast_one]
    rw [show 2 * ((m : ℝ) + 1) - 1 = 2 * (m : ℝ) + 1 by ring]
    field_simp
    ring
  | succ k ih =>
    rw [solidHarmNorm_succ_sq, solidHarmNorm_succ_sq, Nat.cast_sub hl, Nat.cast_one, Nat.cast_add,
      Nat.cast_one]
    linear_combination ((k : ℝ) + 1) * (2 * (l : ℝ) - 2 - (k : ℝ)) * ih

private def sPert (α β γ : ℝ) (l : ℕ) (A B : MvPolynomial (Fin 3) ℂ) : ℂ := -(((2 * (l : ℝ) * ((l :
  ℝ) + 1) / (2 * (l : ℝ) + 3)) * (α + β + γ) : ℝ) : ℂ) * cSphereInner A B - (((4 * (l : ℝ) * ((l :
  ℝ) + 1) / ((2 * (l : ℝ) + 1) * (2 * (l : ℝ) + 3))) : ℝ) : ℂ) * ∑ a : Fin 3, (ellipsoidWeight α β γ
  a : ℂ) * cSphereInner (pderiv a A) (pderiv a B)

private theorem sPert_real_smul_left (α β γ : ℝ) (l : ℕ) (c : ℝ) (A B : MvPolynomial (Fin 3) ℂ) :
    sPert α β γ l ((c : ℂ) • A) B = (c : ℂ) * sPert α β γ l A B := by
  have hp (a : Fin 3) : pderiv a ((c : ℂ) • A) = (c : ℂ) • pderiv a A := by
    rw [smul_eq_C_mul, pderiv_C_mul, ← smul_eq_C_mul]
  simp only [sPert, hp, map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul,
    Complex.conj_ofReal, Fin.sum_univ_three]
  ring

private theorem harmPertEntry_re_im_eq (α β γ : ℝ) (l k₁ k₂ : ℕ) :
    harmPertEntry α β γ l (reMvPoly (solidHarmPoly l k₁)) (reMvPoly (solidHarmPoly l k₂)) = 2⁻¹ *
      ((sPert α β γ l (solidHarmPoly l k₁) (solidHarmPoly l k₂)).re + (sPert α β γ l (map
      (starRingEnd ℂ) (solidHarmPoly l k₁)) (solidHarmPoly l k₂)).re) ∧ harmPertEntry α β γ l
      (imMvPoly (solidHarmPoly l k₁)) (imMvPoly (solidHarmPoly l k₂)) = 2⁻¹ * ((sPert α β γ l
      (solidHarmPoly l k₁) (solidHarmPoly l k₂)).re - (sPert α β γ l (map (starRingEnd ℂ)
      (solidHarmPoly l k₁)) (solidHarmPoly l k₂)).re) ∧ harmPertEntry α β γ l (reMvPoly
      (solidHarmPoly l k₁)) (imMvPoly (solidHarmPoly l k₂)) = 2⁻¹ * ((sPert α β γ l (solidHarmPoly l
      k₁) (solidHarmPoly l k₂)).im + (sPert α β γ l (map (starRingEnd ℂ) (solidHarmPoly l k₁))
      (solidHarmPoly l k₂)).im) := by
  have hsp {P Q : MvPolynomial (Fin 3) ℂ}
      (hP : reMvPoly P ∈ harmonicSubmodule (Fin 3) ℝ l ∧ imMvPoly P ∈ harmonicSubmodule (Fin 3) ℝ l)
      (hQ : reMvPoly Q ∈ harmonicSubmodule (Fin 3) ℝ l ∧ imMvPoly Q ∈ harmonicSubmodule (Fin 3) ℝ l)
        :
      sPert α β γ l P Q = ((harmPertEntry α β γ l (reMvPoly P) (reMvPoly Q) + harmPertEntry α β γ l
        (imMvPoly P) (imMvPoly Q) : ℝ) : ℂ) + ((harmPertEntry α β γ l (reMvPoly P) (imMvPoly Q) -
        harmPertEntry α β γ l (imMvPoly P) (reMvPoly Q) : ℝ) : ℂ) * Complex.I := by
    have hp (a : Fin 3) (R : MvPolynomial (Fin 3) ℂ) := (reMvPoly_imMvPoly_decomp (pderiv a R)).2
      (pderiv a (reMvPoly R)) (pderiv a (imMvPoly R)) (by
        conv_lhs => rw [(reMvPoly_imMvPoly_decomp R).1]
        rw [map_add, pderiv_C_mul, pderiv_map, pderiv_map])
    rw [harmPertEntry_eq_of_harmonic α β γ hP.1 hQ.1,
      harmPertEntry_eq_of_harmonic α β γ hP.2 hQ.2,
      harmPertEntry_eq_of_harmonic α β γ hP.1 hQ.2,
      harmPertEntry_eq_of_harmonic α β γ hP.2 hQ.1, sPert]
    dsimp only [cSphereInner, LinearMap.coe_mk, AddHom.coe_mk]
    simp_rw [(hp _ P).1, (hp _ P).2, (hp _ Q).1, (hp _ Q).2]
    simp only [Fin.sum_univ_three, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_neg,
      Complex.ofReal_mul]
    ring
  have hconj :
      reMvPoly (map (starRingEnd ℂ) (solidHarmPoly l k₁)) = reMvPoly (solidHarmPoly l k₁) ∧ imMvPoly
        (map (starRingEnd ℂ) (solidHarmPoly l k₁)) = -imMvPoly (solidHarmPoly l k₁) :=
        (reMvPoly_imMvPoly_decomp _).2 _ _ (by
      conv_lhs => rw [(reMvPoly_imMvPoly_decomp (solidHarmPoly l k₁)).1]
      simp only [map_add, map_mul, map_C, Complex.conj_I, map_neg, map_map,
        show (starRingEnd ℂ).comp Complex.ofRealHom = Complex.ofRealHom from RingHom.ext fun _ ↦
          Complex.conj_ofReal _]
      ring)
  have h1 := hsp (solidHarmPoly_homog_laplacian_mem l k₁).2.2
    (solidHarmPoly_homog_laplacian_mem l k₂).2.2
  have h2 := hsp
    ⟨hconj.1 ▸ (solidHarmPoly_homog_laplacian_mem l k₁).2.2.1,
      hconj.2 ▸ Submodule.neg_mem _ (solidHarmPoly_homog_laplacian_mem l k₁).2.2.2⟩
    (solidHarmPoly_homog_laplacian_mem l k₂).2.2
  have hneg (A B : MvPolynomial (Fin 3) ℝ) :
      harmPertEntry α β γ l (-A) B = -harmPertEntry α β γ l A B := by
    simpa using harmPertEntry_smul α β γ l (-1) 1 A B
  rw [hconj.1, hconj.2, hneg, hneg] at h2
  have h1r := congrArg Complex.re h1
  have h2r := congrArg Complex.re h2
  have h1i := congrArg Complex.im h1
  have h2i := congrArg Complex.im h2
  simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re,
    Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero,
    zero_add] at h1r h2r h1i h2i
  exact ⟨by linarith, by linarith, by linarith⟩

private def cPertDiag (α β γ : ℝ) (l k : ℕ) : ℝ := -(2 * (l : ℝ) * ((l : ℝ) + 1) / (2 * (l : ℝ) +
  3)) * (α + β + γ) - ((l : ℝ) * ((l : ℝ) + 1) / ((2 * (l : ℝ) - 1) * (2 * (l : ℝ) + 3))) * ((α + β)
  * ((k : ℝ) * ((k : ℝ) - 1) + (2 * (l : ℝ) - (k : ℝ)) * (2 * (l : ℝ) - 1 - (k : ℝ))) + 4 * γ * (k :
  ℝ) * (2 * (l : ℝ) - (k : ℝ)))

private def cPertAdj (α β : ℝ) (l k : ℕ) : ℝ := -(β - α) * ((l : ℝ) * ((l : ℝ) + 1) / ((2 * (l : ℝ)
  + 3) * (2 * (l : ℝ) - 1))) * Real.sqrt (((k : ℝ) + 1) * ((k : ℝ) + 2) * (2 * (l : ℝ) - (k : ℝ)) *
  (2 * (l : ℝ) - 1 - (k : ℝ)))

private def pertRad (l k : ℕ) : ℝ := ((k : ℝ) + 1) * ((k : ℝ) + 2) * (2 * (l : ℝ) - (k : ℝ)) * (2 *
  (l : ℝ) - 1 - (k : ℝ))

private def dMinusPoly (P : MvPolynomial (Fin 3) ℂ) : MvPolynomial (Fin 3) ℂ := pderiv 0 P - C
  Complex.I * pderiv 1 P

private def dPlusPoly (P : MvPolynomial (Fin 3) ℂ) : MvPolynomial (Fin 3) ℂ := pderiv 0 P + C
  Complex.I * pderiv 1 P

private theorem cSphereInner_real_smul (a b : ℝ) (l j₁ j₂ : ℕ) :
    cSphereInner ((a : ℂ) • solidHarmPoly l j₁) ((b : ℂ) • solidHarmPoly l j₂) = if j₁ = j₂ then ((a
      * b * solidHarmNorm l j₁ ^ 2 : ℝ) : ℂ) else 0 := by
  simp only [map_smulₛₗ, RingHom.id_apply, LinearMap.smul_apply, Complex.conj_ofReal,
    smul_eq_mul, cSphereInner_solidHarmPoly]
  rcases eq_or_ne j₁ j₂ with rfl | h
  · rw [ite_eq_left rfl, ite_eq_left rfl]
    push_cast
    ring
  · simp [h]

private theorem sPert_solidHarmPoly (α β γ : ℝ) {l : ℕ} (hl : 1 ≤ l) (k₁ k₂ : ℕ) :
    sPert α β γ l (solidHarmPoly l k₁) (solidHarmPoly l k₂) = ((if k₁ = k₂ then cPertDiag α β γ l k₁
      * solidHarmNorm l k₁ ^ 2
        else if k₁ + 2 = k₂ then
          -(β - α) * ((l : ℝ) * ((l : ℝ) + 1) / ((2 * (l : ℝ) + 3) * (2 * (l : ℝ) - 1))) * pertRad l
            k₁ * solidHarmNorm l k₁ ^ 2
        else if k₂ + 2 = k₁ then
          -(β - α) * ((l : ℝ) * ((l : ℝ) + 1) / ((2 * (l : ℝ) + 3) * (2 * (l : ℝ) - 1))) * pertRad l
            k₂ * solidHarmNorm l k₂ ^ 2
        else 0 : ℝ) : ℂ) := by
  have hgrad (A B : MvPolynomial (Fin 3) ℂ) :
      (∑ a : Fin 3, (ellipsoidWeight α β γ a : ℂ) * cSphereInner (pderiv a A) (pderiv a B)) = (((α +
        β) / 4 : ℝ) : ℂ) * (cSphereInner (dPlusPoly A) (dPlusPoly B) + cSphereInner (dMinusPoly A)
        (dMinusPoly B)) - (((β - α) / 4 : ℝ) : ℂ) * (cSphereInner (dPlusPoly A) (dMinusPoly B) +
        cSphereInner (dMinusPoly A) (dPlusPoly B)) + (γ : ℂ) * cSphereInner (pderiv 2 A) (pderiv 2
        B) := by
    have hp0 (P : MvPolynomial (Fin 3) ℂ) : pderiv 0 P = (2⁻¹ : ℂ) • (dPlusPoly P + dMinusPoly P) :=
      by
      rw [dPlusPoly, dMinusPoly, smul_eq_C_mul,
        show C (2⁻¹ : ℂ) * (pderiv 0 P + C Complex.I * pderiv 1 P + (pderiv 0 P - C Complex.I *
          pderiv 1 P)) = C ((2⁻¹ : ℂ) * 2) * pderiv 0 P by
          rw [map_mul, map_ofNat]
          ring,
        inv_mul_cancel₀ two_ne_zero, map_one, one_mul]
    have hp1 (P : MvPolynomial (Fin 3) ℂ) :
        pderiv 1 P = (-Complex.I * 2⁻¹) • (dPlusPoly P - dMinusPoly P) := by
      have hCI2 : (C Complex.I : MvPolynomial (Fin 3) ℂ) * C Complex.I = -1 := by
        rw [← map_mul, Complex.I_mul_I, map_neg, map_one]
      rw [dPlusPoly, dMinusPoly, smul_eq_C_mul,
        show pderiv 0 P + C Complex.I * pderiv 1 P - (pderiv 0 P - C Complex.I * pderiv 1 P) = C 2 *
          (C Complex.I * pderiv 1 P) by
          rw [map_ofNat]
          ring,
        map_mul, map_neg,
        show -C Complex.I * C (2⁻¹ : ℂ) * (C 2 * (C Complex.I * pderiv 1 P)) = -(C Complex.I * C
          Complex.I) * C ((2⁻¹ : ℂ) * 2) * pderiv 1 P by
          rw [map_mul, map_ofNat]
          ring,
        hCI2, neg_neg, one_mul, inv_mul_cancel₀ two_ne_zero, map_one, one_mul]
    rw [Fin.sum_univ_three, ellipsoidWeight_zero, ellipsoidWeight_one, ellipsoidWeight_two, hp0 A,
      hp0 B, hp1 A, hp1 B]
    simp only [map_add, map_sub, map_smulₛₗ, RingHom.id_apply, LinearMap.add_apply,
      LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, map_mul, map_neg, Complex.conj_I,
      Complex.conj_inv, map_ofNat, Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_sub,
      Complex.ofReal_ofNat]
    linear_combination
      (-(β : ℂ) / 4 * ((cSphereInner (dPlusPoly A) (dPlusPoly B) - cSphereInner (dPlusPoly A)
        (dMinusPoly B)) - (cSphereInner (dMinusPoly A) (dPlusPoly B) - cSphereInner (dMinusPoly A)
        (dMinusPoly B)))) * Complex.I_sq
  have hdM :
      cSphereInner (dMinusPoly (solidHarmPoly l k₁)) (dMinusPoly (solidHarmPoly l k₂)) = if k₁ = k₂
        then
          ((((2 * (l : ℝ) + 1) / (2 * (l : ℝ) - 1)) * (2 * (l : ℝ) - (k₁ : ℝ)) * (2 * (l : ℝ) - 1 -
            (k₁ : ℝ)) * solidHarmNorm l k₁ ^ 2 : ℝ) : ℂ)
        else 0 := by
    rw [dMinusPoly, dMinusPoly, (pderiv_solidHarmPoly l k₁).1, (pderiv_solidHarmPoly l k₂).1,
      show (2 * (l : ℂ)) = ((2 * (l : ℝ) : ℝ) : ℂ) by simp, cSphereInner_real_smul]
    rcases eq_or_ne k₁ k₂ with rfl | heq
    · rw [ite_eq_left rfl, ite_eq_left rfl, ← solidHarmNorm_pred_sq hl k₁]
      exact congrArg Complex.ofReal (by ring)
    · simp [heq]
  have hp2 :
      cSphereInner (pderiv 2 (solidHarmPoly l k₁)) (pderiv 2 (solidHarmPoly l k₂)) = if k₁ = k₂ then
          ((((2 * (l : ℝ) + 1) / (2 * (l : ℝ) - 1)) * (k₁ : ℝ) * (2 * (l : ℝ) - (k₁ : ℝ)) *
            solidHarmNorm l k₁ ^ 2 : ℝ) : ℂ)
        else 0 := if hk1 : k₁ = 0 then by simp [hk1, (pderiv_solidHarmPoly l 0).2.1]
    else if hk2 : k₂ = 0 then by simp [hk1, hk2, (pderiv_solidHarmPoly l 0).2.1]
    else by
      obtain ⟨j₁, rfl⟩ : ∃ j, k₁ = j + 1 := ⟨k₁ - 1, by omega⟩
      obtain ⟨j₂, rfl⟩ : ∃ j, k₂ = j + 1 := ⟨k₂ - 1, by omega⟩
      rw [(pderiv_solidHarmPoly l (j₁ + 1)).2.1, (pderiv_solidHarmPoly l (j₂ + 1)).2.1,
        Nat.add_sub_cancel, Nat.add_sub_cancel,
        show -(2 * (l : ℂ) * ((j₁ + 1 : ℕ) : ℂ)) = ((-(2 * (l : ℝ) * ((j₁ : ℝ) + 1)) : ℝ) : ℂ) by
          simp [Nat.cast_add],
        show -(2 * (l : ℂ) * ((j₂ + 1 : ℕ) : ℂ)) = ((-(2 * (l : ℝ) * ((j₂ : ℝ) + 1)) : ℝ) : ℂ) by
          simp [Nat.cast_add],
        cSphereInner_real_smul]
      rcases eq_or_ne j₁ j₂ with rfl | heq
      · rw [ite_eq_left rfl, ite_eq_left rfl, solidHarmNorm_succ_sq, Nat.cast_add, Nat.cast_one]
        exact congrArg Complex.ofReal
          (by linear_combination ((j₁ : ℝ) + 1) ^ 2 * solidHarmNorm_pred_sq hl j₁)
      · rw [ite_eq_right heq, ite_eq_right (by omega)]
  have hdP0 {j : ℕ} (hj : j < 2) : dPlusPoly (solidHarmPoly l j) = 0 := if h0 : j = 0 then by simp
    [h0, dPlusPoly, (pderiv_solidHarmPoly l 0).2.2]
    else by simp [show j = 1 by omega, dPlusPoly, (pderiv_solidHarmPoly l 1).2.2]
  have hdP :
      cSphereInner (dPlusPoly (solidHarmPoly l k₁)) (dPlusPoly (solidHarmPoly l k₂)) = if k₁ = k₂
        then
          ((((2 * (l : ℝ) + 1) / (2 * (l : ℝ) - 1)) * (k₁ : ℝ) * ((k₁ : ℝ) - 1) * solidHarmNorm l k₁
            ^ 2 : ℝ) : ℂ)
        else 0 := if hk1 : k₁ < 2 then by
      rw [hdP0 hk1, map_zero, LinearMap.zero_apply]
      exact if h12 : k₁ = k₂ then
        (if h0 : k₁ = 0 then by simp [← h12, h0] else by simp [← h12, show k₁ = 1 by omega])
      else by simp [h12]
    else if hk2 : k₂ < 2 then by simp [hdP0 hk2, show k₁ ≠ k₂ by omega]
    else by
      obtain ⟨j₁, rfl⟩ : ∃ j, k₁ = j + 2 := ⟨k₁ - 2, by omega⟩
      obtain ⟨j₂, rfl⟩ : ∃ j, k₂ = j + 2 := ⟨k₂ - 2, by omega⟩
      have hc (j : ℕ) :
          -(2 * (l : ℂ) * ((j + 2 : ℕ) : ℂ) * (((j + 2 : ℕ) : ℂ) - 1)) = ((-(2 * (l : ℝ) * ((j : ℝ)
            + 2) * ((j : ℝ) + 1)) : ℝ) : ℂ) := by
        push_cast
        ring
      rw [dPlusPoly, dPlusPoly, (pderiv_solidHarmPoly l (j₁ + 2)).2.2,
        (pderiv_solidHarmPoly l (j₂ + 2)).2.2, Nat.add_sub_cancel, Nat.add_sub_cancel, hc j₁,
        hc j₂, cSphereInner_real_smul]
      rcases eq_or_ne j₁ j₂ with rfl | heq
      · rw [ite_eq_left rfl, ite_eq_left rfl, show j₁ + 2 = (j₁ + 1) + 1 from rfl,
          solidHarmNorm_succ_sq l (j₁ + 1), solidHarmNorm_succ_sq l j₁]
        exact congrArg Complex.ofReal (by
          push_cast
          linear_combination (((j₁ : ℝ) + 2) * ((j₁ : ℝ) + 1)) ^ 2 * solidHarmNorm_pred_sq hl j₁)
      · rw [ite_eq_right heq, ite_eq_right (by omega)]
  have hdMP (a b : ℕ) :
      cSphereInner (dMinusPoly (solidHarmPoly l a)) (dPlusPoly (solidHarmPoly l b)) = if a + 2 = b
        then
          ((-(((2 * (l : ℝ) + 1) / (2 * (l : ℝ) - 1)) * pertRad l a * solidHarmNorm l a ^ 2) : ℝ) :
            ℂ)
        else 0 := if hb : b < 2 then by simp [hdP0 hb, show a + 2 ≠ b by omega]
    else by
      obtain ⟨j, rfl⟩ : ∃ j, b = j + 2 := ⟨b - 2, by omega⟩
      rw [dMinusPoly, dPlusPoly, (pderiv_solidHarmPoly l a).1,
        (pderiv_solidHarmPoly l (j + 2)).2.2, Nat.add_sub_cancel,
        show -(2 * (l : ℂ) * ((j + 2 : ℕ) : ℂ) * (((j + 2 : ℕ) : ℂ) - 1)) = ((-(2 * (l : ℝ) * ((j :
          ℝ) + 2) * ((j : ℝ) + 1)) : ℝ) : ℂ) by
          push_cast
          ring,
        show (2 * (l : ℂ)) = ((2 * (l : ℝ) : ℝ) : ℂ) by simp,
        cSphereInner_real_smul]
      rcases eq_or_ne a j with rfl | heq
      · rw [ite_eq_left rfl, ite_eq_left rfl, pertRad]
        exact congrArg Complex.ofReal
          (by linear_combination -(((a : ℝ) + 1) * ((a : ℝ) + 2)) * solidHarmNorm_pred_sq hl a)
      · rw [ite_eq_right heq, ite_eq_right (by omega)]
  have h2l1c : (2 * (l : ℂ) - 1) ≠ 0 := by exact_mod_cast two_mul_sub_one_ne_zero hl
  have h2l1pc : (2 * (l : ℂ) + 1) ≠ 0 := by exact_mod_cast (by positivity : (2 * (l : ℝ) + 1) ≠ 0)
  have h2l3c : (2 * (l : ℂ) + 3) ≠ 0 := by exact_mod_cast (by positivity : (2 * (l : ℝ) + 3) ≠ 0)
  rw [sPert, cSphereInner_solidHarmPoly, hgrad, hdP, hdM, hp2,
    cSphereInner_conj_symm (dMinusPoly _) (dPlusPoly _), hdMP k₂ k₁, hdMP k₁ k₂]
  rcases eq_or_ne k₁ k₂ with rfl | heq
  · simp only [↓reduceIte, show ¬(k₁ + 2 = k₁) by omega, star_zero, cPertDiag]
    push_cast
    field_simp [h2l1c, h2l1pc, h2l3c]
    ring
  · rcases eq_or_ne (k₁ + 2) k₂ with rfl | h12
    · simp only [heq, ↓reduceIte, show ¬(k₁ + 2 + 2 = k₁) by omega, star_zero, pertRad]
      push_cast
      field_simp [h2l1c, h2l1pc, h2l3c]
      ring
    · rcases eq_or_ne (k₂ + 2) k₁ with rfl | h21
      · simp only [heq, h12, ↓reduceIte, Complex.star_def, Complex.conj_ofReal, pertRad]
        push_cast
        field_simp [h2l1c, h2l1pc, h2l3c]
        ring
      · simp [heq, h12, h21]

private theorem sPert_map_conj_eq_zero (α β γ : ℝ) {l m₁ m₂ : ℕ} (hl : 1 ≤ l)
    (hm₁ : m₁ ≤ l) (hm₂ : m₂ ≤ l) (h0 : m₁ + m₂ ≠ 0) (h2 : m₁ + m₂ ≠ 2) :
    sPert α β γ l (map (starRingEnd ℂ) (solidHarmPoly l (l - m₁))) (solidHarmPoly l (l - m₂)) = 0 :=
      by
  obtain ⟨c, hc⟩ := (map_conj_solidHarmPoly l m₁).2.2 hm₁
  rw [hc, sPert_real_smul_left, sPert_solidHarmPoly α β γ hl, ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), Complex.ofReal_zero, mul_zero]

private theorem sPert_map_conj_one_one (α β γ : ℝ) {l : ℕ} (hl : 1 ≤ l) :
    sPert α β γ l (map (starRingEnd ℂ) (solidHarmPoly l (l - 1))) (solidHarmPoly l (l - 1)) =
      ((-cPertAdj α β l (l - 1) * solidHarmNorm l (l - 1) ^ 2 : ℝ) : ℂ) := by
  have hrad1 : pertRad l (l - 1) = ((l : ℝ) * ((l : ℝ) + 1)) ^ 2 := by
    rw [pertRad, Nat.cast_sub hl, Nat.cast_one]
    ring
  rw [(map_conj_solidHarmPoly l 1).2.1 hl, ← Complex.ofReal_neg, sPert_real_smul_left,
    sPert_solidHarmPoly α β γ hl,
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
    ← Complex.ofReal_mul]
  refine congrArg Complex.ofReal ?_
  rw [cPertAdj,
    show (((l - 1 : ℕ) : ℝ) + 1) * (((l - 1 : ℕ) : ℝ) + 2) * (2 * (l : ℝ) - ((l - 1 : ℕ) : ℝ)) * (2
      * (l : ℝ) - 1 - ((l - 1 : ℕ) : ℝ)) = pertRad l (l - 1) from rfl,
    hrad1, Real.sqrt_sq (by positivity)]
  field_simp

private def cosFactor (l m : ℕ) : ℝ := if l < m then 0 else if m = 0 then (solidHarmNorm l l)⁻¹ else
  Real.sqrt 2 * (solidHarmNorm l (l - m))⁻¹

private def sinFactor (l m : ℕ) : ℝ := if m = 0 ∨ l < m then 0 else Real.sqrt 2 * (solidHarmNorm l
  (l - m))⁻¹

private theorem realHarmCos_eq_smul (l m : ℕ) :
    realHarmCos l m = cosFactor l m • reMvPoly (solidHarmPoly l (l - m)) := by
  rw [realHarmCos_def, cosFactor]
  exact if h1 : l < m then by simp [h1]
    else if h2 : m = 0 then by simp [h2] else by simp [h1, h2]

private theorem realHarmSin_eq_smul (l m : ℕ) :
    realHarmSin l m = sinFactor l m • imMvPoly (solidHarmPoly l (l - m)) := by
  rw [realHarmSin_def, sinFactor]
  exact if h : m = 0 ∨ l < m then by simp [h] else by simp [h]

private theorem sqrt2_norm_cancel {N : ℝ} (hN : N ≠ 0) (a : ℝ) :
    Real.sqrt 2 * N⁻¹ * (Real.sqrt 2 * N⁻¹) * (2⁻¹ * (a * N ^ 2)) = a := by
  calc Real.sqrt 2 * N⁻¹ * (Real.sqrt 2 * N⁻¹) * (2⁻¹ * (a * N ^ 2))
      = (Real.sqrt 2 * Real.sqrt 2) * 2⁻¹ * (N⁻¹ ^ 2 * N ^ 2) * a := by ring
    _ = a := by
        rw [Real.mul_self_sqrt (by norm_num)]
        field_simp [hN]

/-- Cross `(realHarmCos, realHarmSin)` and `(realHarmSin, realHarmCos)` entries vanish. -/
theorem harmPertEntry_realHarmCos_sin_eq_zero (α β γ : ℝ) (l m₁ m₂ : ℕ) :
    harmPertEntry α β γ l (realHarmCos l m₁) (realHarmSin l m₂) = 0 ∧ harmPertEntry α β γ l
      (realHarmSin l m₁) (realHarmCos l m₂) = 0 := by
  have hcs (a b : ℕ) : harmPertEntry α β γ l (realHarmCos l a) (realHarmSin l b) = 0 := if ha : l <
    a then by simp [harmPertEntry, realHarmCos_def, ha]
    else if hb : b = 0 ∨ l < b then by simp [harmPertEntry, realHarmSin_def, hb]
    else by
      have hl : 1 ≤ l := by omega
      obtain ⟨c, hc⟩ := (map_conj_solidHarmPoly l a).2.2 (by omega)
      rw [realHarmCos_eq_smul, realHarmSin_eq_smul, harmPertEntry_smul,
        (harmPertEntry_re_im_eq α β γ l (l - a) (l - b)).2.2, hc, sPert_real_smul_left,
        sPert_solidHarmPoly α β γ hl, sPert_solidHarmPoly α β γ hl, ← Complex.ofReal_mul,
        Complex.ofReal_im, Complex.ofReal_im, add_zero, mul_zero, mul_zero]
  exact ⟨hcs m₁ m₂, (harmPertEntry_symm α β γ l _ _).trans (hcs m₂ m₁)⟩

/-- Non-adjacent or opposite-parity cosine and sine perturbation entries vanish. -/
theorem harmPertEntry_eq_zero_of_nonadj (α β γ : ℝ) (l : ℕ) {m₁ m₂ : ℕ}
    (hne : m₁ ≠ m₂) (h12 : m₁ + 2 ≠ m₂) (h21 : m₂ + 2 ≠ m₁) :
    harmPertEntry α β γ l (realHarmCos l m₁) (realHarmCos l m₂) = 0 ∧ harmPertEntry α β γ l
      (realHarmSin l m₁) (realHarmSin l m₂) = 0 := ⟨if hm₁ : l < m₁ then by simp [harmPertEntry,
      realHarmCos_def, hm₁]
   else if hm₂ : l < m₂ then by simp [harmPertEntry, realHarmCos_def, hm₂]
   else by
    have hl : 1 ≤ l := by omega
    rw [realHarmCos_eq_smul, realHarmCos_eq_smul, harmPertEntry_smul,
      (harmPertEntry_re_im_eq α β γ l (l - m₁) (l - m₂)).1, sPert_solidHarmPoly α β γ hl,
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      sPert_map_conj_eq_zero α β γ hl (by omega) (by omega) (by omega) (by omega)]
    simp,
   if hc₁ : m₁ = 0 ∨ l < m₁ then by simp [harmPertEntry, realHarmSin_def, hc₁]
   else if hc₂ : m₂ = 0 ∨ l < m₂ then by simp [harmPertEntry, realHarmSin_def, hc₂]
   else by
    have hl : 1 ≤ l := by omega
    rw [realHarmSin_eq_smul, realHarmSin_eq_smul, harmPertEntry_smul,
      (harmPertEntry_re_im_eq α β γ l (l - m₁) (l - m₂)).2.1, sPert_solidHarmPoly α β γ hl,
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      sPert_map_conj_eq_zero α β γ hl (by omega) (by omega) (by omega) (by omega)]
    simp⟩

private theorem harmPertEntry_cos_diag (α β γ : ℝ) {l m : ℕ} (hl : 1 ≤ l) (hm : m ≤ l) :
    harmPertEntry α β γ l (realHarmCos l m) (realHarmCos l m) = cPertDiag α β γ l (l - m) - if m = 1
      then cPertAdj α β l (l - 1) else 0 := by
  rcases eq_or_ne m 0 with rfl | hz
  · rw [realHarmCos_def, ite_eq_right (by omega), ite_eq_left rfl, Nat.sub_zero,
      ite_eq_right one_ne_zero.symm, sub_zero, harmPertEntry_smul,
      (harmPertEntry_re_im_eq α β γ l l l).1, (map_conj_solidHarmPoly l 0).1,
      sPert_solidHarmPoly α β γ hl, ite_eq_left rfl, Complex.ofReal_re]
    have hne : solidHarmNorm l l ≠ 0 := (solidHarmNorm_pos (by omega)).ne'
    field_simp [hne]
    ring
  · rw [realHarmCos_def, ite_eq_right (by omega), ite_eq_right hz, harmPertEntry_smul,
      (harmPertEntry_re_im_eq α β γ l (l - m) (l - m)).1, sPert_solidHarmPoly α β γ hl,
      ite_eq_left rfl, Complex.ofReal_re]
    rcases eq_or_ne m 1 with rfl | hm1
    · rw [ite_eq_left rfl, sPert_map_conj_one_one α β γ hl, Complex.ofReal_re, neg_mul,
        ← sub_eq_add_neg, ← sub_mul]
      exact sqrt2_norm_cancel (solidHarmNorm_pos (by omega)).ne' _
    · rw [ite_eq_right hm1, sub_zero, sPert_map_conj_eq_zero α β γ hl hm hm (by omega) (by omega),
        Complex.zero_re, add_zero]
      exact sqrt2_norm_cancel (solidHarmNorm_pos (by omega)).ne' _

private theorem harmPertEntry_sin_diag (α β γ : ℝ) {l m : ℕ} (hm1 : 1 ≤ m) (hm : m ≤ l) :
    harmPertEntry α β γ l (realHarmSin l m) (realHarmSin l m) = cPertDiag α β γ l (l - m) + if m = 1
      then cPertAdj α β l (l - 1) else 0 := by
  have hl : 1 ≤ l := le_trans hm1 hm
  rw [realHarmSin_def, ite_eq_right (by omega), harmPertEntry_smul,
    (harmPertEntry_re_im_eq α β γ l (l - m) (l - m)).2.1, sPert_solidHarmPoly α β γ hl,
    ite_eq_left rfl, Complex.ofReal_re]
  rcases eq_or_ne m 1 with rfl | h1
  · rw [ite_eq_left rfl, sPert_map_conj_one_one α β γ hl, Complex.ofReal_re, neg_mul,
      sub_neg_eq_add, ← add_mul]
    exact sqrt2_norm_cancel (solidHarmNorm_pos (by omega)).ne' _
  · rw [ite_eq_right h1, add_zero, sPert_map_conj_eq_zero α β γ hl hm hm (by omega) (by omega),
      Complex.zero_re, sub_zero]
    exact sqrt2_norm_cancel (solidHarmNorm_pos (by omega)).ne' _

private theorem norm_step_two_cancel {l j : ℕ} (hj : j + 2 ≤ 2 * l) :
    (solidHarmNorm l (j + 2))⁻¹ * (solidHarmNorm l j)⁻¹ * (pertRad l j * solidHarmNorm l j ^ 2) =
      Real.sqrt (pertRad l j) := by
  have hrad_pos : 0 < pertRad l j := by
    have hklt : (j : ℝ) + 2 ≤ 2 * (l : ℝ) := by exact_mod_cast hj
    dsimp only [pertRad]
    exact mul_pos (mul_pos (mul_pos (by positivity) (by positivity)) (by linarith)) (by linarith)
  have hnorm2 : solidHarmNorm l (j + 2) = Real.sqrt (pertRad l j) * solidHarmNorm l j := by
    refine (sq_eq_sq₀ ?_ ?_).mp ?_
    · rw [solidHarmNorm_def]
      exact Real.sqrt_nonneg _
    · refine mul_nonneg (Real.sqrt_nonneg _) ?_
      rw [solidHarmNorm_def]
      exact Real.sqrt_nonneg _
    · rw [mul_pow, Real.sq_sqrt hrad_pos.le, show j + 2 = (j + 1) + 1 from rfl,
        solidHarmNorm_succ_sq, solidHarmNorm_succ_sq, pertRad]
      push_cast
      ring
  have hne : solidHarmNorm l j ≠ 0 := (solidHarmNorm_pos (by omega)).ne'
  have hsne : Real.sqrt (pertRad l j) ≠ 0 := (Real.sqrt_pos.mpr hrad_pos).ne'
  rw [hnorm2]
  field_simp [hne, hsne]
  exact (Real.sq_sqrt hrad_pos.le).symm

private theorem adj_scale_ident (α β : ℝ) {l j : ℕ} (hj : j + 2 ≤ 2 * l) :
    Real.sqrt 2 * (solidHarmNorm l (j + 2))⁻¹ * (Real.sqrt 2 * (solidHarmNorm l j)⁻¹) * (2⁻¹ * (-(β
      - α) * ((l : ℝ) * ((l : ℝ) + 1) / ((2 * (l : ℝ) + 3) * (2 * (l : ℝ) - 1))) * pertRad l j *
      solidHarmNorm l j ^ 2)) = cPertAdj α β l j := by
  calc Real.sqrt 2 * (solidHarmNorm l (j + 2))⁻¹ * (Real.sqrt 2 * (solidHarmNorm l j)⁻¹) * (2⁻¹ *
    (-(β - α) * ((l : ℝ) * ((l : ℝ) + 1) / ((2 * (l : ℝ) + 3) * (2 * (l : ℝ) - 1))) * pertRad l j *
    solidHarmNorm l j ^ 2))
      = (Real.sqrt 2 * Real.sqrt 2 * 2⁻¹) * (-(β - α) * ((l : ℝ) * ((l : ℝ) + 1) / ((2 * (l : ℝ) +
        3) * (2 * (l : ℝ) - 1)))) * ((solidHarmNorm l (j + 2))⁻¹ * (solidHarmNorm l j)⁻¹ * (pertRad
        l j * solidHarmNorm l j ^ 2)) := by ring
    _ = cPertAdj α β l j := by
        rw [Real.mul_self_sqrt (by norm_num), norm_step_two_cancel hj, cPertAdj, pertRad]
        ring

private theorem harmPertEntry_cos_adj (α β γ : ℝ) {l m : ℕ} (hm : m + 2 ≤ l) :
    harmPertEntry α β γ l (realHarmCos l m) (realHarmCos l (m + 2)) = (if m = 0 then Real.sqrt 2
      else 1) * cPertAdj α β l (l - (m + 2)) := by
  have hl : 1 ≤ l := by omega
  set j : ℕ := l - (m + 2)
  rcases eq_or_ne m 0 with rfl | hz
  · rw [ite_eq_left rfl, realHarmCos_def, ite_eq_right (by omega), ite_eq_left rfl, realHarmCos_def,
      ite_eq_right (by omega), ite_eq_right (by omega), zero_add, harmPertEntry_smul,
      (harmPertEntry_re_im_eq α β γ l l j).1, (map_conj_solidHarmPoly l 0).1,
      cPertAdj,
      show (((j : ℝ) + 1) * ((j : ℝ) + 2) * (2 * (l : ℝ) - (j : ℝ)) * (2 * (l : ℝ) - 1 - (j : ℝ))) =
        pertRad l j from rfl,
      show l = j + 2 by omega, Nat.add_sub_cancel, sPert_solidHarmPoly α β γ (by omega),
        ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_left rfl, Complex.ofReal_re]
    linear_combination
      Real.sqrt 2 * (-(β - α) * (((j + 2 : ℕ) : ℝ) * (((j + 2 : ℕ) : ℝ) + 1) / ((2 * ((j + 2 : ℕ) :
        ℝ) + 3) * (2 * ((j + 2 : ℕ) : ℝ) - 1)))) * norm_step_two_cancel (l := j + 2) (j := j) (by
        omega)
  · rw [ite_eq_right hz, one_mul, realHarmCos_def, ite_eq_right (by omega), ite_eq_right hz,
      realHarmCos_def, ite_eq_right (by omega), ite_eq_right (by omega), harmPertEntry_smul,
      (harmPertEntry_re_im_eq α β γ l (l - m) j).1,
      sPert_map_conj_eq_zero α β γ hl (by omega) hm (by omega) (by omega), Complex.zero_re,
      add_zero, show l - m = j + 2 by omega, sPert_solidHarmPoly α β γ hl,
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl, Complex.ofReal_re]
    exact adj_scale_ident α β (by omega)

private theorem harmPertEntry_sin_adj (α β γ : ℝ) {l m : ℕ} (hm1 : 1 ≤ m) (hm : m + 2 ≤ l) :
    harmPertEntry α β γ l (realHarmSin l m) (realHarmSin l (m + 2)) = cPertAdj α β l (l - (m + 2))
      := by
  have hl : 1 ≤ l := by omega
  set j : ℕ := l - (m + 2)
  rw [realHarmSin_def, ite_eq_right (by omega), realHarmSin_def, ite_eq_right (by omega),
    harmPertEntry_smul, (harmPertEntry_re_im_eq α β γ l (l - m) j).2.1,
    sPert_map_conj_eq_zero α β γ hl (by omega) hm (by omega) (by omega), Complex.zero_re, sub_zero,
    show l - m = j + 2 by omega, sPert_solidHarmPoly α β γ hl, ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_left rfl, Complex.ofReal_re]
  exact adj_scale_ident α β (by omega)

/-- Biaxial off-diagonal cosine and sine perturbation entries vanish (`α = β`, `m₁ ≠ m₂`). -/
theorem harmPertEntry_biaxial_offDiag (α β' : ℝ) (l : ℕ) {m₁ m₂ : ℕ} (hne : m₁ ≠ m₂) :
    harmPertEntry α α β' l (realHarmCos l m₁) (realHarmCos l m₂) = 0 ∧ harmPertEntry α α β' l
      (realHarmSin l m₁) (realHarmSin l m₂) = 0 := by
  have hca {m : ℕ} : harmPertEntry α α β' l (realHarmCos l m) (realHarmCos l (m + 2)) = 0 := if hm :
    m + 2 ≤ l then by simp [harmPertEntry_cos_adj α α β' hm, cPertAdj]
    else by simp [harmPertEntry, realHarmCos_def, show l < m + 2 by omega]
  have hsa {m : ℕ} : harmPertEntry α α β' l (realHarmSin l m) (realHarmSin l (m + 2)) = 0 := if hm0
    : m = 0 then by simp [hm0, harmPertEntry, realHarmSin_def]
    else if hlt : l < m + 2 then by simp [harmPertEntry, realHarmSin_def, hlt]
    else by simp [harmPertEntry_sin_adj α α β' (l := l) (m := m) (by omega) (by omega), cPertAdj]
  exact ⟨if h12 : m₁ + 2 = m₂ then h12 ▸ hca
    else if h21 : m₂ + 2 = m₁ then h21 ▸ (harmPertEntry_symm α α β' l _ _).trans hca
    else (harmPertEntry_eq_zero_of_nonadj α α β' l hne h12 h21).1,
    if h12 : m₁ + 2 = m₂ then h12 ▸ hsa
    else if h21 : m₂ + 2 = m₁ then h21 ▸ (harmPertEntry_symm α α β' l _ _).trans hsa
    else (harmPertEntry_eq_zero_of_nonadj α α β' l hne h12 h21).2⟩

/-- Exact biaxial diagonal evaluation on `realHarmCos` and `realHarmSin`, matching `biaxialShift`.
-/
theorem harmPertEntry_biaxial_diag (α β' : ℝ) (l m : ℕ) :
    (m ≤ l → harmPertEntry α α β' l (realHarmCos l m) (realHarmCos l m) = -2 * α * (l : ℝ) * ((l :
      ℝ) + 1) + (α - β') * (2 * (l : ℝ) * ((l : ℝ) + 1) / ((2 * (l : ℝ) + 3) * (2 * (l : ℝ) - 1))) *
      (2 * (l : ℝ) ^ 2 - 2 * (m : ℝ) ^ 2 + 2 * (l : ℝ) - 1)) ∧ (1 ≤ m → m ≤ l → harmPertEntry α α β'
      l (realHarmSin l m) (realHarmSin l m) = -2 * α * (l : ℝ) * ((l : ℝ) + 1) + (α - β') * (2 * (l
      : ℝ) * ((l : ℝ) + 1) / ((2 * (l : ℝ) + 3) * (2 * (l : ℝ) - 1))) * (2 * (l : ℝ) ^ 2 - 2 * (m :
      ℝ) ^ 2 + 2 * (l : ℝ) - 1)) := by
  have hd {k : ℕ} (hl : 1 ≤ k) (hm : m ≤ k) :
      cPertDiag α α β' k (k - m) = -2 * α * (k : ℝ) * ((k : ℝ) + 1) + (α - β') * (2 * (k : ℝ) * ((k
        : ℝ) + 1) / ((2 * (k : ℝ) + 3) * (2 * (k : ℝ) - 1))) * (2 * (k : ℝ) ^ 2 - 2 * (m : ℝ) ^ 2 +
        2 * (k : ℝ) - 1) := by
    rw [cPertDiag, Nat.cast_sub hm]
    field_simp [two_mul_sub_one_ne_zero hl]
    ring
  exact ⟨fun hm ↦ if hl0 : l = 0 then by simp [hl0, show m = 0 by omega]
    else by
      rw [harmPertEntry_cos_diag α α β' (by omega) hm,
        show cPertAdj α α l (l - 1) = 0 by simp [cPertAdj], ite_self, sub_zero, hd (by omega) hm],
    fun hm1 hm ↦ by
      rw [harmPertEntry_sin_diag α α β' hm1 hm,
        show cPertAdj α α l (l - 1) = 0 by simp [cPertAdj], ite_self, add_zero,
        hd (le_trans hm1 hm) hm]⟩

/-- Exact triaxial even-cosine and even-sine diagonal evaluations, matching `triaxialEvenDiag`. -/
theorem harmPertEntry_triaxial_even_diag (α β γ : ℝ) (l p : ℕ) :
    (1 ≤ l → p ≤ l / 2 → harmPertEntry α β γ l (realHarmCos l (2 * p)) (realHarmCos l (2 * p)) = -(2
      * γ * (l : ℝ) * ((l : ℝ) + 1) + (α + β - 2 * γ) * (2 * (l : ℝ) * ((l : ℝ) + 1) / ((2 * (l : ℝ)
      - 1) * (2 * (l : ℝ) + 3))) * ((l : ℝ) ^ 2 + 4 * (p : ℝ) ^ 2 + (l : ℝ) - 1))) ∧ (1 ≤ p → p ≤ l
      / 2 → harmPertEntry α β γ l (realHarmSin l (2 * p)) (realHarmSin l (2 * p)) = -(2 * γ * (l :
      ℝ) * ((l : ℝ) + 1) + (α + β - 2 * γ) * (2 * (l : ℝ) * ((l : ℝ) + 1) / ((2 * (l : ℝ) - 1) * (2
      * (l : ℝ) + 3))) * ((l : ℝ) ^ 2 + 4 * (p : ℝ) ^ 2 + (l : ℝ) - 1))) := by
  have hev (hl : 1 ≤ l) (hp : 2 * p ≤ l) :
      cPertDiag α β γ l (l - 2 * p) = -(2 * γ * (l : ℝ) * ((l : ℝ) + 1) + (α + β - 2 * γ) * (2 * (l
        : ℝ) * ((l : ℝ) + 1) / ((2 * (l : ℝ) - 1) * (2 * (l : ℝ) + 3))) * ((l : ℝ) ^ 2 + 4 * (p : ℝ)
        ^ 2 + (l : ℝ) - 1)) := by
    rw [cPertDiag, Nat.cast_sub hp]
    push_cast
    field_simp [two_mul_sub_one_ne_zero hl]
    ring
  exact ⟨fun hl hp ↦ by
      rw [harmPertEntry_cos_diag α β γ hl (by omega), ite_eq_right (by omega), sub_zero,
        hev hl (by omega)],
    fun hp1 hp ↦ by
      rw [harmPertEntry_sin_diag α β γ (by omega) (by omega), ite_eq_right (by omega), add_zero,
        hev (by omega) (by omega)]⟩

private theorem cPertAdj_sub_eq (α β : ℝ) {l m : ℕ} (hm : m + 2 ≤ l) :
    cPertAdj α β l (l - (m + 2)) = -((β - α) * ((l : ℝ) * ((l : ℝ) + 1) / ((2 * (l : ℝ) + 3) * (2 *
      (l : ℝ) - 1))) * Real.sqrt (((l : ℝ) - (m : ℝ) - 1) * ((l : ℝ) - (m : ℝ)) * ((l : ℝ) + (m : ℝ)
      + 1) * ((l : ℝ) + (m : ℝ) + 2))) := by
  rw [cPertAdj, Nat.cast_sub hm, Nat.cast_add, Nat.cast_ofNat,
    show ((l : ℝ) - ((m : ℝ) + 2) + 1) * ((l : ℝ) - ((m : ℝ) + 2) + 2) * (2 * (l : ℝ) - ((l : ℝ) -
      ((m : ℝ) + 2))) * (2 * (l : ℝ) - 1 - ((l : ℝ) - ((m : ℝ) + 2))) = ((l : ℝ) - (m : ℝ) - 1) *
      ((l : ℝ) - (m : ℝ)) * ((l : ℝ) + (m : ℝ) + 1) * ((l : ℝ) + (m : ℝ) + 2) by ring]
  ring

/-- Exact triaxial even-cosine and even-sine adjacent off-diagonal evaluations. -/
theorem harmPertEntry_triaxial_even_offDiag (α β γ : ℝ) {l p : ℕ} (hp : p + 1 ≤ l / 2) :
    harmPertEntry α β γ l (realHarmCos l (2 * p)) (realHarmCos l (2 * (p + 1))) = (if p = 0 then
          -(Real.sqrt 2 * (β - α) * ((l : ℝ) * ((l : ℝ) + 1) / ((2 * (l : ℝ) + 3) * (2 * (l : ℝ) -
            1))) * Real.sqrt (((l : ℝ) - 1) * (l : ℝ) * ((l : ℝ) + 1) * ((l : ℝ) + 2)))
        else
          -((β - α) * ((l : ℝ) * ((l : ℝ) + 1) / ((2 * (l : ℝ) + 3) * (2 * (l : ℝ) - 1))) *
            Real.sqrt (((l : ℝ) - 2 * (p : ℝ) - 1) * ((l : ℝ) - 2 * (p : ℝ)) * ((l : ℝ) + 2 * (p :
            ℝ) + 1) * ((l : ℝ) + 2 * (p : ℝ) + 2)))) ∧ (1 ≤ p → harmPertEntry α β γ l (realHarmSin l
            (2 * p)) (realHarmSin l (2 * (p + 1))) = -((β - α) * ((l : ℝ) * ((l : ℝ) + 1) / ((2 * (l
            : ℝ) + 3) * (2 * (l : ℝ) - 1))) * Real.sqrt (((l : ℝ) - 2 * (p : ℝ) - 1) * ((l : ℝ) - 2
            * (p : ℝ)) * ((l : ℝ) + 2 * (p : ℝ) + 1) * ((l : ℝ) + 2 * (p : ℝ) + 2)))) := ⟨by
    rw [show 2 * (p + 1) = 2 * p + 2 by omega, harmPertEntry_cos_adj α β γ (by omega),
      cPertAdj_sub_eq α β (by omega)]
    rcases eq_or_ne p 0 with rfl | hz
    · simp only [mul_zero, ↓reduceIte, Nat.cast_zero, sub_zero, add_zero]
      ring
    · rw [ite_eq_right (by omega), ite_eq_right hz, one_mul, Nat.cast_mul, Nat.cast_ofNat],
   fun hp1 ↦ by
    rw [show 2 * (p + 1) = 2 * p + 2 by omega, harmPertEntry_sin_adj α β γ (by omega) (by omega),
      cPertAdj_sub_eq α β (by omega), Nat.cast_mul, Nat.cast_ofNat]⟩

private theorem cPertDiag_sub_adj_one (u v γ : ℝ) {l : ℕ} (hl : 1 ≤ l) :
    cPertDiag u v γ l (l - 1) - cPertAdj u v l (l - 1) = -((3 * u / 2 + v / 2 - 2 * γ) * (2 * (l :
      ℝ) ^ 2 * ((l : ℝ) + 1) ^ 2 / ((2 * (l : ℝ) - 1) * (2 * (l : ℝ) + 3))) + 2 * (l : ℝ) * ((l : ℝ)
      + 1) * γ) := by
  rw [cPertDiag, cPertAdj, Nat.cast_sub hl, Nat.cast_one,
    show ((l : ℝ) - 1 + 1) * ((l : ℝ) - 1 + 2) * (2 * (l : ℝ) - ((l : ℝ) - 1)) * (2 * (l : ℝ) - 1 -
      ((l : ℝ) - 1)) = ((l : ℝ) * ((l : ℝ) + 1)) ^ 2 by ring,
    Real.sqrt_sq (by positivity)]
  field_simp [two_mul_sub_one_ne_zero hl]
  ring

private theorem cPertDiag_odd_pos_eq (α β γ : ℝ) {l p : ℕ} (hp : 2 * p + 1 ≤ l) :
    cPertDiag α β γ l (l - (2 * p + 1)) = -((α + β) * (2 * (l : ℝ) * ((l : ℝ) + 1) / ((2 * (l : ℝ) +
      3) * (2 * (l : ℝ) - 1))) * ((l : ℝ) ^ 2 + 4 * (p : ℝ) ^ 2 + 4 * (p : ℝ) + (l : ℝ)) + 2 * γ *
      ((l : ℝ) * ((l : ℝ) + 1) / ((2 * (l : ℝ) - 1) * (2 * (l : ℝ) + 3))) * (2 * (l : ℝ) ^ 2 - 8 *
      (p : ℝ) ^ 2 - 8 * (p : ℝ) + 2 * (l : ℝ) - 3)) := by
  rw [cPertDiag, Nat.cast_sub hp]
  push_cast
  field_simp [two_mul_sub_one_ne_zero (by omega : 1 ≤ l)]
  ring

/-- Exact triaxial odd-cosine and odd-sine diagonal evaluations (`2 * p + 1 ≤ l`). -/
theorem harmPertEntry_triaxial_odd_diag (α β γ : ℝ) {l p : ℕ} (hp : 2 * p + 1 ≤ l) :
    harmPertEntry α β γ l (realHarmCos l (2 * p + 1)) (realHarmCos l (2 * p + 1)) = (if p = 0 then
          -((3 * α / 2 + β / 2 - 2 * γ) * (2 * (l : ℝ) ^ 2 * ((l : ℝ) + 1) ^ 2 / ((2 * (l : ℝ) - 1)
            * (2 * (l : ℝ) + 3))) + 2 * (l : ℝ) * ((l : ℝ) + 1) * γ)
        else
          -((α + β) * (2 * (l : ℝ) * ((l : ℝ) + 1) / ((2 * (l : ℝ) + 3) * (2 * (l : ℝ) - 1))) * ((l
            : ℝ) ^ 2 + 4 * (p : ℝ) ^ 2 + 4 * (p : ℝ) + (l : ℝ)) + 2 * γ * ((l : ℝ) * ((l : ℝ) + 1) /
            ((2 * (l : ℝ) - 1) * (2 * (l : ℝ) + 3))) * (2 * (l : ℝ) ^ 2 - 8 * (p : ℝ) ^ 2 - 8 * (p :
            ℝ) + 2 * (l : ℝ) - 3))) ∧ harmPertEntry α β γ l (realHarmSin l (2 * p + 1)) (realHarmSin
            l (2 * p + 1)) = if p = 0 then
          -((3 * β / 2 + α / 2 - 2 * γ) * (2 * (l : ℝ) ^ 2 * ((l : ℝ) + 1) ^ 2 / ((2 * (l : ℝ) - 1)
            * (2 * (l : ℝ) + 3))) + 2 * (l : ℝ) * ((l : ℝ) + 1) * γ)
        else
          -((α + β) * (2 * (l : ℝ) * ((l : ℝ) + 1) / ((2 * (l : ℝ) + 3) * (2 * (l : ℝ) - 1))) * ((l
            : ℝ) ^ 2 + 4 * (p : ℝ) ^ 2 + 4 * (p : ℝ) + (l : ℝ)) + 2 * γ * ((l : ℝ) * ((l : ℝ) + 1) /
            ((2 * (l : ℝ) - 1) * (2 * (l : ℝ) + 3))) * (2 * (l : ℝ) ^ 2 - 8 * (p : ℝ) ^ 2 - 8 * (p :
            ℝ) + 2 * (l : ℝ) - 3)) := by
  have hl : 1 ≤ l := by omega
  refine ⟨?_, ?_⟩
  · rw [harmPertEntry_cos_diag α β γ hl hp]
    exact if hz : p = 0 then by simpa [hz] using cPertDiag_sub_adj_one α β γ hl
      else by rw [ite_eq_right (by omega), ite_eq_right hz, sub_zero, cPertDiag_odd_pos_eq α β γ hp]
  · rw [harmPertEntry_sin_diag α β γ (by omega) hp]
    rcases eq_or_ne p 0 with rfl | hz
    · rw [mul_zero, zero_add, ite_eq_left rfl, ite_eq_left rfl, ← cPertDiag_sub_adj_one β α γ hl]
      simp only [cPertDiag, cPertAdj]
      ring
    · rw [ite_eq_right (by omega), ite_eq_right hz, add_zero, cPertDiag_odd_pos_eq α β γ hp]

/-- Exact triaxial odd-cosine and odd-sine adjacent off-diagonal evaluations (`2 * p + 3 ≤ l`). -/
theorem harmPertEntry_triaxial_odd_offDiag (α β γ : ℝ) {l p : ℕ} (hp : 2 * p + 3 ≤ l) :
    harmPertEntry α β γ l (realHarmCos l (2 * p + 1)) (realHarmCos l (2 * p + 3)) = -((β - α) * ((l
      : ℝ) * ((l : ℝ) + 1) / ((2 * (l : ℝ) + 3) * (2 * (l : ℝ) - 1))) * Real.sqrt (((l : ℝ) - 2 * (p
      : ℝ) - 2) * ((l : ℝ) - 2 * (p : ℝ) - 1) * ((l : ℝ) + 2 * (p : ℝ) + 2) * ((l : ℝ) + 2 * (p : ℝ)
      + 3))) ∧ harmPertEntry α β γ l (realHarmSin l (2 * p + 1)) (realHarmSin l (2 * p + 3)) = -((β
      - α) * ((l : ℝ) * ((l : ℝ) + 1) / ((2 * (l : ℝ) + 3) * (2 * (l : ℝ) - 1))) * Real.sqrt (((l :
      ℝ) - 2 * (p : ℝ) - 2) * ((l : ℝ) - 2 * (p : ℝ) - 1) * ((l : ℝ) + 2 * (p : ℝ) + 2) * ((l : ℝ) +
      2 * (p : ℝ) + 3))) := by
  have hrad :
      Real.sqrt (((l : ℝ) - (((2 * p + 1 : ℕ) : ℝ)) - 1) * ((l : ℝ) - ((2 * p + 1 : ℕ) : ℝ)) * ((l :
        ℝ) + ((2 * p + 1 : ℕ) : ℝ) + 1) * ((l : ℝ) + ((2 * p + 1 : ℕ) : ℝ) + 2)) = Real.sqrt (((l :
        ℝ) - 2 * (p : ℝ) - 2) * ((l : ℝ) - 2 * (p : ℝ) - 1) * ((l : ℝ) + 2 * (p : ℝ) + 2) * ((l : ℝ)
        + 2 * (p : ℝ) + 3)) := congrArg Real.sqrt (by
      push_cast
      ring)
  exact ⟨by
      rw [show 2 * p + 3 = (2 * p + 1) + 2 by omega, harmPertEntry_cos_adj α β γ hp,
        ite_eq_right (by omega), one_mul, cPertAdj_sub_eq α β hp, hrad],
    by
      rw [show 2 * p + 3 = (2 * p + 1) + 2 by omega, harmPertEntry_sin_adj α β γ (by omega) hp,
        cPertAdj_sub_eq α β hp, hrad]⟩

/-! ### 3. Closed Ground Producers and Concrete Witnesses -/

/-- Closed ground producer for `kelvinHarmPoly` (`l = 0, a = 0`). -/
def kelvinBase : MvPolynomial (Fin 3) ℝ := kelvinHarmPoly 0 0 harmCosBase

/-- Closed ground producer for `harmPertEntry` (`l = 0`). -/
def pertEntryBase : ℝ := harmPertEntry 1 1 1 0 harmCosBase harmCosBase

/-- Concrete evaluations of `kelvinBase` and `pertEntryBase`. -/
theorem ground_producers_kelvin_pert_eq : kelvinBase = X 0 ∧ pertEntryBase = 0 := ⟨by simp
  [kelvinBase, (ground_producers_ladder_norm_rot 0).2.1, kelvinHarmPoly],
   harmPertEntry_zero_realHarmCos 1 1 1⟩
end TauCeti.Manifold
