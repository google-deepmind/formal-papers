module

public import PaperLib.Geometry.Finsler.RandersSpray
public import PaperLib.Geometry.Finsler.ProjectiveFlatness

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Rigidity of Randers Metrics: Berwald, Landsberg, Douglas, and Projective Flatness

Rigidity and flatness characterizations for smooth Randers metrics
`F(x, y) = riemannianNorm (A x) y + ⟪b x, y⟫` on open subsets `U ⊆ EuclideanSpace ℝ (Fin n)`:
Berwald characterization via parallel `1`-form (`isBerwaldMetricOn_randersMetric_iff`), Douglas
characterization via closed `1`-form (`isDouglasMetricOn_randersMetric_iff`), Landsberg--Berwald
equivalence in dimension `n ≥ 2` (`isLandsbergMetricOn_randersMetric_iff`,
`isLandsbergMetricOn_iff_isBerwaldMetricOn_randersMetric`), global and local projective flatness
(`isProjectivelyFlatOn_randersMetric_iff`, `isLocallyProjectivelyFlatOn_randersMetric_iff`), and
a separating non-Berwald Douglas counterexample (`nonBerwald_douglas_randers_witness`).

## Main declarations

- **Berwald & Douglas**: `isBerwaldMetricOn_randersMetric_iff`,
  `isDouglasMetricOn_randersMetric_iff`.
- **Landsberg rigidity (`n ≥ 2`)**: `isLandsbergMetricOn_randersMetric_iff`,
  `isLandsbergMetricOn_iff_isBerwaldMetricOn_randersMetric`.
- **Projective flatness**: `isProjectivelyFlatOn_randersMetric_iff`,
  `isLocallyProjectivelyFlatOn_randersMetric_iff`.
- **Counterexample**: `nonBerwald_douglas_randers_witness`.

## References

* Ashok Kumar, Hemangi Madhusudan Shah, Bankteshwar Tiwari, *The Funk-Finsler Structure in the
  Constant Curvature Spaces*, arXiv:2502.16149 (2025) (source licensed under CC0 1.0).
-/

public section

open Filter Set Matrix
open scoped Topology ContDiff RealInnerProductSpace Matrix.Norms.Operator

namespace FinslerGeometry

section Helpers

variable {n : ℕ}

private abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)

private noncomputable abbrev basisVec (i : Fin n) : Euc n := EuclideanSpace.single i (1 : ℝ)

private lemma eq_sum_basisVec (v : Euc n) : v = ∑ i : Fin n, v i • basisVec i := by
  ext k; simp [basisVec, EuclideanSpace.single, Pi.single_apply]

private lemma inner_eq_dotProduct (u v : Euc n) : ⟪u, v⟫ = u.ofLp ⬝ᵥ v.ofLp := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]

private lemma matrix_symm_eq {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) : Aᵀ = A := by
  simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hA.isHermitian.eq

private lemma randersS_eq_zero_of_covDeriv {A : Euc n → Matrix (Fin n) (Fin n) ℝ}
    {b : Euc n → Euc n} {x : Euc n} (hcov : ∀ u v, covDerivOneForm A b x u v = 0)
    (u v : Euc n) : randersS A b x u v = 0 := by
  rw [randersS_apply, hcov u v, hcov v u, sub_self, mul_zero]

private lemma randersSSharp_eq_zero_of_randersS {A : Euc n → Matrix (Fin n) (Fin n) ℝ}
    {b : Euc n → Euc n} {x : Euc n} (hS : ∀ u v, randersS A b x u v = 0) (v : Euc n) :
    randersSSharp A b x v = 0 := by
  ext i; simp [randersSSharp_apply, hS]

private lemma randersSVec_eq_zero_of_randersS {A : Euc n → Matrix (Fin n) (Fin n) ℝ}
    {b : Euc n → Euc n} {x : Euc n} (hS : ∀ u v, randersS A b x u v = 0) :
    randersSVec A b x = 0 := by
  ext j; simp [randersSVec_apply, hS]

private lemma randersS_eq_zero_of_randersSSharp {A : Euc n → Matrix (Fin n) (Fin n) ℝ}
    {b : Euc n → Euc n} {x : Euc n} (hAx : (A x).PosDef)
    (hSharp : ∀ ξ ≠ 0, randersSSharp A b x ξ = 0) (u v : Euc n) :
    randersS A b x u v = 0 := by
  rw [← dotProduct_mulVec_randersSSharp hAx u v]
  by_cases hv : v = 0
  · subst hv; simp
  · rw [hSharp v hv, WithLp.ofLp_zero, mulVec_zero, dotProduct_zero]

end Helpers

/-! ### 1. Berwald and Douglas Characterizations of Randers Metrics -/

section BerwaldAndDouglas

variable {n : ℕ}

/-- **Berwald Characterization of Randers Metrics.** A smooth Randers metric
`F(x, y) = riemannianNorm (A x) y + ⟪b x, y⟫` on an open set `U` is a Berwald metric on `U` if
and only if `b` is parallel (`covDerivOneForm A b x = 0` for all `x ∈ U`). -/
theorem isBerwaldMetricOn_randersMetric_iff
    {A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) (hA_cd : ContDiffOn ℝ ∞ A U)
    (hb_cd : ContDiffOn ℝ ∞ b U) (hA_pd : ∀ x ∈ U, (A x).PosDef)
    (hb_lt : ∀ x ∈ U, covectorNormSq (A x) (b x) < 1) :
    IsBerwaldMetricOn (randersMetric A b) U ↔ ∀ x ∈ U, ∀ u v, covDerivOneForm A b x u v = 0 := by
  let F := randersMetric A b
  have hF := isSmoothFinslerMetricOn_randersMetric hA_cd hb_cd hA_pd hb_lt
  constructor
  · rintro ⟨Γ, hΓ⟩ x hx
    have hFx := hF.2 x hx
    have hAx := hA_pd x hx
    have hstep : ∀ ξ ≠ 0,
        randersE A b x ξ ξ = 0 ∧ randersSSharp A b x ξ = 0 := fun ξ hξ ↦ by
      have hG1 := sprayCoeff_randersMetric hU hA_cd hb_cd hA_pd hb_lt hx hξ
      have hG2 := sprayCoeff_randersMetric hU hA_cd hb_cd hA_pd hb_lt hx (neg_ne_zero.mpr hξ)
      have hGeq : sprayCoeff F x ξ = sprayCoeff F x (-ξ) := by
        rw [(hΓ x hx).2 ξ hξ, (hΓ x hx).2 (-ξ) (neg_ne_zero.mpr hξ)]
        simp only [map_neg, neg_apply, neg_neg]
      have hα_pos := riemannianNorm_pos hAx hξ
      have hF_pos1 := hFx.pos_of_ne_zero hξ
      have hF_pos2 := hFx.pos_of_ne_zero (neg_ne_zero.mpr hξ)
      let P1 := randersE A b x ξ ξ / (2 * F x ξ) - ⟪randersSVec A b x, ξ⟫
      let P2 := randersE A b x (-ξ) (-ξ) / (2 * F x (-ξ)) - ⟪randersSVec A b x, -ξ⟫
      have hGα_neg : sprayCoeff (fun z w ↦ riemannianNorm (A z) w) x (-ξ) =
          sprayCoeff (fun z w ↦ riemannianNorm (A z) w) x ξ := by
        rw [sprayCoeff_riemannianMetric hU hA_cd hA_pd hx (-ξ),
          sprayCoeff_riemannianMetric hU hA_cd hA_pd hx ξ]
        simp only [map_neg, neg_apply, neg_neg]
      have hSharp_neg : randersSSharp A b x (-ξ) = -randersSSharp A b x ξ := map_neg _ _
      have hdiff : (P1 + P2) • ξ + (2 * riemannianNorm (A x) ξ) • randersSSharp A b x ξ = 0 := by
        have hsub : sprayCoeff F x ξ - sprayCoeff F x (-ξ) = 0 := sub_eq_zero.mpr hGeq
        rw [hG1, hG2] at hsub
        dsimp only at hsub
        rw [hGα_neg, riemannianNorm_neg, hSharp_neg] at hsub
        rw [← hsub]; module
      have hdot : (P1 + P2) * (ξ.ofLp ⬝ᵥ (A x *ᵥ ξ.ofLp)) = 0 := by
        have h0 := congrArg (fun w : Euc n ↦ ξ.ofLp ⬝ᵥ (A x *ᵥ w.ofLp)) hdiff
        simp only [WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_zero, mulVec_add, mulVec_smul,
          mulVec_zero, dotProduct_add, dotProduct_smul, dotProduct_zero, smul_eq_mul,
          dotProduct_mulVec_randersSSharp hAx, randersS_self, mul_zero, add_zero] at h0
        exact h0
      have hq_pos : 0 < ξ.ofLp ⬝ᵥ (A x *ᵥ ξ.ofLp) := by
        simpa only [star_trivial] using hAx.dotProduct_mulVec_pos (hξ <| WithLp.ofLp_injective 2 ·)
      have hP12 : P1 + P2 = 0 := (mul_eq_zero.mp hdot).resolve_right hq_pos.ne'
      have hP_eq : P1 + P2 =
          randersE A b x ξ ξ * ((2 * F x ξ)⁻¹ + (2 * F x (-ξ))⁻¹) := by
        dsimp only [P1, P2]
        simp only [map_neg, neg_apply, neg_neg, inner_neg_right]; ring
      have hfac_pos : 0 < (2 * F x ξ)⁻¹ + (2 * F x (-ξ))⁻¹ := by positivity
      have hE0 : randersE A b x ξ ξ = 0 :=
        (mul_eq_zero.mp (hP_eq ▸ hP12)).resolve_right hfac_pos.ne'
      rw [hP12, zero_smul, zero_add] at hdiff
      have hSharp0 : randersSSharp A b x ξ = 0 :=
        (smul_eq_zero.mp hdiff).resolve_left (mul_ne_zero two_ne_zero hα_pos.ne')
      exact ⟨hE0, hSharp0⟩
    have hS0 : ∀ u v, randersS A b x u v = 0 :=
      randersS_eq_zero_of_randersSSharp hAx (fun ξ hξ ↦ (hstep ξ hξ).2)
    have hsv0 : randersSVec A b x = 0 := randersSVec_eq_zero_of_randersS hS0
    have hE_self : ∀ ξ : Euc n, randersE A b x ξ ξ = 0 := fun ξ ↦ by
      by_cases hξ : ξ = 0
      · subst hξ; simp
      · exact (hstep ξ hξ).1
    have hR0 : ∀ u v, randersR A b x u v = 0 := fun u v ↦ by
      have hpol : 2 * randersR A b x u v =
          randersR A b x (u + v) (u + v) - randersR A b x u u - randersR A b x v v := by
        simp only [map_add, add_apply, randersR_symm A b x v u]; ring
      have hRE : ∀ w : Euc n, randersR A b x w w = 0 := fun w ↦ by
        have hw := hE_self w; simpa [randersE_apply, hsv0] using hw
      rw [hRE, hRE, hRE] at hpol; linarith
    intro u v
    have h1 := hR0 u v; have h2 := hS0 u v
    rw [randersR_apply] at h1; rw [randersS_apply] at h2; linarith
  · intro hcov
    refine ⟨riemannianChristoffel A, fun x hx ↦ ⟨riemannianChristoffel_symm A x, fun y hy ↦ ?_⟩⟩
    have hS0 : ∀ u v, randersS A b x u v = 0 := randersS_eq_zero_of_covDeriv (hcov x hx)
    have hSharp0 : randersSSharp A b x y = 0 := randersSSharp_eq_zero_of_randersS hS0 y
    have hsv0 : randersSVec A b x = 0 := randersSVec_eq_zero_of_randersS hS0
    have hE0 : randersE A b x y y = 0 := by
      simp [randersE_apply, randersR_apply, hcov x hx y y, hsv0]
    rw [sprayCoeff_randersMetric hU hA_cd hb_cd hA_pd hb_lt hx hy,
      sprayCoeff_riemannianMetric hU hA_cd hA_pd hx y, hE0, hsv0, hSharp0]
    simp

/-- **Douglas Characterization of Randers Metrics.** A smooth Randers metric
`F(x, y) = riemannianNorm (A x) y + ⟪b x, y⟫` on an open set `U` is a Douglas metric on `U` if
and only if `b` is a closed `1`-form on `U` (`IsClosedOneFormOn b U`). -/
theorem isDouglasMetricOn_randersMetric_iff
    {A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) (hA_cd : ContDiffOn ℝ ∞ A U)
    (hb_cd : ContDiffOn ℝ ∞ b U) (hA_pd : ∀ x ∈ U, (A x).PosDef)
    (hb_lt : ∀ x ∈ U, covectorNormSq (A x) (b x) < 1) :
    IsDouglasMetricOn (randersMetric A b) U ↔ IsClosedOneFormOn b U := by
  let F := randersMetric A b
  let α : Euc n → Euc n → ℝ := fun z w ↦ riemannianNorm (A z) w
  constructor
  · intro hD
    rw [isClosedOneFormOn_iff_randersS_eq_zero A]
    intro x hx
    have hAx := hA_pd x hx
    refine randersS_eq_zero_of_randersSSharp hAx fun ξ hξ ↦ ?_
    have hα_pos := riemannianNorm_pos hAx hξ
    have hG1 := sprayCoeff_randersMetric hU hA_cd hb_cd hA_pd hb_lt hx hξ
    have hG2 := sprayCoeff_randersMetric hU hA_cd hb_cd hA_pd hb_lt hx (neg_ne_zero.mpr hξ)
    have hGα_neg : sprayCoeff α x (-ξ) = sprayCoeff α x ξ := by
      rw [sprayCoeff_riemannianMetric hU hA_cd hA_pd hx (-ξ),
        sprayCoeff_riemannianMetric hU hA_cd hA_pd hx ξ]
      simp only [map_neg, neg_apply, neg_neg]
    have hpair : ∀ i j : Fin n,
        randersSSharp A b x ξ i * ξ j - randersSSharp A b x ξ j * ξ i = 0 := fun i j ↦ by
      obtain ⟨c, hc⟩ := hD x hx i j
      have hc1 := hc ξ hξ
      have hc2 := hc (-ξ) (neg_ne_zero.mpr hξ)
      have hodd :
          (sprayCoeff F x ξ i * ξ j - sprayCoeff F x ξ j * ξ i) +
            (sprayCoeff F x (-ξ) i * (-ξ) j - sprayCoeff F x (-ξ) j * (-ξ) i) = 0 := by
        rw [hc1, hc2]
        simp only [PiLp.neg_apply, mul_neg, neg_mul, neg_neg]
        simp only [Finset.sum_neg_distrib, add_neg_cancel]
      rw [hG1, hG2] at hodd
      dsimp only at hodd
      have hSharp_neg : randersSSharp A b x (-ξ) = -randersSSharp A b x ξ := map_neg _ _
      rw [hGα_neg, riemannianNorm_neg, hSharp_neg] at hodd
      have hred : 2 * riemannianNorm (A x) ξ *
          (randersSSharp A b x ξ i * ξ j - randersSSharp A b x ξ j * ξ i) = 0 := by
        simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul] at hodd
        linear_combination hodd
      exact (mul_eq_zero.mp hred).resolve_left (mul_ne_zero two_ne_zero hα_pos.ne')
    ext j
    have hsum : ∑ i : Fin n, (A x *ᵥ ξ.ofLp) i *
        (randersSSharp A b x ξ i * ξ j - randersSSharp A b x ξ j * ξ i) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by rw [hpair i j, mul_zero]
    have hS0 : ∑ i : Fin n, (A x *ᵥ ξ.ofLp) i * randersSSharp A b x ξ i = 0 := by
      have hdot : (A x *ᵥ ξ.ofLp) ⬝ᵥ (randersSSharp A b x ξ).ofLp =
          ξ.ofLp ⬝ᵥ (A x *ᵥ (randersSSharp A b x ξ).ofLp) := by
        rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, matrix_symm_eq hAx,
          dotProduct_comm]
      change (A x *ᵥ ξ.ofLp) ⬝ᵥ (randersSSharp A b x ξ).ofLp = 0
      rw [hdot, dotProduct_mulVec_randersSSharp hAx, randersS_self]
    have hq_pos : 0 < ξ.ofLp ⬝ᵥ (A x *ᵥ ξ.ofLp) := by
      simpa only [star_trivial] using hAx.dotProduct_mulVec_pos (hξ <| WithLp.ofLp_injective 2 ·)
    have hq_eq : ∑ i : Fin n, (A x *ᵥ ξ.ofLp) i * ξ i = ξ.ofLp ⬝ᵥ (A x *ᵥ ξ.ofLp) := by
      rw [dotProduct_comm]; rfl
    have hprod : randersSSharp A b x ξ j * (ξ.ofLp ⬝ᵥ (A x *ᵥ ξ.ofLp)) = 0 := by
      simp only [mul_sub, Finset.sum_sub_distrib] at hsum
      have ht1 : ∑ i : Fin n, (A x *ᵥ ξ.ofLp) i * (randersSSharp A b x ξ i * ξ j) = 0 := by
        simp_rw [← mul_assoc, ← Finset.sum_mul, hS0, zero_mul]
      have ht2 : ∑ i : Fin n, (A x *ᵥ ξ.ofLp) i * (randersSSharp A b x ξ j * ξ i) =
          randersSSharp A b x ξ j * (ξ.ofLp ⬝ᵥ (A x *ᵥ ξ.ofLp)) := by
        simp_rw [mul_left_comm ((A x *ᵥ ξ.ofLp) _), ← Finset.mul_sum, hq_eq]
      linarith
    exact (mul_eq_zero.mp hprod).resolve_right hq_pos.ne'
  · intro hclosed
    have hDα := (isBerwaldMetricOn_riemannianMetric hU hA_cd hA_pd).isDouglasMetricOn
    rw [isClosedOneFormOn_iff_randersS_eq_zero A] at hclosed
    intro x hx i j
    obtain ⟨c, hc⟩ := hDα x hx i j
    refine ⟨c, fun ξ hξ ↦ ?_⟩
    have hSharp0 : randersSSharp A b x ξ = 0 := randersSSharp_eq_zero_of_randersS (hclosed x hx) ξ
    have hG := sprayCoeff_randersMetric hU hA_cd hb_cd hA_pd hb_lt hx hξ
    dsimp only at hG
    rw [hSharp0, smul_zero, add_zero] at hG
    rw [← hc ξ hξ, hG]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring

end BerwaldAndDouglas

/-! ### 2. Landsberg--Berwald Rigidity in Dimension `n ≥ 2` -/

section LandsbergRigidity

variable {n : ℕ}

private lemma continuousOn_covDerivOneForm
    {A : Euc n → Matrix (Fin n) (Fin n) ℝ} {b : Euc n → Euc n} {U : Set (Euc n)}
    (hU : IsOpen U) (hA_cd : ContDiffOn ℝ ∞ A U) (hb_cd : ContDiffOn ℝ ∞ b U)
    (hA_pd : ∀ x ∈ U, (A x).PosDef) (u v : Euc n) :
    ContinuousOn (fun z ↦ covDerivOneForm A b z u v) U := by
  have hDb : ContinuousOn (fun z ↦ fderiv ℝ b z v) U :=
    ((ContinuousLinearMap.apply ℝ (Euc n) v).continuous.comp_continuousOn
      (hb_cd.fderiv_of_isOpen hU (m := ∞) (by simp)).continuousOn)
  have hΓ : ContinuousOn (fun z ↦ riemannianChristoffel A z u v) U := by
    have h1 := (contDiffOn_riemannianChristoffel hU hA_cd hA_pd).continuousOn
    have h2 := (ContinuousLinearMap.apply ℝ (Euc n →L[ℝ] Euc n) u).continuous.comp_continuousOn h1
    exact (ContinuousLinearMap.apply ℝ (Euc n) v).continuous.comp_continuousOn h2
  have hdiff : ContinuousOn (fun z ↦ ⟪fderiv ℝ b z v, u⟫ -
      ⟪b z, riemannianChristoffel A z u v⟫) U :=
    (hDb.inner continuousOn_const).sub (hb_cd.continuousOn.inner hΓ)
  simpa only [covDerivOneForm_apply] using hdiff

private lemma deriv_sq_mul_eq_zero_of_third_deriv
    {φ φ₁ φ₂ h : ℝ → ℝ} {q₀ q₁ q₂ : ℝ}
    (hcd : ContDiff ℝ ∞ h)
    (hφ : ∀ t : ℝ, φ t = q₀ + q₁ * t + q₂ * t ^ 2 + t ^ 2 * h t)
    (hφ₁ : ∀ t : ℝ, HasDerivAt φ (φ₁ t) t)
    (hφ₂ : ∀ t : ℝ, HasDerivAt φ₁ (φ₂ t) t)
    (hφ₃ : HasDerivAt φ₂ 0 0) :
    deriv h 0 = 0 := by
  have hd_h : ∀ t : ℝ, HasDerivAt h (deriv h t) t := fun t ↦
    (hcd.differentiable (by simp) t).hasDerivAt
  have hd_h' : ContDiff ℝ (2 : ℕ) (deriv h) := (hcd.of_le (by simp)).iterate_deriv' 2 1
  have hd_h2 : ∀ t : ℝ, HasDerivAt (deriv h) (deriv (deriv h) t) t := fun t ↦
    (hd_h'.differentiable (by simp) t).hasDerivAt
  have hd_h'' : DifferentiableAt ℝ (deriv (deriv h)) 0 :=
    ((hcd.of_le (by simp)).iterate_deriv' 1 2).differentiable (by simp) 0
  let r₁ : ℝ → ℝ := fun t ↦ q₁ + 2 * q₂ * t + (2 * t * h t + t ^ 2 * deriv h t)
  let r₂ : ℝ → ℝ := fun t ↦ 2 * q₂ + (2 * h t + 4 * t * deriv h t + t ^ 2 * deriv (deriv h) t)
  have hr₁ : ∀ t : ℝ, HasDerivAt φ (r₁ t) t := fun t ↦ by
    have hq : HasDerivAt (fun s ↦ q₀ + q₁ * s + q₂ * s ^ 2) (q₁ + 2 * q₂ * t) t := by
      have h1 := ((hasDerivAt_const t q₀).add ((hasDerivAt_id t).const_mul q₁)).add
        (((hasDerivAt_pow 2 t)).const_mul q₂)
      refine h1.congr_deriv ?_; simp only [Nat.cast_ofNat]; ring
    have hs : HasDerivAt (fun s ↦ s ^ 2 * h s) (2 * t * h t + t ^ 2 * deriv h t) t := by
      refine ((hasDerivAt_pow 2 t).mul (hd_h t)).congr_deriv ?_; simp
    have hsum := hq.add hs
    change HasDerivAt (fun s ↦ q₀ + q₁ * s + q₂ * s ^ 2 + s ^ 2 * h s) _ t at hsum
    have heq : (fun s ↦ q₀ + q₁ * s + q₂ * s ^ 2 + s ^ 2 * h s) = φ := funext (fun s ↦ (hφ s).symm)
    rw [heq] at hsum
    exact hsum
  have hφ₁_eq : φ₁ = r₁ := funext fun t ↦ (hφ₁ t).unique (hr₁ t)
  have hr₂ : ∀ t : ℝ, HasDerivAt φ₁ (r₂ t) t := fun t ↦ by
    have hlin : HasDerivAt (fun s ↦ q₁ + 2 * q₂ * s) (2 * q₂) t := by
      have h1 := (hasDerivAt_const t q₁).add ((hasDerivAt_id t).const_mul (2 * q₂))
      refine h1.congr_deriv ?_; simp
    have ht1 : HasDerivAt (fun s ↦ 2 * s * h s) (2 * h t + 2 * t * deriv h t) t := by
      have h1 := ((hasDerivAt_id t).const_mul (2 : ℝ)).mul (hd_h t)
      refine h1.congr_deriv ?_; simp
    have ht2 : HasDerivAt (fun s ↦ s ^ 2 * deriv h s)
        (2 * t * deriv h t + t ^ 2 * deriv (deriv h) t) t := by
      refine ((hasDerivAt_pow 2 t).mul (hd_h2 t)).congr_deriv ?_; simp
    have hsum := hlin.add (ht1.add ht2)
    have hsum' : HasDerivAt r₁ (r₂ t) t := hsum.congr_deriv (by dsimp only [r₂]; ring)
    rwa [← hφ₁_eq] at hsum'
  have hφ₂_eq : φ₂ = r₂ := funext fun t ↦ (hφ₂ t).unique (hr₂ t)
  have hr₃ : HasDerivAt φ₂ (6 * deriv h 0) 0 := by
    have h1 : HasDerivAt (fun s ↦ 2 * h s) (2 * deriv h 0) 0 := (hd_h 0).const_mul 2
    have h2 : HasDerivAt (fun s ↦ 4 * s * deriv h s) (4 * deriv h 0) 0 := by
      have hm := ((hasDerivAt_id (0 : ℝ)).const_mul (4 : ℝ)).mul (hd_h2 0)
      refine hm.congr_deriv ?_; simp [id_eq]
    have h3 : HasDerivAt (fun s ↦ s ^ 2 * deriv (deriv h) s) 0 0 := by
      have hm := (hasDerivAt_pow 2 (0 : ℝ)).mul hd_h''.hasDerivAt
      refine hm.congr_deriv ?_; simp
    have hsum := (hasDerivAt_const (0 : ℝ) (2 * q₂)).add ((h1.add h2).add h3)
    have hsum' : HasDerivAt r₂ (6 * deriv h 0) 0 := hsum.congr_deriv (by ring)
    rwa [← hφ₂_eq] at hsum'
  have h0 := hr₃.unique hφ₃
  linarith

private lemma landsberg_orthonormal_eq
    {A : Euc n → Matrix (Fin n) (Fin n) ℝ} {b : Euc n → Euc n} {U : Set (Euc n)}
    (hU : IsOpen U) (hA_cd : ContDiffOn ℝ ∞ A U) (hb_cd : ContDiffOn ℝ ∞ b U)
    (hA_pd : ∀ x ∈ U, (A x).PosDef) (hb_lt : ∀ x ∈ U, covectorNormSq (A x) (b x) < 1)
    (hL : IsLandsbergMetricOn (randersMetric A b) U)
    {z : Euc n} (hz : z ∈ U) {y u : Euc n}
    (hyy : y.ofLp ⬝ᵥ (A z *ᵥ y.ofLp) = 1)
    (huu : u.ofLp ⬝ᵥ (A z *ᵥ u.ofLp) = 1)
    (hyu : y.ofLp ⬝ᵥ (A z *ᵥ u.ofLp) = 0) :
    2 * (randersS A b z y u + ⟪randersSVec A b z, u⟫) * (1 + ⟪b z, y⟫) ^ 2 -
      2 * randersE A b z y u * (1 + ⟪b z, y⟫) + randersE A b z y y * ⟪b z, u⟫ = 0 := by
  let F := randersMetric A b
  have hF := isSmoothFinslerMetricOn_randersMetric hA_cd hb_cd hA_pd hb_lt
  have hFz := hF.2 z hz
  have hAz := hA_pd z hz
  have hsymm := matrix_symm_eq hAz
  have huy : u.ofLp ⬝ᵥ (A z *ᵥ y.ofLp) = 0 := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hsymm, dotProduct_comm, hyu]
  let γ : ℝ → Euc n := fun t ↦ y + t • u
  have hγ_quad : ∀ t : ℝ, (γ t).ofLp ⬝ᵥ (A z *ᵥ (γ t).ofLp) = 1 + t ^ 2 := fun t ↦ by
    simp only [γ, WithLp.ofLp_add, WithLp.ofLp_smul, mulVec_add, mulVec_smul, dotProduct_add,
      add_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul, hyy, huu, hyu, huy]
    ring
  have hγ_ne : ∀ t : ℝ, γ t ≠ 0 := fun t h0 ↦ by
    have hq := hγ_quad t
    rw [h0, WithLp.ofLp_zero, mulVec_zero, dotProduct_zero] at hq
    nlinarith [sq_nonneg t]
  have hα_γ : ∀ t : ℝ, riemannianNorm (A z) (γ t) = Real.sqrt (1 + t ^ 2) := fun t ↦ by
    rw [riemannianNorm_apply, hγ_quad t]
  have hα_y : riemannianNorm (A z) y = 1 := by simpa [γ] using hα_γ 0
  have hF_γ : ∀ t : ℝ, F z (γ t) = Real.sqrt (1 + t ^ 2) + ⟪b z, y⟫ + t * ⟪b z, u⟫ := fun t ↦ by
    simp only [F, randersMetric_apply, randersNorm_apply, hα_γ t, γ, inner_add_right,
      real_inner_smul_right]; ring
  have hF_pos : ∀ t : ℝ, 0 < F z (γ t) := fun t ↦ hFz.pos_of_ne_zero (hγ_ne t)
  let Ly : Euc n →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun w ↦ y.ofLp ⬝ᵥ (A z *ᵥ w.ofLp) + ⟪b z, w⟫
      map_add' := fun w₁ w₂ ↦ by
        simp only [WithLp.ofLp_add, mulVec_add, dotProduct_add, inner_add_right]; ring
      map_smul' := fun r w ↦ by
        simp only [WithLp.ofLp_smul, mulVec_smul, dotProduct_smul, real_inner_smul_right,
          smul_eq_mul, RingHom.id_apply]; ring }
  have hLy_B0 : Ly (berwaldCurvature F z y u u u) = 0 := by
    have hy_ne : y ≠ 0 := by simpa [γ] using hγ_ne 0
    have hlands := hL z hz y hy_ne u u u
    rw [landsbergCurvature_apply, ← velDerivHalfSq_def,
      show velDerivHalfSq (randersMetric A b) z y =
        velDerivHalfSq (fun _ w ↦ randersNorm (A z) (b z) w) z y from rfl,
      velDerivHalfSq_randersNorm hAz (b z) z hy_ne] at hlands
    have hFy_pos : 0 < randersNorm (A z) (b z) y := hFz.pos_of_ne_zero hy_ne
    have hinner : ⟪WithLp.toLp 2 (A z *ᵥ y.ofLp), berwaldCurvature F z y u u u⟫ =
        y.ofLp ⬝ᵥ (A z *ᵥ (berwaldCurvature F z y u u u).ofLp) := by
      rw [inner_eq_dotProduct, WithLp.ofLp_toLp, dotProduct_mulVec, ← mulVec_transpose, hsymm,
        dotProduct_comm]
    dsimp only [F] at hinner
    simp only [smul_apply, add_apply, innerSL_apply_apply ℝ, smul_eq_mul, hα_y, inv_one, one_mul,
      hinner] at hlands
    have hmul0 : (-(1 / 2 : ℝ) * randersNorm (A z) (b z) y) *
        Ly (berwaldCurvature F z y u u u) = 0 := by
      dsimp only [F, Ly]; simpa only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
        AddHom.coe_mk, mul_assoc] using hlands
    exact (mul_eq_zero.mp hmul0).resolve_left (mul_ne_zero (by norm_num) hFy_pos.ne')
  have hγ_d : ∀ t : ℝ, HasDerivAt γ u t := fun t ↦ by
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const u).const_add y
  let φ : ℝ → ℝ := fun t ↦ Ly (sprayCoeff F z (γ t))
  let φ₁ : ℝ → ℝ := fun t ↦ Ly (nonlinearConn F z (γ t) u)
  let φ₂ : ℝ → ℝ := fun t ↦ Ly (berwaldConn F z (γ t) u u)
  have hφ₁ : ∀ t : ℝ, HasDerivAt φ (φ₁ t) t := fun t ↦ by
    have hg := ((hF.contDiffOn_sprayCoeff hU hz).contDiffAt
      (isOpen_compl_singleton.mem_nhds (hγ_ne t))).differentiableAt (by simp)
    exact ((Ly.hasFDerivAt.comp (γ t) hg.hasFDerivAt).comp_hasDerivAt t (hγ_d t))
  have hφ₂ : ∀ t : ℝ, HasDerivAt φ₁ (φ₂ t) t := fun t ↦ by
    have hg := ((hF.contDiffOn_nonlinearConn hU hz).contDiffAt
      (isOpen_compl_singleton.mem_nhds (hγ_ne t))).differentiableAt (by simp)
    have hcomp := (ContinuousLinearMap.apply ℝ (Euc n) u).hasFDerivAt.comp (γ t) hg.hasFDerivAt
    exact (Ly.hasFDerivAt.comp (γ t) hcomp).comp_hasDerivAt t (hγ_d t)
  have hφ₃ : HasDerivAt φ₂ 0 0 := by
    have hg := ((hF.contDiffOn_berwaldConn hU hz).contDiffAt
      (isOpen_compl_singleton.mem_nhds (hγ_ne 0))).differentiableAt (by simp)
    have hev1 := (ContinuousLinearMap.apply ℝ (Euc n →L[ℝ] Euc n) u).hasFDerivAt.comp (γ 0)
      hg.hasFDerivAt
    have hev2 := (ContinuousLinearMap.apply ℝ (Euc n) u).hasFDerivAt.comp (γ 0) hev1
    have hcd := (Ly.hasFDerivAt.comp (γ 0) hev2).comp_hasDerivAt (0 : ℝ) (hγ_d 0)
    have hLy_0 : Ly (fderiv ℝ (berwaldConn F z) (γ 0) u u u) = 0 := by
      simpa [γ, berwaldCurvature_def, F] using hLy_B0
    exact hcd.congr_deriv hLy_0
  let by0 := ⟪b z, y⟫
  let bu0 := ⟪b z, u⟫
  let sy0 := ⟪randersSVec A b z, y⟫
  let su0 := ⟪randersSVec A b z, u⟫
  let Syu := randersS A b z y u
  let Eyy := randersE A b z y y
  let Eyu := randersE A b z y u
  let Euu := randersE A b z u u
  let q₀ : ℝ := (1 / 2 : ℝ) * Ly (riemannianChristoffel A z y y) +
      Eyy / 2 - sy0 * (1 + by0) + sy0
  let q₁ : ℝ := Ly (riemannianChristoffel A z y u) +
      Eyu - sy0 * bu0 - su0 * (1 + by0) + (Syu + su0)
  let q₂ : ℝ := (1 / 2 : ℝ) * Ly (riemannianChristoffel A z u u) +
      Euu / 2 - su0 * bu0
  let r : ℝ → ℝ := fun t ↦ Real.sqrt (1 + t ^ 2)
  let D : ℝ → ℝ := fun t ↦ r t + by0 + t * bu0
  let E : ℝ → ℝ := fun t ↦ Eyy + 2 * t * Eyu + t ^ 2 * Euu
  let h : ℝ → ℝ := fun t ↦
      -E t / (2 * (r t + 1) * D t) + (sy0 + t * (Syu + su0)) / (r t + 1)
  have hr_pos : ∀ t : ℝ, 0 < r t := fun t ↦ Real.sqrt_pos.mpr (by positivity)
  have hr1_pos : ∀ t : ℝ, 0 < r t + 1 := fun t ↦ by linarith [hr_pos t]
  have hD_eq : ∀ t : ℝ, D t = F z (γ t) := fun t ↦ hF_γ t |>.symm
  have hD_pos : ∀ t : ℝ, 0 < D t := fun t ↦ hD_eq t ▸ hF_pos t
  have hr_cd : ContDiff ℝ ∞ r :=
    (contDiff_const.add (contDiff_id.pow 2)).sqrt fun t ↦ by positivity
  have hD_cd : ContDiff ℝ ∞ D :=
    (hr_cd.add contDiff_const).add (contDiff_id.mul contDiff_const)
  have hE_cd : ContDiff ℝ ∞ E :=
    (contDiff_const.add ((contDiff_const.mul contDiff_id).mul contDiff_const)).add
      ((contDiff_id.pow 2).mul contDiff_const)
  have hh_cd : ContDiff ℝ ∞ h := by
    have hden1 : ∀ t : ℝ, 2 * (r t + 1) * D t ≠ 0 := fun t ↦
      mul_ne_zero (mul_ne_zero two_ne_zero (hr1_pos t).ne') (hD_pos t).ne'
    have h1 := hE_cd.neg.div ((contDiff_const.mul (hr_cd.add contDiff_const)).mul hD_cd) hden1
    have h2 : ContDiff ℝ ∞ (fun t ↦ (sy0 + t * (Syu + su0)) / (r t + 1)) :=
      (contDiff_const.add (contDiff_id.mul contDiff_const)).div
        (hr_cd.add contDiff_const) fun t ↦ (hr1_pos t).ne'
    exact h1.add h2
  have hφ_eq : ∀ t : ℝ, φ t = q₀ + q₁ * t + q₂ * t ^ 2 + t ^ 2 * h t := fun t ↦ by
    have hsp := sprayCoeff_randersMetric hU hA_cd hb_cd hA_pd hb_lt hz (hγ_ne t)
    dsimp only [φ]
    rw [hsp, sprayCoeff_riemannianMetric hU hA_cd hA_pd hz (γ t)]
    simp only [map_add, map_smul, smul_eq_mul]
    have hΓ_exp : Ly (riemannianChristoffel A z (γ t) (γ t)) =
        Ly (riemannianChristoffel A z y y) +
          2 * t * Ly (riemannianChristoffel A z y u) +
          t ^ 2 * Ly (riemannianChristoffel A z u u) := by
      simp only [γ, map_add, map_smul, add_apply, smul_apply, smul_eq_mul,
        riemannianChristoffel_symm A z u y]
      ring
    have hLy_γ : Ly (γ t) = 1 + by0 + t * bu0 := by
      simp only [γ, Ly, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
        WithLp.ofLp_add, WithLp.ofLp_smul, mulVec_add, mulVec_smul, dotProduct_add,
        dotProduct_smul, smul_eq_mul, hyy, hyu, inner_add_right, real_inner_smul_right]
      dsimp only [by0, bu0]; ring
    have hLy_s : Ly (randersSSharp A b z (γ t)) = sy0 + t * (Syu + su0) := by
      have hLs : ∀ w : Euc n, Ly (randersSSharp A b z w) =
          randersS A b z y w + ⟪randersSVec A b z, w⟫ := fun w ↦ by
        simp only [Ly, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
          dotProduct_mulVec_randersSSharp hAz, inner_randersSVec_eq_inner_randersSSharp hAz]
      simp only [γ, map_add, map_smul, hLs, randersS_self, zero_add]
      dsimp only [sy0, Syu, su0]; ring
    have hE_exp : randersE A b z (γ t) (γ t) = E t := by
      simp only [γ, map_add, map_smul, add_apply, smul_apply, smul_eq_mul,
        randersE_symm A b z u y, E]
      dsimp only [Eyy, Eyu, Euu]; ring
    have hs_exp : ⟪randersSVec A b z, γ t⟫ = sy0 + t * su0 := by
      simp only [γ, inner_add_right, real_inner_smul_right]; rfl
    have hrt_sq : r t ^ 2 = 1 + t ^ 2 := Real.sq_sqrt (by positivity)
    have hF_exp : randersMetric A b z (γ t) = D t := (hD_eq t).symm
    have hα_exp : riemannianNorm (A z) (γ t) = r t := hα_γ t
    rw [hΓ_exp, hLy_γ, hLy_s, hE_exp, hs_exp, hF_exp, hα_exp]
    dsimp only [q₀, q₁, q₂, h, E]
    have hDne : D t ≠ 0 := (hD_pos t).ne'
    have hr1ne : r t + 1 ≠ 0 := (hr1_pos t).ne'
    have hpart1 : (Eyy + 2 * t * Eyu + t ^ 2 * Euu) / (2 * D t) * (1 + by0 + t * bu0) =
        (Eyy / 2 + Eyu * t + Euu / 2 * t ^ 2) +
          t ^ 2 * (-(Eyy + 2 * t * Eyu + t ^ 2 * Euu) / (2 * (r t + 1) * D t)) := by
      have hrel : 1 + by0 + t * bu0 = D t - (r t - 1) := by dsimp only [D]; ring
      rw [hrel]; field_simp [hDne, hr1ne]
      calc (Eyy + 2 * t * Eyu + t ^ 2 * Euu) * (D t - (r t - 1)) * (r t + 1)
          = (Eyy + 2 * t * Eyu + t ^ 2 * Euu) * (D t * (r t + 1) - (r t ^ 2 - 1)) := by ring
        _ = (Eyy + 2 * t * Eyu + t ^ 2 * Euu) * (D t * (r t + 1) + -t ^ 2) := by
          rw [hrt_sq]; ring
    have hpart2 : r t * (sy0 + t * (Syu + su0)) =
        (sy0 + t * (Syu + su0)) + t ^ 2 * ((sy0 + t * (Syu + su0)) / (r t + 1)) := by
      field_simp [hr1ne]
      calc r t * (sy0 + t * (Syu + su0)) * (r t + 1)
          = (sy0 + t * (Syu + su0)) * (r t ^ 2 + r t) := by ring
        _ = (sy0 + t * (Syu + su0)) * (r t + 1 + t ^ 2) := by rw [hrt_sq]; ring
    rw [show (Eyy + 2 * t * Eyu + t ^ 2 * Euu) / (2 * D t) - (sy0 + t * su0) =
        (Eyy + 2 * t * Eyu + t ^ 2 * Euu) / (2 * D t) + -(sy0 + t * su0) from sub_eq_add_neg _ _,
      add_mul, hpart1, hpart2]
    ring
  have hdh0 := deriv_sq_mul_eq_zero_of_third_deriv hh_cd hφ_eq hφ₁ hφ₂ hφ₃
  have hr0 : r 0 = 1 := by simp [r]
  have hr_d0 : HasDerivAt r 0 0 := by
    have h1 : HasDerivAt (fun t : ℝ ↦ 1 + t ^ 2) 0 0 :=
      ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).add (hasDerivAt_pow 2 (0 : ℝ))).congr_deriv
        (by norm_num)
    simpa [r] using (h1.sqrt (by norm_num)).congr_deriv (by ring)
  have hD_d0 : HasDerivAt D bu0 0 := by
    have h1 := (hr_d0.add_const by0).add ((hasDerivAt_id (0 : ℝ)).mul_const bu0)
    exact h1.congr_deriv (by simp)
  have hE_d0 : HasDerivAt E (2 * Eyu) 0 := by
    have h1 := ((hasDerivAt_const (0 : ℝ) Eyy).add
      (((hasDerivAt_id (0 : ℝ)).const_mul 2).mul_const Eyu)).add
      ((hasDerivAt_pow 2 (0 : ℝ)).mul_const Euu)
    exact h1.congr_deriv (by simp)
  let g : ℝ → ℝ := fun t ↦ 2 * (r t + 1) * D t
  have hg0 : g 0 = 4 * (1 + by0) := by dsimp only [g, D]; rw [hr0]; ring
  have hg_d0 : HasDerivAt g (4 * bu0) 0 := by
    refine (((hr_d0.add_const 1).const_mul (2 : ℝ)).mul hD_d0).congr_deriv ?_
    dsimp only [D]; rw [hr0]; ring
  have hg0_ne : g 0 ≠ 0 := by rw [hg0]; linarith [show D 0 = 1 + by0 by simp [D, hr0], hD_pos 0]
  have hh_d0 : HasDerivAt h
      ((-2 * Eyu * (4 * (1 + by0)) - (-Eyy) * (4 * bu0)) / (4 * (1 + by0)) ^ 2 +
        (Syu + su0) / 2) 0 := by
    have hq1 : HasDerivAt (fun t ↦ -E t / g t)
        ((-2 * Eyu * (4 * (1 + by0)) - (-Eyy) * (4 * bu0)) / (4 * (1 + by0)) ^ 2) 0 := by
      refine (hE_d0.neg.div hg_d0 hg0_ne).congr_deriv ?_
      simp [hg0, E]
    have hq2 : HasDerivAt (fun t ↦ (sy0 + t * (Syu + su0)) / (r t + 1))
        ((Syu + su0) / 2) 0 := by
      refine (((hasDerivAt_const (0 : ℝ) sy0).add
        ((hasDerivAt_id (0 : ℝ)).mul_const (Syu + su0))).div
        (hr_d0.add_const 1) (by simp [hr0])).congr_deriv ?_
      simp [hr0]; ring
    exact hq1.add hq2
  have hh_val : (-2 * Eyu * (4 * (1 + by0)) - (-Eyy) * (4 * bu0)) / (4 * (1 + by0)) ^ 2 +
      (Syu + su0) / 2 = 0 := (hdh0 ▸ hh_d0.deriv).symm
  have h1by : 1 + by0 ≠ 0 := by
    have := hD_pos 0; simp only [D, hr0, zero_mul, add_zero] at this; exact this.ne'
  field_simp [h1by] at hh_val
  linarith

private lemma landsberg_point_zero
    {A : Euc n → Matrix (Fin n) (Fin n) ℝ} {b : Euc n → Euc n} {U : Set (Euc n)}
    (hn : 2 ≤ n) (hU : IsOpen U) (hA_cd : ContDiffOn ℝ ∞ A U) (hb_cd : ContDiffOn ℝ ∞ b U)
    (hA_pd : ∀ x ∈ U, (A x).PosDef) (hb_lt : ∀ x ∈ U, covectorNormSq (A x) (b x) < 1)
    (hL : IsLandsbergMetricOn (randersMetric A b) U)
    {z : Euc n} (hz : z ∈ U) (hbz : b z ≠ 0) :
    ∀ u w : Euc n, covDerivOneForm A b z u w = 0 := by
  have hAz := hA_pd z hz
  obtain ⟨P, hPne, _, hPTP, hPb, _⟩ :=
    exists_alphaBeta_std_reduction (by omega : 1 ≤ n) hAz (b z)
  let β := Real.sqrt (covectorNormSq (A z) (b z))
  have hβ_pos : 0 < β := Real.sqrt_pos.mpr (covectorNormSq_pos hAz hbz)
  have hβ_lt : β < 1 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (covectorNormSq_nonneg hAz (b z)) (hb_lt z hz)
  have hPu : IsUnit P.det := isUnit_iff_ne_zero.mpr hPne
  let v : Fin n → Euc n := fun k ↦ WithLp.toLp 2 (P⁻¹ *ᵥ (basisVec k).ofLp)
  have hPv : ∀ k : Fin n, P *ᵥ (v k).ofLp = (basisVec k).ofLp := fun k ↦ by
    simp only [v, mulVec_mulVec, Matrix.mul_nonsing_inv P hPu, one_mulVec]
  have hvo : ∀ j k : Fin n, (v j).ofLp ⬝ᵥ (A z *ᵥ (v k).ofLp) = if j = k then 1 else 0 :=
    fun j k ↦ by
      rw [← hPTP, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, hPv j, hPv k,
        ← inner_eq_dotProduct, basisVec, basisVec]
      simp [EuclideanSpace.inner_single_left, EuclideanSpace.single]
  have hvo_self : ∀ k : Fin n, (v k).ofLp ⬝ᵥ (A z *ᵥ (v k).ofLp) = 1 := fun k ↦ by
    simp [hvo k k]
  have hvo_ne : ∀ {j k : Fin n}, j ≠ k → (v j).ofLp ⬝ᵥ (A z *ᵥ (v k).ofLp) = 0 := fun hjk ↦ by
    simp [hvo, hjk]
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have h01 : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  have hbv : ∀ k : Fin n, ⟪b z, v k⟫ = if k = i₀ then β else 0 := fun k ↦ by
    rw [inner_eq_dotProduct, ← hPb, ← vecMul_transpose, transpose_transpose, ← dotProduct_mulVec,
      hPv k, ← inner_eq_dotProduct]
    change ⟪EuclideanSpace.single i₀ β, basisVec k⟫ = if k = i₀ then β else 0
    simp [basisVec, EuclideanSpace.inner_single_right, EuclideanSpace.single]
  have hs_rel : ∀ k : Fin n, ⟪randersSVec A b z, v k⟫ = β * randersS A b z (v i₀) (v k) := by
    have hinv_b : WithLp.toLp 2 ((A z)⁻¹ *ᵥ (b z).ofLp) = β • v i₀ := by
      have hAz_eq : A z *ᵥ (β • v i₀).ofLp = (b z).ofLp := by
        rw [← hPTP, ← mulVec_mulVec, WithLp.ofLp_smul, mulVec_smul, hPv i₀, ← hPb]
        congr 1; ext m; dsimp only [i₀, β]
        simp [basisVec, EuclideanSpace.single, Pi.single_apply]
      have hAz_u : IsUnit (A z).det := (Matrix.isUnit_iff_isUnit_det _).mp hAz.isUnit
      have h1 := congrArg ((A z)⁻¹ *ᵥ ·) hAz_eq
      rw [mulVec_mulVec, Matrix.nonsing_inv_mul _ hAz_u, one_mulVec] at h1
      exact WithLp.ofLp_injective 2 (by rw [WithLp.ofLp_toLp, ← h1])
    intro k
    have hs1 : ⟪randersSVec A b z, v k⟫ =
        randersS A b z (WithLp.toLp 2 ((A z)⁻¹ *ᵥ (b z).ofLp)) (v k) := by
      conv_rhs => rw [eq_sum_basisVec (v k)]
      simp only [map_sum, map_smul, smul_eq_mul, inner_eq_dotProduct, dotProduct, randersSVec_apply]
      exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    rw [hs1, hinv_b, map_smul, smul_apply, smul_eq_mul]
  have hs0 : ⟪randersSVec A b z, v i₀⟫ = 0 := by rw [hs_rel i₀, randersS_self, mul_zero]
  have hL_pair : ∀ {y u : Euc n},
      y.ofLp ⬝ᵥ (A z *ᵥ y.ofLp) = 1 → u.ofLp ⬝ᵥ (A z *ᵥ u.ofLp) = 1 →
      y.ofLp ⬝ᵥ (A z *ᵥ u.ofLp) = 0 →
      2 * (randersS A b z y u + ⟪randersSVec A b z, u⟫) * (1 + ⟪b z, y⟫) ^ 2 -
        2 * randersE A b z y u * (1 + ⟪b z, y⟫) + randersE A b z y y * ⟪b z, u⟫ = 0 :=
    fun hyy huu hyu ↦ landsberg_orthonormal_eq hU hA_cd hb_cd hA_pd hb_lt hL hz hyy huu hyu
  have hS0k_E0k : ∀ k : Fin n, k ≠ i₀ →
      randersS A b z (v i₀) (v k) = 0 ∧ randersE A b z (v i₀) (v k) = 0 := fun k hk ↦ by
    have h1 := hL_pair (hvo_self i₀) (hvo_self k) (hvo_ne hk.symm)
    have hneg_v0 : (-v i₀).ofLp ⬝ᵥ (A z *ᵥ (-v i₀).ofLp) = 1 := by
      simp [WithLp.ofLp_neg, mulVec_neg, hvo_self i₀]
    have hneg_v0k : (-v i₀).ofLp ⬝ᵥ (A z *ᵥ (v k).ofLp) = 0 := by
      simp [WithLp.ofLp_neg, hvo_ne hk.symm]
    have h2 := hL_pair hneg_v0 (hvo_self k) hneg_v0k
    simp only [hbv i₀, ↓reduceIte, hbv k, hk, hs_rel k, inner_neg_right, map_neg, neg_apply,
      neg_neg, mul_zero, add_zero] at h1 h2
    have h1' : randersE A b z (v i₀) (v k) =
        (1 + β) ^ 2 * randersS A b z (v i₀) (v k) := by
      have hp : 1 + β ≠ 0 := by linarith
      nlinarith
    have h2' : randersE A b z (v i₀) (v k) =
        (1 - β) ^ 2 * randersS A b z (v i₀) (v k) := by
      have hm : 1 - β ≠ 0 := by linarith
      nlinarith
    have h4 : 4 * β * randersS A b z (v i₀) (v k) = 0 := by linarith
    have hS0 : randersS A b z (v i₀) (v k) = 0 :=
      (mul_eq_zero.mp h4).resolve_left (mul_ne_zero (by norm_num) hβ_pos.ne')
    exact ⟨hS0, by rw [h1', hS0, mul_zero]⟩
  have hS0_all : ∀ k : Fin n, randersS A b z (v i₀) (v k) = 0 := fun k ↦ by
    by_cases hk : k = i₀
    · subst hk; exact randersS_self A b z (v i₀)
    · exact (hS0k_E0k k hk).1
  have hsv_vk : ∀ k : Fin n, ⟪randersSVec A b z, v k⟫ = 0 := fun k ↦ by
    rw [hs_rel k, hS0_all k, mul_zero]
  have hEkk : ∀ k : Fin n, k ≠ i₀ → randersE A b z (v k) (v k) = 0 := fun k hk ↦ by
    have h1 := hL_pair (hvo_self k) (hvo_self i₀) (hvo_ne hk)
    have hSk0 : randersS A b z (v k) (v i₀) = 0 := by
      rw [randersS_skew, hS0_all k, neg_zero]
    have hEk0 : randersE A b z (v k) (v i₀) = 0 := by
      rw [randersE_symm, (hS0k_E0k k hk).2]
    simp only [hbv k, hk, ↓reduceIte, hbv i₀, hSk0, hs0, hEk0, add_zero, mul_zero,
      zero_mul, sub_zero, zero_add] at h1
    exact (mul_eq_zero.mp h1).resolve_right hβ_pos.ne'
  have hSjk_Ejk : ∀ j k : Fin n, j ≠ i₀ → k ≠ i₀ → j ≠ k →
      randersS A b z (v j) (v k) = 0 ∧ randersE A b z (v j) (v k) = 0 := fun j k hj hk hjk ↦ by
    have h1 := hL_pair (hvo_self j) (hvo_self k) (hvo_ne hjk)
    simp only [hbv j, hj, hbv k, hk, ↓reduceIte, hsv_vk k, add_zero, mul_zero] at h1
    have hSE : randersS A b z (v j) (v k) = randersE A b z (v j) (v k) := by linarith
    let s2 := Real.sqrt 2
    have hs2_pos : 0 < s2 := Real.sqrt_pos.mpr (by norm_num)
    have hs2_sq : s2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    let y' : Euc n := s2⁻¹ • (v i₀ + v j)
    have hy'y' : y'.ofLp ⬝ᵥ (A z *ᵥ y'.ofLp) = 1 := by
      simp only [y', WithLp.ofLp_smul, WithLp.ofLp_add, mulVec_smul, mulVec_add, dotProduct_smul,
        smul_dotProduct, dotProduct_add, add_dotProduct, smul_eq_mul, hvo i₀ i₀, hvo j j,
        hvo i₀ j, hvo j i₀, hj.symm, hj, ↓reduceIte]
      field_simp [hs2_pos.ne']; rw [hs2_sq]; ring
    have hy'k : y'.ofLp ⬝ᵥ (A z *ᵥ (v k).ofLp) = 0 := by
      simp only [y', WithLp.ofLp_smul, WithLp.ofLp_add, smul_dotProduct, add_dotProduct,
        smul_eq_mul, hvo i₀ k, hvo j k, hk.symm, hjk, ↓reduceIte, add_zero, mul_zero]
    have h2 := hL_pair hy'y' (hvo_self k) hy'k
    have hby' : ⟪b z, y'⟫ = s2⁻¹ * β := by
      simp only [y', real_inner_smul_right, inner_add_right, hbv i₀, hbv j, hj, ↓reduceIte,
        add_zero]
    have hSy'k : randersS A b z y' (v k) = s2⁻¹ * randersS A b z (v j) (v k) := by
      simp only [y', map_smul, map_add, smul_apply, add_apply, smul_eq_mul,
        hS0_all k, zero_add]
    have hEy'k : randersE A b z y' (v k) = s2⁻¹ * randersE A b z (v j) (v k) := by
      simp only [y', map_smul, map_add, smul_apply, add_apply, smul_eq_mul,
        (hS0k_E0k k hk).2, zero_add]
    simp only [hby', hbv k, hk, ↓reduceIte, hsv_vk k, hSy'k, hEy'k, add_zero, mul_zero] at h2
    have hc_pos : 0 < 1 + s2⁻¹ * β := by positivity
    have hmul : 2 * s2⁻¹ * (1 + s2⁻¹ * β) * (s2⁻¹ * β) * randersS A b z (v j) (v k) = 0 := by
      rw [← hSE] at h2; linear_combination h2
    have hS0 : randersS A b z (v j) (v k) = 0 := by
      refine (mul_eq_zero.mp hmul).resolve_left ?_
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero (inv_ne_zero hs2_pos.ne'))
        hc_pos.ne') (mul_ne_zero (inv_ne_zero hs2_pos.ne') hβ_pos.ne')
    exact ⟨hS0, by rw [← hSE, hS0]⟩
  have hE00 : randersE A b z (v i₀) (v i₀) = 0 := by
    let s2 := Real.sqrt 2
    have hs2_pos : 0 < s2 := Real.sqrt_pos.mpr (by norm_num)
    have hs2_sq : s2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    let y' : Euc n := s2⁻¹ • (v i₀ + v i₁)
    let u' : Euc n := s2⁻¹ • (v i₀ - v i₁)
    have hy'y' : y'.ofLp ⬝ᵥ (A z *ᵥ y'.ofLp) = 1 := by
      simp only [y', WithLp.ofLp_smul, WithLp.ofLp_add, mulVec_smul, mulVec_add, dotProduct_smul,
        smul_dotProduct, dotProduct_add, add_dotProduct, smul_eq_mul, hvo i₀ i₀, hvo i₁ i₁,
        hvo i₀ i₁, hvo i₁ i₀, h01, h01.symm, ↓reduceIte]
      field_simp [hs2_pos.ne']; rw [hs2_sq]; ring
    have hu'u' : u'.ofLp ⬝ᵥ (A z *ᵥ u'.ofLp) = 1 := by
      simp only [u', WithLp.ofLp_smul, WithLp.ofLp_sub, mulVec_smul, mulVec_sub, dotProduct_smul,
        smul_dotProduct, dotProduct_sub, sub_dotProduct, smul_eq_mul, hvo i₀ i₀, hvo i₁ i₁,
        hvo i₀ i₁, hvo i₁ i₀, h01, h01.symm, ↓reduceIte]
      field_simp [hs2_pos.ne']; rw [hs2_sq]; ring
    have hy'u' : y'.ofLp ⬝ᵥ (A z *ᵥ u'.ofLp) = 0 := by
      simp only [y', u', WithLp.ofLp_smul, WithLp.ofLp_add, WithLp.ofLp_sub, mulVec_smul,
        mulVec_sub, dotProduct_smul, smul_dotProduct, dotProduct_sub, add_dotProduct,
        smul_eq_mul, hvo i₀ i₀, hvo i₁ i₁, hvo i₀ i₁, hvo i₁ i₀, h01, h01.symm, ↓reduceIte]
      ring
    have h2 := hL_pair hy'y' hu'u' hy'u'
    have hby' : ⟪b z, y'⟫ = s2⁻¹ * β := by
      simp only [y', real_inner_smul_right, inner_add_right, hbv i₀, hbv i₁, h01.symm,
        ↓reduceIte, add_zero]
    have hbu' : ⟪b z, u'⟫ = s2⁻¹ * β := by
      simp only [u', real_inner_smul_right, inner_sub_right, hbv i₀, hbv i₁, h01.symm,
        ↓reduceIte, sub_zero]
    have hsu' : ⟪randersSVec A b z, u'⟫ = 0 := by
      simp only [u', real_inner_smul_right, inner_sub_right, hsv_vk i₀, hsv_vk i₁, sub_zero,
        mul_zero]
    have hSy'u' : randersS A b z y' u' = 0 := by
      simp only [y', u', map_smul, map_add, map_sub, smul_apply, add_apply,
        smul_eq_mul, randersS_self, hS0_all i₁,
        show randersS A b z (v i₁) (v i₀) = 0 from by rw [randersS_skew, hS0_all i₁, neg_zero]]
      ring
    have hE01 : randersE A b z (v i₀) (v i₁) = 0 := (hS0k_E0k i₁ h01.symm).2
    have hE10 : randersE A b z (v i₁) (v i₀) = 0 := by rw [randersE_symm, hE01]
    have hE11 : randersE A b z (v i₁) (v i₁) = 0 := hEkk i₁ h01.symm
    have hEy'u' : randersE A b z y' u' = (s2⁻¹ * s2⁻¹) * randersE A b z (v i₀) (v i₀) := by
      simp only [y', u', map_smul, map_add, map_sub, smul_apply, add_apply,
        smul_eq_mul, hE01, hE10, hE11]; ring
    have hEy'y' : randersE A b z y' y' = (s2⁻¹ * s2⁻¹) * randersE A b z (v i₀) (v i₀) := by
      simp only [y', map_smul, map_add, smul_apply, add_apply, smul_eq_mul, hE01, hE10, hE11]
      ring
    rw [hby', hbu', hsu', hSy'u', hEy'u', hEy'y'] at h2
    have hmul : s2⁻¹ ^ 2 * (2 + s2⁻¹ * β) * randersE A b z (v i₀) (v i₀) = 0 := by
      linear_combination -h2
    have hpos : 0 < s2⁻¹ ^ 2 * (2 + s2⁻¹ * β) := by positivity
    exact (mul_eq_zero.mp hmul).resolve_left hpos.ne'
  have hS_vk : ∀ j k : Fin n, randersS A b z (v j) (v k) = 0 := fun j k ↦ by
    by_cases hj : j = i₀
    · subst hj; exact hS0_all k
    · by_cases hk : k = i₀
      · subst hk; rw [randersS_skew, hS0_all j, neg_zero]
      · by_cases hjk : j = k
        · subst hjk; exact randersS_self A b z (v j)
        · exact (hSjk_Ejk j k hj hk hjk).1
  have hE_vk : ∀ j k : Fin n, randersE A b z (v j) (v k) = 0 := fun j k ↦ by
    by_cases hj : j = i₀
    · subst hj
      by_cases hk : k = i₀
      · subst hk; exact hE00
      · exact (hS0k_E0k k hk).2
    · by_cases hk : k = i₀
      · subst hk; rw [randersE_symm]; exact (hS0k_E0k j hj).2
      · by_cases hjk : j = k
        · subst hjk; exact hEkk j hj
        · exact (hSjk_Ejk j k hj hk hjk).2
  have hv_span : ∀ w : Euc n, w = ∑ k : Fin n, (P *ᵥ w.ofLp) k • v k := fun w ↦ by
    refine WithLp.ofLp_injective 2 ?_
    have hP : P *ᵥ (∑ k : Fin n, (P *ᵥ w.ofLp) k • v k).ofLp = P *ᵥ w.ofLp := by
      simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, mulVec_sum, mulVec_smul, hPv]
      ext i
      simp [Finset.sum_apply, basisVec, EuclideanSpace.single, Pi.single_apply]
    have h1 := congrArg (P⁻¹ *ᵥ ·) hP
    simpa only [mulVec_mulVec, Matrix.nonsing_inv_mul P hPu, one_mulVec] using h1.symm
  have hS_all : ∀ u w : Euc n, randersS A b z u w = 0 := fun u w ↦ by
    rw [hv_span u, hv_span w]
    simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, hS_vk, mul_zero,
      Finset.sum_const_zero]
  have hsv_all : randersSVec A b z = 0 := randersSVec_eq_zero_of_randersS hS_all
  have hE_all : ∀ u w : Euc n, randersE A b z u w = 0 := fun u w ↦ by
    rw [hv_span u, hv_span w]
    simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, hE_vk, mul_zero,
      Finset.sum_const_zero]
  intro u w
  have h1 := hE_all u w
  have h2 := hS_all u w
  simp only [randersE_apply, randersR_apply, hsv_all, inner_zero_left, mul_zero, add_zero] at h1
  rw [randersS_apply] at h2
  linarith

/-- **Landsberg Characterization of Randers Metrics (`n ≥ 2`).** A smooth Randers metric
`F(x, y) = riemannianNorm (A x) y + ⟪b x, y⟫` on an open set `U ⊆ EuclideanSpace ℝ (Fin n)` with
`2 ≤ n` is a Landsberg metric on `U` if and only if `b` is parallel (`covDerivOneForm A b x = 0`
for all `x ∈ U`). -/
theorem isLandsbergMetricOn_randersMetric_iff (hn : 2 ≤ n)
    {A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) (hA_cd : ContDiffOn ℝ ∞ A U)
    (hb_cd : ContDiffOn ℝ ∞ b U) (hA_pd : ∀ x ∈ U, (A x).PosDef)
    (hb_lt : ∀ x ∈ U, covectorNormSq (A x) (b x) < 1) :
    IsLandsbergMetricOn (randersMetric A b) U ↔ ∀ x ∈ U, ∀ u v, covDerivOneForm A b x u v = 0 := by
  constructor
  · intro hL
    let W : Set (Euc n) := {z ∈ U | b z ≠ 0}
    have hW : ∀ z ∈ W, ∀ u v, covDerivOneForm A b z u v = 0 :=
      fun z hz ↦ landsberg_point_zero hn hU hA_cd hb_cd hA_pd hb_lt hL hz.1 hz.2
    intro x hx u v
    by_cases hcl : x ∈ closure W
    · have hcont : ContinuousAt (fun z ↦ covDerivOneForm A b z u v) x :=
        (continuousOn_covDerivOneForm hU hA_cd hb_cd hA_pd u v).continuousAt (hU.mem_nhds hx)
      by_contra hne
      have hpos : 0 < |covDerivOneForm A b x u v| := abs_pos.mpr hne
      have hmem : (fun z ↦ covDerivOneForm A b z u v) ⁻¹'
          Metric.ball (covDerivOneForm A b x u v) |covDerivOneForm A b x u v| ∈ 𝓝 x :=
        hcont (Metric.ball_mem_nhds _ hpos)
      obtain ⟨z, hzB, hzW⟩ := mem_closure_iff_nhds.mp hcl _ hmem
      rw [Set.mem_preimage, Metric.mem_ball, Real.dist_eq, hW z hzW u v, zero_sub, abs_neg] at hzB
      exact lt_irrefl _ hzB
    · have hmem : (closure W)ᶜ ∩ U ∈ 𝓝 x :=
        (isClosed_closure.isOpen_compl.inter hU).mem_nhds ⟨hcl, hx⟩
      have hb0 : b =ᶠ[𝓝 x] 0 := by
        filter_upwards [hmem] with z hz
        by_contra hne
        exact hz.1 (subset_closure ⟨hz.2, hne⟩)
      have hbx : b x = 0 := hb0.self_of_nhds
      have hdbx : fderiv ℝ b x = 0 := by rw [hb0.fderiv_eq, Pi.zero_def, fderiv_const_apply]
      simp [covDerivOneForm_apply, hbx, hdbx]
  · intro hcov
    exact ((isBerwaldMetricOn_randersMetric_iff hU hA_cd hb_cd hA_pd hb_lt).mpr
      hcov).isLandsbergMetricOn

/-- **Landsberg--Berwald Equivalence for Randers Metrics (`n ≥ 2`).** A smooth Randers metric
on an open set `U ⊆ EuclideanSpace ℝ (Fin n)` (`2 ≤ n`) is a Landsberg metric on `U` if and only
if it is a Berwald metric on `U`. -/
theorem isLandsbergMetricOn_iff_isBerwaldMetricOn_randersMetric (hn : 2 ≤ n)
    {A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) (hA_cd : ContDiffOn ℝ ∞ A U)
    (hb_cd : ContDiffOn ℝ ∞ b U) (hA_pd : ∀ x ∈ U, (A x).PosDef)
    (hb_lt : ∀ x ∈ U, covectorNormSq (A x) (b x) < 1) :
    IsLandsbergMetricOn (randersMetric A b) U ↔ IsBerwaldMetricOn (randersMetric A b) U :=
  (isLandsbergMetricOn_randersMetric_iff hn hU hA_cd hb_cd hA_pd hb_lt).trans
    (isBerwaldMetricOn_randersMetric_iff hU hA_cd hb_cd hA_pd hb_lt).symm

end LandsbergRigidity

/-! ### 3. Projective Flatness of Randers Metrics and Non-Berwald Douglas Counterexample -/

section ProjectiveFlatnessAndWitness

variable {n : ℕ}

private noncomputable def matrixOfCLM (n : ℕ) :
    (Fin n → Fin n → ℝ) →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
  (Matrix.ofLinearEquiv ℝ).toLinearMap.toContinuousLinearMap

private noncomputable abbrev toLpCLM (n : ℕ) : (Fin n → ℝ) →L[ℝ] Euc n :=
  (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toLinearMap.toContinuousLinearMap

private lemma contDiffOn_matrix_of {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} {M : E → Matrix (Fin n) (Fin n) ℝ}
    (hM : ∀ i j, ContDiffOn ℝ ∞ (fun x ↦ M x i j) s) : ContDiffOn ℝ ∞ M s := by
  rw [show M = matrixOfCLM n ∘ fun x i j ↦ M x i j from by ext x i j; rfl]
  exact (matrixOfCLM n).contDiff.comp_contDiffOn
    (contDiffOn_pi.mpr fun i ↦ contDiffOn_pi.mpr (hM i))

private lemma chart_fderiv_comp_id {W V : Set (Euc n)} {φ ψ : Euc n → Euc n}
    (hW : IsOpen W) (hV : IsOpen V) (hφ_map : MapsTo φ W V) (hψφ : ∀ y ∈ W, ψ (φ y) = y)
    (hφ_cd : ContDiffOn ℝ ∞ φ W) (hψ_cd : ContDiffOn ℝ ∞ ψ V) {y : Euc n} (hy : y ∈ W) :
    (fderiv ℝ ψ (φ y)).comp (fderiv ℝ φ y) = ContinuousLinearMap.id ℝ (Euc n) := by
  have hφd : DifferentiableAt ℝ φ y :=
    (hφ_cd.contDiffAt (hW.mem_nhds hy)).differentiableAt (by simp)
  have hψd : DifferentiableAt ℝ ψ (φ y) :=
    (hψ_cd.contDiffAt (hV.mem_nhds (hφ_map hy))).differentiableAt (by simp)
  have hev : ψ ∘ φ =ᶠ[𝓝 y] fun z ↦ z :=
    Filter.eventually_of_mem (hW.mem_nhds hy) fun z hz ↦ hψφ z hz
  rw [← (hψd.hasFDerivAt.comp y hφd.hasFDerivAt).fderiv, hev.fderiv_eq, fderiv_fun_id]

private lemma chart_jacobian_isUnit {W V : Set (Euc n)} {φ ψ : Euc n → Euc n}
    (hW : IsOpen W) (hV : IsOpen V) (hφ_map : MapsTo φ W V) (hψ_map : MapsTo ψ V W)
    (hψφ : ∀ y ∈ W, ψ (φ y) = y) (hφψ : ∀ z ∈ V, φ (ψ z) = z)
    (hφ_cd : ContDiffOn ℝ ∞ φ W) (hψ_cd : ContDiffOn ℝ ∞ ψ V) {y : Euc n} (hy : y ∈ W) :
    IsUnit (jacobianMatrix φ y) ∧ Function.Injective (jacobianMatrix φ y).mulVec := by
  have hcomp1 := chart_fderiv_comp_id hW hV hφ_map hψφ hφ_cd hψ_cd hy
  have hcomp2 := chart_fderiv_comp_id hV hW hψ_map hφψ hψ_cd hφ_cd (hφ_map hy)
  rw [hψφ y hy] at hcomp2
  have hmul : ∀ {f g : Euc n → Euc n} {a : Euc n} {b : Euc n},
      (fderiv ℝ g b).comp (fderiv ℝ f a) = ContinuousLinearMap.id ℝ (Euc n) →
      jacobianMatrix g b * jacobianMatrix f a = 1 := fun {f g a b} hc ↦ by
    have hvec : ∀ v : Fin n → ℝ, (jacobianMatrix g b * jacobianMatrix f a) *ᵥ v = v := fun v ↦ by
      have h1 : WithLp.toLp 2 ((jacobianMatrix g b * jacobianMatrix f a) *ᵥ v) =
          WithLp.toLp 2 v := by
        rw [← mulVec_mulVec, ← WithLp.ofLp_toLp 2 (jacobianMatrix f a *ᵥ v),
          ← WithLp.ofLp_toLp 2 v, toLp_mulVec_jacobianMatrix_eq_fderiv f a (WithLp.toLp 2 v),
          toLp_mulVec_jacobianMatrix_eq_fderiv g b]
        exact DFunLike.congr_fun hc (WithLp.toLp 2 v)
      exact congrArg WithLp.ofLp h1
    ext i j
    have hj := congrFun (hvec (Pi.single j (1 : ℝ))) i
    simpa only [mulVec_single, MulOpposite.op_one, one_smul, col_apply, Matrix.one_apply,
      Pi.single_apply] using hj
  have h1 : jacobianMatrix ψ (φ y) * jacobianMatrix φ y = 1 := hmul hcomp1
  have h2 : jacobianMatrix φ y * jacobianMatrix ψ (φ y) = 1 := hmul hcomp2
  refine ⟨⟨⟨jacobianMatrix φ y, jacobianMatrix ψ (φ y), h2, h1⟩, rfl⟩, ?_⟩
  refine (injective_fderiv_iff_injective_mulVec_jacobianMatrix φ y).mp fun u v huv ↦ ?_
  have hc := congrArg (fderiv ℝ ψ (φ y)) huv
  simpa only [← ContinuousLinearMap.comp_apply, hcomp1, ContinuousLinearMap.id_apply] using hc

private lemma inner_pullback_covector (b : Euc n → Euc n) (φ : Euc n → Euc n) (y w : Euc n) :
    ⟪WithLp.toLp 2 ((jacobianMatrix φ y)ᵀ *ᵥ (b (φ y)).ofLp), w⟫ =
      ⟪b (φ y), fderiv ℝ φ y w⟫ := by
  rw [inner_eq_dotProduct, WithLp.ofLp_toLp, ← vecMul_transpose, transpose_transpose,
    ← dotProduct_mulVec, ← WithLp.ofLp_toLp 2 (jacobianMatrix φ y *ᵥ w.ofLp),
    ← inner_eq_dotProduct, toLp_mulVec_jacobianMatrix_eq_fderiv]

private lemma pullback_riemannian_eq (A : Euc n → Matrix (Fin n) (Fin n) ℝ) (φ : Euc n → Euc n) :
    pullback φ (fun z w ↦ riemannianNorm (A z) w) =
      fun y w ↦ riemannianNorm ((jacobianMatrix φ y)ᵀ * A (φ y) * jacobianMatrix φ y) w := by
  ext y w
  rw [pullback_apply, ← toLp_mulVec_jacobianMatrix_eq_fderiv φ y w, riemannianNorm_comp_jacobian]

private lemma pullback_randersMetric_eq (A : Euc n → Matrix (Fin n) (Fin n) ℝ)
    (b : Euc n → Euc n) (φ : Euc n → Euc n) :
    pullback φ (randersMetric A b) =
      randersMetric (fun y ↦ (jacobianMatrix φ y)ᵀ * A (φ y) * jacobianMatrix φ y)
        (fun y ↦ WithLp.toLp 2 ((jacobianMatrix φ y)ᵀ *ᵥ (b (φ y)).ofLp)) := by
  ext y w
  rw [pullback_apply, randersMetric_apply, randersNorm_apply, randersMetric_apply,
    randersNorm_apply, ← toLp_mulVec_jacobianMatrix_eq_fderiv φ y w, riemannianNorm_comp_jacobian,
    toLp_mulVec_jacobianMatrix_eq_fderiv, inner_pullback_covector]

private lemma chart_pullback_regularity
    {A : Euc n → Matrix (Fin n) (Fin n) ℝ} {b : Euc n → Euc n} {U W V : Set (Euc n)}
    {φ ψ : Euc n → Euc n} (hW : IsOpen W) (hV : IsOpen V) (hVU : V ⊆ U)
    (hφ_map : MapsTo φ W V) (hψ_map : MapsTo ψ V W) (hψφ : ∀ y ∈ W, ψ (φ y) = y)
    (hφψ : ∀ z ∈ V, φ (ψ z) = z) (hφ_cd : ContDiffOn ℝ ∞ φ W) (hψ_cd : ContDiffOn ℝ ∞ ψ V)
    (hA_cd : ContDiffOn ℝ ∞ A U) (hb_cd : ContDiffOn ℝ ∞ b U)
    (hA_pd : ∀ x ∈ U, (A x).PosDef) (hb_lt : ∀ x ∈ U, covectorNormSq (A x) (b x) < 1) :
    let A_pb := fun y ↦ (jacobianMatrix φ y)ᵀ * A (φ y) * jacobianMatrix φ y
    let b_pb := fun y ↦ WithLp.toLp 2 ((jacobianMatrix φ y)ᵀ *ᵥ (b (φ y)).ofLp)
    ContDiffOn ℝ ∞ A_pb W ∧ ContDiffOn ℝ ∞ b_pb W ∧ (∀ y ∈ W, (A_pb y).PosDef) ∧
      ∀ y ∈ W, covectorNormSq (A_pb y) (b_pb y) < 1 := by
  intro A_pb b_pb
  have hJ_entry : ∀ i j : Fin n, ContDiffOn ℝ ∞ (fun y ↦ jacobianMatrix φ y i j) W := fun i j ↦ by
    have hfd := hφ_cd.fderiv_of_isOpen hW (m := ∞) (by simp)
    have hev := (ContinuousLinearMap.apply ℝ (Euc n) (basisVec j)).contDiff.comp_contDiffOn hfd
    exact (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp_contDiffOn hev
  let evA (i j : Fin n) : Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ M i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hAφ_cd : ContDiffOn ℝ ∞ (fun y ↦ A (φ y)) W :=
    (hA_cd.mono hVU).comp hφ_cd hφ_map
  have hAφ_entry : ∀ i j : Fin n, ContDiffOn ℝ ∞ (fun y ↦ A (φ y) i j) W := fun i j ↦
    (evA i j).contDiff.comp_contDiffOn hAφ_cd
  have hbφ_cd : ContDiffOn ℝ ∞ (fun y ↦ b (φ y)) W :=
    (hb_cd.mono hVU).comp hφ_cd hφ_map
  have hbφ_entry : ∀ i : Fin n, ContDiffOn ℝ ∞ (fun y ↦ b (φ y) i) W := fun i ↦
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp_contDiffOn hbφ_cd
  have hA_pb_cd : ContDiffOn ℝ ∞ A_pb W := by
    refine contDiffOn_matrix_of fun i j ↦ ?_
    simp only [A_pb, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    exact ContDiffOn.sum fun k _ ↦ ContDiffOn.sum fun l _ ↦
      ((hJ_entry l i).mul (hAφ_entry l k)).mul (hJ_entry k j)
  have hb_pb_cd : ContDiffOn ℝ ∞ b_pb W := by
    rw [show b_pb = toLpCLM n ∘ fun y i ↦ ∑ k : Fin n, jacobianMatrix φ y k i * b (φ y) k from
      funext fun y ↦ by ext i; simp [b_pb, toLpCLM, mulVec, dotProduct]]
    exact (toLpCLM n).contDiff.comp_contDiffOn (contDiffOn_pi.mpr fun i ↦
      ContDiffOn.sum fun k _ ↦ (hJ_entry k i).mul (hbφ_entry k))
  refine ⟨hA_pb_cd, hb_pb_cd, fun y hy ↦ ?_, fun y hy ↦ ?_⟩
  · have hJ := (chart_jacobian_isUnit hW hV hφ_map hψ_map hψφ hφψ hφ_cd hψ_cd hy).2
    simpa only [A_pb, Matrix.conjTranspose_eq_transpose_of_trivial] using
      (hA_pd (φ y) (hVU (hφ_map hy))).conjTranspose_mul_mul_same hJ
  · have hJu := (chart_jacobian_isUnit hW hV hφ_map hψ_map hψφ hφψ hφ_cd hψ_cd hy).1
    dsimp only [A_pb, b_pb]
    rw [covectorNormSq_congr_isUnit (A (φ y)) hJu (b (φ y))]
    exact hb_lt (φ y) (hVU (hφ_map hy))

private lemma chart_isClosedOneFormOn_iff
    {b : Euc n → Euc n} {W V : Set (Euc n)} {φ ψ : Euc n → Euc n}
    (hW : IsOpen W) (hV : IsOpen V) (hφ_map : MapsTo φ W V) (hψ_map : MapsTo ψ V W)
    (hφψ : ∀ z ∈ V, φ (ψ z) = z)
    (hφ_cd : ContDiffOn ℝ ∞ φ W) (hψ_cd : ContDiffOn ℝ ∞ ψ V)
    (hb_cd : ContDiffOn ℝ ∞ b V) (hb_pb_cd : ContDiffOn ℝ ∞
      (fun y ↦ WithLp.toLp 2 ((jacobianMatrix φ y)ᵀ *ᵥ (b (φ y)).ofLp)) W) :
    IsClosedOneFormOn
        (fun y ↦ WithLp.toLp 2 ((jacobianMatrix φ y)ᵀ *ᵥ (b (φ y)).ofLp)) W ↔
      IsClosedOneFormOn b V := by
  let b_pb : Euc n → Euc n := fun y ↦ WithLp.toLp 2 ((jacobianMatrix φ y)ᵀ *ᵥ (b (φ y)).ofLp)
  have hrel : ∀ y ∈ W, ∀ u v : Euc n,
      ⟪fderiv ℝ b_pb y v, u⟫ - ⟪fderiv ℝ b_pb y u, v⟫ =
        ⟪fderiv ℝ b (φ y) (fderiv ℝ φ y v), fderiv ℝ φ y u⟫ -
          ⟪fderiv ℝ b (φ y) (fderiv ℝ φ y u), fderiv ℝ φ y v⟫ := by
    intro y hy u v
    have hpair : ∀ a c : Euc n, ⟪fderiv ℝ b_pb y c, a⟫ =
        ⟪b (φ y), fderiv ℝ (fderiv ℝ φ) y c a⟫ +
          ⟪fderiv ℝ b (φ y) (fderiv ℝ φ y c), fderiv ℝ φ y a⟫ := fun a c ↦ by
      have hb_pb_d : DifferentiableAt ℝ b_pb y :=
        (hb_pb_cd.contDiffAt (hW.mem_nhds hy)).differentiableAt (by simp)
      have hb_d : DifferentiableAt ℝ b (φ y) :=
        (hb_cd.contDiffAt (hV.mem_nhds (hφ_map hy))).differentiableAt (by simp)
      have hφ_d : DifferentiableAt ℝ φ y :=
        (hφ_cd.contDiffAt (hW.mem_nhds hy)).differentiableAt (by simp)
      have hdφ_d : DifferentiableAt ℝ (fderiv ℝ φ) y :=
        ((hφ_cd.fderiv_of_isOpen hW (m := ∞) (by simp)).contDiffAt
          (hW.mem_nhds hy)).differentiableAt (by simp)
      have h1 := (innerSL ℝ a).hasFDerivAt.comp y hb_pb_d.hasFDerivAt
      have h2 := (hb_d.hasFDerivAt.comp y hφ_d.hasFDerivAt).inner ℝ
        ((ContinuousLinearMap.apply ℝ (Euc n) a).hasFDerivAt.comp y hdφ_d.hasFDerivAt)
      have heq : (⇑(innerSL ℝ a) ∘ b_pb) =
          fun t ↦ ⟪(b ∘ φ) t, ((ContinuousLinearMap.apply ℝ (Euc n) a) ∘ fderiv ℝ φ) t⟫ :=
        funext fun z ↦ by
          change ⟪a, b_pb z⟫ = ⟪b (φ z), fderiv ℝ φ z a⟫
          dsimp only [b_pb]
          rw [real_inner_comm, inner_pullback_covector]
      have hv := DFunLike.congr_fun (h1.unique (heq ▸ h2)) c
      simp only [ContinuousLinearMap.comp_apply, fderivInnerCLM_apply,
        ContinuousLinearMap.prod_apply, ContinuousLinearMap.apply_apply, innerSL_apply_apply ℝ,
        Function.comp_apply] at hv
      rw [real_inner_comm] at hv
      exact hv
    have hsymm : fderiv ℝ (fderiv ℝ φ) y v u = fderiv ℝ (fderiv ℝ φ) y u v :=
      ((hφ_cd.contDiffAt (hW.mem_nhds hy)).isSymmSndFDerivAt (by simp)).eq v u
    rw [hpair u v, hpair v u, hsymm]; ring
  constructor
  · intro hcl z hz u' v'
    let y := ψ z
    have hy : y ∈ W := hψ_map hz
    have hφy : φ y = z := hφψ z hz
    have hcomp := chart_fderiv_comp_id hV hW hψ_map hφψ hψ_cd hφ_cd hz
    have hu : fderiv ℝ φ y (fderiv ℝ ψ z u') = u' := by
      rw [show y = ψ z from rfl]
      exact DFunLike.congr_fun hcomp u'
    have hv : fderiv ℝ φ y (fderiv ℝ ψ z v') = v' := by
      rw [show y = ψ z from rfl]
      exact DFunLike.congr_fun hcomp v'
    have h0 := hrel y hy (fderiv ℝ ψ z u') (fderiv ℝ ψ z v')
    rw [hcl y hy (fderiv ℝ ψ z u') (fderiv ℝ ψ z v'), sub_self, hφy, hu, hv] at h0
    linarith
  · intro hcl y hy u v
    have h0 := hrel y hy u v
    rw [hcl (φ y) (hφ_map hy) (fderiv ℝ φ y u) (fderiv ℝ φ y v), sub_self] at h0
    linarith

/-- **Projective Flatness Characterization of Randers Metrics.** A smooth Randers metric
`F(x, y) = riemannianNorm (A x) y + ⟪b x, y⟫` on an open set `U ⊆ EuclideanSpace ℝ (Fin n)` is
projectively flat on `U` if and only if its Riemannian part `α(x, y) = riemannianNorm (A x) y` is
projectively flat on `U` and the `1`-form `b` is closed on `U` (`IsClosedOneFormOn b U`). -/
theorem isProjectivelyFlatOn_randersMetric_iff
    {A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) (hA_cd : ContDiffOn ℝ ∞ A U)
    (hb_cd : ContDiffOn ℝ ∞ b U) (hA_pd : ∀ x ∈ U, (A x).PosDef)
    (hb_lt : ∀ x ∈ U, covectorNormSq (A x) (b x) < 1) :
    IsProjectivelyFlatOn (randersMetric A b) U ↔
      IsProjectivelyFlatOn (fun z w ↦ riemannianNorm (A z) w) U ∧ IsClosedOneFormOn b U := by
  let F := randersMetric A b
  let α : Euc n → Euc n → ℝ := fun z w ↦ riemannianNorm (A z) w
  have hF := isSmoothFinslerMetricOn_randersMetric hA_cd hb_cd hA_pd hb_lt
  have hα := isSmoothFinslerMetricOn_riemannianMetric hA_cd hA_pd
  constructor
  · intro hpf
    have hclosed : IsClosedOneFormOn b U :=
      (isDouglasMetricOn_randersMetric_iff hU hA_cd hb_cd hA_pd hb_lt).mp
        (hpf.isDouglasMetricOn hU hF)
    refine ⟨?_, hclosed⟩
    obtain ⟨μ, hμ⟩ := (isProjectivelyFlatOn_iff_sprayCoeff_collinear hU hF).mp hpf
    rw [isClosedOneFormOn_iff_randersS_eq_zero A] at hclosed
    refine (isProjectivelyFlatOn_iff_sprayCoeff_collinear hU hα).mpr
      ⟨fun x ξ ↦ μ x ξ - (randersE A b x ξ ξ / (2 * F x ξ) - ⟪randersSVec A b x, ξ⟫),
        fun x hx ξ hξ ↦ ?_⟩
    have hSharp0 : randersSSharp A b x ξ = 0 := randersSSharp_eq_zero_of_randersS (hclosed x hx) ξ
    have hsp := sprayCoeff_randersMetric hU hA_cd hb_cd hA_pd hb_lt hx hξ
    dsimp only at hsp
    rw [hμ x hx ξ hξ, hSharp0, smul_zero, add_zero] at hsp
    have hsp' := congrArg (· - (randersE A b x ξ ξ / (2 * F x ξ) -
      ⟪randersSVec A b x, ξ⟫) • ξ) hsp
    rw [add_sub_cancel_right] at hsp'
    rw [← hsp']; module
  · rintro ⟨hpf_α, hclosed⟩
    obtain ⟨μ, hμ⟩ := (isProjectivelyFlatOn_iff_sprayCoeff_collinear hU hα).mp hpf_α
    rw [isClosedOneFormOn_iff_randersS_eq_zero A] at hclosed
    refine (isProjectivelyFlatOn_iff_sprayCoeff_collinear hU hF).mpr
      ⟨fun x ξ ↦ μ x ξ + (randersE A b x ξ ξ / (2 * F x ξ) - ⟪randersSVec A b x, ξ⟫),
        fun x hx ξ hξ ↦ ?_⟩
    have hSharp0 : randersSSharp A b x ξ = 0 := randersSSharp_eq_zero_of_randersS (hclosed x hx) ξ
    have hsp := sprayCoeff_randersMetric hU hA_cd hb_cd hA_pd hb_lt hx hξ
    dsimp only at hsp
    rw [hsp, hμ x hx ξ hξ, hSharp0, smul_zero, add_zero, add_smul]

/-- **Local Projective Flatness Characterization of Randers Metrics.** A smooth Randers metric
`F(x, y) = riemannianNorm (A x) y + ⟪b x, y⟫` on an open set `U ⊆ EuclideanSpace ℝ (Fin n)` is
locally projectively flat on `U` if and only if `α(x, y) = riemannianNorm (A x) y` is locally
projectively flat on `U` and `b` is closed on `U` (`IsClosedOneFormOn b U`). -/
theorem isLocallyProjectivelyFlatOn_randersMetric_iff
    {A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {U : Set (EuclideanSpace ℝ (Fin n))} (_hU : IsOpen U) (hA_cd : ContDiffOn ℝ ∞ A U)
    (hb_cd : ContDiffOn ℝ ∞ b U) (hA_pd : ∀ x ∈ U, (A x).PosDef)
    (hb_lt : ∀ x ∈ U, covectorNormSq (A x) (b x) < 1) :
    IsLocallyProjectivelyFlatOn (randersMetric A b) U ↔
      IsLocallyProjectivelyFlatOn (fun z w ↦ riemannianNorm (A z) w) U ∧
        IsClosedOneFormOn b U := by
  let α : Euc n → Euc n → ℝ := fun z w ↦ riemannianNorm (A z) w
  constructor
  · intro hlpf
    have hα_lpf : IsLocallyProjectivelyFlatOn α U := fun x hx ↦ by
      obtain ⟨W, V, φ, ψ, hW, hV, hxV, hVU, hφ_m, hψ_m, hψφ, hφψ, hφ_c, hψ_c, hpf⟩ := hlpf x hx
      obtain ⟨hA_c, hb_c, hA_p, hb_l⟩ := chart_pullback_regularity hW hV hVU hφ_m hψ_m hψφ hφψ
        hφ_c hψ_c hA_cd hb_cd hA_pd hb_lt
      rw [pullback_randersMetric_eq] at hpf
      have hpf_α := ((isProjectivelyFlatOn_randersMetric_iff hW hA_c hb_c hA_p hb_l).mp hpf).1
      refine ⟨W, V, φ, ψ, hW, hV, hxV, hVU, hφ_m, hψ_m, hψφ, hφψ, hφ_c, hψ_c, ?_⟩
      rwa [pullback_riemannian_eq]
    have hclosed : IsClosedOneFormOn b U := fun x hx ↦ by
      obtain ⟨W, V, φ, ψ, hW, hV, hxV, hVU, hφ_m, hψ_m, hψφ, hφψ, hφ_c, hψ_c, hpf⟩ := hlpf x hx
      obtain ⟨hA_c, hb_c, hA_p, hb_l⟩ := chart_pullback_regularity hW hV hVU hφ_m hψ_m hψφ hφψ
        hφ_c hψ_c hA_cd hb_cd hA_pd hb_lt
      rw [pullback_randersMetric_eq] at hpf
      have hcl_pb := ((isProjectivelyFlatOn_randersMetric_iff hW hA_c hb_c hA_p hb_l).mp hpf).2
      have hcl_V := (chart_isClosedOneFormOn_iff hW hV hφ_m hψ_m hφψ hφ_c hψ_c
        (hb_cd.mono hVU) hb_c).mp hcl_pb
      exact hcl_V x hxV
    exact ⟨hα_lpf, hclosed⟩
  · rintro ⟨hlpf_α, hclosed⟩ x hx
    obtain ⟨W, V, φ, ψ, hW, hV, hxV, hVU, hφ_m, hψ_m, hψφ, hφψ, hφ_c, hψ_c, hpf_α⟩ := hlpf_α x hx
    obtain ⟨hA_c, hb_c, hA_p, hb_l⟩ := chart_pullback_regularity hW hV hVU hφ_m hψ_m hψφ hφψ
      hφ_c hψ_c hA_cd hb_cd hA_pd hb_lt
    have hcl_pb : IsClosedOneFormOn
        (fun y ↦ WithLp.toLp 2 ((jacobianMatrix φ y)ᵀ *ᵥ (b (φ y)).ofLp)) W :=
      (chart_isClosedOneFormOn_iff hW hV hφ_m hψ_m hφψ hφ_c hψ_c
        (hb_cd.mono hVU) hb_c).mpr fun z hz ↦ hclosed z (hVU hz)
    rw [pullback_riemannian_eq] at hpf_α
    have hpf := (isProjectivelyFlatOn_randersMetric_iff hW hA_c hb_c hA_p hb_l).mpr ⟨hpf_α, hcl_pb⟩
    refine ⟨W, V, φ, ψ, hW, hV, hxV, hVU, hφ_m, hψ_m, hψφ, hφψ, hφ_c, hψ_c, ?_⟩
    rwa [pullback_randersMetric_eq]

/-- **Non-Berwald Projectively Flat Douglas Witness.** On
`Metric.ball 0 1 ⊆ EuclideanSpace ℝ (Fin 2)`, the Randers metric
`F(x, y) = ‖y‖ + (1 / 2) * ⟪x, y⟫` (`A ≡ 1`, `b(x) = (1 / 2) • x`) is a projectively flat Douglas
metric that is neither Berwald nor Landsberg. -/
theorem nonBerwald_douglas_randers_witness :
    let U : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 1
    let A : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
    let b : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦ (1 / 2 : ℝ) • x
    IsDouglasMetricOn (randersMetric A b) U ∧
      IsProjectivelyFlatOn (randersMetric A b) U ∧
      ¬ IsBerwaldMetricOn (randersMetric A b) U ∧
      ¬ IsLandsbergMetricOn (randersMetric A b) U := by
  intro U A b
  have hU : IsOpen U := Metric.isOpen_ball
  have h0U : (0 : Euc 2) ∈ U := by simp [U]
  have hA_cd : ContDiffOn ℝ ∞ A U := contDiffOn_const
  have hb_cd : ContDiffOn ℝ ∞ b U := (contDiff_const_smul (1 / 2 : ℝ)).contDiffOn
  have hA_pd : ∀ x ∈ U, (A x).PosDef := fun _ _ ↦ Matrix.PosDef.one
  have hb_lt : ∀ x ∈ U, covectorNormSq (A x) (b x) < 1 := fun x hx ↦ by
    have hlt : ‖x‖ < 1 := by simpa [U, Metric.mem_ball, dist_zero_right] using hx
    have h1 : covectorNormSq (1 : Matrix (Fin 2) (Fin 2) ℝ) ((1 / 2 : ℝ) • x) =
        (1 / 4 : ℝ) * ‖x‖ ^ 2 := by
      rw [covectorNormSq_one, norm_smul, Real.norm_of_nonneg (by norm_num)]; ring
    rw [show A x = 1 from rfl, show b x = (1 / 2 : ℝ) • x from rfl, h1]
    nlinarith [norm_nonneg x]
  have hdb : ∀ x : Euc 2, fderiv ℝ b x = (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ (Euc 2) :=
    fun x ↦ ((hasFDerivAt_id x).const_smul (1 / 2 : ℝ)).fderiv
  have hclosed : IsClosedOneFormOn b U := fun x _ u v ↦ by
    simp only [hdb x, smul_apply, ContinuousLinearMap.id_apply, real_inner_smul_left,
      real_inner_comm v u]
  have hα_pf : IsProjectivelyFlatOn (fun z w ↦ riemannianNorm (A z) w) U := by
    rw [show (fun z w ↦ riemannianNorm (A z) w) = fun _ w ↦ ‖w‖ from
      funext fun _ ↦ funext riemannianNorm_one]
    exact isProjectivelyFlatOn_euclidean hU
  have hnotB : ¬ IsBerwaldMetricOn (randersMetric A b) U := fun hB ↦ by
    have hcov := (isBerwaldMetricOn_randersMetric_iff hU hA_cd hb_cd hA_pd hb_lt).mp hB
    have h0 := hcov 0 h0U (basisVec 0) (basisVec 0)
    have hb0 : b 0 = 0 := smul_zero _
    have hn : ⟪basisVec (n := 2) 0, basisVec 0⟫ = 1 := by
      simp [basisVec, EuclideanSpace.single]
    simp only [covDerivOneForm_apply, hb0, inner_zero_left, sub_zero, hdb 0, smul_apply,
      ContinuousLinearMap.id_apply, real_inner_smul_left, hn, mul_one] at h0
    norm_num at h0
  refine ⟨(isDouglasMetricOn_randersMetric_iff hU hA_cd hb_cd hA_pd hb_lt).mpr hclosed,
    (isProjectivelyFlatOn_randersMetric_iff hU hA_cd hb_cd hA_pd hb_lt).mpr ⟨hα_pf, hclosed⟩,
    hnotB, fun hL ↦ hnotB ((isLandsbergMetricOn_iff_isBerwaldMetricOn_randersMetric
      (by omega) hU hA_cd hb_cd hA_pd hb_lt).mp hL)⟩

end ProjectiveFlatnessAndWitness

end FinslerGeometry
