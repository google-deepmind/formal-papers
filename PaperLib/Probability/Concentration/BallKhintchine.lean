module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Distributions.Uniform.Ball.Basic
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic
public import PaperLib.Probability.Concentration.SphericalKhintchine

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Geometry.Euclidean.Volume.OrthogonalGroup
import TauCeti.MeasureTheory.Measure.Haar.Unique
import TauCeti.Probability.Distributions.Beta.Quantile
import TauCeti.Probability.Distributions.Chi.Moments
import TauCeti.Probability.Distributions.Uniform.Ball.Radius
import TauCeti.Probability.Distributions.Uniform.Sphere.Dirichlet

/-!
# Sharp Khintchine Inequality for Uniform Euclidean Ball Vectors

This module develops the König–Kwapień sharp Khintchine inequality for weighted sums of
independent random vectors distributed uniformly on the Euclidean unit ball, deduced from the
spherical Khintchine inequality via Archimedes' coordinate projection and orthogonal invariance:
1. The sharp ball Khintchine constant `ProbabilityTheory.ballKhintchineConst`, together with its
   positivity, nonnegativity, and Gamma-recurrence relation to
   `ProbabilityTheory.sphericalKhintchineConst` (`ProbabilityTheory.ballKhintchineConst_rpow_eq`).
2. The Archimedes projection identity
   (`ProbabilityTheory.map_proj_uniformSphereMeasure_eq_uniformBallMeasure`) showing that
   projecting the uniform sphere measure on `S^{n+1} ⊆ ℝ^{n+2}` onto the first `n` coordinates
   yields the uniform unit-ball measure on `ℝ^n`.
3. The ball-to-sphere moment identity (`ProbabilityTheory.uniformBall_moment_eq_uniformSphere`)
   for `n ≥ 1`, `p > 0`, and `r ≥ 0`.
4. The sharp ball Khintchine inequality (`ProbabilityTheory.uniformBall_khintchine_le`) for
   `n ≥ 1` and `p ≥ 2`.
5. Evaluation at `(n, p) = (1, 1)` and the sharpness witness
   `ProbabilityTheory.ballKhintchineConst_one_one_lt_integral_norm_uniformBallMeasure` showing
   that the condition `2 ≤ p` cannot be dropped.

## Main declarations

* `ProbabilityTheory.ballKhintchineConst`
* `ProbabilityTheory.ballKhintchineConst_def`,
  `ProbabilityTheory.ballKhintchineConst_pos`,
  `ProbabilityTheory.ballKhintchineConst_nonneg`
* `ProbabilityTheory.ballKhintchineConst_rpow_eq`
* `ProbabilityTheory.map_proj_uniformSphereMeasure_eq_uniformBallMeasure`
* `ProbabilityTheory.uniformBall_moment_eq_uniformSphere`
* `ProbabilityTheory.integral_rpow_norm_sum_smul_uniformBall_le`,
  `ProbabilityTheory.uniformBall_khintchine_le`
* `ProbabilityTheory.ballKhintchineConst_one_one`,
  `ProbabilityTheory.ballKhintchineConst_one_one_lt_half`,
  `ProbabilityTheory.ballKhintchineConst_one_one_lt_integral_norm_uniformBallMeasure`

## References

* H. König and S. Kwapień, *Best Khintchine type inequalities for sums of independent,
  rotationally invariant random vectors*, Positivity **5** (2001), 115–152.
* Yihan Zhang, Shashank Vatedka, *Multiple Packing: Lower and Upper Bounds*, arXiv:2211.04406
  (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TauCeti TauCeti.Probability
open scoped BigOperators ENNReal RealInnerProductSpace Topology

namespace ProbabilityTheory

/-! ### Section 1: Sharp Ball Khintchine Constant -/

/-- The sharp ball Khintchine constant
`√(2 / (n + 2)) * (Γ((p + n) / 2) / Γ(n / 2)) ^ (1 / p)` for `n`-dimensional Euclidean unit-ball
vectors and moment exponent `p`. -/
def ballKhintchineConst (n : ℕ) (p : ℝ) : ℝ :=
  Real.sqrt (2 / ((n : ℝ) + 2)) *
    (Real.Gamma ((p + (n : ℝ)) / 2) / Real.Gamma ((n : ℝ) / 2)) ^ (1 / p)

/-- Unfolding lemma for `ProbabilityTheory.ballKhintchineConst`. -/
theorem ballKhintchineConst_def (n : ℕ) (p : ℝ) :
    ballKhintchineConst n p =
      Real.sqrt (2 / ((n : ℝ) + 2)) *
        (Real.Gamma ((p + (n : ℝ)) / 2) / Real.Gamma ((n : ℝ) / 2)) ^ (1 / p) := by
  rw [ballKhintchineConst]

/-- Positivity of `ProbabilityTheory.ballKhintchineConst` for `1 ≤ n` and `0 ≤ p`. -/
theorem ballKhintchineConst_pos {n : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp : 0 ≤ p) :
    0 < ballKhintchineConst n p := by
  rw [ballKhintchineConst_def]
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  exact mul_pos (Real.sqrt_pos.2 (by positivity))
    (Real.rpow_pos_of_pos (div_pos (Real.Gamma_pos_of_pos (by positivity))
      (Real.Gamma_pos_of_pos (by positivity))) _)

/-- Nonnegativity of `ProbabilityTheory.ballKhintchineConst` for `1 ≤ n` and `0 ≤ p`. -/
theorem ballKhintchineConst_nonneg {n : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp : 0 ≤ p) :
    0 ≤ ballKhintchineConst n p :=
  (ballKhintchineConst_pos hn hp).le

/-- Relation between the `p`-th powers of `ballKhintchineConst n p` and
`sphericalKhintchineConst (n + 2) p`, coming from the Gamma recurrence `Γ(z + 1) = z Γ(z)`. -/
theorem ballKhintchineConst_rpow_eq {n : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp : 0 < p) :
    (ballKhintchineConst n p) ^ p =
      ((n : ℝ) / ((n : ℝ) + p)) * (sphericalKhintchineConst (n + 2) p) ^ p := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hG1 : 0 < Real.Gamma ((p + (n : ℝ)) / 2) := Real.Gamma_pos_of_pos (by positivity)
  have hG2 : 0 < Real.Gamma ((n : ℝ) / 2) := Real.Gamma_pos_of_pos (by positivity)
  have hG3 : 0 < Real.Gamma ((p + ((n + 2 : ℕ) : ℝ)) / 2) :=
    Real.Gamma_pos_of_pos (by positivity)
  have hG4 : 0 < Real.Gamma (((n + 2 : ℕ) : ℝ) / 2) := Real.Gamma_pos_of_pos (by positivity)
  rw [ballKhintchineConst_def, sphericalKhintchineConst_def,
    Real.mul_rpow (Real.sqrt_nonneg _) (Real.rpow_nonneg (div_pos hG1 hG2).le _),
    Real.mul_rpow (Real.sqrt_nonneg _) (Real.rpow_nonneg (div_pos hG3 hG4).le _),
    ← Real.rpow_mul (div_pos hG1 hG2).le, ← Real.rpow_mul (div_pos hG3 hG4).le,
    one_div_mul_cancel hp.ne', Real.rpow_one, Real.rpow_one]
  push_cast
  rw [show (p + ((n : ℝ) + 2)) / 2 = (p + (n : ℝ)) / 2 + 1 by ring,
    show ((n : ℝ) + 2) / 2 = (n : ℝ) / 2 + 1 by ring,
    Real.Gamma_add_one (by positivity), Real.Gamma_add_one (by positivity)]
  have hnp : (n : ℝ) + p ≠ 0 := by positivity
  field_simp [hG2.ne', hnp]; ring

/-- Evaluation of `ballKhintchineConst` at `(n, p) = (1, 1)`. -/
theorem ballKhintchineConst_one_one :
    ballKhintchineConst 1 1 = Real.sqrt (2 / (3 * Real.pi)) := by
  rw [ballKhintchineConst_def, show ((1 : ℝ) + (1 : ℕ)) / 2 = 1 by norm_num,
    show ((1 : ℕ) : ℝ) / 2 = 1 / 2 by norm_num, Real.Gamma_one, Real.Gamma_one_half_eq]
  norm_num; ring

/-- At `n = 1` and `p = 1`, the ball Khintchine constant is strictly less than `1 / 2`. -/
theorem ballKhintchineConst_one_one_lt_half : ballKhintchineConst 1 1 < 1 / 2 := by
  rw [ballKhintchineConst_one_one]
  have hlt : 2 / (3 * Real.pi) < 1 / 4 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith [Real.pi_gt_three]
  calc Real.sqrt (2 / (3 * Real.pi)) < Real.sqrt (1 / 4) := Real.sqrt_lt_sqrt (by positivity) hlt
    _ = 1 / 2 := by rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-! ### Section 2: Archimedes Projection Identity and Ball-to-Sphere Moment Identity -/

private def castAddProj (n : ℕ) :
    EuclideanSpace ℝ (Fin (n + 2)) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 (fun i : Fin n ↦ x (Fin.castAdd 2 i))
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

private def tailProj (n : ℕ) :
    EuclideanSpace ℝ (Fin (n + 2)) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 (fun j : Fin 2 ↦ x (Fin.natAdd n j))
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

private lemma castAddProj_apply (n : ℕ) (x : EuclideanSpace ℝ (Fin (n + 2))) (i : Fin n) :
    castAddProj n x i = x (Fin.castAdd 2 i) := rfl

private lemma tailProj_apply (n : ℕ) (x : EuclideanSpace ℝ (Fin (n + 2))) (j : Fin 2) :
    tailProj n x j = x (Fin.natAdd n j) := rfl

private lemma norm_sq_eq_castAddProj_add_tailProj (n : ℕ) (x : EuclideanSpace ℝ (Fin (n + 2))) :
    ‖x‖ ^ 2 = ‖castAddProj n x‖ ^ 2 + ‖tailProj n x‖ ^ 2 := by
  simp only [EuclideanSpace.real_norm_sq_eq, castAddProj_apply, tailProj_apply]
  exact Fin.sum_univ_add (fun i : Fin (n + 2) ↦ x i ^ 2)

private lemma norm_castAddProj_le (n : ℕ) (x : EuclideanSpace ℝ (Fin (n + 2))) :
    ‖castAddProj n x‖ ≤ ‖x‖ := by
  have hsq : ‖castAddProj n x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    linarith [norm_sq_eq_castAddProj_add_tailProj n x, sq_nonneg ‖tailProj n x‖]
  nlinarith [norm_nonneg (castAddProj n x), norm_nonneg x]

private lemma stdGaussian_map_castAddProj_prod_tailProj (n : ℕ) :
    (stdGaussian (EuclideanSpace ℝ (Fin (n + 2)))).map (fun x ↦ (castAddProj n x, tailProj n x)) =
      (stdGaussian (EuclideanSpace ℝ (Fin n))).prod (stdGaussian (EuclideanSpace ℝ (Fin 2))) := by
  rw [← map_pi_eq_stdGaussian, ← map_pi_eq_stdGaussian, ← map_pi_eq_stdGaussian,
    Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_prod_map _ _ (by fun_prop) (by fun_prop)]
  have h1 := (measurePreserving_sumPiEquivProdPi (fun _ : Fin n ⊕ Fin 2 ↦ gaussianReal 0 1)).comp
    (measurePreserving_piCongrLeft (fun _ : Fin n ⊕ Fin 2 ↦ gaussianReal 0 1)
      finSumFinEquiv.symm)
  rw [← h1.map_eq, Measure.map_map (by fun_prop) h1.measurable]
  congr 1; funext x
  refine Prod.ext
    (by ext i; simp [castAddProj_apply, MeasurableEquiv.sumPiEquivProdPi,
      MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft])
    (by ext j; simp [tailProj_apply, MeasurableEquiv.sumPiEquivProdPi,
      MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft])

private lemma sphereDirection_smul_of_pos_vec {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (e : sphere (0 : F) 1) {c : ℝ} (hc : 0 < c) (y : F) :
    sphereDirection e (c • y) = sphereDirection e y := by
  rcases eq_or_ne y 0 with rfl | hy
  · simp
  · have hy_pos : 0 < ‖y‖ := norm_pos_iff.2 hy
    conv_lhs => rw [← norm_smul_sphereDirection e y, smul_smul]
    exact sphereDirection_smul_of_pos e (mul_pos hc hy_pos) (sphereDirection e y)

/-- **Archimedes projection identity**: projecting the uniform measure on `S^{n+1} ⊆ ℝ^{n+2}`
onto the first `n` coordinates yields the uniform measure on the unit ball `B_2^n ⊆ ℝ^n`. -/
theorem map_proj_uniformSphereMeasure_eq_uniformBallMeasure {n : ℕ} (hn : 1 ≤ n) :
    (uniformSphereMeasure (EuclideanSpace ℝ (Fin (n + 2)))).map
        (fun u : sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1 ↦
          WithLp.toLp 2 (fun i : Fin n ↦
            (u : EuclideanSpace ℝ (Fin (n + 2))) (Fin.castAdd 2 i))) =
      uniformBallMeasure (0 : EuclideanSpace ℝ (Fin n)) 1 := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := by
    have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩; infer_instance
  let E := EuclideanSpace ℝ (Fin n)
  let E₂ := EuclideanSpace ℝ (Fin (n + 2))
  let e₁ : sphere (0 : E) 1 := ⟨EuclideanSpace.single ⟨0, by omega⟩ 1, by dsimp [E]; simp⟩
  let e : sphere (0 : E₂) 1 := ⟨EuclideanSpace.single ⟨0, by omega⟩ 1, by dsimp [E₂]; simp⟩
  change (uniformSphereMeasure E₂).map (fun u : sphere (0 : E₂) 1 ↦ castAddProj n (u : E₂)) =
    uniformBallMeasure (0 : E) 1
  let Φ₁ : E → sphere (0 : E) 1 × ℝ := fun y ↦ (sphereDirection e₁ y, ‖y‖)
  have hΦ₁ : Measurable Φ₁ := (measurable_sphereDirection e₁).prodMk measurable_norm
  let Ψ : (sphere (0 : E) 1 × ℝ) × EuclideanSpace ℝ (Fin 2) → sphere (0 : E) 1 × ℝ :=
    fun p ↦ (p.1.1, p.1.2 / Real.sqrt (p.1.2 ^ 2 + ‖p.2‖ ^ 2))
  have hgauss_law : (stdGaussian E₂).map (fun x ↦ (Φ₁ (castAddProj n x), tailProj n x)) =
      ((uniformSphereMeasure E).prod (chiMeasure (n : ℝ) 1)).prod
        (stdGaussian (EuclideanSpace ℝ (Fin 2))) := by
    rw [show (fun x ↦ (Φ₁ (castAddProj n x), tailProj n x)) =
        Prod.map Φ₁ id ∘ fun x ↦ (castAddProj n x, tailProj n x) from rfl,
      ← Measure.map_map (hΦ₁.prodMap measurable_id) (by fun_prop),
      stdGaussian_map_castAddProj_prod_tailProj,
      ← Measure.map_prod_map _ _ hΦ₁ measurable_id, Measure.map_id]
    simpa only [E, finrank_euclideanSpace_fin] using
      congrArg (·.prod (stdGaussian (EuclideanSpace ℝ (Fin 2))))
        (stdGaussian_map_sphereDirection_prod_norm e₁)
  let _ := isProbabilityMeasure_chiMeasure hn_pos.le one_pos
  have hae_pos : ∀ᵐ x ∂stdGaussian E₂, 0 < ‖castAddProj n x‖ := by
    have hmap_norm : (stdGaussian E₂).map (fun x ↦ ‖castAddProj n x‖) = chiMeasure (n : ℝ) 1 := by
      have h := congrArg (Measure.map fun p : (sphere (0 : E) 1 × ℝ) × EuclideanSpace ℝ (Fin 2) ↦
        p.1.2) hgauss_law
      rw [Measure.map_map (by fun_prop) (by fun_prop),
        show (fun p : (sphere (0 : E) 1 × ℝ) × EuclideanSpace ℝ (Fin 2) ↦ p.1.2) =
          Prod.snd ∘ Prod.fst from rfl, ← Measure.map_map measurable_snd measurable_fst,
        Measure.map_fst_prod, measure_univ, one_smul, Measure.map_snd_prod, measure_univ,
        one_smul] at h
      exact h
    exact ae_of_ae_map (by fun_prop) (hmap_norm ▸ ae_pos_chiMeasure hn_pos (s := 1))
  let ρ : Measure ℝ := ((chiMeasure (n : ℝ) 1).prod (stdGaussian (EuclideanSpace ℝ (Fin 2)))).map
    (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ p.1 / Real.sqrt (p.1 ^ 2 + ‖p.2‖ ^ 2))
  have hjoint_prod :
      (uniformSphereMeasure E₂).map (fun u : sphere (0 : E₂) 1 ↦ Φ₁ (castAddProj n (u : E₂))) =
        (uniformSphereMeasure E).prod ρ := by
    rw [← stdGaussian_map_sphereDirection e,
      show (fun u : sphere (0 : E₂) 1 ↦ Φ₁ (castAddProj n (u : E₂))) =
        Φ₁ ∘ castAddProj n ∘ Subtype.val from rfl,
      Measure.map_map
        (hΦ₁.comp ((castAddProj n).continuous.measurable.comp measurable_subtypeVal))
        (measurable_sphereDirection e)]
    have hae_eq : ((Φ₁ ∘ castAddProj n ∘ Subtype.val) ∘ sphereDirection e) =ᵐ[stdGaussian E₂]
        fun x ↦ Ψ (Φ₁ (castAddProj n x), tailProj n x) := by
      filter_upwards [hae_pos] with x hx
      have hx_pos : 0 < ‖x‖ := lt_of_lt_of_le hx (norm_castAddProj_le n x)
      have hdir : castAddProj n (sphereDirection e x : E₂) = ‖x‖⁻¹ • castAddProj n x := by
        rw [coe_sphereDirection_of_ne_zero e (norm_pos_iff.1 hx_pos), NormedSpace.normalize,
          map_smul]
      refine Prod.ext
        (by dsimp [Φ₁, Ψ]; rw [hdir, sphereDirection_smul_of_pos_vec e₁ (inv_pos.2 hx_pos)])
        (by dsimp [Φ₁, Ψ]
            rw [hdir, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg x)),
              inv_mul_eq_div, ← norm_sq_eq_castAddProj_add_tailProj n x,
              Real.sqrt_sq (norm_nonneg x)])
    rw [Measure.map_congr hae_eq,
      show (fun x ↦ Ψ (Φ₁ (castAddProj n x), tailProj n x)) =
        Ψ ∘ fun x ↦ (Φ₁ (castAddProj n x), tailProj n x) from rfl,
      ← Measure.map_map (by fun_prop) (by fun_prop), hgauss_law,
      show Ψ = Prod.map id (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦
        p.1 / Real.sqrt (p.1 ^ 2 + ‖p.2‖ ^ 2)) ∘ MeasurableEquiv.prodAssoc from rfl,
      ← Measure.map_map (measurable_id.prodMap (by fun_prop)) MeasurableEquiv.prodAssoc.measurable,
      (measurePreserving_prodAssoc _ _ _).map_eq,
      ← Measure.map_prod_map _ _ measurable_id (by fun_prop), Measure.map_id]
  have hρ_eq_map : ρ = (uniformSphereMeasure E₂).map
      (fun u : sphere (0 : E₂) 1 ↦ ‖castAddProj n (u : E₂)‖) := by
    have h := congrArg (Measure.map Prod.snd) hjoint_prod
    rw [Measure.map_map measurable_snd (by fun_prop), Measure.map_snd_prod, measure_univ,
      one_smul] at h
    exact h.symm
  have hρ_beta : ρ = betaMeasure (n : ℝ) 1 := by
    let s : Finset (Fin (n + 2)) := Finset.univ.image (Fin.castAdd 2)
    have hcs : s.card = n := by
      rw [Finset.card_image_of_injective _ (Fin.castAdd_injective n 2), Finset.card_fin]
    have hcsc : sᶜ.card = 2 := by
      have := Finset.card_add_card_compl s; rw [Fintype.card_fin, hcs] at this; omega
    have hsq : ρ.map (fun t : ℝ ↦ t ^ 2) = (betaMeasure (n : ℝ) 1).map (fun t : ℝ ↦ t ^ 2) := by
      rw [hρ_eq_map, Measure.map_map (by fun_prop) (by fun_prop),
        betaMeasure_map_sq_one_right hn_pos,
        show ((fun t : ℝ ↦ t ^ 2) ∘ fun u : sphere (0 : E₂) 1 ↦ ‖castAddProj n (u : E₂)‖) =
          fun u ↦ ∑ i ∈ s, (u.val i) ^ 2 by
          ext u
          simp only [Function.comp_apply, EuclideanSpace.real_norm_sq_eq, castAddProj_apply, s,
            Finset.sum_image (fun a _ b _ h ↦ Fin.castAdd_injective n 2 h)],
        map_sum_sq_uniformSphereMeasure (Finset.card_pos.1 (by omega))
          (Finset.card_pos.1 (by omega)), hcs, hcsc]
      norm_num
    have hsqrt := congrArg (Measure.map Real.sqrt) hsq
    rw [Measure.map_map Real.continuous_sqrt.measurable (by fun_prop),
      Measure.map_map Real.continuous_sqrt.measurable (by fun_prop)] at hsqrt
    simp only [Function.comp_def] at hsqrt
    have hρ_nn : ∀ᵐ t ∂ρ, 0 ≤ t := by
      rw [hρ_eq_map]
      exact (ae_map_iff (by fun_prop) measurableSet_Ici).2
        (Eventually.of_forall fun _ ↦ norm_nonneg _)
    rw [Measure.map_congr (hρ_nn.mono fun t ht ↦ Real.sqrt_sq ht), Measure.map_id',
      Measure.map_congr ((ae_mem_Icc_betaMeasure (n : ℝ) 1).mono fun t ht ↦ Real.sqrt_sq ht.1),
      Measure.map_id'] at hsqrt
    exact hsqrt
  have hball_joint : (uniformBallMeasure (0 : E) 1).map Φ₁ =
      (uniformSphereMeasure E).prod (betaMeasure (n : ℝ) 1) := by
    simpa only [E, Φ₁, sub_zero, div_one, finrank_euclideanSpace_fin] using
      map_sphereDirection_prod_uniformBallMeasure e₁ (0 : E) one_pos
  have hreconst := congrArg (Measure.map fun p : sphere (0 : E) 1 × ℝ ↦ p.2 • (p.1 : E))
    (hjoint_prod.trans (by rw [hρ_beta, ← hball_joint]))
  rw [Measure.map_map (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) hΦ₁] at hreconst
  simpa only [Φ₁, Function.comp_def, norm_smul_sphereDirection, Measure.map_id'] using hreconst

private lemma integral_rpow_castAddProj_uniformSphereMeasure {n : ℕ} (hn : 1 ≤ n) {p : ℝ}
    (hp : 0 < p) :
    ∫ u : sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1,
        ‖castAddProj n (u : EuclideanSpace ℝ (Fin (n + 2)))‖ ^ p
        ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin (n + 2))) =
      (n : ℝ) / ((n : ℝ) + p) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := by
    have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩; infer_instance
  have h1 :
      ∫ u : sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1,
          ‖castAddProj n (u : EuclideanSpace ℝ (Fin (n + 2)))‖ ^ p
          ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin (n + 2))) =
        ∫ x : EuclideanSpace ℝ (Fin n), ‖x‖ ^ p ∂uniformBallMeasure 0 1 := by
    have hm := integral_map (μ := uniformSphereMeasure (EuclideanSpace ℝ (Fin (n + 2))))
      (φ := fun u : sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1 ↦
        castAddProj n (u : EuclideanSpace ℝ (Fin (n + 2))))
      (f := fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ p) (by fun_prop) (by fun_prop)
    rw [show (uniformSphereMeasure (EuclideanSpace ℝ (Fin (n + 2)))).map
        (fun u : sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1 ↦
          castAddProj n (u : EuclideanSpace ℝ (Fin (n + 2)))) =
        uniformBallMeasure (0 : EuclideanSpace ℝ (Fin n)) 1 from
      map_proj_uniformSphereMeasure_eq_uniformBallMeasure hn] at hm
    exact hm.symm
  have h2 : ∫ x : EuclideanSpace ℝ (Fin n), ‖x‖ ^ p ∂uniformBallMeasure 0 1 =
      ∫ t : ℝ, t ^ p ∂betaMeasure (n : ℝ) 1 := by
    have hnorm := map_norm_sub_div_uniformBallMeasure (0 : EuclideanSpace ℝ (Fin n)) one_pos
    simp only [sub_zero, div_one, finrank_euclideanSpace_fin] at hnorm
    have hm := integral_map (μ := uniformBallMeasure (0 : EuclideanSpace ℝ (Fin n)) 1)
      (φ := fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖) (f := fun t : ℝ ↦ t ^ p)
      (by fun_prop) (by fun_prop)
    rw [hnorm] at hm; exact hm.symm
  rw [h1, h2]
  have h3 := integral_rpow_mul_one_sub_rpow_betaMeasure hn_pos one_pos
    (q := p) (s := 0) (by linarith) (by norm_num)
  simp only [Real.rpow_zero, mul_one, add_zero] at h3
  rw [h3, ProbabilityTheory.beta, ProbabilityTheory.beta, Real.Gamma_one, mul_one, mul_one,
    Real.Gamma_add_one (by positivity), Real.Gamma_add_one hn_pos.ne']
  have hG1 : 0 < Real.Gamma (n : ℝ) := Real.Gamma_pos_of_pos hn_pos
  have hG2 : 0 < Real.Gamma ((n : ℝ) + p) := Real.Gamma_pos_of_pos (by positivity)
  have hnp : (n : ℝ) + p ≠ 0 := by positivity
  field_simp [hG1.ne', hG2.ne', hn_pos.ne', hnp]

/-- Polar factorization of `𝔼 ‖castAddProj n X‖ ^ p` for any `O(n + 2)`-invariant finite measure. -/
private lemma integral_rpow_castAddProj_of_orthogonalInvariant {n : ℕ} (hn : 1 ≤ n) {p : ℝ}
    (hp : 0 < p) {μ : Measure (EuclideanSpace ℝ (Fin (n + 2)))} [IsFiniteMeasure μ]
    (hinv : ∀ g : Matrix.orthogonalGroup (Fin (n + 2)) ℝ,
      μ.map (Matrix.UnitaryGroup.toLinearIsometryEquiv g) = μ)
    (hint : Integrable (fun x : EuclideanSpace ℝ (Fin (n + 2)) ↦ ‖x‖ ^ p) μ) :
    ∫ x, ‖castAddProj n x‖ ^ p ∂μ = ((n : ℝ) / ((n : ℝ) + p)) * ∫ x, ‖x‖ ^ p ∂μ := by
  let E₂ := EuclideanSpace ℝ (Fin (n + 2))
  let G := Matrix.orthogonalGroup (Fin (n + 2)) ℝ
  let η : Measure G := (orthogonalGroupMeasure (n + 2) univ)⁻¹ • orthogonalGroupMeasure (n + 2)
  have hvol_ne0 : ∀ k, orthogonalGroupMeasure k univ ≠ 0 := fun k h0 ↦ by
    have hpos := orthogonalGroupVolume_pos k
    rw [orthogonalGroupVolume_def, measureReal_def, h0, ENNReal.toReal_zero] at hpos
    exact hpos.false
  have hη_prob : IsProbabilityMeasure η := ⟨by
    simp only [η, smul_apply, smul_eq_mul]
    exact ENNReal.inv_mul_cancel (hvol_ne0 (n + 2)) (measure_ne_top _ _)⟩
  have hR_orig : (orthogonalGroupMeasure (n + 2)).IsMulRightInvariant :=
    Measure.isMulRightInvariant_of_isHaarMeasure_of_isFiniteMeasure _
  have hR_η : η.IsMulRightInvariant := isMulRightInvariant_smul _
  have hlast_aemeas :
      AEMeasurable (orthogonalGroupLastColumn (n + 1)) (orthogonalGroupMeasure (n + 2)) :=
    (continuous_orthogonalGroupLastColumn (n + 1)).measurable.aemeasurable
  have hη_last : η.map (orthogonalGroupLastColumn (n + 1)) = uniformSphereMeasure E₂ := by
    dsimp only [η]
    rw [Measure.map_smul _ hlast_aemeas,
      map_orthogonalGroupLastColumn_orthogonalGroupMeasure (n + 1), smul_smul,
      orthogonalGroupMeasure_univ_succ (n + 1), uniformSphereMeasure_def]
    congr 1
    rw [ENNReal.mul_inv (Or.inr (measure_ne_top _ _)) (Or.inl (measure_ne_top _ _)), mul_assoc,
      ENNReal.inv_mul_cancel (hvol_ne0 (n + 1)) (measure_ne_top _ _), mul_one]
  have horbit : ∀ x : E₂,
      ∫ g : G, ‖castAddProj n (Matrix.UnitaryGroup.toLinearIsometryEquiv g x)‖ ^ p ∂η =
        ((n : ℝ) / ((n : ℝ) + p)) * ‖x‖ ^ p := fun x ↦ by
    rcases eq_or_ne x 0 with rfl | hx
    · simp [Real.zero_rpow hp.ne']
    · have hx_pos : 0 < ‖x‖ := norm_pos_iff.2 hx
      let u₀ : sphere (0 : E₂) 1 := ⟨‖x‖⁻¹ • x, by simp [norm_smul, inv_mul_cancel₀ hx_pos.ne']⟩
      obtain ⟨h, hh⟩ := orthogonalGroupLastColumn_surjective (n + 1) u₀
      have hact : ∀ g : G, Matrix.UnitaryGroup.toLinearIsometryEquiv g x =
          ‖x‖ • (orthogonalGroupLastColumn (n + 1) (g * h) : E₂) := fun g ↦ by
        have hx_eq : x = ‖x‖ • (u₀ : E₂) := by simp [u₀, smul_smul, mul_inv_cancel₀ hx_pos.ne']
        conv_lhs => rw [hx_eq]
        rw [map_smul, ← hh, coe_orthogonalGroupLastColumn, coe_orthogonalGroupLastColumn,
          Matrix.UnitaryGroup.toLinearIsometryEquiv_mul_apply]
      have hfun : (fun g : G ↦
          ‖castAddProj n (Matrix.UnitaryGroup.toLinearIsometryEquiv g x)‖ ^ p) =
          fun g : G ↦
            ‖x‖ ^ p * ‖castAddProj n (orthogonalGroupLastColumn (n + 1) (g * h) : E₂)‖ ^ p := by
        ext g; rw [hact g, map_smul, norm_smul, Real.norm_of_nonneg hx_pos.le,
          Real.mul_rpow hx_pos.le (norm_nonneg _)]
      rw [hfun, integral_const_mul, integral_mul_right_eq_self (μ := η)
        (fun g : G ↦ ‖castAddProj n (orthogonalGroupLastColumn (n + 1) g : E₂)‖ ^ p) h]
      have hm := integral_map (μ := η) (φ := orthogonalGroupLastColumn (n + 1))
        (f := fun u : sphere (0 : E₂) 1 ↦ ‖castAddProj n (u : E₂)‖ ^ p)
        (continuous_orthogonalGroupLastColumn (n + 1)).measurable.aemeasurable (by fun_prop)
      rw [hη_last] at hm
      rw [← hm, integral_rpow_castAddProj_uniformSphereMeasure hn hp, mul_comm]
  have hact_cont : Continuous (fun z : ↥G × E₂ ↦
      Matrix.UnitaryGroup.toLinearIsometryEquiv z.1 z.2) := by
    simp only [Matrix.UnitaryGroup.toLinearIsometryEquiv_apply]
    exact (PiLp.continuous_toLp 2 _).comp
      ((continuous_subtypeVal.comp continuous_fst).matrix_mulVec
        ((PiLp.continuous_ofLp 2 _).comp continuous_snd))
  have hprod_int : Integrable (fun z : G × E₂ ↦
      ‖castAddProj n (Matrix.UnitaryGroup.toLinearIsometryEquiv z.1 z.2)‖ ^ p) (η.prod μ) := by
    refine (hint.comp_snd η).mono'
      (((castAddProj n).continuous.comp hact_cont).norm.rpow_const
        fun _ ↦ Or.inr hp.le).aestronglyMeasurable
      (Eventually.of_forall fun z ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p)]
    exact Real.rpow_le_rpow (norm_nonneg _)
      ((norm_castAddProj_le n _).trans_eq (LinearIsometryEquiv.norm_map _ _)) hp.le
  calc ∫ x, ‖castAddProj n x‖ ^ p ∂μ
      = ∫ g : G, (∫ x, ‖castAddProj n (Matrix.UnitaryGroup.toLinearIsometryEquiv g x)‖ ^ p ∂μ)
          ∂η := by
        have hconst : ∀ g : G,
            ∫ x, ‖castAddProj n (Matrix.UnitaryGroup.toLinearIsometryEquiv g x)‖ ^ p ∂μ =
              ∫ x, ‖castAddProj n x‖ ^ p ∂μ := fun g ↦ by
          have hm := integral_map (μ := μ) (φ := Matrix.UnitaryGroup.toLinearIsometryEquiv g)
            (f := fun y : E₂ ↦ ‖castAddProj n y‖ ^ p) (by fun_prop) (by fun_prop)
          rw [hinv g] at hm; exact hm.symm
        simp_rw [hconst]; rw [integral_const, probReal_univ, one_smul]
    _ = ∫ x, (∫ g : G, ‖castAddProj n (Matrix.UnitaryGroup.toLinearIsometryEquiv g x)‖ ^ p ∂η)
          ∂μ := by
        rw [← integral_prod _ hprod_int, integral_prod_symm _ hprod_int]
    _ = ((n : ℝ) / ((n : ℝ) + p)) * ∫ x, ‖x‖ ^ p ∂μ := by simp_rw [horbit, integral_const_mul]

/-- **Ball-to-sphere moment identity** (König–Kwapień 2001, Proposition 4):
for `1 ≤ n`, `0 < p`, `0 ≤ r`, independent uniform ball vectors `V_i ~ Unif(B(0, r))` in `ℝ^n`,
and independent uniform sphere vectors `U_i ~ Unif(S^{n+1})` in `ℝ^{n+2}`,
`𝔼 ‖∑ i, α i • V i‖ ^ p = r ^ p * (n / (n + p)) * 𝔼 ‖∑ i, α i • U i‖ ^ p`. -/
theorem uniformBall_moment_eq_uniformSphere {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P]
    [IsProbabilityMeasure P'] {n k : ℕ} (hn : 1 ≤ n) {p r : ℝ} (hp : 0 < p) (hr : 0 ≤ r)
    {V : Fin k → Ω → EuclideanSpace ℝ (Fin n)}
    (hindepV : iIndepFun V P)
    (hlawV : ∀ i, HasLaw (V i) (uniformBallMeasure (0 : EuclideanSpace ℝ (Fin n)) r) P)
    {U : Fin k → Ω' → sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1}
    (hindepU : iIndepFun U P')
    (hlawU : ∀ i, HasLaw (U i) (uniformSphereMeasure (EuclideanSpace ℝ (Fin (n + 2)))) P')
    (α : Fin k → ℝ) :
    ∫ ω, ‖∑ i : Fin k, α i • V i ω‖ ^ p ∂P =
      r ^ p * ((n : ℝ) / ((n : ℝ) + p)) *
        ∫ ω', ‖∑ i : Fin k, α i • (U i ω' : EuclideanSpace ℝ (Fin (n + 2)))‖ ^ p ∂P' := by
  let E := EuclideanSpace ℝ (Fin n)
  let E₂ := EuclideanSpace ℝ (Fin (n + 2))
  let S₂ := sphere (0 : E₂) 1
  let σ := uniformSphereMeasure E₂
  have hpiV : P.map (fun ω i ↦ V i ω) =
      Measure.pi (fun _ : Fin k ↦ uniformBallMeasure (0 : E) r) := by
    rw [(iIndepFun_iff_map_fun_eq_pi_map fun i ↦ (hlawV i).aemeasurable).1 hindepV]
    congr 1; funext i; exact (hlawV i).map_eq
  have hpiU : P'.map (fun ω' i ↦ U i ω') = Measure.pi (fun _ : Fin k ↦ σ) := by
    rw [(iIndepFun_iff_map_fun_eq_pi_map fun i ↦ (hlawU i).aemeasurable).1 hindepU]
    congr 1; funext i; exact (hlawU i).map_eq
  have hball_eq : uniformBallMeasure (0 : E) r =
      σ.map (fun u : S₂ ↦ r • castAddProj n (u : E₂)) := by
    have h1 := uniformBallMeasure_eq_map_unitBall (0 : E) hr
    simp only [zero_add] at h1
    rw [h1, ← map_proj_uniformSphereMeasure_eq_uniformBallMeasure hn,
      Measure.map_map (by fun_prop) (by fun_prop)]; rfl
  have hpi_map : (Measure.pi (fun _ : Fin k ↦ σ)).map
      (fun x (i : Fin k) ↦ r • castAddProj n (x i : E₂)) =
      Measure.pi (fun _ : Fin k ↦ uniformBallMeasure (0 : E) r) := by
    rw [Measure.pi_map_pi (f := fun _ (u : S₂) ↦ r • castAddProj n (u : E₂)) (fun _ ↦ by fun_prop)]
    congr 1; funext i; exact hball_eq.symm
  have hfV_meas : Measurable (fun y : Fin k → E ↦ ‖∑ i : Fin k, α i • y i‖ ^ p) :=
    ((Finset.measurable_sum _ fun i _ ↦ (measurable_pi_apply i).const_smul (α i)).norm).pow_const p
  have hfU_meas : Measurable (fun x : Fin k → S₂ ↦ ‖∑ i : Fin k, α i • (x i : E₂)‖ ^ p) :=
    ((Finset.measurable_sum _ fun i _ ↦
      (measurable_subtypeVal.comp (measurable_pi_apply i)).const_smul (α i)).norm).pow_const p
  let S_map : (Fin k → S₂) → E₂ := fun x ↦ ∑ i : Fin k, α i • (x i : E₂)
  have hS_meas : Measurable S_map :=
    Finset.measurable_sum _ fun i _ ↦
      (measurable_subtypeVal.comp (measurable_pi_apply i)).const_smul (α i)
  let μ : Measure E₂ := (Measure.pi (fun _ : Fin k ↦ σ)).map S_map
  have hproj_meas :
      Measurable (fun x : Fin k → S₂ ↦ fun i : Fin k ↦ r • castAddProj n (x i : E₂)) :=
    Measurable.of_eval fun i ↦
      ((castAddProj n).continuous.measurable.comp
        (measurable_subtypeVal.comp (measurable_pi_apply i))).const_smul r
  have hlhs : ∫ ω, ‖∑ i : Fin k, α i • V i ω‖ ^ p ∂P =
      r ^ p * ∫ y, ‖castAddProj n y‖ ^ p ∂μ := by
    have h1 := integral_map (μ := P) (φ := fun ω i ↦ V i ω)
      (AEMeasurable.of_eval fun i ↦ (hlawV i).aemeasurable) hfV_meas.aestronglyMeasurable
    rw [hpiV, ← hpi_map] at h1
    have h2 := integral_map (μ := Measure.pi (fun _ : Fin k ↦ σ))
      hproj_meas.aemeasurable hfV_meas.aestronglyMeasurable
    have h3 := integral_map (μ := Measure.pi (fun _ : Fin k ↦ σ)) (φ := S_map)
      (f := fun y : E₂ ↦ ‖castAddProj n y‖ ^ p) hS_meas.aemeasurable (by fun_prop)
    rw [← h1, h2, h3, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    have hlin : ∑ i : Fin k, α i • (r • castAddProj n (x i : E₂)) =
        r • castAddProj n (S_map x) := by
      simp only [S_map, map_sum, map_smul, Finset.smul_sum, smul_comm r]
    dsimp only
    rw [hlin, norm_smul, Real.norm_of_nonneg hr, Real.mul_rpow hr (norm_nonneg _)]
  have hrhs : ∫ ω', ‖∑ i : Fin k, α i • (U i ω' : E₂)‖ ^ p ∂P' = ∫ y, ‖y‖ ^ p ∂μ := by
    have h1 := integral_map (μ := P') (φ := fun ω' i ↦ U i ω')
      (AEMeasurable.of_eval fun i ↦ (hlawU i).aemeasurable) hfU_meas.aestronglyMeasurable
    rw [hpiU] at h1
    have h2 := integral_map (μ := Measure.pi (fun _ : Fin k ↦ σ)) (φ := S_map)
      (f := fun y : E₂ ↦ ‖y‖ ^ p) hS_meas.aemeasurable (by fun_prop)
    exact h1.symm.trans h2.symm
  have hμ_inv : ∀ g : Matrix.orthogonalGroup (Fin (n + 2)) ℝ,
      μ.map (Matrix.UnitaryGroup.toLinearIsometryEquiv g) = μ := fun g ↦ by
    let Q := Matrix.UnitaryGroup.toLinearIsometryEquiv g
    let Qs : S₂ → S₂ := Subtype.map Q fun x hx ↦ by dsimp only [S₂] at hx ⊢; simpa using hx
    have hQs_meas : Measurable Qs := Q.continuous.measurable.subtype_map _
    have hpiQ : Measurable (fun (x : Fin k → S₂) (i : Fin k) ↦ Qs (x i)) :=
      Measurable.of_eval fun i ↦ hQs_meas.comp (measurable_pi_apply i)
    dsimp only [μ]; rw [Measure.map_map Q.continuous.measurable hS_meas]
    have hcomm : Q ∘ S_map = S_map ∘ fun x i ↦ Qs (x i) := by
      ext x; simp only [Function.comp_apply, S_map, map_sum, map_smul, Qs, Subtype.map_coe]
    rw [hcomm, ← Measure.map_map hS_meas hpiQ,
      Measure.pi_map_pi (f := fun _ ↦ Qs) (fun _ ↦ hQs_meas.aemeasurable)]
    congr 2; funext i; exact Q.map_uniformSphereMeasure
  have hμ_int : Integrable (fun y : E₂ ↦ ‖y‖ ^ p) μ := by
    rw [integrable_map_measure (by fun_prop) hS_meas.aemeasurable]
    refine Integrable.of_bound hfU_meas.aestronglyMeasurable ((∑ i : Fin k, |α i|) ^ p)
      (Eventually.of_forall fun x ↦ ?_)
    simp only [Function.comp_apply, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p)]
    exact Real.rpow_le_rpow (norm_nonneg _)
      ((norm_sum_le _ _).trans_eq (by simp [norm_smul, norm_eq_of_mem_sphere])) hp.le
  rw [hlhs, hrhs, integral_rpow_castAddProj_of_orthogonalInvariant hn hp hμ_inv hμ_int]; ring

/-! ### Section 3: Sharp Ball Khintchine Inequality and Sharpness Witness -/

/-- **Sharp ball Khintchine inequality (`p`-th power form, König–Kwapień 2001, Theorem 5)**:
for `1 ≤ n`, `2 ≤ p`, and independent uniform unit-ball vectors `V : Fin k → Ω → ℝ^n`,
`𝔼 ‖∑ i, α i • V i‖ ^ p ≤ (ballKhintchineConst n p) ^ p * (∑ i, α i ^ 2) ^ (p / 2)`. -/
theorem integral_rpow_norm_sum_smul_uniformBall_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n k : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp : 2 ≤ p)
    {V : Fin k → Ω → EuclideanSpace ℝ (Fin n)}
    (hindep : iIndepFun V P)
    (hlaw : ∀ i, HasLaw (V i) (uniformBallMeasure (0 : EuclideanSpace ℝ (Fin n)) 1) P)
    (α : Fin k → ℝ) :
    ∫ ω, ‖∑ i : Fin k, α i • V i ω‖ ^ p ∂P ≤
      (ballKhintchineConst n p) ^ p * (∑ i : Fin k, α i ^ 2) ^ (p / 2) := by
  let σ := uniformSphereMeasure (EuclideanSpace ℝ (Fin (n + 2)))
  let P' := Measure.pi (fun _ : Fin k ↦ σ)
  let U : Fin k → (Fin k → sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1) →
      sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1 := fun i x ↦ x i
  have hindepU : iIndepFun U P' :=
    iIndepFun_pi (μ := fun _ : Fin k ↦ σ) (X := fun _ ↦ id) fun _ ↦ aemeasurable_id
  have hlawU : ∀ i, HasLaw (U i) σ P' := fun i ↦
    ⟨(measurable_pi_apply i).aemeasurable, (measurePreserving_eval (fun _ : Fin k ↦ σ) i).map_eq⟩
  have hprop4 := uniformBall_moment_eq_uniformSphere hn (by linarith : 0 < p) zero_le_one
    hindep hlaw hindepU hlawU α
  rw [Real.one_rpow, one_mul] at hprop4
  rw [hprop4, ballKhintchineConst_rpow_eq hn (by linarith), mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (integral_rpow_norm_sum_smul_uniformSphere_le (by omega) hp hindepU hlawU α) (by positivity)

/-- **Sharp ball Khintchine inequality** (König–Kwapień 2001, Theorem 5):
for `1 ≤ n`, `2 ≤ p`, and independent uniform unit-ball vectors `V : Fin k → Ω → ℝ^n`,
`(𝔼 ‖∑ i, α i • V i‖ ^ p) ^ (1 / p) ≤ ballKhintchineConst n p * √(∑ i, α i ^ 2)`. -/
theorem uniformBall_khintchine_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n k : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp : 2 ≤ p)
    {V : Fin k → Ω → EuclideanSpace ℝ (Fin n)}
    (hindep : iIndepFun V P)
    (hlaw : ∀ i, HasLaw (V i) (uniformBallMeasure (0 : EuclideanSpace ℝ (Fin n)) 1) P)
    (α : Fin k → ℝ) :
    (∫ ω, ‖∑ i : Fin k, α i • V i ω‖ ^ p ∂P) ^ (1 / p) ≤
      ballKhintchineConst n p * Real.sqrt (∑ i : Fin k, α i ^ 2) := by
  have ha : 0 ≤ ∫ ω, ‖∑ i : Fin k, α i • V i ω‖ ^ p ∂P :=
    integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p
  have hc : 0 ≤ ballKhintchineConst n p := ballKhintchineConst_nonneg hn (by linarith)
  have hS : 0 ≤ ∑ i : Fin k, α i ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have hp_pos : 0 < p := by linarith
  calc (∫ ω, ‖∑ i : Fin k, α i • V i ω‖ ^ p ∂P) ^ (1 / p)
      ≤ ((ballKhintchineConst n p) ^ p * (∑ i : Fin k, α i ^ 2) ^ (p / 2)) ^ (1 / p) :=
        Real.rpow_le_rpow ha
          (integral_rpow_norm_sum_smul_uniformBall_le hn hp hindep hlaw α) (by positivity)
    _ = ballKhintchineConst n p * Real.sqrt (∑ i : Fin k, α i ^ 2) := by
        rw [Real.mul_rpow (Real.rpow_nonneg hc p) (Real.rpow_nonneg hS _),
          ← Real.rpow_mul hc, ← Real.rpow_mul hS, mul_one_div_cancel hp_pos.ne', Real.rpow_one,
          Real.sqrt_eq_rpow]
        congr 2; field_simp [hp_pos.ne']

/-- **Sharpness witness for the ball Khintchine inequality at `p = 1`, `n = 1`**:
for a single uniform vector on the unit ball `[-1, 1] ⊆ ℝ¹`,
`𝔼 ‖V‖ = 1 / 2 > √(2 / (3π)) = ballKhintchineConst 1 1`, showing that the hypothesis `2 ≤ p` in
`ProbabilityTheory.uniformBall_khintchine_le` is necessary. -/
theorem ballKhintchineConst_one_one_lt_integral_norm_uniformBallMeasure :
    ballKhintchineConst 1 1 <
      ∫ x : EuclideanSpace ℝ (Fin 1),
        ‖x‖ ∂uniformBallMeasure (0 : EuclideanSpace ℝ (Fin 1)) 1 := by
  have hnorm : (uniformBallMeasure (0 : EuclideanSpace ℝ (Fin 1)) 1).map (fun x ↦ ‖x‖) =
      betaMeasure 1 1 := by
    simpa [sub_zero, div_one, finrank_euclideanSpace_fin] using
      map_norm_sub_div_uniformBallMeasure (0 : EuclideanSpace ℝ (Fin 1)) one_pos
  have hval : ∫ x : EuclideanSpace ℝ (Fin 1),
      ‖x‖ ∂uniformBallMeasure (0 : EuclideanSpace ℝ (Fin 1)) 1 = 1 / 2 := by
    have hm := integral_map (μ := uniformBallMeasure (0 : EuclideanSpace ℝ (Fin 1)) 1)
      (φ := fun x : EuclideanSpace ℝ (Fin 1) ↦ ‖x‖) (f := fun t : ℝ ↦ t)
      (by fun_prop) (by fun_prop)
    rw [hnorm, integral_id_betaMeasure one_pos one_pos] at hm
    exact hm.symm.trans (by norm_num)
  rw [hval]; exact ballKhintchineConst_one_one_lt_half

end ProbabilityTheory
