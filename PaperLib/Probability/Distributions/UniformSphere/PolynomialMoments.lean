module

public import PaperLib.Geometry.Sphere.CapVolume
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import PaperLib.Analysis.SpecialFunctions.GammaRatio
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import TauCeti.Probability.Distributions.Dirichlet.MixedMoments
import TauCeti.Probability.Distributions.Uniform.Sphere.Dirichlet
import TauCeti.Probability.Distributions.Uniform.Sphere.Moments

/-!
# Polynomial Moments and Surface-Area Asymptotics on the Unit Sphere

Exact coordinate monomial integrals, quadratic-form and trilinear spherical polynomial integrals,
surface-measure normalization bridges, and high-dimensional Gamma and surface-area ratio
asymptotics for `TauCeti.Probability.uniformSphereMeasure` and `(volume : Measure E).toSphere`:

1. **Surface measure area and uniform-sphere bridge**: exact real surface area
   `2 * π ^ (d / 2) / Γ(d / 2)` of the unit sphere in `EuclideanSpace ℝ (Fin d)`, identification
   with `Metric.unitSphereArea d` for `d ≥ 1`, and the integral bridge relating
   `(volume : Measure E).toSphere` to `TauCeti.Probability.uniformSphereMeasure E`.
2. **Coordinate monomial integrals on `EuclideanSpace ℝ ι`**: odd-degree vanishing via coordinate
   reflection isometries, general even-degree monomial evaluation in terms of `Real.Gamma` via the
   Dirichlet squared-coordinate law, and closed-form 2nd and 4th order coordinate moments
   `1 / d`, `3 / (d * (d + 2))`, `1 / (d * (d + 2))`, and the four-index isotropic Wick formula.
3. **Spherical polynomial integrals of orders 2 and 4**: coordinate-free linear second and fourth
   moments `‖μ‖ ^ 2 / d` and `3 * ‖μ‖ ^ 4 / (d * (d + 2))`, squared quadratic-form integrals
   `(‖Δ‖_F ^ 2 + tr(Δ ^ 2) + (tr Δ) ^ 2) / (d * (d + 2))` (and `2 * ‖Δ‖_F ^ 2 + (tr Δ) ^ 2` for
   symmetric matrices), and linear-trilinear contractions `3 * ∑ i j, κ i i j * μ j / (d * (d + 2))`
   under both `uniformSphereMeasure` and `(volume : Measure _).toSphere`.
4. **Gamma ratio and sphere surface-area ratio asymptotics**: real Tricomi–Erdélyi ratio limit
   `Γ(x + α) / (Γ(x) * x ^ α) → 1`, explicit two-sided Gautschi bounds for
   `((volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere Set.univ).toReal / roundSphereVolume d`
   for all `d ≥ 1`, high-dimensional `√(d / (2 * π))` asymptotics, and concrete `Fin 2` / `Fin 3`
   evaluations and sharpness witnesses.

## Main declarations

- `ProbabilityTheory.toSphere_volume_real_univ`,
  `ProbabilityTheory.toSphere_volume_real_univ_eq_unitSphereArea`,
  `ProbabilityTheory.integral_toSphere_volume_eq`: real unit-sphere surface area and integral
  bridge to `TauCeti.Probability.uniformSphereMeasure`.
- `ProbabilityTheory.integral_prod_pow_uniformSphereMeasure_of_odd`,
  `ProbabilityTheory.integral_prod_pow_two_mul_uniformSphereMeasure`,
  `ProbabilityTheory.integral_coord_sq_uniformSphereMeasure`,
  `ProbabilityTheory.integral_coord_pow_four_uniformSphereMeasure`,
  `ProbabilityTheory.integral_coord_sq_mul_coord_sq_uniformSphereMeasure`,
  `ProbabilityTheory.integral_coord_four_mul_uniformSphereMeasure`: coordinate monomial integrals
  on `EuclideanSpace ℝ ι`.
- `ProbabilityTheory.integral_inner_sq_uniformSphereMeasure`,
  `ProbabilityTheory.integral_inner_sq_toSphere_volume`,
  `ProbabilityTheory.integral_inner_pow_four_uniformSphereMeasure`,
  `ProbabilityTheory.integral_inner_pow_four_toSphere_volume`,
  `ProbabilityTheory.integral_quadForm_sq_uniformSphereMeasure`,
  `ProbabilityTheory.integral_quadForm_sq_uniformSphereMeasure_of_isSymm`,
  `ProbabilityTheory.integral_quadForm_sq_toSphere_volume`,
  `ProbabilityTheory.integral_quadForm_sq_toSphere_volume_of_isSymm`,
  `ProbabilityTheory.integral_inner_mul_trilinear_uniformSphereMeasure`,
  `ProbabilityTheory.integral_inner_mul_trilinear_toSphere_volume`: order-2 and order-4
  polynomial integrals on unit spheres.
- `Real.tendsto_Gamma_add_div_Gamma_mul_rpow`,
  `ProbabilityTheory.sqrt_sub_one_div_two_pi_le_toSphere_div_roundSphereVolume`,
  `ProbabilityTheory.sqrt_div_four_pi_le_toSphere_div_roundSphereVolume`,
  `ProbabilityTheory.toSphere_div_roundSphereVolume_le_sqrt_div_two_pi`,
  `ProbabilityTheory.toSphere_div_roundSphereVolume_le_sqrt_div_pi`,
  `ProbabilityTheory.tendsto_toSphere_volume_div_roundSphereVolume`,
  `ProbabilityTheory.toSphere_volume_real_univ_fin_two`,
  `ProbabilityTheory.toSphere_volume_real_univ_fin_three`,
  `ProbabilityTheory.integral_coord_pow_four_toSphere_volume_fin_two`,
  `ProbabilityTheory.integral_coord_pow_four_toSphere_volume_fin_three`,
  `ProbabilityTheory.integral_quadForm_sq_uniformSphereMeasure_one_fin_three`,
  `ProbabilityTheory.not_sqrt_div_two_pi_le_toSphere_div_roundSphereVolume_fin_two`: Gamma ratio
  limit, Gautschi surface-area bounds, asymptotic ratio limit, and `Fin 2` / `Fin 3` witnesses.

## References

* Ian Langmore, *Moment Expansions of the Energy Distance*, arXiv:2505.20647 (2025) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Metric Set Filter
open scoped ENNReal NNReal InnerProductSpace Matrix

namespace ProbabilityTheory

/-! ### 1. Surface Measure Area and Uniform-Sphere Bridge -/

section SurfaceAreaBridge

/-- The real total mass of `(volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere` equals
`2 * π ^ (d / 2) / Γ(d / 2)` for every dimension `d : ℕ` (vanishing when `d = 0`). -/
theorem toSphere_volume_real_univ (d : ℕ) :
    ((volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere Set.univ).toReal =
      2 * Real.pi ^ ((d : ℝ) / 2) / Real.Gamma ((d : ℝ) / 2) := by
  rw [TauCeti.toSphere_volume_apply_univ, finrank_euclideanSpace_fin,
    ENNReal.toReal_ofReal (by positivity)]

/-- For every positive dimension `d ≥ 1`, the real surface measure of the unit sphere in
`EuclideanSpace ℝ (Fin d)` equals `Metric.unitSphereArea d`. -/
theorem toSphere_volume_real_univ_eq_unitSphereArea {d : ℕ} (hd : 1 ≤ d) :
    ((volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere Set.univ).toReal =
      Metric.unitSphereArea d := by
  rw [toSphere_volume_real_univ d, Metric.unitSphereArea_def, Metric.unitBallVolume_def]
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hd2_ne : (d : ℝ) / 2 ≠ 0 := by positivity
  have hΓ_ne : Real.Gamma ((d : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  rw [Real.Gamma_add_one hd2_ne]
  field_simp [hd_pos.ne', hΓ_ne]

/-- Integration against Mathlib's spherical surface measure `(volume : Measure E).toSphere` equals
the total surface area `((volume : Measure E).toSphere Set.univ).toReal` times integration against
`TauCeti.Probability.uniformSphereMeasure E`. -/
theorem integral_toSphere_volume_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (f : Metric.sphere (0 : E) 1 → ℝ) :
    ∫ θ, f θ ∂(volume : Measure E).toSphere =
      ((volume : Measure E).toSphere Set.univ).toReal *
        ∫ θ, f θ ∂TauCeti.Probability.uniformSphereMeasure E := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · have hzero₁ : (volume : Measure E).toSphere = 0 := Subsingleton.elim _ _
    have hzero₂ : TauCeti.Probability.uniformSphereMeasure E = 0 := Subsingleton.elim _ _
    simp [hzero₁]
  · rw [TauCeti.Probability.uniformSphereMeasure_def, integral_smul_measure, smul_eq_mul,
      ENNReal.toReal_inv]
    have hpos : 0 < ((volume : Measure E).toSphere Set.univ).toReal :=
      ENNReal.toReal_pos (Measure.measure_univ_ne_zero.2 (Measure.toSphere_ne_zero _))
        (measure_ne_top _ _)
    field_simp [hpos.ne']

end SurfaceAreaBridge

/-! ### 2. Coordinate Monomial Integrals on `uniformSphereMeasure (EuclideanSpace ℝ ι)` -/

section CoordinateMonomials

/-- Linear isometric reflection negating coordinate `i` of `EuclideanSpace ℝ ι`. -/
private def coordNegEquiv {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) :
    EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι where
  toFun x := WithLp.toLp 2 (fun j ↦ if j = i then -x j else x j)
  invFun x := WithLp.toLp 2 (fun j ↦ if j = i then -x j else x j)
  map_add' x y := by
    ext j
    by_cases hj : j = i <;> simp [hj]
    ring
  map_smul' c x := by
    ext j
    by_cases hj : j = i <;> simp [hj]
  left_inv x := by
    ext j
    by_cases hj : j = i <;> simp [hj]
  right_inv x := by
    ext j
    by_cases hj : j = i <;> simp [hj]
  norm_map' x := by
    simp only [EuclideanSpace.norm_eq]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : j = i <;> simp [hj]

private lemma coordNegEquiv_apply {ι : Type*} [Fintype ι] [DecidableEq ι] (i j : ι)
    (x : EuclideanSpace ℝ ι) :
    coordNegEquiv i x j = if j = i then -x j else x j := rfl

/-- **Odd-degree coordinate reflection symmetry**: if `Odd (k i)` for some coordinate `i : ι`,
then the monomial integral `∫ θ, ∏ j, θ.val j ^ k j ∂uniformSphereMeasure (EuclideanSpace ℝ ι)`
vanishes. -/
theorem integral_prod_pow_uniformSphereMeasure_of_odd {ι : Type*} [Fintype ι]
    {k : ι → ℕ} {i : ι} (hk : Odd (k i)) :
    ∫ θ : Metric.sphere (0 : EuclideanSpace ℝ ι) 1, (∏ j, (θ.val j) ^ (k j))
      ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ ι) = 0 := by
  classical
  let f := coordNegEquiv i
  let g : Metric.sphere (0 : EuclideanSpace ℝ ι) 1 →
      Metric.sphere (0 : EuclideanSpace ℝ ι) 1 :=
    Subtype.map f (fun x hx ↦ by simpa using hx)
  have hg_meas : Measurable g := f.continuous.measurable.subtype_map _
  have hcont : Continuous (fun θ : Metric.sphere (0 : EuclideanSpace ℝ ι) 1 ↦
      ∏ j, (θ.val j) ^ (k j)) := by fun_prop
  have hint := integral_map (μ := TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ ι))
    hg_meas.aemeasurable hcont.aestronglyMeasurable
  rw [f.map_uniformSphereMeasure] at hint
  have hneg : ∀ θ : Metric.sphere (0 : EuclideanSpace ℝ ι) 1,
      (∏ j, ((g θ).val j) ^ (k j)) = -(∏ j, (θ.val j) ^ (k j)) := by
    intro θ
    have hprod₁ := (Fintype.prod_eq_mul_prod_subtype_ne
      (fun j ↦ ((g θ).val j) ^ (k j)) i).symm
    have hprod₂ := (Fintype.prod_eq_mul_prod_subtype_ne
      (fun j ↦ (θ.val j) ^ (k j)) i).symm
    rw [← hprod₁, ← hprod₂]
    have hi_val : (g θ).val i = -(θ.val i) := by
      change f θ.val i = -(θ.val i)
      rw [coordNegEquiv_apply, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    have hrest : (∏ j : {j // j ≠ i}, ((g θ).val j.val) ^ (k j.val)) =
        ∏ j : {j // j ≠ i}, (θ.val j.val) ^ (k j.val) := by
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      have hj_val : (g θ).val j.val = θ.val j.val := by
        change f θ.val j.val = θ.val j.val
        rw [coordNegEquiv_apply, ite_eq_right_iff.mpr fun h ↦ absurd h j.property]
      rw [hj_val]
    rw [hi_val, Odd.neg_pow hk, hrest, neg_mul]
  simp_rw [hneg, integral_neg] at hint
  linarith

/-- **Even-degree coordinate monomial moments on `EuclideanSpace ℝ ι`**: for `[Nonempty ι]` and
`m : ι → ℕ`,
`∫ θ, ∏ j, θ.val j ^ (2 * m j) ∂uniformSphereMeasure (EuclideanSpace ℝ ι)` equals
`(Γ(d / 2) / Γ(d / 2 + ∑ j, m j)) * ∏ j, Γ(1 / 2 + m j) / Γ(1 / 2)` where `d = Fintype.card ι`. -/
theorem integral_prod_pow_two_mul_uniformSphereMeasure {ι : Type*} [Fintype ι] [Nonempty ι]
    (m : ι → ℕ) :
    ∫ θ : Metric.sphere (0 : EuclideanSpace ℝ ι) 1, (∏ j, (θ.val j) ^ (2 * m j))
      ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ ι) =
      Real.Gamma ((Fintype.card ι : ℝ) / 2) /
        Real.Gamma ((Fintype.card ι : ℝ) / 2 + ∑ j, (m j : ℝ)) *
        ∏ j, Real.Gamma (1 / 2 + m j) / Real.Gamma (1 / 2) := by
  let φ : Metric.sphere (0 : EuclideanSpace ℝ ι) 1 → EuclideanSpace ℝ ι :=
    fun θ ↦ WithLp.toLp 2 (fun j ↦ (θ.val j) ^ 2)
  have hφ_meas : Measurable φ := by fun_prop
  have hf_cont : Continuous (fun x : EuclideanSpace ℝ ι ↦ ∏ j, x j ^ (m j)) := by fun_prop
  have hint := integral_map (μ := TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ ι))
    hφ_meas.aemeasurable hf_cont.aestronglyMeasurable
  rw [TauCeti.Probability.map_sq_uniformSphereMeasure,
    TauCeti.Probability.integral_prod_pow_dirichletMeasure (fun _ ↦ by norm_num) m] at hint
  have hfun : (fun θ : Metric.sphere (0 : EuclideanSpace ℝ ι) 1 ↦ ∏ j, (φ θ j) ^ (m j)) =
      fun θ : Metric.sphere (0 : EuclideanSpace ℝ ι) 1 ↦ ∏ j, (θ.val j) ^ (2 * m j) := by
    ext θ
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    simp only [φ]
    rw [← pow_mul]
  rw [hfun] at hint
  have hsum : (∑ _j : ι, (1 / 2 : ℝ)) = (Fintype.card ι : ℝ) / 2 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  rw [hsum] at hint
  exact hint.symm

private lemma gamma_inv_two_add_one_div :
    Real.Gamma (2⁻¹ + 1 : ℝ) / Real.Gamma (2⁻¹ : ℝ) = 2⁻¹ := by
  rw [Real.Gamma_add_one (by norm_num)]
  have hΓ : Real.Gamma (2⁻¹ : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  field_simp [hΓ]

private lemma gamma_inv_two_add_two_div :
    Real.Gamma (2⁻¹ + 2 : ℝ) / Real.Gamma (2⁻¹ : ℝ) = 3 / 4 := by
  rw [show (2⁻¹ : ℝ) + 2 = (2⁻¹ + 1 : ℝ) + 1 by norm_num,
    Real.Gamma_add_one (by norm_num), mul_div_assoc, gamma_inv_two_add_one_div]
  norm_num

/-- Second coordinate moment on the unit sphere of `EuclideanSpace ℝ ι`:
`∫ θ, θ.val i ^ 2 ∂uniformSphereMeasure (EuclideanSpace ℝ ι) = 1 / Fintype.card ι`. -/
theorem integral_coord_sq_uniformSphereMeasure {ι : Type*} [Fintype ι] (i : ι) :
    ∫ θ : Metric.sphere (0 : EuclideanSpace ℝ ι) 1, (θ.val i) ^ 2
      ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ ι) =
      1 / (Fintype.card ι : ℝ) := by
  classical
  have : Nonempty ι := ⟨i⟩
  let m : ι → ℕ := Pi.single i 1
  have hfun : (fun θ : Metric.sphere (0 : EuclideanSpace ℝ ι) 1 ↦ (θ.val i) ^ 2) =
      fun θ ↦ ∏ j, (θ.val j) ^ (2 * m j) := by
    ext θ
    rw [Finset.prod_eq_single i (fun j _ hj ↦ by simp [m, Pi.single_eq_of_ne hj]) (by simp)]
    simp [m]
  rw [hfun, integral_prod_pow_two_mul_uniformSphereMeasure m]
  have hsum : (∑ j, (m j : ℝ)) = 1 := by
    rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [m, Pi.single_eq_of_ne hj]) (by simp)]
    simp [m]
  have hΓh : Real.Gamma (2⁻¹ : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have hprod : (∏ j, Real.Gamma (1 / 2 + m j) / Real.Gamma (1 / 2)) = 2⁻¹ := by
    rw [Finset.prod_eq_single i
      (fun j _ hj ↦ by simp [m, Pi.single_eq_of_ne hj, hΓh]) (by simp)]
    simp [m, gamma_inv_two_add_one_div]
  have hd_pos : (0 : ℝ) < (Fintype.card ι : ℝ) / 2 := by
    have : 0 < Fintype.card ι := Fintype.card_pos
    positivity
  have hΓd : Real.Gamma ((Fintype.card ι : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos hd_pos).ne'
  rw [hsum, hprod, Real.Gamma_add_one hd_pos.ne']
  field_simp [hΓd, hd_pos.ne']

/-- Fourth coordinate moment on the unit sphere of `EuclideanSpace ℝ ι`:
`∫ θ, θ.val i ^ 4 ∂uniformSphereMeasure (EuclideanSpace ℝ ι) = 3 / (d * (d + 2))` where
`d = Fintype.card ι`. -/
theorem integral_coord_pow_four_uniformSphereMeasure {ι : Type*} [Fintype ι] (i : ι) :
    ∫ θ : Metric.sphere (0 : EuclideanSpace ℝ ι) 1, (θ.val i) ^ 4
      ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ ι) =
      3 / ((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) + 2)) := by
  classical
  have : Nonempty ι := ⟨i⟩
  let m : ι → ℕ := Pi.single i 2
  have hfun : (fun θ : Metric.sphere (0 : EuclideanSpace ℝ ι) 1 ↦ (θ.val i) ^ 4) =
      fun θ ↦ ∏ j, (θ.val j) ^ (2 * m j) := by
    ext θ
    rw [Finset.prod_eq_single i (fun j _ hj ↦ by simp [m, Pi.single_eq_of_ne hj]) (by simp)]
    simp [m]
  rw [hfun, integral_prod_pow_two_mul_uniformSphereMeasure m]
  have hsum : (∑ j, (m j : ℝ)) = 2 := by
    rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [m, Pi.single_eq_of_ne hj]) (by simp)]
    simp [m]
  have hΓh : Real.Gamma (2⁻¹ : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have hprod : (∏ j, Real.Gamma (1 / 2 + m j) / Real.Gamma (1 / 2)) = 3 / 4 := by
    rw [Finset.prod_eq_single i
      (fun j _ hj ↦ by simp [m, Pi.single_eq_of_ne hj, hΓh]) (by simp)]
    simp [m, gamma_inv_two_add_two_div]
  have hd_pos : (0 : ℝ) < (Fintype.card ι : ℝ) / 2 := by
    have : 0 < Fintype.card ι := Fintype.card_pos
    positivity
  have hd1_pos : (0 : ℝ) < (Fintype.card ι : ℝ) / 2 + 1 := by linarith
  have hΓd : Real.Gamma ((Fintype.card ι : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos hd_pos).ne'
  rw [hsum, hprod, show (Fintype.card ι : ℝ) / 2 + 2 = ((Fintype.card ι : ℝ) / 2 + 1) + 1 by ring,
    Real.Gamma_add_one hd1_pos.ne', Real.Gamma_add_one hd_pos.ne']
  field_simp [hΓd, hd_pos.ne', hd1_pos.ne']
  ring

/-- Mixed quadratic coordinate moment on the unit sphere of `EuclideanSpace ℝ ι`: for `i ≠ j`,
`∫ θ, θ.val i ^ 2 * θ.val j ^ 2 ∂uniformSphereMeasure (EuclideanSpace ℝ ι) = 1 / (d * (d + 2))`
where `d = Fintype.card ι`. -/
theorem integral_coord_sq_mul_coord_sq_uniformSphereMeasure {ι : Type*} [Fintype ι]
    {i j : ι} (hij : i ≠ j) :
    ∫ θ : Metric.sphere (0 : EuclideanSpace ℝ ι) 1, (θ.val i) ^ 2 * (θ.val j) ^ 2
      ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ ι) =
      1 / ((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) + 2)) := by
  classical
  have : Nonempty ι := ⟨i⟩
  let m : ι → ℕ := Pi.single i 1 + Pi.single j 1
  have hmi : m i = 1 := by simp [m, Pi.single_eq_of_ne hij]
  have hmj : m j = 1 := by simp [m, Pi.single_eq_of_ne hij.symm]
  have hm0 (r : ι) (hr : r ∉ ({i, j} : Finset ι)) : m r = 0 := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
    simp [m, Pi.single_eq_of_ne hr.1, Pi.single_eq_of_ne hr.2]
  have hfun : (fun θ : Metric.sphere (0 : EuclideanSpace ℝ ι) 1 ↦
        (θ.val i) ^ 2 * (θ.val j) ^ 2) =
      fun θ ↦ ∏ r, (θ.val r) ^ (2 * m r) := by
    ext θ
    rw [← Finset.prod_subset (Finset.subset_univ ({i, j} : Finset ι))
      (fun r _ hr ↦ by simp [hm0 r hr]), Finset.prod_pair hij, hmi, hmj]
  rw [hfun, integral_prod_pow_two_mul_uniformSphereMeasure m]
  have hsum : (∑ r, (m r : ℝ)) = 2 := by
    rw [← Finset.sum_subset (Finset.subset_univ ({i, j} : Finset ι))
      (fun r _ hr ↦ by simp [hm0 r hr]), Finset.sum_pair hij, hmi, hmj]
    norm_num
  have hΓh : Real.Gamma (2⁻¹ : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have hprod : (∏ r, Real.Gamma (1 / 2 + m r) / Real.Gamma (1 / 2)) = 1 / 4 := by
    rw [← Finset.prod_subset (Finset.subset_univ ({i, j} : Finset ι))
      (fun r _ hr ↦ by simp [hm0 r hr, hΓh]), Finset.prod_pair hij, hmi, hmj]
    simp only [Nat.cast_one, one_div, gamma_inv_two_add_one_div]
    norm_num
  have hd_pos : (0 : ℝ) < (Fintype.card ι : ℝ) / 2 := by
    have : 0 < Fintype.card ι := Fintype.card_pos
    positivity
  have hd1_pos : (0 : ℝ) < (Fintype.card ι : ℝ) / 2 + 1 := by linarith
  have hΓd : Real.Gamma ((Fintype.card ι : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos hd_pos).ne'
  rw [hsum, hprod, show (Fintype.card ι : ℝ) / 2 + 2 = ((Fintype.card ι : ℝ) / 2 + 1) + 1 by ring,
    Real.Gamma_add_one hd1_pos.ne', Real.Gamma_add_one hd_pos.ne']
  field_simp [hΓd, hd_pos.ne', hd1_pos.ne']
  ring

private lemma integral_four_mul_eq_zero_of_odd {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i j k l r : ι)
    (hr : Odd ((if r = i then 1 else 0) + (if r = j then 1 else 0) +
      (if r = k then 1 else 0) + (if r = l then 1 else 0))) :
    ∫ θ : Metric.sphere (0 : EuclideanSpace ℝ ι) 1,
      θ.val i * θ.val j * θ.val k * θ.val l
      ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ ι) = 0 := by
  let m : ι → ℕ := fun s ↦
    (if s = i then 1 else 0) + (if s = j then 1 else 0) +
      (if s = k then 1 else 0) + (if s = l then 1 else 0)
  have hfun : (fun θ : Metric.sphere (0 : EuclideanSpace ℝ ι) 1 ↦
        θ.val i * θ.val j * θ.val k * θ.val l) =
      fun θ ↦ ∏ s, (θ.val s) ^ (m s) := by
    ext θ
    have hp (a : ι) : θ.val a = ∏ s : ι, (θ.val s) ^ (if s = a then 1 else 0) := by
      rw [Finset.prod_eq_single a (fun s _ hsa ↦ by simp [hsa]) (by simp)]
      simp
    conv_lhs => rw [hp i, hp j, hp k, hp l]
    simp_rw [m, pow_add, Finset.prod_mul_distrib]
  rw [hfun]
  exact integral_prod_pow_uniformSphereMeasure_of_odd hr

/-- **Four-index isotropic coordinate moment on `EuclideanSpace ℝ ι`**: for all `i j k l : ι`,
`∫ θ, θ.val i * θ.val j * θ.val k * θ.val l ∂uniformSphereMeasure (EuclideanSpace ℝ ι)` equals
`(δ_{ij} δ_{kl} + δ_{ik} δ_{jl} + δ_{il} δ_{jk}) / (d * (d + 2))` where `d = Fintype.card ι`.
Valid for every finite type `ι` (including empty `ι` and `Fintype.card ι = 1`). -/
theorem integral_coord_four_mul_uniformSphereMeasure {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i j k l : ι) :
    ∫ θ : Metric.sphere (0 : EuclideanSpace ℝ ι) 1,
      θ.val i * θ.val j * θ.val k * θ.val l
      ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ ι) =
      ((if i = j ∧ k = l then (1 : ℝ) else 0) +
        (if i = k ∧ j = l then 1 else 0) +
        (if i = l ∧ j = k then 1 else 0)) /
        ((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) + 2)) := by
  by_cases hij : i = j
  · subst hij
    by_cases hkl : k = l
    · subst hkl
      by_cases hik : i = k
      · subst hik
        have hpow : (fun θ : Metric.sphere (0 : EuclideanSpace ℝ ι) 1 ↦
              θ.val i * θ.val i * θ.val i * θ.val i) =
            fun θ ↦ (θ.val i) ^ 4 := by ext θ; ring
        rw [hpow, integral_coord_pow_four_uniformSphereMeasure i]
        simp only [and_self, ↓reduceIte]
        ring
      · have hsq : (fun θ : Metric.sphere (0 : EuclideanSpace ℝ ι) 1 ↦
              θ.val i * θ.val i * θ.val k * θ.val k) =
            fun θ ↦ (θ.val i) ^ 2 * (θ.val k) ^ 2 := by ext θ; ring
        rw [hsq, integral_coord_sq_mul_coord_sq_uniformSphereMeasure hik]
        simp [hik]
    · by_cases hik : i = k
      · subst hik
        have hodd : Odd ((if i = i then 1 else 0) + (if i = i then 1 else 0) +
            (if i = i then 1 else 0) + (if i = l then 1 else 0)) := by
          simp only [↓reduceIte, hkl, add_zero]
          decide
        rw [integral_four_mul_eq_zero_of_odd i i i l i hodd]
        simp [hkl]
      · rw [integral_four_mul_eq_zero_of_odd i i k l k (by simp [Ne.symm hik, hkl])]
        simp [hik, hkl]
  · by_cases hik : i = k
    · subst hik
      by_cases hjl : j = l
      · subst hjl
        have hsq : (fun θ : Metric.sphere (0 : EuclideanSpace ℝ ι) 1 ↦
              θ.val i * θ.val j * θ.val i * θ.val j) =
            fun θ ↦ (θ.val i) ^ 2 * (θ.val j) ^ 2 := by ext θ; ring
        rw [hsq, integral_coord_sq_mul_coord_sq_uniformSphereMeasure hij]
        simp [hij, Ne.symm hij]
      · rw [integral_four_mul_eq_zero_of_odd i j i l j (by simp [Ne.symm hij, hjl])]
        simp [hij, Ne.symm hij, hjl]
    · by_cases hil : i = l
      · subst hil
        by_cases hjk : j = k
        · subst hjk
          have hsq : (fun θ : Metric.sphere (0 : EuclideanSpace ℝ ι) 1 ↦
                θ.val i * θ.val j * θ.val j * θ.val i) =
              fun θ ↦ (θ.val i) ^ 2 * (θ.val j) ^ 2 := by ext θ; ring
          rw [hsq, integral_coord_sq_mul_coord_sq_uniformSphereMeasure hij]
          simp [hij, Ne.symm hij]
        · rw [integral_four_mul_eq_zero_of_odd i j k i j (by simp [Ne.symm hij, hjk])]
          simp [hij, hik, hjk]
      · rw [integral_four_mul_eq_zero_of_odd i j k l i (by simp [hij, hik, hil])]
        simp [hij, hik, hil]

end CoordinateMonomials

/-! ### 3. Spherical Polynomial Integrals of Orders 2 and 4 -/

section PolynomialMoments

/-- **Second linear moment on `uniformSphereMeasure E`**: for any finite-dimensional real inner
product space `E` of dimension `d = Module.finrank ℝ E` and any `μ : E`,
`∫ θ, ⟪(θ : E), μ⟫ ^ 2 ∂uniformSphereMeasure E = ‖μ‖ ^ 2 / d`. -/
theorem integral_inner_sq_uniformSphereMeasure {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : E) :
    ∫ θ : Metric.sphere (0 : E) 1, ⟪(θ : E), μ⟫_ℝ ^ 2
      ∂TauCeti.Probability.uniformSphereMeasure E =
      ‖μ‖ ^ 2 / (Module.finrank ℝ E : ℝ) := by
  have hfun : (fun θ : Metric.sphere (0 : E) 1 ↦ ⟪(θ : E), μ⟫_ℝ ^ 2) =
      fun θ : Metric.sphere (0 : E) 1 ↦ ⟪μ, (θ : E)⟫_ℝ * ⟪μ, (θ : E)⟫_ℝ := by
    ext θ
    rw [real_inner_comm (θ : E) μ, sq]
  rw [hfun, TauCeti.Probability.integral_inner_mul_inner_uniformSphereMeasure μ μ,
    real_inner_self_eq_norm_sq]

/-- **Second linear moment under surface measure `(volume : Measure E).toSphere`**:
`∫ θ, ⟪(θ : E), μ⟫ ^ 2 ∂(volume : Measure E).toSphere =
  ‖μ‖ ^ 2 * (|(volume : Measure E).toSphere| / d)`. -/
theorem integral_inner_sq_toSphere_volume {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : E) :
    ∫ θ : Metric.sphere (0 : E) 1, ⟪(θ : E), μ⟫_ℝ ^ 2
      ∂(volume : Measure E).toSphere =
      ‖μ‖ ^ 2 * (((volume : Measure E).toSphere Set.univ).toReal /
        (Module.finrank ℝ E : ℝ)) := by
  rw [integral_toSphere_volume_eq, integral_inner_sq_uniformSphereMeasure]
  ring

private lemma integrable_coord_four_mul_uniformSphereMeasure {ι : Type*} [Fintype ι]
    (i j k l : ι) :
    Integrable (fun θ : Metric.sphere (0 : EuclideanSpace ℝ ι) 1 ↦
      θ.val i * θ.val j * θ.val k * θ.val l)
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ ι)) := by
  refine Integrable.of_bound (by fun_prop) 1 (Filter.Eventually.of_forall fun θ ↦ ?_)
  have hle (r : ι) : |θ.val r| ≤ 1 := by
    calc |θ.val r| = ‖θ.val r‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖θ.val‖ := PiLp.norm_apply_le θ.val r
      _ = 1 := norm_eq_of_mem_sphere θ
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul]
  calc |θ.val i| * |θ.val j| * |θ.val k| * |θ.val l|
      ≤ 1 * 1 * 1 * 1 := by gcongr <;> exact hle _
    _ = 1 := by norm_num

private lemma integral_sum_four_mul_uniformSphereMeasure {ι : Type*} [Fintype ι]
    (c : ι → ι → ι → ι → ℝ) :
    ∫ θ : Metric.sphere (0 : EuclideanSpace ℝ ι) 1,
      (∑ i, ∑ j, ∑ k, ∑ l, c i j k l * (θ.val i * θ.val j * θ.val k * θ.val l))
      ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ ι) =
      ((∑ i, ∑ k, c i i k k) + (∑ i, ∑ j, c i j i j) + (∑ i, ∑ j, c i j j i)) /
        ((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) + 2)) := by
  classical
  have hint (i j k l : ι) : Integrable (fun θ : Metric.sphere (0 : EuclideanSpace ℝ ι) 1 ↦
      c i j k l * (θ.val i * θ.val j * θ.val k * θ.val l))
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ ι)) :=
    (integrable_coord_four_mul_uniformSphereMeasure i j k l).const_mul _
  rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
    integrable_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun l _ ↦ hint i j k l]
  simp_rw [integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦
    integrable_finsetSum _ fun l _ ↦ hint _ j k l,
    integral_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun l _ ↦ hint _ _ k l,
    integral_finsetSum _ fun l _ ↦ hint _ _ _ l,
    integral_const_mul, integral_coord_four_mul_uniformSphereMeasure]
  have hterm (i j k l : ι) :
      c i j k l * (((if i = j ∧ k = l then (1 : ℝ) else 0) +
        (if i = k ∧ j = l then 1 else 0) +
        (if i = l ∧ j = k then 1 else 0)) /
        ((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) + 2))) =
        ((if i = j ∧ k = l then c i j k l else 0) +
          (if i = k ∧ j = l then c i j k l else 0) +
          (if i = l ∧ j = k then c i j k l else 0)) /
          ((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) + 2)) := by
    rw [← mul_div_assoc]
    congr 1
    simp only [mul_add, mul_ite, mul_one, mul_zero]
  simp_rw [hterm, ← Finset.sum_div, Finset.sum_add_distrib]
  have hs1 : (∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι,
      if i = j ∧ k = l then c i j k l else 0) =
      ∑ i : ι, ∑ k : ι, c i i k k := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_eq_single i
      (fun j _ hij ↦ Finset.sum_eq_zero fun l _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.1.symm hij)
      (by simp)]
    rw [Finset.sum_eq_single k
      (fun l _ hkl ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.2.symm hkl)
      (fun hk ↦ absurd (Finset.mem_univ _) hk)]
    simp
  have hs2 : (∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι,
      if i = k ∧ j = l then c i j k l else 0) =
      ∑ i : ι, ∑ j : ι, c i j i j := by
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_eq_single i
      (fun k _ hik ↦ Finset.sum_eq_zero fun l _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.1.symm hik)
      (by simp)]
    rw [Finset.sum_eq_single j
      (fun l _ hjl ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.2.symm hjl)
      (fun hj ↦ absurd (Finset.mem_univ _) hj)]
    simp
  have hs3 : (∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι,
      if i = l ∧ j = k then c i j k l else 0) =
      ∑ i : ι, ∑ j : ι, c i j j i := by
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_eq_single j
      (fun k _ hjk ↦ Finset.sum_eq_zero fun l _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.2.symm hjk)
      (by simp)]
    rw [Finset.sum_eq_single i
      (fun l _ hil ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.1.symm hil)
      (fun hi ↦ absurd (Finset.mem_univ _) hi)]
    simp
  rw [hs1, hs2, hs3]

private lemma double_sum_mul_double_sum {ι : Type*} [Fintype ι] (a b : ι → ι → ℝ) :
    (∑ i, ∑ j, a i j) * (∑ k, ∑ l, b k l) =
      ∑ i, ∑ j, ∑ k, ∑ l, a i j * b k l := by
  simp_rw [Finset.sum_mul, Finset.mul_sum]

/-- **Fourth linear moment on `uniformSphereMeasure E`**: for any finite-dimensional real inner
product space `E` of dimension `d = Module.finrank ℝ E` and any `μ : E`,
`∫ θ, ⟪(θ : E), μ⟫ ^ 4 ∂uniformSphereMeasure E = 3 * ‖μ‖ ^ 4 / (d * (d + 2))`. -/
theorem integral_inner_pow_four_uniformSphereMeasure {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : E) :
    ∫ θ : Metric.sphere (0 : E) 1, ⟪(θ : E), μ⟫_ℝ ^ 4
      ∂TauCeti.Probability.uniformSphereMeasure E =
      3 * ‖μ‖ ^ 4 / ((Module.finrank ℝ E : ℝ) * ((Module.finrank ℝ E : ℝ) + 2)) := by
  let b := stdOrthonormalBasis ℝ E
  let f : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) := b.repr
  let g : Metric.sphere (0 : E) 1 →
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) 1 :=
    Subtype.map f (fun x hx ↦ by simpa using hx)
  have hg_meas : Measurable g := f.continuous.measurable.subtype_map _
  have hcont : Continuous
      (fun θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) 1 ↦
        ⟪θ.val, f μ⟫_ℝ ^ 4) := by fun_prop
  have hint := integral_map (μ := TauCeti.Probability.uniformSphereMeasure E)
    hg_meas.aemeasurable hcont.aestronglyMeasurable
  rw [f.map_uniformSphereMeasure] at hint
  have hcoe : (fun θ : Metric.sphere (0 : E) 1 ↦ ⟪(g θ).val, f μ⟫_ℝ ^ 4) =
      fun θ : Metric.sphere (0 : E) 1 ↦ ⟪(θ : E), μ⟫_ℝ ^ 4 := by
    ext θ
    change ⟪f (θ : E), f μ⟫_ℝ ^ 4 = ⟪(θ : E), μ⟫_ℝ ^ 4
    rw [f.inner_map_map]
  rw [hcoe] at hint
  rw [← hint, ← f.norm_map μ]
  set v : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) := f μ
  have hexp (θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) 1) :
      ⟪θ.val, v⟫_ℝ ^ 4 =
        ∑ i, ∑ j, ∑ k, ∑ l,
          (v i * v j * v k * v l) * (θ.val i * θ.val j * θ.val k * θ.val l) := by
    have hin : ⟪θ.val, v⟫_ℝ = ∑ i, θ.val i * v i := by
      simp [PiLp.inner_apply, mul_comm]
    have hsq : (∑ i, θ.val i * v i) ^ 2 = ∑ i, ∑ j, (θ.val i * v i) * (θ.val j * v j) := by
      rw [sq, Finset.sum_mul_sum]
    rw [hin, show (∑ i, θ.val i * v i) ^ 4 =
        ((∑ i, θ.val i * v i) ^ 2) * ((∑ k, θ.val k * v k) ^ 2) by ring,
      hsq, double_sum_mul_double_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
  simp_rw [hexp]
  rw [integral_sum_four_mul_uniformSphereMeasure (fun i j k l ↦ v i * v j * v k * v l)]
  have hnorm_sq : (∑ i, v i * v i) = ‖v‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ (sq (v i)).symm
  have hs1 : (∑ i, ∑ k, v i * v i * v k * v k) = ‖v‖ ^ 4 := by
    calc (∑ i, ∑ k, v i * v i * v k * v k)
        = ∑ i, (v i * v i) * ∑ k, (v k * v k) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ by ring
      _ = (∑ i, v i * v i) * (∑ k, v k * v k) := (Finset.sum_mul _ _ _).symm
      _ = ‖v‖ ^ 4 := by rw [hnorm_sq]; ring
  have hs2 : (∑ i, ∑ j, v i * v j * v i * v j) = ‖v‖ ^ 4 := by
    calc (∑ i, ∑ j, v i * v j * v i * v j)
        = ∑ i, ∑ j, v i * v i * v j * v j := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      _ = ‖v‖ ^ 4 := hs1
  have hs3 : (∑ i, ∑ j, v i * v j * v j * v i) = ‖v‖ ^ 4 := by
    calc (∑ i, ∑ j, v i * v j * v j * v i)
        = ∑ i, ∑ j, v i * v i * v j * v j := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      _ = ‖v‖ ^ 4 := hs1
  rw [hs1, hs2, hs3, Fintype.card_fin]
  ring

/-- **Fourth linear moment under surface measure `(volume : Measure E).toSphere`**:
`∫ θ, ⟪(θ : E), μ⟫ ^ 4 ∂(volume : Measure E).toSphere =
  3 * ‖μ‖ ^ 4 * (|(volume : Measure E).toSphere| / (d * (d + 2)))`. -/
theorem integral_inner_pow_four_toSphere_volume {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : E) :
    ∫ θ : Metric.sphere (0 : E) 1, ⟪(θ : E), μ⟫_ℝ ^ 4
      ∂(volume : Measure E).toSphere =
      3 * ‖μ‖ ^ 4 * (((volume : Measure E).toSphere Set.univ).toReal /
        ((Module.finrank ℝ E : ℝ) * ((Module.finrank ℝ E : ℝ) + 2))) := by
  rw [integral_toSphere_volume_eq, integral_inner_pow_four_uniformSphereMeasure]
  ring

/-- **Squared quadratic-form integral on `uniformSphereMeasure (EuclideanSpace ℝ ι)`**:
for any `Δ : Matrix ι ι ℝ`,
`∫ θ, ⟪θ.val, WithLp.toLp 2 (Δ.mulVec θ.val)⟫ ^ 2 ∂uniformSphereMeasure (EuclideanSpace ℝ ι)` equals
`((∑ i j, Δ i j ^ 2) + (∑ i j, Δ i j * Δ j i) + (Matrix.trace Δ) ^ 2) / (d * (d + 2))` where
`d = Fintype.card ι`. -/
theorem integral_quadForm_sq_uniformSphereMeasure {ι : Type*} [Fintype ι]
    (Δ : Matrix ι ι ℝ) :
    ∫ θ : Metric.sphere (0 : EuclideanSpace ℝ ι) 1,
      ⟪θ.val, WithLp.toLp 2 (Δ.mulVec θ.val)⟫_ℝ ^ 2
      ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ ι) =
      ((∑ i, ∑ j, Δ i j ^ 2) + (∑ i, ∑ j, Δ i j * Δ j i) + (Matrix.trace Δ) ^ 2) /
        ((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) + 2)) := by
  have hexp (θ : Metric.sphere (0 : EuclideanSpace ℝ ι) 1) :
      ⟪θ.val, WithLp.toLp 2 (Δ.mulVec θ.val)⟫_ℝ ^ 2 =
        ∑ i, ∑ j, ∑ k, ∑ l,
          (Δ i j * Δ k l) * (θ.val i * θ.val j * θ.val k * θ.val l) := by
    have hquad : ⟪θ.val, WithLp.toLp 2 (Δ.mulVec θ.val)⟫_ℝ =
        ∑ i, ∑ j, Δ i j * (θ.val i * θ.val j) := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hquad, sq, double_sum_mul_double_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
  simp_rw [hexp]
  rw [integral_sum_four_mul_uniformSphereMeasure (fun i j k l ↦ Δ i j * Δ k l)]
  have htr : (∑ i, ∑ k, Δ i i * Δ k k) = (Matrix.trace Δ) ^ 2 := by
    simp only [Matrix.trace, Matrix.diag, sq]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
  have hfrob : (∑ i, ∑ j, Δ i j * Δ i j) = ∑ i, ∑ j, Δ i j ^ 2 := by
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ (sq (Δ i j)).symm
  rw [htr, hfrob]
  ring

/-- **Symmetric squared quadratic-form integral on `uniformSphereMeasure (EuclideanSpace ℝ ι)`**:
if `Δ.IsSymm`, then
`∫ θ, ⟪θ.val, WithLp.toLp 2 (Δ.mulVec θ.val)⟫ ^ 2 ∂uniformSphereMeasure (EuclideanSpace ℝ ι)` equals
`(2 * (∑ i j, Δ i j ^ 2) + (Matrix.trace Δ) ^ 2) / (d * (d + 2))`. -/
theorem integral_quadForm_sq_uniformSphereMeasure_of_isSymm {ι : Type*} [Fintype ι]
    {Δ : Matrix ι ι ℝ} (hΔ : Δ.IsSymm) :
    ∫ θ : Metric.sphere (0 : EuclideanSpace ℝ ι) 1,
      ⟪θ.val, WithLp.toLp 2 (Δ.mulVec θ.val)⟫_ℝ ^ 2
      ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ ι) =
      (2 * (∑ i, ∑ j, Δ i j ^ 2) + (Matrix.trace Δ) ^ 2) /
        ((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) + 2)) := by
  rw [integral_quadForm_sq_uniformSphereMeasure Δ]
  have hsym : (∑ i, ∑ j, Δ i j * Δ j i) = ∑ i, ∑ j, Δ i j ^ 2 := by
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.IsSymm.apply hΔ j i, sq]
  rw [hsym]
  ring

/-- **Squared quadratic-form integral under `(volume : Measure (EuclideanSpace ℝ ι)).toSphere`**. -/
theorem integral_quadForm_sq_toSphere_volume {ι : Type*} [Fintype ι]
    (Δ : Matrix ι ι ℝ) :
    ∫ θ : Metric.sphere (0 : EuclideanSpace ℝ ι) 1,
      ⟪θ.val, WithLp.toLp 2 (Δ.mulVec θ.val)⟫_ℝ ^ 2
      ∂(volume : Measure (EuclideanSpace ℝ ι)).toSphere =
      ((∑ i, ∑ j, Δ i j ^ 2) + (∑ i, ∑ j, Δ i j * Δ j i) + (Matrix.trace Δ) ^ 2) *
        (((volume : Measure (EuclideanSpace ℝ ι)).toSphere Set.univ).toReal /
          ((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) + 2))) := by
  rw [integral_toSphere_volume_eq, integral_quadForm_sq_uniformSphereMeasure]
  ring

/-- **Symmetric squared quadratic-form integral under
`(volume : Measure (EuclideanSpace ℝ ι)).toSphere`**. -/
theorem integral_quadForm_sq_toSphere_volume_of_isSymm {ι : Type*} [Fintype ι]
    {Δ : Matrix ι ι ℝ} (hΔ : Δ.IsSymm) :
    ∫ θ : Metric.sphere (0 : EuclideanSpace ℝ ι) 1,
      ⟪θ.val, WithLp.toLp 2 (Δ.mulVec θ.val)⟫_ℝ ^ 2
      ∂(volume : Measure (EuclideanSpace ℝ ι)).toSphere =
      (2 * (∑ i, ∑ j, Δ i j ^ 2) + (Matrix.trace Δ) ^ 2) *
        (((volume : Measure (EuclideanSpace ℝ ι)).toSphere Set.univ).toReal /
          ((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) + 2))) := by
  rw [integral_toSphere_volume_eq, integral_quadForm_sq_uniformSphereMeasure_of_isSymm hΔ]
  ring

/-- **Linear-trilinear contraction integral on `uniformSphereMeasure (EuclideanSpace ℝ ι)`**: for
any symmetric `κ : ι → ι → ι → ℝ` (`∀ i j k, κ j i k = κ i j k` and `∀ i j k, κ i k j = κ i j k`)
and `μ : EuclideanSpace ℝ ι`,
`∫ θ, ⟪θ.val, μ⟫ * (∑ i j k, κ i j k * θ.val i * θ.val j * θ.val k) ∂uniformSphereMeasure _`
equals `(3 * ∑ i j, κ i i j * μ j) / (d * (d + 2))` where `d = Fintype.card ι`. -/
theorem integral_inner_mul_trilinear_uniformSphereMeasure {ι : Type*} [Fintype ι]
    (κ : ι → ι → ι → ℝ) (hκ12 : ∀ i j k, κ j i k = κ i j k)
    (hκ23 : ∀ i j k, κ i k j = κ i j k) (μ : EuclideanSpace ℝ ι) :
    ∫ θ : Metric.sphere (0 : EuclideanSpace ℝ ι) 1,
      ⟪θ.val, μ⟫_ℝ * (∑ i, ∑ j, ∑ k, κ i j k * θ.val i * θ.val j * θ.val k)
      ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ ι) =
      (3 * ∑ i, ∑ j, κ i i j * μ j) /
        ((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) + 2)) := by
  have hexp (θ : Metric.sphere (0 : EuclideanSpace ℝ ι) 1) :
      ⟪θ.val, μ⟫_ℝ * (∑ i, ∑ j, ∑ k, κ i j k * θ.val i * θ.val j * θ.val k) =
        ∑ i, ∑ j, ∑ k, ∑ l,
          (κ i j k * μ l) * (θ.val i * θ.val j * θ.val k * θ.val l) := by
    have hin : ⟪θ.val, μ⟫_ℝ = ∑ l, θ.val l * μ l := by
      simp [PiLp.inner_apply, mul_comm]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hin, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ ↦ by ring
  simp_rw [hexp]
  rw [integral_sum_four_mul_uniformSphereMeasure (fun i j k l ↦ κ i j k * μ l)]
  have hs2 : (∑ i, ∑ j, κ i j i * μ j) = ∑ i, ∑ j, κ i i j * μ j := by
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hκ23 i j i]
  have hs3 : (∑ i, ∑ j, κ i j j * μ i) = ∑ i, ∑ j, κ i i j * μ j := by
    refine Eq.trans ?_ Finset.sum_comm
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hκ12 j i j, ← hκ23 j i j]
  rw [hs2, hs3]
  ring

/-- **Linear-trilinear contraction integral under
`(volume : Measure (EuclideanSpace ℝ ι)).toSphere`**. -/
theorem integral_inner_mul_trilinear_toSphere_volume {ι : Type*} [Fintype ι]
    (κ : ι → ι → ι → ℝ) (hκ12 : ∀ i j k, κ j i k = κ i j k)
    (hκ23 : ∀ i j k, κ i k j = κ i j k) (μ : EuclideanSpace ℝ ι) :
    ∫ θ : Metric.sphere (0 : EuclideanSpace ℝ ι) 1,
      ⟪θ.val, μ⟫_ℝ * (∑ i, ∑ j, ∑ k, κ i j k * θ.val i * θ.val j * θ.val k)
      ∂(volume : Measure (EuclideanSpace ℝ ι)).toSphere =
      (3 * ∑ i, ∑ j, κ i i j * μ j) *
        (((volume : Measure (EuclideanSpace ℝ ι)).toSphere Set.univ).toReal /
          ((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) + 2))) := by
  rw [integral_toSphere_volume_eq,
    integral_inner_mul_trilinear_uniformSphereMeasure κ hκ12 hκ23 μ]
  ring

end PolynomialMoments

end ProbabilityTheory

/-! ### 4. Gamma Ratio and Sphere Surface-Area Ratio Asymptotics -/

namespace Real

/-- **Real Tricomi–Erdélyi Gamma ratio limit**: for every shift `α : ℝ`,
`Real.Gamma (x + α) / (Real.Gamma x * x ^ α) → 1` as `x → Filter.atTop`. -/
theorem tendsto_Gamma_add_div_Gamma_mul_rpow (α : ℝ) :
    Filter.Tendsto (fun x : ℝ ↦ Real.Gamma (x + α) / (Real.Gamma x * x ^ α))
      Filter.atTop (nhds 1) := by
  obtain ⟨R, hRpos, C, hCpos, hbound⟩ :=
    Complex.exists_norm_Gamma_add_div_Gamma_mul_cpow_sub_one_le
      (δ := Real.pi / 2) (by positivity) (by linarith [Real.pi_pos]) (α : ℂ)
  rw [Metric.tendsto_atTop]
  intro ε hε
  refine ⟨max (max R 1) (C / ε + 1), fun x hx ↦ ?_⟩
  have hRx : R ≤ x := (le_trans (le_max_left R 1) (le_max_left _ _)).trans hx
  have h1x : 1 ≤ x := (le_trans (le_max_right R 1) (le_max_left _ _)).trans hx
  have hCx : C / ε + 1 ≤ x := (le_max_right _ _).trans hx
  have hx_pos : 0 < x := by linarith
  have harg : |(x : ℂ).arg| ≤ Real.pi - Real.pi / 2 := by
    rw [Complex.arg_ofReal_of_nonneg hx_pos.le, abs_zero]
    linarith [Real.pi_pos]
  have hnorm : R ≤ ‖(x : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_of_nonneg hx_pos.le]
    exact hRx
  have hb := hbound (x : ℂ) harg hnorm
  have hcast : Complex.Gamma ((x : ℂ) + (α : ℂ)) /
      (Complex.Gamma (x : ℂ) * (x : ℂ) ^ (α : ℂ)) - 1 =
      ((Real.Gamma (x + α) / (Real.Gamma x * x ^ α) - 1 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_add, Complex.Gamma_ofReal, Complex.Gamma_ofReal,
      ← Complex.ofReal_cpow hx_pos.le]
    push_cast
    rfl
  rw [hcast, Complex.norm_real, Real.norm_eq_abs, Complex.norm_real,
    Real.norm_of_nonneg hx_pos.le] at hb
  have hCdiv : C / x < ε := by
    rw [div_lt_iff₀ hx_pos]
    have h1 : C / ε < x := by linarith
    have h2 : ε * (C / ε) < ε * x := mul_lt_mul_of_pos_left h1 hε
    rw [mul_div_cancel₀ _ hε.ne'] at h2
    exact h2
  rw [Real.dist_eq]
  exact hb.trans_lt hCdiv

end Real

namespace ProbabilityTheory

section SurfaceAreaAsymptotics

private lemma toSphere_div_roundSphereVolume_eq {d : ℕ} (hd : 1 ≤ d) :
    ((volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere Set.univ).toReal /
      TauCeti.roundSphereVolume d =
      (1 / Real.sqrt Real.pi) *
        (Real.Gamma (((d : ℝ) + 1) / 2) / Real.Gamma ((d : ℝ) / 2)) := by
  rw [toSphere_volume_real_univ d, TauCeti.roundSphereVolume_eq_two_mul_pi_rpow_div_Gamma d]
  have hpi : Real.pi ^ (((d : ℝ) + 1) / 2) = Real.pi ^ ((d : ℝ) / 2) * Real.sqrt Real.pi := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add Real.pi_pos]
    congr 1
    ring
  have hG1 : Real.Gamma ((d : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hG2 : Real.Gamma (((d : ℝ) + 1) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  field_simp [hG1, hG2, (Real.rpow_pos_of_pos Real.pi_pos _).ne',
    (Real.sqrt_pos.mpr Real.pi_pos).ne']
  nlinarith [hpi]

/-- **Lower Gautschi bound on the unit-sphere surface-area ratio**: for every `d ≥ 1`,
`√((d - 1) / (2 * π)) ≤ |(volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere| /
  roundSphereVolume d`. -/
theorem sqrt_sub_one_div_two_pi_le_toSphere_div_roundSphereVolume {d : ℕ} (hd : 1 ≤ d) :
    Real.sqrt (((d : ℝ) - 1) / (2 * Real.pi)) ≤
      ((volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere Set.univ).toReal /
        TauCeti.roundSphereVolume d := by
  rw [toSphere_div_roundSphereVolume_eq hd]
  rcases eq_or_lt_of_le hd with rfl | hd2
  · simp only [Nat.cast_one, sub_self, zero_div, Real.sqrt_zero]
    positivity
  · have hd2_real : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd2
    have hlow := Metric.sqrt_sub_half_le_Gamma_add_half_div_Gamma
      (by linarith : (1 / 2 : ℝ) < (d : ℝ) / 2)
    rw [show (d : ℝ) / 2 + 1 / 2 = ((d : ℝ) + 1) / 2 by ring,
      show (d : ℝ) / 2 - 1 / 2 = ((d : ℝ) - 1) / 2 by ring] at hlow
    calc Real.sqrt (((d : ℝ) - 1) / (2 * Real.pi))
        = (1 / Real.sqrt Real.pi) * Real.sqrt (((d : ℝ) - 1) / 2) := by
          rw [show ((d : ℝ) - 1) / (2 * Real.pi) = (((d : ℝ) - 1) / 2) / Real.pi by ring,
            Real.sqrt_div (by linarith)]
          ring
      _ ≤ (1 / Real.sqrt Real.pi) *
            (Real.Gamma (((d : ℝ) + 1) / 2) / Real.Gamma ((d : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_left hlow (by positivity)

/-- **Uniform positive `√d` lower bound on the unit-sphere surface-area ratio**: for every `d ≥ 1`,
`√(d / (4 * π)) ≤ |(volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere| / roundSphereVolume d`.
-/
theorem sqrt_div_four_pi_le_toSphere_div_roundSphereVolume {d : ℕ} (hd : 1 ≤ d) :
    Real.sqrt ((d : ℝ) / (4 * Real.pi)) ≤
      ((volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere Set.univ).toReal /
        TauCeti.roundSphereVolume d := by
  rcases eq_or_lt_of_le hd with rfl | hd2
  · rw [toSphere_div_roundSphereVolume_eq (le_refl 1)]
    simp only [Nat.cast_one, show ((1 : ℝ) + 1) / 2 = 1 by norm_num, Real.Gamma_one]
    rw [one_div, Real.Gamma_one_half_eq]
    have hpi4 : Real.pi ≤ 4 := Real.pi_lt_four.le
    have hsqrt2 : Real.sqrt Real.pi ≤ 2 := by
      calc Real.sqrt Real.pi ≤ Real.sqrt (2 ^ 2) := Real.sqrt_le_sqrt (by linarith)
        _ = 2 := Real.sqrt_sq two_pos.le
    have hsq_eq : Real.sqrt (4 * Real.pi) = 2 * Real.sqrt Real.pi := by
      rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
        Real.sqrt_sq two_pos.le]
    rw [Real.sqrt_inv, hsq_eq, one_div, ← mul_inv_rev]
    have hpi_sq_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
    refine inv_anti₀ (mul_pos hpi_sq_pos hpi_sq_pos) ?_
    exact mul_le_mul_of_nonneg_right hsqrt2 hpi_sq_pos.le
  · have hd2_real : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd2
    have hcmp : (d : ℝ) / (4 * Real.pi) ≤ ((d : ℝ) - 1) / (2 * Real.pi) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [Real.pi_pos]
    exact (Real.sqrt_le_sqrt hcmp).trans
      (sqrt_sub_one_div_two_pi_le_toSphere_div_roundSphereVolume hd)

/-- **Sharp upper Gautschi bound on the unit-sphere surface-area ratio**: for every `d ≥ 1`,
`|(volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere| / roundSphereVolume d ≤ √(d / (2 * π))`.
-/
theorem toSphere_div_roundSphereVolume_le_sqrt_div_two_pi {d : ℕ} (hd : 1 ≤ d) :
    ((volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere Set.univ).toReal /
      TauCeti.roundSphereVolume d ≤ Real.sqrt ((d : ℝ) / (2 * Real.pi)) := by
  rw [toSphere_div_roundSphereVolume_eq hd]
  have hd_pos : (0 : ℝ) < (d : ℝ) / 2 := by positivity
  have hhigh := Metric.Gamma_add_half_div_Gamma_le_sqrt hd_pos
  rw [show (d : ℝ) / 2 + 1 / 2 = ((d : ℝ) + 1) / 2 by ring] at hhigh
  calc (1 / Real.sqrt Real.pi) *
        (Real.Gamma (((d : ℝ) + 1) / 2) / Real.Gamma ((d : ℝ) / 2))
      ≤ (1 / Real.sqrt Real.pi) * Real.sqrt ((d : ℝ) / 2) :=
        mul_le_mul_of_nonneg_left hhigh (by positivity)
    _ = Real.sqrt ((d : ℝ) / (2 * Real.pi)) := by
        rw [show (d : ℝ) / (2 * Real.pi) = ((d : ℝ) / 2) / Real.pi by ring,
          Real.sqrt_div hd_pos.le]
        ring

/-- **Upper Gautschi bound on the unit-sphere surface-area ratio**: for every `d ≥ 1`,
`|(volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere| / roundSphereVolume d ≤ √(d / π)`. -/
theorem toSphere_div_roundSphereVolume_le_sqrt_div_pi {d : ℕ} (hd : 1 ≤ d) :
    ((volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere Set.univ).toReal /
      TauCeti.roundSphereVolume d ≤ Real.sqrt ((d : ℝ) / Real.pi) := by
  refine (toSphere_div_roundSphereVolume_le_sqrt_div_two_pi hd).trans (Real.sqrt_le_sqrt ?_)
  have hpi : 0 < Real.pi := Real.pi_pos
  rw [div_le_div_iff₀ (by positivity) hpi]
  nlinarith [Nat.cast_nonneg (α := ℝ) d]

/-- **High-dimensional unit-sphere surface-area ratio limit**: as `d → Filter.atTop`,
`(((volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere Set.univ).toReal /
  TauCeti.roundSphereVolume d) / √(d / (2 * π)) → 1`. -/
theorem tendsto_toSphere_volume_div_roundSphereVolume :
    Filter.Tendsto
      (fun d : ℕ ↦
        (((volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere Set.univ).toReal /
          TauCeti.roundSphereVolume d) / Real.sqrt ((d : ℝ) / (2 * Real.pi)))
      Filter.atTop (nhds 1) := by
  have hlim : Filter.Tendsto
      (fun d : ℕ ↦
        Real.Gamma ((d : ℝ) / 2 + 1 / 2) /
          (Real.Gamma ((d : ℝ) / 2) * ((d : ℝ) / 2) ^ (1 / 2 : ℝ)))
      Filter.atTop (nhds 1) :=
    (Real.tendsto_Gamma_add_div_Gamma_mul_rpow (1 / 2)).comp
      (tendsto_natCast_atTop_atTop.atTop_div_const two_pos)
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with d hd
  have hd_pos : (0 : ℝ) < (d : ℝ) / 2 := by positivity
  rw [toSphere_div_roundSphereVolume_eq hd,
    show (d : ℝ) / (2 * Real.pi) = ((d : ℝ) / 2) / Real.pi by ring,
    Real.sqrt_div hd_pos.le]
  have hrpow_eq : ((d : ℝ) / 2) ^ (1 / 2 : ℝ) = Real.sqrt ((d : ℝ) / 2) :=
    (Real.sqrt_eq_rpow _).symm
  have hpi_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hsqrt_ne : Real.sqrt ((d : ℝ) / 2) ≠ 0 := (Real.sqrt_pos.mpr hd_pos).ne'
  rw [hrpow_eq, show (d : ℝ) / 2 + 1 / 2 = ((d : ℝ) + 1) / 2 by ring]
  field_simp [hpi_ne, hsqrt_ne]

end SurfaceAreaAsymptotics

/-! ### 5. Concrete `Fin 2` and `Fin 3` Evaluations and Sharpness Witnesses -/

section ConcreteWitnesses

/-- Concrete surface area witness in `Fin 2`: the unit circle in `EuclideanSpace ℝ (Fin 2)` has
surface measure `2 * π`. -/
theorem toSphere_volume_real_univ_fin_two :
    ((volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere Set.univ).toReal = 2 * Real.pi := by
  rw [toSphere_volume_real_univ 2]
  simp [Real.Gamma_one]

/-- Concrete surface area witness in `Fin 3`: the unit 2-sphere in `EuclideanSpace ℝ (Fin 3)` has
surface measure `4 * π`. -/
theorem toSphere_volume_real_univ_fin_three :
    ((volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere Set.univ).toReal = 4 * Real.pi := by
  rw [toSphere_volume_real_univ 3]
  have hpi : Real.pi ^ ((3 : ℝ) / 2) = Real.pi * Real.sqrt Real.pi := by
    rw [Real.sqrt_eq_rpow]
    conv_rhs => arg 1; rw [← Real.rpow_one Real.pi]
    rw [← Real.rpow_add Real.pi_pos]
    congr 1
    norm_num
  have hΓ : Real.Gamma ((3 : ℝ) / 2) = Real.sqrt Real.pi / 2 := by
    rw [show (3 : ℝ) / 2 = (1 / 2 : ℝ) + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq]
    ring
  rw [Nat.cast_ofNat, hpi, hΓ]
  field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne']
  ring

/-- Concrete fourth-moment witness in `Fin 2` under `(volume : Measure _).toSphere`:
`∫ θ, θ.val 0 ^ 4 ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere = 3 * π / 4`. -/
theorem integral_coord_pow_four_toSphere_volume_fin_two :
    ∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, (θ.val 0) ^ 4
      ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere = 3 * Real.pi / 4 := by
  rw [integral_toSphere_volume_eq, toSphere_volume_real_univ_fin_two,
    integral_coord_pow_four_uniformSphereMeasure (0 : Fin 2), Fintype.card_fin]
  norm_num
  ring

/-- Concrete fourth-moment witness in `Fin 3` under `(volume : Measure _).toSphere`:
`∫ θ, θ.val 0 ^ 4 ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere = 4 * π / 5`. -/
theorem integral_coord_pow_four_toSphere_volume_fin_three :
    ∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, (θ.val 0) ^ 4
      ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere = 4 * Real.pi / 5 := by
  rw [integral_toSphere_volume_eq, toSphere_volume_real_univ_fin_three,
    integral_coord_pow_four_uniformSphereMeasure (0 : Fin 3), Fintype.card_fin]
  norm_num
  ring

/-- Concrete quadratic-form witness in `Fin 3`: for the identity matrix
`1 : Matrix (Fin 3) (Fin 3) ℝ`,
`∫ θ, ⟪θ.val, WithLp.toLp 2 ((1 : Matrix (Fin 3) (Fin 3) ℝ).mulVec θ.val)⟫ ^ 2
  ∂uniformSphereMeasure _` evaluates to `1`. -/
theorem integral_quadForm_sq_uniformSphereMeasure_one_fin_three :
    ∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      ⟪θ.val, WithLp.toLp 2 ((1 : Matrix (Fin 3) (Fin 3) ℝ).mulVec θ.val)⟫_ℝ ^ 2
      ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)) = 1 := by
  rw [integral_quadForm_sq_uniformSphereMeasure_of_isSymm Matrix.isSymm_one]
  simp [Matrix.one_apply]
  norm_num

/-- Sharpness witness for the Gautschi surface-area ratio bounds at `d = 2`: the upper-asymptotic
expression `√(2 / (2 * π)) = 1 / √π` strictly exceeds the `d = 2` ratio
`|(volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere| / roundSphereVolume 2 = 1 / 2` because
`π < 4`. -/
theorem not_sqrt_div_two_pi_le_toSphere_div_roundSphereVolume_fin_two :
    ¬ (Real.sqrt ((2 : ℝ) / (2 * Real.pi)) ≤
      ((volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere Set.univ).toReal /
        TauCeti.roundSphereVolume 2) := by
  rw [toSphere_div_roundSphereVolume_eq (d := 2) (by omega)]
  simp only [Nat.cast_ofNat, show (2 : ℝ) / 2 = 1 by norm_num, Real.Gamma_one, div_one,
    show ((2 : ℝ) + 1) / 2 = (1 / 2 : ℝ) + 1 by norm_num]
  rw [Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
  have hpi_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hval : (1 / Real.sqrt Real.pi) * (1 / 2 * Real.sqrt Real.pi) = 1 / 2 := by
    field_simp [hpi_pos.ne']
  have hsqrt : Real.sqrt ((2 : ℝ) / (2 * Real.pi)) = 1 / Real.sqrt Real.pi := by
    rw [show (2 : ℝ) / (2 * Real.pi) = Real.pi⁻¹ by field_simp, Real.sqrt_inv, one_div]
  rw [hval, hsqrt, not_le]
  have hlt2 : Real.sqrt Real.pi < 2 := by
    calc Real.sqrt Real.pi < Real.sqrt (2 ^ 2) :=
          Real.sqrt_lt_sqrt Real.pi_pos.le (by linarith [Real.pi_lt_four])
      _ = 2 := Real.sqrt_sq two_pos.le
  rw [one_div, one_div, inv_lt_inv₀ two_pos hpi_pos]
  exact hlt2

end ConcreteWitnesses

end ProbabilityTheory
