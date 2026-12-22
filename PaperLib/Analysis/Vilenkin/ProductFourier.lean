module

public import PaperLib.Analysis.Fourier.Vilenkin.System

import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Two-Dimensional Vilenkin Product Fourier Analysis, Square Cylinders, and Bessel Bounds

Two-dimensional product Fourier analysis on `Vilenkin.Group m × Group m` with normalized product
Haar probability measure `Vilenkin.haarProd m hm`: square cylinders `I_n(x) × I_n(y)`, 2D
Vilenkin--Fourier coefficients, rectangular partial sums `S_{M, N}`, Dirichlet kernel convolution,
radix-scale conditional averages, $L^2$ orthogonality, and diagonal radix-frequency Bessel
inequalities on square cylinders. Following F. Schipp, W. R. Wade, P. Simon, and J. Pál,
*Walsh Series: An Introduction to Dyadic Harmonic Analysis* (1990), and F. Weisz, *Summability of
Multi-Dimensional Fourier Series and Hardy Spaces* (2002).

## Main declarations

- `Vilenkin.haarProd`, `Vilenkin.squareCylinder`, `Vilenkin.integral_prod_add_left_eq_self`,
  `Vilenkin.integral_prod_sub_left_eq_self`.
- `Vilenkin.fourierCoeff2D`, `Vilenkin.fourierCoeff2D_tsum`,
  `Vilenkin.fourierCoeff2D_prod_vilenkinFun`,
  `Vilenkin.fourierCoeff2D_eq_zero_of_subset_squareCylinder`.
- `Vilenkin.partialSum2D`, `Vilenkin.partialSum2D_eq_integral_dirichletKernel`,
  `Vilenkin.partialSum2D_radix_eq_setAverage`, `Vilenkin.integral_norm_partialSum2D_radix_le`,
  `Vilenkin.partialSum2D_translate`, `Vilenkin.integral_norm_partialSum2D_translate`.
- `Vilenkin.integral_vilenkinFun2D_mul_conj`, `Vilenkin.integral_norm_partialSum2D_sq_le`,
  `Vilenkin.setIntegral_zeroCylinder_vilenkinFun_mul_conj`,
  `Vilenkin.bessel_diag_radix_squareCylinder`.

## References

* George Tephnadze, *A note on the strong convergence of two-dimensional Walsh-Fourier series*,
  arXiv:1410.7634 (2014) (source licensed under CC-PDDC).
-/

public section

open Filter MeasureTheory Set Topology
open scoped BigOperators ENNReal InnerProductSpace NNReal

namespace Vilenkin

open PaperLib.Vilenkin

/-! ### Section 1: Product Haar measure and square cylinders -/

/-- The normalized product Haar probability measure on `Vilenkin.Group m × Vilenkin.Group m`. -/
noncomputable def haarProd (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) : Measure (Group m × Group m) :=
  (haarMeasure m hm).prod (haarMeasure m hm)

/-- Definitional unfolding of `Vilenkin.haarProd`. -/
theorem haarProd_def (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) :
    haarProd m hm = (haarMeasure m hm).prod (haarMeasure m hm) := by rfl

/-- `Vilenkin.haarProd m hm` is a probability measure on `Group m × Group m`. -/
instance instIsProbabilityMeasureHaarProd (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) :
    IsProbabilityMeasure (haarProd m hm) := by rw [haarProd_def]; infer_instance

private lemma measurableAdd_prod_group (m : ℕ → ℕ) : MeasurableAdd (Group m × Group m) :=
  ⟨fun p₀ ↦ ((measurable_const_add p₀.1).comp measurable_fst).prodMk
      ((measurable_const_add p₀.2).comp measurable_snd),
   fun p₀ ↦ ((measurable_add_const p₀.1).comp measurable_fst).prodMk
      ((measurable_add_const p₀.2).comp measurable_snd)⟩

private lemma measurableNeg_prod_group (m : ℕ → ℕ) : MeasurableNeg (Group m × Group m) :=
  ⟨(measurable_neg.comp measurable_fst).prodMk (measurable_neg.comp measurable_snd)⟩

/-- `Vilenkin.haarProd m hm` is invariant under left addition on `Group m × Group m`. -/
instance instIsAddLeftInvariantHaarProd (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) :
    Measure.IsAddLeftInvariant (haarProd m hm) := by
  let _ : MeasurableAdd (Group m × Group m) := measurableAdd_prod_group m
  refine ⟨fun p₀ ↦ ?_⟩; rw [haarProd_def]
  refine (Measure.prod_eq fun s t hs ht ↦ ?_).symm
  rw [Measure.map_apply (measurable_const_add p₀) (hs.prod ht),
    show (p₀ + ·) ⁻¹' (s ×ˢ t) = ((p₀.1 + ·) ⁻¹' s) ×ˢ ((p₀.2 + ·) ⁻¹' t) from by ext p; simp,
    Measure.prod_prod, measure_preimage_add, measure_preimage_add]

/-- `Vilenkin.haarProd m hm` is invariant under negation on `Group m × Group m`. -/
instance instIsNegInvariantHaarProd (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) :
    (haarProd m hm).IsNegInvariant := by
  let _ : MeasurableNeg (Group m × Group m) := measurableNeg_prod_group m
  refine ⟨?_⟩; rw [Measure.neg_def, haarProd_def]
  refine (Measure.prod_eq fun s t hs ht ↦ ?_).symm
  rw [Measure.map_apply measurable_neg (hs.prod ht),
    show Neg.neg ⁻¹' (s ×ˢ t) = (Neg.neg ⁻¹' s) ×ˢ (Neg.neg ⁻¹' t) from by ext p; simp,
    Measure.prod_prod, Measure.measure_preimage_neg, Measure.measure_preimage_neg]

/-- Left translation invariance of the Bochner integral against `Vilenkin.haarProd m hm`. -/
theorem integral_prod_add_left_eq_self {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) (f : Group m × Group m → E) (p₀ : Group m × Group m) :
    ∫ p, f (p₀ + p) ∂haarProd m hm = ∫ p, f p ∂haarProd m hm := by
  let _ : MeasurableAdd (Group m × Group m) := measurableAdd_prod_group m
  exact MeasureTheory.integral_add_left_eq_self f p₀

/-- Left subtraction invariance of the Bochner integral against `Vilenkin.haarProd m hm`. -/
theorem integral_prod_sub_left_eq_self {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) (f : Group m × Group m → E) (p₀ : Group m × Group m) :
    ∫ p, f (p₀ - p) ∂haarProd m hm = ∫ p, f p ∂haarProd m hm := by
  let _ : MeasurableAdd (Group m × Group m) := measurableAdd_prod_group m
  let _ : MeasurableNeg (Group m × Group m) := measurableNeg_prod_group m
  exact MeasureTheory.integral_sub_left_eq_self f (haarProd m hm) p₀

/-- The `n`-th square cylinder `I_n(p.1) × I_n(p.2)` around `p` in `Group m × Group m`. -/
def squareCylinder (m : ℕ → ℕ) (n : ℕ) (p : Group m × Group m) : Set (Group m × Group m) :=
  cylinder m n p.1 ×ˢ cylinder m n p.2

/-- Definitional unfolding of `Vilenkin.squareCylinder`. -/
theorem squareCylinder_def (m : ℕ → ℕ) (n : ℕ) (p : Group m × Group m) :
    squareCylinder m n p = cylinder m n p.1 ×ˢ cylinder m n p.2 := by rfl

/-- The zero-centered square cylinder equals `zeroCylinder m n ×ˢ zeroCylinder m n`. -/
theorem squareCylinder_zero_eq (m : ℕ → ℕ) (n : ℕ) :
    squareCylinder m n 0 = zeroCylinder m n ×ˢ zeroCylinder m n := by rfl

/-- Membership characterization for `Vilenkin.squareCylinder`. -/
@[simp, grind =]
theorem mem_squareCylinder_iff {m : ℕ → ℕ} {n : ℕ} {p q : Group m × Group m} :
    q ∈ squareCylinder m n p ↔ q.1 ∈ cylinder m n p.1 ∧ q.2 ∈ cylinder m n p.2 := by
  rw [squareCylinder_def, Set.mem_prod]

/-- Every point lies in its own square cylinder `squareCylinder m n p`. -/
theorem mem_squareCylinder_self (m : ℕ → ℕ) (n : ℕ) (p : Group m × Group m) :
    p ∈ squareCylinder m n p :=
  mem_squareCylinder_iff.2 ⟨mem_cylinder_self m n p.1, mem_cylinder_self m n p.2⟩

/-- Every square cylinder `squareCylinder m n p` is measurable in `Group m × Group m`. -/
@[measurability]
theorem measurableSet_squareCylinder (m : ℕ → ℕ) (n : ℕ) (p : Group m × Group m) :
    MeasurableSet (squareCylinder m n p) := by
  rw [squareCylinder_def]
  exact (measurableSet_cylinder m n p.1).prod (measurableSet_cylinder m n p.2)

/-- Product Haar measure of a square cylinder of level `n` is `(radix m n : ℝ≥0∞)⁻¹ ^ 2`. -/
theorem haarProd_squareCylinder {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) (n : ℕ)
    (p : Group m × Group m) :
    haarProd m hm (squareCylinder m n p) = (radix m n : ℝ≥0∞)⁻¹ ^ 2 := by
  rw [haarProd_def, squareCylinder_def, Measure.prod_prod, haarMeasure_cylinder hm n p.1,
    haarMeasure_cylinder hm n p.2, sq]

/-- Real-valued product Haar measure of a square cylinder of level `n` is
`((radix m n : ℝ) ^ 2)⁻¹`. -/
theorem haarProd_real_squareCylinder {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) (n : ℕ)
    (p : Group m × Group m) :
    (haarProd m hm).real (squareCylinder m n p) = ((radix m n : ℝ) ^ 2)⁻¹ := by
  rw [measureReal_def, haarProd_squareCylinder hm n p, ENNReal.toReal_pow, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, inv_pow]

/-! ### Section 2: 2D Vilenkin-Fourier coefficients and rectangular partial sums -/

/-- The `(i, j)`-th 2D Vilenkin--Fourier coefficient of `f : Group m × Group m → ℂ`. -/
noncomputable def fourierCoeff2D (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k)
    (f : Group m × Group m → ℂ) (i j : ℕ) : ℂ :=
  ∫ p, f p * (star (vilenkinFun m i p.1) * star (vilenkinFun m j p.2)) ∂haarProd m hm

/-- Definitional unfolding of `Vilenkin.fourierCoeff2D`. -/
theorem fourierCoeff2D_def (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) (f : Group m × Group m → ℂ)
    (i j : ℕ) : fourierCoeff2D m hm f i j =
      ∫ p, f p * (star (vilenkinFun m i p.1) * star (vilenkinFun m j p.2)) ∂haarProd m hm := by
  rfl

private lemma measurable_prod_vilenkinFun (m : ℕ → ℕ) (i j : ℕ) :
    Measurable fun p : Group m × Group m ↦ vilenkinFun m i p.1 * vilenkinFun m j p.2 :=
  ((measurable_vilenkinFun m i).comp measurable_fst).mul
    ((measurable_vilenkinFun m j).comp measurable_snd)

private lemma memLp_prod_vilenkinFun {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) (i j : ℕ) (q : ℝ≥0∞) :
    MemLp (fun p : Group m × Group m ↦ vilenkinFun m i p.1 * vilenkinFun m j p.2) q
      (haarProd m hm) :=
  MemLp.of_bound (measurable_prod_vilenkinFun m i j).aestronglyMeasurable 1
    (ae_of_all _ fun p ↦ by rw [norm_mul, norm_vilenkinFun, norm_vilenkinFun, one_mul])

private lemma integrable_mul_star_prod_vilenkinFun {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    {f : Group m × Group m → ℂ} (hf : Integrable f (haarProd m hm)) (i j : ℕ) :
    Integrable (fun p ↦ f p * (star (vilenkinFun m i p.1) * star (vilenkinFun m j p.2)))
      (haarProd m hm) :=
  hf.mul_bdd (c := 1) (((continuous_star (R := ℂ)).measurable.comp
      ((measurable_vilenkinFun m i).comp measurable_fst)).mul
    ((continuous_star (R := ℂ)).measurable.comp
      ((measurable_vilenkinFun m j).comp measurable_snd))).aestronglyMeasurable
    (ae_of_all _ fun p ↦ by simp [norm_vilenkinFun])

/-- The 2D Vilenkin--Fourier coefficients of `0` vanish. -/
@[simp]
theorem fourierCoeff2D_zero (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) (i j : ℕ) :
    fourierCoeff2D m hm 0 i j = 0 := by simp [fourierCoeff2D_def]

/-- Almost-everywhere congruence for `Vilenkin.fourierCoeff2D`. -/
theorem fourierCoeff2D_congr_ae {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    {f g : Group m × Group m → ℂ} (hfg : f =ᵐ[haarProd m hm] g) (i j : ℕ) :
    fourierCoeff2D m hm f i j = fourierCoeff2D m hm g i j := by
  simp only [fourierCoeff2D_def]; exact integral_congr_ae (hfg.mono fun _ hx ↦ by simp [hx])

/-- Additivity of 2D Vilenkin--Fourier coefficients on integrable functions. -/
theorem fourierCoeff2D_add {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    {f g : Group m × Group m → ℂ} (hf : Integrable f (haarProd m hm))
    (hg : Integrable g (haarProd m hm)) (i j : ℕ) :
    fourierCoeff2D m hm (f + g) i j = fourierCoeff2D m hm f i j + fourierCoeff2D m hm g i j := by
  simp only [fourierCoeff2D_def, Pi.add_apply, add_mul]
  exact integral_add (integrable_mul_star_prod_vilenkinFun hm hf i j)
    (integrable_mul_star_prod_vilenkinFun hm hg i j)

/-- Subtraction of 2D Vilenkin--Fourier coefficients on integrable functions. -/
theorem fourierCoeff2D_sub {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    {f g : Group m × Group m → ℂ} (hf : Integrable f (haarProd m hm))
    (hg : Integrable g (haarProd m hm)) (i j : ℕ) :
    fourierCoeff2D m hm (f - g) i j = fourierCoeff2D m hm f i j - fourierCoeff2D m hm g i j := by
  simp only [fourierCoeff2D_def, Pi.sub_apply, sub_mul]
  exact integral_sub (integrable_mul_star_prod_vilenkinFun hm hf i j)
    (integrable_mul_star_prod_vilenkinFun hm hg i j)

/-- Scalar homogeneity of 2D Vilenkin--Fourier coefficients. -/
theorem fourierCoeff2D_smul (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) (c : ℂ)
    (f : Group m × Group m → ℂ) (i j : ℕ) :
    fourierCoeff2D m hm (c • f) i j = c * fourierCoeff2D m hm f i j := by
  simp only [fourierCoeff2D_def, Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul]

/-- Bound `‖fourierCoeff2D m hm f i j‖ ≤ ∫ p, ‖f p‖ ∂haarProd m hm`. -/
theorem norm_fourierCoeff2D_le (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k)
    (f : Group m × Group m → ℂ) (i j : ℕ) :
    ‖fourierCoeff2D m hm f i j‖ ≤ ∫ p, ‖f p‖ ∂haarProd m hm := by
  rw [fourierCoeff2D_def]
  refine (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (ae_of_all _ fun p ↦ ?_))
  dsimp only; simp only [norm_mul, norm_star, norm_vilenkinFun, mul_one]

/-- Termwise exchange of `fourierCoeff2D` with an $L^1$-convergent countable series. -/
theorem fourierCoeff2D_tsum {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) {ι : Type*} [Countable ι]
    {g : ι → Group m × Group m → ℂ} (hg_int : ∀ k, Integrable (g k) (haarProd m hm))
    (hg_sum : Summable fun k ↦ ∫ p, ‖g k p‖ ∂haarProd m hm) (i j : ℕ) :
    fourierCoeff2D m hm (fun p ↦ ∑' k, g k p) i j = ∑' k, fourierCoeff2D m hm (g k) i j := by
  have hnorm_sum : ∑' k, eLpNorm (g k) 1 (haarProd m hm) ≠ ∞ := by
    simp_rw [fun k ↦ eLpNorm_one_eq_lintegral_eNorm (hg_int k).aestronglyMeasurable,
      ← fun k ↦ ofReal_integral_norm_eq_lintegral_eNorm (hg_int k)]
    exact hg_sum.tsum_ofReal_ne_top
  have hae_mul : (fun p ↦ (∑' k, g k p) * (star (vilenkinFun m i p.1) *
      star (vilenkinFun m j p.2))) =ᵐ[haarProd m hm] fun p ↦ ∑' k, g k p *
        (star (vilenkinFun m i p.1) * star (vilenkinFun m j p.2)) :=
    (MeasureTheory.summable_norm_of_tsum_eLpNorm_ne_top (μ := haarProd m hm) le_rfl
      hnorm_sum).mono fun _ hp ↦ ((Summable.of_norm hp).tsum_mul_right _).symm
  have hF_sum : Summable fun k ↦ ∫ p, ‖g k p * (star (vilenkinFun m i p.1) *
      star (vilenkinFun m j p.2))‖ ∂haarProd m hm :=
    hg_sum.congr fun k ↦ integral_congr_ae (ae_of_all _ fun p ↦ by
      dsimp only; simp only [norm_mul, norm_star, norm_vilenkinFun, mul_one])
  simp_rw [fourierCoeff2D_def]
  rw [integral_congr_ae hae_mul, ← integral_tsum_of_summable_integral_norm
    (fun k ↦ integrable_mul_star_prod_vilenkinFun hm (hg_int k) i j) hF_sum]

/-- Factorization of 2D Vilenkin--Fourier coefficients on tensor products `g p.1 * h p.2`. -/
theorem fourierCoeff2D_prod_mul (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) (g h : Group m → ℂ) (i j : ℕ) :
    fourierCoeff2D m hm (fun p ↦ g p.1 * h p.2) i j =
      fourierCoeff m hm g i * fourierCoeff m hm h j := by
  rw [fourierCoeff2D_def, show (fun p : Group m × Group m ↦ (g p.1 * h p.2) *
        (star (vilenkinFun m i p.1) * star (vilenkinFun m j p.2))) =
      fun p ↦ (g p.1 * star (vilenkinFun m i p.1)) * (h p.2 * star (vilenkinFun m j p.2)) from
      funext fun _ ↦ by ring,
    haarProd_def, MeasureTheory.integral_prod_mul (fun x ↦ g x * star (vilenkinFun m i x))
      (fun y ↦ h y * star (vilenkinFun m j y)), fourierCoeff_def, fourierCoeff_def]

/-- The `(i, j)`-th 2D Vilenkin--Fourier coefficient of `\psi_{i'}(x) \psi_{j'}(y)` is
`\delta_{i, i'} \delta_{j, j'}`. -/
theorem fourierCoeff2D_prod_vilenkinFun (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) (i' j' i j : ℕ) :
    fourierCoeff2D m hm (fun p ↦ vilenkinFun m i' p.1 * vilenkinFun m j' p.2) i j =
      if i = i' ∧ j = j' then 1 else 0 := by
  rw [fourierCoeff2D_prod_mul, fourierCoeff_vilenkinFun, fourierCoeff_vilenkinFun]
  rcases eq_or_ne i i' with rfl | hi <;> rcases eq_or_ne j j' with rfl | hj <;> simp [*, Ne.symm]

/-- Vanishing of low-frequency 2D Fourier coefficients (`i < M_N` and `j < M_N`) for mean-zero
functions supported on `squareCylinder m N p₀`. -/
theorem fourierCoeff2D_eq_zero_of_subset_squareCylinder {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    {N : ℕ} {p₀ : Group m × Group m} {f : Group m × Group m → ℂ}
    (hsupp : ∀ p ∉ squareCylinder m N p₀, f p = 0)
    (hmean : ∫ p, f p ∂haarProd m hm = 0) {i j : ℕ} (hi : i < radix m N) (hj : j < radix m N) :
    fourierCoeff2D m hm f i j = 0 := by
  have heq : (fun p ↦ f p * (star (vilenkinFun m i p.1) * star (vilenkinFun m j p.2))) =
      fun p ↦ (star (vilenkinFun m i p₀.1) * star (vilenkinFun m j p₀.2)) * f p := by
    ext p; by_cases hp : p ∈ squareCylinder m N p₀
    · obtain ⟨h1, h2⟩ := mem_squareCylinder_iff.1 hp
      rw [vilenkinFun_const_on_cylinder hm hi h1, vilenkinFun_const_on_cylinder hm hj h2]; ring
    · rw [hsupp p hp, zero_mul, mul_zero]
  rw [fourierCoeff2D_def, heq, integral_const_mul, hmean, mul_zero]

/-- Translation identity for 2D Vilenkin--Fourier coefficients. -/
theorem fourierCoeff2D_translate (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k)
    (f : Group m × Group m → ℂ) (p₀ : Group m × Group m) (i j : ℕ) :
    fourierCoeff2D m hm (fun q ↦ f (q + p₀)) i j =
      (vilenkinFun m i p₀.1 * vilenkinFun m j p₀.2) * fourierCoeff2D m hm f i j := by
  let h : Group m × Group m → ℂ := fun r ↦
    f r * (star (vilenkinFun m i (r.1 - p₀.1)) * star (vilenkinFun m j (r.2 - p₀.2)))
  have hshift :
      (fun q ↦ f (q + p₀) * (star (vilenkinFun m i q.1) * star (vilenkinFun m j q.2))) =
        fun q ↦ h (p₀ + q) :=
    funext fun q ↦ by
      simp only [h, Prod.fst_add, Prod.snd_add, add_sub_cancel_left, add_comm q p₀]
  have hconst : h = fun r ↦ (vilenkinFun m i p₀.1 * vilenkinFun m j p₀.2) *
      (f r * (star (vilenkinFun m i r.1) * star (vilenkinFun m j r.2))) := by
    ext r; simp only [h, vilenkinFun_sub hm, star_mul, star_star]; ring
  rw [fourierCoeff2D_def, hshift, integral_prod_add_left_eq_self hm h p₀, hconst,
    integral_const_mul, fourierCoeff2D_def]

/-- The `(M, N)`-th rectangular 2D Vilenkin--Fourier partial sum `S_{M, N} f(p)`. -/
noncomputable def partialSum2D (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) (M N : ℕ)
    (f : Group m × Group m → ℂ) (p : Group m × Group m) : ℂ :=
  ∑ i ∈ Finset.range M, ∑ j ∈ Finset.range N,
    fourierCoeff2D m hm f i j * (vilenkinFun m i p.1 * vilenkinFun m j p.2)

/-- Definitional unfolding of `Vilenkin.partialSum2D`. -/
theorem partialSum2D_def (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) (M N : ℕ)
    (f : Group m × Group m → ℂ) (p : Group m × Group m) :
    partialSum2D m hm M N f p = ∑ i ∈ Finset.range M, ∑ j ∈ Finset.range N,
      fourierCoeff2D m hm f i j * (vilenkinFun m i p.1 * vilenkinFun m j p.2) := by rfl

/-- The `(0, N)`-th rectangular partial sum vanishes identically. -/
@[simp]
theorem partialSum2D_zero_left (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) (N : ℕ)
    (f : Group m × Group m → ℂ) (p : Group m × Group m) :
    partialSum2D m hm 0 N f p = 0 := by simp [partialSum2D_def]

/-- The `(M, 0)`-th rectangular partial sum vanishes identically. -/
@[simp]
theorem partialSum2D_zero_right (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) (M : ℕ)
    (f : Group m × Group m → ℂ) (p : Group m × Group m) :
    partialSum2D m hm M 0 f p = 0 := by simp [partialSum2D_def]

/-- Additivity of rectangular 2D partial sums on integrable functions. -/
theorem partialSum2D_add {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) (M N : ℕ)
    {f g : Group m × Group m → ℂ} (hf : Integrable f (haarProd m hm))
    (hg : Integrable g (haarProd m hm)) (p : Group m × Group m) :
    partialSum2D m hm M N (f + g) p = partialSum2D m hm M N f p + partialSum2D m hm M N g p := by
  simp only [partialSum2D_def, fourierCoeff2D_add hm hf hg, add_mul, Finset.sum_add_distrib]

/-- Subtraction of rectangular 2D partial sums on integrable functions. -/
theorem partialSum2D_sub {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) (M N : ℕ)
    {f g : Group m × Group m → ℂ} (hf : Integrable f (haarProd m hm))
    (hg : Integrable g (haarProd m hm)) (p : Group m × Group m) :
    partialSum2D m hm M N (f - g) p = partialSum2D m hm M N f p - partialSum2D m hm M N g p := by
  simp only [partialSum2D_def, fourierCoeff2D_sub hm hf hg, sub_mul, Finset.sum_sub_distrib]

/-- Scalar homogeneity of rectangular 2D partial sums. -/
theorem partialSum2D_smul (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) (M N : ℕ) (c : ℂ)
    (f : Group m × Group m → ℂ) (p : Group m × Group m) :
    partialSum2D m hm M N (c • f) p = c * partialSum2D m hm M N f p := by
  simp only [partialSum2D_def, fourierCoeff2D_smul, mul_assoc, Finset.mul_sum]

/-- Almost-everywhere congruence for `Vilenkin.partialSum2D`. -/
theorem partialSum2D_congr_ae {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) (M N : ℕ)
    {f g : Group m × Group m → ℂ} (hfg : f =ᵐ[haarProd m hm] g) (p : Group m × Group m) :
    partialSum2D m hm M N f p = partialSum2D m hm M N g p := by
  simp only [partialSum2D_def, fourierCoeff2D_congr_ae hm hfg]

/-- Every rectangular partial sum `partialSum2D m hm M N f` is continuous on
`Group m × Group m`. -/
@[fun_prop]
theorem continuous_partialSum2D (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) (M N : ℕ)
    (f : Group m × Group m → ℂ) : Continuous (partialSum2D m hm M N f) := by
  rw [funext (partialSum2D_def m hm M N f)]; fun_prop

/-- Every rectangular partial sum `partialSum2D m hm M N f` is measurable on
`Group m × Group m`. -/
@[fun_prop]
theorem measurable_partialSum2D (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) (M N : ℕ)
    (f : Group m × Group m → ℂ) : Measurable (partialSum2D m hm M N f) := by
  rw [funext (partialSum2D_def m hm M N f)]; fun_prop

/-- Every rectangular partial sum `partialSum2D m hm M N f` is `haarProd m hm`-integrable. -/
theorem integrable_partialSum2D (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) (M N : ℕ)
    (f : Group m × Group m → ℂ) : Integrable (partialSum2D m hm M N f) (haarProd m hm) := by
  rw [funext (partialSum2D_def m hm M N f)]
  exact integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
    ((memLp_prod_vilenkinFun hm i j 1).integrable le_rfl).const_mul _

private lemma measurable_vilenkinFun_sub (m : ℕ → ℕ) (i : ℕ) (x : Group m) :
    Measurable fun q : Group m ↦ vilenkinFun m i (x - q) := by
  simpa only [sub_eq_add_neg, Function.comp_def] using
    (measurable_vilenkinFun m i).comp ((measurable_const_add x).comp measurable_neg)

/-- Convolution representation of 2D rectangular partial sums:
`S_{M, N} f(p) = \int f(q) D_M(p.1 - q.1) D_N(p.2 - q.2)\,d(\mu \times \mu)(q)`. -/
theorem partialSum2D_eq_integral_dirichletKernel {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) (M N : ℕ)
    {f : Group m × Group m → ℂ} (hf : Integrable f (haarProd m hm)) (p : Group m × Group m) :
    partialSum2D m hm M N f p =
      ∫ q, f q * (dirichletKernel m M (p.1 - q.1) * dirichletKernel m N (p.2 - q.2))
        ∂haarProd m hm := by
  have hint_ij : ∀ ij ∈ Finset.range M ×ˢ Finset.range N,
      Integrable (fun q ↦ f q * (vilenkinFun m ij.1 (p.1 - q.1) * vilenkinFun m ij.2 (p.2 - q.2)))
        (haarProd m hm) := fun ij _ ↦
    hf.mul_bdd (c := 1) (((measurable_vilenkinFun_sub m ij.1 p.1).comp measurable_fst).mul
      ((measurable_vilenkinFun_sub m ij.2 p.2).comp measurable_snd)).aestronglyMeasurable
      (ae_of_all _ fun q ↦ by rw [norm_mul, norm_vilenkinFun, norm_vilenkinFun, mul_one])
  have hterm : ∀ i j, fourierCoeff2D m hm f i j * (vilenkinFun m i p.1 * vilenkinFun m j p.2) =
      ∫ q, f q * (vilenkinFun m i (p.1 - q.1) * vilenkinFun m j (p.2 - q.2))
        ∂haarProd m hm := fun i j ↦ by
    rw [fourierCoeff2D_def, ← integral_mul_const]
    exact integral_congr_ae (ae_of_all _ fun q ↦ by
      dsimp only; rw [vilenkinFun_sub hm i p.1 q.1, vilenkinFun_sub hm j p.2 q.2]; ring)
  rw [partialSum2D_def]; simp_rw [hterm]
  rw [← Finset.sum_product' (s := Finset.range M) (t := Finset.range N) (f := fun i j ↦
      ∫ q, f q * (vilenkinFun m i (p.1 - q.1) * vilenkinFun m j (p.2 - q.2)) ∂haarProd m hm),
    ← integral_finsetSum _ hint_ij]
  refine integral_congr_ae (ae_of_all _ fun q ↦ ?_); dsimp only
  rw [Finset.sum_product' (f := fun i j ↦
    f q * (vilenkinFun m i (p.1 - q.1) * vilenkinFun m j (p.2 - q.2)))]
  simp only [dirichletKernel_def, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]

private lemma measurable_sub_group (m : ℕ → ℕ) :
    Measurable fun xy : Group m × Group m ↦ xy.1 - xy.2 :=
  measurable_pi_iff.2 fun k ↦ by
    have : Countable (ZMod (m k)) := by
      rcases eq_or_ne (m k) 0 with hk | hk
      · exact hk ▸ inferInstanceAs (Countable ℤ)
      · have : NeZero (m k) := ⟨hk⟩; infer_instance
    rw [show (fun xy : Group m × Group m ↦ (xy.1 - xy.2) k) =
        (fun ab : ZMod (m k) × ZMod (m k) ↦ ab.1 - ab.2) ∘ fun xy ↦ (xy.1 k, xy.2 k) from rfl]
    exact (measurable_of_countable _).comp (((measurable_pi_apply k).comp measurable_fst).prodMk
      ((measurable_pi_apply k).comp measurable_snd))

private lemma measurable_sub_dirichletKernel (m : ℕ → ℕ) (n : ℕ) :
    Measurable fun xy : Group m × Group m ↦ dirichletKernel m n (xy.1 - xy.2) := by
  have hD : Measurable (dirichletKernel m n) := by
    rw [funext (dirichletKernel_def m n)]
    exact Finset.measurable_sum _ fun k _ ↦ measurable_vilenkinFun m k
  exact hD.comp (measurable_sub_group m)

private lemma norm_dirichletKernel_le_nat (m : ℕ → ℕ) (n : ℕ) (x : Group m) :
    ‖dirichletKernel m n x‖ ≤ (n : ℝ) := by
  rw [dirichletKernel_def]; exact (norm_sum_le _ _).trans (by simp [norm_vilenkinFun])

/-- $L^1$ convolution bound for rectangular 2D partial sums:
`∫ ‖S_{M, N} f‖ ≤ (∫ ‖f‖) * (∫ ‖D_M‖) * (∫ ‖D_N‖)`. -/
theorem integral_norm_partialSum2D_le {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) (M N : ℕ)
    {f : Group m × Group m → ℂ} (hf : Integrable f (haarProd m hm)) :
    ∫ p, ‖partialSum2D m hm M N f p‖ ∂haarProd m hm ≤
      (∫ p, ‖f p‖ ∂haarProd m hm) *
        ((∫ x, ‖dirichletKernel m M x‖ ∂haarMeasure m hm) *
          ∫ y, ‖dirichletKernel m N y‖ ∂haarMeasure m hm) := by
  let μ := haarMeasure m hm; let μ₂ := haarProd m hm
  let K : Group m × Group m → Group m × Group m → ℝ := fun p q ↦
    ‖dirichletKernel m M (p.1 - q.1)‖ * ‖dirichletKernel m N (p.2 - q.2)‖
  have hpt : ∀ p, ‖partialSum2D m hm M N f p‖ ≤ ∫ q, ‖f q‖ * K p q ∂μ₂ := fun p ↦ by
    rw [partialSum2D_eq_integral_dirichletKernel hm M N hf p]
    exact (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (ae_of_all _ fun q ↦ by
      dsimp only [K]; rw [norm_mul, norm_mul]))
  have hm_kern : Measurable (Function.uncurry K) :=
    (((measurable_sub_dirichletKernel m M).comp ((measurable_fst.comp measurable_fst).prodMk
      (measurable_fst.comp measurable_snd))).norm).mul
      (((measurable_sub_dirichletKernel m N).comp ((measurable_snd.comp measurable_fst).prodMk
        (measurable_snd.comp measurable_snd))).norm)
  have hint_prod : Integrable (Function.uncurry fun p q ↦ ‖f q‖ * K p q) (μ₂.prod μ₂) := by
    refine ((hf.norm.const_mul ((M : ℝ) * (N : ℝ))).comp_snd μ₂).mono'
      (hf.aestronglyMeasurable.norm.comp_snd.mul hm_kern.aestronglyMeasurable)
      (ae_of_all _ fun pq ↦ ?_)
    change ‖‖f pq.2‖ * K pq.1 pq.2‖ ≤ (M : ℝ) * (N : ℝ) * ‖f pq.2‖
    rw [Real.norm_of_nonneg (by positivity), mul_comm (‖f pq.2‖)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul (norm_dirichletKernel_le_nat m M _)
      (norm_dirichletKernel_le_nat m N _) (norm_nonneg _) (Nat.cast_nonneg _)) (norm_nonneg _)
  have hshift : ∀ n (z : Group m),
      ∫ x, ‖dirichletKernel m n (x - z)‖ ∂μ = ∫ x, ‖dirichletKernel m n x‖ ∂μ := fun n z ↦ by
    simpa only [sub_eq_add_neg, add_comm] using
      integral_add_left_eq_self hm (fun x ↦ ‖dirichletKernel m n x‖) (-z)
  refine (integral_mono (integrable_partialSum2D m hm M N f).norm
    hint_prod.integral_prod_left hpt).trans_eq ?_
  dsimp only [Function.uncurry]; rw [integral_integral_swap hint_prod]
  refine (integral_congr_ae (ae_of_all _ fun q ↦ ?_)).trans (integral_mul_const _ _)
  dsimp only [K, μ₂]; rw [integral_const_mul, haarProd_def,
    MeasureTheory.integral_prod_mul (fun x ↦ ‖dirichletKernel m M (x - q.1)‖)
      (fun y ↦ ‖dirichletKernel m N (y - q.2)‖), hshift M q.1, hshift N q.2]

private lemma sub_mem_zeroCylinder_iff_mem_cylinder (m : ℕ → ℕ) (k : ℕ) (x y : Group m) :
    x - y ∈ zeroCylinder m k ↔ y ∈ cylinder m k x := by
  rw [mem_cylinder_iff_sub_mem_zeroCylinder]
  exact ⟨fun h ↦ by simpa using neg_mem_zeroCylinder h,
    fun h ↦ by simpa using neg_mem_zeroCylinder h⟩

/-- Conditional expectation / square-cylinder average identity for radix-scale 2D partial sums:
`S_{M_k, M_k} f(p) = M_k^2 ∫_{I_k(p.1) × I_k(p.2)} f(q)\,d(\mu \times \mu)(q)`. -/
theorem partialSum2D_radix_eq_setAverage {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) (k : ℕ)
    {f : Group m × Group m → ℂ} (hf : Integrable f (haarProd m hm)) (p : Group m × Group m) :
    partialSum2D m hm (radix m k) (radix m k) f p =
      (radix m k : ℂ) ^ 2 * ∫ q in squareCylinder m k p, f q ∂haarProd m hm := by
  rw [partialSum2D_eq_integral_dirichletKernel hm (radix m k) (radix m k) hf p]
  have hpt : (fun q ↦ f q * (dirichletKernel m (radix m k) (p.1 - q.1) *
        dirichletKernel m (radix m k) (p.2 - q.2))) =
      (squareCylinder m k p).indicator fun q ↦ (radix m k : ℂ) ^ 2 * f q := by
    ext q; rw [dirichletKernel_radix hm k (p.1 - q.1), dirichletKernel_radix hm k (p.2 - q.2)]
    by_cases hq : q ∈ squareCylinder m k p
    · obtain ⟨h1, h2⟩ := mem_squareCylinder_iff.1 hq
      simp only [Set.indicator_of_mem hq,
        Set.indicator_of_mem ((sub_mem_zeroCylinder_iff_mem_cylinder m k p.1 q.1).2 h1),
        Set.indicator_of_mem ((sub_mem_zeroCylinder_iff_mem_cylinder m k p.2 q.2).2 h2)]; ring
    · simp only [Set.indicator_of_notMem hq]
      rcases not_and_or.1 (mt mem_squareCylinder_iff.2 hq) with hq' | hq' <;>
        simp [Set.indicator_of_notMem (mt (sub_mem_zeroCylinder_iff_mem_cylinder m k _ _).1 hq')]
  rw [hpt, integral_indicator (measurableSet_squareCylinder m k p), integral_const_mul]

/-- $L^1$ contraction of radix-scale 2D partial sums `S_{M_k, M_k}`. -/
theorem integral_norm_partialSum2D_radix_le {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) (k : ℕ)
    {f : Group m × Group m → ℂ} (hf : Integrable f (haarProd m hm)) :
    ∫ p, ‖partialSum2D m hm (radix m k) (radix m k) f p‖ ∂haarProd m hm ≤
      ∫ p, ‖f p‖ ∂haarProd m hm := by
  simpa [integral_norm_dirichletKernel_radix hm k] using
    integral_norm_partialSum2D_le hm (radix m k) (radix m k) hf

/-- Translation equivariance of rectangular 2D partial sums:
`S_{M, N}(f(· + p₀))(p) = S_{M, N} f(p + p₀)`. -/
theorem partialSum2D_translate (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) (M N : ℕ)
    (f : Group m × Group m → ℂ) (p₀ p : Group m × Group m) :
    partialSum2D m hm M N (fun q ↦ f (q + p₀)) p = partialSum2D m hm M N f (p + p₀) := by
  simp only [partialSum2D_def]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
    rw [fourierCoeff2D_translate m hm f p₀ i j, Prod.fst_add, Prod.snd_add,
      vilenkinFun_add hm i p.1 p₀.1, vilenkinFun_add hm j p.2 p₀.2]; ring

/-- Translation invariance of the $L^1$ norm of rectangular 2D partial sums:
`∫ ‖S_{M, N}(f(· + p₀))‖ = ∫ ‖S_{M, N} f‖`. -/
theorem integral_norm_partialSum2D_translate (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) (M N : ℕ)
    (f : Group m × Group m → ℂ) (p₀ : Group m × Group m) :
    ∫ p, ‖partialSum2D m hm M N (fun q ↦ f (q + p₀)) p‖ ∂haarProd m hm =
      ∫ p, ‖partialSum2D m hm M N f p‖ ∂haarProd m hm := by
  rw [show (fun p ↦ ‖partialSum2D m hm M N (fun q ↦ f (q + p₀)) p‖) =
      fun p ↦ ‖partialSum2D m hm M N f (p₀ + p)‖ from
    funext fun p ↦ by rw [partialSum2D_translate, add_comm p₀ p]]
  exact integral_prod_add_left_eq_self hm (fun p ↦ ‖partialSum2D m hm M N f p‖) p₀

/-! ### Section 3: 2D $L^2$ orthogonality and Bessel inequalities -/

/-- $L^2(G_m \times G_m)$ orthonormality of the 2D tensor Vilenkin system. -/
theorem integral_vilenkinFun2D_mul_conj (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) (i₁ j₁ i₂ j₂ : ℕ) :
    ∫ p, (vilenkinFun m i₁ p.1 * vilenkinFun m j₁ p.2) *
        star (vilenkinFun m i₂ p.1 * vilenkinFun m j₂ p.2) ∂haarProd m hm =
      if i₁ = i₂ ∧ j₁ = j₂ then 1 else 0 := by
  rw [show (fun p : Group m × Group m ↦ (vilenkinFun m i₁ p.1 * vilenkinFun m j₁ p.2) *
        star (vilenkinFun m i₂ p.1 * vilenkinFun m j₂ p.2)) = fun p ↦
      (vilenkinFun m i₁ p.1 * star (vilenkinFun m i₂ p.1)) *
        (vilenkinFun m j₁ p.2 * star (vilenkinFun m j₂ p.2)) from
      funext fun _ ↦ by rw [star_mul]; ring,
    haarProd_def, MeasureTheory.integral_prod_mul (fun x ↦ vilenkinFun m i₁ x *
      star (vilenkinFun m i₂ x)) (fun y ↦ vilenkinFun m j₁ y * star (vilenkinFun m j₂ y)),
    integral_vilenkinFun_mul_conj hm i₁ i₂, integral_vilenkinFun_mul_conj hm j₁ j₂]
  by_cases hi : i₁ = i₂ <;> by_cases hj : j₁ = j₂ <;> simp [hi, hj]

private lemma norm_sq_Lp_eq_integral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {F : Lp ℂ 2 μ} {f : α → ℂ} (hF : (F : α → ℂ) =ᵐ[μ] f) :
    ‖F‖ ^ 2 = ∫ a, ‖f a‖ ^ 2 ∂μ := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ) F, L2.inner_def, ← integral_re (L2.integrable_inner F F)]
  refine integral_congr_ae ?_; filter_upwards [hF] with a ha; rw [ha, inner_self_eq_norm_sq]

private lemma coeFn_sum_smul {ι α : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) (c : ι → ℂ) (v : ι → Lp ℂ 2 μ) (φ : ι → α → ℂ)
    (hv : ∀ i, (v i : α → ℂ) =ᵐ[μ] φ i) :
    ((∑ i ∈ s, c i • v i : Lp ℂ 2 μ) : α → ℂ) =ᵐ[μ] fun a ↦ ∑ i ∈ s, c i * φ i a := by
  classical
  induction s using Finset.induction_on with
  | empty => filter_upwards [Lp.coeFn_zero ℂ 2 μ] with a ha; simpa using ha
  | @insert i s hi ih =>
    filter_upwards [Lp.coeFn_add (c i • v i) (∑ j ∈ s, c j • v j),
      Lp.coeFn_smul (c i) (v i), hv i, ih] with a hadd hsmul hvi hs
    simp only [Finset.sum_insert hi, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      at hadd hsmul hs ⊢
    rw [hadd, hsmul, hvi, hs]

private lemma orthonormal_of_coeFn_integral {ι α : Type*} [DecidableEq ι] [MeasurableSpace α]
    {μ : Measure α} (v : ι → Lp ℂ 2 μ) (φ : ι → α → ℂ) (hv : ∀ i, (v i : α → ℂ) =ᵐ[μ] φ i)
    (horth : ∀ i j, ∫ a, φ i a * star (φ j a) ∂μ = if i = j then 1 else 0) :
    Orthonormal ℂ v := by
  refine (orthonormal_iff_ite (𝕜 := ℂ)).2 fun i j ↦ ?_; rw [L2.inner_def]
  have hae : (fun a ↦ ⟪(v i a : ℂ), (v j a : ℂ)⟫_ℂ) =ᵐ[μ] fun a ↦ φ j a * star (φ i a) := by
    filter_upwards [hv i, hv j] with a hi hj
    rw [hi, hj, RCLike.inner_apply, Complex.star_def, mul_comm]
  rw [integral_congr_ae hae, horth j i]; by_cases hij : i = j <;> simp [hij, eq_comm]

private noncomputable def basisLp (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) (ij : ℕ × ℕ) :
    Lp ℂ 2 (haarProd m hm) :=
  (memLp_prod_vilenkinFun hm ij.1 ij.2 2).toLp
    (fun p ↦ vilenkinFun m ij.1 p.1 * vilenkinFun m ij.2 p.2)

private lemma coeFn_basisLp (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) (ij : ℕ × ℕ) :
    (basisLp m hm ij : Group m × Group m → ℂ) =ᵐ[haarProd m hm]
      fun p ↦ vilenkinFun m ij.1 p.1 * vilenkinFun m ij.2 p.2 :=
  (memLp_prod_vilenkinFun hm ij.1 ij.2 2).coeFn_toLp

private lemma orthonormal_basisLp (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) :
    Orthonormal ℂ (basisLp m hm) :=
  orthonormal_of_coeFn_integral (basisLp m hm)
    (fun ij p ↦ vilenkinFun m ij.1 p.1 * vilenkinFun m ij.2 p.2) (coeFn_basisLp m hm)
    fun ij₁ ij₂ ↦ by simpa [Prod.ext_iff] using
      integral_vilenkinFun2D_mul_conj m hm ij₁.1 ij₁.2 ij₂.1 ij₂.2

/-- Exact $L^2$ norm squared of a rectangular partial sum `partialSum2D m hm M N f`. -/
theorem integral_norm_partialSum2D_sq (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) (M N : ℕ)
    (f : Group m × Group m → ℂ) :
    ∫ p, ‖partialSum2D m hm M N f p‖ ^ 2 ∂haarProd m hm =
      ∑ i ∈ Finset.range M, ∑ j ∈ Finset.range N, ‖fourierCoeff2D m hm f i j‖ ^ 2 := by
  let s := Finset.range M ×ˢ Finset.range N
  let c : ℕ × ℕ → ℂ := fun ij ↦ fourierCoeff2D m hm f ij.1 ij.2
  let F : Lp ℂ 2 (haarProd m hm) := ∑ ij ∈ s, c ij • basisLp m hm ij
  have hF : (F : Group m × Group m → ℂ) =ᵐ[haarProd m hm] partialSum2D m hm M N f :=
    (coeFn_sum_smul s c (basisLp m hm) _ (coeFn_basisLp m hm)).trans (ae_of_all _ fun p ↦ by
      simp only [partialSum2D_def, s, c]
      exact Finset.sum_product' (s := Finset.range M) (t := Finset.range N)
        (f := fun i j ↦ fourierCoeff2D m hm f i j *
          (vilenkinFun m i p.1 * vilenkinFun m j p.2)))
  rw [← norm_sq_Lp_eq_integral hF, ← inner_self_eq_norm_sq (𝕜 := ℂ) F,
    (orthonormal_basisLp m hm).inner_sum c c s, RCLike.re_to_complex, Complex.re_sum]
  dsimp only [s, c]
  rw [Finset.sum_product' (f := fun i j ↦
    ((starRingEnd ℂ) (fourierCoeff2D m hm f i j) * fourierCoeff2D m hm f i j).re)]
  simp only [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, Complex.ofReal_re]

/-- 2D Bessel inequality for rectangular Fourier coefficients of `f ∈ L^2(haarProd m hm)`. -/
theorem sum_norm_fourierCoeff2D_sq_le {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) (M N : ℕ)
    {f : Group m × Group m → ℂ} (hf : MemLp f 2 (haarProd m hm)) :
    ∑ i ∈ Finset.range M, ∑ j ∈ Finset.range N, ‖fourierCoeff2D m hm f i j‖ ^ 2 ≤
      ∫ p, ‖f p‖ ^ 2 ∂haarProd m hm := by
  have hinner : ∀ ij, ⟪basisLp m hm ij, hf.toLp f⟫_ℂ = fourierCoeff2D m hm f ij.1 ij.2 :=
    fun ij ↦ by
      rw [L2.inner_def, fourierCoeff2D_def]; refine integral_congr_ae ?_
      filter_upwards [coeFn_basisLp m hm ij, hf.coeFn_toLp] with p hp1 hp2
      rw [hp1, hp2, RCLike.inner_apply, Complex.star_def, mul_comm, map_mul (starRingEnd ℂ)]
      ring
  have hbessel := (orthonormal_basisLp m hm).sum_inner_products_le
    (s := Finset.range M ×ˢ Finset.range N) (x := hf.toLp f)
  simp_rw [hinner, Finset.sum_product' (f := fun i j ↦ ‖fourierCoeff2D m hm f i j‖ ^ 2)]
    at hbessel
  exact hbessel.trans_eq (norm_sq_Lp_eq_integral hf.coeFn_toLp)

/-- $L^2$ contraction of rectangular 2D partial sums `S_{M, N}`. -/
theorem integral_norm_partialSum2D_sq_le {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) (M N : ℕ)
    {f : Group m × Group m → ℂ} (hf : MemLp f 2 (haarProd m hm)) :
    ∫ p, ‖partialSum2D m hm M N f p‖ ^ 2 ∂haarProd m hm ≤
      ∫ p, ‖f p‖ ^ 2 ∂haarProd m hm :=
  (integral_norm_partialSum2D_sq m hm M N f).trans_le (sum_norm_fourierCoeff2D_sq_le hm M N hf)

private lemma digit_mul_radix_of_lt {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) (q : ℕ) {N k : ℕ}
    (hk : k < N) : digit m (q * radix m N) k = 0 := by
  have hmpos : ∀ j, 0 < m j := fun j ↦ lt_of_lt_of_le (by omega) (hm j)
  obtain ⟨t, ht⟩ := radix_dvd_of_le m hk
  rw [ht, radix_succ, show q * (m k * radix m k * t) = (q * t * m k) * radix m k from by ring,
    digit_def, Nat.mul_div_cancel _ (radix_pos hmpos k), Nat.mul_mod_left]

private lemma vilenkinFun_mul_radix_of_eq_zero_ge {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) (q N : ℕ)
    {z : Group m} (hz : ∀ k, N ≤ k → z k = 0) : vilenkinFun m (q * radix m N) z = 1 := by
  rw [vilenkinFun_def]; refine Finset.prod_eq_one fun k _ ↦ ?_
  by_cases hk : k < N
  · rw [digit_mul_radix_of_lt hm q hk, pow_zero]
  · rw [show rademacher m k z = 1 by simp [rademacher_def, hz k (Nat.not_lt.1 hk)], one_pow]

private lemma setIntegral_cylinder_eq_zeroCylinder {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) (N : ℕ) (z : Group m) (f : Group m → E) :
    ∫ x in cylinder m N z, f x ∂haarMeasure m hm =
      ∫ y in zeroCylinder m N, f (z + y) ∂haarMeasure m hm := by
  rw [← integral_indicator (measurableSet_cylinder m N z),
    ← integral_indicator (measurableSet_zeroCylinder m N), ← integral_add_left_eq_self hm _ z]
  have hmem : ∀ y, z + y ∈ cylinder m N z ↔ y ∈ zeroCylinder m N := fun y ↦ by
    simp [mem_cylinder_iff, mem_zeroCylinder_iff]
  exact integral_congr_ae (ae_of_all _ fun y ↦ by
    by_cases hy : y ∈ zeroCylinder m N <;> simp [hmem y, hy])

private lemma prod_range_eq_radix (m : ℕ → ℕ) (N : ℕ) :
    ∏ k ∈ Finset.range N, m k = radix m N := by
  induction N with
  | zero => simp
  | succ N ih => rw [Finset.prod_range_succ, ih, radix_succ, mul_comm]

/-- Orthogonality of radix-multiple Vilenkin functions `(ψ_{q M_N})_{q ∈ ℕ}` restricted to the
zero-centered cylinder `zeroCylinder m N`. -/
theorem setIntegral_zeroCylinder_vilenkinFun_mul_conj {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    (N q₁ q₂ : ℕ) :
    ∫ x in zeroCylinder m N,
        vilenkinFun m (q₁ * radix m N) x * star (vilenkinFun m (q₂ * radix m N) x)
        ∂haarMeasure m hm =
      if q₁ = q₂ then (radix m N : ℂ)⁻¹ else 0 := by
  have hmpos : ∀ j, 0 < m j := fun j ↦ lt_of_lt_of_le (by omega) (hm j)
  let _ : ∀ k, NeZero (m k) := fun k ↦ ⟨(hmpos k).ne'⟩
  let g : Group m → ℂ := fun x ↦
    vilenkinFun m (q₁ * radix m N) x * star (vilenkinFun m (q₂ * radix m N) x)
  let embed : (∀ k : Finset.range N, ZMod (m k)) → Group m :=
    fun a ↦ Function.updateFinset (0 : Group m) (Finset.range N) a
  have hg_int : Integrable g (haarMeasure m hm) :=
    ((memLp_vilenkinFun hm (q₁ * radix m N) 1).integrable le_rfl).mul_bdd (c := 1)
      ((continuous_star (R := ℂ)).measurable.comp
        (measurable_vilenkinFun m (q₂ * radix m N))).aestronglyMeasurable
      (ae_of_all _ fun x ↦ by simp [norm_vilenkinFun])
  have hcyl_eq : ∀ a, ∫ x in cylinder m N (embed a), g x ∂haarMeasure m hm =
      ∫ y in zeroCylinder m N, g y ∂haarMeasure m hm := fun a ↦ by
    rw [setIntegral_cylinder_eq_zeroCylinder hm N (embed a) g]
    refine setIntegral_congr_fun (measurableSet_zeroCylinder m N) fun y _ ↦ ?_
    have hem : ∀ k, N ≤ k → embed a k = 0 := fun k hk ↦ by
      simp [embed, Function.updateFinset, show k ∉ Finset.range N by simp [hk]]
    simp only [g, vilenkinFun_add hm, vilenkinFun_mul_radix_of_eq_zero_ge hm q₁ N hem,
      vilenkinFun_mul_radix_of_eq_zero_ge hm q₂ N hem, one_mul]
  have huniv : (Set.univ : Set (Group m)) =
      ⋃ a ∈ (Finset.univ : Finset (∀ k : Finset.range N, ZMod (m k))),
        cylinder m N (embed a) := by
    ext x; simp only [Set.mem_univ, Set.mem_iUnion, Finset.mem_univ, exists_true_left,
      mem_cylinder_iff, true_iff]
    exact ⟨(Finset.range N).restrict x, fun k hk ↦ by
      simp [embed, Function.updateFinset, Finset.mem_range.2 hk]⟩
  have hdisj :
      ((Finset.univ : Finset (∀ k : Finset.range N, ZMod (m k))) : Set _).PairwiseDisjoint
        fun a ↦ cylinder m N (embed a) := fun a₁ _ a₂ _ hne ↦ by
    rcases cylinder_eq_cylinder_or_disjoint m N (embed a₁) (embed a₂) with heq | hd
    · exfalso; apply hne; ext ⟨k, hk'⟩
      have hk := mem_cylinder_iff.1 (heq ▸ mem_cylinder_self m N (embed a₁)) k
        (Finset.mem_range.1 hk')
      simpa [embed, Function.updateFinset, hk'] using hk
    · exact hd
  have hsum : ∫ x, g x ∂haarMeasure m hm =
      (radix m N : ℂ) * ∫ y in zeroCylinder m N, g y ∂haarMeasure m hm := by
    rw [← setIntegral_univ, huniv, integral_biUnion_finset Finset.univ
      (fun _ _ ↦ measurableSet_cylinder m N _) hdisj (fun _ _ ↦ hg_int.integrableOn)]
    simp_rw [hcyl_eq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_pi,
      ZMod.card, Finset.prod_coe_sort (Finset.range N) m, prod_range_eq_radix]
  have horth : ∫ x, g x ∂haarMeasure m hm = if q₁ = q₂ then 1 else 0 := by
    simpa [g, Nat.mul_left_inj (radix_ne_zero hmpos N)] using
      integral_vilenkinFun_mul_conj hm (q₁ * radix m N) (q₂ * radix m N)
  have hres := congrArg ((radix m N : ℂ)⁻¹ * ·) (horth ▸ hsum)
  rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.2 (radix_ne_zero hmpos N)), one_mul] at hres
  rw [← hres]; by_cases hq : q₁ = q₂ <;> simp [hq]

/-- Orthogonality of radix-multiple Vilenkin functions `(ψ_{q M_N})_{q ∈ ℕ}` restricted to any
level-`N` cylinder `cylinder m N z`. -/
theorem setIntegral_cylinder_vilenkinFun_mul_conj {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    (N : ℕ) (z : Group m) (q₁ q₂ : ℕ) :
    ∫ x in cylinder m N z,
        vilenkinFun m (q₁ * radix m N) x * star (vilenkinFun m (q₂ * radix m N) x)
        ∂haarMeasure m hm =
      if q₁ = q₂ then (radix m N : ℂ)⁻¹ else 0 := by
  rw [setIntegral_cylinder_eq_zeroCylinder]
  have hpt : (fun y ↦ vilenkinFun m (q₁ * radix m N) (z + y) *
        star (vilenkinFun m (q₂ * radix m N) (z + y))) = fun y ↦
      (vilenkinFun m (q₁ * radix m N) z * star (vilenkinFun m (q₂ * radix m N) z)) *
        (vilenkinFun m (q₁ * radix m N) y * star (vilenkinFun m (q₂ * radix m N) y)) :=
    funext fun y ↦ by rw [vilenkinFun_add hm, vilenkinFun_add hm, star_mul]; ring
  rw [hpt, integral_const_mul, setIntegral_zeroCylinder_vilenkinFun_mul_conj hm N q₁ q₂]
  by_cases hq : q₁ = q₂
  · subst hq; simp [star_vilenkinFun_eq_inv, mul_inv_cancel₀ (vilenkinFun_ne_zero _ _ _)]
  · simp [hq]

/-- Diagonal radix-frequency Bessel inequality for functions supported on a square cylinder
`squareCylinder m N p₀`. -/
theorem bessel_diag_radix_squareCylinder {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) {N : ℕ}
    {p₀ : Group m × Group m} {f : Group m × Group m → ℂ}
    (hsupp : ∀ p ∉ squareCylinder m N p₀, f p = 0)
    (hf : MemLp f 2 (haarProd m hm)) (s : Finset ℕ) :
    ∑ q ∈ s, ‖fourierCoeff2D m hm f (q * radix m N) (q * radix m N)‖ ^ 2 ≤
      (radix m N : ℝ)⁻¹ ^ 2 * ∫ p, ‖f p‖ ^ 2 ∂haarProd m hm := by
  have hmpos : ∀ j, 0 < m j := fun j ↦ lt_of_lt_of_le (by omega) (hm j)
  let μ₂ := haarProd m hm; let S := squareCylinder m N p₀
  let φ : ℕ → Group m × Group m → ℂ := fun q ↦ S.indicator fun p ↦ (radix m N : ℂ) *
    (vilenkinFun m (q * radix m N) p.1 * vilenkinFun m (q * radix m N) p.2)
  have hφ : ∀ q, MemLp (φ q) 2 μ₂ := fun q ↦ MemLp.of_bound
    (((measurable_const.mul (measurable_prod_vilenkinFun m _ _)).indicator
      (measurableSet_squareCylinder m N p₀)).aestronglyMeasurable) (radix m N : ℝ)
    (ae_of_all _ fun p ↦ by by_cases hp : p ∈ S <;> simp [φ, hp, norm_vilenkinFun])
  have horth : ∀ q₁ q₂, ∫ p, φ q₁ p * star (φ q₂ p) ∂μ₂ = if q₁ = q₂ then 1 else 0 :=
    fun q₁ q₂ ↦ by
      have hpt : (fun p ↦ φ q₁ p * star (φ q₂ p)) = S.indicator fun p ↦ (radix m N : ℂ) ^ 2 *
          ((vilenkinFun m (q₁ * radix m N) p.1 * star (vilenkinFun m (q₂ * radix m N) p.1)) *
            (vilenkinFun m (q₁ * radix m N) p.2 *
              star (vilenkinFun m (q₂ * radix m N) p.2))) := by
        ext p; by_cases hp : p ∈ S
        · simp [φ, hp]; ring
        · simp [φ, hp]
      dsimp only [μ₂]
      rw [hpt, integral_indicator (measurableSet_squareCylinder m N p₀), integral_const_mul,
        squareCylinder_def m N p₀, haarProd_def, MeasureTheory.setIntegral_prod_mul
          (fun x ↦ vilenkinFun m (q₁ * radix m N) x * star (vilenkinFun m (q₂ * radix m N) x))
          (fun y ↦ vilenkinFun m (q₁ * radix m N) y * star (vilenkinFun m (q₂ * radix m N) y))
          (cylinder m N p₀.1) (cylinder m N p₀.2),
        setIntegral_cylinder_vilenkinFun_mul_conj hm N p₀.1 q₁ q₂,
        setIntegral_cylinder_vilenkinFun_mul_conj hm N p₀.2 q₁ q₂]
      by_cases hq : q₁ = q₂
      · subst hq; simp only [↓reduceIte, sq]
        field_simp [Nat.cast_ne_zero.2 (radix_ne_zero hmpos N)]
      · simp [hq]
  let v : ℕ → Lp ℂ 2 μ₂ := fun q ↦ (hφ q).toLp (φ q)
  have hinner : ∀ q, ⟪v q, hf.toLp f⟫_ℂ =
      (radix m N : ℂ) * fourierCoeff2D m hm f (q * radix m N) (q * radix m N) := fun q ↦ by
    rw [L2.inner_def, fourierCoeff2D_def, ← integral_const_mul]; refine integral_congr_ae ?_
    filter_upwards [(hφ q).coeFn_toLp, hf.coeFn_toLp] with p hp1 hp2
    rw [hp1, hp2, RCLike.inner_apply, Complex.star_def, mul_comm]
    by_cases hp : p ∈ S
    · simp [φ, hp, map_mul (starRingEnd ℂ)]; ring
    · simp [φ, hsupp p hp, hp]
  have hbessel := (orthonormal_of_coeFn_integral v φ (fun q ↦ (hφ q).coeFn_toLp)
    horth).sum_inner_products_le (s := s) (x := hf.toLp f)
  simp_rw [hinner, norm_mul, Complex.norm_natCast, mul_pow, ← Finset.mul_sum] at hbessel
  rw [norm_sq_Lp_eq_integral hf.coeFn_toLp] at hbessel
  have hM := pow_pos (Nat.cast_pos (α := ℝ).2 (radix_pos hmpos N)) 2
  have hscaled := mul_le_mul_of_nonneg_left hbessel (inv_nonneg.2 hM.le)
  rwa [← mul_assoc, inv_mul_cancel₀ hM.ne', one_mul, ← inv_pow] at hscaled

end Vilenkin
