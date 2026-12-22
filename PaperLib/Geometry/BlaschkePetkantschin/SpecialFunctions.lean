module

public import PaperLib.MeasureTheory.Geometric.SubspaceBall
public import TauCeti.Analysis.SpecialFunctions.IncompleteBeta.Basic
public import TauCeti.Geometry.Euclidean.Volume.Sphere

import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Sector

/-!
# Special Functions for Blaschke–Petkantschin Integral Geometry

Euclidean unit-sphere surface areas, unnormalized incomplete beta integrals, quadratic radial
substitutions, elementary half-integer beta evaluations, small-argument asymptotics, and Stirling
Gamma-ratio limits underlying linear-affine Blaschke–Petkantschin formulas and high-dimensional
subspace intersection probabilities:

1. **Euclidean unit-sphere surface area**: `EuclideanSpace.sphereArea` defines
   $\omega_m = 2 \pi^{m/2} / \Gamma(m/2)$ for $m \in \mathbb{N}$ (with $\omega_0 = 0$), identifies
   $\omega_{n+1}$ with `TauCeti.roundSphereVolume n`, proves positivity for $m > 0$, evaluates
   $\omega_0, \omega_1, \omega_2, \omega_3, \omega_4$, establishes the dimension-two recurrence
   $\omega_{m+2} = \frac{2\pi}{m} \omega_m$ and unit-ball bridge $\omega_m = m V_m$, and identifies
   both normalized Euclidean Hausdorff measure `μHE[n - 1]` on the unit sphere and
   `Measure.toSphere` total mass with $\omega_n$ for $n > 0$.
2. **Unnormalized incomplete beta function**: develops additional integral, regularity, evaluation,
   and asymptotic lemmas for `TauCeti.incompleteBeta`
   ($B_x(a, b) = \int_0^x t^{a-1}(1-t)^{b-1}\,dt$), including `Set.Ioo` and `lintegral`
   representations, monotonicity, continuity, and interior derivatives, the quadratic substitution
   $z = \sqrt{t}$ on $(0, c)$ for $c \in [0, 1]$ (with natural-exponent specialization), closed
   forms at $(1, b)$, $(1, 1/2)$, $(3/2, 1/2)$, and $(1, 1)$, the bridge
   $B(m/2, k/2) = 2 \omega_{m+k} / (\omega_m \omega_k)$, and two-sided linear bounds on $[0, 1/2]$
   together with the exact limit $B_x(a, b) / (x^a / a) \to 1$ as $x \to 0^+$.
3. **Stirling Gamma-ratio and sphere-area asymptotics**: derives
   $\Gamma(x + a) / (\Gamma(x) x^a) \to 1$ as $x \to \infty$ from real Stirling remainder bounds,
   and deduces high-dimensional limits for half-integer Gamma ratios and unit-sphere area quotients.

## Main declarations

- `EuclideanSpace.sphereArea`, `EuclideanSpace.sphereArea_def`,
  `EuclideanSpace.sphereArea_zero`, `EuclideanSpace.sphereArea_succ`,
  `EuclideanSpace.sphereArea_pos`, `EuclideanSpace.sphereArea_ne_zero`,
  `EuclideanSpace.sphereArea_nonneg`, `EuclideanSpace.sphereArea_add_two`,
  `EuclideanSpace.sphereArea_eq_mul_unitBallVolume`,
  `EuclideanSpace.unitBallVolume_eq_sphereArea_div`, `EuclideanSpace.sphereArea_one`,
  `EuclideanSpace.sphereArea_two`, `EuclideanSpace.sphereArea_three`,
  `EuclideanSpace.sphereArea_four`
- `EuclideanSpace.euclideanHausdorffMeasure_sphere_eq_ofReal_sphereArea`,
  `EuclideanSpace.euclideanHausdorffMeasure_sphere_toReal_eq_sphereArea`,
  `EuclideanSpace.toSphere_volume_univ_eq_ofReal_sphereArea`,
  `EuclideanSpace.toSphere_volume_real_univ_eq_sphereArea`,
  `EuclideanSpace.euclideanHausdorffMeasure_sphere_euclideanSpace`,
  `EuclideanSpace.toSphere_volume_univ_euclideanSpace`
- `ProbabilityTheory.incompleteBeta_eq_beta_mul_regularizedIncompleteBeta`,
  `ProbabilityTheory.incompleteBeta_eq_setIntegral_Ioo`,
  `ProbabilityTheory.setLIntegral_Ioo_rpow_mul_one_sub_rpow`,
  `ProbabilityTheory.incompleteBeta_nonneg`, `ProbabilityTheory.incompleteBeta_le_beta`,
  `ProbabilityTheory.incompleteBeta_pos`, `ProbabilityTheory.monotoneOn_incompleteBeta`,
  `ProbabilityTheory.strictMonoOn_incompleteBeta`, `ProbabilityTheory.continuous_incompleteBeta`,
  `ProbabilityTheory.hasDerivAt_incompleteBeta`
- `ProbabilityTheory.setIntegral_Ioo_rpow_two_mul_sub_one_mul_one_sub_sq_rpow`,
  `ProbabilityTheory.setLIntegral_Ioo_rpow_two_mul_sub_one_mul_one_sub_sq_rpow`,
  `ProbabilityTheory.setIntegral_Ioo_pow_mul_one_sub_sq_rpow`,
  `ProbabilityTheory.setLIntegral_Ioo_pow_mul_one_sub_sq_rpow`,
  `ProbabilityTheory.incompleteBeta_one_left`,
  `ProbabilityTheory.incompleteBeta_one_one_half`,
  `ProbabilityTheory.incompleteBeta_three_halves_one_half`,
  `ProbabilityTheory.incompleteBeta_one_one`, `ProbabilityTheory.beta_half_natCast`,
  `ProbabilityTheory.incompleteBeta_one_half_natCast`,
  `ProbabilityTheory.min_mul_rpow_div_le_incompleteBeta`,
  `ProbabilityTheory.incompleteBeta_le_max_mul_rpow_div`,
  `ProbabilityTheory.min_one_half_rpow_mul_le_incompleteBeta`,
  `ProbabilityTheory.incompleteBeta_le_max_one_half_rpow_mul`,
  `ProbabilityTheory.tendsto_incompleteBeta_div_rpow_div`
- `Real.tendsto_Gamma_sub_add_one_div_two`,
  `EuclideanSpace.tendsto_sphereArea_div_sphereArea_succ_mul_sqrt`,
  `EuclideanSpace.tendsto_sphereArea_succ_div_sphereArea_sub_div_rpow`

## References

* Emil Dare, Markus Kiderlen, Christoph Thäle, *A Blaschke–Petkantschin formula for linear and
  affine subspaces with application to intersection probabilities*, arXiv:2404.14253 (2024)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace EuclideanSpace

open MeasureTheory Metric Module Set
open scoped ENNReal

section SphereArea

/-- Surface area $\omega_m = 2 \pi^{m/2} / \Gamma(m/2)$ of the $(m - 1)$-dimensional Euclidean unit
sphere $S^{m-1} \subseteq \mathbb{R}^m$, equal to $0$ at $m = 0$ via $\Gamma(0) = 0$. -/
noncomputable def sphereArea (m : ℕ) : ℝ :=
  2 * Real.pi ^ ((m : ℝ) / 2) / Real.Gamma ((m : ℝ) / 2)

/-- Definitional unfolding lemma for `EuclideanSpace.sphereArea`. -/
theorem sphereArea_def (m : ℕ) :
    sphereArea m = 2 * Real.pi ^ ((m : ℝ) / 2) / Real.Gamma ((m : ℝ) / 2) := rfl

/-- At ambient dimension $0$, `EuclideanSpace.sphereArea 0` vanishes. -/
@[simp, grind =]
theorem sphereArea_zero : sphereArea 0 = 0 := by
  simp [sphereArea, Real.Gamma_zero]

/-- For $n \in \mathbb{N}$, `sphereArea (n + 1)` coincides with the round unit $n$-sphere volume
`TauCeti.roundSphereVolume n`. -/
theorem sphereArea_succ (n : ℕ) : sphereArea (n + 1) = TauCeti.roundSphereVolume n := by
  rw [sphereArea_def, TauCeti.roundSphereVolume_eq_two_mul_pi_rpow_div_Gamma, Nat.cast_add,
    Nat.cast_one]

/-- For $m > 0$, the unit-sphere surface area $\omega_m$ is strictly positive. -/
theorem sphereArea_pos {m : ℕ} (hm : 0 < m) : 0 < sphereArea m := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  rw [sphereArea_succ]
  exact TauCeti.roundSphereVolume_pos n

/-- For $m > 0$, the unit-sphere surface area $\omega_m$ is nonzero. -/
theorem sphereArea_ne_zero {m : ℕ} (hm : 0 < m) : sphereArea m ≠ 0 :=
  (sphereArea_pos hm).ne'

/-- The unit-sphere surface area $\omega_m$ is nonnegative for every $m \in \mathbb{N}$. -/
theorem sphereArea_nonneg (m : ℕ) : 0 ≤ sphereArea m := by
  rcases m.eq_zero_or_pos with rfl | hm
  · exact sphereArea_zero.ge
  · exact (sphereArea_pos hm).le

/-- The unit-sphere surface area $\omega_m$ equals $m$ times the $m$-dimensional unit-ball volume
$V_m$ for every $m \in \mathbb{N}$. -/
theorem sphereArea_eq_mul_unitBallVolume (m : ℕ) :
    sphereArea m = (m : ℝ) * unitBallVolume m := by
  rcases m.eq_zero_or_pos with rfl | hm
  · simp
  · have hm2 : ((m : ℝ) / 2) ≠ 0 := by positivity
    have hGamma : Real.Gamma ((m : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
    rw [sphereArea_def, unitBallVolume_def, Real.Gamma_add_one hm2]
    field_simp [hm2, hGamma]

/-- For $m > 0$, the $m$-dimensional unit-ball volume $V_m$ equals $\omega_m / m$. -/
theorem unitBallVolume_eq_sphereArea_div {m : ℕ} (hm : 0 < m) :
    unitBallVolume m = sphereArea m / (m : ℝ) := by
  have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  rw [sphereArea_eq_mul_unitBallVolume, mul_div_cancel_left₀ _ hm']

/-- Dimension-two recurrence $\omega_{m+2} = \frac{2\pi}{m} \omega_m$ for $m > 0$. -/
theorem sphereArea_add_two {m : ℕ} (hm : 0 < m) :
    sphereArea (m + 2) = (2 * Real.pi / (m : ℝ)) * sphereArea m := by
  have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hm2 : ((m : ℝ) / 2) ≠ 0 := by positivity
  have hGamma : Real.Gamma ((m : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have harg : ((m + 2 : ℕ) : ℝ) / 2 = (m : ℝ) / 2 + 1 := by push_cast; ring
  rw [sphereArea_def, sphereArea_def, harg, Real.rpow_add Real.pi_pos, Real.rpow_one,
    Real.Gamma_add_one hm2]
  field_simp [hm', hm2, hGamma]

/-- The unit $0$-sphere $S^0 \subseteq \mathbb{R}^1$ has counting measure $\omega_1 = 2$. -/
@[simp, grind =]
theorem sphereArea_one : sphereArea 1 = 2 := by
  rw [sphereArea_eq_mul_unitBallVolume, Nat.cast_one, unitBallVolume_one, one_mul]

/-- The unit circle $S^1 \subseteq \mathbb{R}^2$ has circumference $\omega_2 = 2\pi$. -/
@[simp, grind =]
theorem sphereArea_two : sphereArea 2 = 2 * Real.pi := by
  rw [sphereArea_eq_mul_unitBallVolume, Nat.cast_ofNat, unitBallVolume_two]

/-- The unit $2$-sphere $S^2 \subseteq \mathbb{R}^3$ has surface area $\omega_3 = 4\pi$. -/
@[simp, grind =]
theorem sphereArea_three : sphereArea 3 = 4 * Real.pi := by
  have h := sphereArea_add_two Nat.one_pos
  rw [sphereArea_one, Nat.cast_one, div_one] at h
  linarith

/-- The unit $3$-sphere $S^3 \subseteq \mathbb{R}^4$ has $3$-dimensional surface area
$\omega_4 = 2\pi^2$. -/
@[simp, grind =]
theorem sphereArea_four : sphereArea 4 = 2 * Real.pi ^ 2 := by
  have h := sphereArea_add_two Nat.two_pos
  rw [sphereArea_two, Nat.cast_ofNat] at h
  linarith

end SphereArea

section SphereMeasureBridge

/-- In any real inner product space $E$ of positive dimension $\dim_{\mathbb{R}} E = n > 0$, the
normalized $(n - 1)$-dimensional Euclidean Hausdorff measure of the unit sphere equals
`ENNReal.ofReal (sphereArea n)`. -/
theorem euclideanHausdorffMeasure_sphere_eq_ofReal_sphereArea {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    {n : ℕ} (hE : Module.finrank ℝ E = n) (hn : 0 < n) :
    μHE[n - 1] (sphere (0 : E) 1) = ENNReal.ofReal (sphereArea n) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one.mpr hn
  rw [Nat.add_sub_cancel, sphereArea_succ]
  exact TauCeti.euclideanHausdorffMeasure_sphere_eq_ofReal_roundSphereVolume hE

/-- Real-valued $(n - 1)$-dimensional Euclidean Hausdorff measure of the unit sphere in a real
inner product space $E$ of positive dimension $\dim_{\mathbb{R}} E = n > 0$. -/
theorem euclideanHausdorffMeasure_sphere_toReal_eq_sphereArea {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    {n : ℕ} (hE : Module.finrank ℝ E = n) (hn : 0 < n) :
    (μHE[n - 1] (sphere (0 : E) 1)).toReal = sphereArea n := by
  rw [euclideanHausdorffMeasure_sphere_eq_ofReal_sphereArea hE hn,
    ENNReal.toReal_ofReal (sphereArea_nonneg n)]

/-- In a finite-dimensional real inner product space $E$ of positive dimension
$\dim_{\mathbb{R}} E = n > 0$, the total mass of `Measure.toSphere volume` equals
`ENNReal.ofReal (sphereArea n)`. -/
theorem toSphere_volume_univ_eq_ofReal_sphereArea {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {n : ℕ} (hE : Module.finrank ℝ E = n) (hn : 0 < n) :
    (volume : Measure E).toSphere univ = ENNReal.ofReal (sphereArea n) := by
  rw [Measure.toSphere_apply_univ, ← TauCeti.euclideanHausdorffMeasure_sphere_zero_one, hE,
    euclideanHausdorffMeasure_sphere_eq_ofReal_sphereArea hE hn]

/-- Real-valued total mass of `Measure.toSphere volume` on a finite-dimensional real inner product
space $E$ of positive dimension $\dim_{\mathbb{R}} E = n > 0$. -/
theorem toSphere_volume_real_univ_eq_sphereArea {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {n : ℕ} (hE : Module.finrank ℝ E = n) (hn : 0 < n) :
    (volume : Measure E).toSphere.real univ = sphereArea n := by
  rw [Measure.real_def, toSphere_volume_univ_eq_ofReal_sphereArea hE hn,
    ENNReal.toReal_ofReal (sphereArea_nonneg n)]

/-- For $n > 0$, the $(n - 1)$-dimensional Euclidean Hausdorff measure of the unit sphere in
`EuclideanSpace ℝ (Fin n)` equals `ENNReal.ofReal (sphereArea n)`. -/
theorem euclideanHausdorffMeasure_sphere_euclideanSpace {n : ℕ} (hn : 0 < n) :
    μHE[n - 1] (sphere (0 : EuclideanSpace ℝ (Fin n)) 1) = ENNReal.ofReal (sphereArea n) :=
  euclideanHausdorffMeasure_sphere_eq_ofReal_sphereArea (finrank_euclideanSpace_fin (𝕜 := ℝ)) hn

/-- For $n > 0$, the total mass of `Measure.toSphere volume` on `EuclideanSpace ℝ (Fin n)` equals
`ENNReal.ofReal (sphereArea n)`. -/
theorem toSphere_volume_univ_euclideanSpace {n : ℕ} (hn : 0 < n) :
    (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere univ =
      ENNReal.ofReal (sphereArea n) :=
  toSphere_volume_univ_eq_ofReal_sphereArea (finrank_euclideanSpace_fin (𝕜 := ℝ)) hn

end SphereMeasureBridge

end EuclideanSpace

namespace ProbabilityTheory

open Filter MeasureTheory Set
open scoped ENNReal Topology

section IncompleteBetaBasic

/-- On $[0, 1]$ with $a, b > 0$, `TauCeti.incompleteBeta a b x` equals
$B(a, b) I_x(a, b)$. -/
theorem incompleteBeta_eq_beta_mul_regularizedIncompleteBeta {a b x : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hx : x ∈ Icc (0 : ℝ) 1) :
    TauCeti.incompleteBeta a b x = beta a b * TauCeti.regularizedIncompleteBeta a b x := by
  rw [TauCeti.regularizedIncompleteBeta_eq_incompleteBeta_div_of_mem_Icc ha hb hx,
    mul_div_cancel₀ _ (beta_pos ha hb).ne']

/-- For $0 \le x$, `TauCeti.incompleteBeta a b x` equals the set integral over
`Set.Ioo 0 x` of $t^{a-1} (1 - t)^{b-1}$. -/
theorem incompleteBeta_eq_setIntegral_Ioo {a b x : ℝ} (hx : 0 ≤ x) :
    TauCeti.incompleteBeta a b x = ∫ t in Ioo (0 : ℝ) x, t ^ (a - 1) * (1 - t) ^ (b - 1) := by
  rw [TauCeti.incompleteBeta_def, intervalIntegral.integral_of_le hx, integral_Ioc_eq_integral_Ioo]

/-- Lower Lebesgue integral form of the incomplete beta integral on `Set.Ioo 0 x` for
$a, b > 0$ and $x \in [0, 1]$. -/
theorem setLIntegral_Ioo_rpow_mul_one_sub_rpow {x a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hx : x ∈ Icc (0 : ℝ) 1) :
    ∫⁻ t in Ioo (0 : ℝ) x, ENNReal.ofReal (t ^ (a - 1) * (1 - t) ^ (b - 1)) =
      ENNReal.ofReal (TauCeti.incompleteBeta a b x) := by
  have hint : IntegrableOn (fun t : ℝ ↦ t ^ (a - 1) * (1 - t) ^ (b - 1)) (Ioo 0 x) volume :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hx.1).mp
      (TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow ha hb)
  have hnn : 0 ≤ᵐ[volume.restrict (Ioo (0 : ℝ) x)]
      fun t : ℝ ↦ t ^ (a - 1) * (1 - t) ^ (b - 1) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact mul_nonneg (Real.rpow_nonneg ht.1.le _) (Real.rpow_nonneg (by linarith [ht.2, hx.2]) _)
  rw [incompleteBeta_eq_setIntegral_Ioo hx.1, ofReal_integral_eq_lintegral_ofReal hint hnn]

/-- For $a, b > 0$ and $x \in [0, 1]$, `TauCeti.incompleteBeta a b x` is nonnegative. -/
theorem incompleteBeta_nonneg {a b x : ℝ} (ha : 0 < a) (hb : 0 < b) (hx : x ∈ Icc (0 : ℝ) 1) :
    0 ≤ TauCeti.incompleteBeta a b x := by
  rw [incompleteBeta_eq_beta_mul_regularizedIncompleteBeta ha hb hx]
  exact mul_nonneg (beta_pos ha hb).le (TauCeti.regularizedIncompleteBeta_nonneg a b x)

/-- For $a, b > 0$ and $x \in [0, 1]$, `TauCeti.incompleteBeta a b x` never exceeds the complete
beta integral `beta a b`. -/
theorem incompleteBeta_le_beta {a b x : ℝ} (ha : 0 < a) (hb : 0 < b) (hx : x ∈ Icc (0 : ℝ) 1) :
    TauCeti.incompleteBeta a b x ≤ beta a b := by
  rw [incompleteBeta_eq_beta_mul_regularizedIncompleteBeta ha hb hx]
  exact mul_le_of_le_one_right (beta_pos ha hb).le (TauCeti.regularizedIncompleteBeta_le_one a b x)

/-- For $a, b > 0$ and $x \in (0, 1]$, `TauCeti.incompleteBeta a b x` is strictly positive. -/
theorem incompleteBeta_pos {a b x : ℝ} (ha : 0 < a) (hb : 0 < b) (hx : x ∈ Ioc (0 : ℝ) 1) :
    0 < TauCeti.incompleteBeta a b x := by
  rw [incompleteBeta_eq_beta_mul_regularizedIncompleteBeta ha hb ⟨hx.1.le, hx.2⟩]
  exact mul_pos (beta_pos ha hb) ((TauCeti.regularizedIncompleteBeta_pos_iff ha hb).mpr hx.1)

/-- For $a, b > 0$, `TauCeti.incompleteBeta a b` is monotone on $[0, 1]$. -/
theorem monotoneOn_incompleteBeta {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    MonotoneOn (TauCeti.incompleteBeta a b) (Icc 0 1) := by
  intro x hx y hy hxy
  rw [incompleteBeta_eq_beta_mul_regularizedIncompleteBeta ha hb hx,
    incompleteBeta_eq_beta_mul_regularizedIncompleteBeta ha hb hy]
  exact mul_le_mul_of_nonneg_left (TauCeti.regularizedIncompleteBeta_monotone a b hxy)
    (beta_pos ha hb).le

/-- For $a, b > 0$, `TauCeti.incompleteBeta a b` is strictly increasing on $[0, 1]$. -/
theorem strictMonoOn_incompleteBeta {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    StrictMonoOn (TauCeti.incompleteBeta a b) (Icc 0 1) := by
  intro x hx y hy hxy
  rw [incompleteBeta_eq_beta_mul_regularizedIncompleteBeta ha hb hx,
    incompleteBeta_eq_beta_mul_regularizedIncompleteBeta ha hb hy]
  exact mul_lt_mul_of_pos_left
    (TauCeti.strictMonoOn_regularizedIncompleteBeta ha hb hx hy hxy) (beta_pos ha hb)

/-- For $a, b > 0$, `TauCeti.incompleteBeta a b` is continuous on $\mathbb{R}$. -/
theorem continuous_incompleteBeta {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Continuous (TauCeti.incompleteBeta a b) := by
  have h : TauCeti.incompleteBeta a b =
      fun x ↦ ∫ t in (0 : ℝ)..x, t ^ (a - 1) * (1 - t) ^ (b - 1) :=
    funext (TauCeti.incompleteBeta_def a b)
  rw [h]
  exact intervalIntegral.continuous_primitive
    (fun _ _ ↦ TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow ha hb) 0

/-- For $a, b > 0$ and $x \in (0, 1)$, `TauCeti.incompleteBeta a b` has derivative
$x^{a-1} (1 - x)^{b-1}$ at $x$. -/
theorem hasDerivAt_incompleteBeta {a b x : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (TauCeti.incompleteBeta a b) (x ^ (a - 1) * (1 - x) ^ (b - 1)) x := by
  have hderiv := ((TauCeti.hasDerivAt_regularizedIncompleteBeta ha hb hx.1 hx.2).const_mul
    (beta a b)).congr_deriv (mul_div_cancel₀ _ (beta_pos ha hb).ne')
  refine hderiv.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
  exact incompleteBeta_eq_beta_mul_regularizedIncompleteBeta ha hb ⟨hy.1.le, hy.2.le⟩

end IncompleteBetaBasic

section QuadraticSubstitution

private lemma image_sq_Ioo {c : ℝ} (hc : 0 ≤ c) :
    (fun z : ℝ ↦ z ^ 2) '' Ioo (0 : ℝ) c = Ioo (0 : ℝ) (c ^ 2) := by
  ext t
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨pow_pos hz.1 2, pow_lt_pow_left₀ hz.2 hz.1.le two_ne_zero⟩
  · intro ht
    refine ⟨Real.sqrt t, ⟨Real.sqrt_pos.mpr ht.1, ?_⟩, Real.sq_sqrt ht.1.le⟩
    exact (Real.sqrt_lt_sqrt ht.1.le ht.2).trans_eq (Real.sqrt_sq hc)

private lemma injOn_sq_Ioo (c : ℝ) : InjOn (fun z : ℝ ↦ z ^ 2) (Ioo (0 : ℝ) c) :=
  fun _ hx _ hy hxy ↦ (sq_eq_sq₀ hx.1.le hy.1.le).mp hxy

private lemma abs_deriv_sq_smul_beta_kernel (a b : ℝ) {z : ℝ} (hz : 0 < z) :
    |2 * z| • ((z ^ 2) ^ (a - 1) * (1 - z ^ 2) ^ (b - 1)) =
      2 * (z ^ (2 * a - 1) * (1 - z ^ 2) ^ (b - 1)) := by
  have hzpow : z * (z ^ 2) ^ (a - 1) = z ^ (2 * a - 1) := by
    calc z * (z ^ 2) ^ (a - 1)
        = z ^ (1 : ℝ) * z ^ (((2 : ℕ) : ℝ) * (a - 1)) := by
            rw [Real.rpow_one, ← Real.rpow_natCast z 2, ← Real.rpow_mul hz.le]
      _ = z ^ (2 * a - 1) := by
            rw [← Real.rpow_add hz]
            congr 1
            push_cast
            ring
  rw [smul_eq_mul, abs_of_pos (by positivity)]
  calc 2 * z * ((z ^ 2) ^ (a - 1) * (1 - z ^ 2) ^ (b - 1))
      = 2 * ((z * (z ^ 2) ^ (a - 1)) * (1 - z ^ 2) ^ (b - 1)) := by ring
    _ = 2 * (z ^ (2 * a - 1) * (1 - z ^ 2) ^ (b - 1)) := by rw [hzpow]

/-- Quadratic substitution $t = z^2$ in the incomplete beta integral: for $c \ge 0$,
$\int_{(0, c)} z^{2a - 1} (1 - z^2)^{b - 1}\,dz = \frac{1}{2} B_{c^2}(a, b)$. -/
theorem setIntegral_Ioo_rpow_two_mul_sub_one_mul_one_sub_sq_rpow {c a b : ℝ} (hc : 0 ≤ c) :
    ∫ z in Ioo (0 : ℝ) c, z ^ (2 * a - 1) * (1 - z ^ 2) ^ (b - 1) =
      (1 / 2) * TauCeti.incompleteBeta a b (c ^ 2) := by
  have hcov := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    (fun z _ ↦ (by simpa using (hasDerivAt_pow 2 z).hasDerivWithinAt :
      HasDerivWithinAt (fun y : ℝ ↦ y ^ 2) (2 * z) (Ioo 0 c) z))
    (injOn_sq_Ioo c) (fun t : ℝ ↦ t ^ (a - 1) * (1 - t) ^ (b - 1))
  rw [image_sq_Ioo hc, ← incompleteBeta_eq_setIntegral_Ioo (sq_nonneg c),
    setIntegral_congr_fun measurableSet_Ioo
      (fun z hz ↦ abs_deriv_sq_smul_beta_kernel a b hz.1),
    integral_const_mul] at hcov
  linarith

/-- Lower Lebesgue integral form of the quadratic substitution $t = z^2$ on `Set.Ioo 0 c` for
$a, b > 0$ and $c \in [0, 1]$. -/
theorem setLIntegral_Ioo_rpow_two_mul_sub_one_mul_one_sub_sq_rpow {c a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : c ∈ Icc (0 : ℝ) 1) :
    ∫⁻ z in Ioo (0 : ℝ) c, ENNReal.ofReal (z ^ (2 * a - 1) * (1 - z ^ 2) ^ (b - 1)) =
      ENNReal.ofReal ((1 / 2) * TauCeti.incompleteBeta a b (c ^ 2)) := by
  have hc_sq : c ^ 2 ∈ Icc (0 : ℝ) 1 := ⟨sq_nonneg c, pow_le_one₀ hc.1 hc.2⟩
  have hint_t : IntegrableOn (fun t : ℝ ↦ t ^ (a - 1) * (1 - t) ^ (b - 1))
      ((fun z : ℝ ↦ z ^ 2) '' Ioo (0 : ℝ) c) volume := by
    rw [image_sq_Ioo hc.1]
    exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hc_sq.1).mp
      (TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow ha hb)
  have hint_2 : IntegrableOn (fun z : ℝ ↦ 2 * (z ^ (2 * a - 1) * (1 - z ^ 2) ^ (b - 1)))
      (Ioo (0 : ℝ) c) volume :=
    ((integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
      (fun z _ ↦ (by simpa using (hasDerivAt_pow 2 z).hasDerivWithinAt :
        HasDerivWithinAt (fun y : ℝ ↦ y ^ 2) (2 * z) (Ioo 0 c) z))
      (injOn_sq_Ioo c) _).mp hint_t).congr_fun
      (fun z hz ↦ abs_deriv_sq_smul_beta_kernel a b hz.1) measurableSet_Ioo
  have hint : IntegrableOn (fun z : ℝ ↦ z ^ (2 * a - 1) * (1 - z ^ 2) ^ (b - 1))
      (Ioo (0 : ℝ) c) volume :=
    IntegrableOn.congr_fun (hint_2.const_mul (1 / 2 : ℝ)) (fun _ _ ↦ by ring) measurableSet_Ioo
  have hnn : 0 ≤ᵐ[volume.restrict (Ioo (0 : ℝ) c)]
      fun z : ℝ ↦ z ^ (2 * a - 1) * (1 - z ^ 2) ^ (b - 1) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
    have hz1 : z ^ 2 ≤ 1 := (pow_le_pow_left₀ hz.1.le hz.2.le 2).trans hc_sq.2
    exact mul_nonneg (Real.rpow_nonneg hz.1.le _) (Real.rpow_nonneg (by linarith) _)
  rw [← setIntegral_Ioo_rpow_two_mul_sub_one_mul_one_sub_sq_rpow hc.1,
    ofReal_integral_eq_lintegral_ofReal hint hnn]

/-- Natural-exponent specialization of the quadratic beta substitution: for $q \in \mathbb{N}$
and $c \ge 0$,
$\int_{(0, c)} z^q (1 - z^2)^{b - 1}\,dz = \frac{1}{2} B_{c^2}(\frac{q + 1}{2}, b)$. -/
theorem setIntegral_Ioo_pow_mul_one_sub_sq_rpow {c b : ℝ} (q : ℕ) (hc : 0 ≤ c) :
    ∫ z in Ioo (0 : ℝ) c, z ^ q * (1 - z ^ 2) ^ (b - 1) =
      (1 / 2) * TauCeti.incompleteBeta (((q : ℝ) + 1) / 2) b (c ^ 2) := by
  rw [← setIntegral_Ioo_rpow_two_mul_sub_one_mul_one_sub_sq_rpow hc]
  refine setIntegral_congr_fun measurableSet_Ioo fun z _ ↦ ?_
  have hexp : 2 * (((q : ℝ) + 1) / 2) - 1 = (q : ℝ) := by ring
  rw [hexp, Real.rpow_natCast]

/-- Lower Lebesgue integral form of the natural-exponent quadratic beta substitution on
`Set.Ioo 0 c` for $q \in \mathbb{N}$, $b > 0$, and $c \in [0, 1]$. -/
theorem setLIntegral_Ioo_pow_mul_one_sub_sq_rpow {c b : ℝ} (q : ℕ) (hb : 0 < b)
    (hc : c ∈ Icc (0 : ℝ) 1) :
    ∫⁻ z in Ioo (0 : ℝ) c, ENNReal.ofReal (z ^ q * (1 - z ^ 2) ^ (b - 1)) =
      ENNReal.ofReal ((1 / 2) * TauCeti.incompleteBeta (((q : ℝ) + 1) / 2) b (c ^ 2)) := by
  rw [← setLIntegral_Ioo_rpow_two_mul_sub_one_mul_one_sub_sq_rpow (by positivity) hb hc]
  refine setLIntegral_congr_fun measurableSet_Ioo fun z _ ↦ ?_
  have hexp : 2 * (((q : ℝ) + 1) / 2) - 1 = (q : ℝ) := by ring
  rw [hexp, Real.rpow_natCast]

end QuadraticSubstitution

section ElementaryValuesAndSphereBridge

/-- At first parameter $1$, $B_c(1, b) = (1 - (1 - c)^b) / b$ for $b > 0$ and $c \in [0, 1]$. -/
theorem incompleteBeta_one_left {b c : ℝ} (hb : 0 < b) (hc : c ∈ Icc (0 : ℝ) 1) :
    TauCeti.incompleteBeta 1 b c = (1 - (1 - c) ^ b) / b := by
  rw [incompleteBeta_eq_beta_mul_regularizedIncompleteBeta one_pos hb hc, beta_one_left hb.le,
    TauCeti.regularizedIncompleteBeta_one_left hb hc.1 hc.2]
  ring

/-- Closed form $B_c(1, 1/2) = 2 (1 - \sqrt{1 - c})$ for $c \in [0, 1]$. -/
theorem incompleteBeta_one_one_half {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) :
    TauCeti.incompleteBeta 1 (1 / 2) c = 2 * (1 - Real.sqrt (1 - c)) := by
  rw [incompleteBeta_one_left (by norm_num) hc, ← Real.sqrt_eq_rpow]
  ring

/-- Closed form $B_c(3/2, 1/2) = \arcsin(\sqrt{c}) - \sqrt{c} \sqrt{1 - c}$ for $c \in [0, 1]$. -/
theorem incompleteBeta_three_halves_one_half {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) :
    TauCeti.incompleteBeta (3 / 2) (1 / 2) c =
      Real.arcsin (Real.sqrt c) - Real.sqrt c * Real.sqrt (1 - c) := by
  let g : ℝ → ℝ := fun x ↦
    TauCeti.incompleteBeta (3 / 2) (1 / 2) x -
      (Real.arcsin (Real.sqrt x) - Real.sqrt x * Real.sqrt (1 - x))
  have hg0 : g 0 = 0 := by
    simp [g, TauCeti.incompleteBeta_zero]
  have hg_cont : Continuous g := by
    refine (continuous_incompleteBeta (by norm_num) (by norm_num)).sub ?_
    fun_prop
  have hg_deriv : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt g 0 x := by
    intro x hx
    have hx1 : 0 < 1 - x := sub_pos.mpr hx.2
    have hsx : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx.1).ne'
    have hsx1 : Real.sqrt (1 - x) ≠ 0 := (Real.sqrt_pos.mpr hx1).ne'
    have hsqx : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx.1.le
    have hsqx1 : Real.sqrt (1 - x) ^ 2 = 1 - x := Real.sq_sqrt hx1.le
    have hlt1 : Real.sqrt x < 1 := (Real.sqrt_lt_sqrt hx.1.le hx.2).trans_eq Real.sqrt_one
    have hd_sq : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt x)) x := Real.hasDerivAt_sqrt hx.1.ne'
    have hd_sq1 : HasDerivAt (fun y : ℝ ↦ Real.sqrt (1 - y))
        (1 / (2 * Real.sqrt (1 - x)) * (-1)) x :=
      (Real.hasDerivAt_sqrt hx1.ne').comp x ((hasDerivAt_id x).const_sub 1)
    have hd_arc : HasDerivAt (fun y : ℝ ↦ Real.arcsin (Real.sqrt y))
        (1 / √(1 - Real.sqrt x ^ 2) * (1 / (2 * Real.sqrt x))) x :=
      (Real.hasDerivAt_arcsin (by linarith [Real.sqrt_pos.mpr hx.1]) hlt1.ne).comp x hd_sq
    have hd_rhs := hd_arc.sub (hd_sq.mul hd_sq1)
    have hd_lhs := hasDerivAt_incompleteBeta (a := 3 / 2) (b := 1 / 2)
      (by norm_num) (by norm_num) hx
    refine (hd_lhs.sub hd_rhs).congr_deriv ?_
    have hexp1 : x ^ ((3 : ℝ) / 2 - 1) = Real.sqrt x := by
      rw [show (3 : ℝ) / 2 - 1 = 1 / 2 by norm_num, Real.sqrt_eq_rpow]
    have hexp2 : (1 - x) ^ ((1 : ℝ) / 2 - 1) = (Real.sqrt (1 - x))⁻¹ := by
      rw [show (1 : ℝ) / 2 - 1 = -(1 / 2) by norm_num, Real.rpow_neg hx1.le, Real.sqrt_eq_rpow]
    rw [hexp1, hexp2, hsqx]
    field_simp [hsx, hsx1]
    nlinarith [hsqx, hsqx1]
  suffices hgc : g c = 0 from sub_eq_zero.mp hgc
  rcases hc.1.eq_or_lt with rfl | hc0
  · exact hg0
  · obtain ⟨ξ, _, hslope⟩ := exists_hasDerivAt_eq_slope g (fun _ ↦ 0) hc0
      hg_cont.continuousOn (fun x hx ↦ hg_deriv x ⟨hx.1, hx.2.trans_le hc.2⟩)
    rw [hg0, sub_zero, sub_zero] at hslope
    exact (div_eq_zero_iff.mp hslope.symm).resolve_right hc0.ne'

/-- Closed form $B_c(1, 1) = c$ for every $c \in \mathbb{R}$. -/
theorem incompleteBeta_one_one (c : ℝ) :
    TauCeti.incompleteBeta 1 1 c = c := by
  rw [TauCeti.incompleteBeta_one_right zero_le_one, Real.rpow_one, div_one]

/-- Complete half-integer beta identity
$B(m/2, k/2) = \frac{2 \omega_{m+k}}{\omega_m \omega_k}$ for positive dimensions $m, k > 0$. -/
theorem beta_half_natCast {m k : ℕ} (hm : 0 < m) (hk : 0 < k) :
    beta ((m : ℝ) / 2) ((k : ℝ) / 2) =
      2 * EuclideanSpace.sphereArea (m + k) /
        (EuclideanSpace.sphereArea m * EuclideanSpace.sphereArea k) := by
  have hm2 : 0 < (m : ℝ) / 2 := by positivity
  have hk2 : 0 < (k : ℝ) / 2 := by positivity
  have hGm : Real.Gamma ((m : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos hm2).ne'
  have hGk : Real.Gamma ((k : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos hk2).ne'
  have hGmk : Real.Gamma ((m : ℝ) / 2 + (k : ℝ) / 2) ≠ 0 :=
    (Real.Gamma_pos_of_pos (add_pos hm2 hk2)).ne'
  have hpm : Real.pi ^ ((m : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos Real.pi_pos _).ne'
  have hpk : Real.pi ^ ((k : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos Real.pi_pos _).ne'
  have hsum : ((m + k : ℕ) : ℝ) / 2 = (m : ℝ) / 2 + (k : ℝ) / 2 := by push_cast; ring
  rw [beta, EuclideanSpace.sphereArea_def, EuclideanSpace.sphereArea_def,
    EuclideanSpace.sphereArea_def, hsum, Real.rpow_add Real.pi_pos]
  field_simp [hGm, hGk, hGmk, hpm, hpk]

/-- Complete half-integer incomplete beta value at $x = 1$: for $m, k > 0$,
$B_1(m/2, k/2) = \frac{2 \omega_{m+k}}{\omega_m \omega_k}$. -/
theorem incompleteBeta_one_half_natCast {m k : ℕ} (hm : 0 < m) (hk : 0 < k) :
    TauCeti.incompleteBeta ((m : ℝ) / 2) ((k : ℝ) / 2) 1 =
      2 * EuclideanSpace.sphereArea (m + k) /
        (EuclideanSpace.sphereArea m * EuclideanSpace.sphereArea k) := by
  rw [TauCeti.incompleteBeta_one_eq_beta (by positivity) (by positivity), beta_half_natCast hm hk]

end ElementaryValuesAndSphereBridge

section SmallArgumentBoundsAndAsymptotics

private lemma min_one_sub_rpow_le_and_le_max (b : ℝ) {x t : ℝ} (hx : x < 1)
    (ht : t ∈ Icc (0 : ℝ) x) :
    min 1 ((1 - x) ^ (b - 1)) ≤ (1 - t) ^ (b - 1) ∧
      (1 - t) ^ (b - 1) ≤ max 1 ((1 - x) ^ (b - 1)) := by
  have h1x : 0 < 1 - x := sub_pos.mpr hx
  have h1t : 0 < 1 - t := by linarith [ht.2]
  rcases le_or_gt 1 b with hb | hb
  · have hlo : (1 - x) ^ (b - 1) ≤ (1 - t) ^ (b - 1) :=
      Real.rpow_le_rpow h1x.le (by linarith [ht.2]) (sub_nonneg.mpr hb)
    have hhi : (1 - t) ^ (b - 1) ≤ 1 :=
      (Real.rpow_le_rpow h1t.le (by linarith [ht.1]) (sub_nonneg.mpr hb)).trans_eq
        (Real.one_rpow _)
    exact ⟨(min_le_right _ _).trans hlo, hhi.trans (le_max_left _ _)⟩
  · have hlo : 1 ≤ (1 - t) ^ (b - 1) :=
      (Real.one_rpow (b - 1)).symm.trans_le
        (Real.rpow_le_rpow_of_nonpos h1t (by linarith [ht.1]) (by linarith))
    have hhi : (1 - t) ^ (b - 1) ≤ (1 - x) ^ (b - 1) :=
      Real.rpow_le_rpow_of_nonpos h1x (by linarith [ht.2]) (by linarith)
    exact ⟨(min_le_left _ _).trans hlo, hhi.trans (le_max_right _ _)⟩

private lemma integral_rpow_sub_one_zero_to_x {a x : ℝ} (ha : 0 < a) :
    ∫ t in (0 : ℝ)..x, t ^ (a - 1) = x ^ a / a := by
  have hexp : a - 1 + 1 = a := by ring
  rw [integral_rpow (Or.inl (by linarith : (-1 : ℝ) < a - 1)), hexp, Real.zero_rpow ha.ne',
    sub_zero]

/-- Pointwise lower bound $\min(1, (1 - x)^{b - 1}) \frac{x^a}{a} \le B_x(a, b)$ for $a, b > 0$
and $x \in [0, 1)$. -/
theorem min_mul_rpow_div_le_incompleteBeta {x a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hx : x ∈ Ico (0 : ℝ) 1) :
    min 1 ((1 - x) ^ (b - 1)) * (x ^ a / a) ≤ TauCeti.incompleteBeta a b x := by
  rw [TauCeti.incompleteBeta_def, ← integral_rpow_sub_one_zero_to_x ha,
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on hx.1
    ((intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul _)
    (TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow ha hb)
    fun t ht ↦ ?_
  rw [mul_comm _ (t ^ (a - 1))]
  exact mul_le_mul_of_nonneg_left (min_one_sub_rpow_le_and_le_max b hx.2 ht).1
    (Real.rpow_nonneg ht.1 _)

/-- Pointwise upper bound $B_x(a, b) \le \max(1, (1 - x)^{b - 1}) \frac{x^a}{a}$ for $a, b > 0$
and $x \in [0, 1)$. -/
theorem incompleteBeta_le_max_mul_rpow_div {x a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hx : x ∈ Ico (0 : ℝ) 1) :
    TauCeti.incompleteBeta a b x ≤ max 1 ((1 - x) ^ (b - 1)) * (x ^ a / a) := by
  rw [TauCeti.incompleteBeta_def, ← integral_rpow_sub_one_zero_to_x ha,
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on hx.1
    (TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow ha hb)
    ((intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul _)
    fun t ht ↦ ?_
  rw [mul_comm _ (t ^ (a - 1))]
  exact mul_le_mul_of_nonneg_left (min_one_sub_rpow_le_and_le_max b hx.2 ht).2
    (Real.rpow_nonneg ht.1 _)

/-- Uniform positive-constant lower bound on $x \in [0, 1/2]$ comparing $B_x(a, b)$ with
$x^a / a$: $\min(1, (1/2)^{b-1}) > 0$ and
$\min(1, (1/2)^{b-1}) \frac{x^a}{a} \le B_x(a, b)$. -/
theorem min_one_half_rpow_mul_le_incompleteBeta {x a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hx : x ∈ Icc (0 : ℝ) (1 / 2)) :
    0 < min 1 ((1 / 2 : ℝ) ^ (b - 1)) ∧
      min 1 ((1 / 2 : ℝ) ^ (b - 1)) * (x ^ a / a) ≤ TauCeti.incompleteBeta a b x := by
  refine ⟨lt_min one_pos (Real.rpow_pos_of_pos (by norm_num) _), ?_⟩
  have hx1 : x < 1 := by linarith [hx.2]
  have hmin : min 1 ((1 / 2 : ℝ) ^ (b - 1)) ≤ min 1 ((1 - x) ^ (b - 1)) := by
    have h12 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    have hbound := (min_one_sub_rpow_le_and_le_max b (x := 1 / 2) (t := x) (by norm_num) hx).1
    rw [h12] at hbound
    exact le_min (min_le_left _ _) hbound
  exact (mul_le_mul_of_nonneg_right hmin
    (div_nonneg (Real.rpow_nonneg hx.1 a) ha.le)).trans
    (min_mul_rpow_div_le_incompleteBeta ha hb ⟨hx.1, hx1⟩)

/-- Uniform positive-constant upper bound on $x \in [0, 1/2]$ comparing $B_x(a, b)$ with
$x^a / a$: $B_x(a, b) \le \max(1, (1/2)^{b-1}) \frac{x^a}{a}$ with
$\max(1, (1/2)^{b-1}) > 0$. -/
theorem incompleteBeta_le_max_one_half_rpow_mul {x a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hx : x ∈ Icc (0 : ℝ) (1 / 2)) :
    0 < max 1 ((1 / 2 : ℝ) ^ (b - 1)) ∧
      TauCeti.incompleteBeta a b x ≤ max 1 ((1 / 2 : ℝ) ^ (b - 1)) * (x ^ a / a) := by
  refine ⟨lt_of_lt_of_le one_pos (le_max_left _ _), ?_⟩
  have hx1 : x < 1 := by linarith [hx.2]
  have hmax : max 1 ((1 - x) ^ (b - 1)) ≤ max 1 ((1 / 2 : ℝ) ^ (b - 1)) := by
    have h12 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    have hbound := (min_one_sub_rpow_le_and_le_max b (x := 1 / 2) (t := x) (by norm_num) hx).2
    rw [h12] at hbound
    exact max_le (le_max_left _ _) hbound
  exact (incompleteBeta_le_max_mul_rpow_div ha hb ⟨hx.1, hx1⟩).trans
    (mul_le_mul_of_nonneg_right hmax (div_nonneg (Real.rpow_nonneg hx.1 a) ha.le))

/-- Small-$x$ asymptotic $B_x(a, b) / (x^a / a) \to 1$ as $x \to 0^+$ for $a, b > 0$. -/
theorem tendsto_incompleteBeta_div_rpow_div {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Tendsto (fun x : ℝ ↦ TauCeti.incompleteBeta a b x / (x ^ a / a)) (𝓝[>] 0) (𝓝 1) := by
  have hpow_lim : Tendsto (fun x : ℝ ↦ (1 - x) ^ (b - 1)) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have hc : ContinuousAt (fun x : ℝ ↦ (1 - x) ^ (b - 1)) 0 :=
      ContinuousAt.rpow_const (by fun_prop) (Or.inl (by norm_num))
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hlo : Tendsto (fun x : ℝ ↦ min (1 : ℝ) ((1 - x) ^ (b - 1))) (𝓝[>] 0) (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).min hpow_lim
  have hhi : Tendsto (fun x : ℝ ↦ max (1 : ℝ) ((1 - x) ^ (b - 1))) (𝓝[>] 0) (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).max hpow_lim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with x hx
    have hpos : 0 < x ^ a / a := div_pos (Real.rpow_pos_of_pos hx.1 a) ha
    exact (le_div_iff₀ hpos).mpr (min_mul_rpow_div_le_incompleteBeta ha hb ⟨hx.1.le, hx.2⟩)
  · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with x hx
    have hpos : 0 < x ^ a / a := div_pos (Real.rpow_pos_of_pos hx.1 a) ha
    exact (div_le_iff₀ hpos).mpr (incompleteBeta_le_max_mul_rpow_div ha hb ⟨hx.1.le, hx.2⟩)

end SmallArgumentBoundsAndAsymptotics

end ProbabilityTheory

namespace Real

open Filter
open scoped Topology

private lemma tendsto_Gamma_add_div_Gamma_mul_rpow (a : ℝ) :
    Tendsto (fun x : ℝ ↦ Gamma (x + a) / (Gamma x * x ^ a)) atTop (𝓝 1) := by
  suffices hlog : Tendsto
      (fun x : ℝ ↦ log (Gamma (x + a)) - log (Gamma x) - a * log x) atTop (𝓝 0) by
    have hexp := (continuous_exp.tendsto 0).comp hlog
    rw [exp_zero] at hexp
    refine hexp.congr' ?_
    filter_upwards [eventually_gt_atTop (max 0 (-a))] with x hx
    have hx0 : 0 < x := lt_of_le_of_lt (le_max_left _ _) hx
    have hna : -a < x := lt_of_le_of_lt (le_max_right (0 : ℝ) (-a)) hx
    have hxa : 0 < x + a := by linarith
    simp only [Function.comp_apply, exp_sub, exp_log (Gamma_pos_of_pos hxa),
      exp_log (Gamma_pos_of_pos hx0), rpow_def_of_pos hx0, div_div, mul_comm a]
  let main : ℝ → ℝ := fun x ↦ (x + a - 1 / 2) * log (1 + a / x) - a
  have hmain : Tendsto main atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ ↦ x * log (1 + a / x)) atTop (𝓝 a) := by
      rcases eq_or_ne a 0 with rfl | ha
      · simp
      · have hderiv := (hasDerivAt_log one_ne_zero).tendsto_slope_zero
        simp only [log_one, sub_zero, inv_one, smul_eq_mul] at hderiv
        have hcomp : Tendsto (fun x : ℝ ↦ (a / x)⁻¹ * log (1 + a / x)) atTop (𝓝 1) :=
          hderiv.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
            (tendsto_const_nhds.div_atTop tendsto_id) (by
              filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
              exact div_ne_zero ha hx.ne'))
        have hmul := hcomp.const_mul a
        rw [mul_one] at hmul
        refine hmul.congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
        field_simp
    have h2 : Tendsto (fun x : ℝ ↦ (a - 1 / 2) * log (1 + a / x)) atTop (𝓝 0) := by
      have harg : Tendsto (fun x : ℝ ↦ 1 + a / x) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
          (tendsto_const_nhds.div_atTop tendsto_id)
      simpa using ((continuousAt_log one_ne_zero).tendsto.comp harg).const_mul (a - 1 / 2)
    have h3 := (h1.sub (tendsto_const_nhds (x := a))).add h2
    simp only [sub_self, zero_add] at h3
    exact h3.congr fun x ↦ by dsimp only [main]; ring
  have herr : Tendsto (fun x : ℝ ↦
      (log (Gamma (x + a)) - log (Gamma x) - a * log x) - main x) atTop (𝓝 0) := by
    have h4 : Tendsto (fun x : ℝ ↦ (2 : ℝ) / (x + a) + 2 / x) atTop (𝓝 0) := by
      simpa using ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop
        (tendsto_id.atTop_add (tendsto_const_nhds (x := a)))).add
        ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop tendsto_id)
    refine squeeze_zero_norm' ?_ h4
    filter_upwards [eventually_gt_atTop (max 0 (-a))] with x hx
    have hx0 : 0 < x := lt_of_le_of_lt (le_max_left _ _) hx
    have hna : -a < x := lt_of_le_of_lt (le_max_right (0 : ℝ) (-a)) hx
    have hxa : 0 < x + a := by linarith
    have hst : ∀ {r : ℝ}, 0 < r →
        |log (Gamma r) - ((r - 1 / 2) * log r - r + log (2 * Real.pi) / 2)| ≤ 2 / r :=
      fun {r} hr ↦ by
        have hlt := TauCeti.norm_stirlingRemainder_lt_of_re_nonneg (z := (r : ℂ))
          (by simpa using hr.le) (Complex.ofReal_ne_zero.mpr hr.ne')
        rw [TauCeti.stirlingRemainder_ofReal hr, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hr] at hlt
        exact hlt.le.trans (by rw [div_le_div_iff₀ (by positivity) hr]; linarith)
    have hlog_div : log (1 + a / x) = log (x + a) - log x := by
      rw [show 1 + a / x = (x + a) / x by field_simp, log_div hxa.ne' hx0.ne']
    have hdiff_eq :
        (log (Gamma (x + a)) - log (Gamma x) - a * log x) - main x =
        (log (Gamma (x + a)) -
          ((x + a - 1 / 2) * log (x + a) - (x + a) + log (2 * Real.pi) / 2)) -
        (log (Gamma x) - ((x - 1 / 2) * log x - x + log (2 * Real.pi) / 2)) := by
      dsimp only [main]; rw [hlog_div]; ring
    rw [norm_eq_abs, hdiff_eq]
    exact (abs_sub _ _).trans (add_le_add (hst hxa) (hst hx0))
  simpa using herr.add hmain

/-- Half-integer Gamma-ratio asymptotic along natural dimensions: for every real shift $d$,
$\frac{\Gamma((n - d + 1)/2) / \Gamma((n + 1)/2)}{(2 / n)^{d / 2}} \to 1$ as $n \to \infty$. -/
theorem tendsto_Gamma_sub_add_one_div_two (d : ℝ) :
    Tendsto (fun n : ℕ ↦
      (Gamma (((n : ℝ) - d + 1) / 2) / Gamma (((n : ℝ) + 1) / 2)) /
        ((2 / (n : ℝ)) ^ (d / 2))) atTop (𝓝 1) := by
  have hx_top : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) / 2) atTop atTop :=
    (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop).atTop_div_const two_pos
  have hG := (tendsto_Gamma_add_div_Gamma_mul_rpow (-(d / 2))).comp hx_top
  have h1n : Tendsto (fun n : ℕ ↦ (1 + 1 / (n : ℝ)) ^ (d / 2)) atTop (𝓝 1) := by
    have hbase : Tendsto (fun n : ℕ ↦ 1 + 1 / (n : ℝ)) atTop (𝓝 1) := by
      simpa only [one_div, add_zero] using
        (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add 1
    have hc := (continuousAt_rpow_const 1 (d / 2) (Or.inl one_ne_zero)).tendsto.comp hbase
    rw [one_rpow] at hc
    exact hc
  have hquot := hG.div h1n one_ne_zero
  rw [div_one] at hquot
  refine hquot.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have harg : ((n : ℝ) + 1) / 2 + -(d / 2) = ((n : ℝ) - d + 1) / 2 := by ring
  have hrpow : (((n : ℝ) + 1) / 2) ^ (-(d / 2)) * (1 + 1 / (n : ℝ)) ^ (d / 2) =
      (2 / (n : ℝ)) ^ (d / 2) := by
    have hinv : (((n : ℝ) + 1) / 2) ^ (-(d / 2)) = (2 / ((n : ℝ) + 1)) ^ (d / 2) := by
      rw [rpow_neg (by positivity), ← inv_rpow (by positivity), inv_div]
    rw [hinv, ← mul_rpow (by positivity) (by positivity)]
    congr 1
    field_simp [hn0.ne', hn1.ne']
  change (Gamma (((n : ℝ) + 1) / 2 + -(d / 2)) /
      (Gamma (((n : ℝ) + 1) / 2) * (((n : ℝ) + 1) / 2) ^ (-(d / 2)))) /
      (1 + 1 / (n : ℝ)) ^ (d / 2) = _
  rw [harg, div_div, mul_assoc, hrpow, ← div_div]

end Real

namespace EuclideanSpace

open Filter
open scoped Topology

/-- Consecutive Euclidean unit-sphere surface-area ratio asymptotic:
$\frac{\omega_m}{\omega_{m+1} \sqrt{m}} \to \frac{1}{\sqrt{2\pi}}$ as $m \to \infty$. -/
theorem tendsto_sphereArea_div_sphereArea_succ_mul_sqrt :
    Tendsto (fun m : ℕ ↦ sphereArea m / (sphereArea (m + 1) * Real.sqrt m))
      atTop (𝓝 (1 / Real.sqrt (2 * Real.pi))) := by
  have hx_top : Tendsto (fun m : ℕ ↦ (m : ℝ) / 2) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_div_const two_pos
  have hG := (Real.tendsto_Gamma_add_div_Gamma_mul_rpow (1 / 2)).comp hx_top
  have hmul := hG.const_mul (1 / Real.sqrt (2 * Real.pi))
  rw [mul_one] at hmul
  refine hmul.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hm2 : 0 < (m : ℝ) / 2 := by positivity
  have hGm : Real.Gamma ((m : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos hm2).ne'
  have hGm1 : Real.Gamma ((m : ℝ) / 2 + 1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hpm : Real.pi ^ ((m : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos Real.pi_pos _).ne'
  have hspi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hsm : Real.sqrt m ≠ 0 := (Real.sqrt_pos.mpr hm0).ne'
  have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
  have harg : ((m + 1 : ℕ) : ℝ) / 2 = (m : ℝ) / 2 + 1 / 2 := by push_cast; ring
  rw [Function.comp_apply, sphereArea_def, sphereArea_def, harg, Real.rpow_add Real.pi_pos,
    ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, Real.sqrt_div hm0.le,
    Real.sqrt_mul zero_le_two Real.pi]
  field_simp [hGm, hGm1, hpm, hspi, hsm, hs2]

/-- Codimension-$d$ Euclidean unit-sphere surface-area ratio asymptotic: for fixed
$d \in \mathbb{N}$, $\frac{\omega_{n+1} / \omega_{n+1-d}}{(2\pi / n)^{d/2}} \to 1$ as
$n \to \infty$. -/
theorem tendsto_sphereArea_succ_div_sphereArea_sub_div_rpow (d : ℕ) :
    Tendsto (fun n : ℕ ↦
      (sphereArea (n + 1) / sphereArea (n + 1 - d)) /
        ((2 * Real.pi / (n : ℝ)) ^ ((d : ℝ) / 2))) atTop (𝓝 1) := by
  refine (Real.tendsto_Gamma_sub_add_one_div_two (d : ℝ)).congr' ?_
  filter_upwards [eventually_ge_atTop (max d 1)] with n hn
  have hnd : d ≤ n := le_of_max_le_left hn
  have hn1 : 1 ≤ n := le_of_max_le_right hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hcast : ((n + 1 - d : ℕ) : ℝ) / 2 = ((n : ℝ) - (d : ℝ) + 1) / 2 := by
    rw [Nat.cast_sub (by omega : d ≤ n + 1), Nat.cast_add, Nat.cast_one]
    ring
  have hpi_sum : ((n + 1 : ℕ) : ℝ) / 2 = ((n : ℝ) - (d : ℝ) + 1) / 2 + (d : ℝ) / 2 := by
    push_cast; ring
  have hG_sum : ((n : ℝ) - (d : ℝ) + 1) / 2 + (d : ℝ) / 2 = ((n : ℝ) + 1) / 2 := by ring
  have hGn : Real.Gamma (((n : ℝ) + 1) / 2) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hGnd : Real.Gamma (((n : ℝ) - (d : ℝ) + 1) / 2) ≠ 0 := by
    rw [← hcast]
    have hsub_pos : 0 < n + 1 - d := by omega
    exact (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hpnd : Real.pi ^ (((n : ℝ) - (d : ℝ) + 1) / 2) ≠ 0 :=
    (Real.rpow_pos_of_pos Real.pi_pos _).ne'
  have hpd : Real.pi ^ ((d : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos Real.pi_pos _).ne'
  have h2n : (2 / (n : ℝ)) ^ ((d : ℝ) / 2) ≠ 0 :=
    (Real.rpow_pos_of_pos (by positivity) _).ne'
  have h2pin : (2 * Real.pi / (n : ℝ)) ^ ((d : ℝ) / 2) =
      Real.pi ^ ((d : ℝ) / 2) * (2 / (n : ℝ)) ^ ((d : ℝ) / 2) := by
    rw [show 2 * Real.pi / (n : ℝ) = Real.pi * (2 / (n : ℝ)) by ring,
      Real.mul_rpow Real.pi_pos.le (by positivity)]
  rw [sphereArea_def, sphereArea_def, hcast, hpi_sum, Real.rpow_add Real.pi_pos, hG_sum, h2pin]
  field_simp [hGn, hGnd, hpnd, hpd, h2n]

end EuclideanSpace
