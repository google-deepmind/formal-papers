module

public import PaperLib.Analysis.Complex.BohrPhenomenon.Basic
public import PaperLib.Analysis.Complex.PositiveRealPart
public import PaperLib.Analysis.Octonion.SliceRegular.Representation
public import PaperLib.Analysis.Prestarlike.Basic

import PaperLib.Analysis.Complex.BohrPhenomenon.BohrRadius

/-!
# Slice Regular Functions on the Real Octonions: Power Series and Bohr Bounds

Maclaurin power-series expansions, sharp coefficient bounds, and classical Bohr inequalities for
slice regular functions on the open unit ball $\mathbb{B} = B_{\mathbb{O}}(0, 1)$ of the real
division octonions $\mathbb{O} = \mathrm{CayleyDickson}(\mathbb{H})$:

1. **Slice Maclaurin coefficients and unit-ball expansion**:
   - `TauCeti.DivisionOctonionReal.sliceMaclaurinCoeff`: the $k$-th slice Maclaurin coefficient
     $a_k = \sum_{m=0}^3 \iota_{\mathbf{i}}\!\left(\frac{1}{k!}\frac{d^k}{dz^k}\big|_{z=0}
     \pi_{\mathbf{i}, e_m}(f(\iota_{\mathbf{i}}(z)))\right) e_m$.
   - `TauCeti.DivisionOctonionReal.summable_norm_sliceMaclaurinCoeff_mul_pow`,
     `TauCeti.DivisionOctonionReal.summable_norm_pow_mul_sliceMaclaurinCoeff`,
     `TauCeti.DivisionOctonionReal.summable_norm_pow_mul_sq_sliceMaclaurinCoeff`,
     `TauCeti.DivisionOctonionReal.summable_nat_mul_norm_pow_mul_sq_sliceMaclaurinCoeff`:
     absolute, $L^2$, and area-weighted radial convergence of $\sum_{k=0}^\infty x^k a_k$ on
     $\mathbb{B}$.
   - `TauCeti.DivisionOctonionReal.hasSum_pow_mul_sliceMaclaurinCoeff`,
     `TauCeti.DivisionOctonionReal.tsum_pow_mul_sliceMaclaurinCoeff`,
     `TauCeti.DivisionOctonionReal.sliceMaclaurinCoeff_eq_of_hasSum`: convergent right-coefficient
     Maclaurin series representation $f(x) = \sum_{k=0}^\infty x^k a_k$ on $\mathbb{B}$ and
     coefficient uniqueness.
2. **Sharp coefficient bounds and Bohr inequalities**:
   - `TauCeti.DivisionOctonionReal.norm_sliceMaclaurinCoeff_le`: Xu's sharp coefficient bound
     $\|a_k\| \le 1 - \|a_0\|^2$ ($k \ge 1$) for bounded slice regular maps
     $f : \mathbb{B} \to \overline{\mathbb{B}}$.
   - `TauCeti.DivisionOctonionReal.norm_sliceMaclaurinCoeff_le_of_re_le`: Ren--Wang's sharp
     Carath\'eodory coefficient bound $\|a_k\| \le 2(1 - \mathrm{Re}(a_0))$ ($k \ge 1$) when
     $\mathrm{Re}(f(x)) \le 1$ on $\mathbb{B}$.
   - `TauCeti.DivisionOctonionReal.bohr_tsum_norm_pow_mul_le_one`,
     `TauCeti.DivisionOctonionReal.exists_strict_bohr_of_one_third_lt`,
     `TauCeti.DivisionOctonionReal.halfSpace_tsum_norm_pow_mul_le`: Xu's classical Bohr inequality
     on $\mathbb{B}$ with sharp radius $1 / 3$ and half-space Bohr inequality.
3. **Extremal slice M\"obius and Carath\'eodory families**:
   - `TauCeti.DivisionOctonionReal.sliceBallMobius`,
     `TauCeti.DivisionOctonionReal.sliceHalfSpaceExtremal`: explicit slice regular extremal
     families witnessing sharpness of the Bohr radii on the unit ball and real half-space.

## Main declarations

- `TauCeti.DivisionOctonionReal.sliceMaclaurinCoeff`,
  `TauCeti.DivisionOctonionReal.hasSum_pow_mul_sliceMaclaurinCoeff`,
  `TauCeti.DivisionOctonionReal.tsum_pow_mul_sliceMaclaurinCoeff`,
  `TauCeti.DivisionOctonionReal.sliceMaclaurinCoeff_eq_of_hasSum`.
- `TauCeti.DivisionOctonionReal.norm_sliceMaclaurinCoeff_le`,
  `TauCeti.DivisionOctonionReal.norm_sliceMaclaurinCoeff_le_of_re_le`.
- `TauCeti.DivisionOctonionReal.bohr_tsum_norm_pow_mul_le_one`,
  `TauCeti.DivisionOctonionReal.exists_strict_bohr_of_one_third_lt`,
  `TauCeti.DivisionOctonionReal.halfSpace_tsum_norm_pow_mul_le`.
- `TauCeti.DivisionOctonionReal.sliceBallMobius`,
  `TauCeti.DivisionOctonionReal.sliceHalfSpaceExtremal`.

## References

* Sabir Ahammed, Molla Basir Ahamed, *Improved and Refined Bohr-Type Inequalities for Slice
  Regular Functions over Octonions*, arXiv:2507.01981 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Metric Set Topology
open scoped ComplexConjugate Quaternion RealInnerProductSpace

namespace TauCeti.DivisionOctonionReal

open CayleyDickson

private lemma sliceEmbed_mul_assoc' {I : DivisionOctonionReal} (w₁ w₂ : ℂ)
    (b : DivisionOctonionReal) :
    (sliceEmbed I w₁ * sliceEmbed I w₂) * b = sliceEmbed I w₁ * (sliceEmbed I w₂ * b) := by
  simp only [sliceEmbed_def, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
    left_alternative I b]

/-! ### 1. Slice Maclaurin coefficients and unit-ball power-series expansion -/

section SliceMaclaurin

/-- The $k$-th slice Maclaurin coefficient of $f : \mathbb{O} \to \mathbb{O}$ at the origin,
defined via the standard $\mathbf{i}$-splitting frame $(e_0, e_1, e_2, e_3)$ by
$a_k := \sum_{m=0}^3 \iota_{\mathbf{i}}(\mathrm{taylorCoeffZero}(z \mapsto
\pi_{\mathbf{i}, e_m}(f(\iota_{\mathbf{i}}(z))), k))\,e_m$. -/
noncomputable def sliceMaclaurinCoeff
    (f : DivisionOctonionReal → DivisionOctonionReal) (k : ℕ) : DivisionOctonionReal :=
  let I₀ : DivisionOctonionReal := ⟨⟨0, 1, 0, 0⟩, 0⟩
  ∑ m : Fin 4,
    sliceEmbed I₀
      (Complex.taylorCoeffZero
        (fun z : ℂ ↦ sliceProj I₀ (splittingFrame m) (f (sliceEmbed I₀ z))) k) *
      splittingFrame m

/-- Definitional unfolding of `TauCeti.DivisionOctonionReal.sliceMaclaurinCoeff`. -/
theorem sliceMaclaurinCoeff_def
    (f : DivisionOctonionReal → DivisionOctonionReal) (k : ℕ) :
    sliceMaclaurinCoeff f k =
      let I₀ : DivisionOctonionReal := ⟨⟨0, 1, 0, 0⟩, 0⟩
      ∑ m : Fin 4,
        sliceEmbed I₀
          (Complex.taylorCoeffZero
            (fun z : ℂ ↦ sliceProj I₀ (splittingFrame m) (f (sliceEmbed I₀ z))) k) *
          splittingFrame m :=
  rfl

/-- The $0$-th slice Maclaurin coefficient of any function $f : \mathbb{O} \to \mathbb{O}$ equals
$f(0)$. -/
@[simp]
theorem sliceMaclaurinCoeff_zero (f : DivisionOctonionReal → DivisionOctonionReal) :
    sliceMaclaurinCoeff f 0 = f 0 := by
  rw [sliceMaclaurinCoeff_def]
  simp only [Complex.taylorCoeffZero_zero, sliceEmbed_zero]
  exact sum_sliceEmbed_imI_sliceProj_splittingFrame (f 0)

/-- Radial summability $\sum_{k=0}^\infty \|a_k\| r^k < \infty$ for $0 \le r < 1$ when $f$ is
left slice regular on $B_{\mathbb{O}}(0, 1)$. -/
theorem summable_norm_sliceMaclaurinCoeff_mul_pow
    {f : DivisionOctonionReal → DivisionOctonionReal}
    (hf : IsLeftSliceRegularOn f (Metric.ball (0 : DivisionOctonionReal) 1))
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable fun k : ℕ ↦ ‖sliceMaclaurinCoeff f k‖ * r ^ k := by
  set I₀ : DivisionOctonionReal := ⟨⟨0, 1, 0, 0⟩, 0⟩
  have hI₀ : I₀ ∈ imaginaryUnitSphere := imI_mem_imaginaryUnitSphere
  have hm : ∀ m : Fin 4, Summable fun k : ℕ ↦
      ‖Complex.taylorCoeffZero
        (fun z : ℂ ↦ sliceProj I₀ (splittingFrame m) (f (sliceEmbed I₀ z))) k‖ * r ^ k := by
    intro m
    have hdiff : DifferentiableOn ℂ
        (fun z : ℂ ↦ sliceProj I₀ (splittingFrame m) (f (sliceEmbed I₀ z)))
        (Metric.ball (0 : ℂ) 1) := by
      simpa [slicePreimage_ball hI₀ 1] using
        differentiableOn_sliceProj hf hI₀ (splittingFrame m)
    exact Complex.summable_norm_taylorCoeffZero_mul_pow hdiff ⟨hr0, hr1⟩
  have hsum : Summable fun k : ℕ ↦ ∑ m : Fin 4,
      ‖Complex.taylorCoeffZero
        (fun z : ℂ ↦ sliceProj I₀ (splittingFrame m) (f (sliceEmbed I₀ z))) k‖ * r ^ k :=
    summable_sum fun m _ ↦ hm m
  refine Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (norm_nonneg _) (pow_nonneg hr0 k))
    (fun k ↦ ?_) hsum
  rw [sliceMaclaurinCoeff_def, ← Finset.sum_mul]
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hr0 k)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ ↦ ?_)
  rw [norm_mul, norm_sliceEmbed hI₀, norm_splittingFrame m, mul_one]

/-- Absolute convergence of $\sum_{k=0}^\infty \|x^k a_k\|$ for $x \in B_{\mathbb{O}}(0, 1)$. -/
theorem summable_norm_pow_mul_sliceMaclaurinCoeff
    {f : DivisionOctonionReal → DivisionOctonionReal}
    (hf : IsLeftSliceRegularOn f (Metric.ball (0 : DivisionOctonionReal) 1))
    {x : DivisionOctonionReal} (hx : x ∈ Metric.ball (0 : DivisionOctonionReal) 1) :
    Summable fun k : ℕ ↦ ‖pow x k * sliceMaclaurinCoeff f k‖ := by
  rw [mem_ball_zero_iff] at hx
  refine (summable_norm_sliceMaclaurinCoeff_mul_pow hf (norm_nonneg x) hx).congr fun k ↦ ?_
  rw [norm_mul, norm_pow, mul_comm]

private lemma exists_bound_norm_sliceMaclaurinCoeff_mul_pow
    {f : DivisionOctonionReal → DivisionOctonionReal}
    (hf : IsLeftSliceRegularOn f (Metric.ball (0 : DivisionOctonionReal) 1))
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    ∃ C : ℝ, ∀ k : ℕ, ‖sliceMaclaurinCoeff f k‖ * ρ ^ k ≤ C := by
  have hsum := summable_norm_sliceMaclaurinCoeff_mul_pow hf hρ0 hρ1
  obtain ⟨C, hC⟩ :=
    (Metric.isBounded_range_of_tendsto _ hsum.tendsto_atTop_zero).subset_closedBall 0
  refine ⟨C, fun k ↦ ?_⟩
  have hnn : 0 ≤ ‖sliceMaclaurinCoeff f k‖ * ρ ^ k :=
    mul_nonneg (norm_nonneg _) (pow_nonneg hρ0 k)
  simpa [mem_closedBall_zero_iff, Real.norm_of_nonneg hnn] using hC ⟨k, rfl⟩

/-- $L^2$ convergence of $\sum_{k=0}^\infty \|x^k a_k\|^2$ for $x \in B_{\mathbb{O}}(0, 1)$. -/
theorem summable_norm_pow_mul_sq_sliceMaclaurinCoeff
    {f : DivisionOctonionReal → DivisionOctonionReal}
    (hf : IsLeftSliceRegularOn f (Metric.ball (0 : DivisionOctonionReal) 1))
    {x : DivisionOctonionReal} (hx : x ∈ Metric.ball (0 : DivisionOctonionReal) 1) :
    Summable fun k : ℕ ↦ ‖pow x k * sliceMaclaurinCoeff f k‖ ^ 2 := by
  rw [mem_ball_zero_iff] at hx
  set r : ℝ := ‖x‖
  set ρ : ℝ := (r + 1) / 2
  have hρ0 : 0 < ρ := by dsimp [ρ, r]; linarith [norm_nonneg x]
  have hrρ : r < ρ := by dsimp [ρ]; linarith
  have hρ1 : ρ < 1 := by dsimp [ρ]; linarith
  obtain ⟨C, hC⟩ := exists_bound_norm_sliceMaclaurinCoeff_mul_pow hf hρ0.le hρ1
  have hq0 : 0 ≤ (r / ρ) ^ 2 := sq_nonneg _
  have hq1 : (r / ρ) ^ 2 < 1 := by
    have hdiv : r / ρ < 1 := (div_lt_one hρ0).mpr hrρ
    nlinarith [div_nonneg (norm_nonneg x) hρ0.le]
  have hgeom : Summable fun k : ℕ ↦ C ^ 2 * ((r / ρ) ^ 2) ^ k :=
    (summable_geometric_of_lt_one hq0 hq1).mul_left (C ^ 2)
  refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun k ↦ ?_) hgeom
  have hkC : ‖sliceMaclaurinCoeff f k‖ * ρ ^ k ≤ C := hC k
  have hk_nn : 0 ≤ ‖sliceMaclaurinCoeff f k‖ * ρ ^ k :=
    mul_nonneg (norm_nonneg _) (pow_nonneg hρ0.le k)
  rw [norm_mul, norm_pow]
  have hid : (r ^ k * ‖sliceMaclaurinCoeff f k‖) ^ 2 =
      (‖sliceMaclaurinCoeff f k‖ * ρ ^ k) ^ 2 * ((r / ρ) ^ 2) ^ k := by
    have h1 : ((r / ρ) ^ 2) ^ k = (r ^ k) ^ 2 / (ρ ^ k) ^ 2 := by
      rw [← _root_.pow_mul, mul_comm 2 k, _root_.pow_mul, div_pow, div_pow]
    rw [h1, mul_pow, mul_pow]
    field_simp [(pow_pos hρ0 k).ne']
  rw [hid]
  exact mul_le_mul_of_nonneg_right (sq_le_sq' (by linarith) hkC) (pow_nonneg hq0 k)

/-- Area-weighted convergence of $\sum_{k=0}^\infty k \|x^k a_k\|^2$ for
$x \in B_{\mathbb{O}}(0, 1)$. -/
theorem summable_nat_mul_norm_pow_mul_sq_sliceMaclaurinCoeff
    {f : DivisionOctonionReal → DivisionOctonionReal}
    (hf : IsLeftSliceRegularOn f (Metric.ball (0 : DivisionOctonionReal) 1))
    {x : DivisionOctonionReal} (hx : x ∈ Metric.ball (0 : DivisionOctonionReal) 1) :
    Summable fun k : ℕ ↦ (k : ℝ) * ‖pow x k * sliceMaclaurinCoeff f k‖ ^ 2 := by
  rw [mem_ball_zero_iff] at hx
  set r : ℝ := ‖x‖
  set ρ : ℝ := (r + 1) / 2
  have hρ0 : 0 < ρ := by dsimp [ρ, r]; linarith [norm_nonneg x]
  have hrρ : r < ρ := by dsimp [ρ]; linarith
  have hρ1 : ρ < 1 := by dsimp [ρ]; linarith
  obtain ⟨C, hC⟩ := exists_bound_norm_sliceMaclaurinCoeff_mul_pow hf hρ0.le hρ1
  have hq0 : 0 ≤ (r / ρ) ^ 2 := sq_nonneg _
  have hq1 : ‖(r / ρ) ^ 2‖ < 1 := by
    rw [Real.norm_of_nonneg hq0]
    have hdiv : r / ρ < 1 := (div_lt_one hρ0).mpr hrρ
    nlinarith [div_nonneg (norm_nonneg x) hρ0.le]
  have hgeom : Summable fun k : ℕ ↦ C ^ 2 * ((k : ℝ) ^ 1 * ((r / ρ) ^ 2) ^ k) :=
    (summable_pow_mul_geometric_of_norm_lt_one 1 hq1).mul_left (C ^ 2)
  refine Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (Nat.cast_nonneg k) (sq_nonneg _))
    (fun k ↦ ?_) hgeom
  have hkC : ‖sliceMaclaurinCoeff f k‖ * ρ ^ k ≤ C := hC k
  have hk_nn : 0 ≤ ‖sliceMaclaurinCoeff f k‖ * ρ ^ k :=
    mul_nonneg (norm_nonneg _) (pow_nonneg hρ0.le k)
  rw [norm_mul, norm_pow, _root_.pow_one]
  have hid : (k : ℝ) * (r ^ k * ‖sliceMaclaurinCoeff f k‖) ^ 2 =
      (‖sliceMaclaurinCoeff f k‖ * ρ ^ k) ^ 2 * ((k : ℝ) * ((r / ρ) ^ 2) ^ k) := by
    have h1 : ((r / ρ) ^ 2) ^ k = (r ^ k) ^ 2 / (ρ ^ k) ^ 2 := by
      rw [← _root_.pow_mul, mul_comm 2 k, _root_.pow_mul, div_pow, div_pow]
    rw [h1, mul_pow, mul_pow]
    field_simp [(pow_pos hρ0 k).ne']
  rw [hid]
  exact mul_le_mul_of_nonneg_right (sq_le_sq' (by linarith) hkC)
    (mul_nonneg (Nat.cast_nonneg k) (pow_nonneg hq0 k))

/-- **Octonionic Maclaurin Series Expansion (`HasSum` form)**: every left slice regular function $f$
on $B_{\mathbb{O}}(0, 1)$ equals its convergent right-coefficient power series
$\sum_{k=0}^\infty x^k a_k$ throughout $B_{\mathbb{O}}(0, 1)$. -/
theorem hasSum_pow_mul_sliceMaclaurinCoeff
    {f : DivisionOctonionReal → DivisionOctonionReal}
    (hf : IsLeftSliceRegularOn f (Metric.ball (0 : DivisionOctonionReal) 1))
    {x : DivisionOctonionReal} (hx : x ∈ Metric.ball (0 : DivisionOctonionReal) 1) :
    HasSum (fun k : ℕ ↦ pow x k * sliceMaclaurinCoeff f k) (f x) := by
  have ha : ∀ r : ℝ, 0 ≤ r → r < 1 → Summable fun k : ℕ ↦ ‖sliceMaclaurinCoeff f k‖ * r ^ k :=
    fun r hr0 hr1 ↦ summable_norm_sliceMaclaurinCoeff_mul_pow hf hr0 hr1
  set g : DivisionOctonionReal → DivisionOctonionReal :=
    fun y ↦ ∑' k : ℕ, pow y k * sliceMaclaurinCoeff f k
  have hg : IsLeftSliceRegularOn g (Metric.ball (0 : DivisionOctonionReal) 1) :=
    isLeftSliceRegularOn_tsum_pow_mul ha
  have hreal : ∀ t : ℝ, t • (1 : DivisionOctonionReal) ∈ Metric.ball (0 : DivisionOctonionReal) 1 →
      g (t • (1 : DivisionOctonionReal)) = f (t • (1 : DivisionOctonionReal)) := by
    intro t ht
    rw [mem_ball_zero_iff, norm_smul, norm_one, mul_one] at ht
    set I₀ : DivisionOctonionReal := ⟨⟨0, 1, 0, 0⟩, 0⟩
    have hI₀ : I₀ ∈ imaginaryUnitSphere := imI_mem_imaginaryUnitSphere
    have htC : (t : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
      simpa [mem_ball_zero_iff] using ht
    have hm : ∀ m : Fin 4, HasSum
        (fun k : ℕ ↦
          pow (t • (1 : DivisionOctonionReal)) k *
            (sliceEmbed I₀
              (Complex.taylorCoeffZero
                (fun z : ℂ ↦ sliceProj I₀ (splittingFrame m) (f (sliceEmbed I₀ z))) k) *
              splittingFrame m))
        (sliceEmbed I₀ (sliceProj I₀ (splittingFrame m) (f (sliceEmbed I₀ (t : ℂ)))) *
          splittingFrame m) := by
      intro m
      have hdiff : DifferentiableOn ℂ
          (fun z : ℂ ↦ sliceProj I₀ (splittingFrame m) (f (sliceEmbed I₀ z)))
          (Metric.ball (0 : ℂ) 1) := by
        simpa [slicePreimage_ball hI₀ 1] using
          differentiableOn_sliceProj hf hI₀ (splittingFrame m)
      have hc := Complex.hasSum_taylorCoeffZero_mul_pow hdiff htC
      set L : ℂ →L[ℝ] DivisionOctonionReal :=
        (mulL.flip (splittingFrame m)).comp (sliceEmbedCLM I₀)
      have hmap := hc.map L L.continuous
      have hL : ∀ w : ℂ, L w = sliceEmbed I₀ w * splittingFrame m := fun w ↦ by
        simp [L, mulL_apply, sliceEmbedCLM_apply]
      rw [hL] at hmap
      refine hmap.congr_fun fun k ↦ ?_
      dsimp only [Function.comp_apply]
      rw [hL, mul_comm _ ((t : ℂ) ^ k), sliceEmbed_mul hI₀, sliceEmbed_mul_assoc',
        sliceEmbed_pow hI₀ (t : ℂ) k, sliceEmbed_ofReal I₀ t]
    have hsum_f : HasSum (fun k : ℕ ↦ pow (t • (1 : DivisionOctonionReal)) k *
        sliceMaclaurinCoeff f k) (f (t • (1 : DivisionOctonionReal))) := by
      have htot := hasSum_sum (s := (Finset.univ : Finset (Fin 4))) fun m _ ↦ hm m
      have hrhs : (∑ m : Fin 4,
          sliceEmbed I₀ (sliceProj I₀ (splittingFrame m) (f (sliceEmbed I₀ (t : ℂ)))) *
            splittingFrame m) = f (t • (1 : DivisionOctonionReal)) := by
        rw [sliceEmbed_ofReal I₀ t]
        exact sum_sliceEmbed_imI_sliceProj_splittingFrame (f (t • (1 : DivisionOctonionReal)))
      rw [hrhs] at htot
      refine htot.congr_fun fun k ↦ ?_
      simp only [sliceMaclaurinCoeff_def, Finset.mul_sum]
      rfl
    exact hsum_f.tsum_eq
  have heq : Set.EqOn g f (Metric.ball (0 : DivisionOctonionReal) 1) :=
    eqOn_of_isLeftSliceRegularOn_of_eqOn_real (isAxiallySymmetric_ball 1)
      (isSliceDomain_ball one_pos) hg hf hreal
  rw [← heq hx]
  exact (summable_pow_mul_of_mem_ball ha hx).hasSum

/-- **Octonionic Maclaurin Series Expansion (`tsum` form)**: for every left slice regular
function $f$ on $B_{\mathbb{O}}(0, 1)$ and every $x \in B_{\mathbb{O}}(0, 1)$,
$\sum_{k=0}^\infty x^k a_k = f(x)$. -/
theorem tsum_pow_mul_sliceMaclaurinCoeff
    {f : DivisionOctonionReal → DivisionOctonionReal}
    (hf : IsLeftSliceRegularOn f (Metric.ball (0 : DivisionOctonionReal) 1))
    {x : DivisionOctonionReal} (hx : x ∈ Metric.ball (0 : DivisionOctonionReal) 1) :
    (∑' k : ℕ, pow x k * sliceMaclaurinCoeff f k) = f x :=
  (hasSum_pow_mul_sliceMaclaurinCoeff hf hx).tsum_eq

/-- Uniqueness of Maclaurin coefficients: if $f(x) = \sum_{k=0}^\infty x^k b_k$ on
$B_{\mathbb{O}}(0, 1)$, then `sliceMaclaurinCoeff f k = b k` for every $k \in \mathbb{N}$. -/
theorem sliceMaclaurinCoeff_eq_of_hasSum
    {f : DivisionOctonionReal → DivisionOctonionReal} {b : ℕ → DivisionOctonionReal}
    (hsum : ∀ x ∈ Metric.ball (0 : DivisionOctonionReal) 1,
      HasSum (fun k : ℕ ↦ pow x k * b k) (f x))
    (k : ℕ) :
    sliceMaclaurinCoeff f k = b k := by
  set I₀ : DivisionOctonionReal := ⟨⟨0, 1, 0, 0⟩, 0⟩
  have hI₀ : I₀ ∈ imaginaryUnitSphere := imI_mem_imaginaryUnitSphere
  have hm : ∀ m : Fin 4,
      Complex.taylorCoeffZero
        (fun z : ℂ ↦ sliceProj I₀ (splittingFrame m) (f (sliceEmbed I₀ z))) k =
        sliceProj I₀ (splittingFrame m) (b k) := by
    intro m
    refine Complex.taylorCoeffZero_eq_of_hasSum_on_ball
      (a := fun n ↦ sliceProj I₀ (splittingFrame m) (b n)) (fun z hz ↦ ?_) k
    have hz' : sliceEmbed I₀ z ∈ Metric.ball (0 : DivisionOctonionReal) 1 := by
      simpa [mem_ball_zero_iff, norm_sliceEmbed hI₀] using hz
    have hmap := (hsum (sliceEmbed I₀ z) hz').map
      (sliceProjCLM I₀ (splittingFrame m)) (sliceProjCLM I₀ (splittingFrame m)).continuous
    rw [sliceProjCLM_apply] at hmap
    refine hmap.congr_fun fun n ↦ ?_
    dsimp only [Function.comp_apply]
    rw [sliceProjCLM_apply, ← sliceEmbed_pow hI₀ z n,
      sliceProj_sliceEmbed_mul hI₀ (splittingFrame m) (b n) (z ^ n), mul_comm]
  rw [sliceMaclaurinCoeff_def]
  change ∑ m : Fin 4,
      sliceEmbed I₀
        (Complex.taylorCoeffZero
          (fun z : ℂ ↦ sliceProj I₀ (splittingFrame m) (f (sliceEmbed I₀ z))) k) *
        splittingFrame m = b k
  simp_rw [hm]
  exact sum_sliceEmbed_imI_sliceProj_splittingFrame (b k)

end SliceMaclaurin

/-! ### 2. Sharp coefficient bounds and classical/half-space Bohr inequalities -/

section BohrCoefficientBounds

private lemma exists_unit_ortho_spanning
    (e₁ a₀ : DivisionOctonionReal) (he₁ : ‖e₁‖ = 1) :
    ∃ v : DivisionOctonionReal, ‖v‖ = 1 ∧ ⟪v, e₁⟫ = 0 ∧
      ‖a₀‖ ^ 2 = ⟪a₀, e₁⟫ ^ 2 + ⟪a₀, v⟫ ^ 2 := by
  set w : DivisionOctonionReal := a₀ - ⟪a₀, e₁⟫ • e₁
  have hw_orth : ⟪w, e₁⟫ = 0 := by
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, he₁, one_pow, mul_one,
      sub_self]
  have ha₀_sq : ‖a₀‖ ^ 2 = ‖w‖ ^ 2 + ⟪a₀, e₁⟫ ^ 2 := by
    have hadd : a₀ = w + ⟪a₀, e₁⟫ • e₁ := (sub_add_cancel a₀ _).symm
    have hnorm := norm_add_sq_real w (⟪a₀, e₁⟫ • e₁)
    rw [← hadd, real_inner_smul_right, hw_orth, mul_zero, mul_zero, add_zero, norm_smul, he₁,
      mul_one, Real.norm_eq_abs, sq_abs] at hnorm
    exact hnorm
  by_cases hw0 : w = 0
  · have hu_exists : ∃ u : DivisionOctonionReal, u - ⟪u, e₁⟫ • e₁ ≠ 0 := by
      by_contra h
      push Not at h
      have htop : (⊤ : Submodule ℝ DivisionOctonionReal) ≤ Submodule.span ℝ ({e₁} : Set _) := by
        intro u _
        have hu_eq : u = ⟪u, e₁⟫ • e₁ := sub_eq_zero.mp (h u)
        rw [hu_eq]
        exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton e₁))
      have hrank := Submodule.finrank_mono htop
      rw [finrank_top, finrank_eq_eight] at hrank
      have hspan : Module.finrank ℝ (Submodule.span ℝ ({e₁} : Set DivisionOctonionReal)) ≤ 1 :=
        (finrank_span_le_card ({e₁} : Set DivisionOctonionReal)).trans_eq (by simp)
      omega
    obtain ⟨u, hu⟩ := hu_exists
    set d : DivisionOctonionReal := u - ⟪u, e₁⟫ • e₁
    have hd_pos : 0 < ‖d‖ := norm_pos_iff.mpr hu
    set v : DivisionOctonionReal := ‖d‖⁻¹ • d
    have hv_norm : ‖v‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hd_pos.le), inv_mul_cancel₀ hd_pos.ne']
    have hv_orth : ⟪v, e₁⟫ = 0 := by
      rw [real_inner_smul_left, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
        he₁, one_pow, mul_one, sub_self, mul_zero]
    have ha₀_eq : a₀ = ⟪a₀, e₁⟫ • e₁ := sub_eq_zero.mp hw0
    have ha₀v : ⟪a₀, v⟫ = 0 := by
      rw [ha₀_eq, real_inner_smul_left, real_inner_comm v e₁, hv_orth, mul_zero]
    refine ⟨v, hv_norm, hv_orth, ?_⟩
    rw [ha₀_sq, hw0, norm_zero, zero_pow two_ne_zero, zero_add, ha₀v, zero_pow two_ne_zero,
      add_zero]
  · have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
    set v : DivisionOctonionReal := ‖w‖⁻¹ • w
    have hv_norm : ‖v‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hw_pos.le), inv_mul_cancel₀ hw_pos.ne']
    have hv_orth : ⟪v, e₁⟫ = 0 := by
      rw [real_inner_smul_left, hw_orth, mul_zero]
    have ha₀v : ⟪a₀, v⟫ = ‖w‖ := by
      have hadd : a₀ = w + ⟪a₀, e₁⟫ • e₁ := (sub_add_cancel a₀ _).symm
      rw [hadd, inner_add_left, real_inner_smul_left, real_inner_comm v e₁, hv_orth, mul_zero,
        add_zero, real_inner_smul_right, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
        inv_mul_cancel₀ hw_pos.ne', one_mul]
    refine ⟨v, hv_norm, hv_orth, ?_⟩
    rw [ha₀_sq, ha₀v, add_comm]

/-- **Xu's sharp coefficient inequality**: if $f$ is left slice regular on $B_{\mathbb{O}}(0, 1)$
and $\|f(x)\| \le 1$ for all $x \in B_{\mathbb{O}}(0, 1)$, then for every $k \ge 1$,
$\|a_k\| \le 1 - \|a_0\|^2$. -/
theorem norm_sliceMaclaurinCoeff_le
    {f : DivisionOctonionReal → DivisionOctonionReal}
    (hf : IsLeftSliceRegularOn f (Metric.ball (0 : DivisionOctonionReal) 1))
    (hbound : ∀ x ∈ Metric.ball (0 : DivisionOctonionReal) 1, ‖f x‖ ≤ 1)
    {k : ℕ} (hk : 1 ≤ k) :
    ‖sliceMaclaurinCoeff f k‖ ≤ 1 - ‖sliceMaclaurinCoeff f 0‖ ^ 2 := by
  set a₀ : DivisionOctonionReal := sliceMaclaurinCoeff f 0
  set aₖ : DivisionOctonionReal := sliceMaclaurinCoeff f k
  have ha₀_le : ‖a₀‖ ≤ 1 := by
    simpa [a₀] using hbound 0 (mem_ball_self one_pos)
  by_cases haₖ0 : aₖ = 0
  · rw [haₖ0, norm_zero]
    nlinarith [norm_nonneg a₀]
  · have haₖ_pos : 0 < ‖aₖ‖ := norm_pos_iff.mpr haₖ0
    set e₁ : DivisionOctonionReal := ‖aₖ‖⁻¹ • aₖ
    have he₁ : ‖e₁‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr haₖ_pos.le), inv_mul_cancel₀ haₖ_pos.ne']
    obtain ⟨v, hv_norm, hv_orth, ha₀_sq⟩ := exists_unit_ortho_spanning e₁ a₀ he₁
    set I : DivisionOctonionReal := v * star e₁
    have hI : I ∈ imaginaryUnitSphere := by
      rw [mem_imaginaryUnitSphere_iff_re]
      refine ⟨?_, ?_⟩
      · rw [← real_inner_eq_re_mul_star v e₁, hv_orth]
      · rw [norm_mul, norm_star, hv_norm, he₁, mul_one]
    have hIe₁ : I * e₁ = v := by
      dsimp [I]
      rw [mul_star_mul_right, ← norm_sq_eq_normSq, he₁, one_pow, one_smul]
    set h : ℂ → ℂ := fun z ↦ sliceProj I e₁ (f (sliceEmbed I z))
    have hh_diff : DifferentiableOn ℂ h (Metric.ball (0 : ℂ) 1) := by
      simpa [slicePreimage_ball hI 1] using differentiableOn_sliceProj hf hI e₁
    have hh_schur : Complex.IsDiskSchur h := by
      rw [Complex.isDiskSchur_iff]
      refine ⟨hh_diff, fun z hz ↦ ?_⟩
      have hz' : sliceEmbed I z ∈ Metric.ball (0 : DivisionOctonionReal) 1 := by
        simpa [mem_ball_zero_iff, norm_sliceEmbed hI] using hz
      exact (norm_sliceProj_le hI he₁ _).trans (hbound _ hz')
    have hh0_sq : ‖Complex.taylorCoeffZero h 0‖ ^ 2 = ‖a₀‖ ^ 2 := by
      rw [Complex.taylorCoeffZero_zero]
      dsimp [h]
      rw [sliceEmbed_zero, ← sliceMaclaurinCoeff_zero f, ← Complex.normSq_eq_norm_sq,
        Complex.normSq_apply, sliceProj_re, sliceProj_im, hIe₁, ← sq, ← sq, ha₀_sq]
    have hhk : Complex.taylorCoeffZero h k = (‖aₖ‖ : ℂ) := by
      have htc : Complex.taylorCoeffZero h k = sliceProj I e₁ aₖ := by
        refine Complex.taylorCoeffZero_eq_of_hasSum_on_ball
          (a := fun n ↦ sliceProj I e₁ (sliceMaclaurinCoeff f n)) (fun z hz ↦ ?_) k
        have hz' : sliceEmbed I z ∈ Metric.ball (0 : DivisionOctonionReal) 1 := by
          simpa [mem_ball_zero_iff, norm_sliceEmbed hI] using hz
        have hmap := (hasSum_pow_mul_sliceMaclaurinCoeff hf hz').map
          (sliceProjCLM I e₁) (sliceProjCLM I e₁).continuous
        rw [sliceProjCLM_apply] at hmap
        refine hmap.congr_fun fun n ↦ ?_
        dsimp only [Function.comp_apply]
        rw [sliceProjCLM_apply, ← sliceEmbed_pow hI z n,
          sliceProj_sliceEmbed_mul hI e₁ (sliceMaclaurinCoeff f n) (z ^ n), mul_comm]
      rw [htc]
      apply Complex.ext
      · rw [sliceProj_re, Complex.ofReal_re, real_inner_smul_right, real_inner_self_eq_norm_sq, sq,
          ← mul_assoc, inv_mul_cancel₀ haₖ_pos.ne', one_mul]
      · rw [sliceProj_im, Complex.ofReal_im, hIe₁]
        have haₖ_eq : aₖ = ‖aₖ‖ • e₁ := by
          rw [smul_smul, mul_inv_cancel₀ haₖ_pos.ne', one_smul]
        rw [haₖ_eq, real_inner_smul_left, real_inner_comm v e₁, hv_orth, mul_zero]
    have hwiener := hh_schur.norm_taylorCoeffZero_le hk
    rw [hhk, Complex.norm_real, Real.norm_of_nonneg haₖ_pos.le] at hwiener
    linarith

/-- **Ren--Wang octonionic Carath\'eodory coefficient inequality**: if $f$ is left slice regular
on $B_{\mathbb{O}}(0, 1)$ and $\mathrm{Re}(f(x)) \le 1$ for all $x \in B_{\mathbb{O}}(0, 1)$, then
for every $k \ge 1$, $\|a_k\| \le 2 (1 - \mathrm{Re}(a_0))$. -/
theorem norm_sliceMaclaurinCoeff_le_of_re_le
    {f : DivisionOctonionReal → DivisionOctonionReal}
    (hf : IsLeftSliceRegularOn f (Metric.ball (0 : DivisionOctonionReal) 1))
    (hre : ∀ x ∈ Metric.ball (0 : DivisionOctonionReal) 1, (f x).fst.re ≤ 1)
    {k : ℕ} (hk : 1 ≤ k) :
    ‖sliceMaclaurinCoeff f k‖ ≤ 2 * (1 - (sliceMaclaurinCoeff f 0).fst.re) := by
  set aₖ : DivisionOctonionReal := sliceMaclaurinCoeff f k
  set s : ℝ := aₖ.fst.re
  set v : DivisionOctonionReal := aₖ - s • (1 : DivisionOctonionReal)
  obtain ⟨I, hI, hslice⟩ :=
    exists_mem_imaginaryUnitSphere_sliceEmbed_add s (sub_re_smul_one_mem_imaginary aₖ)
  have haₖ_eq : sliceEmbed I ⟨s, ‖v‖⟩ = aₖ := by
    rw [hslice, add_sub_cancel]
  set p : ℂ → ℂ := fun z ↦ sliceProj I 1 (f (sliceEmbed I z))
  set g : ℂ → ℂ := fun z ↦ 1 - p z
  have hp_diff : DifferentiableOn ℂ p (Metric.ball (0 : ℂ) 1) := by
    simpa [slicePreimage_ball hI 1] using differentiableOn_sliceProj hf hI 1
  have hg_cara : Complex.IsCaratheodoryOnDisc g := by
    rw [Complex.isCaratheodoryOnDisc_iff]
    refine ⟨(differentiableOn_const (1 : ℂ)).sub hp_diff, fun z hz ↦ ?_⟩
    have hz' : sliceEmbed I z ∈ Metric.ball (0 : DivisionOctonionReal) 1 := by
      simpa [mem_ball_zero_iff, norm_sliceEmbed hI] using hz
    have hproj1 : (p z).re = (f (sliceEmbed I z)).fst.re := by
      rw [sliceProj_re, real_inner_eq_re_mul_star, star_one, mul_one]
    dsimp [g]
    rw [hproj1]
    linarith [hre _ hz']
  have hg0_re : (g 0).re = 1 - (sliceMaclaurinCoeff f 0).fst.re := by
    simp only [g, p, Complex.sub_re, Complex.one_re, sliceProj_re, sliceEmbed_zero,
      real_inner_eq_re_mul_star, star_one, mul_one, sliceMaclaurinCoeff_zero]
  have hpk : Complex.taylorCoeffZero p k = sliceProj I 1 aₖ := by
    refine Complex.taylorCoeffZero_eq_of_hasSum_on_ball
      (a := fun n ↦ sliceProj I 1 (sliceMaclaurinCoeff f n)) (fun z hz ↦ ?_) k
    have hz' : sliceEmbed I z ∈ Metric.ball (0 : DivisionOctonionReal) 1 := by
      simpa [mem_ball_zero_iff, norm_sliceEmbed hI] using hz
    have hmap := (hasSum_pow_mul_sliceMaclaurinCoeff hf hz').map
      (sliceProjCLM I 1) (sliceProjCLM I 1).continuous
    rw [sliceProjCLM_apply] at hmap
    refine hmap.congr_fun fun n ↦ ?_
    dsimp only [Function.comp_apply]
    rw [sliceProjCLM_apply, ← sliceEmbed_pow hI z n,
      sliceProj_sliceEmbed_mul hI 1 (sliceMaclaurinCoeff f n) (z ^ n), mul_comm]
  have hproj_one : sliceProj I 1 1 = 1 := by
    apply Complex.ext
    · rw [sliceProj_re, Complex.one_re, real_inner_self_eq_norm_sq, norm_one, one_pow]
    · rw [sliceProj_im, Complex.one_im, mul_one, real_inner_eq_re_mul_star, one_mul]
      simp [star_fst, mem_imaginary_iff_re.mp hI.1]
  have hpak : sliceProj I 1 aₖ = ⟨s, ‖v‖⟩ := by
    calc sliceProj I 1 aₖ
        = sliceProj I 1 (sliceEmbed I ⟨s, ‖v‖⟩ * 1) := by rw [haₖ_eq, mul_one]
      _ = ⟨s, ‖v‖⟩ * sliceProj I 1 1 := sliceProj_sliceEmbed_mul hI 1 1 ⟨s, ‖v‖⟩
      _ = ⟨s, ‖v‖⟩ := by rw [hproj_one, mul_one]
  have hgk_norm : ‖iteratedDeriv k g 0 / (k.factorial : ℂ)‖ = ‖aₖ‖ := by
    have hp_c : ContDiffAt ℂ k p 0 :=
      (hp_diff.analyticAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))).contDiffAt
    have hderiv_g : iteratedDeriv k g 0 = -iteratedDeriv k p 0 := by
      have hg_eq : g = (fun _ : ℂ ↦ (1 : ℂ)) - p := rfl
      rw [hg_eq, iteratedDeriv_sub contDiffAt_const hp_c]
      have hnpos : k ≠ 0 := by omega
      simp [iteratedDeriv_const, hnpos]
    rw [hderiv_g, neg_div, norm_neg, ← Complex.taylorCoeffZero_def, hpk, hpak, ← norm_sliceEmbed hI,
      haₖ_eq]
  have hcara := hg_cara.norm_iteratedDeriv_zero_div_factorial_le hk
  rwa [hgk_norm, hg0_re] at hcara

/-- **Xu's classical Bohr inequality on $\mathbb{B}$**: if $f$ is left slice regular on
$B_{\mathbb{O}}(0, 1)$ with $\|f(x)\| \le 1$ for all $x \in B_{\mathbb{O}}(0, 1)$, then
$\sum_{k=0}^\infty \|x^k a_k\| \le 1$ for every $x \in \mathbb{O}$ with $\|x\| \le \frac{1}{3}$. -/
theorem bohr_tsum_norm_pow_mul_le_one
    {f : DivisionOctonionReal → DivisionOctonionReal}
    (hf : IsLeftSliceRegularOn f (Metric.ball (0 : DivisionOctonionReal) 1))
    (hbound : ∀ x ∈ Metric.ball (0 : DivisionOctonionReal) 1, ‖f x‖ ≤ 1)
    {x : DivisionOctonionReal} (hx : ‖x‖ ≤ 1 / 3) :
    (∑' k : ℕ, ‖pow x k * sliceMaclaurinCoeff f k‖) ≤ 1 := by
  have hx1 : x ∈ Metric.ball (0 : DivisionOctonionReal) 1 := by
    rw [mem_ball_zero_iff]
    linarith
  have hsum := summable_norm_pow_mul_sliceMaclaurinCoeff hf hx1
  rw [hsum.tsum_eq_zero_add]
  simp only [pow_zero, one_mul, sliceMaclaurinCoeff_zero]
  have ha₀ : ‖f 0‖ ≤ 1 := hbound 0 (mem_ball_self one_pos)
  have h1a₀ : 0 ≤ 1 - ‖f 0‖ ^ 2 := by nlinarith [norm_nonneg (f 0)]
  have hgeom : Summable (fun k : ℕ ↦ ((1 - ‖f 0‖ ^ 2) * ‖x‖) * ‖x‖ ^ k) :=
    (summable_geometric_of_lt_one (norm_nonneg x) (by linarith)).mul_left ((1 - ‖f 0‖ ^ 2) * ‖x‖)
  have htail : (∑' k : ℕ, ‖pow x (k + 1) * sliceMaclaurinCoeff f (k + 1)‖) ≤
      ((1 - ‖f 0‖ ^ 2) * ‖x‖) * (1 - ‖x‖)⁻¹ := by
    refine (((summable_nat_add_iff 1).mpr hsum).tsum_le_tsum (fun k ↦ ?_) hgeom).trans_eq
      (by rw [tsum_mul_left, tsum_geometric_of_lt_one (norm_nonneg x) (by linarith)])
    have hcoeff := norm_sliceMaclaurinCoeff_le hf hbound (Nat.le_add_left 1 k)
    rw [sliceMaclaurinCoeff_zero] at hcoeff
    rw [norm_mul, norm_pow]
    exact (mul_le_mul_of_nonneg_left hcoeff (pow_nonneg (norm_nonneg x) (k + 1))).trans_eq
      (by rw [_root_.pow_succ']; ring)
  have hx_half : ‖x‖ * (1 - ‖x‖)⁻¹ ≤ 1 / 2 := by
    rw [← div_eq_mul_inv, div_le_iff₀ (by linarith)]
    linarith
  have hmul : ((1 - ‖f 0‖ ^ 2) * ‖x‖) * (1 - ‖x‖)⁻¹ ≤ (1 - ‖f 0‖ ^ 2) * (1 / 2) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hx_half h1a₀
  nlinarith [htail, hmul, sq_nonneg (1 - ‖f 0‖)]

/-- **Xu's half-space Bohr inequality on $\mathbb{B}$**: if $f$ is left slice regular on
$B_{\mathbb{O}}(0, 1)$ with $\mathrm{Re}(f(x)) \le 1$ for all $x \in B_{\mathbb{O}}(0, 1)$, then
$\sum_{k=1}^\infty \|x^k a_k\| \le 1 - \mathrm{Re}(f(0))$ for every $x \in \mathbb{O}$ with
$\|x\| \le \frac{1}{3}$. -/
theorem halfSpace_tsum_norm_pow_mul_le
    {f : DivisionOctonionReal → DivisionOctonionReal}
    (hf : IsLeftSliceRegularOn f (Metric.ball (0 : DivisionOctonionReal) 1))
    (hre : ∀ x ∈ Metric.ball (0 : DivisionOctonionReal) 1, (f x).fst.re ≤ 1)
    {x : DivisionOctonionReal} (hx : ‖x‖ ≤ 1 / 3) :
    (∑' k : ℕ, ‖pow x (k + 1) * sliceMaclaurinCoeff f (k + 1)‖) ≤ 1 - (f 0).fst.re := by
  have hx1 : x ∈ Metric.ball (0 : DivisionOctonionReal) 1 := by
    rw [mem_ball_zero_iff]
    linarith
  have hsum := (summable_nat_add_iff 1).mpr (summable_norm_pow_mul_sliceMaclaurinCoeff hf hx1)
  have ha₀ : 0 ≤ 1 - (f 0).fst.re := by
    linarith [hre 0 (mem_ball_self one_pos)]
  have hgeom : Summable (fun k : ℕ ↦ (2 * (1 - (f 0).fst.re) * ‖x‖) * ‖x‖ ^ k) :=
    (summable_geometric_of_lt_one (norm_nonneg x) (by linarith)).mul_left
      (2 * (1 - (f 0).fst.re) * ‖x‖)
  have htail : (∑' k : ℕ, ‖pow x (k + 1) * sliceMaclaurinCoeff f (k + 1)‖) ≤
      (2 * (1 - (f 0).fst.re) * ‖x‖) * (1 - ‖x‖)⁻¹ := by
    refine (hsum.tsum_le_tsum (fun k ↦ ?_) hgeom).trans_eq
      (by rw [tsum_mul_left, tsum_geometric_of_lt_one (norm_nonneg x) (by linarith)])
    have hcoeff := norm_sliceMaclaurinCoeff_le_of_re_le hf hre (Nat.le_add_left 1 k)
    rw [sliceMaclaurinCoeff_zero] at hcoeff
    rw [norm_mul, norm_pow]
    exact (mul_le_mul_of_nonneg_left hcoeff (pow_nonneg (norm_nonneg x) (k + 1))).trans_eq
      (by rw [_root_.pow_succ']; ring)
  have hx_half : ‖x‖ * (1 - ‖x‖)⁻¹ ≤ 1 / 2 := by
    rw [← div_eq_mul_inv, div_le_iff₀ (by linarith)]
    linarith
  have hmul : (2 * (1 - (f 0).fst.re) * ‖x‖) * (1 - ‖x‖)⁻¹ ≤
      (2 * (1 - (f 0).fst.re)) * (1 / 2) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hx_half (by linarith)
  linarith

end BohrCoefficientBounds

/-! ### 3. Extremal slice Möbius and Carathéodory families and sharpness -/

section ExtremalFamilies

/-- The octonionic slice M\"obius extremal family on $B_{\mathbb{O}}(0, 1)$ parameterized by
$a \in \mathbb{R}$ and $u \in \mathbb{O}$:
$f_{a, u}(x) := a u - \sum_{k=1}^\infty x^k \bigl((1 - a^2) a^{k-1} u\bigr)$.
For $a \in (-1, 1)$ and $\|u\| = 1$, $f_{a, u}$ is slice regular on $B_{\mathbb{O}}(0, 1)$,
satisfies $\|f_{a, u}(x)\| < 1$ on $B_{\mathbb{O}}(0, 1)$, and has Maclaurin coefficients
$a_0 = a u$ and $a_k = -(1 - a^2) a^{k-1} u$ ($k \ge 1$). -/
noncomputable def sliceBallMobius (a : ℝ) (u x : DivisionOctonionReal) : DivisionOctonionReal :=
  a • u - ∑' k : ℕ, pow x (k + 1) * (((1 - a ^ 2) * a ^ k) • u)

/-- Definitional unfolding of `TauCeti.DivisionOctonionReal.sliceBallMobius`. -/
theorem sliceBallMobius_def (a : ℝ) (u x : DivisionOctonionReal) :
    sliceBallMobius a u x =
      a • u - ∑' k : ℕ, pow x (k + 1) * (((1 - a ^ 2) * a ^ k) • u) :=
  rfl

/-- Evaluation of `TauCeti.DivisionOctonionReal.sliceBallMobius a u` at $0$: $f_{a, u}(0) = a u$.
-/
@[simp]
theorem sliceBallMobius_zero (a : ℝ) (u : DivisionOctonionReal) :
    sliceBallMobius a u 0 = a • u := by
  rw [sliceBallMobius_def]
  simp

private lemma summable_norm_sliceBallMobius_coeff (a : ℝ) (ha : |a| < 1)
    (u : DivisionOctonionReal) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable fun n : ℕ ↦
      ‖if n = 0 then a • u else -(((1 - a ^ 2) * a ^ (n - 1)) • u)‖ * r ^ n := by
  have har0 : 0 ≤ |a| * r := mul_nonneg (abs_nonneg a) hr0
  have har1 : |a| * r < 1 := by
    have h1 : |a| * r ≤ 1 * r := mul_le_mul_of_nonneg_right ha.le hr0
    linarith
  have hgeom : Summable fun n : ℕ ↦ (|1 - a ^ 2| * ‖u‖ * r) * (|a| * r) ^ n :=
    (summable_geometric_of_lt_one har0 har1).mul_left (|1 - a ^ 2| * ‖u‖ * r)
  rw [← summable_nat_add_iff 1]
  refine hgeom.congr fun k ↦ ?_
  simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, norm_neg, norm_smul,
    Real.norm_eq_abs, abs_mul, abs_pow, _root_.pow_succ', mul_pow]
  ring

/-- Power-series expansion of `sliceBallMobius a u` on $B_{\mathbb{O}}(0, 1)$ for $a \in (-1, 1)$.
-/
theorem hasSum_sliceBallMobius {a : ℝ} (ha : a ∈ Set.Ioo (-1 : ℝ) 1) (u : DivisionOctonionReal)
    {x : DivisionOctonionReal} (hx : x ∈ Metric.ball (0 : DivisionOctonionReal) 1) :
    HasSum
      (fun n : ℕ ↦
        pow x n * (if n = 0 then a • u else -(((1 - a ^ 2) * a ^ (n - 1)) • u)))
      (sliceBallMobius a u x) := by
  have ha_abs : |a| < 1 := abs_lt.mpr ha
  have hsum_all : Summable fun n : ℕ ↦
      pow x n * (if n = 0 then a • u else -(((1 - a ^ 2) * a ^ (n - 1)) • u)) :=
    summable_pow_mul_of_mem_ball
      (fun r hr0 hr1 ↦ summable_norm_sliceBallMobius_coeff a ha_abs u hr0 hr1) hx
  have heq : (∑' n : ℕ, pow x n *
      (if n = 0 then a • u else -(((1 - a ^ 2) * a ^ (n - 1)) • u))) =
      sliceBallMobius a u x := by
    rw [hsum_all.tsum_eq_zero_add]
    simp only [pow_zero, one_mul, ↓reduceIte, Nat.succ_ne_zero, Nat.add_sub_cancel, mul_neg,
      tsum_neg, sliceBallMobius_def, sub_eq_add_neg]
  rw [← heq]
  exact hsum_all.hasSum

/-- Left slice regularity of `sliceBallMobius a u` on $B_{\mathbb{O}}(0, 1)$ for $a \in (-1, 1)$.
-/
theorem isLeftSliceRegularOn_sliceBallMobius {a : ℝ} (ha : a ∈ Set.Ioo (-1 : ℝ) 1)
    (u : DivisionOctonionReal) :
    IsLeftSliceRegularOn (sliceBallMobius a u) (Metric.ball (0 : DivisionOctonionReal) 1) := by
  have ha_abs : |a| < 1 := abs_lt.mpr ha
  refine (isLeftSliceRegularOn_tsum_pow_mul
    (fun r hr0 hr1 ↦ summable_norm_sliceBallMobius_coeff a ha_abs u hr0 hr1)).congr_of_isOpen
    isOpen_ball fun x hx ↦ ?_
  exact (hasSum_sliceBallMobius ha u hx).tsum_eq

/-- Slice Maclaurin coefficients of `sliceBallMobius a u` for $a \in (-1, 1)$. -/
theorem sliceMaclaurinCoeff_sliceBallMobius {a : ℝ} (ha : a ∈ Set.Ioo (-1 : ℝ) 1)
    (u : DivisionOctonionReal) (n : ℕ) :
    sliceMaclaurinCoeff (sliceBallMobius a u) n =
      if n = 0 then a • u else -(((1 - a ^ 2) * a ^ (n - 1)) • u) :=
  sliceMaclaurinCoeff_eq_of_hasSum (fun _ hx ↦ hasSum_sliceBallMobius ha u hx) n

/-- On every slice $\iota_I(z)$ ($I \in \mathbb{S}_{\mathbb{O}}$, $z \in B_{\mathbb{C}}(0, 1)$),
`sliceBallMobius a u (sliceEmbed I z) = sliceEmbed I (Complex.diskMoebiusSub a z) * u`. -/
theorem sliceBallMobius_sliceEmbed {a : ℝ} (ha : a ∈ Set.Ioo (-1 : ℝ) 1)
    (u : DivisionOctonionReal) {I : DivisionOctonionReal} (hI : I ∈ imaginaryUnitSphere)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    sliceBallMobius a u (sliceEmbed I z) = sliceEmbed I (Complex.diskMoebiusSub a z) * u := by
  have hz' : sliceEmbed I z ∈ Metric.ball (0 : DivisionOctonionReal) 1 := by
    simpa [mem_ball_zero_iff, norm_sliceEmbed hI] using hz
  have hOct := hasSum_sliceBallMobius ha u hz'
  set L : ℂ →L[ℝ] DivisionOctonionReal := (mulL.flip u).comp (sliceEmbedCLM I)
  have hC := (Complex.hasSum_diskMoebiusSub ha hz).map L L.continuous
  have hL : ∀ w : ℂ, L w = sliceEmbed I w * u := fun w ↦ by
    simp [L, mulL_apply, sliceEmbedCLM_apply]
  rw [hL] at hC
  refine hOct.unique (hC.congr_fun fun n ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [hL, ← sliceEmbed_pow hI z n]
  rcases n with _ | k
  · simp [sliceEmbed_ofReal I a]
  · simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, mul_neg]
    have hcoeff : -((1 - a ^ 2 : ℝ) : ℂ) * (a : ℂ) ^ k =
        (((-((1 - a ^ 2) * a ^ k) : ℝ)) : ℂ) := by
      push_cast
      ring
    rw [mul_comm _ (z ^ (k + 1)), sliceEmbed_mul hI, hcoeff, sliceEmbed_mul_assoc',
      sliceEmbed_ofReal I, smul_mul_assoc, one_mul, neg_smul, mul_neg]

/-- Strict unit-ball mapping property of `sliceBallMobius a u`: for $a \in (-1, 1)$ and $\|u\| = 1$,
$\|f_{a, u}(x)\| < 1$ for every $x \in B_{\mathbb{O}}(0, 1)$. -/
theorem norm_sliceBallMobius_lt_one {a : ℝ} (ha : a ∈ Set.Ioo (-1 : ℝ) 1)
    {u : DivisionOctonionReal} (hu : ‖u‖ = 1)
    {x : DivisionOctonionReal} (hx : x ∈ Metric.ball (0 : DivisionOctonionReal) 1) :
    ‖sliceBallMobius a u x‖ < 1 := by
  obtain ⟨I, hI, z, rfl, hznorm, _⟩ := exists_mem_imaginaryUnitSphere_sliceEmbed_eq x
  have hz : z ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, hznorm]
    exact mem_ball_zero_iff.mp hx
  rw [sliceBallMobius_sliceEmbed ha u hI hz, norm_mul, hu, mul_one, norm_sliceEmbed hI]
  exact mem_ball_zero_iff.mp (Complex.mapsTo_ball_diskMoebiusSub ha hz)

/-- **Sharpness of Xu's classical Bohr radius $1 / 3$**: for every $r \in (1 / 3, 1)$, there exist
a slice regular self-map $f$ of $B_{\mathbb{O}}(0, 1)$ ($\|f(x)\| < 1$ on $B_{\mathbb{O}}(0, 1)$)
and a point $x \in B_{\mathbb{O}}(0, 1)$ with $\|x\| = r$ such that
$\sum_{k=0}^\infty \|x^k a_k\| > 1$. -/
theorem exists_strict_bohr_of_one_third_lt {r : ℝ} (hr : r ∈ Set.Ioo (1 / 3 : ℝ) 1) :
    ∃ (f : DivisionOctonionReal → DivisionOctonionReal) (x : DivisionOctonionReal),
      IsSliceRegularOn f (Metric.ball (0 : DivisionOctonionReal) 1) ∧
      (∀ y ∈ Metric.ball (0 : DivisionOctonionReal) 1, ‖f y‖ < 1) ∧
      ‖x‖ = r ∧ 1 < ∑' k : ℕ, ‖pow x k * sliceMaclaurinCoeff f k‖ := by
  have hr0 : 0 < r := by linarith [hr.1]
  set b : ℝ := max 0 ((1 - r) / (2 * r))
  have hb1 : b < 1 := max_lt zero_lt_one ((div_lt_one (by positivity)).mpr (by linarith [hr.1]))
  set a : ℝ := (b + 1) / 2
  have ha0 : 0 < a := by dsimp [a, b]; linarith [le_max_left (0 : ℝ) ((1 - r) / (2 * r))]
  have ha1 : a < 1 := by dsimp [a]; linarith
  have ha_oo : a ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith, ha1⟩
  have hab : (1 - r) / (2 * r) < a :=
    (le_max_right (0 : ℝ) ((1 - r) / (2 * r))).trans_lt (by dsimp [a]; linarith)
  have h2ar : 1 < (1 + 2 * a) * r := by
    linarith [(div_lt_iff₀ (show 0 < 2 * r by positivity)).mp hab]
  set f : DivisionOctonionReal → DivisionOctonionReal := sliceBallMobius a 1
  set x : DivisionOctonionReal := r • (1 : DivisionOctonionReal)
  have hx_norm : ‖x‖ = r := by
    rw [norm_smul, norm_one, mul_one, Real.norm_of_nonneg hr0.le]
  have hx_ball : x ∈ Metric.ball (0 : DivisionOctonionReal) 1 := by
    rw [mem_ball_zero_iff, hx_norm]
    exact hr.2
  have hf_left : IsLeftSliceRegularOn f (Metric.ball (0 : DivisionOctonionReal) 1) :=
    isLeftSliceRegularOn_sliceBallMobius ha_oo 1
  have hf_reg : IsSliceRegularOn f (Metric.ball (0 : DivisionOctonionReal) 1) :=
    (isLeftSliceRegularOn_iff_isSliceRegularOn (isAxiallySymmetric_ball 1)
      (isSliceDomain_ball one_pos)).mp hf_left
  refine ⟨f, x, hf_reg, fun y hy ↦ norm_sliceBallMobius_lt_one ha_oo norm_one hy, hx_norm, ?_⟩
  have hsum := summable_norm_pow_mul_sliceMaclaurinCoeff hf_left hx_ball
  rw [hsum.tsum_eq_zero_add]
  have ha0_term : ‖pow x 0 * sliceMaclaurinCoeff f 0‖ = a := by
    rw [pow_zero, one_mul, sliceMaclaurinCoeff_sliceBallMobius ha_oo 1 0]
    simp only [↓reduceIte, norm_smul, norm_one, mul_one, Real.norm_of_nonneg ha0.le]
  rw [ha0_term]
  have har0 : 0 ≤ a * r := mul_nonneg ha0.le hr0.le
  have har1 : a * r < 1 := by nlinarith [hr.2]
  have hterm : (fun k : ℕ ↦ ‖pow x (k + 1) * sliceMaclaurinCoeff f (k + 1)‖) =
      fun k : ℕ ↦ ((1 - a ^ 2) * r) * (a * r) ^ k := by
    ext k
    rw [sliceMaclaurinCoeff_sliceBallMobius ha_oo 1 (k + 1)]
    have hnn1 : 0 ≤ 1 - a ^ 2 := by nlinarith
    have hnn2 : 0 ≤ a ^ k := pow_nonneg ha0.le k
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, norm_mul, norm_pow, hx_norm,
      norm_neg, norm_smul, norm_one, mul_one, Real.norm_eq_abs, abs_of_nonneg hnn2, mul_pow]
    rw [abs_of_nonneg hnn1, _root_.pow_succ']
    ring
  rw [hterm, tsum_mul_left, tsum_geometric_of_lt_one har0 har1]
  have hid : a + ((1 - a ^ 2) * r) * (1 - a * r)⁻¹ - 1 =
      (1 - a) * ((1 + 2 * a) * r - 1) * (1 - a * r)⁻¹ := by
    field_simp [(show 0 < 1 - a * r by linarith).ne']
    ring
  have hpos : 0 < (1 - a) * ((1 + 2 * a) * r - 1) * (1 - a * r)⁻¹ :=
    mul_pos (mul_pos (by linarith) (by linarith)) (inv_pos.mpr (by linarith))
  linarith

/-- The octonionic half-space Carath\'eodory extremal family on $B_{\mathbb{O}}(0, 1)$
parameterized by $a \in \mathbb{R}$:
$g_a(x) := a \cdot 1 - \sum_{k=1}^\infty x^k \bigl(2(1 - a) \cdot 1\bigr)$.
For $a < 1$, $g_a$ is slice regular on $B_{\mathbb{O}}(0, 1)$, satisfies
$\mathrm{Re}(g_a(x)) < 1$ on $B_{\mathbb{O}}(0, 1)$, and has Maclaurin coefficients
$a_0 = a \cdot 1$ and $a_k = -2(1 - a) \cdot 1$ ($k \ge 1$). -/
noncomputable def sliceHalfSpaceExtremal (a : ℝ) (x : DivisionOctonionReal) :
    DivisionOctonionReal :=
  a • (1 : DivisionOctonionReal) -
    ∑' k : ℕ, pow x (k + 1) * ((2 * (1 - a)) • (1 : DivisionOctonionReal))

/-- Definitional unfolding of `TauCeti.DivisionOctonionReal.sliceHalfSpaceExtremal`. -/
theorem sliceHalfSpaceExtremal_def (a : ℝ) (x : DivisionOctonionReal) :
    sliceHalfSpaceExtremal a x =
      a • (1 : DivisionOctonionReal) -
        ∑' k : ℕ, pow x (k + 1) * ((2 * (1 - a)) • (1 : DivisionOctonionReal)) :=
  rfl

/-- Evaluation of `TauCeti.DivisionOctonionReal.sliceHalfSpaceExtremal a` at $0$:
$g_a(0) = a \cdot 1$. -/
@[simp]
theorem sliceHalfSpaceExtremal_zero (a : ℝ) :
    sliceHalfSpaceExtremal a 0 = a • (1 : DivisionOctonionReal) := by
  rw [sliceHalfSpaceExtremal_def]
  simp

private lemma summable_norm_sliceHalfSpaceExtremal_coeff (a : ℝ)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable fun n : ℕ ↦
      ‖if n = 0 then a • (1 : DivisionOctonionReal)
        else -((2 * (1 - a)) • (1 : DivisionOctonionReal))‖ * r ^ n := by
  have hgeom : Summable fun n : ℕ ↦ (|2 * (1 - a)| * r) * r ^ n :=
    (summable_geometric_of_lt_one hr0 hr1).mul_left (|2 * (1 - a)| * r)
  rw [← summable_nat_add_iff 1]
  refine hgeom.congr fun k ↦ ?_
  simp only [Nat.succ_ne_zero, ↓reduceIte, norm_neg, norm_smul, norm_one, mul_one,
    Real.norm_eq_abs, _root_.pow_succ']
  ring

/-- Power-series expansion of `sliceHalfSpaceExtremal a` on $B_{\mathbb{O}}(0, 1)$. -/
theorem hasSum_sliceHalfSpaceExtremal (a : ℝ)
    {x : DivisionOctonionReal} (hx : x ∈ Metric.ball (0 : DivisionOctonionReal) 1) :
    HasSum
      (fun n : ℕ ↦
        pow x n *
          (if n = 0 then a • (1 : DivisionOctonionReal)
            else -((2 * (1 - a)) • (1 : DivisionOctonionReal))))
      (sliceHalfSpaceExtremal a x) := by
  have hsum_all : Summable fun n : ℕ ↦
      pow x n *
        (if n = 0 then a • (1 : DivisionOctonionReal)
          else -((2 * (1 - a)) • (1 : DivisionOctonionReal))) :=
    summable_pow_mul_of_mem_ball
      (fun r hr0 hr1 ↦ summable_norm_sliceHalfSpaceExtremal_coeff a hr0 hr1) hx
  have heq : (∑' n : ℕ, pow x n *
      (if n = 0 then a • (1 : DivisionOctonionReal)
        else -((2 * (1 - a)) • (1 : DivisionOctonionReal)))) =
      sliceHalfSpaceExtremal a x := by
    rw [hsum_all.tsum_eq_zero_add]
    simp only [pow_zero, one_mul, ↓reduceIte, Nat.succ_ne_zero, mul_neg, tsum_neg,
      sliceHalfSpaceExtremal_def, sub_eq_add_neg]
  rw [← heq]
  exact hsum_all.hasSum

/-- Left slice regularity of `sliceHalfSpaceExtremal a` on $B_{\mathbb{O}}(0, 1)$. -/
theorem isLeftSliceRegularOn_sliceHalfSpaceExtremal (a : ℝ) :
    IsLeftSliceRegularOn (sliceHalfSpaceExtremal a) (Metric.ball (0 : DivisionOctonionReal) 1) := by
  refine (isLeftSliceRegularOn_tsum_pow_mul
    (fun r hr0 hr1 ↦ summable_norm_sliceHalfSpaceExtremal_coeff a hr0 hr1)).congr_of_isOpen
    isOpen_ball fun x hx ↦ ?_
  exact (hasSum_sliceHalfSpaceExtremal a hx).tsum_eq

/-- Slice Maclaurin coefficients of `sliceHalfSpaceExtremal a`. -/
theorem sliceMaclaurinCoeff_sliceHalfSpaceExtremal (a : ℝ) (n : ℕ) :
    sliceMaclaurinCoeff (sliceHalfSpaceExtremal a) n =
      if n = 0 then a • (1 : DivisionOctonionReal)
      else -((2 * (1 - a)) • (1 : DivisionOctonionReal)) :=
  sliceMaclaurinCoeff_eq_of_hasSum (fun _ hx ↦ hasSum_sliceHalfSpaceExtremal a hx) n

/-- On every slice $\iota_I(z)$ ($I \in \mathbb{S}_{\mathbb{O}}$, $z \in B_{\mathbb{C}}(0, 1)$),
`sliceHalfSpaceExtremal a (sliceEmbed I z) =
sliceEmbed I (1 - (1 - a : ℂ) * Complex.cayleyCaratheodoryKernel z)`. -/
theorem sliceHalfSpaceExtremal_sliceEmbed (a : ℝ)
    {I : DivisionOctonionReal} (hI : I ∈ imaginaryUnitSphere)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    sliceHalfSpaceExtremal a (sliceEmbed I z) =
      sliceEmbed I (1 - ((1 - a : ℝ) : ℂ) * Complex.cayleyCaratheodoryKernel z) := by
  have hz' : sliceEmbed I z ∈ Metric.ball (0 : DivisionOctonionReal) 1 := by
    simpa [mem_ball_zero_iff, norm_sliceEmbed hI] using hz
  have hOct := hasSum_sliceHalfSpaceExtremal a hz'
  have hC0 := Complex.hasSum_cayleyCaratheodoryKernel hz
  have hC : HasSum
      (fun n : ℕ ↦
        (if n = 0 then (a : ℂ) else -((2 * (1 - a) : ℝ) : ℂ)) * z ^ n)
      (1 - ((1 - a : ℝ) : ℂ) * Complex.cayleyCaratheodoryKernel z) := by
    have h1 : HasSum (fun n : ℕ ↦ if n = 0 then (1 : ℂ) else 0) 1 :=
      hasSum_ite_eq (0 : ℕ) (1 : ℂ)
    have h2 := hC0.mul_left ((1 - a : ℝ) : ℂ)
    refine (h1.sub h2).congr_fun fun n ↦ ?_
    rcases n with _ | k
    · simp only [↓reduceIte]
      push_cast
      ring
    · simp only [Nat.succ_ne_zero, ↓reduceIte, zero_sub]
      push_cast
      ring
  have hmap := hC.map (sliceEmbedCLM I) (sliceEmbedCLM I).continuous
  rw [sliceEmbedCLM_apply] at hmap
  refine hOct.unique (hmap.congr_fun fun n ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [sliceEmbedCLM_apply, ← sliceEmbed_pow hI z n]
  rcases n with _ | k
  · simp [sliceEmbed_ofReal I a]
  · simp only [Nat.succ_ne_zero, ↓reduceIte, mul_neg]
    have hcoeff : -((2 * (1 - a) : ℝ) : ℂ) = (((-(2 * (1 - a)) : ℝ)) : ℂ) := by
      push_cast
      ring
    rw [mul_comm _ (z ^ (k + 1)), sliceEmbed_mul hI, hcoeff, sliceEmbed_ofReal I, neg_smul, mul_neg]

/-- Strict real-part bound for `sliceHalfSpaceExtremal a`: whenever $a < 1$ and
$x \in B_{\mathbb{O}}(0, 1)$, $\mathrm{Re}(g_a(x)) < 1$. -/
theorem re_sliceHalfSpaceExtremal_lt_one {a : ℝ} (ha : a < 1)
    {x : DivisionOctonionReal} (hx : x ∈ Metric.ball (0 : DivisionOctonionReal) 1) :
    (sliceHalfSpaceExtremal a x).fst.re < 1 := by
  obtain ⟨I, hI, z, rfl, hznorm, _⟩ := exists_mem_imaginaryUnitSphere_sliceEmbed_eq x
  have hz : z ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, hznorm]
    exact mem_ball_zero_iff.mp hx
  rw [sliceHalfSpaceExtremal_sliceEmbed a hI hz, re_sliceEmbed hI, Complex.sub_re, Complex.one_re,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hpos : 0 < (Complex.cayleyCaratheodoryKernel z).re :=
    Complex.isNormalizedCaratheodory_cayleyCaratheodoryKernel.re_pos hz
  nlinarith

end ExtremalFamilies

end TauCeti.DivisionOctonionReal
