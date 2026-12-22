module

public import PaperLib.Analysis.HomogeneousGroup.Defs
public import PaperLib.Analysis.MetricMeasure.AhlforsRegular
public import PaperLib.Geometry.SubRiemannian.KoranyiGauge
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Higher-Dimensional CR Heisenberg Groups, Korányi Metrics, and Invariant Vector Fields

This module develops the $(2n + 1)$-dimensional CR Heisenberg group `CRHeisenberg n` on
$\mathbb{C}^n \times \mathbb{R}$, its anisotropic Carnot dilations and Korányi–Cygan metric,
its smooth homogeneous group structure and Ahlfors $(2n + 2)$-regular bi-invariant Haar measure,
and its left- and right-invariant horizontal and vertical vector fields.

## Main declarations

- `CRHeisenberg`, `CRHeisenberg.homogDim`, `CRHeisenberg.dilation`: the $(2n + 1)$-dimensional
  CR Heisenberg group on $\mathbb{C}^n \times \mathbb{R}$, homogeneous dimension $2n + 2$, and
  Carnot dilations.
- `CRHeisenberg.koranyiNorm`, `CRHeisenberg.koranyiNorm_mul_le`, `CRHeisenberg.instMetricSpace`,
  `CRHeisenberg.homeomorphProd`, `CRHeisenberg.instCompleteSpace`,
  `CRHeisenberg.instIsTopologicalGroup`: Korányi–Cygan homogeneous norm, Cygan's exact triangle
  inequality, complete left-invariant Korányi metric space, and topological group structure.
- `CRHeisenberg.coords`, `CRHeisenberg.euclidCoords`, `CRHeisenberg.instSmoothHomogeneousGroup`,
  `CRHeisenberg.homDim_eq`, `CRHeisenberg.haarMeasure_ball`,
  `CRHeisenberg.instIsAhlforsRegularHaarMeasure`, `CRHeisenberg.instIsDoublingMeasureHaarMeasure`:
  global coordinates, smooth homogeneous group structure, exact Korányi ball volume scaling,
  Ahlfors $(2n + 2)$-regularity, and global doubling of Haar measure.
- `CRHeisenberg.horizBasisRe`, `CRHeisenberg.horizBasisIm`, `CRHeisenberg.vertBasis`,
  `CRHeisenberg.leftX`, `CRHeisenberg.leftY`, `CRHeisenberg.vertT`, `CRHeisenberg.rightX`,
  `CRHeisenberg.rightY`: left- and right-invariant horizontal and vertical vector fields and
  parameter-derivative intertwining under dilated translations.
-/

public section

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

/-- The $(2n + 1)$-dimensional **CR Heisenberg group**
$\mathbb{H}^n = \mathbb{C}^n \times \mathbb{R}$ with group multiplication
$(z, t) \cdot (z', t') = (z + z', t + t' + 2\,\mathrm{Im}\langle z', z \rangle_{\mathbb{C}})$. -/
@[ext]
structure CRHeisenberg (n : ℕ) where
  /-- Horizontal complex coordinate in $\mathbb{C}^n$. -/
  horiz : EuclideanSpace ℂ (Fin n)
  /-- Vertical real coordinate in $\mathbb{R}$. -/
  vert : ℝ

namespace CRHeisenberg

/-! ### Group Structure and Anisotropic Carnot Dilations -/

section GroupStructure

variable {n : ℕ}

/-- The homogeneous dimension $Q = 2n + 2$ of the $(2n + 1)$-dimensional CR Heisenberg group. -/
@[expose] def homogDim (n : ℕ) : ℕ := 2 * n + 2

/-- Definitional unfolding of `CRHeisenberg.homogDim`. -/
theorem homogDim_def (n : ℕ) : homogDim n = 2 * n + 2 := rfl

/-- Group identity `⟨0, 0⟩` of `CRHeisenberg n`. -/
instance instOne : One (CRHeisenberg n) := ⟨⟨0, 0⟩⟩

/-- Group multiplication on `CRHeisenberg n`:
`(p * q).horiz = p.horiz + q.horiz` and
`(p * q).vert = p.vert + q.vert + 2 * (inner ℂ q.horiz p.horiz).im`. -/
noncomputable instance instMul : Mul (CRHeisenberg n) :=
  ⟨fun p q ↦ ⟨p.horiz + q.horiz, p.vert + q.vert + 2 * (inner ℂ q.horiz p.horiz).im⟩⟩

/-- Group inversion `⟨-p.horiz, -p.vert⟩` on `CRHeisenberg n`. -/
instance instInv : Inv (CRHeisenberg n) := ⟨fun p ↦ ⟨-p.horiz, -p.vert⟩⟩

@[simp, grind =] theorem one_horiz : (1 : CRHeisenberg n).horiz = 0 := rfl

@[simp, grind =] theorem one_vert : (1 : CRHeisenberg n).vert = 0 := rfl

@[simp, grind =] theorem mul_horiz (p q : CRHeisenberg n) :
    (p * q).horiz = p.horiz + q.horiz := rfl

@[simp, grind =] theorem mul_vert (p q : CRHeisenberg n) :
    (p * q).vert = p.vert + q.vert + 2 * (inner ℂ q.horiz p.horiz).im := rfl

@[simp, grind =] theorem inv_horiz (p : CRHeisenberg n) : p⁻¹.horiz = -p.horiz := rfl

@[simp, grind =] theorem inv_vert (p : CRHeisenberg n) : p⁻¹.vert = -p.vert := rfl

/-- Explicit real-and-imaginary coordinate expansion of `(inner ℂ v u).im`. -/
theorem inner_im_eq_sum (u v : EuclideanSpace ℂ (Fin n)) :
    (inner ℂ v u).im = ∑ j : Fin n, ((u j).im * (v j).re - (u j).re * (v j).im) := by
  rw [PiLp.inner_apply, Complex.im_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by
    simp only [RCLike.inner_apply, Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring

/-- Coordinate expansion of `(p * q).vert` matching
$t + t' + 2\sum_{j=1}^n (y_j x'_j - x_j y'_j)$. -/
theorem mul_vert_eq_sum (p q : CRHeisenberg n) :
    (p * q).vert = p.vert + q.vert +
      2 * ∑ j : Fin n, ((p.horiz j).im * (q.horiz j).re - (p.horiz j).re * (q.horiz j).im) := by
  rw [mul_vert, inner_im_eq_sum]

/-- `CRHeisenberg n` is a group. -/
noncomputable instance instGroup : Group (CRHeisenberg n) where
  mul_assoc p q r := by
    ext
    · simp [add_assoc]
    · simp only [mul_vert, mul_horiz, inner_add_left, inner_add_right, Complex.add_im]; ring
  one_mul p := by ext <;> simp
  mul_one p := by ext <;> simp
  inv_mul_cancel p := by
    ext
    · simp
    · simp only [mul_vert, inv_vert, one_vert, inv_horiz, inner_neg_right, Complex.neg_im,
        show (inner ℂ p.horiz p.horiz).im = 0 from inner_self_im (𝕜 := ℂ) p.horiz]; ring

/-- `CRHeisenberg n` is nontrivial for every `n : ℕ` (`1 ≠ ⟨0, 1⟩`). -/
instance instNontrivial : Nontrivial (CRHeisenberg n) :=
  ⟨1, ⟨0, 1⟩, fun h ↦ by have hv := congrArg CRHeisenberg.vert h; norm_num at hv⟩

/-- Anisotropic **Carnot dilation** $\delta_r(z, t) = (r z, r^2 t)$ as a group endomorphism of
`CRHeisenberg n`. -/
@[expose] noncomputable def dilation (r : ℝ) : CRHeisenberg n →* CRHeisenberg n where
  toFun p := ⟨r • p.horiz, r ^ 2 * p.vert⟩
  map_one' := by ext <;> simp
  map_mul' p q := by
    ext
    · simp [smul_add]
    · simp only [mul_vert, inner_im_eq_sum, PiLp.smul_apply, Complex.real_smul, Complex.mul_re,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
      rw [show ∑ j : Fin n, (r * (p.horiz j).im * (r * (q.horiz j).re) -
          r * (p.horiz j).re * (r * (q.horiz j).im)) =
          r ^ 2 * ∑ j : Fin n, ((p.horiz j).im * (q.horiz j).re -
            (p.horiz j).re * (q.horiz j).im) by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
      ring

/-- Definitional unfolding of `CRHeisenberg.dilation`. -/
theorem dilation_def (r : ℝ) (p : CRHeisenberg n) :
    dilation r p = ⟨r • p.horiz, r ^ 2 * p.vert⟩ := rfl

@[simp, grind =] theorem dilation_horiz (r : ℝ) (p : CRHeisenberg n) :
    (dilation r p).horiz = r • p.horiz := rfl

@[simp, grind =] theorem dilation_vert (r : ℝ) (p : CRHeisenberg n) :
    (dilation r p).vert = r ^ 2 * p.vert := rfl

@[simp] theorem dilation_one : dilation (1 : ℝ) = MonoidHom.id (CRHeisenberg n) := by
  ext p <;> simp

@[simp] theorem dilation_zero (p : CRHeisenberg n) : dilation (0 : ℝ) p = 1 := by ext <;> simp

theorem dilation_mul (r s : ℝ) :
    dilation (n := n) (r * s) = (dilation r).comp (dilation s) := by
  ext p
  · simp [mul_smul]
  · simp only [MonoidHom.comp_apply, dilation_vert]; ring

@[simp] theorem dilation_dilation (r s : ℝ) (p : CRHeisenberg n) :
    dilation r (dilation s p) = dilation (r * s) p := by
  rw [dilation_mul, MonoidHom.comp_apply]

end GroupStructure

/-! ### Korányi–Cygan Homogeneous Norm and Complete Metric Space Structure -/

section KoranyiMetric

variable {n : ℕ}

/-- The **Korányi–Cygan homogeneous norm**
$\|(z, t)\|_{\mathrm{K}} = (\|z\|^4 + t^2)^{1/4}$ on `CRHeisenberg n`. -/
@[expose] noncomputable def koranyiNorm (p : CRHeisenberg n) : ℝ :=
  PaperLib.koranyiGauge (‖p.horiz‖ ^ 2) p.vert

/-- Definitional unfolding of `CRHeisenberg.koranyiNorm`. -/
theorem koranyiNorm_def (p : CRHeisenberg n) :
    koranyiNorm p = √(√(‖p.horiz‖ ^ 4 + p.vert ^ 2)) := by
  rw [koranyiNorm, PaperLib.koranyiGauge_def, ← pow_mul]

/-- Quarter-power representation `koranyiNorm p = (‖p.horiz‖ ^ 4 + p.vert ^ 2) ^ (1 / 4 : ℝ)`. -/
theorem koranyiNorm_eq_rpow (p : CRHeisenberg n) :
    koranyiNorm p = (‖p.horiz‖ ^ 4 + p.vert ^ 2) ^ (1 / 4 : ℝ) := by
  rw [koranyiNorm, PaperLib.koranyiGauge_eq_rpow, ← pow_mul]

/-- Nonnegativity of `CRHeisenberg.koranyiNorm`. -/
theorem koranyiNorm_nonneg (p : CRHeisenberg n) : 0 ≤ koranyiNorm p :=
  PaperLib.koranyiGauge_nonneg _ _

@[simp, grind =] theorem koranyiNorm_one : koranyiNorm (1 : CRHeisenberg n) = 0 := by
  simp [koranyiNorm, PaperLib.koranyiGauge_def]

@[simp, grind =] theorem koranyiNorm_eq_zero_iff {p : CRHeisenberg n} :
    koranyiNorm p = 0 ↔ p = 1 := by
  refine ⟨fun h ↦ ?_, fun hp ↦ hp ▸ koranyiNorm_one⟩
  obtain ⟨hh2, hv⟩ := (PaperLib.koranyiGauge_eq_zero_iff _ _).mp h
  have hh : p.horiz = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hh2)
  ext <;> simp [hh, hv]

@[simp, grind =] theorem koranyiNorm_inv (p : CRHeisenberg n) :
    koranyiNorm p⁻¹ = koranyiNorm p := by
  simp [koranyiNorm, PaperLib.koranyiGauge_def]

/-- Degree-one homogeneity `koranyiNorm (dilation r p) = |r| * koranyiNorm p`. -/
theorem koranyiNorm_dilation (r : ℝ) (p : CRHeisenberg n) :
    koranyiNorm (dilation r p) = |r| * koranyiNorm p := by
  rw [koranyiNorm, dilation_horiz, dilation_vert, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    PaperLib.koranyiGauge_mul, koranyiNorm]

/-- Horizontal norm bound `‖p.horiz‖ ≤ koranyiNorm p`. -/
theorem norm_horiz_le_koranyiNorm (p : CRHeisenberg n) : ‖p.horiz‖ ≤ koranyiNorm p := by
  refine le_of_sq_le_sq ?_ (koranyiNorm_nonneg p)
  rw [koranyiNorm, PaperLib.koranyiGauge_sq_eq]
  exact Real.le_sqrt_of_sq_le (by linarith [sq_nonneg p.vert])

/-- Vertical coordinate bound `|p.vert| ≤ koranyiNorm p ^ 2`. -/
theorem abs_vert_le_sq_koranyiNorm (p : CRHeisenberg n) : |p.vert| ≤ koranyiNorm p ^ 2 := by
  rw [koranyiNorm, PaperLib.koranyiGauge_sq_eq]
  exact Real.le_sqrt_of_sq_le (by rw [sq_abs]; linarith [sq_nonneg (‖p.horiz‖ ^ 2)])

/-- Purely vertical evaluation `koranyiNorm ⟨0, t⟩ = √|t|`. -/
theorem koranyiNorm_mk_zero (t : ℝ) : koranyiNorm (⟨0, t⟩ : CRHeisenberg n) = √|t| := by
  simp [koranyiNorm, PaperLib.koranyiGauge_def, Real.sqrt_sq_eq_abs]

/-- **Cygan's exact triangle inequality** on `CRHeisenberg n`:
`koranyiNorm (p * q) ≤ koranyiNorm p + koranyiNorm q`. -/
theorem koranyiNorm_mul_le (p q : CRHeisenberg n) :
    koranyiNorm (p * q) ≤ koranyiNorm p + koranyiNorm q := by
  let W : CRHeisenberg n → ℂ := fun a ↦ ⟨‖a.horiz‖ ^ 2, a.vert⟩
  have hW_norm : ∀ a, ‖W a‖ = koranyiNorm a ^ 2 := fun a ↦ by
    rw [Complex.norm_eq_sqrt_sq_add_sq, koranyiNorm, PaperLib.koranyiGauge_sq_eq]
  have hW_mul : W (p * q) = W p + W q + 2 * inner ℂ q.horiz p.horiz := by
    apply Complex.ext
    · dsimp [W]; simp only [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero]
      rw [norm_add_sq (𝕜 := ℂ), ← inner_conj_symm p.horiz q.horiz]
      simp only [RCLike.re_to_complex, Complex.conj_re]; ring
    · dsimp [W]; simp
  refine le_of_sq_le_sq ?_ (add_nonneg (koranyiNorm_nonneg p) (koranyiNorm_nonneg q))
  have htri := (norm_add_le (W p + W q) (2 * inner ℂ q.horiz p.horiz)).trans
    (add_le_add_left (norm_add_le (W p) (W q)) _)
  rw [← hW_mul, hW_norm, hW_norm, hW_norm, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num] at htri
  have hcs : ‖inner ℂ q.horiz p.horiz‖ ≤ koranyiNorm q * koranyiNorm p :=
    (norm_inner_le_norm q.horiz p.horiz).trans (mul_le_mul (norm_horiz_le_koranyiNorm q)
      (norm_horiz_le_koranyiNorm p) (norm_nonneg _) (koranyiNorm_nonneg q))
  linarith

/-- Left-invariant Korányi–Cygan metric space structure on `CRHeisenberg n`. -/
noncomputable instance instMetricSpace : MetricSpace (CRHeisenberg n) where
  dist p q := koranyiNorm (p⁻¹ * q)
  dist_self p := by simp
  dist_comm p q := by rw [← koranyiNorm_inv (p⁻¹ * q), mul_inv_rev, inv_inv]
  dist_triangle p q r := by
    rw [show p⁻¹ * r = (p⁻¹ * q) * (q⁻¹ * r) by group]; exact koranyiNorm_mul_le _ _
  eq_of_dist_eq_zero {p q} h := inv_mul_eq_one.mp (koranyiNorm_eq_zero_iff.mp h)

/-- Definitional unfolding of the Korányi metric on `CRHeisenberg n`. -/
theorem dist_def (p q : CRHeisenberg n) : dist p q = koranyiNorm (p⁻¹ * q) := rfl

@[grind =] theorem dist_one_left (p : CRHeisenberg n) : dist 1 p = koranyiNorm p := by
  simp [dist_def]

@[grind =] theorem dist_one_right (p : CRHeisenberg n) : dist p 1 = koranyiNorm p := by
  simp [dist_def]

/-- Left translation by any `p : CRHeisenberg n` is an isometry. -/
theorem isometry_mul_left (p : CRHeisenberg n) : Isometry (fun q : CRHeisenberg n ↦ p * q) :=
  Isometry.of_dist_eq fun _ _ ↦ by simp [dist_def, mul_assoc]

/-- Carnot dilations scale Korányi distances by `|r|`. -/
theorem dist_dilation (r : ℝ) (p q : CRHeisenberg n) :
    dist (dilation r p) (dilation r q) = |r| * dist p q := by
  simp only [dist_def, ← map_inv, ← map_mul, koranyiNorm_dilation]

/-- Borel measurable space on `CRHeisenberg n`. -/
noncomputable instance instMeasurableSpace : MeasurableSpace (CRHeisenberg n) :=
  borel (CRHeisenberg n)

/-- `CRHeisenberg n` is a Borel space. -/
instance instBorelSpace : BorelSpace (CRHeisenberg n) := ⟨rfl⟩

/-- The horizontal projection `CRHeisenberg.horiz` is `1`-Lipschitz. -/
theorem lipschitzWith_horiz : LipschitzWith 1 (CRHeisenberg.horiz (n := n)) :=
  LipschitzWith.of_dist_le_mul fun p q ↦ by
    have hh : (q⁻¹ * p).horiz = p.horiz - q.horiz := by simp [sub_eq_add_neg, add_comm]
    rw [NNReal.coe_one, one_mul, dist_eq_norm, ← hh, dist_comm, dist_def]
    exact norm_horiz_le_koranyiNorm _

private lemma abs_sub_vert_le_mul_of_dist_lt_one {p q : CRHeisenberg n} {A : ℝ}
    (hp : ‖p.horiz‖ ≤ A) (hd : dist q p < 1) :
    |q.vert - p.vert| ≤ dist q p * (1 + 2 * A) := by
  let u := p⁻¹ * q
  have huv : q.vert - p.vert = u.vert + 2 * (inner ℂ u.horiz p.horiz).im := by
    have hv := congrArg CRHeisenberg.vert (mul_inv_cancel_left p q)
    rw [mul_vert] at hv; linarith
  have h2 : |(inner ℂ u.horiz p.horiz).im| ≤ ‖p.horiz‖ * koranyiNorm u := by
    calc |(inner ℂ u.horiz p.horiz).im| ≤ ‖inner ℂ u.horiz p.horiz‖ := Complex.abs_im_le_norm _
      _ ≤ ‖u.horiz‖ * ‖p.horiz‖ := norm_inner_le_norm _ _
      _ ≤ koranyiNorm u * ‖p.horiz‖ :=
          mul_le_mul_of_nonneg_right (norm_horiz_le_koranyiNorm u) (norm_nonneg _)
      _ = ‖p.horiz‖ * koranyiNorm u := mul_comm _ _
  have htri := abs_add_le u.vert (2 * (inner ℂ u.horiz p.horiz).im)
  rw [← huv, abs_mul, abs_of_pos (zero_lt_two' ℝ)] at htri
  have hu_eq : koranyiNorm u = dist q p := by rw [dist_comm, dist_def]
  have h1 : |u.vert| ≤ dist q p ^ 2 := hu_eq ▸ abs_vert_le_sq_koranyiNorm u
  rw [hu_eq] at h2
  have hd_nn : 0 ≤ dist q p := dist_nonneg
  have hsq : dist q p ^ 2 ≤ dist q p := by nlinarith
  linarith [mul_le_mul_of_nonneg_right hp hd_nn]

/-- Coordinate homeomorphism `CRHeisenberg n ≃ₜ EuclideanSpace ℂ (Fin n) × ℝ`. -/
@[expose] noncomputable def homeomorphProd (n : ℕ) :
    CRHeisenberg n ≃ₜ EuclideanSpace ℂ (Fin n) × ℝ where
  toFun p := (p.horiz, p.vert)
  invFun a := ⟨a.1, a.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by
    refine lipschitzWith_horiz.continuous.prodMk (Metric.continuous_iff.mpr fun p ε hε ↦ ?_)
    let M : ℝ := 1 + 2 * ‖p.horiz‖; have hM : 0 < M := by positivity
    refine ⟨min 1 (ε / M), lt_min zero_lt_one (div_pos hε hM), fun q hq ↦ ?_⟩
    rw [Real.dist_eq]
    exact (abs_sub_vert_le_mul_of_dist_lt_one le_rfl (hq.trans_le (min_le_left _ _))).trans_lt
      ((lt_div_iff₀ hM).mp (hq.trans_le (min_le_right _ _)))
  continuous_invFun := by
    rw [Metric.continuous_iff]; intro a ε hε
    let f : EuclideanSpace ℂ (Fin n) × ℝ → ℝ := fun b ↦
      koranyiNorm ((⟨a.1, a.2⟩ : CRHeisenberg n)⁻¹ * ⟨b.1, b.2⟩)
    have hf_cont : Continuous f := by
      have hh : Continuous (fun b : EuclideanSpace ℂ (Fin n) × ℝ ↦ -a.1 + b.1) :=
        continuous_const.add continuous_fst
      have hv : Continuous (fun b : EuclideanSpace ℂ (Fin n) × ℝ ↦
          -a.2 + b.2 + 2 * (inner ℂ b.1 (-a.1)).im) :=
        (continuous_const.add continuous_snd).add (continuous_const.mul
          (Complex.continuous_im.comp (continuous_fst.inner continuous_const)))
      dsimp only [f, koranyiNorm, PaperLib.koranyiGauge, mul_horiz, inv_horiz, mul_vert, inv_vert]
      exact (((hh.norm.pow 2).pow 2).add (hv.pow 2)).sqrt.sqrt
    have hfa : f a = 0 := by simp [f]
    have htend : Tendsto f (𝓝 a) (𝓝 0) := hfa ▸ hf_cont.continuousAt
    rcases Metric.tendsto_nhds_nhds.mp htend ε hε with ⟨δ, hδ, hball⟩
    refine ⟨δ, hδ, fun b hb ↦ ?_⟩
    have hfb := hball hb
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (koranyiNorm_nonneg _)] at hfb
    rwa [dist_comm, dist_def]

@[simp, grind =] theorem homeomorphProd_apply (p : CRHeisenberg n) :
    homeomorphProd n p = (p.horiz, p.vert) := rfl

@[simp, grind =] theorem homeomorphProd_symm_apply (a : EuclideanSpace ℂ (Fin n) × ℝ) :
    (homeomorphProd n).symm a = ⟨a.1, a.2⟩ := rfl

/-- Continuity of the horizontal projection `CRHeisenberg.horiz`. -/
theorem continuous_horiz : Continuous (CRHeisenberg.horiz (n := n)) :=
  lipschitzWith_horiz.continuous

/-- Continuity of the vertical projection `CRHeisenberg.vert`. -/
theorem continuous_vert : Continuous (CRHeisenberg.vert (n := n)) :=
  continuous_snd.comp (homeomorphProd n).continuous

/-- `CRHeisenberg n` is a complete metric space. -/
instance instCompleteSpace : CompleteSpace (CRHeisenberg n) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have huh := lipschitzWith_horiz.uniformContinuous.comp_cauchySeq hu
  obtain ⟨z₀, hz₀⟩ := cauchySeq_tendsto_of_complete huh
  have huv : CauchySeq (fun k ↦ (u k).vert) := by
    obtain ⟨B, hB⟩ : ∃ B : ℝ, ∀ k, ‖(u k).horiz‖ ≤ B := by
      rcases Metric.cauchySeq_iff.mp huh 1 zero_lt_one with ⟨N, hN⟩
      let M₀ := (Finset.range (N + 1)).sup' ⟨0, by simp⟩ fun k ↦ ‖(u k).horiz‖
      refine ⟨M₀ + 1, fun k ↦ ?_⟩
      by_cases hk : k < N + 1
      · linarith [Finset.le_sup' (fun j ↦ ‖(u j).horiz‖) (Finset.mem_range.mpr hk)]
      · have hd : ‖(u k).horiz - (u N).horiz‖ < 1 := by
          simpa [dist_eq_norm] using hN k (by omega) N le_rfl
        linarith [norm_sub_norm_le (u k).horiz (u N).horiz,
          Finset.le_sup' (fun j ↦ ‖(u j).horiz‖) (Finset.mem_range.mpr (Nat.lt_succ_self N))]
    rw [Metric.cauchySeq_iff] at hu ⊢; intro ε hε
    let M : ℝ := 1 + 2 * max B 0; have hM : 0 < M := by positivity
    rcases hu (min 1 (ε / M)) (lt_min zero_lt_one (div_pos hε hM)) with ⟨N, hN⟩
    refine ⟨N, fun m hm k hk ↦ ?_⟩
    rw [Real.dist_eq]
    exact (abs_sub_vert_le_mul_of_dist_lt_one ((hB k).trans (le_max_left B 0))
      ((hN m hm k hk).trans_le (min_le_left _ _))).trans_lt
      ((lt_div_iff₀ hM).mp ((hN m hm k hk).trans_le (min_le_right _ _)))
  obtain ⟨t₀, ht₀⟩ := cauchySeq_tendsto_of_complete huv
  exact ⟨⟨z₀, t₀⟩, ((homeomorphProd n).symm.continuous.tendsto (z₀, t₀)).comp (hz₀.prodMk_nhds ht₀)⟩

/-- `CRHeisenberg n` is a topological group. -/
instance instIsTopologicalGroup : IsTopologicalGroup (CRHeisenberg n) where
  continuous_mul := (homeomorphProd n).symm.continuous.comp
    (((continuous_horiz.comp continuous_fst).add (continuous_horiz.comp continuous_snd)).prodMk
      (((continuous_vert.comp continuous_fst).add (continuous_vert.comp continuous_snd)).add
        (continuous_const.mul (Complex.continuous_im.comp
          ((continuous_horiz.comp continuous_snd).inner (continuous_horiz.comp continuous_fst))))))
  continuous_inv :=
    (homeomorphProd n).symm.continuous.comp (continuous_horiz.neg.prodMk continuous_vert.neg)

end KoranyiMetric

/-! ### Global Coordinates, Smooth Homogeneous Group Structure, and Ahlfors Regularity -/

section HomogeneousStructure

variable {n : ℕ}

/-- Real coordinate index equivalence `(Fin n ⊕ Fin n) ⊕ Unit ≃ Fin (2 * n + 1)`. -/
@[expose] def coordIdxEquiv (n : ℕ) : (Fin n ⊕ Fin n) ⊕ Unit ≃ Fin (2 * n + 1) :=
  ((Equiv.sumCongr (Equiv.refl (Fin n)) (Equiv.refl (Fin n))).trans
    (finSumFinEquiv (m := n) (n := n))).sumCongr
      ⟨fun _ ↦ 0, fun _ ↦ (), fun _ ↦ rfl, fun _ ↦ Subsingleton.elim _ _⟩
    |>.trans (finSumFinEquiv (m := n + n) (n := 1))
    |>.trans (finCongr (by omega))

/-- The vertical coordinate index under `coordIdxEquiv n` is `Fin.last (2 * n)`. -/
theorem coordIdxEquiv_inr (n : ℕ) :
    coordIdxEquiv n (Sum.inr ()) = Fin.last (2 * n) := by
  ext; simp [coordIdxEquiv, finSumFinEquiv]

/-- Real-coordinate forward map `CRHeisenberg n → (Fin (2 * n + 1) → ℝ)`. -/
@[expose] def coordsToFun (n : ℕ) (p : CRHeisenberg n) (i : Fin (2 * n + 1)) : ℝ :=
  match (coordIdxEquiv n).symm i with
  | Sum.inl (Sum.inl j) => (p.horiz j).re
  | Sum.inl (Sum.inr j) => (p.horiz j).im
  | Sum.inr () => p.vert

/-- Real-coordinate inverse map `(Fin (2 * n + 1) → ℝ) → CRHeisenberg n`. -/
@[expose] def coordsInvFun (n : ℕ) (u : Fin (2 * n + 1) → ℝ) : CRHeisenberg n :=
  ⟨WithLp.toLp 2 fun j : Fin n ↦
      ⟨u (coordIdxEquiv n (Sum.inl (Sum.inl j))), u (coordIdxEquiv n (Sum.inl (Sum.inr j)))⟩,
    u (coordIdxEquiv n (Sum.inr ()))⟩

/-- Real-coordinate homeomorphism `CRHeisenberg n ≃ₜ (Fin (2 * n + 1) → ℝ)` mapping
`(z, t)` to `x_1, …, x_n, y_1, …, y_n, t`. -/
@[expose] noncomputable def coords (n : ℕ) : CRHeisenberg n ≃ₜ (Fin (2 * n + 1) → ℝ) where
  toFun := coordsToFun n
  invFun := coordsInvFun n
  left_inv p := by ext j; · apply Complex.ext <;> simp [coordsToFun, coordsInvFun]
                   · simp [coordsToFun, coordsInvFun]
  right_inv u := by
    ext i; dsimp only [coordsToFun, coordsInvFun]
    generalize h : (coordIdxEquiv n).symm i = idx
    have hi := (Equiv.symm_apply_eq _).mp h; subst hi
    rcases idx with (j | j) | ⟨⟩ <;> simp
  continuous_toFun := continuous_pi fun i ↦ by
    dsimp only [coordsToFun]
    rcases (coordIdxEquiv n).symm i with (j | j) | ⟨⟩
    · exact Complex.continuous_re.comp ((PiLp.continuous_apply 2 _ j).comp continuous_horiz)
    · exact Complex.continuous_im.comp ((PiLp.continuous_apply 2 _ j).comp continuous_horiz)
    · exact continuous_vert
  continuous_invFun := (homeomorphProd n).symm.continuous.comp <|
    ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦
      ((Complex.continuous_ofReal.comp
        (continuous_apply (coordIdxEquiv n (Sum.inl (Sum.inl j))))).add
        ((Complex.continuous_ofReal.comp
          (continuous_apply (coordIdxEquiv n (Sum.inl (Sum.inr j))))).mul
            (continuous_const (y := Complex.I)))
      ).congr fun _ ↦ by apply Complex.ext <;> simp)).prodMk
      (continuous_apply (coordIdxEquiv n (Sum.inr ())))

@[simp, grind =] theorem coords_re (p : CRHeisenberg n) (j : Fin n) :
    coords n p (coordIdxEquiv n (Sum.inl (Sum.inl j))) = (p.horiz j).re := by
  change coordsToFun n p _ = _; simp [coordsToFun]

@[simp, grind =] theorem coords_im (p : CRHeisenberg n) (j : Fin n) :
    coords n p (coordIdxEquiv n (Sum.inl (Sum.inr j))) = (p.horiz j).im := by
  change coordsToFun n p _ = _; simp [coordsToFun]

@[simp, grind =] theorem coords_vert (p : CRHeisenberg n) :
    coords n p (coordIdxEquiv n (Sum.inr ())) = p.vert := by
  change coordsToFun n p _ = _; simp [coordsToFun]

@[simp, grind =] theorem coords_symm_horiz (u : Fin (2 * n + 1) → ℝ) (j : Fin n) :
    ((coords n).symm u).horiz j =
      ⟨u (coordIdxEquiv n (Sum.inl (Sum.inl j))),
        u (coordIdxEquiv n (Sum.inl (Sum.inr j)))⟩ := rfl

@[simp, grind =] theorem coords_symm_vert (u : Fin (2 * n + 1) → ℝ) :
    ((coords n).symm u).vert = u (coordIdxEquiv n (Sum.inr ())) := rfl

/-- Euclidean coordinate homeomorphism `CRHeisenberg n ≃ₜ EuclideanSpace ℝ (Fin (2 * n + 1))`. -/
@[expose] noncomputable def euclidCoords (n : ℕ) :
    CRHeisenberg n ≃ₜ EuclideanSpace ℝ (Fin (2 * n + 1)) :=
  (coords n).trans (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (2 * n + 1) ↦ ℝ)).toHomeomorph.symm

@[simp, grind =] theorem euclidCoords_apply (p : CRHeisenberg n) (i : Fin (2 * n + 1)) :
    euclidCoords n p i = coords n p i := rfl

@[simp, grind =] theorem euclidCoords_symm_apply (v : EuclideanSpace ℝ (Fin (2 * n + 1))) :
    (euclidCoords n).symm v = (coords n).symm (WithLp.ofLp v) := rfl

private def piToProdCoords (n : ℕ) :
    (Fin (2 * n + 1) → ℝ) ≃ᵐ ((Fin n → ℝ) × (Fin n → ℝ)) × ℝ :=
  (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) (coordIdxEquiv n)).symm.trans <|
    (MeasurableEquiv.sumPiEquivProdPi (fun _ ↦ ℝ)).trans <|
      MeasurableEquiv.prodCongr
        (MeasurableEquiv.sumPiEquivProdPi (fun _ ↦ ℝ))
        (MeasurableEquiv.piUnique (fun _ : Unit ↦ ℝ))

private theorem map_shear_coords_symm (n : ℕ) (F : CRHeisenberg n → CRHeisenberg n)
    (hF : Measurable F) (a : (Fin n → ℝ) × (Fin n → ℝ))
    (φ : (Fin n → ℝ) × (Fin n → ℝ) → ℝ) (hφ : Measurable φ)
    (hcomm : F ∘ (coords n).symm = (coords n).symm ∘ (piToProdCoords n).symm ∘
      (fun zt : ((Fin n → ℝ) × (Fin n → ℝ)) × ℝ ↦ (a + zt.1, zt.2 + φ zt.1)) ∘
      piToProdCoords n) :
    Measure.map F (Measure.map (coords n).symm volume) = Measure.map (coords n).symm volume := by
  let e := piToProdCoords n
  have he : MeasurePreserving e volume volume :=
    (volume_measurePreserving_piCongrLeft (fun _ ↦ ℝ) (coordIdxEquiv n)).symm.trans <|
      (volume_measurePreserving_sumPiEquivProdPi (fun _ ↦ ℝ)).trans <|
        (volume_measurePreserving_sumPiEquivProdPi (fun _ ↦ ℝ)).prod
          (volume_preserving_piUnique (fun _ : Unit ↦ ℝ))
  let T : ((Fin n → ℝ) × (Fin n → ℝ)) × ℝ → ((Fin n → ℝ) × (Fin n → ℝ)) × ℝ :=
    fun zt ↦ (a + zt.1, zt.2 + φ zt.1)
  have hT_meas : Measurable T :=
    (measurable_const.add measurable_fst).prodMk (measurable_snd.add (hφ.comp measurable_fst))
  have hT_vol : Measure.map T volume = volume := by
    refine Measure.ext fun s hs ↦ ?_
    rw [Measure.map_apply hT_meas hs, Measure.volume_eq_prod,
      Measure.prod_apply (hT_meas hs), Measure.prod_apply hs]
    simp_rw [show ∀ x : (Fin n → ℝ) × (Fin n → ℝ),
      volume (Prod.mk x ⁻¹' (T ⁻¹' s)) = volume (Prod.mk (a + x) ⁻¹' s) from fun x ↦
        measure_preimage_add_right volume (φ x) (Prod.mk (a + x) ⁻¹' s)]
    have : (volume : Measure ((Fin n → ℝ) × (Fin n → ℝ))).IsAddLeftInvariant := by
      rw [Measure.volume_eq_prod]; infer_instance
    exact lintegral_add_left_eq_self (fun x ↦ volume (Prod.mk x ⁻¹' s)) a
  rw [Measure.map_map hF (coords n).symm.continuous.measurable, hcomm,
    ← Measure.map_map (coords n).symm.continuous.measurable
      (e.symm.measurable.comp (hT_meas.comp e.measurable)),
    ← Measure.map_map e.symm.measurable (hT_meas.comp e.measurable),
    ← Measure.map_map hT_meas e.measurable, he.map_eq, hT_vol, he.symm.map_eq]

private lemma piToProdCoords_eval (n : ℕ) (u : Fin (2 * n + 1) → ℝ) :
    (∀ j, (piToProdCoords n u).1.1 j = u (coordIdxEquiv n (Sum.inl (Sum.inl j)))) ∧
    (∀ j, (piToProdCoords n u).1.2 j = u (coordIdxEquiv n (Sum.inl (Sum.inr j)))) ∧
    (piToProdCoords n u).2 = u (coordIdxEquiv n (Sum.inr ())) := ⟨fun _ ↦ rfl, fun _ ↦ rfl, rfl⟩

private lemma piToProdCoords_symm_eq (n : ℕ) (w : ((Fin n → ℝ) × (Fin n → ℝ)) × ℝ) :
    (∀ j, (piToProdCoords n).symm w (coordIdxEquiv n (Sum.inl (Sum.inl j))) = w.1.1 j) ∧
    (∀ j, (piToProdCoords n).symm w (coordIdxEquiv n (Sum.inl (Sum.inr j))) = w.1.2 j) ∧
    (piToProdCoords n).symm w (coordIdxEquiv n (Sum.inr ())) = w.2 :=
  ⟨fun j ↦ congrArg (fun p ↦ p.1.1 j) ((piToProdCoords n).apply_symm_apply w),
   fun j ↦ congrArg (fun p ↦ p.1.2 j) ((piToProdCoords n).apply_symm_apply w),
   congrArg Prod.snd ((piToProdCoords n).apply_symm_apply w)⟩

/-- Pushforward Lebesgue measure under `(coords n).symm` is left-invariant on `CRHeisenberg n`. -/
theorem isMulLeftInvariant_map_coords_symm (n : ℕ) :
    (Measure.map (coords n).symm volume).IsMulLeftInvariant := by
  refine ⟨fun g ↦ map_shear_coords_symm n (fun p ↦ g * p) (continuous_const_mul g).measurable
    (fun j ↦ (g.horiz j).re, fun j ↦ (g.horiz j).im)
    (fun xy ↦ g.vert + 2 * ∑ j : Fin n, ((g.horiz j).im * xy.1 j - (g.horiz j).re * xy.2 j)) ?_ ?_⟩
  · exact measurable_const.add (measurable_const.mul (Finset.measurable_sum _ fun j _ ↦
      (measurable_const.mul ((measurable_pi_apply j).comp measurable_fst)).sub
        (measurable_const.mul ((measurable_pi_apply j).comp measurable_snd))))
  · funext u; have h := piToProdCoords_symm_eq n; have hu := piToProdCoords_eval n u
    refine CRHeisenberg.ext (by
      ext j; apply Complex.ext
      · simp only [Function.comp_apply, mul_horiz, PiLp.add_apply, Complex.add_re,
          coords_symm_horiz, (h _).1, Prod.fst_add, Pi.add_apply, hu.1]
      · simp only [Function.comp_apply, mul_horiz, PiLp.add_apply, Complex.add_im,
          coords_symm_horiz, (h _).2.1, Prod.snd_add, Pi.add_apply, hu.2.1]) ?_
    simp only [Function.comp_apply, mul_vert_eq_sum, coords_symm_horiz, coords_symm_vert,
      (h _).2.2, hu.1, hu.2.1, hu.2.2]; ring

/-- Pushforward Lebesgue measure under `(coords n).symm` is right-invariant on `CRHeisenberg n`. -/
theorem isMulRightInvariant_map_coords_symm (n : ℕ) :
    (Measure.map (coords n).symm volume).IsMulRightInvariant := by
  refine ⟨fun g ↦ map_shear_coords_symm n (fun p ↦ p * g) (continuous_mul_const g).measurable
    (fun j ↦ (g.horiz j).re, fun j ↦ (g.horiz j).im)
    (fun xy ↦ g.vert + 2 * ∑ j : Fin n, (xy.2 j * (g.horiz j).re - xy.1 j * (g.horiz j).im)) ?_ ?_⟩
  · exact measurable_const.add (measurable_const.mul (Finset.measurable_sum _ fun j _ ↦
      (((measurable_pi_apply j).comp measurable_snd).mul measurable_const).sub
        (((measurable_pi_apply j).comp measurable_fst).mul measurable_const)))
  · funext u; have h := piToProdCoords_symm_eq n; have hu := piToProdCoords_eval n u
    refine CRHeisenberg.ext (by
      ext j; apply Complex.ext
      · simp only [Function.comp_apply, mul_horiz, PiLp.add_apply, Complex.add_re,
          coords_symm_horiz, (h _).1, Prod.fst_add, Pi.add_apply, hu.1]; exact add_comm _ _
      · simp only [Function.comp_apply, mul_horiz, PiLp.add_apply, Complex.add_im,
          coords_symm_horiz, (h _).2.1, Prod.snd_add, Pi.add_apply, hu.2.1]; exact add_comm _ _) ?_
    simp only [Function.comp_apply, mul_vert_eq_sum, coords_symm_horiz, coords_symm_vert,
      (h _).2.2, hu.1, hu.2.1, hu.2.2]; ring

/-- Anisotropic dilation weights on `CRHeisenberg n`: `1` on horizontal and `2` on vertical. -/
@[expose] def dilationWeights (n : ℕ) (i : Fin (2 * n + 1)) : ℝ :=
  match (coordIdxEquiv n).symm i with | Sum.inl _ => 1 | Sum.inr () => 2

/-- `CRHeisenberg n` is a smooth homogeneous group of topological dimension `2 * n + 1`,
anisotropic weights `(1, …, 1, 2)`, and homogeneous dimension `2 * n + 2`. -/
noncomputable instance instSmoothHomogeneousGroup (n : ℕ) :
    SmoothHomogeneousGroup (CRHeisenberg n) where
  dim := 2 * n + 1
  coords := coords n
  coords_one := by
    ext i; change coordsToFun n 1 i = 0; dsimp [coordsToFun]
    rcases (coordIdxEquiv n).symm i with (_ | _) | ⟨⟩ <;> simp
  weights := dilationWeights n
  weights_pos i := by dsimp [dilationWeights]; cases (coordIdxEquiv n).symm i <;> norm_num
  dilation_mul_raw {r} _ p q := by
    have hEq : ∀ a : CRHeisenberg n,
        (coords n).symm (fun i ↦ r ^ dilationWeights n i * coords n a i) = dilation r a := by
      intro a; ext j
      · apply Complex.ext <;> simp [dilationWeights, Complex.real_smul]
      · simp [dilationWeights]
    rw [hEq p, hEq q, hEq (p * q), map_mul]
  isLeftInvariant_haarMeasure := isMulLeftInvariant_map_coords_symm n
  isRightInvariant_haarMeasure := isMulRightInvariant_map_coords_symm n
  contDiff_mul_coords := by
    refine contDiff_pi.mpr fun i ↦ ?_
    generalize h : (coordIdxEquiv n).symm i = idx
    have hi := (Equiv.symm_apply_eq _).mp h; subst hi
    have h1 : ∀ k : Fin (2 * n + 1), ContDiff ℝ ⊤
        (fun ab : (Fin (2 * n + 1) → ℝ) × (Fin (2 * n + 1) → ℝ) ↦ ab.1 k) := fun k ↦
      (contDiff_apply ℝ (fun _ : Fin (2 * n + 1) ↦ ℝ) k).comp contDiff_fst
    have h2 : ∀ k : Fin (2 * n + 1), ContDiff ℝ ⊤
        (fun ab : (Fin (2 * n + 1) → ℝ) × (Fin (2 * n + 1) → ℝ) ↦ ab.2 k) := fun k ↦
      (contDiff_apply ℝ (fun _ : Fin (2 * n + 1) ↦ ℝ) k).comp contDiff_snd
    rcases idx with (j | j) | ⟨⟩
    · simp_rw [coords_re, mul_horiz, PiLp.add_apply, Complex.add_re, coords_symm_horiz]
      exact (h1 _).add (h2 _)
    · simp_rw [coords_im, mul_horiz, PiLp.add_apply, Complex.add_im, coords_symm_horiz]
      exact (h1 _).add (h2 _)
    · rw [show (fun ab : (Fin (2 * n + 1) → ℝ) × (Fin (2 * n + 1) → ℝ) ↦
          coords n ((coords n).symm ab.1 * (coords n).symm ab.2)
            (coordIdxEquiv n (Sum.inr ()))) =
          fun ab ↦ ab.1 (coordIdxEquiv n (Sum.inr ())) + ab.2 (coordIdxEquiv n (Sum.inr ())) +
            2 * ∑ j : Fin n, (ab.1 (coordIdxEquiv n (Sum.inl (Sum.inr j))) *
                ab.2 (coordIdxEquiv n (Sum.inl (Sum.inl j))) -
              ab.1 (coordIdxEquiv n (Sum.inl (Sum.inl j))) *
                ab.2 (coordIdxEquiv n (Sum.inl (Sum.inr j)))) by
        funext ab; rw [coords_vert, mul_vert_eq_sum]; rfl]
      exact ((h1 _).add (h2 _)).add (contDiff_const.mul
        (ContDiff.sum fun _ _ ↦ ((h1 _).mul (h2 _)).sub ((h1 _).mul (h2 _))))
  contDiff_inv_coords := by
    refine contDiff_pi.mpr fun i ↦ ?_
    generalize h : (coordIdxEquiv n).symm i = idx
    have hi := (Equiv.symm_apply_eq _).mp h; subst hi
    rcases idx with (j | j) | ⟨⟩
    · simp_rw [coords_re, inv_horiz, PiLp.neg_apply, Complex.neg_re, coords_symm_horiz]
      exact (contDiff_apply ℝ (fun _ : Fin (2 * n + 1) ↦ ℝ) _).neg
    · simp_rw [coords_im, inv_horiz, PiLp.neg_apply, Complex.neg_im, coords_symm_horiz]
      exact (contDiff_apply ℝ (fun _ : Fin (2 * n + 1) ↦ ℝ) _).neg
    · rw [show (fun a : Fin (2 * n + 1) → ℝ ↦
          coords n ((coords n).symm a)⁻¹ (coordIdxEquiv n (Sum.inr ()))) =
          fun a ↦ -a (coordIdxEquiv n (Sum.inr ())) by funext a; rw [coords_vert, inv_vert]; rfl]
      exact (contDiff_apply ℝ (fun _ : Fin (2 * n + 1) ↦ ℝ) _).neg

/-- The homogeneous dimension of `CRHeisenberg n` as a `HomogeneousGroup` equals `homogDim n`. -/
@[simp] theorem homDim_eq (n : ℕ) :
    HomogeneousGroup.homDim (CRHeisenberg n) = (homogDim n : ℝ) := by
  rw [HomogeneousGroup.homDim_def]
  change ∑ i : Fin (2 * n + 1), dilationWeights n i = ((2 * n + 2 : ℕ) : ℝ)
  rw [← (coordIdxEquiv n).sum_comp]
  simp only [dilationWeights, Equiv.symm_apply_apply, Fintype.sum_sum_type, Finset.sum_const,
    Finset.card_univ, Fintype.card_sum, Fintype.card_fin, Fintype.card_unit, nsmul_eq_mul, mul_one]
  push_cast; ring

/-- For every `r : ℝ`, `HomogeneousGroup.dilation r` coincides with `CRHeisenberg.dilation r`. -/
theorem dilation_eq_homogeneousGroup (r : ℝ) (p : CRHeisenberg n) :
    dilation r p = HomogeneousGroup.dilation r p := by
  change dilation r p = (coords n).symm (fun i ↦ r ^ dilationWeights n i * coords n p i)
  ext j
  · apply Complex.ext <;> simp [dilationWeights, Complex.real_smul]
  · simp [dilationWeights]

/-- For `r ≥ 0`, `HomogeneousGroup.dilation r` coincides with `CRHeisenberg.dilation r`. -/
theorem homogeneousGroup_dilation_eq {r : ℝ} (_hr : 0 ≤ r) (p : CRHeisenberg n) :
    HomogeneousGroup.dilation r p = dilation r p :=
  (dilation_eq_homogeneousGroup r p).symm

/-- `euclidCoords n` pushes forward `HomogeneousGroup.haarMeasure` to Lebesgue `volume` on
`EuclideanSpace ℝ (Fin (2 * n + 1))`. -/
theorem map_euclidCoords_symm_volume (n : ℕ) :
    Measure.map (euclidCoords n).symm (volume : Measure (EuclideanSpace ℝ (Fin (2 * n + 1)))) =
      HomogeneousGroup.haarMeasure (CRHeisenberg n) := by
  rw [HomogeneousGroup.haarMeasure_def]
  change Measure.map ((coords n).symm ∘ WithLp.ofLp) _ = Measure.map (coords n).symm volume
  rw [← Measure.map_map (coords n).symm.continuous.measurable
      (PiLp.continuous_ofLp 2 _).measurable,
    (PiLp.volume_preserving_ofLp (Fin (2 * n + 1))).map_eq]

private theorem haarMeasure_left_mul_dilation (p : CRHeisenberg n) {r : ℝ} (hr : 0 < r)
    (S : Set (CRHeisenberg n)) :
    HomogeneousGroup.haarMeasure (CRHeisenberg n) ((fun q ↦ p * dilation r q) '' S) =
      ENNReal.ofReal (r ^ homogDim n) * HomogeneousGroup.haarMeasure (CRHeisenberg n) S := by
  have himg : (fun q ↦ p * dilation r q) '' S =
      (fun y : CRHeisenberg n ↦ p⁻¹ * y) ⁻¹' (HomogeneousGroup.dilation r '' S) := by
    ext y; simp only [Set.mem_image, Set.mem_preimage, homogeneousGroup_dilation_eq hr.le]
    exact ⟨fun ⟨q, hq, hEq⟩ ↦ ⟨q, hq, by rw [← hEq, inv_mul_cancel_left]⟩,
      fun ⟨q, hq, hEq⟩ ↦ ⟨q, hq, eq_inv_mul_iff_mul_eq.mp hEq⟩⟩
  rw [himg, measure_preimage_mul, HomogeneousGroup.haarMeasure_image_dilation hr,
    homDim_eq, Real.rpow_natCast]

/-- Open Korányi balls scale by left translation and Carnot dilation. -/
theorem ball_eq_left_mul_dilation (p : CRHeisenberg n) {r : ℝ} (hr : 0 < r) :
    Metric.ball p r = (fun q ↦ p * dilation r q) '' Metric.ball (1 : CRHeisenberg n) 1 := by
  ext q; refine ⟨fun hq ↦ ⟨dilation r⁻¹ (p⁻¹ * q), ?_, ?_⟩, ?_⟩
  · rw [Metric.mem_ball, dist_one_right, koranyiNorm_dilation, abs_of_pos (inv_pos.mpr hr),
      inv_mul_lt_iff₀ hr, mul_one]; rwa [Metric.mem_ball, dist_comm, dist_def] at hq
  · dsimp only; rw [dilation_dilation, mul_inv_cancel₀ hr.ne', dilation_one, MonoidHom.id_apply,
      mul_inv_cancel_left]
  · rintro ⟨w, hw, rfl⟩
    rw [Metric.mem_ball, dist_comm, dist_def, inv_mul_cancel_left, koranyiNorm_dilation,
      abs_of_pos hr]; rw [Metric.mem_ball, dist_one_right] at hw; nlinarith

/-- Closed Korányi balls scale by left translation and Carnot dilation. -/
theorem closedBall_eq_left_mul_dilation (p : CRHeisenberg n) {r : ℝ} (hr : 0 < r) :
    Metric.closedBall p r =
      (fun q ↦ p * dilation r q) '' Metric.closedBall (1 : CRHeisenberg n) 1 := by
  ext q; refine ⟨fun hq ↦ ⟨dilation r⁻¹ (p⁻¹ * q), ?_, ?_⟩, ?_⟩
  · rw [Metric.mem_closedBall, dist_one_right, koranyiNorm_dilation, abs_of_pos (inv_pos.mpr hr),
      inv_mul_le_iff₀ hr, mul_one]; rwa [Metric.mem_closedBall, dist_comm, dist_def] at hq
  · dsimp only; rw [dilation_dilation, mul_inv_cancel₀ hr.ne', dilation_one, MonoidHom.id_apply,
      mul_inv_cancel_left]
  · rintro ⟨w, hw, rfl⟩
    rw [Metric.mem_closedBall, dist_comm, dist_def, inv_mul_cancel_left, koranyiNorm_dilation,
      abs_of_pos hr]; rw [Metric.mem_closedBall, dist_one_right] at hw; nlinarith

/-- Exact Haar volume scaling for open Korányi balls. -/
theorem haarMeasure_ball (p : CRHeisenberg n) {r : ℝ} (hr : 0 < r) :
    HomogeneousGroup.haarMeasure (CRHeisenberg n) (Metric.ball p r) =
      ENNReal.ofReal (r ^ homogDim n) *
        HomogeneousGroup.haarMeasure (CRHeisenberg n) (Metric.ball (1 : CRHeisenberg n) 1) := by
  rw [ball_eq_left_mul_dilation p hr, haarMeasure_left_mul_dilation p hr]

/-- Exact Haar volume scaling for closed Korányi balls. -/
theorem haarMeasure_closedBall (p : CRHeisenberg n) {r : ℝ} (hr : 0 < r) :
    HomogeneousGroup.haarMeasure (CRHeisenberg n) (Metric.closedBall p r) =
      ENNReal.ofReal (r ^ homogDim n) *
        HomogeneousGroup.haarMeasure (CRHeisenberg n)
          (Metric.closedBall (1 : CRHeisenberg n) 1) := by
  rw [closedBall_eq_left_mul_dilation p hr, haarMeasure_left_mul_dilation p hr]

/-- The closed Korányi unit ball has positive finite Haar measure. -/
theorem haarMeasure_closedBall_one_pos_and_ne_top (n : ℕ) :
    0 < HomogeneousGroup.haarMeasure (CRHeisenberg n) (Metric.closedBall (1 : CRHeisenberg n) 1) ∧
      HomogeneousGroup.haarMeasure (CRHeisenberg n)
        (Metric.closedBall (1 : CRHeisenberg n) 1) ≠ ⊤ := by
  have hpos := (Metric.isOpen_ball.measure_pos (HomogeneousGroup.haarMeasure (CRHeisenberg n))
    ⟨1, Metric.mem_ball_self zero_lt_one⟩).trans_le (measure_mono Metric.ball_subset_closedBall)
  have hcomp : IsCompact (Metric.closedBall (1 : CRHeisenberg n) 1) := by
    have hB := (((isCompact_closedBall (0 : EuclideanSpace ℂ (Fin n)) 1).prod
      (isCompact_Icc (a := (-1 : ℝ)) (b := 1))).image (homeomorphProd n).symm.continuous)
    refine hB.of_isClosed_subset Metric.isClosed_closedBall fun p hp ↦ ?_
    rw [Metric.mem_closedBall, dist_one_right] at hp
    refine ⟨(p.horiz, p.vert), ⟨?_, ?_⟩, rfl⟩
    · rw [Metric.mem_closedBall, dist_zero_right]; exact (norm_horiz_le_koranyiNorm p).trans hp
    · exact abs_le.mp ((abs_vert_le_sq_koranyiNorm p).trans (by nlinarith [koranyiNorm_nonneg p]))
  exact ⟨hpos, hcomp.measure_lt_top.ne⟩

/-- Haar measure on `CRHeisenberg n` is Ahlfors `(2n + 2)`-regular for the Korányi metric. -/
instance instIsAhlforsRegularHaarMeasure (n : ℕ) :
    MeasureTheory.IsAhlforsRegular (homogDim n : ℝ)
      (HomogeneousGroup.haarMeasure (CRHeisenberg n)) := by
  obtain ⟨hpos, hne⟩ := haarMeasure_closedBall_one_pos_and_ne_top n
  let c : ℝ≥0 := (HomogeneousGroup.haarMeasure (CRHeisenberg n)
    (Metric.closedBall (1 : CRHeisenberg n) 1)).toNNReal
  have hc_coe : (c : ℝ≥0∞) =
      HomogeneousGroup.haarMeasure (CRHeisenberg n) (Metric.closedBall (1 : CRHeisenberg n) 1) :=
    ENNReal.coe_toNNReal hne
  have hc_pos : 0 < c := by rw [← ENNReal.coe_pos, hc_coe]; exact hpos
  exact MeasureTheory.IsAhlforsRegularWith.isAhlforsRegular (C₁ := c) (C₂ := c)
    ⟨⟨hc_pos, fun p r hr _ ↦ by
      rw [haarMeasure_closedBall p hr, ← hc_coe, ENNReal.rpow_natCast,
        ← ENNReal.ofReal_pow hr.le, mul_comm]⟩,
     ⟨hc_pos, fun p r hr ↦ by
      rw [haarMeasure_closedBall p hr, ← hc_coe, ENNReal.rpow_natCast,
        ← ENNReal.ofReal_pow hr.le, mul_comm]⟩⟩

/-- Haar measure on `CRHeisenberg n` is globally doubling with exact constant `2 ^ (2 * n + 2)`. -/
theorem isDoublingMeasureWith_haarMeasure (n : ℕ) :
    MeasureTheory.IsDoublingMeasureWith ((2 : ℝ≥0) ^ homogDim n)
      (HomogeneousGroup.haarMeasure (CRHeisenberg n)) := fun p r hr ↦ by
  rw [haarMeasure_closedBall p (by positivity), haarMeasure_closedBall p hr, mul_pow,
    ENNReal.ofReal_mul (by positivity), mul_assoc, ENNReal.ofReal_pow zero_le_two]; simp

/-- Haar measure on `CRHeisenberg n` is a globally doubling measure. -/
instance instIsDoublingMeasureHaarMeasure (n : ℕ) :
    MeasureTheory.IsDoublingMeasure (HomogeneousGroup.haarMeasure (CRHeisenberg n)) :=
  (isDoublingMeasureWith_haarMeasure n).isDoublingMeasure

end HomogeneousStructure

/-! ### Left- and Right-Invariant Horizontal and Vertical Vector Fields -/

section VectorFields

variable {n : ℕ}

/-- One-parameter horizontal real curve `s ↦ ⟨s • e_j, 0⟩` in `CRHeisenberg n`. -/
@[expose] noncomputable def horizBasisRe (j : Fin n) (s : ℝ) : CRHeisenberg n :=
  ⟨s • EuclideanSpace.single j (1 : ℂ), 0⟩

/-- One-parameter horizontal imaginary curve `s ↦ ⟨s • (i e_j), 0⟩` in `CRHeisenberg n`. -/
@[expose] noncomputable def horizBasisIm (j : Fin n) (s : ℝ) : CRHeisenberg n :=
  ⟨s • EuclideanSpace.single j Complex.I, 0⟩

/-- One-parameter vertical central curve `s ↦ ⟨0, s⟩` in `CRHeisenberg n`. -/
@[expose] def vertBasis (s : ℝ) : CRHeisenberg n := ⟨0, s⟩

@[simp, grind =] theorem horizBasisRe_zero (j : Fin n) : horizBasisRe j 0 = 1 := by
  ext <;> simp [horizBasisRe]

@[simp, grind =] theorem horizBasisIm_zero (j : Fin n) : horizBasisIm j 0 = 1 := by
  ext <;> simp [horizBasisIm]

@[simp, grind =] theorem vertBasis_zero : (vertBasis (n := n) 0) = 1 := rfl

private lemma inner_smul_single_im (u : EuclideanSpace ℂ (Fin n)) (j : Fin n) (s : ℝ) (c : ℂ) :
    (inner ℂ (s • EuclideanSpace.single j c) u).im = s * ((u j).im * c.re - (u j).re * c.im) := by
  rw [inner_im_eq_sum, Finset.sum_eq_single j (fun _ _ h ↦ by simp [h])
    fun h ↦ absurd (Finset.mem_univ j) h]
  simp [Complex.real_smul]; ring

/-- Exact coordinate formula for right multiplication by `horizBasisRe j s`. -/
theorem mul_horizBasisRe (p : CRHeisenberg n) (j : Fin n) (s : ℝ) :
    p * horizBasisRe j s =
      ⟨p.horiz + s • EuclideanSpace.single j (1 : ℂ), p.vert + 2 * s * (p.horiz j).im⟩ := by
  ext; · rfl
  · simp [horizBasisRe, inner_smul_single_im]; ring

/-- Exact coordinate formula for right multiplication by `horizBasisIm j s`. -/
theorem mul_horizBasisIm (p : CRHeisenberg n) (j : Fin n) (s : ℝ) :
    p * horizBasisIm j s =
      ⟨p.horiz + s • EuclideanSpace.single j Complex.I, p.vert - 2 * s * (p.horiz j).re⟩ := by
  ext; · rfl
  · simp [horizBasisIm, inner_smul_single_im]; ring

/-- Exact coordinate formula for left multiplication by `horizBasisRe j s`. -/
theorem horizBasisRe_mul (p : CRHeisenberg n) (j : Fin n) (s : ℝ) :
    horizBasisRe j s * p =
      ⟨s • EuclideanSpace.single j (1 : ℂ) + p.horiz, p.vert - 2 * s * (p.horiz j).im⟩ := by
  ext; · rfl
  · simp only [mul_vert, horizBasisRe, zero_add]
    rw [← inner_conj_symm p.horiz, Complex.conj_im, inner_smul_single_im]; simp; ring

/-- Exact coordinate formula for left multiplication by `horizBasisIm j s`. -/
theorem horizBasisIm_mul (p : CRHeisenberg n) (j : Fin n) (s : ℝ) :
    horizBasisIm j s * p =
      ⟨s • EuclideanSpace.single j Complex.I + p.horiz, p.vert + 2 * s * (p.horiz j).re⟩ := by
  ext; · rfl
  · simp only [mul_vert, horizBasisIm, zero_add]
    rw [← inner_conj_symm p.horiz, Complex.conj_im, inner_smul_single_im]; simp; ring

/-- Exact coordinate formula for multiplication by `vertBasis s` (central). -/
theorem mul_vertBasis (p : CRHeisenberg n) (s : ℝ) :
    p * vertBasis s = ⟨p.horiz, p.vert + s⟩ := by ext <;> simp [vertBasis]

/-- `vertBasis s` commutes with every element of `CRHeisenberg n`. -/
theorem vertBasis_mul (p : CRHeisenberg n) (s : ℝ) :
    vertBasis s * p = ⟨p.horiz, p.vert + s⟩ := by ext <;> simp [vertBasis, add_comm]

/-- Left-invariant horizontal vector field $X_j = \partial_{x_j} + 2 y_j \partial_t$. -/
@[expose] noncomputable def leftX (j : Fin n) (f : CRHeisenberg n → ℝ) (p : CRHeisenberg n) : ℝ :=
  deriv (fun s : ℝ ↦ f (p * horizBasisRe j s)) 0

/-- Left-invariant horizontal vector field $Y_j = \partial_{y_j} - 2 x_j \partial_t$. -/
@[expose] noncomputable def leftY (j : Fin n) (f : CRHeisenberg n → ℝ) (p : CRHeisenberg n) : ℝ :=
  deriv (fun s : ℝ ↦ f (p * horizBasisIm j s)) 0

/-- Bi-invariant vertical vector field $T = \partial_t$. -/
@[expose] noncomputable def vertT (f : CRHeisenberg n → ℝ) (p : CRHeisenberg n) : ℝ :=
  deriv (fun s : ℝ ↦ f (p * vertBasis s)) 0

/-- Right-invariant horizontal vector field $X_j^R = \partial_{x_j} - 2 y_j \partial_t$. -/
@[expose] noncomputable def rightX (j : Fin n) (f : CRHeisenberg n → ℝ) (p : CRHeisenberg n) :
    ℝ :=
  deriv (fun s : ℝ ↦ f (horizBasisRe j s * p)) 0

/-- Right-invariant horizontal vector field $Y_j^R = \partial_{y_j} + 2 x_j \partial_t$. -/
@[expose] noncomputable def rightY (j : Fin n) (f : CRHeisenberg n → ℝ) (p : CRHeisenberg n) :
    ℝ :=
  deriv (fun s : ℝ ↦ f (horizBasisIm j s * p)) 0

theorem leftX_def (j : Fin n) (f : CRHeisenberg n → ℝ) (p : CRHeisenberg n) :
    leftX j f p = deriv (fun s : ℝ ↦ f (p * horizBasisRe j s)) 0 := rfl

theorem leftY_def (j : Fin n) (f : CRHeisenberg n → ℝ) (p : CRHeisenberg n) :
    leftY j f p = deriv (fun s : ℝ ↦ f (p * horizBasisIm j s)) 0 := rfl

theorem vertT_def (f : CRHeisenberg n → ℝ) (p : CRHeisenberg n) :
    vertT f p = deriv (fun s : ℝ ↦ f (p * vertBasis s)) 0 := rfl

theorem rightX_def (j : Fin n) (f : CRHeisenberg n → ℝ) (p : CRHeisenberg n) :
    rightX j f p = deriv (fun s : ℝ ↦ f (horizBasisRe j s * p)) 0 := rfl

theorem rightY_def (j : Fin n) (f : CRHeisenberg n → ℝ) (p : CRHeisenberg n) :
    rightY j f p = deriv (fun s : ℝ ↦ f (horizBasisIm j s * p)) 0 := rfl

theorem leftX_mul_left (j : Fin n) (f : CRHeisenberg n → ℝ) (g p : CRHeisenberg n) :
    leftX j (fun q ↦ f (g * q)) p = leftX j f (g * p) := by simp only [leftX_def, mul_assoc]

theorem leftY_mul_left (j : Fin n) (f : CRHeisenberg n → ℝ) (g p : CRHeisenberg n) :
    leftY j (fun q ↦ f (g * q)) p = leftY j f (g * p) := by simp only [leftY_def, mul_assoc]

theorem rightX_mul_right (j : Fin n) (f : CRHeisenberg n → ℝ) (g p : CRHeisenberg n) :
    rightX j (fun q ↦ f (q * g)) p = rightX j f (p * g) := by simp only [rightX_def, mul_assoc]

theorem rightY_mul_right (j : Fin n) (f : CRHeisenberg n → ℝ) (g p : CRHeisenberg n) :
    rightY j (fun q ↦ f (q * g)) p = rightY j f (p * g) := by simp only [rightY_def, mul_assoc]

private lemma deriv_comp_linear_zero {φ : ℝ → ℝ} (c : ℝ) (hφ : DifferentiableAt ℝ φ 0) :
    deriv (fun s : ℝ ↦ φ (c * s)) 0 = c * deriv φ 0 := by
  have hlin : HasDerivAt (fun s : ℝ ↦ c * s) c 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul c
  have hφ' : HasDerivAt φ (deriv φ 0) (c * 0) := by simpa using hφ.hasDerivAt
  rw [show (fun s : ℝ ↦ φ (c * s)) = φ ∘ (fun s : ℝ ↦ c * s) from rfl,
    (hφ'.comp (0 : ℝ) hlin).deriv, mul_comm]

/-- Intertwining of left-invariant `X_j` on `ξ ↦ g (dilation r (ξ⁻¹ * η))` with
`-r * rightX_j g`. -/
theorem leftX_comp_dilation_inv_mul (j : Fin n) (g : CRHeisenberg n → ℝ)
    (r : ℝ) (ξ η : CRHeisenberg n)
    (hg : DifferentiableAt ℝ (fun s : ℝ ↦ g (horizBasisRe j s * dilation r (ξ⁻¹ * η))) 0) :
    leftX j (fun q ↦ g (dilation r (q⁻¹ * η))) ξ = -r * rightX j g (dilation r (ξ⁻¹ * η)) := by
  have hc : (fun s : ℝ ↦ g (dilation r ((ξ * horizBasisRe j s)⁻¹ * η))) =
      fun s : ℝ ↦ g (horizBasisRe j ((-r) * s) * dilation r (ξ⁻¹ * η)) := by
    ext s; rw [show (ξ * horizBasisRe j s)⁻¹ * η = (horizBasisRe j s)⁻¹ * (ξ⁻¹ * η) by group,
      map_mul, show dilation r ((horizBasisRe j s)⁻¹) = horizBasisRe j ((-r) * s) by
        ext <;> simp [horizBasisRe, mul_smul]]
  rw [leftX_def, hc, rightX_def]; exact deriv_comp_linear_zero (-r) hg

/-- Intertwining of left-invariant `Y_j` on `ξ ↦ g (dilation r (ξ⁻¹ * η))` with
`-r * rightY_j g`. -/
theorem leftY_comp_dilation_inv_mul (j : Fin n) (g : CRHeisenberg n → ℝ)
    (r : ℝ) (ξ η : CRHeisenberg n)
    (hg : DifferentiableAt ℝ (fun s : ℝ ↦ g (horizBasisIm j s * dilation r (ξ⁻¹ * η))) 0) :
    leftY j (fun q ↦ g (dilation r (q⁻¹ * η))) ξ = -r * rightY j g (dilation r (ξ⁻¹ * η)) := by
  have hc : (fun s : ℝ ↦ g (dilation r ((ξ * horizBasisIm j s)⁻¹ * η))) =
      fun s : ℝ ↦ g (horizBasisIm j ((-r) * s) * dilation r (ξ⁻¹ * η)) := by
    ext s; rw [show (ξ * horizBasisIm j s)⁻¹ * η = (horizBasisIm j s)⁻¹ * (ξ⁻¹ * η) by group,
      map_mul, show dilation r ((horizBasisIm j s)⁻¹) = horizBasisIm j ((-r) * s) by
        ext <;> simp [horizBasisIm, mul_smul]]
  rw [leftY_def, hc, rightY_def]; exact deriv_comp_linear_zero (-r) hg

/-- Intertwining of vertical `T` on `ξ ↦ g (dilation r (ξ⁻¹ * η))` with `-r^2 * vertT g`. -/
theorem vertT_comp_dilation_inv_mul (g : CRHeisenberg n → ℝ)
    (r : ℝ) (ξ η : CRHeisenberg n)
    (hg : DifferentiableAt ℝ (fun s : ℝ ↦ g (dilation r (ξ⁻¹ * η) * vertBasis s)) 0) :
    vertT (fun q ↦ g (dilation r (q⁻¹ * η))) ξ = -(r ^ 2) * vertT g (dilation r (ξ⁻¹ * η)) := by
  have hc : (fun s : ℝ ↦ g (dilation r ((ξ * vertBasis s)⁻¹ * η))) =
      fun s : ℝ ↦ g (dilation r (ξ⁻¹ * η) * vertBasis ((-(r ^ 2)) * s)) := by
    ext s; rw [show (ξ * vertBasis s)⁻¹ * η = (vertBasis s)⁻¹ * (ξ⁻¹ * η) by group, map_mul,
      show dilation r ((vertBasis (n := n) s)⁻¹) = vertBasis (n := n) ((-(r ^ 2)) * s) by
        ext <;> simp [vertBasis], vertBasis_mul, ← mul_vertBasis]
  rw [vertT_def, hc, vertT_def]; exact deriv_comp_linear_zero (-(r ^ 2)) hg

end VectorFields

end CRHeisenberg
