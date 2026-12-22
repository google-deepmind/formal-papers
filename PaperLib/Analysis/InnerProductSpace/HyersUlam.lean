module

public import TauCeti.Analysis.Normed.Operator.LinearIsometry
public import PaperLib.Topology.MetricSpace.QuasiIsometry

import Mathlib.Analysis.InnerProductSpace.Adjoint
import TauCeti.Analysis.InnerProductSpace.Isometry

/-!
# Hyers–Ulam Stability of Approximate Isometries on Real Hilbert Spaces

Following Hyers–Ulam (1945), Fickett (1982), Omladič–Šemrl (1995), Väisälä (2002), and
Šemrl–Väisälä (2003), this module develops the classical stability theory of $\varepsilon$-rough
isometric embeddings on arbitrary (possibly infinite-dimensional and non-separable) real inner
product spaces and real Hilbert spaces under standard Lean axioms:

1. **Non-surjective Mazur–Ulam linearity and closed range**: any distance-preserving map
   $g : E \to F$ fixing $0$ between real inner product spaces preserves inner products, midpoints,
   addition, and real scalar multiplication (`Isometry.toRealLinearIsometryOfMapZero`), and when
   $E$ is complete its range submodule is closed (`LinearIsometry.isClosed_range`, complementing
   `LinearIsometry.completeSpace_range` from `TauCeti`).
2. **Dyadic limit construction and global sublinear bound**: for any $\varepsilon$-rough isometric
   embedding $f : E \to K$ into a complete real Hilbert space $K$ with $f(0) = 0$, the dyadic
   sequence $2^{-n} f(2^n x)$ converges to a linear isometry $U$ satisfying
   $\|f(x) - U x\| \le \sqrt{6 \varepsilon \|x\| + \varepsilon^2}$, uniquely determined by its
   sublinear ray error.
3. **Directional inner-product bound, Šemrl–Väisälä left approximation, and Omladič–Šemrl
   surjective stability**: for unit $e \in E$,
   $|\langle f(x), U e \rangle - \langle x, e \rangle| \le 2\varepsilon$. Passing to the Hilbert
   adjoint $T = U^* \in \mathcal{B}(K, H)$ yields $\|T f(x) - x\| \le 2\varepsilon$ with
   $\|T\| \le 1$ (and $\|T\| = 1$ when $H$ is nontrivial); when $f$ is surjective, $U$ is
   surjective with sharp uniform error $\|f(x) - U x\| \le 2\varepsilon$, witnessed by
   `InnerProductSpace.swapShiftApproxIsometry`.

## Main declarations

* `LinearIsometry.isClosed_range`.
* `Isometry.real_inner_map_map_of_map_zero`, `Isometry.map_add_of_map_zero`,
  `Isometry.map_smul_of_map_zero`, `Isometry.map_half_add_of_map_zero`,
  `Isometry.toRealLinearIsometryOfMapZero`.
* `Metric.isRoughIsometricEmbedding_iff_norm`, `Metric.IsRoughIsometricEmbedding.sub_const`,
  `Metric.isRoughIsometricEmbedding_sub_const_iff`,
  `Metric.isRoughIsometricEmbedding_sub_apply_zero_iff`.
* `InnerProductSpace.norm_sub_inv_natCast_smul_sq_le`, `InnerProductSpace.hyersUlamLimit`,
  `InnerProductSpace.tendsto_hyersUlamLimit`, `InnerProductSpace.isometry_hyersUlamLimit`,
  `InnerProductSpace.hyersUlamLimitLinearIsometry`,
  `InnerProductSpace.norm_sub_hyersUlamLimitLinearIsometry_le`,
  `InnerProductSpace.linearMap_eq_hyersUlamLimitLinearIsometry_of_tendsto_dyadic`.
* `InnerProductSpace.abs_inner_hyersUlamLimitLinearIsometry_sub_le`,
  `InnerProductSpace.exists_contractive_left_approx`,
  `InnerProductSpace.exists_norm_one_left_approx`.
* `InnerProductSpace.surjective_hyersUlamLimitLinearIsometry_of_surjective`,
  `InnerProductSpace.hyersUlamLimitLinearIsometryEquiv`,
  `InnerProductSpace.norm_sub_hyersUlamLimitLinearIsometryEquiv_le`,
  `InnerProductSpace.exists_linearIsometryEquiv_approx_of_surjective`.
* `InnerProductSpace.swapShiftApproxIsometry`,
  `InnerProductSpace.norm_swapShiftApproxIsometry_sub_eq_two_mul`,
  `InnerProductSpace.not_exists_norm_one_left_approx_of_subsingleton`.

## References

* Peter Semrl, *Approximate isometries of Hilbert spaces*, arXiv:2501.17672 (2025) (source
  licensed under CC BY 4.0).
-/

public section

open Filter Function Set Topology
open scoped InnerProductSpace

/-! ### Closed Range of Linear Isometries -/

namespace LinearIsometry

section ClosedRange

variable {𝕜 𝕜₂ E F : Type*} [Semiring 𝕜] [Semiring 𝕜₂]
  [SeminormedAddCommGroup E] [NormedAddCommGroup F] [Module 𝕜 E] [Module 𝕜₂ F]
  {σ₁₂ : 𝕜 →+* 𝕜₂} [RingHomSurjective σ₁₂]

/-- The range of a linear isometry from a complete seminormed module into a normed module is
closed. -/
theorem isClosed_range [CompleteSpace E] (U : E →ₛₗᵢ[σ₁₂] F) :
    IsClosed (LinearMap.range U.toLinearMap : Set F) := by
  simpa only [LinearMap.coe_range, coe_toLinearMap] using
    U.isometry.isUniformInducing.isComplete_range.isClosed

end ClosedRange

end LinearIsometry

/-! ### Non-Surjective Mazur–Ulam Linearity on Real Inner Product Spaces -/

namespace Isometry

section InnerMapMap

variable {E F : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
  [SeminormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Any distance-preserving map fixing `0` between real inner product spaces preserves the real
inner product, without assuming surjectivity or linearity. -/
theorem real_inner_map_map_of_map_zero {f : E → F} (hf : Isometry f) (hf0 : f 0 = 0) (x y : E) :
    ⟪f x, f y⟫_ℝ = ⟪x, y⟫_ℝ :=
  TauCeti.real_inner_map_map_of_dist_map_eq (s := univ) trivial hf0
    (fun z _ w _ ↦ hf.dist_eq z w) trivial trivial

end InnerMapMap

section RealLinearIsometry

variable {E F : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Any distance-preserving map fixing `0` from a real inner product space into a normed real
inner product space is additive. -/
theorem map_add_of_map_zero {f : E → F} (hf : Isometry f) (hf0 : f 0 = 0) (x y : E) :
    f (x + y) = f x + f y := by
  simpa only [one_smul] using
    TauCeti.map_smul_add_smul_of_inner_map_map (hf.real_inner_map_map_of_map_zero hf0) 1 1 x y

/-- Any distance-preserving map fixing `0` from a real inner product space into a normed real
inner product space commutes with real scalar multiplication. -/
theorem map_smul_of_map_zero {f : E → F} (hf : Isometry f) (hf0 : f 0 = 0) (c : ℝ) (x : E) :
    f (c • x) = c • f x := by
  simpa only [zero_smul, add_zero] using
    TauCeti.map_smul_add_smul_of_inner_map_map (hf.real_inner_map_map_of_map_zero hf0) c 0 x 0

/-- Any distance-preserving map fixing `0` from a real inner product space into a normed real
inner product space preserves arithmetic midpoints $\tfrac{1}{2}(x + y)$. -/
theorem map_half_add_of_map_zero {f : E → F} (hf : Isometry f) (hf0 : f 0 = 0) (x y : E) :
    f ((2 : ℝ)⁻¹ • (x + y)) = (2 : ℝ)⁻¹ • (f x + f y) := by
  rw [hf.map_smul_of_map_zero hf0, hf.map_add_of_map_zero hf0]

/-- Non-surjective Mazur–Ulam theorem on real inner product spaces: every distance-preserving map
`f : E → F` satisfying `f 0 = 0` bundles as a real linear isometry `E →ₗᵢ[ℝ] F`. -/
def toRealLinearIsometryOfMapZero {f : E → F} (hf : Isometry f) (hf0 : f 0 = 0) :
    E →ₗᵢ[ℝ] F where
  toFun := f
  map_add' := hf.map_add_of_map_zero hf0
  map_smul' := hf.map_smul_of_map_zero hf0
  norm_map' := hf.norm_map_of_map_zero hf0

/-- Definitional unfolding of `Isometry.toRealLinearIsometryOfMapZero`. -/
theorem toRealLinearIsometryOfMapZero_def {f : E → F} (hf : Isometry f) (hf0 : f 0 = 0) :
    hf.toRealLinearIsometryOfMapZero hf0 =
      { toFun := f
        map_add' := hf.map_add_of_map_zero hf0
        map_smul' := hf.map_smul_of_map_zero hf0
        norm_map' := hf.norm_map_of_map_zero hf0 } := by
  rfl

@[simp, grind =]
theorem coe_toRealLinearIsometryOfMapZero {f : E → F} (hf : Isometry f) (hf0 : f 0 = 0) :
    ⇑(hf.toRealLinearIsometryOfMapZero hf0) = f := by
  rfl

@[grind =]
theorem toRealLinearIsometryOfMapZero_apply {f : E → F} (hf : Isometry f) (hf0 : f 0 = 0)
    (x : E) :
    hf.toRealLinearIsometryOfMapZero hf0 x = f x := by
  rfl

end RealLinearIsometry

end Isometry

/-! ### Norm Characterization and Translation Invariance of Rough Isometric Embeddings -/

namespace Metric

section RoughNormShift

variable {X E F : Type*} [PseudoMetricSpace X] [SeminormedAddCommGroup E]
  [SeminormedAddCommGroup F]

/-- Characterization of $\varepsilon$-rough isometric embeddings between seminormed additive
commutative groups via norm differences $|\,\|f(x) - f(y)\| - \|x - y\|\,| \le \varepsilon$. -/
theorem isRoughIsometricEmbedding_iff_norm {ε : ℝ} {f : E → F} :
    IsRoughIsometricEmbedding ε f ↔
      0 ≤ ε ∧ ∀ x y : E, |‖f x - f y‖ - ‖x - y‖| ≤ ε := by
  simpa only [dist_eq_norm] using (isRoughIsometricEmbedding_iff_abs (C := ε) (f := f))

/-- Subtracting a constant target vector preserves $\varepsilon$-rough isometric embeddings. -/
theorem IsRoughIsometricEmbedding.sub_const {ε : ℝ} {f : X → F}
    (hf : IsRoughIsometricEmbedding ε f) (c : F) :
    IsRoughIsometricEmbedding ε (fun x ↦ f x - c) := by
  rw [isRoughIsometricEmbedding_iff_abs] at hf ⊢
  exact ⟨hf.1, fun x y ↦ by simpa only [dist_sub_right] using hf.2 x y⟩

/-- Translation invariance of `Metric.IsRoughIsometricEmbedding` in the target space. -/
theorem isRoughIsometricEmbedding_sub_const_iff {ε : ℝ} {f : X → F} {c : F} :
    IsRoughIsometricEmbedding ε (fun x ↦ f x - c) ↔ IsRoughIsometricEmbedding ε f :=
  ⟨fun h ↦ by simpa only [sub_neg_eq_add, sub_add_cancel] using h.sub_const (-c),
    fun h ↦ h.sub_const c⟩

/-- Normalizing a map `f : E → F` at the origin via `x ↦ f x - f 0` preserves
`Metric.IsRoughIsometricEmbedding`. -/
theorem isRoughIsometricEmbedding_sub_apply_zero_iff {ε : ℝ} {f : E → F} :
    IsRoughIsometricEmbedding ε (fun x ↦ f x - f 0) ↔ IsRoughIsometricEmbedding ε f :=
  isRoughIsometricEmbedding_sub_const_iff

end RoughNormShift

end Metric

/-! ### Sphere-Intersection Scaling and the Hyers–Ulam Dyadic Limit Isometry -/

namespace InnerProductSpace

private lemma tendsto_inv_pow_two :
    Tendsto (fun n : ℕ ↦ ((2 : ℝ) ^ n)⁻¹) atTop (𝓝 0) :=
  (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).inv_tendsto_atTop

private lemma abs_inv_mul_sub_eq {c a b : ℝ} (hc : 0 < c) :
    |c⁻¹ * a - b| = c⁻¹ * |a - c * b| := by
  have h1 : c⁻¹ * a - b = c⁻¹ * (a - c * b) := by
    rw [mul_sub, inv_mul_cancel_left₀ hc.ne']
  rw [h1, abs_mul, abs_of_pos (inv_pos.mpr hc)]

private lemma tendsto_of_abs_sub_le_inv_pow_two_mul {u : ℕ → ℝ} {L B : ℝ}
    (h : ∀ n : ℕ, |u n - L| ≤ ((2 : ℝ) ^ n)⁻¹ * B) :
    Tendsto u atTop (𝓝 L) := by
  rw [Metric.tendsto_nhds]
  intro δ hδ
  have hlim : Tendsto (fun n : ℕ ↦ ((2 : ℝ) ^ n)⁻¹ * B) atTop (𝓝 0) := by
    simpa only [zero_mul] using tendsto_inv_pow_two.mul_const B
  filter_upwards [hlim.eventually (gt_mem_nhds hδ)] with n hn
  rw [Real.dist_eq]
  exact (h n).trans_lt hn

section SphereIntersection

variable {E F : Type*} [SeminormedAddCommGroup E] [Module ℝ E]
  [SeminormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Quantitative sphere-intersection scaling inequality: if $k \ge 1$ satisfies
$k \|x\| - \varepsilon \ge 0$ and $|\,\|f(k x)\| - k \|x\|\,| \le \varepsilon$, then every
$y \in F$ with $\|y\| \le \|x\| + \varepsilon$ and $\|y - f(k x)\| \le (k - 1)\|x\| + \varepsilon$
satisfies $\|y - k^{-1} f(k x)\|^2 \le 6\varepsilon \|x\|(1 - k^{-1}) +
\varepsilon^2(1 - k^{-1} + k^{-2})$. -/
theorem norm_sub_inv_natCast_smul_sq_le {f : E → F} {ε : ℝ} {x : E} {k : ℕ} {y : F}
    (hk : 1 ≤ k) (hkx : 0 ≤ (k : ℝ) * ‖x‖ - ε)
    (hfk : |‖f ((k : ℝ) • x)‖ - (k : ℝ) * ‖x‖| ≤ ε)
    (hy : ‖y‖ ≤ ‖x‖ + ε)
    (hyf : ‖y - f ((k : ℝ) • x)‖ ≤ ((k : ℝ) - 1) * ‖x‖ + ε) :
    ‖y - (k : ℝ)⁻¹ • f ((k : ℝ) • x)‖ ^ 2 ≤
      6 * ε * ‖x‖ * (1 - (k : ℝ)⁻¹) + ε ^ 2 * (1 - (k : ℝ)⁻¹ + ((k : ℝ)⁻¹) ^ 2) := by
  set w : F := f ((k : ℝ) • x)
  set r : ℝ := ‖x‖
  set t : ℝ := (k : ℝ)⁻¹
  have hk_one : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk
  have hk_pos : (0 : ℝ) < k := zero_lt_one.trans_le hk_one
  have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
  have ht_nonneg : 0 ≤ t := inv_nonneg.mpr hk_pos.le
  have h1t_nonneg : 0 ≤ 1 - t := sub_nonneg.mpr (inv_le_one_of_one_le₀ hk_one)
  have hbary : ‖y - t • w‖ ^ 2 =
      (1 - t) * ‖y‖ ^ 2 + t * ‖y - w‖ ^ 2 - t * (1 - t) * ‖w‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
      mul_pow, sq_abs]
    ring
  have h1 : (1 - t) * ‖y‖ ^ 2 ≤ (1 - t) * (r + ε) ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg y) hy 2) h1t_nonneg
  have h2 : t * ‖y - w‖ ^ 2 ≤ t * (((k : ℝ) - 1) * r + ε) ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hyf 2) ht_nonneg
  have hw_lo : (k : ℝ) * r - ε ≤ ‖w‖ := by linarith [(abs_sub_le_iff.mp hfk).2]
  have h3 : t * (1 - t) * ((k : ℝ) * r - ε) ^ 2 ≤ t * (1 - t) * ‖w‖ ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hkx hw_lo 2) (mul_nonneg ht_nonneg h1t_nonneg)
  have hpoly :
      (1 - t) * (r + ε) ^ 2 + t * (((k : ℝ) - 1) * r + ε) ^ 2 -
        t * (1 - t) * ((k : ℝ) * r - ε) ^ 2 =
      6 * ε * r * (1 - t) + ε ^ 2 * (1 - t + t ^ 2) := by
    dsimp only [t]; field_simp; ring
  linarith

end SphereIntersection

section DyadicStep

variable {E K : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
  [SeminormedAddCommGroup K] [InnerProductSpace ℝ K]

private lemma dyadic_step_sq_le {ε : ℝ} {f : E → K}
    (hf : Metric.IsRoughIsometricEmbedding ε f) (hf0 : f 0 = 0) {z : E} {m : ℕ}
    (hmz : 0 ≤ ((2 : ℝ) ^ m) * ‖z‖ - ε) :
    ‖f z - ((2 : ℝ) ^ m)⁻¹ • f ((2 : ℝ) ^ m • z)‖ ^ 2 ≤
      6 * ε * ‖z‖ * (1 - ((2 : ℝ) ^ m)⁻¹) +
        ε ^ 2 * (1 - ((2 : ℝ) ^ m)⁻¹ + (((2 : ℝ) ^ m)⁻¹) ^ 2) := by
  have hf_norm := (Metric.isRoughIsometricEmbedding_iff_norm.mp hf).2
  have hk : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by decide)
  have hcast : ((2 ^ m : ℕ) : ℝ) = (2 : ℝ) ^ m := Nat.cast_pow 2 m
  have hk_ge_one : (1 : ℝ) ≤ (2 : ℝ) ^ m := by exact_mod_cast hk
  have hfz : ‖f z‖ ≤ ‖z‖ + ε := by
    have h0 := (abs_sub_le_iff.mp (hf_norm z 0)).1
    rw [hf0, sub_zero, sub_zero] at h0; linarith
  have hfk : |‖f (((2 ^ m : ℕ) : ℝ) • z)‖ - ((2 ^ m : ℕ) : ℝ) * ‖z‖| ≤ ε := by
    have h0 := hf_norm (((2 ^ m : ℕ) : ℝ) • z) 0
    rwa [hf0, sub_zero, sub_zero, norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg _)] at h0
  have hyf : ‖f z - f (((2 ^ m : ℕ) : ℝ) • z)‖ ≤ (((2 ^ m : ℕ) : ℝ) - 1) * ‖z‖ + ε := by
    have h1 := (abs_sub_le_iff.mp (hf_norm z (((2 ^ m : ℕ) : ℝ) • z))).1
    have hsub : z - ((2 ^ m : ℕ) : ℝ) • z = (1 - ((2 ^ m : ℕ) : ℝ)) • z := by
      rw [sub_smul, one_smul]
    have hnorm_sub : ‖z - ((2 ^ m : ℕ) : ℝ) • z‖ = (((2 ^ m : ℕ) : ℝ) - 1) * ‖z‖ := by
      rw [hsub, norm_smul, Real.norm_eq_abs, abs_sub_comm,
        abs_of_nonneg (sub_nonneg.mpr (by simpa only [hcast] using hk_ge_one))]
    linarith
  simpa only [hcast] using
    norm_sub_inv_natCast_smul_sq_le (f := f) hk (by simpa only [hcast] using hmz) hfk hfz hyf

end DyadicStep

section DyadicLimitDef

variable {E K : Type*} [SMul ℝ E] [TopologicalSpace K] [Nonempty K] [SMul ℝ K]

/-- Pointwise Hyers–Ulam dyadic rescaling limit
$U(x) = \lim_{n \to \infty} 2^{-n} f(2^n x)$. -/
noncomputable def hyersUlamLimit (f : E → K) (x : E) : K :=
  limUnder atTop (fun n : ℕ ↦ ((2 : ℝ) ^ n)⁻¹ • f ((2 : ℝ) ^ n • x))

/-- Definitional unfolding of `InnerProductSpace.hyersUlamLimit`. -/
theorem hyersUlamLimit_def (f : E → K) (x : E) :
    hyersUlamLimit f x =
      limUnder atTop (fun n : ℕ ↦ ((2 : ℝ) ^ n)⁻¹ • f ((2 : ℝ) ^ n • x)) := by
  rfl

end DyadicLimitDef

section DyadicZero

variable {E K : Type*} [AddCommMonoid E] [Module ℝ E] [NormedAddCommGroup K] [Module ℝ K]

/-- When $f(0) = 0$, the Hyers–Ulam dyadic limit satisfies $U(0) = 0$. -/
theorem hyersUlamLimit_zero {f : E → K} (hf0 : f 0 = 0) :
    hyersUlamLimit f 0 = 0 := by
  have hconst : (fun n : ℕ ↦ ((2 : ℝ) ^ n)⁻¹ • f ((2 : ℝ) ^ n • (0 : E))) = fun _ ↦ 0 := by
    ext n; rw [smul_zero, hf0, smul_zero]
  rw [hyersUlamLimit_def, hconst]
  exact tendsto_nhds_unique (tendsto_nhds_limUnder ⟨0, tendsto_const_nhds⟩) tendsto_const_nhds

end DyadicZero

section DyadicConvergence

variable {E K : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
  [SeminormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]

/-- Pointwise convergence of the Hyers–Ulam dyadic sequence $2^{-n} f(2^n x)$ for every
$\varepsilon$-rough isometric embedding $f : E \to K$ into a complete real Hilbert space $K$ with
$f(0) = 0$. -/
theorem tendsto_hyersUlamLimit {ε : ℝ} {f : E → K}
    (hf : Metric.IsRoughIsometricEmbedding ε f) (hf0 : f 0 = 0) (x : E) :
    Tendsto (fun n : ℕ ↦ ((2 : ℝ) ^ n)⁻¹ • f ((2 : ℝ) ^ n • x)) atTop
      (𝓝 (hyersUlamLimit f x)) := by
  apply tendsto_nhds_limUnder
  apply cauchySeq_tendsto_of_complete
  have hε : 0 ≤ ε := hf.nonneg
  have hf_norm := (Metric.isRoughIsometricEmbedding_iff_norm.mp hf).2
  set a : ℕ → K := fun n ↦ ((2 : ℝ) ^ n)⁻¹ • f ((2 : ℝ) ^ n • x)
  rcases eq_or_lt_of_le (norm_nonneg x) with hx0 | hx_pos
  · have hzero : Tendsto a atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine tendsto_of_abs_sub_le_inv_pow_two_mul (B := ε) fun n ↦ ?_
      rw [sub_zero, abs_of_nonneg (norm_nonneg _), norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr (by positivity))]
      have h0 := (abs_sub_le_iff.mp (hf_norm ((2 : ℝ) ^ n • x) 0)).1
      rw [hf0, sub_zero, sub_zero, norm_smul, ← hx0, mul_zero] at h0
      exact mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr (by positivity))
    exact hzero.cauchySeq
  · rw [Metric.cauchySeq_iff]
    intro δ hδ
    have hpow_top : Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ n) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt one_lt_two
    have hbound_zero :
        Tendsto (fun n : ℕ ↦ 6 * ε * ‖x‖ * ((2 : ℝ) ^ n)⁻¹ + ε ^ 2 * (((2 : ℝ) ^ n)⁻¹) ^ 2)
          atTop (𝓝 0) := by
      simpa using (tendsto_inv_pow_two.const_mul (6 * ε * ‖x‖)).add
        ((tendsto_inv_pow_two.pow 2).const_mul (ε ^ 2))
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      (((hpow_top.atTop_mul_const hx_pos).eventually_ge_atTop ε).and
        (hbound_zero.eventually (gt_mem_nhds (sq_pos_of_pos hδ))))
    refine ⟨N, fun p hp q hq ↦ ?_⟩
    have hle_case : ∀ {n r : ℕ}, N ≤ n → n ≤ r → dist (a n) (a r) < δ := by
      intro n r hNn hnr
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hnr
      obtain ⟨hε_le, hδ_sq⟩ := hN n hNn
      have hm1 : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ one_le_two
      have hinv_m_le : ((2 : ℝ) ^ m)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hm1
      have hinv_m_nonneg : 0 ≤ ((2 : ℝ) ^ m)⁻¹ := inv_nonneg.mpr (by positivity)
      have hmz : 0 ≤ (2 : ℝ) ^ m * ‖(2 : ℝ) ^ n • x‖ - ε := by
        rw [norm_smul, Real.norm_of_nonneg (by positivity), ← mul_assoc]
        have hgrow : (2 : ℝ) ^ n * ‖x‖ ≤ (2 : ℝ) ^ m * (2 : ℝ) ^ n * ‖x‖ :=
          mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (by positivity) hm1) hx_pos.le
        linarith
      have hstep := dyadic_step_sq_le hf hf0 hmz
      have hstep' :
          ‖f ((2 : ℝ) ^ n • x) -
              ((2 : ℝ) ^ m)⁻¹ • f ((2 : ℝ) ^ m • ((2 : ℝ) ^ n • x))‖ ^ 2 ≤
            6 * ε * ((2 : ℝ) ^ n * ‖x‖) + ε ^ 2 := by
        rw [norm_smul, Real.norm_of_nonneg (by positivity)] at hstep
        have ht1 : 6 * ε * ((2 : ℝ) ^ n * ‖x‖) * (1 - ((2 : ℝ) ^ m)⁻¹) ≤
            6 * ε * ((2 : ℝ) ^ n * ‖x‖) :=
          mul_le_of_le_one_right (by positivity) (by linarith)
        have ht2 : ε ^ 2 * (1 - ((2 : ℝ) ^ m)⁻¹ + (((2 : ℝ) ^ m)⁻¹) ^ 2) ≤ ε ^ 2 :=
          mul_le_of_le_one_right (by positivity) (by nlinarith)
        linarith
      have hdiff : a n - a (n + m) =
          ((2 : ℝ) ^ n)⁻¹ •
            (f ((2 : ℝ) ^ n • x) -
              ((2 : ℝ) ^ m)⁻¹ • f ((2 : ℝ) ^ m • ((2 : ℝ) ^ n • x))) := by
        dsimp only [a]
        rw [smul_sub, smul_smul, smul_smul, pow_add, mul_inv,
          mul_comm ((2 : ℝ) ^ m) ((2 : ℝ) ^ n)]
      have hdist_sq : dist (a n) (a (n + m)) ^ 2 < δ ^ 2 := by
        rw [dist_eq_norm, hdiff, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr (by positivity)), mul_pow]
        have hmul := mul_le_mul_of_nonneg_left hstep' (sq_nonneg (((2 : ℝ) ^ n)⁻¹))
        have hrhs :
            (((2 : ℝ) ^ n)⁻¹) ^ 2 * (6 * ε * ((2 : ℝ) ^ n * ‖x‖) + ε ^ 2) =
              6 * ε * ‖x‖ * ((2 : ℝ) ^ n)⁻¹ + ε ^ 2 * (((2 : ℝ) ^ n)⁻¹) ^ 2 := by
          have hne : (2 : ℝ) ^ n ≠ 0 := by positivity
          field_simp
        linarith
      exact lt_of_pow_lt_pow_left₀ 2 hδ.le hdist_sq
    rcases le_total p q with hpq | hqp
    · exact hle_case hp hpq
    · rw [dist_comm]; exact hle_case hq hqp

end DyadicConvergence

section DyadicLinearIsometry

variable {E K : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]

/-- The Hyers–Ulam dyadic limit of an origin-preserving $\varepsilon$-rough isometric embedding is
distance-preserving. -/
theorem isometry_hyersUlamLimit {ε : ℝ} {f : E → K}
    (hf : Metric.IsRoughIsometricEmbedding ε f) (hf0 : f 0 = 0) :
    Isometry (hyersUlamLimit f) := by
  rw [isometry_iff_dist_eq]
  intro x y
  have hnorm_lim := ((tendsto_hyersUlamLimit hf hf0 x).sub (tendsto_hyersUlamLimit hf hf0 y)).norm
  have hnorm_lim' :
      Tendsto (fun n : ℕ ↦ ‖((2 : ℝ) ^ n)⁻¹ • f ((2 : ℝ) ^ n • x) -
          ((2 : ℝ) ^ n)⁻¹ • f ((2 : ℝ) ^ n • y)‖) atTop (𝓝 ‖x - y‖) := by
    refine tendsto_of_abs_sub_le_inv_pow_two_mul (B := ε) fun n ↦ ?_
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (by positivity)),
      abs_inv_mul_sub_eq (by positivity)]
    have hxy := (Metric.isRoughIsometricEmbedding_iff_norm.mp hf).2
      ((2 : ℝ) ^ n • x) ((2 : ℝ) ^ n • y)
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg (by positivity)] at hxy
    exact mul_le_mul_of_nonneg_left hxy (inv_nonneg.mpr (by positivity))
  simpa only [dist_eq_norm] using tendsto_nhds_unique hnorm_lim hnorm_lim'

/-- The Hyers–Ulam dyadic limit bundled as a real linear isometry `E →ₗᵢ[ℝ] K`. -/
noncomputable def hyersUlamLimitLinearIsometry {ε : ℝ} {f : E → K}
    (hf : Metric.IsRoughIsometricEmbedding ε f) (hf0 : f 0 = 0) :
    E →ₗᵢ[ℝ] K :=
  (isometry_hyersUlamLimit hf hf0).toRealLinearIsometryOfMapZero (hyersUlamLimit_zero hf0)

/-- Definitional unfolding of `InnerProductSpace.hyersUlamLimitLinearIsometry`. -/
theorem hyersUlamLimitLinearIsometry_def {ε : ℝ} {f : E → K}
    (hf : Metric.IsRoughIsometricEmbedding ε f) (hf0 : f 0 = 0) :
    hyersUlamLimitLinearIsometry hf hf0 =
      (isometry_hyersUlamLimit hf hf0).toRealLinearIsometryOfMapZero
        (hyersUlamLimit_zero hf0) := by
  rfl

@[simp, grind =]
theorem hyersUlamLimitLinearIsometry_apply {ε : ℝ} {f : E → K}
    (hf : Metric.IsRoughIsometricEmbedding ε f) (hf0 : f 0 = 0) (x : E) :
    hyersUlamLimitLinearIsometry hf hf0 x = hyersUlamLimit f x := by
  rfl

/-- Global Hyers–Ulam–Fickett–Väisälä approximation bound:
$\|f(x) - U x\| \le \sqrt{6\varepsilon \|x\| + \varepsilon^2}$ for every $x \in E$. -/
theorem norm_sub_hyersUlamLimitLinearIsometry_le {ε : ℝ} {f : E → K}
    (hf : Metric.IsRoughIsometricEmbedding ε f) (hf0 : f 0 = 0) (x : E) :
    ‖f x - hyersUlamLimitLinearIsometry hf hf0 x‖ ≤ √(6 * ε * ‖x‖ + ε ^ 2) := by
  have hε : 0 ≤ ε := hf.nonneg
  rcases eq_or_lt_of_le (norm_nonneg x) with hx0 | hx_pos
  · have hux : hyersUlamLimitLinearIsometry hf hf0 x = 0 := by
      rw [← norm_eq_zero, LinearIsometry.norm_map, ← hx0]
    rw [hux, sub_zero, ← hx0, mul_zero, zero_add, Real.sqrt_sq hε]
    have h0 := (abs_sub_le_iff.mp ((Metric.isRoughIsometricEmbedding_iff_norm.mp hf).2 x 0)).1
    rwa [hf0, sub_zero, sub_zero, ← hx0, sub_zero] at h0
  · refine Real.le_sqrt_of_sq_le ?_
    have hpow_top : Tendsto (fun m : ℕ ↦ (2 : ℝ) ^ m) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt one_lt_two
    have hlhs :
        Tendsto (fun m : ℕ ↦ ‖f x - ((2 : ℝ) ^ m)⁻¹ • f ((2 : ℝ) ^ m • x)‖ ^ 2) atTop
          (𝓝 (‖f x - hyersUlamLimitLinearIsometry hf hf0 x‖ ^ 2)) := by
      rw [hyersUlamLimitLinearIsometry_apply]
      exact ((tendsto_const_nhds.sub (tendsto_hyersUlamLimit hf hf0 x)).norm).pow 2
    have hrhs :
        Tendsto (fun m : ℕ ↦
            6 * ε * ‖x‖ * (1 - ((2 : ℝ) ^ m)⁻¹) +
              ε ^ 2 * (1 - ((2 : ℝ) ^ m)⁻¹ + (((2 : ℝ) ^ m)⁻¹) ^ 2))
          atTop (𝓝 (6 * ε * ‖x‖ + ε ^ 2)) := by
      have h1 : Tendsto (fun m : ℕ ↦ 1 - ((2 : ℝ) ^ m)⁻¹) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub tendsto_inv_pow_two
      simpa using (h1.const_mul (6 * ε * ‖x‖)).add
        ((h1.add (tendsto_inv_pow_two.pow 2)).const_mul (ε ^ 2))
    refine le_of_tendsto_of_tendsto hlhs hrhs ?_
    filter_upwards [(hpow_top.atTop_mul_const hx_pos).eventually_ge_atTop ε] with m hm
    exact dyadic_step_sq_le hf hf0 (by linarith)

/-- Along every ray, the relative error $t^{-1} \|f(t x) - U(t x)\|$ tends to $0$ as
$t \to +\infty$. -/
theorem tendsto_div_norm_sub_hyersUlamLimitLinearIsometry {ε : ℝ} {f : E → K}
    (hf : Metric.IsRoughIsometricEmbedding ε f) (hf0 : f 0 = 0) (x : E) :
    Tendsto (fun t : ℝ ↦ ‖f (t • x) - hyersUlamLimitLinearIsometry hf hf0 (t • x)‖ / t)
      atTop (𝓝 0) := by
  have hε : 0 ≤ ε := hf.nonneg
  have hupper : Tendsto (fun t : ℝ ↦ √(6 * ε * ‖x‖ * t⁻¹ + ε ^ 2 * (t⁻¹) ^ 2)) atTop (𝓝 0) := by
    have hinner : Tendsto (fun t : ℝ ↦ 6 * ε * ‖x‖ * t⁻¹ + ε ^ 2 * (t⁻¹) ^ 2) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero.const_mul (6 * ε * ‖x‖)).add
        ((tendsto_inv_atTop_zero.pow 2).const_mul (ε ^ 2))
    simpa only [Function.comp_def, Real.sqrt_zero] using
      Real.continuous_sqrt.continuousAt.tendsto.comp hinner
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    exact div_nonneg (norm_nonneg _) ht.le
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have hbound := norm_sub_hyersUlamLimitLinearIsometry_le hf hf0 (t • x)
    rw [norm_smul, Real.norm_of_nonneg ht.le] at hbound
    calc
      ‖f (t • x) - hyersUlamLimitLinearIsometry hf hf0 (t • x)‖ / t
          ≤ √(6 * ε * (t * ‖x‖) + ε ^ 2) / t := div_le_div_of_nonneg_right hbound ht.le
      _ = √(6 * ε * (t * ‖x‖) + ε ^ 2) / √(t ^ 2) := by rw [Real.sqrt_sq ht.le]
      _ = √((6 * ε * (t * ‖x‖) + ε ^ 2) / t ^ 2) :=
        (Real.sqrt_div (by positivity) (t ^ 2)).symm
      _ = √(6 * ε * ‖x‖ * t⁻¹ + ε ^ 2 * (t⁻¹) ^ 2) := by
        congr 1
        have hne : t ≠ 0 := ht.ne'
        field_simp

/-- Dyadic specialization: $2^{-n} \|f(2^n x) - U(2^n x)\| \to 0$ as $n \to \infty$. -/
theorem tendsto_inv_pow_two_mul_norm_sub_hyersUlamLimitLinearIsometry {ε : ℝ} {f : E → K}
    (hf : Metric.IsRoughIsometricEmbedding ε f) (hf0 : f 0 = 0) (x : E) :
    Tendsto
      (fun n : ℕ ↦
        ((2 : ℝ) ^ n)⁻¹ * ‖f ((2 : ℝ) ^ n • x) -
          hyersUlamLimitLinearIsometry hf hf0 ((2 : ℝ) ^ n • x)‖)
      atTop (𝓝 0) := by
  have h := (tendsto_div_norm_sub_hyersUlamLimitLinearIsometry hf hf0 x).comp
    (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  simpa only [Function.comp_def, div_eq_inv_mul] using h

/-- Dyadic-asymptotic uniqueness of `hyersUlamLimitLinearIsometry` among all real linear maps
$W : E \to K$. -/
theorem linearMap_eq_hyersUlamLimitLinearIsometry_of_tendsto_dyadic {ε : ℝ} {f : E → K}
    (hf : Metric.IsRoughIsometricEmbedding ε f) (hf0 : f 0 = 0) {W : E →ₗ[ℝ] K}
    (hW : ∀ x : E,
      Tendsto (fun n : ℕ ↦ ((2 : ℝ) ^ n)⁻¹ * ‖f ((2 : ℝ) ^ n • x) - W ((2 : ℝ) ^ n • x)‖)
        atTop (𝓝 0)) :
    W = (hyersUlamLimitLinearIsometry hf hf0).toLinearMap := by
  ext x
  have hWx : Tendsto (fun n : ℕ ↦ ((2 : ℝ) ^ n)⁻¹ • f ((2 : ℝ) ^ n • x)) atTop (𝓝 (W x)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine (hW x).congr fun n ↦ ?_
    have hlin : W x = ((2 : ℝ) ^ n)⁻¹ • W ((2 : ℝ) ^ n • x) := by
      rw [map_smul, inv_smul_smul₀ (by positivity)]
    conv_rhs => rw [hlin, ← smul_sub, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr (by positivity))]
  exact tendsto_nhds_unique hWx (tendsto_hyersUlamLimit hf hf0 x)

/-- Dyadic-asymptotic uniqueness of `hyersUlamLimitLinearIsometry` among real linear isometries. -/
theorem eq_hyersUlamLimitLinearIsometry_of_tendsto_dyadic {ε : ℝ} {f : E → K}
    (hf : Metric.IsRoughIsometricEmbedding ε f) (hf0 : f 0 = 0) {W : E →ₗᵢ[ℝ] K}
    (hW : ∀ x : E,
      Tendsto (fun n : ℕ ↦ ((2 : ℝ) ^ n)⁻¹ * ‖f ((2 : ℝ) ^ n • x) - W ((2 : ℝ) ^ n • x)‖)
        atTop (𝓝 0)) :
    W = hyersUlamLimitLinearIsometry hf hf0 :=
  LinearIsometry.toLinearMap_injective
    (linearMap_eq_hyersUlamLimitLinearIsometry_of_tendsto_dyadic hf hf0 hW)

/-- Continuous-ray asymptotic uniqueness of `hyersUlamLimitLinearIsometry` among real linear maps
$W : E \to K$ satisfying $t^{-1} \|f(t x) - W(t x)\| \to 0$ as $t \to +\infty$. -/
theorem linearMap_eq_hyersUlamLimitLinearIsometry_of_tendsto_atTop {ε : ℝ} {f : E → K}
    (hf : Metric.IsRoughIsometricEmbedding ε f) (hf0 : f 0 = 0) {W : E →ₗ[ℝ] K}
    (hW : ∀ x : E, Tendsto (fun t : ℝ ↦ ‖f (t • x) - W (t • x)‖ / t) atTop (𝓝 0)) :
    W = (hyersUlamLimitLinearIsometry hf hf0).toLinearMap := by
  refine linearMap_eq_hyersUlamLimitLinearIsometry_of_tendsto_dyadic hf hf0 fun x ↦ ?_
  have h := (hW x).comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  simpa only [Function.comp_def, div_eq_inv_mul] using h

/-! ### Directional Inner-Product Bound -/

/-- Along any unit vector $e \in E$ ($\|e\| = 1$), the inner product of $f(x)$ with $U e$ agrees
with $\langle x, e \rangle$ within $2\varepsilon$. -/
theorem abs_inner_hyersUlamLimitLinearIsometry_sub_le {ε : ℝ} {f : E → K}
    (hf : Metric.IsRoughIsometricEmbedding ε f) (hf0 : f 0 = 0) (x : E) {e : E}
    (he : ‖e‖ = 1) :
    |⟪f x, hyersUlamLimitLinearIsometry hf hf0 e⟫_ℝ - ⟪x, e⟫_ℝ| ≤ 2 * ε := by
  have hf_norm := (Metric.isRoughIsometricEmbedding_iff_norm.mp hf).2
  set c : ℕ → ℝ := fun n ↦ (2 : ℝ) ^ n
  have hc_pos : ∀ n, 0 < c n := fun n ↦ by dsimp only [c]; positivity
  have hc_ne : ∀ n, c n ≠ 0 := fun n ↦ (hc_pos n).ne'
  set α : ℕ → ℝ := fun n ↦ ‖f x‖ ^ 2 / (2 * c n)
  set β : ℕ → ℝ := fun n ↦ (‖f (c n • e)‖ + ‖f (c n • e) - f x‖) / (2 * c n)
  set γ : ℕ → ℝ := fun n ↦ ‖f (c n • e)‖ - ‖f (c n • e) - f x‖
  set δ : ℕ → ℝ := fun n ↦ c n - ‖c n • e - x‖
  have hexp : ∀ n, ⟪f x, (c n)⁻¹ • f (c n • e)⟫_ℝ = α n + β n * γ n := fun n ↦ by
    rw [real_inner_smul_right,
      real_inner_eq_norm_mul_self_add_norm_mul_self_sub_norm_sub_mul_self_div_two,
      norm_sub_rev (f x) (f (c n • e))]
    dsimp only [α, β, γ]
    have hne := hc_ne n
    field_simp
    ring
  have hβ_nonneg : ∀ n, 0 ≤ β n := fun n ↦
    div_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)) (by positivity [hc_pos n])
  have hcne_norm : ∀ n, ‖c n • e‖ = c n := fun n ↦ by
    rw [norm_smul, Real.norm_of_nonneg (hc_pos n).le, he, mul_one]
  have hγδ : ∀ n, |γ n - δ n| ≤ 2 * ε := fun n ↦ by
    have h1 : |‖f (c n • e)‖ - c n| ≤ ε := by
      simpa only [hf0, sub_zero, hcne_norm n] using hf_norm (c n • e) 0
    have h2 : |‖f (c n • e) - f x‖ - ‖c n • e - x‖| ≤ ε := hf_norm (c n • e) x
    have hrew : γ n - δ n =
        (‖f (c n • e)‖ - c n) - (‖f (c n • e) - f x‖ - ‖c n • e - x‖) := by
      dsimp only [γ, δ]; ring
    rw [hrew]
    linarith [abs_sub (‖f (c n • e)‖ - c n) (‖f (c n • e) - f x‖ - ‖c n • e - x‖)]
  have hα_lim : Tendsto α atTop (𝓝 0) := by
    have hrew : α = fun n ↦ (‖f x‖ ^ 2 / 2) * ((2 : ℝ) ^ n)⁻¹ := by
      ext n; dsimp only [α, c]; ring
    rw [hrew]
    simpa only [mul_zero] using tendsto_inv_pow_two.const_mul (‖f x‖ ^ 2 / 2)
  have hdom_ratio : Tendsto (fun n ↦ (c n)⁻¹ * ‖c n • e - x‖) atTop (𝓝 1) :=
    tendsto_of_abs_sub_le_inv_pow_two_mul (B := ‖x‖) fun n ↦ by
      rw [abs_inv_mul_sub_eq (hc_pos n), mul_one]
      have h := abs_norm_sub_norm_le (c n • e - x) (c n • e)
      rw [hcne_norm n, sub_sub_cancel_left, norm_neg] at h
      exact mul_le_mul_of_nonneg_left h (inv_nonneg.mpr (hc_pos n).le)
  have hf1_ratio : Tendsto (fun n ↦ (c n)⁻¹ * ‖f (c n • e)‖) atTop (𝓝 1) :=
    tendsto_of_abs_sub_le_inv_pow_two_mul (B := ε) fun n ↦ by
      rw [abs_inv_mul_sub_eq (hc_pos n), mul_one]
      have h1 : |‖f (c n • e)‖ - c n| ≤ ε := by
        simpa only [hf0, sub_zero, hcne_norm n] using hf_norm (c n • e) 0
      exact mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (hc_pos n).le)
  have hf2_diff :
      Tendsto (fun n ↦ (c n)⁻¹ * ‖f (c n • e) - f x‖ - (c n)⁻¹ * ‖c n • e - x‖)
        atTop (𝓝 0) :=
    tendsto_of_abs_sub_le_inv_pow_two_mul (B := ε) fun n ↦ by
      rw [sub_zero, ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr (hc_pos n))]
      exact mul_le_mul_of_nonneg_left (hf_norm (c n • e) x) (inv_nonneg.mpr (hc_pos n).le)
  have hf2_ratio : Tendsto (fun n ↦ (c n)⁻¹ * ‖f (c n • e) - f x‖) atTop (𝓝 1) := by
    simpa only [sub_add_cancel, zero_add] using hf2_diff.add hdom_ratio
  have hβ_lim : Tendsto β atTop (𝓝 1) := by
    have hrew : β = fun n ↦ ((c n)⁻¹ * ‖f (c n • e)‖ + (c n)⁻¹ * ‖f (c n • e) - f x‖) / 2 := by
      ext n; dsimp only [β]; ring
    rw [hrew]
    have h := (hf1_ratio.add hf2_ratio).div_const 2
    norm_num at h
    exact h
  have hδ_lim : Tendsto δ atTop (𝓝 ⟪x, e⟫_ℝ) := by
    have hδ_fun : δ = fun n ↦
        (2 * ⟪x, e⟫_ℝ - (c n)⁻¹ * ‖x‖ ^ 2) / (1 + (c n)⁻¹ * ‖c n • e - x‖) := by
      ext n
      have hpos_sum : 0 < c n + ‖c n • e - x‖ :=
        add_pos_of_pos_of_nonneg (hc_pos n) (norm_nonneg _)
      have hexpand : ‖c n • e - x‖ ^ 2 = (c n) ^ 2 - 2 * c n * ⟪x, e⟫_ℝ + ‖x‖ ^ 2 := by
        rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg (hc_pos n).le, he, mul_one,
          real_inner_smul_left, real_inner_comm e x]
        ring
      have h1 : δ n = (2 * c n * ⟪x, e⟫_ℝ - ‖x‖ ^ 2) / (c n + ‖c n • e - x‖) := by
        dsimp only [δ]
        rw [eq_div_iff hpos_sum.ne']
        nlinarith [hexpand]
      rw [h1]
      have hne := hc_ne n
      have hsum_ne : 1 + (c n)⁻¹ * ‖c n • e - x‖ ≠ 0 := by
        have hpos' : 0 < 1 + (c n)⁻¹ * ‖c n • e - x‖ := by positivity [hc_pos n]
        exact hpos'.ne'
      field_simp [hne, hsum_ne]
    rw [hδ_fun]
    have hnum : Tendsto (fun n ↦ 2 * ⟪x, e⟫_ℝ - (c n)⁻¹ * ‖x‖ ^ 2) atTop (𝓝 (2 * ⟪x, e⟫_ℝ)) := by
      simpa using tendsto_const_nhds.sub (tendsto_inv_pow_two.mul_const (‖x‖ ^ 2))
    have hden : Tendsto (fun n ↦ 1 + (c n)⁻¹ * ‖c n • e - x‖) atTop (𝓝 2) := by
      have h := (tendsto_const_nhds (x := (1 : ℝ))).add hdom_ratio
      norm_num at h
      exact h
    have hdiv := hnum.div hden (by norm_num)
    simpa [Pi.div_def] using hdiv
  have hinner_lim :
      Tendsto (fun n ↦ ⟪f x, (c n)⁻¹ • f (c n • e)⟫_ℝ) atTop
        (𝓝 ⟪f x, hyersUlamLimitLinearIsometry hf hf0 e⟫_ℝ) := by
    rw [hyersUlamLimitLinearIsometry_apply]
    exact Filter.Tendsto.inner tendsto_const_nhds (tendsto_hyersUlamLimit hf hf0 e)
  have hlo_lim : Tendsto (fun n ↦ α n + β n * (δ n - 2 * ε)) atTop (𝓝 (⟪x, e⟫_ℝ - 2 * ε)) := by
    simpa using hα_lim.add (hβ_lim.mul (hδ_lim.sub tendsto_const_nhds))
  have hhi_lim : Tendsto (fun n ↦ α n + β n * (δ n + 2 * ε)) atTop (𝓝 (⟪x, e⟫_ℝ + 2 * ε)) := by
    simpa using hα_lim.add (hβ_lim.mul (hδ_lim.add tendsto_const_nhds))
  have hlo : ⟪x, e⟫_ℝ - 2 * ε ≤ ⟪f x, hyersUlamLimitLinearIsometry hf hf0 e⟫_ℝ := by
    refine le_of_tendsto_of_tendsto hlo_lim hinner_lim (Eventually.of_forall fun n ↦ ?_)
    dsimp only
    rw [hexp n]
    have hγ_lo : δ n - 2 * ε ≤ γ n := by linarith [(abs_sub_le_iff.mp (hγδ n)).2]
    linarith [mul_le_mul_of_nonneg_left hγ_lo (hβ_nonneg n)]
  have hhi : ⟪f x, hyersUlamLimitLinearIsometry hf hf0 e⟫_ℝ ≤ ⟪x, e⟫_ℝ + 2 * ε := by
    refine le_of_tendsto_of_tendsto hinner_lim hhi_lim (Eventually.of_forall fun n ↦ ?_)
    dsimp only
    rw [hexp n]
    have hγ_hi : γ n ≤ δ n + 2 * ε := by linarith [(abs_sub_le_iff.mp (hγδ n)).1]
    linarith [mul_le_mul_of_nonneg_left hγ_hi (hβ_nonneg n)]
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

end DyadicLinearIsometry

/-! ### Šemrl–Väisälä Left Approximation and Omladič–Šemrl Surjective Stability -/

section LeftApproxAndSurjective

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]

private lemma adjoint_hyersUlamLimitLinearIsometry_left_approx {ε : ℝ} {f : H → K}
    (hf : Metric.IsRoughIsometricEmbedding ε f) (hf0 : f 0 = 0) :
    let U := hyersUlamLimitLinearIsometry hf hf0
    let T : K →L[ℝ] H := ContinuousLinearMap.adjoint U.toContinuousLinearMap
    (∀ z : H, T (U z) = z) ∧ ∀ x : H, ‖T (f x) - x‖ ≤ 2 * ε := by
  set U := hyersUlamLimitLinearIsometry hf hf0
  set T : K →L[ℝ] H := ContinuousLinearMap.adjoint U.toContinuousLinearMap
  refine ⟨fun z ↦ ?_, fun x ↦ ?_⟩
  · apply ext_inner_right ℝ
    intro w
    rw [ContinuousLinearMap.adjoint_inner_left, LinearIsometry.coe_toContinuousLinearMap,
      U.inner_map_map]
  · set d : H := T (f x) - x
    rcases eq_or_ne d 0 with hd | hd
    · rw [hd, norm_zero]
      linarith [hf.nonneg]
    · have hd_pos : 0 < ‖d‖ := norm_pos_iff.mpr hd
      set e : H := ‖d‖⁻¹ • d
      have he : ‖e‖ = 1 := by
        dsimp only [e]
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hd_pos.le),
          inv_mul_cancel₀ hd_pos.ne']
      have hcalc : ‖d‖ = ⟪f x, U e⟫_ℝ - ⟪x, e⟫_ℝ := by
        calc
          ‖d‖ = ⟪d, e⟫_ℝ := by
            dsimp only [e]
            rw [real_inner_smul_right, real_inner_self_eq_norm_sq, sq,
              inv_mul_cancel_left₀ hd_pos.ne']
          _ = ⟪T (f x), e⟫_ℝ - ⟪x, e⟫_ℝ := inner_sub_left (T (f x)) x e
          _ = ⟪f x, U e⟫_ℝ - ⟪x, e⟫_ℝ := by
            rw [ContinuousLinearMap.adjoint_inner_left, LinearIsometry.coe_toContinuousLinearMap]
      rw [hcalc]
      exact le_of_abs_le (abs_inner_hyersUlamLimitLinearIsometry_sub_le hf hf0 x he)

/-- Uniform $2\varepsilon$ left-inverse approximation by a linear contraction
$T \in \mathcal{B}(K, H)$ for any origin-preserving $\varepsilon$-rough isometric embedding
between complete real Hilbert spaces. -/
theorem exists_contractive_left_approx {ε : ℝ} {f : H → K}
    (hf : Metric.IsRoughIsometricEmbedding ε f) (hf0 : f 0 = 0) :
    ∃ T : K →L[ℝ] H, ‖T‖ ≤ 1 ∧
      (∀ z : H, T (hyersUlamLimitLinearIsometry hf hf0 z) = z) ∧
      ∀ x : H, ‖T (f x) - x‖ ≤ 2 * ε := by
  set U := hyersUlamLimitLinearIsometry hf hf0
  obtain ⟨hTU, hTf⟩ := adjoint_hyersUlamLimitLinearIsometry_left_approx hf hf0
  refine ⟨ContinuousLinearMap.adjoint U.toContinuousLinearMap, ?_, hTU, hTf⟩
  rw [ContinuousLinearMap.adjoint.norm_map]
  exact U.norm_toContinuousLinearMap_le

/-- Šemrl–Väisälä left-approximation theorem on real Hilbert spaces: when $H$ is nontrivial, there
exists a bounded linear operator $T \in \mathcal{B}(K, H)$ with $\|T\| = 1$ satisfying
$T(U z) = z$ for all $z \in H$ and $\|T(f(x)) - x\| \le 2\varepsilon$ for all $x \in H$. -/
theorem exists_norm_one_left_approx [Nontrivial H] {ε : ℝ} {f : H → K}
    (hf : Metric.IsRoughIsometricEmbedding ε f) (hf0 : f 0 = 0) :
    ∃ T : K →L[ℝ] H, ‖T‖ = 1 ∧
      (∀ z : H, T (hyersUlamLimitLinearIsometry hf hf0 z) = z) ∧
      ∀ x : H, ‖T (f x) - x‖ ≤ 2 * ε := by
  set U := hyersUlamLimitLinearIsometry hf hf0
  obtain ⟨hTU, hTf⟩ := adjoint_hyersUlamLimitLinearIsometry_left_approx hf hf0
  refine ⟨ContinuousLinearMap.adjoint U.toContinuousLinearMap, ?_, hTU, hTf⟩
  rw [ContinuousLinearMap.adjoint.norm_map]
  exact U.norm_toContinuousLinearMap

/-- Surjectivity of $f : H \to K$ forces surjectivity of its Hyers–Ulam dyadic limit linear
isometry $U : H \to K$. -/
theorem surjective_hyersUlamLimitLinearIsometry_of_surjective {ε : ℝ} {f : H → K}
    (hf : Metric.IsRoughIsometricEmbedding ε f) (hf0 : f 0 = 0) (hsurj : Surjective f) :
    Surjective (hyersUlamLimitLinearIsometry hf hf0) := by
  set U := hyersUlamLimitLinearIsometry hf hf0
  set M := LinearMap.range U.toLinearMap
  rcases eq_or_lt_of_le hf.nonneg with hε0 | hε_pos
  · intro y
    obtain ⟨x, rfl⟩ := hsurj y
    refine ⟨x, ?_⟩
    have h0 := norm_sub_hyersUlamLimitLinearIsometry_le hf hf0 x
    have hrhs0 : √(6 * ε * ‖x‖ + ε ^ 2) = 0 := by rw [← hε0]; simp
    rw [hrhs0] at h0
    exact (sub_eq_zero.mp (norm_le_zero_iff.mp h0)).symm
  · intro y
    suffices horth_zero : y - M.starProjection y = 0 by
      obtain ⟨x, hx⟩ : M.starProjection y ∈ M := M.starProjection_apply_mem y
      exact ⟨x, hx.trans (sub_eq_zero.mp horth_zero).symm⟩
    by_contra hw_ne
    set w : K := y - M.starProjection y
    have hw_mem : w ∈ Mᗮ := M.sub_starProjection_mem_orthogonal y
    have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
    set u : K := ‖w‖⁻¹ • w
    have hu_mem : u ∈ Mᗮ := Submodule.smul_mem _ _ hw_mem
    have hu_norm : ‖u‖ = 1 := by
      dsimp only [u]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hw_pos.le), inv_mul_cancel₀ hw_pos.ne']
    obtain ⟨x, hx⟩ := hsurj ((8 * ε) • u)
    have hfx_norm : ‖f x‖ = 8 * ε := by
      rw [hx, norm_smul, Real.norm_of_nonneg (by positivity), hu_norm, mul_one]
    have hx_le : ‖x‖ ≤ 9 * ε := by
      have h0 := (abs_sub_le_iff.mp ((Metric.isRoughIsometricEmbedding_iff_norm.mp hf).2 x 0)).2
      rw [hf0, sub_zero, sub_zero, hfx_norm] at h0; linarith
    have horth_fx_ux : ⟪f x, U x⟫_ℝ = 0 := by
      have hfx_mem : f x ∈ Mᗮ := hx ▸ Submodule.smul_mem _ _ hu_mem
      exact (Submodule.mem_orthogonal' M (f x)).mp hfx_mem (U x) ⟨x, rfl⟩
    have hpyth : (8 * ε) ^ 2 ≤ ‖f x - U x‖ ^ 2 := by
      rw [norm_sub_sq_real, horth_fx_ux, mul_zero, sub_zero, hfx_norm]
      linarith [sq_nonneg ‖U x‖]
    have hub : ‖f x - U x‖ ^ 2 ≤ 55 * ε ^ 2 := by
      have h2 := pow_le_pow_left₀ (norm_nonneg _)
        (norm_sub_hyersUlamLimitLinearIsometry_le hf hf0 x) 2
      rw [Real.sq_sqrt (by positivity)] at h2
      nlinarith
    nlinarith [sq_pos_of_pos hε_pos]

/-- Omladič–Šemrl surjective Hyers–Ulam limit bundled as a bijective linear isometric equivalence
`H ≃ₗᵢ[ℝ] K` (in particular `H ≃ₗᵢ[ℝ] H` when `K = H`). -/
noncomputable def hyersUlamLimitLinearIsometryEquiv {ε : ℝ} {f : H → K}
    (hf : Metric.IsRoughIsometricEmbedding ε f) (hf0 : f 0 = 0) (hsurj : Surjective f) :
    H ≃ₗᵢ[ℝ] K :=
  LinearIsometryEquiv.ofSurjective (hyersUlamLimitLinearIsometry hf hf0)
    (surjective_hyersUlamLimitLinearIsometry_of_surjective hf hf0 hsurj)

/-- Definitional unfolding of `InnerProductSpace.hyersUlamLimitLinearIsometryEquiv`. -/
theorem hyersUlamLimitLinearIsometryEquiv_def {ε : ℝ} {f : H → K}
    (hf : Metric.IsRoughIsometricEmbedding ε f) (hf0 : f 0 = 0) (hsurj : Surjective f) :
    hyersUlamLimitLinearIsometryEquiv hf hf0 hsurj =
      LinearIsometryEquiv.ofSurjective (hyersUlamLimitLinearIsometry hf hf0)
        (surjective_hyersUlamLimitLinearIsometry_of_surjective hf hf0 hsurj) := by
  rfl

@[simp, grind =]
theorem hyersUlamLimitLinearIsometryEquiv_apply {ε : ℝ} {f : H → K}
    (hf : Metric.IsRoughIsometricEmbedding ε f) (hf0 : f 0 = 0) (hsurj : Surjective f) (x : H) :
    hyersUlamLimitLinearIsometryEquiv hf hf0 hsurj x = hyersUlamLimit f x := by
  rfl

/-- Omladič–Šemrl sharp uniform stability theorem: for every surjective origin-preserving
$\varepsilon$-rough isometric embedding $f : H \to K$ between complete real Hilbert spaces,
$\|f(x) - U x\| \le 2\varepsilon$ for all $x \in H$. -/
theorem norm_sub_hyersUlamLimitLinearIsometryEquiv_le {ε : ℝ} {f : H → K}
    (hf : Metric.IsRoughIsometricEmbedding ε f) (hf0 : f 0 = 0) (hsurj : Surjective f) (x : H) :
    ‖f x - hyersUlamLimitLinearIsometryEquiv hf hf0 hsurj x‖ ≤ 2 * ε := by
  set U := hyersUlamLimitLinearIsometryEquiv hf hf0 hsurj
  set z : H := U.symm (f x) - x
  have hUz : U z = f x - U x := by
    dsimp only [z]
    rw [map_sub, U.apply_symm_apply]
  rcases eq_or_ne z 0 with hz | hz
  · rw [← hUz, hz, map_zero, norm_zero]
    linarith [hf.nonneg]
  · have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
    set e : H := ‖z‖⁻¹ • z
    have he : ‖e‖ = 1 := by
      dsimp only [e]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hz_pos.le),
        inv_mul_cancel₀ hz_pos.ne']
    have hUe : U e = hyersUlamLimitLinearIsometry hf hf0 e := rfl
    have hUx : U x = hyersUlamLimitLinearIsometry hf hf0 x := rfl
    have hcalc : ‖f x - U x‖ = ⟪f x, hyersUlamLimitLinearIsometry hf hf0 e⟫_ℝ - ⟪x, e⟫_ℝ := by
      calc
        ‖f x - U x‖ = ‖U z‖ := by rw [hUz]
        _ = ‖z‖ := U.norm_map z
        _ = ⟪z, e⟫_ℝ := by
          dsimp only [e]
          rw [real_inner_smul_right, real_inner_self_eq_norm_sq, sq,
            inv_mul_cancel_left₀ hz_pos.ne']
        _ = ⟪U z, U e⟫_ℝ := (U.inner_map_map z e).symm
        _ = ⟪f x - U x, U e⟫_ℝ := by rw [hUz]
        _ = ⟪f x, U e⟫_ℝ - ⟪U x, U e⟫_ℝ := inner_sub_left (f x) (U x) (U e)
        _ = ⟪f x, U e⟫_ℝ - ⟪x, e⟫_ℝ := by rw [U.inner_map_map]
    rw [hcalc]
    exact le_of_abs_le (abs_inner_hyersUlamLimitLinearIsometry_sub_le hf hf0 x he)

/-- Classical Hyers–Ulam $10\varepsilon$ corollary of the sharp $2\varepsilon$ Omladič–Šemrl
bound. -/
theorem norm_sub_hyersUlamLimitLinearIsometryEquiv_le_ten_mul {ε : ℝ} {f : H → K}
    (hf : Metric.IsRoughIsometricEmbedding ε f) (hf0 : f 0 = 0) (hsurj : Surjective f) (x : H) :
    ‖f x - hyersUlamLimitLinearIsometryEquiv hf hf0 hsurj x‖ ≤ 10 * ε :=
  (norm_sub_hyersUlamLimitLinearIsometryEquiv_le hf hf0 hsurj x).trans (by linarith [hf.nonneg])

/-- Existential Omladič–Šemrl theorem: every surjective origin-preserving $\varepsilon$-rough
isometric embedding between complete real Hilbert spaces lies within uniform distance
$2\varepsilon$ of a linear isometric equivalence. -/
theorem exists_linearIsometryEquiv_approx_of_surjective {ε : ℝ} {f : H → K}
    (hf : Metric.IsRoughIsometricEmbedding ε f) (hf0 : f 0 = 0) (hsurj : Surjective f) :
    ∃ U : H ≃ₗᵢ[ℝ] K, ∀ x : H, ‖f x - U x‖ ≤ 2 * ε :=
  ⟨hyersUlamLimitLinearIsometryEquiv hf hf0 hsurj,
    norm_sub_hyersUlamLimitLinearIsometryEquiv_le hf hf0 hsurj⟩

end LeftApproxAndSurjective

/-! ### Sharpness and Edge-Case Witnesses -/

section Witnesses

/-- Omladič–Šemrl swap-shift witness $g_\varepsilon(t) = \sigma_{0, \varepsilon}(t) - \varepsilon$
on $\mathbb{R}$, demonstrating optimality of the uniform error constant $2\varepsilon$. -/
noncomputable def swapShiftApproxIsometry (ε t : ℝ) : ℝ :=
  Equiv.swap (0 : ℝ) ε t - ε

/-- Definitional unfolding of `InnerProductSpace.swapShiftApproxIsometry`. -/
theorem swapShiftApproxIsometry_def (ε t : ℝ) :
    swapShiftApproxIsometry ε t = Equiv.swap (0 : ℝ) ε t - ε := by
  rfl

@[simp, grind =]
theorem swapShiftApproxIsometry_zero (ε : ℝ) :
    swapShiftApproxIsometry ε 0 = 0 := by
  rw [swapShiftApproxIsometry_def, Equiv.swap_apply_left, sub_self]

@[simp, grind =]
theorem swapShiftApproxIsometry_self (ε : ℝ) :
    swapShiftApproxIsometry ε ε = -ε := by
  rw [swapShiftApproxIsometry_def, Equiv.swap_apply_right, zero_sub]

@[simp]
theorem swapShiftApproxIsometry_of_ne {ε t : ℝ} (ht0 : t ≠ 0) (htε : t ≠ ε) :
    swapShiftApproxIsometry ε t = t - ε := by
  rw [swapShiftApproxIsometry_def, Equiv.swap_apply_of_ne_of_ne ht0 htε]

/-- `swapShiftApproxIsometry ε` is a bijection of $\mathbb{R}$ for every
$\varepsilon \in \mathbb{R}$. -/
theorem bijective_swapShiftApproxIsometry (ε : ℝ) :
    Bijective (swapShiftApproxIsometry ε) :=
  (Equiv.subRight ε).bijective.comp (Equiv.swap (0 : ℝ) ε).bijective

/-- For every $\varepsilon \ge 0$, `swapShiftApproxIsometry ε` is an $\varepsilon$-rough isometric
embedding of $\mathbb{R}$ into itself. -/
theorem isRoughIsometricEmbedding_swapShiftApproxIsometry {ε : ℝ} (hε : 0 ≤ ε) :
    Metric.IsRoughIsometricEmbedding ε (swapShiftApproxIsometry ε) := by
  have hfun : swapShiftApproxIsometry ε = fun t ↦ Equiv.swap (0 : ℝ) ε t - ε := rfl
  rw [hfun, Metric.isRoughIsometricEmbedding_sub_const_iff,
    Metric.isRoughIsometricEmbedding_iff_norm]
  refine ⟨hε, fun s t ↦ ?_⟩
  set σ := Equiv.swap (0 : ℝ) ε
  have hdisp : ∀ z : ℝ, |σ z - z| ≤ ε := fun z ↦ by
    by_cases hz0 : z = 0
    · subst hz0; simp only [σ, Equiv.swap_apply_left, sub_zero, abs_of_nonneg hε, le_rfl]
    · by_cases hzε : z = ε
      · subst hzε
        simp only [σ, Equiv.swap_apply_right, zero_sub, abs_neg, abs_of_nonneg hε, le_rfl]
      · simp only [σ, Equiv.swap_apply_of_ne_of_ne hz0 hzε, sub_self, abs_zero, hε]
  simp only [Real.norm_eq_abs]
  by_cases hs : s = 0 ∨ s = ε <;> by_cases ht : t = 0 ∨ t = ε
  · rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
    · simp [hε]
    · simp [σ, hε]
    · simp [σ, hε]
    · simp [hε]
  · push Not at ht
    rw [Equiv.swap_apply_of_ne_of_ne ht.1 ht.2]
    have htri : |(|σ s - t| - |s - t|)| ≤ |(σ s - t) - (s - t)| :=
      abs_abs_sub_abs_le_abs_sub _ _
    have hsub : (σ s - t) - (s - t) = σ s - s := by ring
    rw [hsub] at htri
    exact htri.trans (hdisp s)
  · push Not at hs
    rw [Equiv.swap_apply_of_ne_of_ne hs.1 hs.2]
    have htri : |(|s - σ t| - |s - t|)| ≤ |(s - σ t) - (s - t)| :=
      abs_abs_sub_abs_le_abs_sub _ _
    have hsub : (s - σ t) - (s - t) = -(σ t - t) := by ring
    rw [hsub, abs_neg] at htri
    exact htri.trans (hdisp t)
  · push Not at hs ht
    rw [Equiv.swap_apply_of_ne_of_ne hs.1 hs.2, Equiv.swap_apply_of_ne_of_ne ht.1 ht.2,
      sub_self, abs_zero]
    exact hε

/-- For every $\varepsilon \ge 0$, the Hyers–Ulam dyadic limit linear isometry of
`swapShiftApproxIsometry ε` is the identity `LinearIsometry.id`. -/
theorem hyersUlamLimitLinearIsometry_swapShiftApproxIsometry {ε : ℝ} (hε : 0 ≤ ε) :
    hyersUlamLimitLinearIsometry
        (isRoughIsometricEmbedding_swapShiftApproxIsometry hε)
        (swapShiftApproxIsometry_zero ε) =
      LinearIsometry.id := by
  symm
  refine eq_hyersUlamLimitLinearIsometry_of_tendsto_dyadic
    (isRoughIsometricEmbedding_swapShiftApproxIsometry hε) (swapShiftApproxIsometry_zero ε)
    fun x ↦ ?_
  have hdisp_two : ∀ z : ℝ, ‖swapShiftApproxIsometry ε z - z‖ ≤ 2 * ε := fun z ↦ by
    rw [swapShiftApproxIsometry_def, Real.norm_eq_abs]
    rcases eq_or_ne z 0 with rfl | hz0
    · simp [hε]
    · by_cases hzε : z = ε
      · rw [hzε, Equiv.swap_apply_right, zero_sub, show -ε - ε = -(2 * ε) by ring, abs_neg,
          abs_of_nonneg (by positivity)]
      · rw [Equiv.swap_apply_of_ne_of_ne hz0 hzε, sub_sub_cancel_left, abs_neg,
          abs_of_nonneg hε]
        linarith
  refine tendsto_of_abs_sub_le_inv_pow_two_mul (B := 2 * ε) fun n ↦ ?_
  rw [sub_zero, abs_of_nonneg (by positivity), LinearIsometry.id_apply]
  exact mul_le_mul_of_nonneg_left (hdisp_two ((2 : ℝ) ^ n • x)) (inv_nonneg.mpr (by positivity))

/-- Sharpness of $2\varepsilon$: for every $\varepsilon > 0$, `swapShiftApproxIsometry ε` attains
exact distance $2\varepsilon$ from its Hyers–Ulam limit linear isometry at $t = \varepsilon$. -/
theorem norm_swapShiftApproxIsometry_sub_eq_two_mul {ε : ℝ} (hε : 0 < ε) :
    ‖swapShiftApproxIsometry ε ε -
        hyersUlamLimitLinearIsometry
          (isRoughIsometricEmbedding_swapShiftApproxIsometry hε.le)
          (swapShiftApproxIsometry_zero ε) ε‖ = 2 * ε := by
  rw [hyersUlamLimitLinearIsometry_swapShiftApproxIsometry hε.le, LinearIsometry.id_apply,
    swapShiftApproxIsometry_self, Real.norm_eq_abs, show -ε - ε = -(2 * ε) by ring, abs_neg,
    abs_of_pos (by positivity)]

/-- On a subsingleton real Hilbert space $H$, the zero map $0 : H \to K$ is an $\varepsilon$-rough
isometric embedding for every $\varepsilon \ge 0$. -/
theorem isRoughIsometricEmbedding_zero_of_subsingleton {H K : Type*}
    [NormedAddCommGroup H] [Subsingleton H] [SeminormedAddCommGroup K] {ε : ℝ} (hε : 0 ≤ ε) :
    Metric.IsRoughIsometricEmbedding ε (0 : H → K) := by
  rw [Metric.isRoughIsometricEmbedding_iff_norm]
  refine ⟨hε, fun x y ↦ ?_⟩
  rw [Subsingleton.elim x y, Pi.zero_apply, sub_self, sub_self, norm_zero, norm_zero,
    sub_self, abs_zero]
  exact hε

/-- Sharpness of `[Nontrivial H]` in `exists_norm_one_left_approx`: when `Subsingleton H`, every
continuous linear operator $T \in \mathcal{B}(K, H)$ satisfies $\|T\| = 0 \neq 1$, so no operator
with $\|T\| = 1$ exists. -/
theorem not_exists_norm_one_left_approx_of_subsingleton {H K : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [Subsingleton H]
    [NormedAddCommGroup K] [InnerProductSpace ℝ K] :
    (∀ T : K →L[ℝ] H, ‖T‖ = 0) ∧ ¬∃ T : K →L[ℝ] H, ‖T‖ = 1 := by
  refine ⟨fun T ↦ ?_, ?_⟩
  · rw [Subsingleton.elim T 0, norm_zero]
  · rintro ⟨T, hT⟩
    rw [Subsingleton.elim T 0, norm_zero] at hT
    exact zero_ne_one hT

end Witnesses

end InnerProductSpace
