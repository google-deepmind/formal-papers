module

public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Subspace Euclidean Balls, Average Inner Products, and $\ell^1$-Norm Bounds

Euclidean Hausdorff volumes, expected absolute inner products, average $\ell^1$-norm identities
and lower bounds, affine centroid symmetry, and planar sharpness witnesses for $k$-dimensional
Euclidean closed balls embedded in a finite-dimensional real inner product space or in
`EuclideanSpace ℝ (Fin N)`:

1. **Unit ball volume constant**: `EuclideanSpace.unitBallVolume` defines
   $V_n = \pi^{n/2} / \Gamma(n/2 + 1)$, evaluates $V_0 = 1$, $V_1 = 2$, $V_2 = \pi$, proves
   $V_n > 0$, and identifies the Lebesgue volume of closed balls in `EuclideanSpace ℝ (Fin n)`
   as $V_n R^n$.
2. **Isometric identification and Hausdorff volume of subspace balls**: any linear isometry
   $T \colon \mathbb{R}^k \simeq_{\mathrm{li}} W$ maps open and closed balls of radius $R$ onto
   $W \cap B(0, R)$ and $W \cap \overline{B}(0, R)$, yielding
   $\mu_{\mathrm{HE}}^k(W \cap \overline{B}(0, R)) =
   \mu_{\mathrm{HE}}^k(c + (W \cap \overline{B}(0, R))) = V_k R^k$.
3. **Expected absolute inner product and $\ell^1$-norm on Euclidean balls**: for $k \ge 1$,
   $R > 0$, and unit $u \in \mathbb{R}^k$, orthogonal Fubini slicing yields
   $\mathbb{E}_{\overline{B}^k(0, R)}[|\langle x, u \rangle|] = \frac{2 R V_{k-1}}{(k + 1) V_k}$
   and $\mathbb{E}_{\overline{B}^k(0, R)}[\|x\|_1] = \frac{2 k R V_{k-1}}{(k + 1) V_k}$.
4. **Embedded subspace-ball $\ell^1$-norm identity and lower bound**: orthogonal projection
   `W.starProjection` onto $W \le \mathbb{R}^N$ yields
   $\mathbb{E}_{W \cap \overline{B}(0, R)}[\|y\|_1] =
   \frac{2 R V_{k-1}}{(k + 1) V_k} \sum_n \|P_W e_n\|_2$,
   $\sum_n \|P_W e_n\|_2^2 = \dim W \le \sum_n \|P_W e_n\|_2$, and the embedded lower bound.
5. **Affine subspace-ball centroid and shifted $\ell^1$ bound**: antipodal symmetry gives
   $\mathbb{E}_{c + (W \cap \overline{B}(0, R))}[y_n - z_n] = c_n - z_n$ and
   $\|c - z\|_2 \le \|c - z\|_1 \le \mathbb{E}_{c + (W \cap \overline{B}(0, R))}[\|y - z\|_1]$.
6. **Planar sharpness witnesses**: in `EuclideanSpace ℝ (Fin 2)`, the axis $\mathbb{R} e_0$
   attains $\sum_n \|P e_n\|_2 = 1 = \dim$, while the diagonal $\mathbb{R}(e_0 + e_1)$ gives
   $\sum_n \|P e_n\|_2 = \sqrt{2} > 1 = \dim$.

## Main declarations

- `EuclideanSpace.unitBallVolume`, `EuclideanSpace.unitBallVolume_def`,
  `EuclideanSpace.unitBallVolume_zero`, `EuclideanSpace.unitBallVolume_one`,
  `EuclideanSpace.unitBallVolume_two`, `EuclideanSpace.unitBallVolume_pos`,
  `EuclideanSpace.volume_closedBall_eq_ofReal`, `EuclideanSpace.volume_closedBall_toReal_eq`
- `EuclideanSpace.image_closedBall_subspaceIsometry`, `EuclideanSpace.image_ball_subspaceIsometry`,
  `EuclideanSpace.euclideanHausdorffMeasure_subspace_inter_closedBall`,
  `EuclideanSpace.euclideanHausdorffMeasure_subspace_inter_closedBall_toReal`,
  `EuclideanSpace.euclideanHausdorffMeasure_vadd_subspace_inter_closedBall`,
  `EuclideanSpace.euclideanHausdorffMeasure_vadd_subspace_inter_closedBall_toReal`
- `EuclideanSpace.setAverage_abs_inner_closedBall`, `EuclideanSpace.setAverage_l1Norm_closedBall`
- `EuclideanSpace.setAverage_abs_inner_subspace_closedBall`,
  `EuclideanSpace.sum_norm_sq_starProjection_basisFun`,
  `EuclideanSpace.finrank_le_sum_norm_starProjection_basisFun`,
  `EuclideanSpace.setAverage_l1Norm_subspace_closedBall_eq`,
  `EuclideanSpace.le_setAverage_l1Norm_subspace_closedBall`
- `EuclideanSpace.setAverage_vadd_subspace_closedBall_coord_sub`,
  `EuclideanSpace.norm_sub_le_sum_abs_sub`,
  `EuclideanSpace.sum_abs_sub_le_setAverage_l1Norm_vadd_subspace_closedBall`,
  `EuclideanSpace.norm_sub_le_setAverage_l1Norm_vadd_subspace_closedBall`
- `EuclideanSpace.sum_norm_starProjection_basisFun_coordAxis_fin_two`,
  `EuclideanSpace.sum_norm_starProjection_basisFun_coordAxis_fin_two_eq_finrank`,
  `EuclideanSpace.sum_norm_starProjection_basisFun_diagLine_fin_two`,
  `EuclideanSpace.finrank_lt_sum_norm_starProjection_basisFun_diagLine_fin_two`

## References

* Oscar Leong, Yann Traonmilin, *A Recovery Theory for Diffusion Priors: Deterministic Analysis
  of the Implicit Prior Algorithm*, arXiv:2509.20511 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace EuclideanSpace

open MeasureTheory Metric Module Set
open scoped ENNReal Pointwise RealInnerProductSpace

section UnitBallVolume

/-- The $n$-dimensional Euclidean unit ball volume constant
$V_n = \pi^{n/2} / \Gamma(n/2 + 1)$. -/
noncomputable def unitBallVolume (n : ℕ) : ℝ :=
  Real.pi ^ ((n : ℝ) / 2) / Real.Gamma ((n : ℝ) / 2 + 1)

/-- Definitional unfolding lemma for `EuclideanSpace.unitBallVolume`. -/
theorem unitBallVolume_def (n : ℕ) :
    unitBallVolume n = Real.pi ^ ((n : ℝ) / 2) / Real.Gamma ((n : ℝ) / 2 + 1) := rfl

@[simp]
theorem unitBallVolume_zero : unitBallVolume 0 = 1 := by
  simp [unitBallVolume]

@[simp]
theorem unitBallVolume_one : unitBallVolume 1 = 2 := by
  rw [unitBallVolume, Nat.cast_one]
  have hGamma : Real.Gamma ((1 : ℝ) / 2 + 1) = (1 / 2 : ℝ) * Real.sqrt Real.pi := by
    rw [Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
  rw [hGamma, ← Real.sqrt_eq_rpow]
  have hpi : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
  field_simp [hpi]

@[simp]
theorem unitBallVolume_two : unitBallVolume 2 = Real.pi := by
  rw [unitBallVolume, Nat.cast_ofNat]
  have harg : (2 : ℝ) / 2 + 1 = 1 + 1 := by norm_num
  have hexp : (2 : ℝ) / 2 = 1 := by norm_num
  rw [harg, hexp, Real.Gamma_add_one one_ne_zero, Real.Gamma_one, Real.rpow_one, mul_one, div_one]

/-- The $n$-dimensional unit ball volume constant $V_n$ is strictly positive for all
$n \in \mathbb{N}$. -/
theorem unitBallVolume_pos (n : ℕ) : 0 < unitBallVolume n :=
  div_pos (Real.rpow_pos_of_pos Real.pi_pos _) (Real.Gamma_pos_of_pos (by positivity))

/-- The Lebesgue volume of the closed ball of radius $R \ge 0$ in `EuclideanSpace ℝ (Fin n)`
equals `ENNReal.ofReal (unitBallVolume n * R ^ n)`. -/
theorem volume_closedBall_eq_ofReal (n : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    volume (closedBall (0 : EuclideanSpace ℝ (Fin n)) R) =
      ENNReal.ofReal (unitBallVolume n * R ^ n) := by
  cases n with
  | zero =>
    have hball : closedBall (0 : EuclideanSpace ℝ (Fin 0)) R =
        parallelepiped ℝ (EuclideanSpace.basisFun (Fin 0) ℝ) := by
      ext x
      simp [Subsingleton.elim x 0, hR]
    rw [hball, (EuclideanSpace.basisFun (Fin 0) ℝ).volume_parallelepiped]
    simp
  | succ m =>
    rw [EuclideanSpace.volume_closedBall (Fin (m + 1)) 0 R, Fintype.card_fin]
    have hsqrt : Real.sqrt Real.pi ^ (m + 1) = Real.pi ^ (((m + 1 : ℕ) : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul Real.pi_pos.le]
      ring_nf
    rw [hsqrt, ← unitBallVolume_def (m + 1), ← ENNReal.ofReal_pow hR,
      ← ENNReal.ofReal_mul (pow_nonneg hR _), mul_comm]

/-- The real-valued Lebesgue volume of the closed ball of radius $R \ge 0$ in
`EuclideanSpace ℝ (Fin n)` equals `unitBallVolume n * R ^ n`. -/
theorem volume_closedBall_toReal_eq (n : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    (volume (closedBall (0 : EuclideanSpace ℝ (Fin n)) R)).toReal = unitBallVolume n * R ^ n := by
  rw [volume_closedBall_eq_ofReal n hR,
    ENNReal.toReal_ofReal (mul_nonneg (unitBallVolume_pos n).le (pow_nonneg hR n))]

end UnitBallVolume

section SubspaceBallVolume

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Any linear isometry equivalence `T : EuclideanSpace ℝ (Fin k) ≃ₗᵢ[ℝ] W` maps the closed ball
of radius `R` centered at `0` onto `W ∩ closedBall 0 R`. -/
theorem image_closedBall_subspaceIsometry {k : ℕ} (W : Submodule ℝ E)
    (T : EuclideanSpace ℝ (Fin k) ≃ₗᵢ[ℝ] W) (R : ℝ) :
    (W.subtype ∘ T) '' closedBall (0 : EuclideanSpace ℝ (Fin k)) R =
      (W : Set E) ∩ closedBall (0 : E) R := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨(T x).property, ?_⟩
    rw [mem_closedBall, dist_zero_right] at hx ⊢
    change ‖T x‖ ≤ R
    rwa [T.norm_map]
  · rintro ⟨hyW, hyB⟩
    refine ⟨T.symm ⟨y, hyW⟩, ?_, by simp⟩
    rw [mem_closedBall, dist_zero_right] at hyB ⊢
    simpa [T.symm.norm_map] using hyB

/-- Any linear isometry equivalence `T : EuclideanSpace ℝ (Fin k) ≃ₗᵢ[ℝ] W` maps the open ball
of radius `R` centered at `0` onto `W ∩ ball 0 R`. -/
theorem image_ball_subspaceIsometry {k : ℕ} (W : Submodule ℝ E)
    (T : EuclideanSpace ℝ (Fin k) ≃ₗᵢ[ℝ] W) (R : ℝ) :
    (W.subtype ∘ T) '' ball (0 : EuclideanSpace ℝ (Fin k)) R =
      (W : Set E) ∩ ball (0 : E) R := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨(T x).property, ?_⟩
    rw [mem_ball, dist_zero_right] at hx ⊢
    change ‖T x‖ < R
    rwa [T.norm_map]
  · rintro ⟨hyW, hyB⟩
    refine ⟨T.symm ⟨y, hyW⟩, ?_, by simp⟩
    rw [mem_ball, dist_zero_right] at hyB ⊢
    simpa [T.symm.norm_map] using hyB

variable [MeasurableSpace E] [BorelSpace E]

/-- The `k`-dimensional Euclidean Hausdorff measure of `W ∩ closedBall 0 R` for a `k`-dimensional
subspace `W` and radius `R ≥ 0` equals `ENNReal.ofReal (unitBallVolume k * R ^ k)`. -/
theorem euclideanHausdorffMeasure_subspace_inter_closedBall {k : ℕ} (W : Submodule ℝ E)
    [FiniteDimensional ℝ W] (hk : Module.finrank ℝ W = k) {R : ℝ} (hR : 0 ≤ R) :
    μHE[k] ((W : Set E) ∩ closedBall (0 : E) R) =
      ENNReal.ofReal (unitBallVolume k * R ^ k) := by
  let T : EuclideanSpace ℝ (Fin k) ≃ₗᵢ[ℝ] W :=
    ((stdOrthonormalBasis ℝ W).reindex (finCongr hk)).repr.symm
  have hiso : Isometry (W.subtype ∘ T) := isometry_subtypeVal.comp T.isometry
  rw [← image_closedBall_subspaceIsometry W T R, hiso.euclideanHausdorffMeasure_image,
    EuclideanSpace.euclideanHausdorffMeasure_eq_volume, volume_closedBall_eq_ofReal k hR]

/-- Real-valued `k`-dimensional Euclidean Hausdorff volume of `W ∩ closedBall 0 R` for a
`k`-dimensional subspace `W` and radius `R ≥ 0`. -/
theorem euclideanHausdorffMeasure_subspace_inter_closedBall_toReal {k : ℕ} (W : Submodule ℝ E)
    [FiniteDimensional ℝ W] (hk : Module.finrank ℝ W = k) {R : ℝ} (hR : 0 ≤ R) :
    (μHE[k] ((W : Set E) ∩ closedBall (0 : E) R)).toReal = unitBallVolume k * R ^ k := by
  rw [euclideanHausdorffMeasure_subspace_inter_closedBall W hk hR,
    ENNReal.toReal_ofReal (mul_nonneg (unitBallVolume_pos k).le (pow_nonneg hR k))]

/-- The `k`-dimensional Euclidean Hausdorff measure of an affine-translated subspace closed ball
`c +ᵥ (W ∩ closedBall 0 R)` equals `ENNReal.ofReal (unitBallVolume k * R ^ k)`. -/
theorem euclideanHausdorffMeasure_vadd_subspace_inter_closedBall {k : ℕ} (W : Submodule ℝ E)
    [FiniteDimensional ℝ W] (hk : Module.finrank ℝ W = k) (c : E) {R : ℝ} (hR : 0 ≤ R) :
    μHE[k] (c +ᵥ ((W : Set E) ∩ closedBall (0 : E) R)) =
      ENNReal.ofReal (unitBallVolume k * R ^ k) := by
  rw [measure_vadd, euclideanHausdorffMeasure_subspace_inter_closedBall W hk hR]

/-- Real-valued `k`-dimensional Euclidean Hausdorff volume of an affine-translated subspace closed
ball `c +ᵥ (W ∩ closedBall 0 R)`. -/
theorem euclideanHausdorffMeasure_vadd_subspace_inter_closedBall_toReal {k : ℕ} (W : Submodule ℝ E)
    [FiniteDimensional ℝ W] (hk : Module.finrank ℝ W = k) (c : E) {R : ℝ} (hR : 0 ≤ R) :
    (μHE[k] (c +ᵥ ((W : Set E) ∩ closedBall (0 : E) R))).toReal = unitBallVolume k * R ^ k := by
  rw [euclideanHausdorffMeasure_vadd_subspace_inter_closedBall W hk c hR,
    ENNReal.toReal_ofReal (mul_nonneg (unitBallVolume_pos k).le (pow_nonneg hR k))]

end SubspaceBallVolume

section BallAverageInnerAndL1

private lemma integral_half_abs_mul_sqrt_sub_sq_pow {k : ℕ} (hk : 1 ≤ k) {R : ℝ} (hR : 0 < R) :
    ∫ t in (0 : ℝ)..R, t * (Real.sqrt (R ^ 2 - t ^ 2)) ^ (k - 1) =
      R ^ (k + 1) / ((k : ℝ) + 1) := by
  let p : ℝ := ((k : ℝ) + 1) / 2
  have hp1 : 1 ≤ p := by
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    dsimp only [p]; linarith
  have hp_sub : p - 1 = ((k - 1 : ℕ) : ℝ) / 2 := by
    rw [Nat.cast_sub hk, Nat.cast_one]; dsimp only [p]; ring
  have hcongr : EqOn (fun t : ℝ ↦ t * (Real.sqrt (R ^ 2 - t ^ 2)) ^ (k - 1))
      (fun t : ℝ ↦ t * (R ^ 2 - t ^ 2) ^ (p - 1)) (uIcc 0 R) := by
    intro t ht
    rw [Set.uIcc_of_le hR.le] at ht
    have hnonneg : 0 ≤ R ^ 2 - t ^ 2 := by nlinarith [ht.1, ht.2]
    dsimp only
    rw [hp_sub, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hnonneg]
    ring_nf
  rw [intervalIntegral.integral_congr hcongr]
  let F : ℝ → ℝ := fun t ↦ -(1 / ((k : ℝ) + 1)) * (R ^ 2 - t ^ 2) ^ p
  have hderiv : ∀ t ∈ uIcc 0 R, HasDerivAt F (t * (R ^ 2 - t ^ 2) ^ (p - 1)) t := by
    intro t _
    have hinner : HasDerivAt (fun s : ℝ ↦ R ^ 2 - s ^ 2) (-(2 * t)) t :=
      (by simpa using (hasDerivAt_pow 2 t) : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t).const_sub _
    have hmul : HasDerivAt F (-(1 / ((k : ℝ) + 1)) * (p * (R ^ 2 - t ^ 2) ^ (p - 1) * (-(2 * t))))
        t := ((Real.hasDerivAt_rpow_const (Or.inr hp1)).comp t hinner).const_mul _
    have hkpos : ((k : ℝ) + 1) ≠ 0 := by positivity
    refine hmul.congr_deriv ?_
    dsimp only [p]
    field_simp [hkpos]
  have hcont : ContinuousOn (fun t : ℝ ↦ t * (R ^ 2 - t ^ 2) ^ (p - 1)) (uIcc 0 R) :=
    continuousOn_id.mul ((continuousOn_const.sub (continuousOn_id.pow 2)).rpow_const
      (fun _ _ ↦ Or.inr (by linarith)))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  have hFR : F R = 0 := by
    dsimp only [F]; simp [Real.zero_rpow (show p ≠ 0 by linarith)]
  have hF0 : F 0 = -(R ^ (k + 1) / ((k : ℝ) + 1)) := by
    dsimp only [F]
    have hpow : (R ^ 2) ^ p = R ^ (k + 1) := by
      rw [← Real.rpow_natCast R 2, ← Real.rpow_mul hR.le]
      have h2p : ((2 : ℕ) : ℝ) * p = ((k + 1 : ℕ) : ℝ) := by dsimp only [p]; push_cast; ring
      rw [h2p, Real.rpow_natCast]
    rw [zero_pow two_ne_zero, sub_zero, hpow]; ring
  rw [hFR, hF0]; ring

private lemma integral_Icc_abs_mul_sqrt_sub_sq_pow {k : ℕ} (hk : 1 ≤ k) {R : ℝ} (hR : 0 < R) :
    ∫ t in Icc (-R) R, |t| * (Real.sqrt (R ^ 2 - t ^ 2)) ^ (k - 1) =
      2 * R ^ (k + 1) / ((k : ℝ) + 1) := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
  have hcont : Continuous (fun t : ℝ ↦ |t| * (Real.sqrt (R ^ 2 - t ^ 2)) ^ (k - 1)) := by fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (a := -R) (b := 0) (c := R) (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)]
  have hpos : ∫ t in (0 : ℝ)..R, |t| * (Real.sqrt (R ^ 2 - t ^ 2)) ^ (k - 1) =
      ∫ t in (0 : ℝ)..R, t * (Real.sqrt (R ^ 2 - t ^ 2)) ^ (k - 1) := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hR.le] at ht
    rw [abs_of_nonneg ht.1]
  have hneg : ∫ t in (-R)..0, |t| * (Real.sqrt (R ^ 2 - t ^ 2)) ^ (k - 1) =
      ∫ t in (0 : ℝ)..R, |t| * (Real.sqrt (R ^ 2 - t ^ 2)) ^ (k - 1) := by
    have hcomp := (intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := R)
      (f := fun t : ℝ ↦ |t| * (Real.sqrt (R ^ 2 - t ^ 2)) ^ (k - 1))).symm
    simpa [neg_zero, abs_neg, neg_sq] using hcomp
  rw [hneg, hpos, integral_half_abs_mul_sqrt_sub_sq_pow hk hR]; ring

private lemma setIntegral_abs_inner_closedBall_innerProductSpace {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {k : ℕ} (hk : Module.finrank ℝ E = k) (hk1 : 1 ≤ k) {R : ℝ} (hR : 0 < R)
    {u : E} (hu : ‖u‖ = 1) :
    ∫ x in closedBall (0 : E) R, |inner ℝ x u| =
      unitBallVolume (k - 1) * (2 * R ^ (k + 1) / ((k : ℝ) + 1)) := by
  have hu0 : u ≠ 0 := norm_ne_zero_iff.mp (hu ▸ one_ne_zero)
  have hrank_orth : Module.finrank ℝ (ℝ ∙ u)ᗮ = k - 1 := by
    have hadd := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ u)
    rw [finrank_span_singleton hu0, hk] at hadd; omega
  let b : OrthonormalBasis (Fin (k - 1)) ℝ (ℝ ∙ u)ᗮ :=
    (stdOrthonormalBasis ℝ (ℝ ∙ u)ᗮ).reindex (finCongr hrank_orth)
  have horth_b (y : EuclideanSpace ℝ (Fin (k - 1))) : inner ℝ (b.repr.symm y : E) u = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_left.mp (b.repr.symm y).property
  let Φ : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (k - 1))) ≃ₗᵢ[ℝ] E :=
    { toFun := fun p ↦ p.fst • u + (b.repr.symm p.snd : E)
      invFun := fun x ↦ WithLp.toLp 2 (inner ℝ x u, b.repr ((ℝ ∙ u)ᗮ.orthogonalProjectionOnto x))
      map_add' := fun p q ↦ by simp [add_smul, map_add]; abel
      map_smul' := fun r p ↦ by simp [smul_add, smul_smul, map_smul]
      left_inv := fun p ↦ by
        apply WithLp.ofLp_injective 2
        ext
        · simp [inner_add_left, real_inner_smul_left, hu, horth_b]
        · have hpu : (ℝ ∙ u)ᗮ.orthogonalProjectionOnto (p.fst • u) = 0 := by
            ext
            simp only [Submodule.coe_orthogonalProjectionOnto_apply, Submodule.coe_zero]
            refine (Submodule.starProjection_apply_eq_zero_iff (K := (ℝ ∙ u)ᗮ)).mpr ?_
            rw [Submodule.orthogonal_orthogonal]
            exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self u)
          have hpy : (ℝ ∙ u)ᗮ.orthogonalProjectionOnto (b.repr.symm p.snd : E) =
              b.repr.symm p.snd := by ext; simp
          simp [map_add, hpu, hpy]
      right_inv := fun x ↦ by
        have h1 : (ℝ ∙ u).starProjection x = inner ℝ x u • u := by
          rw [Submodule.starProjection_unit_singleton ℝ hu, real_inner_comm]
        change inner ℝ x u • u +
            (b.repr.symm (b.repr ((ℝ ∙ u)ᗮ.orthogonalProjectionOnto x)) : E) = x
        rw [LinearIsometryEquiv.symm_apply_apply]
        change (inner ℝ x u • u) + (ℝ ∙ u)ᗮ.starProjection x = x
        rw [← h1]
        exact Submodule.starProjection_add_starProjection_orthogonal x
      norm_map' := fun p ↦ by
        have horth : inner ℝ (p.fst • u) (b.repr.symm p.snd : E) = 0 := by
          rw [real_inner_smul_left, real_inner_comm, horth_b, mul_zero]
        have hcoe : ‖(b.repr.symm p.snd : E)‖ = ‖p.snd‖ := b.repr.symm.norm_map p.snd
        have hsq : ‖p.fst • u + (b.repr.symm p.snd : E)‖ ^ 2 = ‖p‖ ^ 2 := by
          rw [norm_add_sq_real, horth, mul_zero, add_zero, norm_smul, hu, mul_one, hcoe,
            WithLp.prod_norm_sq_eq_of_L2]
        exact le_antisymm (le_of_sq_le_sq hsq.le (norm_nonneg p))
          (le_of_sq_le_sq hsq.ge (norm_nonneg _)) }
  let e : ℝ × EuclideanSpace ℝ (Fin (k - 1)) ≃ᵐ E :=
    (MeasurableEquiv.toLp 2 (ℝ × EuclideanSpace ℝ (Fin (k - 1)))).trans
      Φ.toHomeomorph.toMeasurableEquiv
  have he_mp : MeasurePreserving e (volume.prod volume) volume :=
    Φ.measurePreserving.comp (WithLp.volume_preserving_toLp ℝ (EuclideanSpace ℝ (Fin (k - 1))))
  have hinner_e (p : ℝ × EuclideanSpace ℝ (Fin (k - 1))) : inner ℝ (e p) u = p.1 := by
    change inner ℝ (p.1 • u + (b.repr.symm p.2 : E)) u = p.1
    rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hu, horth_b]; ring
  have hmem_e (p : ℝ × EuclideanSpace ℝ (Fin (k - 1))) :
      e p ∈ closedBall (0 : E) R ↔
        p.1 ∈ Icc (-R) R ∧ p.2 ∈ closedBall (0 : EuclideanSpace ℝ (Fin (k - 1)))
          (Real.sqrt (R ^ 2 - p.1 ^ 2)) := by
    have hnorm_sq : ‖e p‖ ^ 2 = p.1 ^ 2 + ‖p.2‖ ^ 2 := by
      have h1 : ‖e p‖ ^ 2 = ‖WithLp.toLp 2 p‖ ^ 2 := congrArg (· ^ 2) (Φ.norm_map _)
      rw [h1, WithLp.prod_norm_sq_eq_of_L2]
      simp [Real.norm_eq_abs, sq_abs]
    simp only [mem_closedBall, dist_zero_right, mem_Icc]
    constructor
    · intro hle
      have hsq : p.1 ^ 2 + ‖p.2‖ ^ 2 ≤ R ^ 2 :=
        hnorm_sq ▸ pow_le_pow_left₀ (norm_nonneg _) hle 2
      have hp1 : |p.1| ≤ R := by
        have h1 : p.1 ^ 2 ≤ R ^ 2 := by nlinarith [sq_nonneg ‖p.2‖]
        simpa [abs_of_pos hR] using sq_le_sq.mp h1
      exact ⟨abs_le.mp hp1, (Real.le_sqrt (norm_nonneg _) (by linarith [sq_nonneg ‖p.2‖])).mpr
        (by linarith)⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      have hsub : 0 ≤ R ^ 2 - p.1 ^ 2 := by nlinarith
      have hp2 : ‖p.2‖ ^ 2 ≤ R ^ 2 - p.1 ^ 2 :=
        (pow_le_pow_left₀ (norm_nonneg _) h3 2).trans_eq (Real.sq_sqrt hsub)
      exact le_of_sq_le_sq (by linarith) hR.le
  rw [← integral_indicator measurableSet_closedBall,
    ← he_mp.integral_comp' (g := (closedBall (0 : E) R).indicator (fun x ↦ |inner ℝ x u|))]
  have hint_prod : Integrable
      (fun p : ℝ × EuclideanSpace ℝ (Fin (k - 1)) ↦
        (closedBall (0 : E) R).indicator (fun x ↦ |inner ℝ x u|) (e p))
      (volume.prod volume) := by
    change Integrable ((closedBall (0 : E) R).indicator (fun x ↦ |inner ℝ x u|) ∘ e)
      (volume.prod volume)
    rw [he_mp.integrable_comp_emb e.measurableEmbedding,
      integrable_indicator_iff measurableSet_closedBall]
    exact ((continuous_id.inner continuous_const).abs).continuousOn.integrableOn_compact
      (isCompact_closedBall 0 R)
  rw [MeasureTheory.integral_prod _ hint_prod]
  have hslice : ∀ t : ℝ,
      ∫ y : EuclideanSpace ℝ (Fin (k - 1)),
          (closedBall (0 : E) R).indicator (fun x ↦ |inner ℝ x u|) (e (t, y)) =
        (Icc (-R) R).indicator
          (fun s ↦ |s| * (unitBallVolume (k - 1) * (Real.sqrt (R ^ 2 - s ^ 2)) ^ (k - 1))) t := by
    intro t
    by_cases ht : t ∈ Icc (-R) R
    · rw [Set.indicator_of_mem ht]
      have hind : (fun y : EuclideanSpace ℝ (Fin (k - 1)) ↦
            (closedBall (0 : E) R).indicator (fun x ↦ |inner ℝ x u|) (e (t, y))) =
          (closedBall (0 : EuclideanSpace ℝ (Fin (k - 1)))
            (Real.sqrt (R ^ 2 - t ^ 2))).indicator (fun _ ↦ |t|) := by
        ext y
        by_cases hy : y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (k - 1)))
            (Real.sqrt (R ^ 2 - t ^ 2))
        · rw [Set.indicator_of_mem ((hmem_e (t, y)).mpr ⟨ht, hy⟩), Set.indicator_of_mem hy,
            hinner_e]
        · rw [Set.indicator_of_notMem (fun h ↦ hy ((hmem_e (t, y)).mp h).2),
            Set.indicator_of_notMem hy]
      rw [hind, integral_indicator measurableSet_closedBall, setIntegral_const, smul_eq_mul,
        Measure.real_def, volume_closedBall_toReal_eq (k - 1) (Real.sqrt_nonneg _), mul_comm]
    · rw [Set.indicator_of_notMem ht]
      have hzero : ∀ y : EuclideanSpace ℝ (Fin (k - 1)),
          (closedBall (0 : E) R).indicator (fun x ↦ |inner ℝ x u|) (e (t, y)) = 0 := fun y ↦
        Set.indicator_of_notMem (fun h ↦ ht ((hmem_e (t, y)).mp h).1) _
      simp [hzero]
  simp_rw [hslice]
  rw [integral_indicator measurableSet_Icc]
  have hpull : ∫ t in Icc (-R) R,
      |t| * (unitBallVolume (k - 1) * (Real.sqrt (R ^ 2 - t ^ 2)) ^ (k - 1)) =
      unitBallVolume (k - 1) *
        ∫ t in Icc (-R) R, |t| * (Real.sqrt (R ^ 2 - t ^ 2)) ^ (k - 1) := by
    rw [← MeasureTheory.integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Icc fun t _ ↦ by ring
  rw [hpull, integral_Icc_abs_mul_sqrt_sub_sq_pow hk1 hR]

private lemma setAverage_abs_inner_closedBall_innerProductSpace {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {k : ℕ} (hk : Module.finrank ℝ E = k) (hk1 : 1 ≤ k) {R : ℝ} (hR : 0 < R)
    {u : E} (hu : ‖u‖ = 1) :
    ⨍ x in closedBall (0 : E) R, |inner ℝ x u| =
      2 * R * unitBallVolume (k - 1) / (((k : ℝ) + 1) * unitBallVolume k) := by
  rw [setAverage_eq, smul_eq_mul, setIntegral_abs_inner_closedBall_innerProductSpace hk hk1 hR hu]
  have hvol : (volume (closedBall (0 : E) R)).toReal = unitBallVolume k * R ^ k := by
    let T : EuclideanSpace ℝ (Fin k) ≃ₗᵢ[ℝ] E :=
      ((stdOrthonormalBasis ℝ E).reindex (finCongr hk)).repr.symm
    have hpre : T ⁻¹' closedBall (0 : E) R = closedBall (0 : EuclideanSpace ℝ (Fin k)) R := by
      ext x; simp [mem_closedBall, dist_zero_right]
    rw [← T.measurePreserving.measure_preimage measurableSet_closedBall.nullMeasurableSet, hpre,
      volume_closedBall_toReal_eq k hR.le]
  rw [Measure.real_def, hvol, pow_succ]
  have hVk : unitBallVolume k ≠ 0 := (unitBallVolume_pos k).ne'
  have hRk : R ^ k ≠ 0 := (pow_pos hR k).ne'
  have hk1_ne : ((k : ℝ) + 1) ≠ 0 := by positivity
  field_simp [hVk, hRk, hk1_ne]

/-- Expected absolute inner product with any unit vector over a centered Euclidean closed ball of
radius `R > 0` in `EuclideanSpace ℝ (Fin k)` (`k ≥ 1`). -/
theorem setAverage_abs_inner_closedBall {k : ℕ} (hk : 1 ≤ k) {R : ℝ} (hR : 0 < R)
    {u : EuclideanSpace ℝ (Fin k)} (hu : ‖u‖ = 1) :
    ⨍ x in closedBall (0 : EuclideanSpace ℝ (Fin k)) R, |inner ℝ x u| =
      2 * R * unitBallVolume (k - 1) / (((k : ℝ) + 1) * unitBallVolume k) :=
  setAverage_abs_inner_closedBall_innerProductSpace (finrank_euclideanSpace_fin (𝕜 := ℝ)) hk hR hu

/-- Expected $\ell^1$-norm over a centered Euclidean closed ball of radius `R > 0` in
`EuclideanSpace ℝ (Fin k)` (`k ≥ 1`). -/
theorem setAverage_l1Norm_closedBall {k : ℕ} (hk : 1 ≤ k) {R : ℝ} (hR : 0 < R) :
    ⨍ x in closedBall (0 : EuclideanSpace ℝ (Fin k)) R, (∑ i : Fin k, |x i|) =
      2 * (k : ℝ) * R * unitBallVolume (k - 1) / (((k : ℝ) + 1) * unitBallVolume k) := by
  have hint : ∀ i ∈ (Finset.univ : Finset (Fin k)),
      IntegrableOn (fun x : EuclideanSpace ℝ (Fin k) ↦ |x i|)
        (closedBall (0 : EuclideanSpace ℝ (Fin k)) R) volume := fun i _ ↦
    (PiLp.continuous_apply 2 (fun _ : Fin k ↦ ℝ) i).abs.continuousOn.integrableOn_compact
      (isCompact_closedBall 0 R)
  rw [setAverage_eq, integral_finsetSum _ hint, Finset.smul_sum]
  have hterm : ∀ i : Fin k,
      (volume.real (closedBall (0 : EuclideanSpace ℝ (Fin k)) R))⁻¹ •
          ∫ x in closedBall (0 : EuclideanSpace ℝ (Fin k)) R, |x i| =
        2 * R * unitBallVolume (k - 1) / (((k : ℝ) + 1) * unitBallVolume k) := by
    intro i
    rw [← setAverage_eq]
    have heq : (fun x : EuclideanSpace ℝ (Fin k) ↦ |x i|) =
        fun x ↦ |inner ℝ x (EuclideanSpace.basisFun (Fin k) ℝ i)| := by
      ext x; rw [EuclideanSpace.inner_basisFun_real]
    rw [heq]
    exact setAverage_abs_inner_closedBall hk hR
      ((EuclideanSpace.basisFun (Fin k) ℝ).orthonormal.1 i)
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

end BallAverageInnerAndL1

section SubspaceBallAverageAndL1

private lemma isCompact_subspace_inter_closedBall {N : ℕ}
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin N))) (R : ℝ) :
    IsCompact ((W : Set (EuclideanSpace ℝ (Fin N))) ∩ closedBall 0 R) :=
  (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin N)) R).inter_left
    (Submodule.isClosed_of_finiteDimensional W)

private lemma restrict_euclideanHausdorffMeasure_subspace_closedBall {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    (W : Submodule ℝ E) [FiniteDimensional ℝ W] (R : ℝ) :
    μHE[Module.finrank ℝ W].restrict ((W : Set E) ∩ closedBall (0 : E) R) =
      (volume.restrict (closedBall (0 : W) R)).map (Subtype.val : W → E) := by
  rw [inter_comm, ← Measure.restrict_restrict measurableSet_closedBall,
    ← Subtype.range_coe (s := (W : Set E)), ← isometry_subtypeVal.map_euclideanHausdorffMeasure,
    InnerProductSpace.euclideanHausdorffMeasure_eq_volume (V := W),
    Measure.restrict_map measurable_subtypeVal measurableSet_closedBall]
  congr 2

private lemma setAverage_subspace_closedBall_eq {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    (W : Submodule ℝ E) [FiniteDimensional ℝ W] (R : ℝ) (f : E → ℝ) :
    ⨍ y in ((W : Set E) ∩ closedBall (0 : E) R), f y ∂μHE[Module.finrank ℝ W] =
      ⨍ w in closedBall (0 : W) R, f (w : E) := by
  have hmeas_eq : μHE[Module.finrank ℝ W] ((W : Set E) ∩ closedBall (0 : E) R) =
      volume (closedBall (0 : W) R) := by
    have h1 := congrArg (fun m : Measure E ↦ m univ)
      (restrict_euclideanHausdorffMeasure_subspace_closedBall W R)
    simpa [Measure.map_apply measurable_subtypeVal MeasurableSet.univ] using h1
  rw [setAverage_eq, setAverage_eq, Measure.real_def, Measure.real_def, hmeas_eq]
  congr 1
  rw [restrict_euclideanHausdorffMeasure_subspace_closedBall W R,
    isometry_subtypeVal.isClosedEmbedding.measurableEmbedding.integral_map]

/-- Expected absolute inner product with a unit vector `u ∈ W` over the centered subspace closed
ball `W ∩ closedBall 0 R` under `k`-dimensional Euclidean Hausdorff measure `μHE[k]`. -/
theorem setAverage_abs_inner_subspace_closedBall {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    (W : Submodule ℝ E) [FiniteDimensional ℝ W] (hk : 1 ≤ Module.finrank ℝ W)
    {R : ℝ} (hR : 0 < R) {u : E} (huW : u ∈ W) (hu : ‖u‖ = 1) :
    ⨍ y in ((W : Set E) ∩ closedBall (0 : E) R), |inner ℝ y u| ∂μHE[Module.finrank ℝ W] =
      2 * R * unitBallVolume (Module.finrank ℝ W - 1) /
        (((Module.finrank ℝ W : ℝ) + 1) * unitBallVolume (Module.finrank ℝ W)) := by
  rw [setAverage_subspace_closedBall_eq]
  let uW : W := ⟨u, huW⟩
  exact setAverage_abs_inner_closedBall_innerProductSpace rfl hk hR (show ‖uW‖ = 1 from hu)

/-- Trace identity for the orthogonal projection `W.starProjection` onto a subspace
`W ≤ EuclideanSpace ℝ (Fin N)`: the sum of squared norms of projected standard basis vectors equals
`Module.finrank ℝ W`. -/
theorem sum_norm_sq_starProjection_basisFun {N : ℕ}
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin N))) :
    ∑ n : Fin N, ‖W.starProjection (EuclideanSpace.basisFun (Fin N) ℝ n)‖ ^ 2 =
      (Module.finrank ℝ W : ℝ) := by
  let b := stdOrthonormalBasis ℝ W
  have hterm : ∀ n : Fin N,
      ‖W.starProjection (EuclideanSpace.basisFun (Fin N) ℝ n)‖ ^ 2 =
        ∑ i : Fin (Module.finrank ℝ W),
          (inner ℝ ((b i : W) : EuclideanSpace ℝ (Fin N))
            (EuclideanSpace.basisFun (Fin N) ℝ n)) ^ 2 := by
    intro n
    have hnorm : ‖W.starProjection (EuclideanSpace.basisFun (Fin N) ℝ n)‖ =
        ‖W.orthogonalProjectionOnto (EuclideanSpace.basisFun (Fin N) ℝ n)‖ := rfl
    rw [hnorm,
      ← b.sum_sq_norm_inner_left (W.orthogonalProjectionOnto (EuclideanSpace.basisFun (Fin N) ℝ n))]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs, real_inner_comm]
    have hsym : inner ℝ (b i) (W.orthogonalProjectionOnto (EuclideanSpace.basisFun (Fin N) ℝ n)) =
        inner ℝ ((b i : W) : EuclideanSpace ℝ (Fin N))
          (EuclideanSpace.basisFun (Fin N) ℝ n) := by
      calc inner ℝ ((b i : W) : EuclideanSpace ℝ (Fin N))
            (W.starProjection (EuclideanSpace.basisFun (Fin N) ℝ n))
          = inner ℝ (W.starProjection ((b i : W) : EuclideanSpace ℝ (Fin N)))
              (EuclideanSpace.basisFun (Fin N) ℝ n) :=
                (W.starProjection_isSymmetric ((b i : W) : EuclideanSpace ℝ (Fin N))
                  (EuclideanSpace.basisFun (Fin N) ℝ n)).symm
        _ = inner ℝ ((b i : W) : EuclideanSpace ℝ (Fin N))
              (EuclideanSpace.basisFun (Fin N) ℝ n) := by
                rw [W.starProjection_eq_self_iff.mpr (b i).property]
    rw [hsym]
  simp_rw [hterm]
  rw [Finset.sum_comm]
  have hrow : ∀ i : Fin (Module.finrank ℝ W),
      ∑ n : Fin N,
          (inner ℝ ((b i : W) : EuclideanSpace ℝ (Fin N))
            (EuclideanSpace.basisFun (Fin N) ℝ n)) ^ 2 = 1 := by
    intro i
    have hparseval := (EuclideanSpace.basisFun (Fin N) ℝ).sum_sq_norm_inner_right
      ((b i : W) : EuclideanSpace ℝ (Fin N))
    have hrew : ∑ n : Fin N,
        (inner ℝ ((b i : W) : EuclideanSpace ℝ (Fin N))
          (EuclideanSpace.basisFun (Fin N) ℝ n)) ^ 2 =
        ∑ n : Fin N, ‖inner ℝ (EuclideanSpace.basisFun (Fin N) ℝ n)
            ((b i : W) : EuclideanSpace ℝ (Fin N))‖ ^ 2 :=
      Finset.sum_congr rfl fun n _ ↦ by rw [Real.norm_eq_abs, sq_abs, real_inner_comm]
    rw [hrew, hparseval, show ‖((b i : W) : EuclideanSpace ℝ (Fin N))‖ = 1 from b.orthonormal.1 i,
      one_pow]
  simp_rw [hrow]
  simp

/-- Contraction lower bound for orthogonal projection onto a subspace
`W ≤ EuclideanSpace ℝ (Fin N)`: `Module.finrank ℝ W ≤ ∑ n, ‖W.starProjection (basisFun n)‖`. -/
theorem finrank_le_sum_norm_starProjection_basisFun {N : ℕ}
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin N))) :
    (Module.finrank ℝ W : ℝ) ≤
      ∑ n : Fin N, ‖W.starProjection (EuclideanSpace.basisFun (Fin N) ℝ n)‖ := by
  rw [← sum_norm_sq_starProjection_basisFun W]
  refine Finset.sum_le_sum fun n _ ↦ ?_
  have hle1 : ‖W.starProjection (EuclideanSpace.basisFun (Fin N) ℝ n)‖ ≤ 1 :=
    (W.norm_starProjection_apply_le _).trans_eq
      ((EuclideanSpace.basisFun (Fin N) ℝ).orthonormal.1 n)
  nlinarith [norm_nonneg (W.starProjection (EuclideanSpace.basisFun (Fin N) ℝ n))]

/-- Exact expected $\ell^1$-norm over a centered subspace closed ball `W ∩ closedBall 0 R` in
`EuclideanSpace ℝ (Fin N)` under `μHE[Module.finrank ℝ W]`. -/
theorem setAverage_l1Norm_subspace_closedBall_eq {N : ℕ}
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin N))) (hk : 1 ≤ Module.finrank ℝ W)
    {R : ℝ} (hR : 0 < R) :
    ⨍ y in ((W : Set (EuclideanSpace ℝ (Fin N))) ∩ closedBall 0 R),
        (∑ n : Fin N, |y n|) ∂μHE[Module.finrank ℝ W] =
      (2 * R * unitBallVolume (Module.finrank ℝ W - 1) /
        (((Module.finrank ℝ W : ℝ) + 1) * unitBallVolume (Module.finrank ℝ W))) *
        ∑ n : Fin N, ‖W.starProjection (EuclideanSpace.basisFun (Fin N) ℝ n)‖ := by
  let S : Set (EuclideanSpace ℝ (Fin N)) := (W : Set (EuclideanSpace ℝ (Fin N))) ∩ closedBall 0 R
  have hfin : μHE[Module.finrank ℝ W] S ≠ ∞ := by
    rw [euclideanHausdorffMeasure_subspace_inter_closedBall W rfl hR.le]
    exact ENNReal.ofReal_ne_top
  have hcomp : IsCompact S := isCompact_subspace_inter_closedBall W R
  have hmeasS : MeasurableSet S := hcomp.isClosed.measurableSet
  have hint : ∀ n ∈ (Finset.univ : Finset (Fin N)),
      IntegrableOn (fun y : EuclideanSpace ℝ (Fin N) ↦ |y n|) S μHE[Module.finrank ℝ W] :=
    fun n _ ↦ (PiLp.continuous_apply 2 (fun _ : Fin N ↦ ℝ) n).abs.continuousOn
      |>.integrableOn_of_subset_isCompact hcomp hmeasS Subset.rfl hfin
  rw [setAverage_eq, integral_finsetSum _ hint, Finset.smul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [← setAverage_eq]
  set p := W.starProjection (EuclideanSpace.basisFun (Fin N) ℝ n)
  have hproj : ∀ y ∈ S, |y n| = |inner ℝ y p| := by
    intro y hy
    have h1 : y n = inner ℝ y (EuclideanSpace.basisFun (Fin N) ℝ n) :=
      (EuclideanSpace.inner_basisFun_real (Fin N) y n).symm
    have h2 : inner ℝ y (EuclideanSpace.basisFun (Fin N) ℝ n) = inner ℝ y p := by
      calc inner ℝ y (EuclideanSpace.basisFun (Fin N) ℝ n)
          = inner ℝ (W.starProjection y) (EuclideanSpace.basisFun (Fin N) ℝ n) := by
              rw [W.starProjection_eq_self_iff.mpr hy.1]
        _ = inner ℝ y p := W.starProjection_isSymmetric y (EuclideanSpace.basisFun (Fin N) ℝ n)
    rw [h1, h2]
  rw [setAverage_congr_fun hmeasS (ae_of_all _ hproj)]
  by_cases hp : p = 0
  · simp [hp]
  · have hnp : 0 < ‖p‖ := norm_pos_iff.mpr hp
    let u : EuclideanSpace ℝ (Fin N) := ‖p‖⁻¹ • p
    have huW : u ∈ W := W.smul_mem _ (W.starProjection_apply_mem _)
    have hu : ‖u‖ = 1 := by simp [u, norm_smul, inv_mul_cancel₀ hnp.ne']
    have hscale : (fun y : EuclideanSpace ℝ (Fin N) ↦ |inner ℝ y p|) =
        fun y ↦ ‖p‖ * |inner ℝ y u| := by
      ext y
      have hpu : p = ‖p‖ • u := by simp [u, smul_smul, mul_inv_cancel₀ hnp.ne']
      conv_lhs => rw [hpu]
      rw [real_inner_smul_right, abs_mul, abs_of_pos hnp]
    rw [hscale, setAverage_eq, integral_const_mul, ← smul_eq_mul, smul_comm, ← setAverage_eq,
      setAverage_abs_inner_subspace_closedBall W hk hR huW hu, smul_eq_mul, mul_comm]

/-- Lower bound on the expected $\ell^1$-norm over a centered subspace closed ball
`W ∩ closedBall 0 R` in `EuclideanSpace ℝ (Fin N)` under `μHE[Module.finrank ℝ W]`. -/
theorem le_setAverage_l1Norm_subspace_closedBall {N : ℕ}
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin N))) (hk : 1 ≤ Module.finrank ℝ W)
    {R : ℝ} (hR : 0 < R) :
    2 * (Module.finrank ℝ W : ℝ) * R * unitBallVolume (Module.finrank ℝ W - 1) /
        (((Module.finrank ℝ W : ℝ) + 1) * unitBallVolume (Module.finrank ℝ W)) ≤
      ⨍ y in ((W : Set (EuclideanSpace ℝ (Fin N))) ∩ closedBall 0 R),
        (∑ n : Fin N, |y n|) ∂μHE[Module.finrank ℝ W] := by
  rw [setAverage_l1Norm_subspace_closedBall_eq W hk hR]
  have hc : 0 ≤ 2 * R * unitBallVolume (Module.finrank ℝ W - 1) /
      (((Module.finrank ℝ W : ℝ) + 1) * unitBallVolume (Module.finrank ℝ W)) := by
    have h1 := (unitBallVolume_pos (Module.finrank ℝ W - 1)).le
    have h2 := (unitBallVolume_pos (Module.finrank ℝ W)).le
    positivity
  have hmul := mul_le_mul_of_nonneg_left (finrank_le_sum_norm_starProjection_basisFun W) hc
  exact le_trans (by ring_nf; rfl) hmul

end SubspaceBallAverageAndL1

section AffineCentroidAndShiftedL1

/-- Coordinate centroid identity on an affine-translated subspace closed ball
`c +ᵥ (W ∩ closedBall 0 R)`: for every radius `R > 0`, center `c`, shift `z`, and coordinate `n`,
the uniform average of `y n - z n` equals `c n - z n`. -/
theorem setAverage_vadd_subspace_closedBall_coord_sub {N : ℕ}
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin N))) (c z : EuclideanSpace ℝ (Fin N))
    {R : ℝ} (hR : 0 < R) (n : Fin N) :
    ⨍ y in (c +ᵥ ((W : Set (EuclideanSpace ℝ (Fin N))) ∩ closedBall 0 R)),
        (y n - z n) ∂μHE[Module.finrank ℝ W] =
      c n - z n := by
  let S : Set (EuclideanSpace ℝ (Fin N)) := (W : Set (EuclideanSpace ℝ (Fin N))) ∩ closedBall 0 R
  have hvol := euclideanHausdorffMeasure_subspace_inter_closedBall W rfl hR.le
  have hS0 : μHE[Module.finrank ℝ W] S ≠ 0 := by
    rw [hvol]
    exact (ENNReal.ofReal_pos.mpr (mul_pos (unitBallVolume_pos _) (pow_pos hR _))).ne'
  have hStop : μHE[Module.finrank ℝ W] S ≠ ∞ := by rw [hvol]; exact ENNReal.ofReal_ne_top
  have hcomp : IsCompact S := isCompact_subspace_inter_closedBall W R
  have hmeasS : MeasurableSet S := hcomp.isClosed.measurableSet
  let ev : EuclideanSpace ℝ (Fin N) ≃ᵐ EuclideanSpace ℝ (Fin N) :=
    (IsometryEquiv.constVAdd c).toHomeomorph.toMeasurableEquiv
  have hvadd_mp : MeasurePreserving ev
      (μHE[Module.finrank ℝ W] : Measure (EuclideanSpace ℝ (Fin N))) μHE[Module.finrank ℝ W] :=
    (IsometryEquiv.constVAdd c).measurePreserving_euclideanHausdorffMeasure (Module.finrank ℝ W)
  have htrans_int : ∫ y in (c +ᵥ S), (y n - z n) ∂μHE[Module.finrank ℝ W] =
      ∫ y in S, ((c n - z n) + y n) ∂μHE[Module.finrank ℝ W] := by
    have hpre : ∀ y : EuclideanSpace ℝ (Fin N), ev y ∈ c +ᵥ S ↔ y ∈ S := fun _ ↦
      Set.vadd_mem_vadd_set_iff
    have hmeas_vadd : MeasurableSet (c +ᵥ S) :=
      ((IsometryEquiv.constVAdd c).toHomeomorph.isClosedMap S hcomp.isClosed).measurableSet
    rw [← integral_indicator hmeas_vadd, ← integral_indicator hmeasS,
      ← hvadd_mp.integral_comp'
        (g := (c +ᵥ S).indicator (fun y : EuclideanSpace ℝ (Fin N) ↦ y n - z n))]
    congr 1; ext y
    by_cases hy : y ∈ S
    · rw [Set.indicator_of_mem ((hpre y).mpr hy), Set.indicator_of_mem hy]
      change (c + y) n - z n = c n - z n + y n
      simp only [PiLp.add_apply]; ring
    · rw [Set.indicator_of_notMem (fun h ↦ hy ((hpre y).mp h)), Set.indicator_of_notMem hy]
  have hodd : ∫ y in S, y n ∂μHE[Module.finrank ℝ W] = 0 := by
    let en : EuclideanSpace ℝ (Fin N) ≃ᵐ EuclideanSpace ℝ (Fin N) :=
      (IsometryEquiv.neg (EuclideanSpace ℝ (Fin N))).toHomeomorph.toMeasurableEquiv
    have hneg_mp : MeasurePreserving en
        (μHE[Module.finrank ℝ W] : Measure (EuclideanSpace ℝ (Fin N))) μHE[Module.finrank ℝ W] :=
      (IsometryEquiv.neg (EuclideanSpace ℝ (Fin N))).measurePreserving_euclideanHausdorffMeasure
        (Module.finrank ℝ W)
    have hneg_S : ∀ y : EuclideanSpace ℝ (Fin N), en y ∈ S ↔ y ∈ S := fun y ↦ by
      change -y ∈ S ↔ y ∈ S
      simp [S, mem_closedBall, dist_zero_right, W.neg_mem_iff]
    have hneg_eq : ∫ y in S, y n ∂μHE[Module.finrank ℝ W] =
        -∫ y in S, y n ∂μHE[Module.finrank ℝ W] := by
      rw [← integral_indicator hmeasS]
      conv_lhs =>
        rw [← hneg_mp.integral_comp' (g := S.indicator (fun y : EuclideanSpace ℝ (Fin N) ↦ y n))]
      rw [← integral_neg]; congr 1; ext y
      by_cases hy : y ∈ S
      · rw [Set.indicator_of_mem ((hneg_S y).mpr hy), Set.indicator_of_mem hy]
        change (-y) n = -(y n); simp
      · rw [Set.indicator_of_notMem (fun h ↦ hy ((hneg_S y).mp h)), Set.indicator_of_notMem hy,
          neg_zero]
    linarith
  have hint_coord : IntegrableOn (fun y : EuclideanSpace ℝ (Fin N) ↦ y n) S
      μHE[Module.finrank ℝ W] :=
    (PiLp.continuous_apply 2 (fun _ : Fin N ↦ ℝ) n).continuousOn.integrableOn_of_subset_isCompact
      hcomp hmeasS Subset.rfl hStop
  rw [setAverage_eq, Measure.real_def, measure_vadd, htrans_int,
    integral_add (integrableOn_const hStop) hint_coord, hodd, add_zero,
    setIntegral_const, Measure.real_def, smul_eq_mul, smul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ (ENNReal.toReal_ne_zero.mpr ⟨hS0, hStop⟩), one_mul]

/-- The Euclidean $\ell^2$-norm of a difference `c - z` in `EuclideanSpace ℝ (Fin N)` is bounded
above by its $\ell^1$-norm `∑ n, |c n - z n|`. -/
theorem norm_sub_le_sum_abs_sub {N : ℕ} (c z : EuclideanSpace ℝ (Fin N)) :
    ‖c - z‖ ≤ ∑ n : Fin N, |c n - z n| := by
  rw [EuclideanSpace.norm_eq, Real.sqrt_le_iff]
  refine ⟨Finset.sum_nonneg fun _ _ ↦ abs_nonneg _, ?_⟩
  have hsq : ∑ n : Fin N, ‖(c - z) n‖ ^ 2 = ∑ n : Fin N, |c n - z n| ^ 2 :=
    Finset.sum_congr rfl fun n _ ↦ by simp [Real.norm_eq_abs]
  rw [hsq]
  exact Finset.sum_sq_le_sq_sum_of_nonneg fun n _ ↦ abs_nonneg _

/-- Jensen lower bound for the shifted $\ell^1$-norm over an affine-translated subspace closed ball
`c +ᵥ (W ∩ closedBall 0 R)`:
`∑ n, |c n - z n| ≤ ⨍ y in c +ᵥ (W ∩ closedBall 0 R), ∑ n, |y n - z n|`. -/
theorem sum_abs_sub_le_setAverage_l1Norm_vadd_subspace_closedBall {N : ℕ}
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin N))) (c z : EuclideanSpace ℝ (Fin N))
    {R : ℝ} (hR : 0 < R) :
    ∑ n : Fin N, |c n - z n| ≤
      ⨍ y in (c +ᵥ ((W : Set (EuclideanSpace ℝ (Fin N))) ∩ closedBall 0 R)),
        (∑ n : Fin N, |y n - z n|) ∂μHE[Module.finrank ℝ W] := by
  let S : Set (EuclideanSpace ℝ (Fin N)) := (W : Set (EuclideanSpace ℝ (Fin N))) ∩ closedBall 0 R
  have hcomp : IsCompact (c +ᵥ S) :=
    (isCompact_subspace_inter_closedBall W R).image (IsometryEquiv.constVAdd c).continuous
  have hmeas : MeasurableSet (c +ᵥ S) := hcomp.isClosed.measurableSet
  have hfin : μHE[Module.finrank ℝ W] (c +ᵥ S) ≠ ∞ := by
    rw [euclideanHausdorffMeasure_vadd_subspace_inter_closedBall W rfl c hR.le]
    exact ENNReal.ofReal_ne_top
  have hint : ∀ n ∈ (Finset.univ : Finset (Fin N)),
      IntegrableOn (fun y : EuclideanSpace ℝ (Fin N) ↦ |y n - z n|) (c +ᵥ S)
        μHE[Module.finrank ℝ W] := fun n _ ↦
    ((PiLp.continuous_apply 2 (fun _ : Fin N ↦ ℝ) n).sub continuous_const).abs.continuousOn
      |>.integrableOn_of_subset_isCompact hcomp hmeas Subset.rfl hfin
  rw [setAverage_eq, integral_finsetSum _ hint, Finset.smul_sum]
  refine Finset.sum_le_sum fun n _ ↦ ?_
  rw [← setAverage_vadd_subspace_closedBall_coord_sub W c z hR n, setAverage_eq,
    Measure.real_def, smul_eq_mul, smul_eq_mul, abs_mul,
    abs_of_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg)]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr ENNReal.toReal_nonneg)
  simpa [Real.norm_eq_abs] using
    (norm_integral_le_integral_norm
      (μ := μHE[Module.finrank ℝ W].restrict (c +ᵥ S))
      (f := fun y : EuclideanSpace ℝ (Fin N) ↦ y n - z n))

/-- Combined $\ell^2$-to-average-$\ell^1$ lower bound on an affine-translated subspace closed ball:
`‖c - z‖ ≤ ⨍ y in c +ᵥ (W ∩ closedBall 0 R), ∑ n, |y n - z n|`. -/
theorem norm_sub_le_setAverage_l1Norm_vadd_subspace_closedBall {N : ℕ}
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin N))) (c z : EuclideanSpace ℝ (Fin N))
    {R : ℝ} (hR : 0 < R) :
    ‖c - z‖ ≤
      ⨍ y in (c +ᵥ ((W : Set (EuclideanSpace ℝ (Fin N))) ∩ closedBall 0 R)),
        (∑ n : Fin N, |y n - z n|) ∂μHE[Module.finrank ℝ W] :=
  (norm_sub_le_sum_abs_sub c z).trans
    (sum_abs_sub_le_setAverage_l1Norm_vadd_subspace_closedBall W c z hR)

end AffineCentroidAndShiftedL1

section SharpnessWitnesses

/-- Sharpness equality witness in `EuclideanSpace ℝ (Fin 2)`: for the 1D coordinate axis
`ℝ ∙ e₀`, the sum of projected standard basis norms equals `1`. -/
theorem sum_norm_starProjection_basisFun_coordAxis_fin_two :
    ∑ n : Fin 2,
      ‖(ℝ ∙ EuclideanSpace.basisFun (Fin 2) ℝ 0).starProjection
        (EuclideanSpace.basisFun (Fin 2) ℝ n)‖ = 1 := by
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  have he0 : ‖e 0‖ = 1 := e.orthonormal.1 0
  have horth : inner ℝ (e 0) (e 1) = 0 := e.orthonormal.2 (by decide)
  rw [Fin.sum_univ_two]
  have h0 : (ℝ ∙ e 0).starProjection (e 0) = e 0 :=
    (ℝ ∙ e 0).starProjection_eq_self_iff.mpr (Submodule.mem_span_singleton_self _)
  have h1 : (ℝ ∙ e 0).starProjection (e 1) = 0 := by
    rw [Submodule.starProjection_unit_singleton ℝ he0, horth, zero_smul]
  rw [h0, h1, he0, norm_zero, add_zero]

/-- Sharpness equality witness in `EuclideanSpace ℝ (Fin 2)`: the 1D coordinate axis `ℝ ∙ e₀`
attains exact equality in `finrank_le_sum_norm_starProjection_basisFun`. -/
theorem sum_norm_starProjection_basisFun_coordAxis_fin_two_eq_finrank :
    ∑ n : Fin 2,
      ‖(ℝ ∙ EuclideanSpace.basisFun (Fin 2) ℝ 0).starProjection
        (EuclideanSpace.basisFun (Fin 2) ℝ n)‖ =
      (Module.finrank ℝ (ℝ ∙ EuclideanSpace.basisFun (Fin 2) ℝ 0) : ℝ) := by
  have hne : EuclideanSpace.basisFun (Fin 2) ℝ 0 ≠ 0 := by
    intro h; have := (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal.1 0; simp [h] at this
  rw [sum_norm_starProjection_basisFun_coordAxis_fin_two, finrank_span_singleton hne, Nat.cast_one]

/-- Strict-inequality witness in `EuclideanSpace ℝ (Fin 2)`: for the 1D diagonal line
`ℝ ∙ (e₀ + e₁)`, the sum of projected standard basis norms equals `√2`. -/
theorem sum_norm_starProjection_basisFun_diagLine_fin_two :
    ∑ n : Fin 2,
      ‖(ℝ ∙ (EuclideanSpace.basisFun (Fin 2) ℝ 0 +
          EuclideanSpace.basisFun (Fin 2) ℝ 1)).starProjection
        (EuclideanSpace.basisFun (Fin 2) ℝ n)‖ = Real.sqrt 2 := by
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  let d : EuclideanSpace ℝ (Fin 2) := e 0 + e 1
  have he0 : ‖e 0‖ = 1 := e.orthonormal.1 0
  have he1 : ‖e 1‖ = 1 := e.orthonormal.1 1
  have h01 : inner ℝ (e 0) (e 1) = 0 := e.orthonormal.2 (by decide)
  have h10 : inner ℝ (e 1) (e 0) = 0 := e.orthonormal.2 (by decide)
  have hd_norm : ‖d‖ = Real.sqrt 2 := by
    have hd_sq : ‖d‖ ^ 2 = 2 := by rw [norm_add_sq_real, he0, he1, h01]; norm_num
    rw [← Real.sqrt_sq (norm_nonneg d), hd_sq]
  have hd_pos : 0 < ‖d‖ := hd_norm ▸ Real.sqrt_pos.mpr (by norm_num)
  set u : EuclideanSpace ℝ (Fin 2) := ‖d‖⁻¹ • d
  have hu : ‖u‖ = 1 := by simp [u, norm_smul, inv_mul_cancel₀ hd_pos.ne']
  have hspan : (ℝ ∙ d) = (ℝ ∙ u) :=
    (Submodule.span_singleton_smul_eq (IsUnit.mk0 _ (inv_ne_zero hd_pos.ne')) d).symm
  have hproj_norm : ∀ v : EuclideanSpace ℝ (Fin 2), inner ℝ u v = (Real.sqrt 2)⁻¹ →
      ‖(ℝ ∙ d).starProjection v‖ = (Real.sqrt 2)⁻¹ := by
    intro v hv
    have hpeq : (ℝ ∙ d).starProjection v = (ℝ ∙ u).starProjection v := by simp only [hspan]
    rw [hpeq, Submodule.starProjection_unit_singleton ℝ hu, hv, norm_smul, hu, mul_one,
      Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num)))]
  have hinner0 : inner ℝ u (e 0) = (Real.sqrt 2)⁻¹ := by
    simp only [u, d, real_inner_smul_left, inner_add_left, real_inner_self_eq_norm_sq, he0, h10,
      hd_norm]; ring
  have hinner1 : inner ℝ u (e 1) = (Real.sqrt 2)⁻¹ := by
    simp only [u, d, real_inner_smul_left, inner_add_left, real_inner_self_eq_norm_sq, he1, h01,
      hd_norm]; ring
  rw [Fin.sum_univ_two]
  change ‖(ℝ ∙ d).starProjection (e 0)‖ + ‖(ℝ ∙ d).starProjection (e 1)‖ = Real.sqrt 2
  rw [hproj_norm (e 0) hinner0, hproj_norm (e 1) hinner1]
  have hsq2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  field_simp [hsq2]
  rw [Real.sq_sqrt (by norm_num)]
  norm_num

/-- Strict-inequality witness in `EuclideanSpace ℝ (Fin 2)`: for the 1D diagonal line
`ℝ ∙ (e₀ + e₁)`, `finrank ℝ W₂ < ∑ n, ‖W₂.starProjection (basisFun n)‖`. -/
theorem finrank_lt_sum_norm_starProjection_basisFun_diagLine_fin_two :
    (Module.finrank ℝ
      (ℝ ∙ (EuclideanSpace.basisFun (Fin 2) ℝ 0 + EuclideanSpace.basisFun (Fin 2) ℝ 1)) : ℝ) <
      ∑ n : Fin 2,
        ‖(ℝ ∙ (EuclideanSpace.basisFun (Fin 2) ℝ 0 +
            EuclideanSpace.basisFun (Fin 2) ℝ 1)).starProjection
          (EuclideanSpace.basisFun (Fin 2) ℝ n)‖ := by
  have hd_ne : EuclideanSpace.basisFun (Fin 2) ℝ 0 + EuclideanSpace.basisFun (Fin 2) ℝ 1 ≠ 0 := by
    intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    simp [EuclideanSpace.basisFun_apply] at h0
  rw [sum_norm_starProjection_basisFun_diagLine_fin_two, finrank_span_singleton hd_ne, Nat.cast_one,
    Real.lt_sqrt (by norm_num)]
  norm_num

end SharpnessWitnesses

end EuclideanSpace
